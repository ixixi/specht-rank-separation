module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0086
public import OAI.Computability.BorderVNP.PlaneProof.S0078
public import OAI.Computability.BorderVNP.PlaneProof.S0146
public import OAI.Computability.BorderVNP.PlaneProof.S0065
public import OAI.Computability.VPVNP.RAMTapeSuccessorFields
public import OAI.Computability.BorderVNP.PlaneProof.S0136
public import OAI.Computability.BorderVNP.PlaneProof.S0117
public import OAI.Computability.BorderVNP.PlaneProof.S0003
public import OAI.Computability.VPVNP.RAMTapeWordSlice
public import OAI.Computability.BorderVNP.PlaneProof.S0126
public import OAI.Computability.BorderVNP.PlaneProof.S0147

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamSiteLayout

/-! # Shared physical port layout of a signed processor

The raw input parser and the RAM callbacks use the same record buffer. Public words
are loaded directly into the ISA and meter destinations. Interior fields and the
first processor's public register frame are cut from their actual source streams.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Layout

open VPVNP BurstRAM RAMTape

variable {r k d w : ℕ}

/-- Physical port families of the entire processor, including both virtual sorting lanes. -/
inductive Port (r k d : ℕ) where
  | route (p : TeamTapeInputRoute.Verify.Port)
  | work (p : TeamSite.Port r k d)
  | incoming | outgoing | width | tag | pc | tmp | payload
  | frameWidth | unused
  deriving DecidableEq, Fintype

/-- Parser, initialization emitter and physical routing bank. -/
abbrev entry (p : TeamTapeInput.Entry.Port) : Port r k d := .route (.inr (.entry p))

/-- All initialized and runtime probe records share these exact stacks. -/
abbrev buffer (p : RecordBuffer.Port) : Port r k d := entry (.inr (.emit (.buffer p)))

/-- RAM simulation uses the input parser's buffer and separate registers everywhere else. -/
def site : TeamSite.Port r k d → Port r k d
  | .burst (.probe (.buffer p)) => buffer p
  | p => .work p

/-- Replacing the buffer by its physical alias preserves distinct work locations. -/
theorem site_injective : Function.Injective (site (r := r) (k := k) (d := d)) := by
  let back (p : Port r k d) : TeamSite.Port r k d := match p with
    | .route (.inr (.entry (.inr (.emit (.buffer i))))) => TeamSite.probe (.buffer i)
    | .work i => i
    | _ => .high
  apply Function.LeftInverse.injective (g := back)
  rintro (i|i|i|_|_|i) <;> first | rfl | (cases i <;> first | rfl | (rename_i j; cases j <;> rfl))

/-- The physical stream at the beginning of the local input tape. -/
abbrev input : Port r k d := entry (.inl (.cut .input))

/-- Remainder of the public literal before the exterior inputs and pin positions. -/
abbrev metadata : Port r k d := .route (.inr TeamTapeInputRoute.metadata)

/-- The unmodified team interior segment cut from the raw input. -/
abbrev incident : Port r k d := .route (.inr TeamTapeInputRoute.source)

/-- The eight words initialize the block and global caps, burst cap, persistent zero
registers, and the three literal meter registers. All belong to the pinned public prefix. -/
def headerWords (H limit max : Word w) : Fin 8 → Word w := ![H,limit,max,0,0,0,1,0]

/-- RAM parameters followed by the startup controller's public constants. -/
def parameters (pub : Fin k → Word w) (H limit max : Word w) : Fin (k+8) → Word w :=
  Fin.append pub (headerWords H limit max)

private def clockPort (p : TeamLocalClock.Port r k) : Port r k d := .work (.clock p)

private def headerPort : Fin 8 → Port r k d :=
  ![clockPort (.meter (.reg 0)),clockPort (.meter (.reg 1)),clockPort .maxBurst,
    clockPort (.isa .persistent),clockPort (.meter .persistent),clockPort (.meter (.reg 3)),
    clockPort (.meter (.reg 4)),clockPort (.meter (.reg 5))]

/-- Physical destinations of all the words read by the fixed startup routine. -/
def paramPort : Fin (k+8) → Port r k d :=
  Fin.append (fun i => clockPort (.isa (.pub i))) headerPort

/-- One physical installation of the literal-word decoder. -/
def publicPort : TeamPublicStartup.Port (k+8) → Port r k d
  | .inl p => entry p
  | .inr (.pub i) => paramPort i
  | .inr .input => .unused
  | .inr .width => .width
  | .inr .tmp => .tmp

private def backHeader (p : TeamLocalClock.Port r k) : Option (Fin (k+8)) :=
  match p with
  | .isa (.pub i) => some (i.castAdd 8)
  | .meter (.reg i) => some ((![0,1,0,5,6,7] i : Fin 8).natAdd k)
  | .maxBurst => some ((2 : Fin 8).natAdd k)
  | .isa .persistent => some ((3 : Fin 8).natAdd k)
  | .meter .persistent => some ((4 : Fin 8).natAdd k)
  | _ => none

/-- The physical decoder has exactly one destination per fixed public register. -/
theorem publicPort_injective : Function.Injective (publicPort (r := r) (k := k) (d := d)) := by
  let back (p : Port r k d) : TeamPublicStartup.Port (k+8) := match p with
    | .route (.inr (.entry q)) => .inl q
    | .width => .inr .width
    | .tmp => .inr .tmp
    | .work (.clock q) => (backHeader q).elim (.inr .input) (fun i => .inr (.pub i))
    | _ => .inr .input
  apply Function.LeftInverse.injective (g := back)
  rintro (p | p)
  · rfl
  · cases p with
    | pub i =>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [publicPort,paramPort,Fin.append,clockPort,back,backHeader]
      · fin_cases j <;> simp [publicPort,paramPort,Fin.append,headerPort,clockPort,back,backHeader]
    | _ => rfl

end TeamSite.Layout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionExteriorSlots

/-! # Exterior link arrays in the signed diagonal input layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.Layout

open VPVNP BurstRAM

variable {R r link d : ℕ} {Edge : Type}

/-- Exterior input strings of one processor, obtained from the common assignment
to the unordered direct links in the signed contraction. -/
def exteriorRows (u : Fin (R + 1)) (j : Fin r) (links : Wire R r link Edge → Bool) :
    List (List Bool) :=
  List.ofFn fun k : Fin R => List.ofFn fun b : Fin link =>
    links (.inr (blockOf u (u.succAbove k) (u.ne_succAbove k), j, b))

/-- The local team is omitted from the partner list. -/
theorem exteriorRows_count (u : Fin (R + 1)) (j : Fin r) (links : Wire R r link Edge → Bool) :
    (exteriorRows u j links).length = R := by simp [exteriorRows]

/-- Every partner contributes a link-width string, even for empty link widths. -/
theorem exteriorRows_width (u : Fin (R + 1)) (j : Fin r) (links : Wire R r link Edge → Bool)
    (bs : List Bool) (h : bs ∈ exteriorRows u j links) : bs.length = link := by
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp h
  simp

/-- Concatenating the exterior strings gives exactly the exterior part of
the evaluated symbolic input tape, in its original order. -/
theorem flatten_exteriorRows (u : Fin (R + 1)) (j : Fin r) (links : Wire R r link Edge → Bool)
    (pins : Fin d → Bool) :
    (exteriorRows u j links).flatten =
      (List.ofFn fun off : Fin (R * link) => (exteriorSlot u j off).read pins links) := by
  rw [RAMTape.SuccessorFields.raw_eq_flatten]
  simp only [exteriorRows, exteriorSlot, Equiv.symm_apply_apply, InputSlot.read]

/-- Position of a partner among the teams other than the caller. -/
def partnerRank (u v : Fin (R + 1)) (hd : u ≠ v) : Fin R :=
  ⟨if v.val < u.val then v.val else v.val - 1, by
    have hv := v.isLt
    have hu := u.isLt
    have hn : u.val ≠ v.val := fun h => hd (Fin.ext h)
    split <;> omega⟩

/-- The public skipped-rank formula is the inverse of the input layout's team omission. -/
theorem succAbove_partnerRank (u v : Fin (R + 1)) (hd : u ≠ v) :
    u.succAbove (partnerRank u v hd) = v := by
  have hn : u.val ≠ v.val := fun h => hd (Fin.ext h)
  by_cases hv : v.val < u.val
  · have hs : (partnerRank u v hd).castSucc < u := by
      simpa only [Fin.lt_def, Fin.val_castSucc, partnerRank, ite_eq_left hv] using hv
    rw [Fin.succAbove_of_castSucc_lt _ _ hs]
    exact Fin.ext (by simp [partnerRank, hv])
  · have hs : u ≤ (partnerRank u v hd).castSucc := by
      simp only [Fin.le_def, Fin.val_castSucc, partnerRank, ite_eq_right hv]
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hs]
    apply Fin.ext
    simp only [Fin.val_succ, partnerRank, ite_eq_right hv]
    omega

/-- An exterior read at the skipped partner rank gives the word for precisely
the wire shared by both endpoints of that physical link. -/
theorem exteriorRows_word (w : ℕ) (u v : Fin (R + 1)) (hd : u ≠ v) (j : Fin r)
    (b : Fin link) (links : Wire R r link Edge → Bool) :
    TeamTapeInputEmit.headerWord w ((exteriorRows u j links)[(partnerRank u v hd).val]?.getD []) b =
      TeamTapeInputEmit.word w (links (.inr (blockOf u v hd, j, b))).toNat := by
  have hr : (partnerRank u v hd).val < (exteriorRows u j links).length :=
    by rw [exteriorRows_count]; exact (partnerRank u v hd).isLt
  rw [List.getElem?_eq_getElem hr]
  simp only [exteriorRows, Option.getD_some, List.getElem_ofFn, Fin.eta, TeamTapeInputEmit.headerWord]
  simp [b.isLt, succAbove_partnerRank u v hd]

end Diagonal.Layout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionPinsComplete

/-!
# The exact fixed-length index guess in the native evaluator

Every return is counted once by its prescribed index assignment. The statement includes
zero-width indices, the other teams, the physical memory effect and the uniform runtime.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

/-- Number of real private guesses made by this team. -/
def Layout.guessWidth (L : Layout) := if L.team = 0 then L.width else 0

/-- Extend the true fixed-length assignment by zero on the unused pin positions. -/
def extendGuess {k : ℕ} (b : Fin k → Bool) (x : ℕ) : Bool := if h : x < k then b ⟨x,h⟩ else false

/-- Section 11's substituted-index choices are in bijection with all returns of the
physical native fragment. Each return has positive sign, uses precisely its bit string,
fits the stated clock, and produces the specified copy of the live and substituted pins. -/
theorem preparePins_exact {w : ℕ} (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (frame : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) (hwidth : L.width ≤ L.count) (fits : LoopFits w L) :
    ∃ E : (Fin L.guessWidth → Bool) ≃ Return pub macros s m, ∀ b,
      (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
      traceCost (E b).val.1 ≤ pinSetup.slots + 17*L.count + 1 ∧
      (∀ e ∈ (E b).val.1, e.sign = .plus) ∧ Ready L L.count (E b).val.2.1 ∧
      (E b).val.2.2 = preparedMemory L (extendGuess b) m L.count := by
  have complete (b : Fin L.guessWidth → Bool) : ∃ z : Return pub macros s m,
      z.val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
      traceCost z.val.1 ≤ pinSetup.slots + 17*L.count + 1 ∧
      (∀ e ∈ z.val.1, e.sign = .plus) ∧ Ready L L.count z.val.2.1 ∧
      z.val.2.2 = preparedMemory L (extendGuess b) m L.count := by
    obtain ⟨es,t,r,ct,bits,hr⟩ := preparePins_run L pub macros m s (extendGuess b) frame hframe
      ht hs hc hwidth fits
    refine ⟨⟨⟨es,t,_⟩,r⟩, ?_, ct, preparePins_positive r, hr, rfl⟩
    change es.flatMap TeamRAM.Event.choices = _
    rw [bits]
    apply congrArg List.ofFn
    funext i
    exact dite_eq_left i.isLt
  choose run effects using complete
  exact ⟨returnEquiv run (fun b => (effects b).1), effects⟩

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionReadback

/-!
# What each substituted consumer reads

A received bit is the value from the endpoint's actual initialized link. A local
data bit comes directly from its source address and a local shared bit is the single
chosen value at that offset. The readback proof covers coincident destinations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM
open scoped Classical

variable {w : ℕ}

/-- The addresses written by one role at the current within-range offset. -/
def Role.writes (mode : Role) (s : Bank w) (a : ℕ) : Prop :=
  match mode with
  | .sharedHere => a = (s 13+s 16).val ∨ a = (s 14+s 16).val
  | .dataHere | .receiveB => a = (s 14+s 16).val
  | .receiveA => a = (s 13+s 16).val
  | .sendData => False

/-- Value delivered to a consumer. In the origin-only role the source is checked against
its physical link and there is no consumer in this row. -/
def Role.payload (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) (b : Bool) : Word w :=
  match mode with
  | .sharedHere => if b then s 1 else s 2
  | .dataHere | .sendData => m (s 12+s 16).val
  | .receiveA => m (endpointNat 10 pub s m)
  | .receiveB => m (endpointNat 9 pub s m)

/-- The complete addressed update, including every untouched memory word. -/
theorem Role.output_at (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    (b : Bool) (a : ℕ) :
    mode.output pub s m b a = if mode.writes s a then mode.payload pub s m b else m a := by
  cases mode <;> simp only [Role.output,Role.writes,Role.payload,write,Function.update_apply]
  all_goals split_ifs <;> simp_all

/-- The addressed consumer receives the value computed at the nominated bit offset. Later
offsets preserve it whenever they do not write that same address. -/
theorem rangeMemory_readback (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    (bits : ℕ → Bool) {a j k : ℕ} (hj : j < k)
    (hit : mode.writes (Function.update s 16 (Fin.ofNat _ j)) a)
    (later : ∀ i, j < i → i < k → ¬ mode.writes (Function.update s 16 (Fin.ofNat _ i)) a) :
    rangeMemory mode pub s m bits k a =
      mode.payload pub (Function.update s 16 (Fin.ofNat _ j)) (rangeMemory mode pub s m bits j) (bits j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [rangeMemory,Role.output_at]
    by_cases h : j=k
    · subst k; rw [ite_eq_left hit]
    · have hlt : j < k := by omega
      rw [ite_eq_right (later k hlt k.lt_succ_self)]
      exact ih hlt fun i hi hi' => later i hi (hi'.trans k.lt_succ_self)

/-- Readback from the canonical memory transform of a whole selected row. -/
theorem Range.readback (row : Range w) (self : Word w) (pub : Arg → Word w) (m : Memory w)
    (bits : ℕ → Bool) {mode : Role} (hs : row.selected self = some (some mode))
    {a j : ℕ} (hj : j < row.width.val)
    (hit : mode.writes (Function.update (row.bank self) 16 (Fin.ofNat _ j)) a)
    (later : ∀ i, j < i → i < row.width.val →
      ¬ mode.writes (Function.update (row.bank self) 16 (Fin.ofNat _ i)) a) :
    row.apply self pub m bits a =
      mode.payload pub (Function.update (row.bank self) 16 (Fin.ofNat _ j))
        (rangeMemory mode pub (row.bank self) m bits j) (bits j) := by
  rw [Range.apply,hs]
  exact rangeMemory_readback _ _ _ _ _ hj hit later

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAMStage

/-!
# Unpacking residue advice supplied as distributed literal bits

Frame fields 28, 19, 29 and 30 supply the dense input-bit base, packed
output base, number of words and physical word width. The first six
decoded words are loaded into registers 32–37 using individual probes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM VPVNP.BooleanTranscript RoutingISA

/-- Load a shared frame word through register 47, using 60 as address scratch. -/
def readField (dst : Reg) (f : Word 8) : Code := .block [
  .constant 60 f, .binary .add 60 47 60, .load dst 60]

/-- Complete register initialization for the existing ordinary bit-packing routine. -/
def packRegisters : Code := .block [
  readField 50 28, readField 53 19, readField 51 29, readField 52 30,
  .copy 48 53, .constant 63 1]

/-- Get the public frame address before reading any shared header word. -/
def beginPack : Code := .seq (.publicWord 47 0) packRegisters

/-- Load one decoded operand, retaining the pointer to the next operand. -/
def operand (r : Reg) : Code := .seq (.load r 48) (.binary .add 48 48 63)

/-- Read the six operands from the front of the packed literal data. -/
def loadHeader : Code := .block [operand 32, operand 33, operand 34, operand 35, operand 36, operand 37]

/-- Before entry evaluation the team runs only fixed finite operations. -/
def prepare : Code := .seq beginPack (.seq DiagonalTallyBits.pack (.seq loadHeader gather))

/-- The complete staged reader, including its residue query's final true-bit guard. -/
def stagedReader : Code := .seq prepare reader

variable {w u v k : ℕ}

/-- Physical memory frame operands for the packed, delivered bit payload. -/
def packFrame (pub : Arg → Word w) (m : Memory w) (dense start count : ℕ) : Prop :=
  let b := (pub 0).val
  m (b+28) = word w dense ∧ m (b+19) = word w start ∧
    m (b+29) = word w count ∧ m (b+30) = word w w

/-- Read the four actual physical frame words and preserve the packed base
for the next stage. This takes fifteen instructions on any starting bank. -/
theorem beginPack_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (dense start count : ℕ) (h : packFrame pub m dense start count)
    (hb : (pub 0).val+30 < 2^w) :
    ∃ z, Exact pub mac beginPack s m [] 15 z m ∧ z 50 = word w dense ∧ z 53 = word w start ∧
      z 51 = word w count ∧ z 52 = word w w ∧ z 63 = 1 ∧ z 48 = word w start := by
  let t := Function.update s (47 : Reg) (pub 0)
  let e := effect false t m packRegisters
  have hpub : Exact pub mac (.publicWord 47 0) s m [] 1 t m :=
    ⟨[tick w],Runs.localStep _ rfl rfl,by simp [TraceOK,tick]⟩
  have htrace : TraceOK e.trace [] 14 := by simp [e,packRegisters,readField,Code.block,effect,TraceOK,tick]
  have hrest : Exact pub mac packRegisters t m [] 14 e.bank m :=
    ⟨_,effect_runs pub mac false t m packRegisters (by decide),htrace⟩
  refine ⟨e.bank,hpub.seq hrest,?_⟩
  rcases h with ⟨h₀,h₁,h₂,h₃⟩
  have val (n : ℕ) (hn : n ≤ 30) :
      ((pub 0) + word w n).val = (pub 0).val + n := by
    have hv := word_val w n (by omega)
    change ((pub 0).val + (word w n).val) % 2^w = _
    rw [hv,Nat.mod_eq_of_lt (by omega)]
  simp only [e,packRegisters,readField,Code.block,effect]
  simp [BinaryOp.eval, t, Function.update]
  change m ((pub 0)+word w 28).val = _ ∧ m ((pub 0)+word w 19).val = _ ∧
    m ((pub 0)+word w 29).val = _ ∧ m ((pub 0)+word w 30).val = _ ∧ _ ∧ _
  rw [val 28 (by decide),val 19 (by decide),val 29 (by decide),val 30 (by decide)]
  refine ⟨h₀,h₁,h₂,h₃,rfl,?_⟩
  change m ((pub 0)+word w 19).val = _
  rw [val 19 (by decide)]; exact h₁

/-- Directly reading the six known header words yields precisely the register
frame accepted by the generic native entry evaluator. -/
theorem loadHeader_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (start : ℕ) (d : Frame)
    (hp : s 48 = word w start) (hone : s 63 = 1) (hf : start+5 < 2^w)
    (h : Words m start (headerWords w d)) :
    ∃ z, Exact pub mac loadHeader s m [] 12 z m ∧ d.loaded z := by
  let e := effect false s m loadHeader
  refine ⟨e.bank,⟨e.trace,effect_runs pub mac false s m loadHeader (by decide),?_⟩,?_⟩
  · simp [e,loadHeader,operand,Code.block,effect,TraceOK,tick]
  · have atField (n : ℕ) (hn : n<6) := h ⟨n,hn⟩
    have step (a : ℕ) : word w a+1 = word w (a+1) := (word_add w a 1).symm
    simp only [Frame.loaded,e,loadHeader,operand,Code.block,effect]
    simp [BinaryOp.eval, Function.update, hp,hone,step,-word_add,Nat.add_assoc]
    simp only [word_val w start (by omega),word_val w (start+1) (by omega),
      word_val w (start+2) (by omega),word_val w (start+3) (by omega),
      word_val w (start+4) (by omega),word_val w (start+5) hf]
    exact ⟨atField 0 (by decide),atField 1 (by decide),atField 2 (by decide),
      atField 3 (by decide),atField 4 (by decide),atField 5 (by decide)⟩

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteWideBoot

/-! # Deinterleaving the first finite-field startup frame for any batch size

The small-batch proof needs the 81 extended-frame words even when there is
only one processor in a team. Three initialized boot-frame fields suffice to
read the occupied bits in consecutive literal stripes. The width is computed
from the actual bit count and processor count by one division.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteBoot

open GeometryAdvice RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Number of occupied positions per processor, allowing a final partial stripe. -/
def width (count processors : ℕ) := (count-1)/processors + 1

/-- At every positive team size, all bits fit, including the entire frame
on the single processor when the batch size is one. -/
theorem capacity (count processors : ℕ) (hp : 0 < processors) : count ≤ processors * width count processors := by
  have h : (count-1)/processors < width count processors := Nat.lt_succ_self _
  have hh := (Nat.div_lt_iff_lt_mul hp).mp h
  rw [Nat.mul_comm] at hh
  omega

/-- Any interval large enough in aggregate also fits the rounded local stripe. -/
theorem width_le {count processors bound : ℕ} (hc : 0 < count) (hp : 0 < processors)
    (h : count ≤ processors*bound) : width count processors ≤ bound := by
  unfold width
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  rw [Nat.mul_comm]
  omega

/-- The literal address, bit count, and dense destination from the original
31-word boot frame. The memory word length fixes the serialized field length. -/
def bootStripe (a : AdviceLayout) (f : BroadcastFrame) (words : ℕ) : Stripe :=
  ⟨a.offset,width a.count f.processors,a.dst,words⟩

/-- Compute the real stripe width, processor stride, and loop bounds solely
from initial frame fields 1–4 and 26–28. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 17 2,
  readFrame 2 62 63 1,readFrame 3 62 63 2,readFrame 4 62 63 3,readFrame 5 62 63 4,
  readFrame 6 62 63 26,readFrame 12 62 63 27,readFrame 8 62 63 28,
  .binary .sub 11 2 1,.binary .mul 11 11 5,.binary .mul 16 4 17,.binary .add 11 16 11,
  .binary .sub 7 12 1,.binary .div 7 7 3,.binary .add 7 7 1,.copy 13 0]

/-- The fixed all-batch startup loop uses the same native bit-copy table as the
later geometry reader, at its own initialized frame addresses. -/
def readWideLiteralAdvice : Code := .seq setup (.whileLt 13 12 copyStripeBit)

private theorem read_fit {w : ℕ} (d : Reg) (field : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) : (readFrame d 62 63 field).safeReadOnly w pub mem s ↔ pub 0 + field.val < 2^w := by
  simp (config := { decide := true }) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits]
  omega

/-- Actual startup instructions set the bit-copy loop registers. The computation
needs no previously installed extended-frame word. -/
theorem setup_run {w : ℕ} (a : AdviceLayout) (f : BroadcastFrame) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (frame : f.At (readings pub) (readings m)) (layout : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (hc : 0 < a.count) (bound : a.dst + a.count < 2^w) :
    ∃ es t, Runs pub mac setup s m es t m ∧ traceCost es ≤ setup.slots ∧
      readings t 1 = 1 ∧ readings t 6 = a.offset ∧ readings t 7 = width a.count f.processors ∧
      readings t 8 = a.dst ∧ readings t 11 = f.stride ∧ readings t 12 = a.count ∧ readings t 13 = 0 := by
  obtain ⟨_,R,procs,lit,link,_,_⟩ := frame
  obtain ⟨o,count,dest⟩ := layout
  have room : readings pub 0 + 31 < 2^w := fit.frame.trans_lt ((Nat.le_add_right f.dst f.header).trans_lt fit.out)
  have sr : 2*f.literal+(f.teams-1)*f.link < 2^w :=
    (Nat.le_mul_of_pos_left f.stride fit.procs).trans_lt (fit.input.trans_lt (pub 0).isLt)
  have hw : w ≠ 0 := by rintro rfl; simp at room
  have widthFit : (a.count-1)/f.processors + 1 < 2^w := by
    have h := Nat.div_le_self (a.count-1) f.processors
    omega
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [setup,Code.block,Code.safeReadOnly,Code.evalNat,
      read_fit,readFrameFixed,addressOpFits,addressOp,R,procs,lit,link,count,hw]
    have := fit.three
    have := fit.procs
    omega
  obtain ⟨es,z,run,ct,hz⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨es,z,run,ct,?_⟩
  rw [hz]
  simp (config := {decide := true}) [setup,Code.block,Code.evalNat,readFrameFixed,addressOp,
    BroadcastFrame.stride,width,R,procs,lit,link,o,dest,count,Nat.mul_comm]

end FiniteBoot

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAMTyped

/-!
# Separate public query and private guess tapes for a named residue verifier

The gate record compiler absorbs the input numbering into the advice. Public
query pins and private guess pins occupy their own contiguous banks even
when the joint circuit's original numbering interleaves them.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BooleanTranscript VPVNP.BurstRAM RoutingISA
open scoped Classical

variable {Q G : Type*} [Fintype Q] [Fintype G] {w k : ℕ}

/-- The original joint numbering, followed by independent ordinal numbering of each input bank. -/
noncomputable def splitNumbering (Q G : Type*) [Fintype Q] [Fintype G] :
    Fin (Fintype.card (Q ⊕ G)) ≃ Fin (Fintype.card Q) ⊕ Fin (Fintype.card G) :=
  (Fintype.equivFin (Q ⊕ G)).symm.trans ((Fintype.equivFin Q).sumCongr (Fintype.equivFin G))

/-- Gate records specialized to the query and guess memory banks of the native machine. -/
noncomputable def typedCircuit (Q G : Type*) [Fintype Q] [Fintype G]
    (c : Circuit (Fin (Fintype.card (Q ⊕ G))) k) :
    Circuit (Fin (Fintype.card Q) ⊕ Fin (Fintype.card G)) k :=
  relabelCircuit (splitNumbering Q G) c

/-- Independent pin numberings compute the original verifier on the original named pins. -/
theorem typedCircuit_eval (c : Circuit (Fin (Fintype.card (Q ⊕ G))) k)
    (x : Q → Bool) (y : G → Bool) :
    (typedCircuit Q G c).eval (Sum.elim (x ∘ (Fintype.equivFin Q).symm) (y ∘ (Fintype.equivFin G).symm)) =
      c.eval ((Sum.elim x y) ∘ (Fintype.equivFin (Q ⊕ G)).symm) := by
  rw [typedCircuit, relabelCircuit_eval]
  congr 1
  funext i
  obtain ⟨j,rfl⟩ := (Fintype.equivFin (Q ⊕ G)).surjective i
  cases j <;> simp [splitNumbering, Function.comp_def]

/-- Native event paths with the loaded query and three-word gate advice. -/
noncomputable def typedPaths (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (base advice : ℕ) (c : Circuit (Fin (Fintype.card (Q ⊕ G))) k) (x : Q → Bool)
    (s : Bank w) (m : Memory w) :=
  let C := typedCircuit Q G c
  Paths pub macros (initialBank s (frame base advice C))
    (initialMemory m base advice C (x ∘ (Fintype.equivFin Q).symm))

/-- Native paths count the accepting assignments to the original private
input bits; no permutation of their names changes the multiplicity. -/
theorem typed_count (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (base advice : ℕ) (c : Circuit (Fin (Fintype.card (Q ⊕ G))) k) (x : Q → Bool)
    (s : Bank w) (m : Memory w)
    (hfit : gateBase base (Fintype.card Q) (Fintype.card G) + k ≤ advice ∧ advice + 3*k < 2^w) :
    (Nat.card (typedPaths pub macros base advice c x s m) : ℤ) =
      ∑ y : G → Bool, if c.eval (Sum.elim x y ∘ (Fintype.equivFin (Q ⊕ G)).symm) then (1 : ℤ) else 0 := by
  classical
  let C := typedCircuit Q G c
  let x' := x ∘ (Fintype.equivFin Q).symm
  rw [typedPaths, native_count pub macros base advice C x' _ _ hfit (initialBank_loaded ..)
    (initialMemory_query m base advice C x' (by unfold gateBase at hfit; omega))
    (initialMemory_advice m base advice C x')]
  let e := (Fintype.equivFin G).arrowCongr (Equiv.refl Bool)
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  simp only [C, x', show e y = y ∘ (Fintype.equivFin G).symm from rfl, typedCircuit_eval]

/-- Once gate, input and word widths are polynomial in the parameter, the
complete reader cost (including serialization of all advice words as bits)
is polynomial with a fixed quadratic bound in their common majorant. -/
theorem polynomial_budget {k v w B : ℕ} (hg : k ≤ B) (hv : v ≤ B) (hw : w ≤ B) :
    ticks k v + adviceWords k * w ≤ 40*(B+1)^2 := by
  unfold ticks adviceWords
  have h₀ := Nat.mul_le_mul (show 3*k+6 ≤ 3*B+6 by omega) hw
  nlinarith

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.GeometryOutputModel

/-! # Geometry output addresses and word order

Geometry frames name bits from high to low. The literal output directory names the
validity wire first, then all word bits from low to high, as consumed by the packer.
The same gate valuation supplies both the validity check and the complete word array.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP VPVNP.BurstRAM GeometryFrameEncoding DiagonalResidueRAM

variable {σ : Type*} {o b w u v : ℕ}

/-- Output references grouped by word, in the order consumed by the RAM packer. -/
private def refChunks (t : Table σ o b) : List (List (Ref Bool σ t.size)) :=
  List.ofFn fun i => (List.ofFn (t.bit i)).reverse

/-- Read a geometry reference after executing the one shared gate program. -/
private def readBit (t : Table σ o b) (x : σ → Bool) (r : Ref Bool σ t.size) : Bool :=
  r.read id x (t.program.run x)

/-- The valid flag read by the native output guard. -/
def validBit (t : Table σ o b) (x : σ → Bool) : Bool := readBit t x t.valid

/-- Actual low-to-high output digits, with a separate list for each word. -/
def chunks (t : Table σ o b) (x : σ → Bool) : List (List Bool) :=
  (refChunks t).map (List.map (readBit t x))

@[simp] theorem chunks_length (t : Table σ o b) (x : σ → Bool) : (chunks t x).length = o := by
  simp [chunks,refChunks]

/-- Each chunk is the reverse of the named geometry wires for that word. -/
theorem chunk_eq (t : Table σ o b) (x : σ → Bool) (i : Fin o) :
    (chunks t x)[i.val]'(by simp) =
      (List.ofFn fun j => (t.bit i j).read id x (t.program.run x)).reverse := by
  simp [chunks,refChunks,readBit,List.map_reverse, List.map_ofFn, Function.comp_def]

/-- All output chunks have the frame's specified bit width, including width zero. -/
theorem chunk_width (t : Table σ o b) (x : σ → Bool) (bits : List Bool)
    (h : bits ∈ chunks t x) : bits.length = b := by
  obtain ⟨_,hr,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  simp

/-- Reversing the named wires changes an MSB-first word into its LSB-first
representation with the identical natural value. -/
theorem value_reverse_ofFn (bits : Fin b → Bool) :
    TapeWord.value (List.ofFn bits).reverse = ParseBatchSort.value bits := by
  induction b with
  | zero => simp [TapeWord.value,ParseBatchSort.value]
  | succ b ih =>
    rw [List.ofFn_succ,List.reverse_cons,TapeWord.value_append,ParseBatchSort.value,ih]
    simp [TapeWord.value, Nat.mul_comm, Nat.add_comm]

/-- The packed RAM word has the same numerical value as the original geometry word. -/
theorem chunk_value (t : Table σ o b) (x : σ → Bool) (i : Fin o) :
    TapeWord.value ((chunks t x)[i.val]'(by simp)) =
      ParseBatchSort.value (fun j => (t.bit i j).read id x (t.program.run x)) := by
  rw [chunk_eq,value_reverse_ofFn]

/-- On a compiled geometry frame this is exactly the validity flag of the original circuit. -/
theorem compiled_valid {τ : Type*} [Fintype σ] (f : VerifierNetwork.Frame σ (Outputs o b))
    (pins : σ → τ ⊕ Bool) (x : τ → Bool) :
    validBit (compile f pins) x = f.eval (fun j => (pins j).elim x id) (.inr ()) :=
  valid_eval f pins x

/-- The packed output of a compiled frame gives its original MSB-first numerical word. -/
theorem compiled_chunk_value {τ : Type*} [Fintype σ] (f : VerifierNetwork.Frame σ (Outputs o b))
    (pins : σ → τ ⊕ Bool) (x : τ → Bool) (i : Fin o) :
    TapeWord.value ((chunks (compile f pins) x)[i.val]'(by simp)) =
      ParseBatchSort.value (fun j => f.eval (fun a => (pins a).elim x id) (.inl (i,j))) := by
  rw [chunk_value]
  exact congrArg ParseBatchSort.value (funext fun j => bit_eval f pins i j x)

/-- Address/bit pairs expected by the native indirect-gather loop, excluding the validity flag. -/
def outputPairs (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b) (x : Fin u ⊕ Fin v → Bool) :
    List (ℕ × Bool) :=
  (refChunks t).flatten.map fun r => (address base r, readBit t x r)

/-- Literal address table. Its contents depend only on the compiled circuit and its base. -/
def referenceWords (w base : ℕ) (t : Table (Fin u ⊕ Fin v) o b) : List (Word w) :=
  word w (address base t.valid) :: (refChunks t).flatten.map (word w ∘ address base)

private theorem ref_count (t : Table σ o b) : (refChunks t).flatten.length = o*b := by
  rw [List.length_flatten]
  simp [refChunks, List.map_ofFn, Function.comp_def,List.ofFn_const]

@[simp] theorem referenceWords_length (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b) :
    (referenceWords w base t).length = o*b+1 := by simp only [referenceWords,List.length_cons,List.length_map,ref_count]

@[simp] theorem outputPairs_length (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u ⊕ Fin v → Bool) : (outputPairs base t x).length = o*b := by
  simp only [outputPairs,List.length_map,ref_count]

/-- The bit stream gathered through the directory is the concatenation of the packed chunks. -/
theorem outputPairs_bits (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b) (x : Fin u ⊕ Fin v → Bool) :
    (outputPairs base t x).map Prod.snd = (chunks t x).flatten := by
  simp only [outputPairs,List.map_map, Function.comp_def, List.map_flatten, chunks]

/-- Every selected output points into the finite valuation bank, including repeated references. -/
theorem outputPairs_address_lt (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u ⊕ Fin v → Bool) (p : ℕ × Bool) (hp : p ∈ outputPairs base t x) :
    p.1 < gateBase base u v + t.size := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
  exact address_lt base r

/-- The actual literal words and the gate-memory invariant supply the guard operand and
the complete indirect address/bit stream required by the native output reader. -/
theorem references_loaded (base ptr : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u → Bool) (y : Fin v → Bool) (m : Memory w)
    (advice : Words m ptr (referenceWords w base t))
    (run : Knows base x y (t.program.run (Sum.elim x y)) m)
    (fit : gateBase base u v + t.size ≤ 2^w) :
    m ptr = word w (address base t.valid) ∧
      m (address base t.valid) = wordBit w (validBit t (Sum.elim x y)) ∧
      sourcesAt m (ptr+1) (outputPairs base t (Sum.elim x y)) := by
  change Words m ptr ([word w (address base t.valid)] ++ _) at advice
  obtain ⟨first,rest⟩ := advice.append
  refine ⟨by simpa using first ⟨0, by simp⟩,run t.valid,?_⟩
  apply sourcesAt_of_words
  · simpa only [outputPairs,List.map_map,Function.comp_def,List.length_singleton] using rest
  · intro pair hp
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨(address_lt base r).trans_le fit, run r⟩

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamContractionWireChecks

/-! # Unique physical interior bits for a fixed chronological path and register handoffs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Wires

open VPVNP BurstRAM RAMTape RAMSerialization
open TeamTapeSorting TeamTapeInputRoute.Verify
open scoped Classical
attribute [local instance] TeamTapeSorting.portDecidableEq

variable {r k w e W : ℕ}

/-- Checking the primary and all present padding blocks on their real owners is exactly
checking every virtual block once. -/
theorem allOwners_iff (hr : 0 < r) (hw : 2 ≤ W) (hc : 2^(Nat.clog 2 r)*2^e < 2^W)
    (a : Fields (Nat.clog 2 r) e W) (x : ℕ → Option (WordRecord W)) :
    (∀ j : Fin r, ownerValid hw hc a x (primary j) (secondary j)) ↔
      ∀ v, valid hw hc a x v := by
  constructor
  · intro checks v
    let j := TeamSorting.owner hr v
    rcases (owned_iff hr j v).mp rfl with h | h
    · rw [h]; exact (checks j).1
    · exact (checks j).2 v h
  · intro checks j; exact ⟨checks _,fun v _ => checks v⟩

/-- Fixed-length canonical shared register assignment, retaining every bit of each
internal successor frame. -/
def frameAssignment (frames : Fin (r-1) → TeamTapeHandoff.Frame w k) (j : Fin (r-1))
    (i : Fin (frameWidth k w)) : Bool := (frames j).bits[i.val]'((frames j).bits_length.symm ▸ i.isLt)

/-- Every real successor frame is read in its original bit order, with no unused bits. -/
theorem frameAssignment_bits (frames : Fin (r-1) → TeamTapeHandoff.Frame w k) (j : Fin (r-1)) :
    List.ofFn (frameAssignment frames j) = (frames j).bits := by
  apply List.ext_getElem
  · simp [frameWidth,TeamTapeHandoff.Frame.bits_length]
  · intro i hi hj; rw [List.getElem_ofFn]; rfl

/-- The unique successor-frame assignment and the accepted physical sorting fields
together determine exactly one full assignment on the paper's interior wire indices.
Conversely the local memory checks force the old words, including old words on writes. -/
theorem unique_interior_iff (hr : 0 < r) (hw : 2 ≤ W) (hc : 2^(Nat.clog 2 r)*2^e < 2^W)
    (frames : Fin (r-1) → TeamTapeHandoff.Frame w k) (rows : Fin r → List (TeamRecords.Record (Word W)))
    (hf : ∀ j, ∀ z ∈ rows j, ProbeFits z) (hfit : ∀ j, 2*(rows j).length ≤ 4*2^e)
    {actions : List (TeamRecords.Access (Word W))} {records : List (TeamRecords.Record (Word W))}
    (hmatches : TeamRecords.Matches actions records) (timed : TeamRecords.Timed actions)
    (perm : records.Perm (List.ofFn rows).flatten) :
    let x := rowInput e (padRows fun j => packRow (rows j) (hf j))
    (∃! links : Edge r k w e W → Bool,
      (∀ j, List.ofFn ((edgeEquiv links).1 j) = (frames j).bits) ∧
      ∀ j, ownerValid hw hc (edgeEquiv links).2 x (primary j) (secondary j)) ↔
      records = TeamRecords.transcript (fun _ => 0) actions := by
  intro x
  let T := siteBudget (Nat.clog 2 r) e W
  let Good (a : Fields (Nat.clog 2 r) e W) := ∀ v, program.body.count (fun _ _ => 0) T (siteInput hw a v x) = 1
  have hs : (∃! a, Good a) ↔ records = TeamRecords.transcript (fun _ => 0) actions :=
    existsUnique_rowBits hw hc rows hf hfit hmatches timed perm T le_rfl
  have hg (a : Fields (Nat.clog 2 r) e W) : Good a ↔ ∀ j, ownerValid hw hc a x (primary j) (secondary j) := by
    rw [allOwners_iff hr]
    apply forall_congr'
    intro v
    have eq := (program_spec hw hc a v x T le_rfl).1 (fun _ _ => 0)
    rw [eq]
    change (@ite ℕ (valid hw hc a x v) (Classical.propDecidable _) 1 0 = 1) ↔ _
    simp
  let F := frameAssignment frames
  have hframe (links : Edge r k w e W → Bool) :
      (∀ j, List.ofFn ((edgeEquiv links).1 j) = (frames j).bits) ↔ (edgeEquiv links).1 = F := by
    constructor
    · intro h; funext j
      exact List.ofFn_injective ((h j).trans (frameAssignment_bits frames j).symm)
    · intro h j; rw [h]; exact frameAssignment_bits frames j
  rw [← hs]
  constructor
  · rintro ⟨links,hl,unique⟩
    refine ⟨(edgeEquiv links).2,(hg _).mpr hl.2,?_⟩
    intro a ha
    let other := edgeEquiv.symm (F,a)
    have eq : edgeEquiv other = (F,a) := edgeEquiv.apply_symm_apply _
    have hother := unique other ⟨(hframe other).mpr (congrArg Prod.fst eq),
      (hg _).mp (by rwa [eq])⟩
    exact (congrArg Prod.snd eq).symm.trans (congrArg (fun z => (edgeEquiv z).2) hother)
  · rintro ⟨a,ha,unique⟩
    let links := edgeEquiv.symm (F,a)
    have eq : edgeEquiv links = (F,a) := edgeEquiv.apply_symm_apply _
    refine ⟨links,⟨(hframe links).mpr (congrArg Prod.fst eq),(hg _).mp (by rwa [eq])⟩,?_⟩
    intro other ho
    apply edgeEquiv.injective
    rw [eq]
    exact Prod.ext ((hframe other).mp ho.1) (unique _ ((hg _).mpr ho.2))

end TeamContraction.Wires

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteConsistencySchedules

/-!
# Finite schedule uniqueness and soundness

At any positive processor count the complete finite array of charged blocks and
outgoing frames is uniquely determined by the path if the explicit capacities
suffice. Conversely, a successful array starting from the public live registers
recovers the locally accepting native path without a supplied native-run premise.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamLocalClock

variable {w p r k a teams : ℕ}

/-- A complete finite-PC checked schedule from the public live state recovers its
native local accepting path, by concatenating checked rows across their shared
register frames. At least one row is required. -/
theorem ChargedRows.local_initial {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {start : TeamOpcode.State w p r}
    {rows : List (List (TeamRAM.Event w))} {frames : List (Frame w r)}
    (hs : ChargedRows P pub lib H limit cap (initial (packed w start.pc.val) start.reg) rows frames)
    (fits : p ≤ 2^w) (ne : rows ≠ []) :
    TeamRAM.Local (P.fetch pub lib) start rows.flatten :=
  hs.local_live fits ne

private def array {α : Type*} (xs : List α) (size : xs.length = teams) (i : Fin teams) : α :=
  xs[i.val]'(size.symm ▸ i.isLt)

private theorem ofFn_array {α : Type*} (xs : List α) (size : xs.length = teams) :
    List.ofFn (array xs size) = xs := by
  apply List.ext_getElem (by simp [size])
  intro i h₁ h₂; simp [array]

/-- The exact finite hypotheses of the greedy decomposition suffice for one and only
one array of actual charged rows and outgoing frames. The final processor has the
canonical accepted status at the exact total tick count. -/
theorem existsUnique_schedule (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w) (fits : p ≤ 2^w) (hr : 0 < teams)
    (start : TeamOpcode.State w p r) (es : List (TeamRAM.Event w))
    (path : TeamRAM.Local (P.fetch pub lib) start es) (bound : ∀ e ∈ es, e.action.extra ≤ cap.val)
    (time : cost es ≤ limit.val) (capacity : cost es ≤ teams*(H.val-cap.val)) :
    ∃! rows : (Fin teams → List (TeamRAM.Event w)) × (Fin teams → Frame w r),
      (List.ofFn rows.1).flatten = es ∧
      ChargedRows P pub lib H limit cap (initial (packed w start.pc.val) start.reg) (List.ofFn rows.1) (List.ofFn rows.2) ∧
      (List.ofFn rows.2).getLast? = some (.accepted (packed w (cost es))) := by
  obtain ⟨bs,⟨hb,hf,hg⟩,hu⟩ := Team.existsUnique_teamBlocks (fun e : TeamRAM.Event w => e.action.extra)
    H.val cap.val teams es bound capacity
  let input := initial (packed w start.pc.val) start.reg
  let src := Model.wordFetch P pub lib
  have wordPath := (local_encode P pub lib fits start es).mpr path
  obtain ⟨fs,hc,hlen,hend⟩ := exists_chain src (Model.encode start) 0 limit input (Or.inl rfl)
    bs (hf ▸ wordPath) (by simpa only [hf, Fin.val_zero, Nat.zero_add] using time)
  have nonempty : bs ≠ [] := by rintro rfl; simp at hb; omega
  have hrow := (chargedRows_iff P pub lib H limit cap fits start bs fs (hf ▸ path)
    (fun e he => bound e (hf ▸ he)) (hf ▸ time)).mpr ⟨hg,hc⟩
  have hlast : fs.getLast? = some (.accepted (packed w (cost es))) := by simpa only [hf, Fin.val_zero, Nat.zero_add] using hend nonempty
  let rb := array bs hb
  let rf := array fs (hlen.trans hb)
  have eb : List.ofFn rb = bs := ofFn_array bs hb
  have ef : List.ofFn rf = fs := ofFn_array fs (hlen.trans hb)
  refine ⟨(rb,rf),?_,?_⟩
  · simpa only [eb,ef] using And.intro hf (And.intro hrow hlast)
  · rintro ⟨blocks,out⟩ ⟨flat,checked,_⟩
    obtain ⟨maximal, chain⟩ := checked.spec fits (fun e he => bound e (flat ▸ he))
    have eql := hu (List.ofFn blocks) ⟨List.length_ofFn,flat,maximal⟩
    rw [eql] at chain
    have eqf := chain_unique src limit chain hc
    exact Prod.ext (List.ofFn_injective (eql.trans eb.symm)) (List.ofFn_injective (eqf.trans ef.symm))

end TeamSite

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteChunkRun

/-! # Exact physical replay of every guarded processor chunk -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape TeamPrivateFragment TeamRAM
open BurstRAM (Word)
open RAMSerialization (WordRecord)

variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}

/-- The complete chronological native block replays from the actual register, countdown
and record bank. Every subsequent continuation receives the untouched suffix of choice
bits and the unmodified order of the accumulated typed sorter slots. -/
theorem Chunk.run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (fuel : ℕ) (pub : Fin k → Word w) {s last : TeamOpcode.State w p r} {c fin : Window w}
    {es : List (Event w)} (chunk : Chunk (P.fetch pub (fun j => (lib j).eval fuel)) s c es last fin)
    (sg : Option Bool) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g))) (rest : List Bool)
    (safe : c.Safe) (clock : base ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs base)
    (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ n out, n ≤ Work.chunkBudget w m g fuel es ∧
      StackRuns (replay (Loop.code P lib)) n (.clock sg (.enter s.pc),chunkBits es++rest) base
        (.clock (chunkSign sg es) (.enter last.pc),rest) out ∧
      Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) out ∧
      out ∘ Port.clock = fin.bank pub last ∧
      (rs++chunkSlots (c.elapsed.val+1) es).length + 2*fin.block.val ≤ 4*H := by
  induction chunk generalizing sg rs base with
  | nil =>
    refine ⟨0,base,le_rfl,.nil ..,?_,clock,?_⟩ <;> simpa only [chunkSlots,TeamEventRecords.historySlots,List.append_nil]
  | @cons s c e next es last fin act go fits cap later ih =>
    obtain ⟨n,b,hn,first,hb,cb,room⟩ := event_run P lib fuel pub s next c sg e rs base
      (chunkBits es++rest) safe fits cap act go clock ready space
    obtain ⟨_,_,time,hs⟩ := c.charged_values e.action.extra safe fits
    obtain ⟨t,out,ht,tail,ready',bank',space'⟩ := ih (Loop.times sg (signBit e.sign)) _ b hs cb hb room
    have stamp : (c.charge e.action.extra).elapsed.val + 1 = c.elapsed.val+1+(1+e.action.extra) := by omega
    refine ⟨n+t,out,Nat.add_le_add hn ht,?_,?_,bank',?_⟩
    · simpa only [chunkBits, List.flatMap_cons, List.append_assoc, chunkSign, List.foldl_cons] using first.trans tail
    · simpa only [chunkSlots,TeamEventRecords.historySlots, stamp, List.append_assoc] using ready'
    · simpa only [chunkSlots,TeamEventRecords.historySlots, stamp, List.append_assoc] using space'

end TeamSite

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteSupplyChunk

/-! # Equivalence of supplied executions and guarded native chunks

The local native path conditions suffice to recover the actual supplied execution
when its finite spelling and terminal guard agree. A native private choice count
is bounded by its continuing transition count; an ordinary binary branch uses
one bit. Both bounds include paths of zero signed contribution.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape BurstRAM TeamSiteEvents TeamSiteChoices TeamTapeHandoff

variable {Q Γ : Type} {w p r k a m g : ℕ} {P : TeamOpcode.Program p r k a}
  {pub : Fin k → Word w} {lib : Fin a → Macro Q Γ m g} {fuel : ℕ}
  {s last : TeamOpcode.State w p r} {c fin : Window w} {supply : Supply}
  {es : List (TeamRAM.Event w)} {verdict : Verdict}

/-- Source action and countdown admission imply exactly the physical callback exit. -/
theorem admits_action (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (M : TeamOpcode.Macros w a) (s : TeamOpcode.State w p r) (c : Window w) (act : TeamTranscript.Action (Word w))
    (action : (P.fetch pub M s).action = some act) (cap : act.extra ≤ c.cap.val) (fits : c.Fits act.extra) :
    exit P pub s c = .callback (TeamOpcode.prepare P pub s).1 := by
  have charged : decision c.block.val c.global.val (opcodeBurst P s).val = .execute := by
    rw [opcodeBurst_eq P pub M s act action]
    exact (decision_execute_iff ..).mpr fits
  rw [exit, result_action P pub M s c act action cap, TeamLocalClock.Loop.afterGuard,charged]

/-- The terminal check on the remaining supply follows all complete event spellings. -/
theorem Run.stopped (h : Run P pub lib fuel s c supply es last fin verdict) :
    Run P pub lib fuel last fin (drop supply (chunkBits es).length) [] last fin verdict := by
  induction h with
  | accept t => exact .accept t
  | handoff t => exact .handoff t
  | rejectGuard t => exact .rejectGuard t
  | rejectCallback t failed reason =>
    simpa only [chunkBits,List.flatMap_nil,List.length_nil,drop_zero] using
      Run.rejectCallback (lib := lib) (fuel := fuel) t failed reason
  | @cons s c sup z es last fin verdict _ _ _ _ ih =>
    rw [drop_drop] at ih
    simpa only [chunkBits,List.flatMap_cons,List.length_append,Next.bits,eventBits] using ih

/-- Replay a locally valid chunk on any supply spelling all its events, with the
verified terminal check on the unread suffix. No extra RAM word guess is introduced. -/
theorem of_chunk (h : Chunk (P.fetch pub (macros lib fuel)) s c es last fin)
    (hp : Prefix supply (chunkBits es))
    (endRun : Run P pub lib fuel last fin (drop supply (chunkBits es).length) [] last fin verdict) :
    Run P pub lib fuel s c supply es last fin verdict := by
  induction h generalizing supply with
  | nil => simpa only [chunkBits,List.flatMap_nil,List.length_nil,drop_zero] using endRun
  | @cons s c e next es last fin action advance fits cap _ ih =>
    let z : Next w p r := ⟨e,next⟩
    obtain ⟨he,ht⟩ := (prefix_append supply z.bits (chunkBits es)).mp hp
    refine .cons (admits_action P pub _ s c _ action cap fits) ((decode_iff ..).mpr ⟨action,advance,cap,he⟩)
      fits (ih ht ?_)
    rw [drop_drop]
    simpa only [chunkBits,List.flatMap_cons,List.length_append,Next.bits,eventBits,z] using endRun

/-- Exact source description of every stopped processor execution, including rejection. -/
theorem run_iff_chunk : Run P pub lib fuel s c supply es last fin verdict ↔
    Chunk (P.fetch pub (macros lib fuel)) s c es last fin ∧ Prefix supply (chunkBits es) ∧
      Run P pub lib fuel last fin (drop supply (chunkBits es).length) [] last fin verdict :=
  ⟨fun h => ⟨h.chunk,h.prefix,h.stopped⟩, fun ⟨h,hp,terminal⟩ => of_chunk h hp terminal⟩

private theorem choices_le_steps {d n q t bs out u} {T : TeamPrivateTape.Table Q d}
    (run : TeamPrivateFragment.Run T n q t bs out u) : bs.length ≤ n := by
  induction run with
  | stop => rfl
  | one _ _ ih => omega
  | two _ _ _ ih => exact Nat.succ_le_succ ih

/-- The complete native choice block has at most the number of continuing private
transitions, or the one bit of an ordinary branch. The final native halt uses no bit. -/
theorem advance_choices_bound (lib : Fin a → Macro Q Γ m g) (fuel : ℕ)
    (b : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (bs : List Bool)
    (vs : List (Word w)) {next sign}
    (advance : (out.action (macros lib fuel) b).advance bs vs = some (next,sign)) :
    bs.length ≤ max 1 (fuel-1) := by
  cases out with
  | call j addr len pc =>
    change (if vs.length = _ then ((lib j).eval fuel vs bs).map _ else none) = _ at advance
    split at advance
    · obtain ⟨sg,eval,_⟩ := Option.map_eq_some_iff.mp advance
      obtain ⟨n,lt,out,u,run,_⟩ := ((lib j).eval_iff ..).mp eval
      have := choices_le_steps run
      omega
    · contradiction
  | sign =>
    cases bs <;> first | exact Nat.zero_le _ | contradiction
  | native cb =>
    cases cb <;> rcases bs with _ | ⟨b, _ | ⟨c,bs⟩⟩ <;>
      first | exact Nat.zero_le _ | exact le_max_left _ _ | contradiction

/-- Every event in a guarded chunk obeys the native binary choice clock. -/
theorem chunk_choices (h : Chunk (P.fetch pub (macros lib fuel)) s c es last fin) :
    ∀ e ∈ es, e.choices.length ≤ max 1 (fuel-1) := by
  induction h with
  | nil => simp
  | cons action advance fits cap tail ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rw [← TeamOpcode.prepare_action] at advance
      exact advance_choices_bound lib fuel _ _ _ _ advance
    · exact ih e he

/-- A complete processor spelling cannot be a proper prefix of a different stopped
history from the same initial state and window. -/
theorem Run.prefix_free (first : Run P pub lib fuel s c supply es last fin verdict)
    {otherSupply es' last' fin' verdict'} (other : Run P pub lib fuel s c otherSupply es' last' fin' verdict')
    (initial : (chunkBits es).IsPrefix (chunkBits es')) :
    es = es' ∧ last = last' ∧ fin = fin' ∧ verdict = verdict' := by
  obtain ⟨tail,h⟩ := initial
  have hp := other.prefix
  rw [← h] at hp
  exact (first.on_prefix otherSupply ((prefix_append ..).mp hp).1).determined other

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end
