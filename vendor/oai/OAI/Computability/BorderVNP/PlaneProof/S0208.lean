module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0200
public import OAI.Computability.BorderVNP.PlaneProof.S0182
public import OAI.Computability.BorderVNP.PlaneProof.S0156
public import OAI.Computability.BorderVNP.PlaneProof.S0000
public import OAI.Computability.BorderVNP.PlaneProof.S0137
public import OAI.Computability.BorderVNP.PlaneProof.S0065
public import OAI.Computability.BorderVNP.PlaneProof.S0174
public import OAI.Computability.BorderVNP.PlaneProof.S0102
public import OAI.Computability.BorderVNP.PlaneProof.S0046

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TransmissionSiteWiring

/-! # The signed contraction for the real team processor's instruction table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamTapeHandoff RoutingISA.Pins

variable {p reg k routines m g R r w a : ℕ} {Q Γ : Type} [Fintype Q]

/-- The public values and reserved literal bits of one physical installation. -/
structure SiteData (R r reg k w a : ℕ) where
  /-- Team-local public ISA operand bank. -/
  publicWords : Fin (R+1) → Fin k → Word w
  /-- Logical block tick cap H, supplied to the RAM meter independently of the sorting bucket. -/
  block : Word w
  /-- Public elapsed-tick cap. -/
  limit : Word w
  /-- Public burst-size cap. -/
  burst : Word w
  /-- The prescribed initial registers on each team's first processor. -/
  registers : Fin (R+1) → Fin reg → Word w
  /-- One distributed advice bit in the common literal position of each processor. -/
  advice : Fin (R+1) → Fin r → Bool
  /-- Remaining free literal bits, e.g. the local site descriptions. -/
  free : Fin (R+1) → Fin r → Fin a → Bool

variable (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- Public initial frame, including the actual entry PC and zero elapsed ticks. -/
def SiteData.start (u : Fin (R+1)) : Frame w reg :=
  initial (TeamTapeInputEmit.word w P.base.entry.val) (S.registers u)

/-- All free bits following the four compact input/record fields in one physical literal. -/
def SiteData.siteBits (n e : ℕ) (u : Fin (R+1)) (j : Fin r) :
    Fin (prefixCapacity r k reg w n+1+a) → Bool :=
  payloadBits (S.publicWords u) S.block S.limit S.burst (S.start P u)
    j e n (S.advice u j) (S.free u j)

/-- Bit budget for a physical interpreter prefix, including its actual serialized table. -/
def fitsWith (physical : UniversalMachine.Program) (reg k r w a R link n e : ℕ) : Prop :=
  entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link +
    Wires.innerWidth r reg w e (w+1) ≤ n

/-- Physical slots for an arbitrary fixed interpreter table and the stated RAM template.
The complete prefix of that very interpreter is part of the initialized memory. -/
noncomputable def wiringWith (physical : UniversalMachine.Program) (P : TeamOpcode.Program p reg k routines)
    (S : SiteData R r reg k w a) (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) :
    Wiring R r (cutWidth n+(setupWidth (w+1) n+(prefixCapacity r k reg w n+1+a))) d link
      (Wires.innerWidth r reg w e (w+1)) n (Wires.Edge r reg w e (w+1)) :=
  entryWiring physical (S.siteBits P n e) Wires.ownerSlots d link n (w+1) (2^e) fit

/-- The actual site table's program prefix and its three memory fields, together with
all owner handoff and sorting slots, fit in the common processor length. -/
def Fits (r w a R link n e : ℕ) : Prop :=
  entryStride (TeamSite.Processor.machine P lib) (w+1) n (prefixCapacity r k reg w n+1+a) R link +
    Wires.innerWidth r reg w e (w+1) ≤ n

/-- The contraction uses the concrete fixed processor program, the actual fixed-width owner
wiring, and all finite input and record parameters pinned in the literal itself. -/
noncomputable def wiring (d link n e : ℕ) (fit : Fits P lib r w a R link n e) :
    Wiring R r (cutWidth n+(setupWidth (w+1) n+(prefixCapacity r k reg w n+1+a))) d link
      (Wires.innerWidth r reg w e (w+1)) n (Wires.Edge r reg w e (w+1)) :=
  entryWiring (TeamSite.Processor.machine P lib) (S.siteBits P n e) Wires.ownerSlots d link n
    (w+1) (2^e) fit

/-- The interior stream presented by a real signed input consists of the two existing
register handoffs, the assigned virtual sorter streams and their fixed zero padding. -/
def ownerStream {e : ℕ} (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) : List Bool :=
  Wires.frameInput (Wires.edgeEquiv int).1 true j ++ Wires.frameInput (Wires.edgeEquiv int).1 false j ++
    TeamTapeInputRoute.ownerBits (Wires.edgeEquiv int).2 (Wires.primary j) (Wires.secondary j) ++
    List.replicate (Wires.innerWidth r reg w e (w+1) -
      (Wires.activeSlots j : List (Option (Wires.Edge r reg w e (w+1)))).length) false

set_option maxRecDepth 3000 in
/-- The complete physical word begins with the actual initialized RAM row and presents the
named owner frames and sorter exchange bits in the order used by the processor table. -/
theorem wordEqWith (physical : UniversalMachine.Program) (P : TeamOpcode.Program p reg k routines)
    (S : SiteData R r reg k w a) (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    List.ofFn (G.word pin ext int u j) = F.row j ++ ownerStream int j ++
      List.replicate (n-(entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link+
        Wires.innerWidth r reg w e (w+1))) false := by
  intro G F
  have h := G.word_processorFields u j pin ext int ibase hbase starbase
  change List.ofFn (G.word pin ext int u j) = F.row j ++
    List.ofFn (fun i => (Wires.ownerSlots j i).elim false int) ++ _ at h
  rw [Wires.ownerSlots_read] at h
  exact h

set_option maxRecDepth 3000 in
/-- The complete physical word begins with the actual initialized RAM row and presents the
named owner frames and sorter exchange bits in the order used by the processor table. -/
theorem word_eq (d link n e : ℕ) (fit : Fits P lib r w a R link n e) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) :
    let G := wiring P lib S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    List.ofFn (G.word pin ext int u j) = F.row j ++ ownerStream int j ++
      List.replicate (n-(entryStride (TeamSite.Processor.machine P lib) (w+1) n (prefixCapacity r k reg w n+1+a) R link+
        Wires.innerWidth r reg w e (w+1))) false :=
  wordEqWith (TeamSite.Processor.machine P lib) P S d link n e fit u j pin ext int ibase hbase starbase

set_option maxRecDepth 3000 in
/-- The real processor's empty-workspace entry reads the pinned public words and flags
from its residual literal, leaves the handoffs and sorter on the incident stack, and
initializes its buffer at the globally addressed start. All scratch remains as required
by the public-word and sorter decoders. -/
theorem entryReadyWith (physical : UniversalMachine.Program) (P : TeamOpcode.Program p reg k routines)
    (S : SiteData R r reg k w a) (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) (hw : 0 < w)
    (hH : 2^e ≤ n) (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    let data := F.row j
    let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
    let base := j.val*stride
    let pad := List.replicate (n-(stride+Wires.innerWidth r reg w e (w+1))) false
    let more := payload (S.publicWords u) S.block S.limit S.burst
      (S.start P u) j e n (S.advice u j) (S.free u j)
    2*(base+data.length) ≤ 2^(w+1) → 2*data.length ≤ 4*(2^e) →
    ∃ ticks out,
      ticks ≤ 46*n+19 + (3*(w+1)+9*Nat.clog 2 (n+1)+7*(2^e)+4) +
        (10*(w+1)+20*(2^e)+13 + TeamTapeInputEmit.budget (w+1) data.length) ∧
      TeamTapeInput.Entry.program.Runs ticks
        (Sum.elim (TeamTapeInput.initial (List.ofFn (G.word pin ext int u j))) (fun _ => [])) out ∧
      TeamTapeInputEmit.Ready (by omega : 2 ≤ w+1) (2^e) (base+data.length) []
        (TeamTapeInputEmit.records (w+1) base data)
        (out ∘ TeamTapeInput.Entry.setupPort ∘ TeamTapeInputEmit.Setup.Port.emit) ∧
      out (.inl (.cut .incident)) = ownerStream int j ∧
      out (.inr .start) = wordBits (TeamTapeInputEmit.word (w+1) base) ∧
      out (.inl (.peek .input)) = more ++ (F.exterior j).flatten ++ F.pins j ++ ownerStream int j ++ pad ∧
      out (.inl .bits) = [] ∧ out (.inl .high) = [] ∧ out (.inl .scratch) = [] ∧
      out (.inr .bucket) = List.replicate (2^e) true := by
  intro G F data stride base pad more room cap
  have result := entryWiring_start_full physical (S.siteBits P n e)
    Wires.ownerSlots d link n (w+1) (2^e) (by omega) hH fit u j pin ext int ibase hbase starbase room cap
  obtain ⟨ticks,out,clock,run,ready,inc,addr,peek,workspace⟩ := result
  have route : List.ofFn (fun i => (Wires.ownerSlots j i).elim false int) = ownerStream int j :=
    Wires.ownerSlots_read int j
  have moreEq : List.ofFn (S.siteBits P n e u j) = more := ofFn_payloadBits ..
  rw [route] at inc
  rw [route, moreEq] at peek
  exact ⟨ticks,out,clock,run,ready,inc,addr,peek,workspace⟩

set_option maxRecDepth 3000 in
/-- The real processor's empty-workspace entry reads the pinned public words and flags
from its residual literal, leaves the handoffs and sorter on the incident stack, and
initializes its buffer at the globally addressed start. All scratch remains as required
by the public-word and sorter decoders. -/
theorem entry_ready (d link n e : ℕ) (fit : Fits P lib r w a R link n e) (hw : 0 < w)
    (hH : 2^e ≤ n) (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) :
    let G := wiring P lib S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    let data := F.row j
    let stride := entryStride (TeamSite.Processor.machine P lib) (w+1) n (prefixCapacity r k reg w n+1+a) R link
    let base := j.val*stride
    let pad := List.replicate (n-(stride+Wires.innerWidth r reg w e (w+1))) false
    let more := payload (S.publicWords u) S.block S.limit S.burst
      (S.start P u) j e n (S.advice u j) (S.free u j)
    2*(base+data.length) ≤ 2^(w+1) → 2*data.length ≤ 4*(2^e) →
    ∃ ticks out,
      ticks ≤ 46*n+19 + (3*(w+1)+9*Nat.clog 2 (n+1)+7*(2^e)+4) +
        (10*(w+1)+20*(2^e)+13 + TeamTapeInputEmit.budget (w+1) data.length) ∧
      TeamTapeInput.Entry.program.Runs ticks
        (Sum.elim (TeamTapeInput.initial (List.ofFn (G.word pin ext int u j))) (fun _ => [])) out ∧
      TeamTapeInputEmit.Ready (by omega : 2 ≤ w+1) (2^e) (base+data.length) []
        (TeamTapeInputEmit.records (w+1) base data)
        (out ∘ TeamTapeInput.Entry.setupPort ∘ TeamTapeInputEmit.Setup.Port.emit) ∧
      out (.inl (.cut .incident)) = ownerStream int j ∧
      out (.inr .start) = wordBits (TeamTapeInputEmit.word (w+1) base) ∧
      out (.inl (.peek .input)) = more ++ (F.exterior j).flatten ++ F.pins j ++ ownerStream int j ++ pad ∧
      out (.inl .bits) = [] ∧ out (.inl .high) = [] ∧ out (.inl .scratch) = [] ∧
      out (.inr .bucket) = List.replicate (2^e) true :=
  entryReadyWith (TeamSite.Processor.machine P lib) P S d link n e fit hw hH u j pin ext int ibase hbase starbase

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.GeometryAdviceCharge

/-! # Accounting for the actual geometry packet and its native instructions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdviceRate

open VPVNP VPVNP.BurstRAM GeometryFrameEncoding GeometryAdvice
open TeamScales TeamContraction

/-- Packed word count: six operands, three words per gate, query addresses, the
validity reference, and one address per output bit. -/
def packetWords (k u o b : ℕ) := 6+3*k+u+(o*b+1)

/-- The serialized packet length in the actual literal bit representation. -/
theorem bits_length {u o b W : ℕ} (base start : ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (src : Fin u → ℕ) :
    (serialized (DiagonalResidueRAM.payload W base start t.circuit src ++
        GeometryOutput.referenceWords W base t)).length = packetWords t.size u o b*W := by
  simp [serialized_length,DiagonalResidueRAM.payload_length,packetWords]

/-- The combined native charge of literal-stripe reads, packet staging and output gathering. -/
def ticks (k u o b W : ℕ) :=
  beginStripe.slots + packetWords k u o b*W*(copyStripeBit.slots+1)+1 +
    GeometryAdvicePrepare.stageTicks u k (packetWords k u o b) W + GeometryOutput.ticks o b

/-- The live interpreter's cost, including serialization, is linear in the
number of wires times the machine word width. The upper bound permits the
four-gate AND/NOT expansion of each geometry frame gate. -/
theorem charge_le {g k u o b W : ℕ} (hk : k ≤ 4*g) (hb : 1 ≤ b) :
    ticks k u o b W + packetWords k u o b*W ≤ 3072*(g+u+o*b+1)*(W+1) := by
  let words := packetWords k u o b
  have hs := GeometryAdvicePrepare.stageTicks_le u k words W
  have ho := GeometryOutput.ticks_le o b
  have hinit : beginStripe.slots ≤ 100 := by decide
  have hbit : copyStripeBit.slots+1 = 10 := by decide
  have hrow : o ≤ o*b := Nat.le_mul_of_pos_right _ hb
  have hwords : words ≤ 12*(g+u+o*b+1) := by unfold words packetWords; omega
  have charge : ticks k u o b W + words*W ≤ 256*words*(W+1) := by
    unfold ticks
    change beginStripe.slots + words*W*(copyStripeBit.slots+1)+1 +
      GeometryAdvicePrepare.stageTicks u k words W + GeometryOutput.ticks o b + words*W ≤ _
    rw [hbit]
    have hu : u ≤ words := by unfold words packetWords; omega
    have hk' : k ≤ words := by unfold words packetWords; omega
    have hob : o*b ≤ words := by unfold words packetWords; omega
    have seven : 7 ≤ words := by unfold words packetWords; omega
    nlinarith
  calc
    _ ≤ 256*words*(W+1) := charge
    _ ≤ 256*(12*(g+u+o*b+1))*(W+1) := by gcongr
    _ = _ := by ring

/-- Both compact indices used in the site prefix fit the rounded physical address width. -/
theorem indexWidths {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    1 ≤ logWidth r n ∧ Nat.clog 2 (n+1) ≤ logWidth r n ∧ Nat.clog 2 r ≤ logWidth r n := by
  have he : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  rw [he]
  have hn' := Nat.le_mul_of_pos_right (2*n) hr
  have hr' := Nat.le_mul_of_pos_left r (by omega : 0 < 2*n)
  exact ⟨Nat.clog_pos (by decide) (by omega),
    Nat.clog_mono_right _ (by omega), Nat.clog_mono_right _ hr'⟩

/-- The actual program prefix, two input cuts, three startup fields, site metadata
and the separate residue-advice bit all lie in this initial interval. -/
theorem prefix_le (p : UniversalMachine.Program) (args regs W : ℕ) {r n : ℕ}
    (hr : 1 ≤ r) (hn : 1 ≤ n) :
    entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1) ≤
      (UniversalMachine.programPrefix p).length + (args+regs+12)*W + 12*logWidth r n+16 := by
  obtain ⟨_,h₁,h₂⟩ := indexWidths hr hn
  unfold entryLiteral cutWidth setupWidth ProcessorSlots.prefixCapacity TeamContraction.Wires.frameWidth
  nlinarith

end GeometryAdviceRate

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteConsistencyScale

/-! # Instantiating the team path bijection at the paper's exact clock and widths

A single sufficiently large input length works for every positive team size. The native
word width is a positive integral power of the rounded binary logarithm of the global
input capacity. The extra physical bit holds the paired-record phase ordinal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP TeamScales TeamContraction.Wires Filter
open BurstRAM (Word)

/-- Numerical range of every public field and physical block of the one-team path bijection. -/
structure Geometry (teams n p w H q T e : ℕ) : Prop where
  /-- Finite native program counter fits. -/
  pcs : p ≤ 2^w
  /-- Physical tags fit. -/
  width : 2 ≤ w+1
  /-- Charged local block length fits its logical word. -/
  blockWord : H < 2^w
  /-- Largest private burst fits its logical word. -/
  capWord : q < 2^w
  /-- Entire global tick cutoff fits its logical word. -/
  tickWord : T < 2^w
  /-- Every virtual sorter index fits the phase-extended width. -/
  sorter : 2^(Nat.clog 2 teams)*2^e < 2^(w+1)
  /-- All real local initialized memory words fit in the shared logical address space. -/
  header : teams*(3*H) ≤ 2^w
  /-- Physical slot allocation accommodates paired read/write records. -/
  rowCapacity : 2*H ≤ 2^e
  /-- The greedy charged schedule admits the entire native cutoff. -/
  schedule : T ≤ teams*(H-q)
  /-- Padded local sorter block parameter fits within processor input length. -/
  localSort : 2^e ≤ n

/-- All RAM and physical-sorter word hypotheses hold uniformly in the real team size at
the paper's exact rounded time, burst, local-block and polylogarithmic word widths. -/
theorem eventually_setupGeometry {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3/2) (p D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams →
      Geometry teams n p (logWidth teams n^(D+1)) (block ξ n) (width n (1/2))
        (ticks ξ teams n) (sortExponent (block ξ n)) := by
  filter_upwards [eventually_rpow_gap (show 1-ξ/3 < 1 by linarith) 4,
    eventually_ticks_fit hξ hξ', eventually_ge_atTop (max p 2)] with n sub schedule hn
  intro teams ht
  have hnpos : 0 < n := by omega
  let H := block ξ n
  let L := logWidth teams n
  let w := L^(D+1)
  have floor := Nat.floor_le (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (1-ξ/3))
  change (H : ℝ) ≤ (n : ℝ)^(1-ξ/3) at floor
  rw [Real.rpow_one] at sub
  have four : 4*H ≤ n := by exact_mod_cast (show 4*(H : ℝ) ≤ n by linarith)
  have pack := schedule teams ht
  change ticks ξ teams n < teams*(H-width n (1/2)) at pack
  have qlt : width n (1/2) < H := by
    by_contra! no
    rw [Nat.sub_eq_zero_of_le no, Nat.mul_zero] at pack
    omega
  have hL : L = Nat.clog 2 (2*n*teams) := by
    unfold L logWidth; rw [← Real.natCeil_logb_natCast]; norm_cast
  have scale : 2*n*teams ≤ 2^L := hL ▸ Nat.le_pow_clog (by decide) _
  have positive : 0 < L := by
    by_contra! hz
    have eq : L=0 := by omega
    rw [eq,pow_zero] at scale
    have := Nat.le_mul_of_pos_right (2*n) ht
    omega
  have lower : L ≤ w := by
    dsimp [w]; rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (pow_pos positive _)
  have bound := scale.trans (Nat.pow_le_pow_right (by decide : 0<2) lower)
  have big : n < 2^w := by have := Nat.le_mul_of_pos_right (2*n) ht; omega
  have dpad := TeamSorting.padding_lt_twice ht
  have epad := TeamSorting.padding_lt_twice (show 0<2*H by omega)
  have localSort : 2^sortExponent H ≤ n := by unfold sortExponent; omega
  change Geometry teams n p w H (width n (1/2)) (ticks ξ teams n) (sortExponent H)
  refine ⟨by omega, by omega, by omega, by omega,
    (TeamTapeHandoff.ticks_fit_word hξ.le hnpos ht).trans_le (Nat.pow_le_pow_right (by decide) lower),
    ?_,?_,Nat.le_pow_clog (by decide) _,pack.le,localSort⟩
  · calc
      2^Nat.clog 2 teams * 2^sortExponent H < (2*teams)*2^sortExponent H :=
        Nat.mul_lt_mul_of_pos_right dpad (Nat.two_pow_pos _)
      _ ≤ (2*teams)*n := Nat.mul_le_mul_left _ localSort
      _ = 2*n*teams := by ring
      _ ≤ 2^w := bound
      _ ≤ 2^(w+1) := Nat.pow_le_pow_right (by decide) (by omega)
  · calc
      teams*(3*H) ≤ teams*(2*n) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*n*teams := by ring
      _ ≤ 2^w := bound

/-- Concatenating all real header chunks respects their common per-processor input cap. -/
theorem header_length_le {teams B : ℕ} (input : Fin teams → List Bool) (fit : ∀ j, (input j).length ≤ B) :
    (List.ofFn input).flatten.length ≤ teams*B := by
  induction teams with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,Nat.succ_mul]
    have h := ih (fun j => input j.succ) (fun j => fit j.succ)
    have head := fit 0
    omega

/-- Supply the native machine, its actual input bits, and the private clock to the
verified path bijection with all numerical obligations discharged by the paper's geometry. -/
def Geometry.setup {teams n p w H q T e r k a : ℕ} (geo : Geometry teams n p w H q T e)
    (hr : 0 < teams) (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a)
    (start : TeamOpcode.State w p r) (privateClock : ℕ) (input : Fin teams → List Bool)
    (own : ∀ j, (input j).length ≤ 3*H) : Setup teams w p r k a e :=
  ⟨P,pub,lib,start,⟨H,geo.blockWord⟩,⟨T,geo.tickWord⟩,⟨q,geo.capWord⟩,privateClock,input,hr,geo.pcs,
    geo.width,geo.sorter,(header_length_le input own).trans geo.header,own,geo.rowCapacity,geo.schedule⟩

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteProcessorWeightRun

/-! # Exact field-valued private executions inside the physical validator

The compiled private routine is installed at the actual block, loop and callback
labels and the actual named work ports of the processor. Its original instruction
count and choice string are retained.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamPrivateTape TeamPrivateFragment
variable {Q Γ : Type} {p r k a m g : ℕ} {F : Type*} [Field F] [Fintype F]

/-- The private compiler ports, installed at the physical processor. -/
def ports : TeamPrivateInput.NativePort m g → TeamSite.Layout.Port r k (m*g) :=
  TeamSite.Layout.site ∘ TeamSite.privateTape

omit [Field F] [Fintype F] in
/-- Distinct work tapes remain distinct after every nested installation. -/
theorem ports_injective : Function.Injective (ports (r := r) (k := k) (m := m) (g := g)) :=
  TeamSite.Layout.site_injective.comp TeamSite.privateTape_injective

/-- Actual processor control of a private field execution, with all outer continuation
information and its current field accumulator. -/
def installed {P : TeamOpcode.Program p r k a} (last : Bool) (sg : Option Bool) (j : Fin a) (pc : Fin p)
    (s : FieldStack.ProductState (TeamPrivateCompiler.Control Q m g) F) :
    FieldStack.ProductState (Processor.Label P Q m g) F :=
  (.block (.loop last (.privateCall sg j pc s.1)),s.2)

private theorem installed_rows (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (w : Returns Q Γ F m a) (last : Bool) (sg : Option Bool) (j : Fin a) (pc : Fin p)
    (q : FieldStack.ProductState (TeamPrivateCompiler.Control Q m g) F)
    (hc : ((privateCode (lib j) (w j)) q).returns = false) :
    code P lib w (installed last sg j pc q) =
      ((privateCode (lib j) (w j)) q).rename ports (installed last sg j pc) := by
  rcases q with ⟨q,acc⟩
  cases q with
  | result out => simp [privateCode,FieldStack.productCode,TeamPrivateCompiler.code,StackOp.returns] at hc
  | load z =>
    simp only [code,FieldStack.productCode,installed,factor,Processor.code,Endpoint.code,Loop.code,
      Macro.rows,privateCode]
    cases TeamPrivateCompiler.code (lib j).alphabet (lib j).digit (lib j).inputTape (lib j).table (lib j).start (.load z) <;> rfl
  | run z =>
    simp only [code,FieldStack.productCode,installed,factor,Processor.code,Endpoint.code,Loop.code,
      Macro.rows,privateCode]
    cases TeamPrivateCompiler.code (lib j).alphabet (lib j).digit (lib j).inputTape (lib j).table (lib j).start (.run z) <;> rfl

/-- A native private path, on the actual received raw words, is replayed by the
full field processor. The accumulator records precisely the correcting factor for
that source return, and every external stack outside the call bank is preserved. -/
theorem installed_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a)
    (last : Bool) (sg : Option Bool) (j : Fin a) (pc : Fin p) (raw : List Bool)
    {n choices out u} (run : Run (trackTable (lib j).alphabet (lib j).table) n (lib j).start
      (tracks (lib j).alphabet (input (lib j).alphabet.blank (lib j).digit (lib j).inputTape raw)) choices out u)
    (fuel : ℕ) (hf : n < fuel) (acc : F) (suffix : List Bool)
    (base : Stacks (TeamSite.Layout.Port r k (m*g))) (hb : base ∘ ports = TeamPrivateInput.initial raw) :
    let ret := FieldSelect.nativeReturn (lib j).table (lib j).alphabet.blank (w j) fuel (lib j).start
      (input (lib j).alphabet.blank (lib j).digit (lib j).inputTape raw) choices
    StackRuns (replay (code P lib w)) (TeamPrivateInput.steps g raw+(n*(2*(m*g)+2)+1+TeamPrivateCleanup.steps (bank u)))
      (installed last sg j pc (.load .start,Fintype.equivFin F acc),choices++suffix) base
      (installed last sg j pc (.result out,Fintype.equivFin F (acc*adjustment out ret)),suffix)
      (installStacks ports base (fun _ => [])) := by
  intro ret
  have h := private_run (lib j) (w j) raw run fuel hf acc suffix
  have lifted := TeamLink.replay_lift h (code P lib w) ports ports_injective (installed last sg j pc)
    base (installed_rows P lib w last sg j pc)
  rwa [installStacks_eq ports_injective base (TeamPrivateInput.initial raw) (congrFun hb)] at lifted

/-- At the genuine callback return the original loop updates its accumulated sign
and the field accumulator carries the exact source correction to the reset state. -/
theorem return_step (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a)
    (last : Bool) (sg : Option Bool) (j : Fin a) (pc : Fin p) (out : Option Bool) (acc : F)
    (suffix : List Bool) (base : Stacks (TeamSite.Layout.Port r k (m*g))) :
    StackRuns (replay (code P lib w)) 1
      (installed last sg j pc (.result out,Fintype.equivFin F acc),suffix) base
      ((.block (.loop last (Loop.resume (Loop.times sg out) pc)),Fintype.equivFin F acc),suffix) base := by
  apply StackRuns.cons _ (StackRuns.nil ..)
  exact .goto (by simp [replay,code,FieldStack.productCode,installed,Processor.code,Endpoint.code,
    Loop.code,factor,privateFactor,StackOp.rename])

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteProcessorPrelude

/-! # Execution from the raw n-bit input to a signed processor block

The real parser's time-zero memory initialization is followed by public word loading,
frame measurement and role dispatch. All of these steps use deterministic rows, so the
first block instruction receives exactly the original choice stream.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape Layout TeamPrivateFragment

variable {Q Γ : Type} {p r k a m g w d : ℕ}

private theorem loaded_marks (s : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w)
    (H limit max : Word w) (literalTail wires marks incoming outgoing marks' : List Bool) :
    Function.update (Bank.loaded (d := d) (r := r) s pub H limit max literalTail wires marks incoming outgoing)
      .frameWidth marks' = Bank.loaded s pub H limit max literalTail wires marks' incoming outgoing := by
  funext j
  cases j with
  | work j => cases j <;> rfl
  | route j =>
    rcases j with j | j
    · rfl
    · cases j with
      | entry j =>
        rcases j with j | j
        · cases j with
          | cut i | peek i => cases i <;> rfl
          | _ => rfl
        · rfl
      | _ => rfl
  | _ => rfl

private theorem loaded_staged (s : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w)
    (H limit max : Word w) (literalTail wires marks incoming outgoing lit' wires' in' out' : List Bool) :
    staged (r := r) (m := m) (g := g) (Bank.loaded s pub H limit max literalTail wires marks incoming outgoing)
      lit' wires' in' out' = Bank.loaded s pub H limit max lit' wires' marks in' out' := by
  funext j
  cases j with
  | work j => cases j <;> rfl
  | route j =>
    rcases j with j | j
    · rfl
    · cases j with
      | entry j =>
        rcases j with j | j
        · cases j with
          | cut i | peek i => cases i <;> rfl
          | _ => rfl
        · rfl
      | _ => rfl
  | _ => rfl

/-- Source-stack time for the deterministic prefix, including the actual initialization
run and all role-dependent frame reads. -/
def preludeTime (entryTicks r k w : ℕ) (last : Bool) :=
  entryTicks + ((5*(w+1)+2+2)+((k+8)*(6*w+2)+1)) + ((r+2)*(5*w+2)+1) + roleTime last (frameSize r w)

/-- One actual raw-input initialization run passes through the public loader and both
field cutters. This is valid for all frame bits, regardless of what the subsequent
canonicality and RAM checks decide. -/
theorem prelude_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (raw : List Bool) (s : Stacks TeamTapeInput.Entry.Port) {t : ℕ}
    (init : TeamTapeInput.Entry.program.Runs t (Sum.elim (TeamTapeInput.initial raw) (fun _ => [])) s)
    (pub : Fin k → Word w) (H limit max : Word w) (first last : Bool)
    (ingress egress literalTail wireTail : List Bool) (width : (s (.inr .start)).length = w+1)
    (literal : s (.inl (.peek .input)) =
      TeamPublicWords.bytes (parameters pub H limit max) ++ roleBytes first last ingress literalTail)
    (wires : s (.inl (.cut .incident)) = incidentBytes first last ingress egress wireTail)
    (inSize : ingress.length = frameSize r w) (outSize : last = false → egress.length = frameSize r w) :
    StackRuns (code P lib) (preludeTime t r k w last) start (StackCompiler.labeledInput input raw)
      (beginBlock last) (Bank.loaded s pub H limit max literalTail wireTail
        (List.replicate (frameSize r w) true) ingress (if last then [] else egress)) := by
  let lit := roleBytes first last ingress literalTail
  let route := incidentBytes first last ingress egress wireTail
  let marks := List.replicate (frameSize r w) true
  let initBank := Bank.loaded (r := r) (d := m*g) s pub H limit max lit route [] [] []
  let marked := Bank.loaded (r := r) (d := m*g) s pub H limit max lit route marks [] []
  have parsed :=  initialize_run P lib raw s init
  have words := parameters_run P lib s pub H limit max lit width literal
  rw [wires] at words
  have measure := frameMarks_runs initBank (show (initBank .width).length = w from List.length_replicate)
    (show initBank .frameWidth = [] from rfl) (show initBank .tmp = [] from rfl)
  rw [loaded_marks] at measure
  have linked : StackRuns (code P lib) ((r+2)*(5*w+2)+1)
      (.measure frameMarks.body.entry) initBank .first marked :=
    TeamLink.routine_id measure (code P lib) .measure .first (fun _ => rfl)
  have roles := roles_run P lib marked first last ingress egress literalTail wireTail rfl rfl
    (by rw [inSize]; rfl) (fun hl => (outSize hl).trans inSize.symm) rfl rfl rfl
  rw [inSize,loaded_staged] at roles
  exact ((parsed.trans words).trans linked).trans roles

/-- The complete endpoint path sits inside the assembled signed processor and consumes
exactly the same choice prefix. The record close and sorter receive its actual final bank. -/
theorem endpoint_replay (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    {t q bits localBank q' rest out} (hr : StackRuns (replay (Endpoint.code P lib)) t (q,bits) localBank (q',rest) out)
    (s : Stacks (Layout.Port r k (m*g))) (ready : s ∘ endpoint = localBank) :
    StackRuns (replay (code P lib)) t (.block q,bits) s (.block q',rest) (installStacks endpoint s out) := by
  have h := TeamLink.replay_lift hr (code P lib) endpoint endpoint_injective .block s (by
    intro q hc; cases q <;> first | rfl | simp [Endpoint.code] at hc)
  rwa [installStacks_eq endpoint_injective s localBank (congrFun ready)] at h

/-- The endpoint's successful consistency result enters the shared record closer even
when its accumulated private weight is zero. -/
theorem endpoint_done (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (s : Stacks (Layout.Port r k (m*g))) (bits : List Bool) :
    StackRuns (replay (code P lib)) 1 (.block (.done sg),bits) s
      (.close sg RecordBuffer.close.body.entry,bits) s := .cons (.goto rfl) (.nil ..)

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteConsistencyEndpoints

/-! # Direct local endpoint checks for a concrete team history

Each processor inspects its own guarded charged run, the actual handoff bytes and
the raw memory checks. On the last processor only the halt flag is tested. The
final timestamp, total clock, maximal burst and private choice length are recovered
from the physically checked instructions, with no access to a future native path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency.Setup

open VPVNP RAMTape RAMTape.PublicExprMachine TeamRAM TeamTapeHandoff TeamSite TeamContraction
open BurstRAM (Word)
variable {teams w p r k a e m g : ℕ} {Q Γ : Type}
variable (cfg : Setup teams w p r k a e)

/-- Prescribed public incoming state of the first physical processor. -/
def first : Frame w r := initial (packed w cfg.start.pc.val) cfg.start.reg

/-- Conditions observed locally at the raw endpoints. Their final halt-bit check
does not compare the cumulative timestamp against the complete event list. -/
def EndpointChecks (z : RawHistory teams r w e) : Prop :=
  (∀ j, EndpointRow cfg.program cfg.pub cfg.lib cfg.block cfg.limit cfg.cap
    (predecessor cfg.first z.frames j) (z.blocks j) (z.frames j)) ∧
  (∀ j, j.val+1 = teams → (z.frames j).halted = true) ∧
  z.WireChecks cfg.first cfg.input cfg.width cfg.sorter

private def finalIndex : Fin teams := ⟨teams-1,by have := cfg.positive; omega⟩

private theorem last_output (z : RawHistory teams r w e) :
    (List.ofFn z.frames).getLast? = some (z.frames cfg.finalIndex) := by
  have hne : List.ofFn z.frames ≠ [] := mt List.ofFn_eq_nil_iff.mp cfg.positive.ne'
  rw [List.getLast?_eq_some_getLast hne,List.getLast_ofFn]
  rfl

/-- The endpoint-only local verifier is equivalent to full physical-history validity,
and its true guards imply every one of the declared native resource bounds. -/
theorem endpointChecks_iff_fuel (z : RawHistory teams r w e) (lib : Fin a → Macro Q Γ m g) (fuel : ℕ)
    (hlib : cfg.lib = TeamSiteEvents.macros lib fuel) (clock : max 1 (fuel-1) ≤ cfg.privateClock) :
    cfg.EndpointChecks z ↔ let es := (List.ofFn z.blocks).flatten
      z.Valid cfg.program cfg.pub cfg.lib cfg.start cfg.block cfg.limit cfg.cap cfg.input cfg.width cfg.sorter
        es (es.map Event.choices) ∧ Within cfg.limit.val cfg.cap.val cfg.privateClock es := by
  let es := (List.ofFn z.blocks).flatten
  let j := cfg.finalIndex
  have endj : j.val+1 = teams := by dsimp [j,finalIndex]; have := cfg.positive; omega
  have last := cfg.last_output z
  have point := endpointRows_iff_pointwise cfg.program cfg.pub cfg.lib cfg.block cfg.limit cfg.cap cfg.first z.blocks z.frames
  constructor
  · rintro ⟨rows,halt,wires⟩
    have hs := point.mpr rows
    have hf := hs.final_frame (zero := rfl) last (halt j endj)
    have finalHalted : ∀ f, (List.ofFn z.frames).getLast? = some f → f.halted = true := by
      intro f he; rw [hf, Option.some.injEq] at he; subst f; rfl
    have charged := hs.charged cfg.pcs finalHalted
    have time := hs.last_elapsed last
    change (z.frames j).elapsed.val = 0+cost es at time
    have stop := (rows j).elapsed_cost.2
    have ne : List.ofFn z.blocks ≠ [] := mt List.ofFn_eq_nil_iff.mp cfg.positive.ne'
    have loc := hs.local_initial cfg.pcs ne finalHalted
    rw [hlib] at loc
    have choices := local_choice_bounds_pred cfg.program cfg.pub lib fuel loc
    refine ⟨⟨⟨rfl,charged,hf⟩,rfl,wires⟩,?_,endpoint_bursts hs,fun e he => (choices e he).trans clock⟩
    exact (Nat.zero_add _ ▸ time.symm).trans_le stop
  · rintro ⟨⟨⟨_,charged,hf⟩,_,wires⟩,_⟩
    refine ⟨point.mp charged.endpoints,?_,wires⟩
    intro i hi
    have eq : i = j := Fin.ext (by omega)
    subst i
    have he := Option.some.inj (last.symm.trans hf)
    rw [he]; rfl

/-- A same-clock form for callers already allowing the halting check in their
private choice envelope. -/
theorem endpointChecks_iff (z : RawHistory teams r w e) (lib : Fin a → Macro Q Γ m g)
    (hlib : cfg.lib = TeamSiteEvents.macros lib cfg.privateClock) (clock : 0 < cfg.privateClock) :
    cfg.EndpointChecks z ↔ let es := (List.ofFn z.blocks).flatten
      z.Valid cfg.program cfg.pub cfg.lib cfg.start cfg.block cfg.limit cfg.cap cfg.input cfg.width cfg.sorter
        es (es.map Event.choices) ∧ Within cfg.limit.val cfg.cap.val cfg.privateClock es :=
  cfg.endpointChecks_iff_fuel z lib cfg.privateClock hlib (by omega)

end TeamSiteConsistency.Setup

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamContractionSpelling

/-! # Exact shared links, local branch scripts and signed weights

A physical witness spells a checked history by reading the same interior links
and consuming precisely its native event choices, including the old-word guesses.
Each site sign is the sign reached by its actual accumulator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSiteConsistency TeamContraction.Wires TeamSite TeamSiteEvents
open scoped BigOperators Classical

variable {R teams t d link inner n p regs pub a e w m g : ℕ} {Q Γ : Type}
variable {P : TeamOpcode.Program p regs pub a} {lib : Fin a → Macro Q Γ m g}
variable {G : Wiring R teams t d link inner n (Edge teams regs w e (w+1))}
variable {pin : Fin d → Bool} {ext : Exterior R teams link → Bool} {team : Fin (R+1)}

/-- The link assignment, each complete native choice spelling, and each nonzero local
sign agree between an actual physical universal witness and a checked team history. -/
structure Spells (z : RawHistory teams regs w e) (s : SiteWitness G P lib pin ext team) : Prop where
  /-- The concrete assignment on the shared register and sorter fields. -/
  links : s.1 = z.links
  /-- Every guessed word and every native choice bit appears in the physical script. -/
  bits : ∀ j, chunkBits (z.blocks j) = (s.2 j).val.1
  /-- Actual terminal sign of the accumulator on every real site. -/
  sign : ∀ j, chunkSign (some false) (z.blocks j) = some (s.2 j).val.2

/-- The integer contribution in a checked history factors over exactly its real sites. -/
theorem rawWeight_prod (z : RawHistory teams regs w e) :
    z.weight = ∏ j, (TeamPrivateCall.sign (chunkSign (some false) (z.blocks j))).value := by
  rw [RawHistory.weight,← List.ofFn_comp', Fin.prod_ofFn]

/-- Exactly the histories without an absorbed zero in any real processor have nonzero weight. -/
theorem rawWeight_ne_zero_iff (z : RawHistory teams regs w e) :
    z.weight ≠ 0 ↔ ∀ j, (chunkSign (some false) (z.blocks j)).isSome = true := by
  rw [rawWeight_prod,Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, forall_const]
  apply forall_congr'
  intro j
  cases chunkSign (some false) (z.blocks j) with
  | none => decide
  | some b => cases b <;> decide

/-- The sign of the physical tensor factor is the product of the actual native signs. -/
theorem Spells.weight {z : RawHistory teams regs w e} {s : SiteWitness G P lib pin ext team}
    (h : Spells z s) : siteWeight s = z.weight := by
  rw [siteWeight,rawWeight_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [h.sign]
  cases (s.2 j).val.2 <;> rfl

/-- Every checked history has at most one physical witness with the specified spellings. -/
theorem Spells.physical_unique {z : RawHistory teams regs w e} {s₁ s₂ : SiteWitness G P lib pin ext team}
    (h₁ : Spells z s₁) (h₂ : Spells z s₂) : s₁ = s₂ := by
  obtain ⟨f₁,s₁⟩ := s₁
  obtain ⟨f₂,s₂⟩ := s₂
  obtain rfl : f₁ = f₂ := h₁.links.trans h₂.links.symm
  apply congrArg (Sigma.mk f₁)
  funext j
  apply Subtype.ext
  exact Prod.ext ((h₁.bits j).symm.trans (h₂.bits j)) (Option.some.inj ((h₁.sign j).symm.trans (h₂.sign j)))

/-- A nonzero history specifies its physical scripts and terminal sign bits exactly;
only membership of those exact pairs in the actual replay-leaf sets remains to check. -/
theorem spells_exists_iff (z : RawHistory teams regs w e) (hz : z.weight ≠ 0) :
    (∃ s : SiteWitness G P lib pin ext team, Spells z s) ↔
      ∀ j, (chunkBits (z.blocks j), (chunkSign (some false) (z.blocks j)).getD false) ∈
        physicalLeaves G Layout.input (Processor.code P lib) Processor.negative Processor.start
          36 pin ext z.links team j := by
  have hs := (rawWeight_ne_zero_iff z).mp hz
  constructor
  · rintro ⟨⟨f,s⟩,h⟩
    obtain rfl : f = z.links := h.links
    intro j
    rw [h.bits j,h.sign j]
    exact (s j).property
  · intro h
    refine ⟨⟨z.links,fun j => ⟨_,h j⟩⟩,rfl,fun _ => rfl,?_⟩
    intro j
    cases eq : chunkSign (some false) (z.blocks j) with
    | none => have := hs j; simp [eq] at this
    | some b => simp [eq]

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedBoundary

/-! # The physical private-call input and signed return on the site's ordinary stacks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM RAMTape TeamPrivateFragment
variable {p reg k routines m g : ℕ} {Q Γ : Type}
local notation "Bank" => Stacks (TeamClocked.Port (Layout.Port reg k ((m+1)*g)))

/-- The only additional state needed when a real burst has placed its probe values on
the usual private input stack. The private-template stack is the output of the trusted
site initialization and the three extra scratch stacks start empty. -/
def MeterReady (b : Bank) (N : ℕ) : Prop :=
  b (.tally .fuel) = List.replicate N true ∧ b (.reader .tmp) = [] ∧
    b (.reader .input) = [] ∧ b (.reader .size) = []

/-- Installing ordinary site stacks preserves the clock template and every reset
scratch word. -/
theorem MeterReady.install {b : Bank} {N : ℕ} (ready : MeterReady b N)
    (ordinary : Stacks (Layout.Port reg k ((m+1)*g))) :
    MeterReady (installStacks TeamClocked.Port.user b ordinary) N := by
  simpa [MeterReady,installStacks] using ready

/-- The template and reset scratch are supplied by measuring the entire actual raw word. -/
theorem installed_ready (raw : List Bool) :
    MeterReady (TrustedClock.installed (Layout.input (r := reg) (k := k) (d := (m+1)*g)) raw) (raw.length^25) := by
  have h := TrustedClock.installed_fields (Layout.input (r := reg) (k := k) (d := (m+1)*g)) raw
  exact ⟨h.2.2.1,h.2.2.2 _,h.2.2.2 _,h.2.2.2 _⟩

/-- At the callback, the ordinary burst words and trusted auxiliary state give the
whole input required by the private finite table, even for malformed probe data. -/
theorem ready_of_site {b : Bank} {N : ℕ} (bs : List Bool) (meter : MeterReady b N)
    (native : b ∘ TeamClocked.Port.user ∘ Layout.site ∘ privateTape = TeamPrivateInput.initial bs) :
    ∀ x, b (TeamPrivateMeterCall.wired reg k m g x) = TeamPrivateMeterCall.initial bs N x := by
  rintro (_ | _ | _ | _ | i)
  · exact meter.1
  · exact meter.2.1
  · exact meter.2.2.1
  · exact meter.2.2.2
  · exact congrFun native i

/-- Each actual native return leaves the true per-site template ready for the next
burst and empties the three reset scratch stacks. -/
theorem returned_ready (b : Bank) (N : ℕ) :
    MeterReady (installStacks (TeamPrivateMeterCall.wired reg k m g) b (TeamPrivateMeterCall.finished N)) N := by
  have read := installStacks_at (TeamPrivateMeterCall.wired_injective reg k m g) b (TeamPrivateMeterCall.finished N)
  exact ⟨read .template,read .copyScratch,read .meterRaw,read .meterScratch⟩

/-- All ordinary caller stacks equal the old bank with exactly its private workspace
cleared. This includes the data bit lanes and the timer's symbol lanes. -/
theorem return_user (b : Bank) (N : ℕ) :
    (installStacks (TeamPrivateMeterCall.wired reg k m g) b (TeamPrivateMeterCall.finished N)) ∘
        TeamClocked.Port.user =
      installStacks (Layout.site ∘ privateTape) (b ∘ TeamClocked.Port.user)
        (fun _ : TeamPrivateInput.NativePort (m+1) g => []) := by
  funext p
  by_cases h : ∃ i : TeamPrivateInput.NativePort (m+1) g, Layout.site (privateTape i) = p
  · obtain ⟨i,rfl⟩ := h
    exact (installStacks_at (TeamPrivateMeterCall.wired_injective reg k m g) b (TeamPrivateMeterCall.finished N)
      (.native i)).trans (installStacks_at (Layout.site_injective.comp privateTape_injective)
        (b ∘ TeamClocked.Port.user) (fun _ => []) i).symm
  · have absent : ∀ x, TeamPrivateMeterCall.wired reg k m g x ≠ .user p := by
      rintro (_|_|_|_|i) eq <;> first | exact h ⟨i,TeamClocked.Port.user.inj eq⟩ | cases eq
    have absent' : ∀ i : TeamPrivateInput.NativePort (m+1) g, (Layout.site ∘ privateTape) i ≠ p :=
      fun i eq => h ⟨i,eq⟩
    exact (installStacks_outside b (TeamPrivateMeterCall.finished N) absent).trans
      (installStacks_outside (b ∘ TeamClocked.Port.user) (fun _ => []) absent').symm

/-- A fixed native callback on any actual burst, including malformed words, consumes
a prefix of the supplied private choices, returns within the metered transition count,
and restores the physical clock for subsequent bursts. -/
theorem run_any (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → Macro Q Γ m g)
    (mark : Fin routines → Γ) (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j)
    (last : Bool) (sg : Option Bool) (j : Fin routines) (pc : Fin p) {w : ℕ} (vs : List (Word w))
    (N : ℕ) (supply : TeamSiteChoices.Supply) (suffix : List Bool) (b : Bank) (meter : MeterReady b N)
    (burst : b ∘ TeamClocked.Port.user ∘ Layout.site ∘ privateTape =
      TeamPrivateInput.initial (TeamPrivateCall.inputBits vs)) :
    ∃ used steps, used ≤ steps ∧ steps < N+1 ∧ ∃ (out : Option Bool) (tracks : Fin ((m+1)*g) → TeamPrivateTape.Track),
      (lib j).timedEval (mark j) N vs (TeamSiteChoices.takeBits supply used) = some (TeamPrivateCall.sign out) ∧
      let endBank := installStacks (TeamPrivateMeterCall.wired reg k m g) b (TeamPrivateMeterCall.finished N)
      StackRuns (replay (code P lib mark)) (TeamPrivateMeterCall.steps (m := m) (g := g) (TeamPrivateCall.inputBits vs) N steps tracks+2)
        (.site (.block (.loop last (.privateCall sg j pc (.load .start)))),TeamSiteChoices.takeBits supply used++suffix) b
        (.site (.block (.loop last (.privateCall sg j pc (.result out)))),suffix) endBank ∧ MeterReady endBank N := by
  obtain ⟨u,n,hu,hn,out,tr,run,eval⟩ := (lib j).timed_prefix_run (mark j) (distinct j) N vs supply
  exact ⟨u,n,hu,hn,out,tr,eval,run_call P lib mark last sg j pc (TeamPrivateCall.inputBits vs) N run suffix b
    (ready_of_site _ meter burst), returned_ready b N⟩

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFreeGroups

/-! # The real literal and pin fields as one public word per team and grid tile

The coordinate includes the gap occupied by the exterior fields. The sparse
delivery writer and the unchanged local factors use the same position inside
the site's input word. Unused positions may take arbitrary values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Packing.Directory Function

variable {R r w link V g : ℕ}

/-- One surviving input word per team and original site, in team-major order. -/
abbrev FreeBlock (R V : ℕ) := Fin (R+1) × Fin V

/-- Original public row and slot within the team, including exterior fields. -/
def teamOrdinal (p : PublicPort R r w link) : Fin (r*(2*w+R*link)) := finProdFinEquiv p.2

/-- The numerical slot in a team's processor array. -/
theorem teamOrdinal_val (p : PublicPort R r w link) :
    (teamOrdinal p).val = p.2.1.val*(2*w+R*link)+p.2.2.val := by
  simp only [teamOrdinal,finProdFinEquiv_apply_val]
  ac_rfl

/-- Split a team's original processor ordinals at the grid site block boundaries. -/
def publicLane (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g) :
    PublicPort R r w link ↪ Σ _ : FreeBlock R V, Fin g where
  toFun p :=
    let a := (teamOrdinal p).val
    ⟨(p.1,⟨a/g,(Nat.div_lt_iff_lt_mul hg).mpr ((teamOrdinal p).isLt.trans_le room)⟩),
      ⟨a%g,Nat.mod_lt _ hg⟩⟩
  inj' := by
    intro p q h
    have ht := congrArg (fun a : Σ _ : FreeBlock R V, Fin g => a.1.1) h
    have hs := congrArg (fun a : Σ _ : FreeBlock R V, Fin g => a.1.2.val*g+a.2.val) h
    change (teamOrdinal p).val/g*g+(teamOrdinal p).val%g =
      (teamOrdinal q).val/g*g+(teamOrdinal q).val%g at hs
    simp only [Nat.div_add_mod'] at hs
    exact Prod.ext ht (finProdFinEquiv.injective (Fin.ext hs))

/-- The literal and pin slots alone are injected into the same padded site words. -/
def freeLane (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g) :
    FreePort R r w ↪ Σ _ : FreeBlock R V, Fin g :=
  (Embedding.inl.trans (publicPortEquiv R r w link).toEmbedding).trans (publicLane hg room)

/-- The literal and the additional pin field select the physical offsets used by
the native placement writer. -/
def freeFieldOrdinal (p : Fin r) (f : Fin 2) (j : Fin w) (R link : ℕ) :=
  p.val*(2*w+R*link)+f.val*(w+R*link)+j.val

/-- The free port selected by the placement writer's field index. -/
def fromField (t : Fin (R+1)) (p : Fin r) (f : Fin 2) (j : Fin w) : FreePort R r w :=
  (t,p,if f=0 then .inl j else .inr j)

/-- The actual ordinal has the original processor offset, even when its site
contains both exterior and free fields. -/
theorem fromField_ordinal (t : Fin (R+1)) (p : Fin r) (f : Fin 2) (j : Fin w) (link : ℕ) :
    (teamOrdinal (publicPortEquiv R r w link (.inl (fromField t p f j)))).val =
      freeFieldOrdinal p f j R link := by
  rw [teamOrdinal_val]
  fin_cases f <;> simp [fromField,freeFieldOrdinal,publicPortEquiv_literal,publicPortEquiv_pin,Nat.add_assoc]

/-- Team, site and lane of either field, in the stable row-major storage order. -/
theorem freeLane_field (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (t : Fin (R+1)) (p : Fin r) (f : Fin 2) (j : Fin w) :
    let a := freeLane hg room (fromField t p f j)
    a.1.1 = t ∧ a.1.2.val = freeFieldOrdinal p f j R link/g ∧ a.2.val = freeFieldOrdinal p f j R link%g := by
  refine ⟨?_,?_,?_⟩
  · change (publicPortEquiv R r w link (.inl (fromField t p f j))).1 = t
    fin_cases f <;> simp [fromField,publicPortEquiv_literal,publicPortEquiv_pin]
  · exact congrArg (· /g) (fromField_ordinal t p f j link)
  · exact congrArg (· %g) (fromField_ordinal t p f j link)

/-- Fill only the addressed free coordinates. The exterior and trailing padding lanes
retain their chosen initial values. -/
noncomputable def fillFree (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (input : FreePort R r w → Bool) (unused : (Σ _ : FreeBlock R V, Fin g) → Bool) :
    Crossing.Ports (fun _ : FreeBlock R V => g) :=
  fun a j => Function.extend (freeLane hg room) input unused ⟨a,j⟩

/-- Restricting the grouped words recovers every individual literal and pin bit. -/
theorem fillFree_read (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (input : FreePort R r w → Bool) (unused : (Σ _ : FreeBlock R V, Fin g) → Bool) (p : FreePort R r w) :
    let a := freeLane hg room p
    fillFree hg room input unused a.1 a.2 = input p :=
  (freeLane hg room).injective.extend_apply ..

/-- Directory dimensions of the two free fields, with one supplied word per original
team and site and the real processor spacing. -/
def freeDirectory (R r w link V g entries desc : ℕ) : Packing.Directory.Layout :=
  { teams := R+1, processors := r, literal := w, link := link, fields := 2, sites := V,
    block := g, entries := entries, description := desc }

/-- Every physical free lane belongs to an actual emitted delivery. The receiver
reads its group's cell-local base plus exactly the surviving lane number. -/
theorem freeLane_delivered (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g) (entries desc : ℕ)
    (pp lp : ℕ → ℕ × ℕ) (t : Fin (R+1)) (p : Fin r) (f : Fin 2) (j : Fin w) :
    let D := freeDirectory R r w link V g entries desc
    let a := freeLane hg room (fromField t p f j)
    let dest := lp (a.1.1.val*V+a.1.2.val)
    ∃ row ∈ D.directory pp lp, ∃ off < row.width, row.team = t.val ∧ row.processor = p.val ∧
      row.field = f.val ∧ row.offset+off = j.val ∧ row.cell = dest.1 ∧ row.slot+off = dest.2+a.2.val := by
  intro D a dest
  obtain ⟨team,site,lane⟩ := freeLane_field hg room t p f j
  change a.1.1 = t at team
  change a.1.2.val = _ at site
  change a.2.val = _ at lane
  dsimp only [dest]
  rw [team,site,lane]
  exact D.live_delivered pp lp t p f hg j

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end
