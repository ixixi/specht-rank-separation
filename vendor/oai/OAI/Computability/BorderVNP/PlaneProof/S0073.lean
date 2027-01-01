module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0065
public import OAI.Computability.VPVNP.BooleanTranscript
public import OAI.Computability.BorderVNP.PlaneProof.S0066
public import OAI.Computability.BorderVNP.PlaneProof.S0056
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamContractionLayout

/-! # Independent team sums in the signed diagonal contraction

Every exterior variable is shared by the two endpoint teams. Interior variables have a
team coordinate, so at fixed exterior data the interior assignments can be summed
independently. The bit read at every site is the actual `Diagonal.Layout.slots` bit,
including the whole program, the literal tail, the live pin, clamped interior positions
and the final zero padding.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Diagonal Diagonal.Layout
open scoped BigOperators Classical

variable {R r t d link inner n : ℕ} {Edge : Type}

/-- All exterior wire indices, one variable per physical direct-link bit. -/
abbrev Exterior (R r link : ℕ) := Routing.Block (R+1) × Fin r × Fin link

/-- A concrete input layout for all teams and processors of a diagonal contraction. -/
structure Wiring (R r t d link inner n : ℕ) (Edge : Type) where
  /-- Literal prefix of the common validator. -/
  program : List Bool
  /-- Pinned or otherwise fixed remainder of each processor's literal. -/
  literal : Fin (R+1) → Fin r → Fin t → Bool
  /-- Actual interior wire read at a processor position, or the constant-zero clamp. -/
  interior : Fin r → Fin inner → Option Edge
  /-- The physical fields all fit before zero padding to the common processor length. -/
  fits : 2*(program.length+t) + R*link + inner ≤ n

variable (G : Wiring R r t d link inner n Edge)

/-- The manuscript's physical slot at each input bit of a processor. -/
def Wiring.slot (site : Fin (R+1) × Fin r) : Fin n → InputSlot (Fin d) (Wire R r link Edge) :=
  Layout.slots G.program G.literal G.interior d link G.fits site

/-- Exterior and independently indexed team-local assignments combine to one assignment
on exactly the wires of the diagonal. -/
def assignments (ext : Exterior R r link → Bool) (int : Fin (R+1) → Edge → Bool) :
    Wire R r link Edge → Bool := Sum.elim (fun p => int p.1 p.2) ext

/-- Reindexing the full assignment as exterior bits followed by all independent team
interior bits is a bijection, including when a wire family is empty. -/
def assignmentEquiv : ((Exterior R r link → Bool) × (Fin (R+1) → Edge → Bool)) ≃
    (Wire R r link Edge → Bool) where
  toFun p := assignments p.1 p.2
  invFun f := (fun j => f (.inr j), fun u e => f (.inl (u,e)))
  left_inv _ := rfl
  right_inv f := by funext i; cases i <;> rfl

/-- Local input word, with the interior bits named solely in this team. -/
def Wiring.word (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (int : Edge → Bool)
    (u : Fin (R+1)) (j : Fin r) : Fin n → Bool :=
  fun i => (G.slot (u,j) i).read pin (assignments ext (fun _ => int))

private def exteriorBit (ext : Exterior R r link → Bool) (u : Fin (R+1)) (j : Fin r)
    (i : Fin (R*link)) : Bool :=
  let p := finProdFinEquiv.symm i
  ext (blockOf u (u.succAbove p.1) (u.ne_succAbove p.1),j,p.2)

private def pinBit (pin : Fin d → Bool) (u : Fin (R+1)) (j : Fin r) {m : ℕ} (a : Fin m) : Bool :=
  if u = 0 then
    let p := finProdFinEquiv (j,a)
    if h : p.val < d then pin ⟨p.val,h⟩ else false
  else false

/-- Unmodified sequence of bits inspected by the finite processor table. -/
def Wiring.input (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (int : Edge → Bool)
    (u : Fin (R+1)) (j : Fin r) : List Bool :=
  G.program ++ List.ofFn (G.literal u j) ++ List.ofFn (exteriorBit ext u j) ++
    List.ofFn (fun a : Fin (G.program.length+t) => pinBit pin u j a) ++
    List.ofFn (fun i => (G.interior j i).elim false int) ++
    List.replicate (n-(2*(G.program.length+t)+R*link+inner)) false

/-- Reading the actual physical slots only uses the selected team's interior assignment.
Both endpoints of an exterior bit read the same global exterior variable. -/
theorem Wiring.read_bits (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Fin (R+1) → Edge → Bool) (u : Fin (R+1)) (j : Fin r) :
    List.ofFn (fun i => (G.slot (u,j) i).read pin (assignments ext int)) =
      G.input pin ext (int u) u j := by
  have hp (i : Fin (G.program.length+t)) : (pinSlot (Edge := Edge) (link := link) d u j i).read pin
      (assignments ext int) = pinBit pin u j i := by
    by_cases hu : u = 0
    · simp only [pinSlot,pinBit,hu,ite_true]; split <;> rfl
    · simp only [pinSlot,pinBit,hu,ite_false]; rfl
  have hi (i : Fin inner) : ((G.interior j i).elim (.literal false) (fun e => .link (.inl (u,e))) :
      InputSlot (Fin d) (Wire R r link Edge)).read pin (assignments ext int) =
      (G.interior j i).elim false (int u) := by cases G.interior j i <;> rfl
  have he (i : Fin (R*link)) : (exteriorSlot (Edge := Edge) (d := d) u j i).read pin (assignments ext int) =
      exteriorBit ext u j i := rfl
  have hl (b : Bool) : (InputSlot.literal b).read pin (assignments ext int) = b := rfl
  change List.ofFn (InputSlot.read pin (assignments ext int) ∘ G.slot (u,j)) = _
  rw [← List.map_ofFn, Wiring.slot, ofFn_slots, Layout.tail]
  simp only [List.map_append, List.map_ofFn, List.map_replicate, List.map_map,
    Function.comp_def, he, hp, hi, hl, Wiring.input, List.append_assoc]
  rw [show (fun b : Bool => b) = id from rfl, List.map_id]

/-- The local word agrees position by position with the globally wired query. -/
theorem Wiring.read_eq (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Fin (R+1) → Edge → Bool) (u : Fin (R+1)) (j : Fin r) :
    (fun i => (G.slot (u,j) i).read pin (assignments ext int)) = G.word pin ext (int u) u j := by
  apply List.ofFn_injective
  exact (G.read_bits pin ext int u j).trans (G.read_bits pin ext (fun _ => int u) u j).symm

variable [Fintype Edge]

/-- Integer value of one team of signed universal processors, after fixing the exterior
inputs and pin. Each physical interior link is summed once. -/
noncomputable def Wiring.value (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1)) : ℤ :=
  ∑ int : Edge → Bool, ∏ j : Fin r, signedCount (G.word pin ext int u j)

/-- Expand the local signed coefficients using their actual canonical `n^100`-tick
witnesses. Distinct processor choices contribute separately even at equal terminal states. -/
theorem Wiring.value_eq_witnesses (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1)) :
    G.value pin ext u = ∑ int : Edge → Bool, ∑ witnesses : Fin r → Fin (n^100) → Bool,
      ∏ j : Fin r, signedWitness (G.word pin ext int u j) (witnesses j) := by
  simp only [Wiring.value,signedCount_eq_sum_witnesses,Fintype.prod_sum]

/-- Exact decomposition of the signed contraction over the paper's actual slot layout:
sum over shared exterior assignments of the product of the independently summed teams. -/
theorem Wiring.contraction_eq (pin : Fin d → Bool) :
    signedContraction G.slot pin = ∑ ext, ∏ u, G.value pin ext u := by
  classical
  let E := assignmentEquiv (R := R) (r := r) (link := link) (Edge := Edge)
  let total := fun links : Wire R r link Edge → Bool =>
    ∏ proc, signedCount (fun j => (G.slot proc j).read pin links)
  have reindex : signedContraction G.slot pin = ∑ p, total (E p) := by
    unfold signedContraction
    apply Finset.sum_equiv E.symm (by simp)
    intro p _
    rw [E.apply_symm_apply]
  rw [reindex, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ext _
  rw [show (∏ u, G.value pin ext u) = ∑ ints : Fin (R+1) → Edge → Bool,
      ∏ u, ∏ j, signedCount (G.word pin ext (ints u) u j) from Fintype.prod_sum _]
  apply Finset.sum_congr rfl
  intro ints _
  dsimp only [total]
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro u _
  apply Finset.prod_congr rfl
  intro j _
  exact congrArg signedCount (G.read_eq pin ext ints u j)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISARuns

/-!
# Execution of structured team assembly

The trace retains every fetched old word, binary branch choice, private macro
choice, and signed contribution. A conditional or loop test takes one ordinary
tick. A straight-line operation uses the same action and word semantics as
the physical instruction dispatcher.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Contents of all 64 word registers. -/
abbrev Bank (w : ℕ) := Reg → Word w

/-- Ordinary no-probe instruction event. -/
def tick (w : ℕ) : TeamRAM.Event w := ⟨.ordinary none, [], [], .plus⟩

/-- One binary guess, retaining its identity in the trace. -/
def choiceTick (w : ℕ) (b : Bool) : TeamRAM.Event w := ⟨.ordinary none, [], [b], .plus⟩

/-- Single instruction with a fall-through destination. -/
def Code.isAtom : Code → Bool
  | .nop | .constant .. | .publicWord .. | .copy .. | .binary .. | .load .. | .store .. |
    .sign .. | .call .. => true
  | _ => false

/-- Data and signed contribution of one primitive statement, ignoring just its
fixed successor PC. Division and remainder reject on a zero divisor. -/
def Code.atom {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) :
    Code → TeamRAM.Instr w (Bank w)
  | .nop => .localStep s .plus
  | .constant d v => .localStep (Function.update s d (Fin.ofNat _ v.val)) .plus
  | .publicWord d i => .localStep (Function.update s d (pub i)) .plus
  | .copy d x => .localStep (Function.update s d (s x)) .plus
  | .binary op d x y =>
    if (op = .div ∨ op = .mod) ∧ s y = 0 then .reject
    else .localStep (Function.update s d (op.eval (s x) (s y))) .plus
  | .load d a => .load (s a) (Function.update s d)
  | .store a v => .store (s a) (s v) s
  | .sign b => .localStep s (if b then .minus else .plus)
  | .call j a l => .call (s a) (s l).val (macros j) s
  | .accept => .accept
  | _ => .reject

/-- Normal return of one fixed assembly fragment. Early rejection or acceptance
does not return to the fragment's continuation. -/
inductive Runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) :
    Code → Bank w → Memory w → List (TeamRAM.Event w) → Bank w → Memory w → Prop where
  | atom {c s m a s' sign bits} (hc : c.isAtom = true)
      (ha : (c.atom pub macros s).action = some a)
      (hs : (c.atom pub macros s).advance bits (TeamRAM.previous m a) = some (s', sign)) :
      Runs pub macros c s m [⟨a, TeamRAM.previous m a, bits, sign⟩] s' (TeamRAM.afterAction m a)
  | seq {a b s m es s' m' fs s'' m''} (first : Runs pub macros a s m es s' m')
      (second : Runs pub macros b s' m' fs s'' m'') :
      Runs pub macros (.seq a b) s m (es ++ fs) s'' m''
  | ifEq {x y a b s m es s' m'} (h : Runs pub macros (if s x = s y then a else b) s m es s' m') :
      Runs pub macros (.ifEq x y a b) s m (tick w :: es) s' m'
  | ifLt {x y a b s m es s' m'} (h : Runs pub macros (if s x < s y then a else b) s m es s' m') :
      Runs pub macros (.ifLt x y a b) s m (tick w :: es) s' m'
  | choose {a b s m es s' m'} (bit : Bool)
      (h : Runs pub macros (if bit then a else b) s m es s' m') :
      Runs pub macros (.choose a b) s m (choiceTick w bit :: es) s' m'
  | whileDone {x y body s m} (h : ¬ s x < s y) :
      Runs pub macros (.whileLt x y body) s m [tick w] s m
  | whileStep {x y body s m es s' m' fs s'' m''} (guard : s x < s y)
      (step : Runs pub macros body s m es s' m')
      (loop : Runs pub macros (.whileLt x y body) s' m' fs s'' m'') :
      Runs pub macros (.whileLt x y body) s m (tick w :: (es ++ fs)) s'' m''

/-- Native execution up to a control-flow join, retaining the final registers
and actual memory. -/
inductive NativePrefix {w : ℕ} {S : Type*} (P : S → TeamRAM.Instr w S) :
    S → Memory w → List (TeamRAM.Event w) → S → Memory w → Prop where
  | nil (s m) : NativePrefix P s m [] s m
  | cons {s m a bits next sign rest z mz}
      (ha : (P s).action = some a)
      (hs : (P s).advance bits (TeamRAM.previous m a) = some (next, sign))
      (tail : NativePrefix P next (TeamRAM.afterAction m a) rest z mz) :
      NativePrefix P s m (⟨a, TeamRAM.previous m a, bits, sign⟩ :: rest) z mz

/-- Sequencing two fetched native paths preserves all the events and states. -/
theorem NativePrefix.append {w : ℕ} {S : Type*} {P : S → TeamRAM.Instr w S} {s m es t mt fs z mz}
    (first : NativePrefix P s m es t mt) (second : NativePrefix P t mt fs z mz) :
    NativePrefix P s m (es ++ fs) z mz := by
  induction first with
  | nil => exact second
  | cons ha hs _ ih => exact .cons ha hs (ih second)

/-- Closing a native prefix at an actual accepting halt gives the exact
shared-memory execute result on the recorded binary choices. -/
theorem NativePrefix.execute {w : ℕ} {S : Type*} {P : S → TeamRAM.Instr w S} {s m es t mt}
    (h : NativePrefix P s m es t mt) (halt : P t = .accept) :
    TeamRAM.execute P s m (es.map TeamRAM.Event.choices) = some es := by
  induction h with
  | nil => simp [TeamRAM.execute, halt]
  | cons ha hs _ ih => simp [TeamRAM.execute, ha, hs, ih halt]

/-- Execute a fixed single instruction which takes an ordinary local tick. -/
theorem Runs.localStep {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s s' : Bank w} (m : Memory w) (hc : c.isAtom = true)
    (h : c.atom pub macros s = .localStep s' .plus) :
    Runs pub macros c s m [tick w] s' m :=
  .atom hc (by rw [h]; rfl) (by rw [h]; rfl)

/-- Load from the actual word address and record its previous contents. -/
theorem Runs.load {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (d a : Reg) (s : Bank w) (m : Memory w) :
    Runs pub macros (.load d a) s m [⟨.ordinary (some ((s a).val, none)), [m (s a).val], [], .plus⟩]
      (Function.update s d (m (s a).val)) m :=
  .atom rfl rfl rfl

/-- Store a shared word, preserving its true prior value in the chronological record. -/
theorem Runs.store {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (a v : Reg) (s : Bank w) (m : Memory w) :
    Runs pub macros (.store a v) s m
      [⟨.ordinary (some ((s a).val, some (s v))), [m (s a).val], [], .plus⟩]
      s (Function.update m (s a).val (s v)) :=
  .atom rfl rfl rfl

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAM

/-!
# A fixed word-RAM reader for a Boolean residue-entry verifier

The binary circuit is advice. The input words hold the query bits, followed by
room for one word per private guess and one per shared gate. Each gate has
three advice words: two absolute source addresses and a complement bit.
Thus AND and NOT use the same instruction sequence. A field element, pin or
exponent can occupy arbitrarily many bits; only addresses must fit in words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

/-- Number of the first valuation cell containing a gate rather than an input. -/
def gateBase (base u v : ℕ) : ℕ := base + 2 + u + v

/-- Absolute address of an input, constant or earlier shared gate. -/
def address {u v k : ℕ} (base : ℕ) : Ref Bool (Fin u ⊕ Fin v) k → ℕ
  | .const b => base + b.toNat
  | .var (.inl i) => base + 2 + i.val
  | .var (.inr j) => base + 2 + u + j.val
  | .gate i => gateBase base u v + i.val

/-- Three consecutive advice words describe a single gate. -/
structure Row where
  /-- Left source address. -/
  left : ℕ
  /-- Right source address. For NOT this repeats the left source. -/
  right : ℕ
  /-- Complement the AND of the two source bits. -/
  invert : Bool

/-- Emit the literal advice words for one gate. -/
def gateRow {u v k : ℕ} (base : ℕ) : Gate (Fin u ⊕ Fin v) k → Row
  | .and a b => ⟨address base a, address base b, false⟩
  | .not a => ⟨address base a, address base a, true⟩

/-- Read the gate at a specified position in the typed program. -/
def rows {u v : ℕ} (base : ℕ) : {k : ℕ} → Program (Fin u ⊕ Fin v) k → Fin k → Row
  | _, .nil => Fin.elim0
  | _, .snoc prog g => Fin.snoc (rows base prog) (gateRow base g)

/-- Set the unit, zero, first guess address and guess counter. -/
def setup : Code := .block [
  .constant 38 1, .constant 39 0, .constant 40 2,
  .binary .add 40 35 40, .binary .add 40 40 37, .copy 41 39]

/-- Guess one input bit, store it, and advance both counters. -/
def guessBody : Code := .block [
  .choose (.copy 42 38) (.copy 42 39),
  .store 40 42, .binary .add 40 40 38, .binary .add 41 41 38]

/-- Execute the three-word advice record, append its value and advance. -/
def gateBody : Code := .block [
  .load 43 42, .binary .add 42 42 38, .load 44 42, .binary .add 42 42 38,
  .load 45 42, .binary .add 42 42 38, .load 43 43, .load 44 44,
  .binary .bitAnd 46 43 44, .binary .bitXor 46 46 45, .store 40 46,
  .binary .add 40 40 38, .binary .add 41 41 38]

/-- The interpreter uses registers 32–46. On entry 32,33 hold the gate and
guess counts, 34,35 the advice and valuation bases, 36 the absolute output
address, and 37 the number of query bits. On return 42 holds the output. -/
def evaluate : Code := .block [
  setup, .whileLt 41 33 guessBody, .copy 41 39, .copy 42 34,
  .whileLt 41 32 gateBody, .load 42 36]

/-- An accepting path falls through. A zero result rejects. -/
def reader : Code := .seq evaluate (.ifEq 42 38 .nop .reject)

/-- The native table is fixed before the circuit, prime, lengths and input. -/
def machine : TeamOpcode.Program (reader.slots + 1) 64 32 8 := reader.program

/-- The fixed advice consists of three words per shared gate, and one header
word each for the dimensions, addresses and designated output. -/
def adviceWords (g : ℕ) : ℕ := 3 * g + 6

/-- Exact number of ordinary ticks through the final result test on a
successful path. The fall-through accept occupies the next PC. -/
def ticks (g v : ℕ) : ℕ := 6 * v + 14 * g + 13

/-- The RAM instruction and advice costs are linear in the bit verifier's size. -/
theorem costs_le (g v : ℕ) :
    ticks g v + adviceWords g ≤ 20 * (g + v + 1) := by
  unfold ticks adviceWords
  omega

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueEntryCircuitGadget

/-! # Gadget multiplicities in the common residue evaluator

Section 11 supplies the multiplicities of a fixed list of advised field values.
The matrix scalar is their product, evaluated on the incoming binary words.
The circuit uses the same list and the same gates for all contractions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open VPVNP Homogenize ResidueBox ResidueIndex MvPolynomial
open scoped Classical

/-- Joint inputs with a little-endian multiplicity word for each advised gadget value. -/
abbrev GadgetInput (σ : Type*) (w : ℕ) (J : Type*) (m : ℕ) := EntryInput σ w ⊕ J × Fin m

variable {σ J ι E K : Type*} [Fintype J] [Fintype σ] [Fintype ι] [Field E] [Field K] [Fintype K]

/-- Multiply the advised gadget values raised to input-controlled exponents. -/
noncomputable def gadgetProduct (σ : Type*) (w m : ℕ) (gadgets : J → K) :
    MvPolynomial (GadgetInput σ w J m) K :=
  ∏ j, binaryPower (C (gadgets j)) m (fun t => X (.inr (j,t)))

omit [Fintype K] in
/-- The entire scalar product is a straight-line circuit of linear size in the
number of multiplicity bits. -/
theorem circuitSize_gadgetProduct (σ : Type*) (w m : ℕ) (gadgets : J → K) :
    circuitSize (gadgetProduct σ w m gadgets) ≤ Fintype.card J*(5*m+1) := by
  let R := MvPolynomial (GadgetInput σ w J m) K
  let t (j : J) : R := binaryPower (C (gadgets j)) m (fun i => X (.inr (j,i)))
  have ht (j : J) : circuitSize (t j) ≤ 5*m := by
    let p := (Program.nil : Program K (GadgetInput σ w J m) 0)
    obtain ⟨q, _, u, hu⟩ := binaryPower_wires p (C (gadgets j)) (hasWire_const p _) m
      (fun i => X (.inr (j,i))) (fun _ => hasWire_var p _)
    exact circuitSize_le_iff.mpr ⟨_, by simp, ⟨q,u⟩, hu⟩
  have hs (S : Finset J) : circuitSize (∏ j ∈ S, t j) ≤ S.card * (5*m+1) := by
    induction S using Finset.induction_on with
    | empty => simpa using (circuitSize_C (σ := GadgetInput σ w J m) (1 : K)).le
    | insert j S hj ih =>
      rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.add_mul, one_mul]
      have := ht j
      exact (circuitSize_binOp_le .mul ..).trans (by omega)
  exact hs Finset.univ

/-- One chart circuit works on raw index and gadget multiplicity inputs. The old
scalar slot is wired to one and the variable gadget product is applied at the output. -/
theorem exists_gadgetEntryCircuit (φ : E →+* K) (q H width w s m : ℕ) (hq : 0 < q)
    (hw : 2*H*q+3*H+q+width+1 < 2^w) (g : ι → MvPolynomial (Option σ) E)
    (hwidth : width = (q-1) * ∑ t, (g t).totalDegree) (hg : ∀ t, circuitSize (g t) ≤ s)
    (gadgets : J → E) :
    ∃ n ≤ entryGateBudget (Fintype.card ι) (Fintype.card (Option σ)) s
        (q-1).size (Fintype.card Kˣ-1).size w + Fintype.card J*(5*m+1)+1,
      ∃ c : Circuit K (GadgetInput σ w J m) n, ∀ (b : E) (e μ k : Exponent σ),
      Fits H e → Fits H μ → Fits H k → ∀ (x : Option σ → Kˣ) (δ : J → ℕ),
      (∀ j, δ j < 2^m) →
        c.eval id (Sum.elim (queryAssignment q H width w x (encode w H e μ k) 1 (φ b))
          (fun (j,i) => if (δ j).testBit i.val then 1 else 0)) =
        pathSummand φ q g (∏ j, gadgets j^(δ j)) b e μ k x := by
  let A := GadgetInput σ w J m
  let G := gadgetProduct σ w m (φ ∘ gadgets)
  obtain ⟨n,hn,c,hc⟩ := exists_rawEntryCircuit φ q H width w s hq hw g hwidth hg
  let c' := c.subst (fun i => Sum.inl (Sum.inl i : A)) id
  obtain ⟨u,hu⟩ := circuitSize_spec G
  refine ⟨n+circuitSize G+1, Nat.add_le_add_right (Nat.add_le_add hn
    (circuitSize_gadgetProduct σ w m (φ ∘ gadgets))) _, c'.combine .mul u, ?_⟩
  intro b e μ k he hm hk x δ hδ
  let input := queryAssignment q H width w x (encode w H e μ k) (1 : K) (φ b)
  let bits : J × Fin m → K := fun (j,i) => if (δ j).testBit i.val then 1 else 0
  let z := Sum.elim input bits
  have hbase : c'.eval id z = pathSummand φ q g 1 b e μ k x := by
    simp only [c', Circuit.eval_subst, Sum.elim_inl]
    change c.eval id (queryAssignment q H width w x (encode w H e μ k) 1 (φ b)) = _
    simpa only [map_one] using hc 1 b e μ k he hm hk x
  have hu' : u.eval id z = eval z G := by
    refine Eq.trans ?_ (congrArg (eval z) hu)
    rw [Circuit.polynomial, Circuit.eval_hom]
    congr 1 <;> funext i <;> simp
  have hbits (j : J) : (eval z ∘ (fun i : Fin m => X (Sum.inr (j,i)))) =
      fun i => if (δ j).testBit i.val then (1 : K) else 0 := by
    funext i
    rw [Function.comp_apply, eval_X]
    rfl
  have prod : eval z G = φ (∏ j, gadgets j ^ δ j) := by
    simp only [G, gadgetProduct, map_prod, map_binaryPower, eval_C, hbits, map_pow]
    exact Finset.prod_congr rfl (fun j _ => binaryPower_testBit _ _ _ (hδ j))
  change (c'.combine .mul u).eval id z = _
  rw [Circuit.eval_combine, hbase, hu', prod]
  simp only [BinOp.apply, pathSummand, map_one, one_mul]
  split_ifs <;> ring

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamContractionReplay

/-! # Finite dictionary of signed accepting stack witnesses

The dictionary contains only the exact consumed bits of a branch, with its actual terminal
sign. Distinct children of the same binary instruction keep different leading bits even
when their destinations and all subsequent tape contents agree. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Replay

open VPVNP.RAMTape TeamPrivateFragment
open scoped BigOperators

variable {K Q : Type} [DecidableEq K]

private def prepend (b : Bool) : (List Bool × Bool) ↪ List Bool × Bool where
  toFun p := (b :: p.1,p.2)
  inj' := by rintro ⟨x,s⟩ ⟨y,t⟩ h; simpa using h

private theorem branches_disjoint (l h : Finset (List Bool × Bool)) :
    Disjoint (l.map (prepend false)) (h.map (prepend true)) := by
  rw [Finset.disjoint_left]
  rintro _ hl hh
  obtain ⟨⟨xs,s⟩,_,rfl⟩ := Finset.mem_map.mp hl
  obtain ⟨⟨ys,t⟩,_,eq⟩ := Finset.mem_map.mp hh
  change (true::ys,t) = (false::xs,s) at eq
  simp at eq

private theorem mem_branch (b c : Bool) (bs : List Bool) (z : Bool) (l : Finset (List Bool × Bool)) :
    (c::bs,z) ∈ l.map (prepend b) ↔ b = c ∧ (bs,z) ∈ l := by
  constructor
  · intro h; obtain ⟨⟨x,y⟩,hm,eq⟩ := Finset.mem_map.mp h
    simp [prepend] at eq
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
    exact ⟨rfl,hm⟩
  · rintro ⟨rfl,h⟩; exact Finset.mem_map.mpr ⟨(bs,z),h,rfl⟩

private theorem nil_not_branch (b z : Bool) (l : Finset (List Bool × Bool)) :
    ([],z) ∉ l.map (prepend b) := by
  intro h; obtain ⟨⟨xs,s⟩,_,eq⟩ := Finset.mem_map.mp h
  change (b :: xs,s) = ([],z) at eq
  simp at eq

/-- All actual accepting leaves at this clock, retaining each branch's consumed bit list
and the negative flag of its terminal control state. -/
def leaves (C : StackCode K Q) (negative : Q → Bool) : ℕ → Q → Stacks K → Finset (List Bool × Bool)
  | 0, _, _ => ∅
  | n+1, q, s => match C q with
    | .push i b u => leaves C negative n u (Function.update s i (b::s i))
    | .pop i f => leaves C negative n (f (s i).head?) (Function.update s i (s i).tail)
    | .goto u => leaves C negative n u s
    | .choose low high => (leaves C negative n low s).map (prepend false) ∪
        (leaves C negative n high s).map (prepend true)
    | .halt ok => if ok then {([],negative q)} else ∅

/-- Signed stack value is exactly the integer sum over this finite dictionary. -/
theorem paths_eq_sum (C : StackCode K Q) (negative : Q → Bool) (t : ℕ) (q : Q) (s : Stacks K) :
    TeamStack.paths C negative t q s = ∑ x ∈ leaves C negative t q s, TeamTape.haltWeight true x.2 := by
  induction t generalizing q s with
  | zero => simp [TeamStack.paths,leaves]
  | succ n ih =>
    cases op : C q with
    | choose low high =>
      simp only [TeamStack.paths,leaves,op,ih]
      rw [Finset.sum_union (branches_disjoint _ _), Finset.sum_map, Finset.sum_map]
      rfl
    | halt b => cases b <;> simp [TeamStack.paths,leaves,op,TeamTape.haltWeight]
    | _ => simp [TeamStack.paths,leaves,op,ih]

private def signAt (negative : Q → Bool) (q : Q × List Bool) : Option Bool :=
  if q.2.isEmpty then some (negative q.1) else none

private theorem mem_iff_observe (C : StackCode K Q) (negative : Q → Bool) (t : ℕ) (q : Q) (s : Stacks K)
    (bs : List Bool) (z : Bool) :
    (bs,z) ∈ leaves C negative t q s ↔ observe (replay C) (signAt negative) t (q,bs) s = some z := by
  induction t generalizing q s bs with
  | zero => simp [leaves,observe]
  | succ n ih =>
    cases op : C q with
    | choose low high =>
      cases bs with
      | nil =>
        simp only [leaves,op,Finset.mem_union,nil_not_branch,false_or,observe,replay]
        simp
      | cons b bs =>
        simp only [leaves,op,Finset.mem_union,mem_branch,observe,replay]
        cases b <;> simp [ih]
    | halt ok => cases ok <;> cases bs <;> simp [leaves,op,observe,replay,signAt,eq_comm]
    | _ => simp [leaves,op,observe,replay,Function.comp_def,ih]

/-- Membership is equivalent to a literal deterministic replay consuming exactly this
choice string and reaching the indicated sign at an accepting control, before timeout. -/
theorem mem_leaves_iff (C : StackCode K Q) (negative : Q → Bool) (t : ℕ) (q : Q)
    (s : Stacks K) (bs : List Bool) (z : Bool) :
    (bs,z) ∈ leaves C negative t q s ↔ ∃ m < t, ∃ u out,
      StackRuns (replay C) m (q,bs) s (u,[]) out ∧ C u = .halt true ∧ negative u = z := by
  rw [mem_iff_observe,observe_iff]
  constructor
  · rintro ⟨m,hm,⟨u,tail⟩,out,run,hr,hz⟩
    cases tail with
    | cons b bs => simp [signAt] at hz
    | nil =>
      have hneg : negative u = z := by simpa [signAt] using hz
      have hsrc : C u = .halt true := by
        cases h : C u <;> simp [replay,h] at hr ⊢
        exact hr
      exact ⟨m,hm,u,out,run,hsrc,hneg⟩
  · rintro ⟨m,hm,u,out,run,hr,hz⟩
    exact ⟨m,hm,(u,[]),out,run,by simp [replay,hr],by simp [signAt,hz]⟩

/-- No consumed tape has two accepting terminal signs. -/
theorem sign_unique (C : StackCode K Q) (negative : Q → Bool) (t : ℕ) (q : Q)
    (s : Stacks K) (bs : List Bool) {x y : Bool} (hx : (bs,x) ∈ leaves C negative t q s)
    (hy : (bs,y) ∈ leaves C negative t q s) : x = y :=
  Option.some.inj (((mem_iff_observe ..).mp hx).symm.trans ((mem_iff_observe ..).mp hy))

end TeamContraction.Replay

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteOutputProduct

/-! # Local field multipliers in the finite-field processors

A fixed finite field is held in the finite control. Each local table lookup
can multiply the accumulator by the element attached to its selected control
label. Compiling the accumulator preserves the instruction count, and the
literal one-hot field machine realizes the resulting path products.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldStack

open VPVNP.RAMTape VPVNP.UniversalMachine StackCompiler Filter

variable {K Q : Type} [DecidableEq K] {F : Type*} [Field F] [Fintype F]

/-- Sum of the products of local field weights on the accepting paths. -/
def productPaths (c : StackCode K Q) (factor terminal : Q → F) : ℕ → Q → Stacks K → F
  | 0, _, _ => 0
  | t+1, q, s => factor q * (match c q with
    | .push k b r => productPaths c factor terminal t r (Function.update s k (b :: s k))
    | .pop k f => productPaths c factor terminal t (f (s k).head?) (Function.update s k (s k).tail)
    | .goto r => productPaths c factor terminal t r s
    | .choose l r => productPaths c factor terminal t l s + productPaths c factor terminal t r s
    | .halt b => if b then terminal q else 0)

/-- The field accumulator uses one of finitely many control states. Its numbering
works for fields in any type universe. -/
abbrev ProductState (Q : Type) (F : Type*) [Fintype F] := Q × Fin (Fintype.card F)

/-- Each transition carries its running product into the following control label. -/
noncomputable def productCode (c : StackCode K Q) (factor : Q → F) : StackCode K (ProductState Q F) :=
  fun x => (c x.1).rename id
    (fun q => (q, Fintype.equivFin F ((Fintype.equivFin F).symm x.2 * factor x.1)))

/-- The last instruction's factor and terminal output are included at an accepting halt. -/
noncomputable def productOutput (factor terminal : Q → F) (x : ProductState Q F) : F :=
  (Fintype.equivFin F).symm x.2 * factor x.1 * terminal x.1

/-- One elementary instruction suffices for each source instruction with field weight.
Branch multiplicities and the initial accumulator are retained exactly. -/
theorem productCode_value (c : StackCode K Q) (factor terminal : Q → F) (t : ℕ) (q : Q)
    (s : Stacks K) (acc : F) :
    paths (productCode c factor) (productOutput factor terminal) t (q,Fintype.equivFin F acc) s =
      acc * productPaths c factor terminal t q s := by
  induction t generalizing q s acc with
  | zero => simp [paths, productPaths]
  | succ t ih =>
    rw [paths, productPaths]
    cases h : c q <;> simp only [productCode, Equiv.symm_apply_apply, h, StackOp.rename,
      id_eq, Function.comp_apply, ih, productOutput]
    all_goals simp [mul_assoc, mul_add, mul_ite]

variable [Fintype K] [Fintype Q]

/-- A single fixed literal field program realizes the weighted local validator at
every sufficiently large processor length, including arbitrary link and advice bits. -/
theorem eventually_product_program (input : K) (u : ℕ) (hu : 1 ≤ u) (hexp : 2*(u+2)+1 ≤ 100)
    (src : StackCode K Q) (factor terminal : Q → F) (start : Q) :
    ∃ P : Program, ∀ᶠ n : ℕ in atTop, ∀ payload : Word,
      let raw := programPrefix P ++ payload
      raw.length = n → FPath.U F raw.get =
        productPaths src factor terminal (n^u) start (labeledInput input raw) := by
  let q := (start,Fintype.equivFin F 1)
  refine ⟨clockedMachine input u (productCode src factor) (productOutput factor terminal) q, ?_⟩
  filter_upwards [eventually_prefix_value input u hu hexp (productCode src factor)
    (productOutput factor terminal) q] with n compiled
  intro payload raw hlen
  simpa only [q, productCode_value, one_mul] using compiled payload hlen

end FieldStack

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPowerSites

/-! # Reading the unique unary power positions of an expanded pack -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening MvPolynomial
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {Param Gadget Team E : Type*}

/-- Read back the two counter arrays of a passing factor. On a failed factor
the readback is immaterial and is set to zero. -/
def counters (z : Entry Param Gadget) : (Param →₀ ℕ) × (Gadget →₀ ℕ) :=
  WithZero.recZeroCoe 0 Multiplicative.toAdd z

@[simp] theorem counters_passed (μ : Param →₀ ℕ) (δ : Gadget →₀ ℕ) :
    counters (passed μ δ) = (μ, δ) := rfl

private theorem passed_counters {z : Entry Param Gadget} (hz : z ≠ 0) :
    passed (counters z).1 (counters z).2 = z := by
  induction z using WithZero.recZeroCoe with
  | zero => contradiction
  | coe z => rfl

/-- A product of passing entries retains the sum of both independent tallies. -/
theorem counters_prod {A : Type*} [Fintype A] (f : A → Entry Param Gadget)
    (hp : ∀ i, f i ≠ 0) :
    (∏ i, f i) = passed (∑ i, (counters (f i)).1) (∑ i, (counters (f i)).2) := by
  let g := fun i => Multiplicative.ofAdd (counters (f i))
  have hfg (i) : f i = WithZero.coeMonoidHom (g i) := (passed_counters (hp i)).symm
  simp_rw [hfg]
  rw [← map_prod, ← ofAdd_sum]
  change WithZero.coeMonoidHom (Multiplicative.ofAdd (∑ i, counters (f i))) = _
  apply congrArg (fun z : (Param →₀ ℕ) × (Gadget →₀ ℕ) => WithZero.coeMonoidHom (Multiplicative.ofAdd z))
  apply Prod.ext
  · exact map_sum (AddMonoidHom.fst _ _) _ _
  · exact map_sum (AddMonoidHom.snd _ _) _ _

/-- The original unary positions survive as distinct sites. Outside those
sites no parameter exponent is accumulated, even inside a grouped gadget. -/
structure PowerSites (Team Param Gadget : Type*) (b : ℕ) (N : Network D P bits)
    (tags : N.Tables (Entry Param Gadget)) where
  /-- One physical site per batch, parameter and place in the count word. -/
  site : Team × Param × Fin b ↪ N.Site
  /-- At that site the exponent is zero or the specified power of two. -/
  named : ∀ w z x, (counters (tags (site w) z x)).1 = 0 ∨
    (counters (tags (site w) z x)).1 = Finsupp.single w.2.1 (2 ^ w.2.2.val)
  /-- Every other site is a Boolean or gadget factor with zero parameter tally. -/
  other : ∀ v, v ∉ Set.range site → ∀ z x, (counters (tags v z x)).1 = 0

variable {N : Network D P bits} {tags : N.Tables (Entry Param Gadget)}
variable (sites : PowerSites Team Param Gadget b N tags)

/-- The actual unary selections recovered from a complete network assignment. -/
noncomputable def PowerSites.use (a : N.Assignment) (x : Ports bits) (t : Team)
    (p : Param) (j : Fin b) : Bool :=
  decide ((counters (N.read tags a x (sites.site (t,p,j)))).1 ≠ 0)

variable [Fintype Param] [Fintype Team]

/-- The local tallies at every vertex equal the sum of the readback words
at the surviving unary factors. -/
theorem PowerSites.sum_exponents (a : N.Assignment) (x : Ports bits) :
    (∑ v, (counters (N.read tags a x v)).1) = ∑ t, batchExponent (sites.use a x t) := by
  let F := fun v => (counters (N.read tags a x v)).1
  have hnamed (w : Team × Param × Fin b) : F (sites.site w) =
      Finsupp.single w.2.1 (if sites.use a x w.1 w.2.1 w.2.2 then 2 ^ w.2.2.val else 0) := by
    obtain ⟨t,p,j⟩ := w
    rcases sites.named (t,p,j) (fun e => a e.val) (fun i => x i.val) with hz | hbit
    · change F (sites.site _) = 0 at hz
      simpa only [PowerSites.use, show (counters (N.read tags a x (sites.site (t,p,j)))).1 = 0 from hz,
        ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, Finsupp.single_zero] using hz
    · change F (sites.site _) = Finsupp.single p (2 ^ j.val) at hbit
      have hn : F (sites.site (t,p,j)) ≠ 0 := by simp [hbit]
      change F (sites.site _) = Finsupp.single p (if decide (F (sites.site _) ≠ 0) then _ else _)
      rw [ite_eq_left (decide_eq_true hn)]
      exact hbit
  have hred : (∑ v, F v) = ∑ v ∈ Finset.univ.map sites.site, F v := by
    apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro v _ hv
    have h : v ∉ Set.range sites.site := fun ⟨w,hw⟩ => hv (Finset.mem_map.mpr ⟨w,Finset.mem_univ _,hw⟩)
    exact sites.other v h _ _
  rw [hred, Finset.sum_map]
  simp only [hnamed, Fintype.sum_prod_type, batchExponent, Finsupp.single_finsetSum]

/-- Every passing assigned term is literally one monomial of degree within
the residue bound, and its coefficient is the product of gadget entries
raised to their counted multiplicities. -/
theorem PowerSites.interpret_assignment [CommSemiring E] (values : Gadget → E)
    (a : N.Assignment) (x : Ports bits) (hpass : assignmentEntry N tags a x ≠ 0) :
    interpret values (assignmentEntry N tags a x) =
      monomial (∑ t, batchExponent (sites.use a x t))
        ((∑ v, (counters (N.read tags a x v)).2).prod fun g n => values g ^ n) := by
  have hv := Finset.prod_ne_zero_iff.mp hpass
  rw [assignmentEntry, counters_prod _ (fun v => hv v (Finset.mem_univ _)),
    interpret_passed, sites.sum_exponents]

/-- The exponents are grouped by original batch; scalar multiplicities
are grouped by the team to which the corresponding site was assigned. -/
noncomputable def PowerSites.tally (owner : N.Site → Team) (a : N.Assignment)
    (x : Ports bits) : Tally Team Param Gadget b where
  powers := sites.use a x
  counts t g := ∑ v : {v : N.Site // owner v = t}, (counters (N.read tags a x v.val)).2 g

omit [Fintype Param] in
/-- The counts sent to the other teams recover every gadget multiplicity. -/
theorem PowerSites.sum_counts (owner : N.Site → Team) (a : N.Assignment)
    (x : Ports bits) (g : Gadget) :
    (∑ t, (sites.tally owner a x).counts t g) = (∑ v, (counters (N.read tags a x v)).2) g := by
  rw [Finsupp.finsetSum_apply]
  exact Fintype.sum_fiberwise owner (fun v => (counters (N.read tags a x v)).2 g)

/-- Interpret all passing assignments in the input format of the residue
reader. Each path is a genuine assignment of every internal cable. -/
theorem PowerSites.value_eq_passing_tallies [Field E] [Fintype Gadget]
    (owner : N.Site → Team) (values : Gadget → E) (x : Ports bits) :
    N.value (fun v a y => interpret values (tags v a y)) x =
      ∑ z : {z : N.Assignment // assignmentEntry N tags z x ≠ 0},
        monomial (sites.tally owner z.val x).exponents
          ((sites.tally owner z.val x).coefficient values) := by
  rw [value_eq_passing_sum]
  rw [Finset.sum_subtype (p := fun z => assignmentEntry N tags z x ≠ 0) _
    (fun z => by simp)]
  apply Finset.sum_congr rfl
  intro z _
  rw [sites.interpret_assignment values z.val x z.property, Finsupp.prod_pow]
  congr 1
  unfold Tally.coefficient
  simp_rw [sites.sum_counts]

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenAddressReplacement

/-!
# Exact combining step for all seed addresses

One public profile is a tuple of attained histograms, one per seed. The
combined profile network has one physical copy of the appropriate selector
wiring at each seed; its internal wire assignments remain private.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A] (e : PaidIdentity K D m) (j : A → ℕ)

/-- Public counts at each seed: the histogram must be attained by a word of
the matched block length, including the unique empty word at an empty match. -/
abbrev ProfileCounts := ∀ a : A, ↥(Finset.univ.image (@Profile.histogram e.count (j a)))

omit [Fintype A] in
/-- Counts in an attained histogram sum to the number of matched blocks. -/
theorem profileCounts_total (q : ProfileCounts e j) (a : A) :
    ∑ u, (q a).val u = j a := by
  obtain ⟨word, _, hw⟩ := Finset.mem_image.mp (q a).property
  rw [← hw]
  simpa using (Profile.cableWidth word rfl (fun _ => 1)).symm

variable {p : Pack D P bits K} (t : AddressPartition p.layout A)
variable (b : ∀ a, Bundle p.layout (t.part a) (j a * m))

/-- Concrete local histogram network on the slots exposed by this seed. -/
noncomputable def seedNetwork (q : ProfileCounts e j) (a : A) :=
  (b a).expose (e.profile (j a) (q a).val)

/-- Local tables that enforce the histogram and the order of the selected old slots. -/
noncomputable def seedTables (first : Fin D × Bool) (q : ProfileCounts e j) (a : A) :
    (seedNetwork e j t b q a).Tables K :=
  (b a).exposeTables _ (e.profileTables (j a) (q a).val first)

/-- Product of all physical seed networks realizes the joint wire equality
when summed over all public profile tuples. -/
theorem sum_seedNetworks (first : Fin D × Bool) (s : Ports (p.layout.cutWidths t.selected)) :
    p.layout.cutEquality t.selected s = ∑ q : ProfileCounts e j,
      (t.parallel (seedNetwork e j t b q)).value
        (t.parallelTables (seedNetwork e j t b q) (seedTables e j t b first q)) s := by
  rw [t.equality_product]
  simp only [AddressPartition.parallel_value]
  let H := fun a => Finset.univ.image (@Profile.histogram e.count (j a))
  let val := fun a (q : ↥(H a)) =>
    (e.profile (j a) q.val).value (e.profileTables (j a) q.val first) ((b a).gather (t.inputs s a))
  have hsum (a : A) : p.layout.cutEquality (t.part a) (t.inputs s a) = ∑ q : ↥(H a), val a q := by
    rw [(b a).cutEquality_gather]
    exact (e.profile_sum (j a) first _).symm.trans (Finset.sum_coe_sort (H a) _).symm
  simp_rw [hsum, Fintype.prod_sum]
  rfl

/-- One simultaneous shortening operation. Its choices depend only on the
public tuple of histogram counts. -/
noncomputable def combineSeeds (first : Fin D × Bool) : Replacement p := by
  let ix := (Fintype.equivFin (ProfileCounts e j)).symm
  exact {
    cables := t.selected
    count := Fintype.card (ProfileCounts e j)
    profile i := t.parallel (seedNetwork e j t b (ix i))
    entry i := t.parallelTables _ (seedTables e j t b first (ix i))
    joint s := (sum_seedNetworks e j t b first s).trans (ix.sum_comp (fun q =>
      (t.parallel (seedNetwork e j t b q)).value
        (t.parallelTables _ (seedTables e j t b first q)) s)).symm }

/-- The concrete output pack indexed directly by its public histogram tuple. -/
noncomputable def seedOutput (first : Fin D × Bool) (q : ProfileCounts e j) : Pack D P bits K :=
  let G := t.parallel (seedNetwork e j t b q)
  let T := t.parallelTables (seedNetwork e j t b q) (seedTables e j t b first q)
  ⟨(p.layout.cut t.selected).sew G, (p.layout.cut t.selected).sewTables G
    (p.layout.cutTables t.selected p.table) T⟩

/-- The direct histogram indexing gives exactly the summands of the adaptive step. -/
theorem branch_eq_seedOutput (first : Fin D × Bool) (i : Fin (Fintype.card (ProfileCounts e j))) :
    (combineSeeds e j t b first).branch i =
      seedOutput e j t b first ((Fintype.equivFin (ProfileCounts e j)).symm i) := rfl

/-- The pointwise pack identity, summed over the public count tuples themselves. -/
theorem sum_seedOutputs (first : Fin D × Bool) (x : Ports bits) :
    p.tensor x = ∑ q : ProfileCounts e j, (seedOutput e j t b first q).tensor x :=
  p.layout.value_replace t.selected p.table _ _ (sum_seedNetworks e j t b first) x

/-- Independent simultaneous profile choices give an exact sum of actual
full packs, valid under every assignment to the original free connections. -/
theorem combineSeeds_exact (first : Fin D × Bool) (x : Ports bits) :
    p.tensor x = ∑ i, ((combineSeeds e j t b first).branch i).tensor x :=
  (combineSeeds e j t b first).sum_branches x

end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzPlane

/-!
# Proper and cocompact congruence actions on the hyperbolic plane

The geometric tile host in §5.1 uses the curvature-minus-one upper half-plane.
The integral matrix representation acts properly, cocompactly and freely at
every positive level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane
open scoped MatrixGroups Pointwise

/-- The integral units at a level taking some point of `A` into `B`. -/
def movers (l : ℕ) (A B : Set ℍ) : Set (gamma l) :=
  {u | ((gammaSL l u) • A ∩ B).Nonempty}

/-- Properness of the real special-linear action and discreteness of the quaternion order give
finitely many possible translates intersecting any two fixed compact regions. -/
theorem finite_movers (l : ℕ) {A B : Set ℍ} (hA : IsCompact A) (hB : IsCompact B) :
    (movers l A B).Finite := by
  let S := {g : SL(2,ℝ) | (g • A ∩ B).Nonempty}
  have hc : IsCompact S := ProperSMul.isCompact_setOfPred_inter_nonempty hA hB
  let v (u : gamma l) := u.val.val
  have hi : Function.Injective v := Units.val_injective.comp Subtype.val_injective
  apply ((split_preimage_compact_finite (hc.image continuous_subtype_val)).preimage hi.injOn).subset
  intro u hu
  exact ⟨gammaSL l u,hu,rfl⟩

/-- Freeness of the action of each positive congruence level. -/
theorem eq_one_of_fix {l : ℕ} (u : gamma (l+1)) (z : ℍ) (hf : gammaSL (l+1) u • z = z) :
    u = 1 := by
  classical
  have hpow (k : ℕ) : gammaSL (l+1) (u^k) • z = z := by
    induction k with
    | zero => simp
    | succ k h => rw [pow_succ,map_mul,mul_smul,hf,h]
  have hfins := finite_movers (l+1) (isCompact_singleton (x := z)) (isCompact_singleton (x := z))
  let := hfins.fintype
  let f (k : ℕ) : movers (l+1) {z} {z} :=
    ⟨u^k, z, ⟨z,rfl,hpow k⟩,rfl⟩
  have hfin : IsOfFinOrder u := by
    by_contra hn
    apply not_injective_infinite_finite f
    intro i j hij
    exact (injective_pow_iff_not_isOfFinOrder.mpr hn) (congrArg Subtype.val hij)
  obtain ⟨k,hk,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  apply Subtype.ext
  exact eq_one_of_finite_order (gamma_le_one l u.2)
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,congrArg Subtype.val he⟩)

/-- In particular no central sign is collapsed on passing to the projective special linear group. -/
theorem gammaPSL_injective (l : ℕ) :
    Function.Injective ((QuotientGroup.mk' (Subgroup.center SL(2,ℝ))).comp (gammaSL (l+1))) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro u hu
  have hc : gammaSL (l+1) u ∈ Subgroup.center SL(2,ℝ) := (QuotientGroup.eq_one_iff _).mp hu
  obtain ⟨a,ha,he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  have hg : (gammaSL (l+1) u)^2 = 1 := by
    apply Subtype.ext
    change ((gammaSL (l+1) u).val)^2 = (1 : Mat)
    rw [← he,← map_pow]
    have h2 : a^2 = 1 := by simpa using ha
    rw [h2,map_one]
  have hpow : u^2 = 1 := gammaSL_injective _ (by rw [map_pow,hg,map_one])
  exact Subtype.ext (eq_one_of_finite_order (gamma_le_one l u.2)
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,congrArg Subtype.val hpow⟩))

/-- Every point lies within one uniform radius of some translate of the base site. -/
theorem orbit_covers_balls (l : ℕ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ z : ℍ,
    ∃ u : gamma l, dist z (gammaSL l u • I) ≤ R := by
  obtain ⟨K,hK,hmeet⟩ := exists_compact_representatives l
  have hi : IsCompact ((fun g : SL(2,ℝ) => g • I) '' K) := hK.image (by fun_prop)
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall I).mp hi.isBounded
  refine ⟨max r 0,le_max_right _ _,?_⟩
  intro z
  obtain ⟨u,hu⟩ := hmeet z.toSL2R
  have hm := hr ⟨gammaSL l u * z.toSL2R,hu,rfl⟩
  change dist ((gammaSL l u * z.toSL2R) • I) I ≤ r at hm
  rw [mul_smul,toSL2R_smul_I] at hm
  refine ⟨u⁻¹,?_⟩
  rw [← dist_smul (gammaSL l u) z, map_inv,smul_inv_smul]
  exact hm.trans (le_max_left _ _)

/-- A compact set of plane points has only finitely many orbit-site addresses. -/
theorem finite_sites (l : ℕ) {K : Set ℍ} (hK : IsCompact K) :
    {u : gamma l | gammaSL l u • I ∈ K}.Finite :=
  (finite_movers l (isCompact_singleton (x := I)) hK).subset
    (fun u hu => ⟨gammaSL l u • I,⟨I,rfl,rfl⟩,hu⟩)

/-- The closed Dirichlet tile about the base site. Boundary ties are included. -/
def dirichlet (l : ℕ) : Set ℍ := {z | ∀ u : gamma l, dist z I ≤ dist z (gammaSL l u • I)}

/-- The closed tile is contained in a uniform ball. -/
theorem dirichlet_bounded (l : ℕ) : ∃ R : ℝ, 0 ≤ R ∧ dirichlet l ⊆ Metric.closedBall I R := by
  obtain ⟨R,hR,hc⟩ := orbit_covers_balls l
  refine ⟨R,hR,?_⟩
  intro z hz
  obtain ⟨u,hu⟩ := hc z
  exact (hz u).trans hu

/-- Compactness of each closed Dirichlet tile in the hyperbolic metric. -/
theorem dirichlet_compact (l : ℕ) : IsCompact (dirichlet l) := by
  obtain ⟨R,_,h⟩ := dirichlet_bounded l
  apply (ProperSpace.isCompact_closedBall I R).of_isClosed_subset _ h
  rw [show dirichlet l = ⋂ u : gamma l, {z : ℍ | dist z I ≤ dist z (gammaSL l u • I)} by
    ext z; simp [dirichlet]]
  exact isClosed_iInter (fun _ => isClosed_le (by fun_prop) (by fun_prop))

/-- Every orbit meets the compact tile, by minimizing over finitely many possible nearest sites. -/
theorem exists_mem_dirichlet (l : ℕ) (z : ℍ) : ∃ u : gamma l, gammaSL l u • z ∈ dirichlet l := by
  classical
  let K := Metric.closedBall z (dist z I)
  have hfin := finite_sites l (ProperSpace.isCompact_closedBall z (dist z I))
  let s := hfin.toFinset
  have hone : (1 : gamma l) ∈ s := by
    apply hfin.mem_toFinset.mpr
    simp [Metric.mem_closedBall,dist_comm]
  obtain ⟨u,hu,hmin⟩ := s.exists_min_image (fun v => dist z (gammaSL l v • I)) ⟨1,hone⟩
  have best (v : gamma l) : dist z (gammaSL l u • I) ≤ dist z (gammaSL l v • I) := by
    by_cases hv : v ∈ s
    · exact hmin v hv
    · have hv' : ¬ dist z (gammaSL l v • I) ≤ dist z I := by
        intro he
        apply hv
        exact hfin.mem_toFinset.mpr (by simpa [Metric.mem_closedBall,dist_comm] using he)
      have he := hmin 1 hone
      simp only [map_one,one_smul] at he
      exact he.trans (le_of_not_ge hv')
  refine ⟨u⁻¹,?_⟩
  intro v
  rw [← dist_smul (gammaSL l u) (gammaSL l u⁻¹ • z),map_inv,smul_inv_smul]
  rw [← dist_smul (gammaSL l u) ((gammaSL l u)⁻¹ • z),smul_inv_smul,← mul_smul,← map_mul]
  exact best (u*v)

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverMotionAddress

/-!
# Moving a frame with a finite tile-address table

A denominator-`7^a` motion can consult the fixed low residue of an input tile,
move one chosen representative, and multiply the resulting frame by an integral
correction. Its correction at output depth `d` depends only on the input
address at depth `d + 2a`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open BorderVNP.Hecke

/-- Right cosets of a congruence subgroup within the base lattice. -/
abbrev Tile (d : ℕ) := Cosets ((lattice d).subgroupOf (lattice 1))

/-- Tile address of a member of the base lattice. -/
noncomputable abbrev tile (d : ℕ) (x : lattice 1) : Tile d := coset _ x

/-- The right-coset address criterion, evaluated in the real matrix group. -/
theorem tile_eq_iff (d : ℕ) (x y : lattice 1) :
    tile d x = tile d y ↔ (y:SL) * (x:SL)⁻¹ ∈ lattice d := by
  exact Quotient.eq.trans QuotientGroup.rightRel_apply

/-- Congruence levels in the real matrix group are nested. -/
theorem lattice_antitone : Antitone lattice := by
  intro i j hij x hx
  obtain ⟨u,rfl⟩ := hx
  exact ⟨⟨u.val,Cover.gamma_antitone hij u.property⟩,rfl⟩

/-- The representative from the fixed low-level table. -/
noncomputable def lowRepresentative (a : ℕ) (x : lattice 1) : lattice 1 :=
  (tile (1+2*a) x).out

/-- A finite-residue correction before passage to its output address. -/
noncomputable def correction {g : SL} {a : ℕ} (hg : Clears g a) (x : lattice 1) : lattice 1 :=
  ⟨g * ((x:SL) * ((lowRepresentative a x : lattice 1):SL)⁻¹) * g⁻¹,
    conjugate_lattice hg 1 <| (tile_eq_iff _ _ _).mp
      (show tile (1+2*a) (lowRepresentative a x) = tile (1+2*a) x from Quotient.out_eq _)⟩

/-- The low-level motion and the deck correction implement the same motion as the full matrix. -/
theorem correction_formula {g : SL} {a : ℕ} (hg : Clears g a) (x : lattice 1) :
    (correction hg x : SL) * (g * (lowRepresentative a x : SL)) = g * (x:SL) := by
  change g * ((x:SL) * (lowRepresentative a x : SL)⁻¹) * g⁻¹ * (g * (lowRepresentative a x : SL)) = _
  group

/-- The correction at output depth `d` is determined by the input residue at `d+2a`. -/
theorem correction_residue {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d)
    (x y : lattice 1) (h : tile (d+2*a) x = tile (d+2*a) y) :
    tile d (correction hg x) = tile d (correction hg y) := by
  have hr := (tile_eq_iff _ _ _).mp h
  have hl : lowRepresentative a x = lowRepresentative a y :=
    congrArg Quotient.out ((tile_eq_iff _ _ _).mpr (lattice_antitone (by omega) hr))
  apply (tile_eq_iff _ _ _).mpr
  change (g*((y:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹) *
      (g*((x:SL)*(lowRepresentative a x : SL)⁻¹)*g⁻¹)⁻¹ ∈ lattice d
  rw [hl, show (g*((y:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹) *
      (g*((x:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹)⁻¹ =
      g*((y:SL)*(x:SL)⁻¹)*g⁻¹ from by group]
  exact conjugate_lattice hg d hr

/-- A motion implemented on addresses alone. The output is the address of the
integral correction, to be composed with the finite precomputed low-residue table. -/
noncomputable def motionAddress {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d) :
    Tile (d+2*a) → Tile d :=
  Quotient.lift (fun x => tile d (correction hg x)) (fun x y h =>
    correction_residue hg hd x y (Quotient.sound h))

/-- Computing on the finite address agrees with the full representative. -/
theorem motionAddress_tile {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d) (x : lattice 1) :
    motionAddress hg hd (tile (d+2*a) x) = tile d (correction hg x) := rfl

/-- The motion on a whole frame descends to the advertised level. -/
noncomputable def moveFrame {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    Cosets (lattice (d+2*a)) → Cosets (lattice d) :=
  Quotient.lift (fun x => coset _ (g*x)) fun x y h => by
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    rw [show g*y*(g*x)⁻¹ = g*(y*x⁻¹)*g⁻¹ from by group]
    exact conjugate_lattice hg d (QuotientGroup.rightRel_apply.mp h)

/-- The lifted frame law transports every point of a network by the very same motion. -/
theorem moveFrame_tile_frame {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (x : lattice 1) (frame : SL) :
    moveFrame hg d (coset _ ((x:SL)*frame)) =
    coset _ ((correction hg x : SL) * ((g*(lowRepresentative a x : SL))*frame)) := by
  change coset _ (g*((x:SL)*frame)) = _
  rw [← mul_assoc (correction hg x : SL), correction_formula, mul_assoc]

end Cover.Frame

end BorderVNP
end Computability
end OAI

end
