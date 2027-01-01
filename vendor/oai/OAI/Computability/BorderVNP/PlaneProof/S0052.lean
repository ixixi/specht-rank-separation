module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0042
public import OAI.Computability.BorderVNP.PlaneProof.S0021
public import OAI.Computability.BorderVNP.PlaneProof.S0022
public import OAI.Computability.BorderVNP.PlaneProof.S0033
public import OAI.Computability.BorderVNP.PlaneProof.S0007
public import OAI.Computability.BorderVNP.PlaneProof.S0040
public import Mathlib.Data.Rat.Cast.Order

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CrossingFactorChecker

/-!
# Wiring a local Fock-space coefficient verifier to a fused crossing

Terminal selectors decode the chosen wire state from a polynomial-size read-only table.
An old occupation mask is zero-extended to the common Fock space, the orientation fixes
the row and column, and invalid padded mode numbers suppress both output flags. The
reverse marked cut exchanges the two flags when its integral orientation sign is negative.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.KernelWrapper

open Signed Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open Lemmata.FockCircuits.CrossingCircuit
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {q H E g : ℕ} (w : WireStates H q)

private abbrev Input (q H E g : ℕ) := FusionStage.Query q H E ⊕ Fin g

private noncomputable def rom (E g : ℕ) (i : Fin (E+H)) : Expr (Input q H E g) :=
  Expr.disjoin (Finset.univ.toList.map fun a : Fin q =>
    if i.val ∈ (w.labels E a).val then .input (.inl (.inl a)) else .const false)

private theorem rom_eval (x : Fin q) (j : Fin (2*H)) (old : EnergyState E)
    (next : EnergyState (E+H)) (y : Fin g → Bool) (i : Fin (E+H)) :
    (rom w E g i).eval (Sum.elim (FusionStage.queryBits x j old next) y) =
      MaskCounter.mask (w.labels E x) i := by
  apply Bool.eq_iff_iff.mpr
  simp only [rom, Expr.eval_disjoin_true, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    MaskCounter.mask, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨a,rfl⟩, he⟩
    split_ifs at he with ha
    · have hax : a = x := of_decide_eq_true he
      exact hax ▸ ha
    · contradiction
  · intro h
    refine ⟨_, ⟨x,rfl⟩, ?_⟩
    rw [ite_eq_left h]
    simp [Expr.eval, FusionStage.queryBits]

private def oldBit (q H E g : ℕ) (i : Fin (E+H)) : Expr (Input q H E g) :=
  if h : i.val < E then .input (.inl (.inr (.inr (.inl ⟨i,h⟩)))) else .const false

private def newBit (q H E g : ℕ) (i : Fin (E+H)) : Expr (Input q H E g) :=
  .input (.inl (.inr (.inr (.inr i))))

private theorem oldBit_eval (x : Fin q) (j : Fin (2*H)) (old : EnergyState E)
    (next : EnergyState (E+H)) (y : Fin g → Bool) (i : Fin (E+H)) :
    (oldBit q H E g i).eval (Sum.elim (FusionStage.queryBits x j old next) y) =
      MaskCounter.mask (cutoffEmbedding (Nat.le_add_right E H) old) i := by
  change _ = decide (i.val ∈ old.val)
  by_cases h : i.val < E
  · simp [oldBit, h, Expr.eval, FusionStage.queryBits]
  · have hs := Finset.mem_powerset.mp (cutoffEmbedding (E := E) le_rfl old).property
    have hn : i.val ∉ old.val := fun hm => h (Finset.mem_range.mp (hs hm))
    simp [oldBit, h, Expr.eval, hn]

private def newIndex (next : EnergyState (E+H)) : Index (E+H) := cutoffEmbedding le_rfl next
private def oldIndex (old : EnergyState E) : Index (E+H) := cutoffEmbedding (Nat.le_add_right E H) old

private noncomputable def inputs (E g : ℕ) (oldFirst : Bool) :
    CoefficientFrame.Query (E+H) w.weight ⊕ Fin g → Expr (Input q H E g)
  | .inr k => .input (.inr k)
  | .inl (.inl r) => .input (.inl (.inr (.inl (Fin.castLE w.weight_le r))))
  | .inl (.inr (.inl i)) => rom w E g i
  | .inl (.inr (.inr (.inl i))) => if oldFirst then oldBit q H E g i else newBit q H E g i
  | .inl (.inr (.inr (.inr i))) => if oldFirst then newBit q H E g i else oldBit q H E g i

private noncomputable def wired (E g : ℕ) (oldFirst : Bool) :
    Frame (Input q H E g) (CoefficientFrame.Query (E+H) w.weight ⊕ Fin g) :=
  (Frame.initial id).step (inputs w E g oldFirst)

private theorem wired_eval (oldFirst : Bool) (x : Fin q) (j : Fin (2*H)) (hj : j.val < w.weight)
    (old : EnergyState E) (next : EnergyState (E+H)) (y : Fin g → Bool) :
    (wired w E g oldFirst).eval (Sum.elim (FusionStage.queryBits x j old next) y) =
      Sum.elim (CoefficientFrame.query ⟨j,hj⟩ (w.labels E x)
        (if oldFirst then oldIndex old else newIndex next)
        (if oldFirst then newIndex next else oldIndex old)) y := by
  funext v
  have he (z : Input q H E g → Bool) : (Frame.initial id).eval z = z :=
    funext (fun i => Frame.initial_eval id z i)
  simp only [wired, Frame.step_eval, he]
  rcases v with (r | i | i | i) | k
  · simp [inputs, Expr.eval, FusionStage.queryBits, CoefficientFrame.query, Fin.ext_iff, eq_comm]
  · exact rom_eval w x j old next y i
  · cases oldFirst
    · rfl
    · exact oldBit_eval x j old next y i
  · cases oldFirst
    · exact oldBit_eval x j old next y i
    · rfl
  · rfl

private noncomputable def goodMode (E g : ℕ) : Expr (Input q H E g ⊕ Bool) :=
  Expr.disjoin (Finset.univ.toList.map fun r : Fin w.weight =>
    .input (.inl (.inl (.inr (.inl (Fin.castLE w.weight_le r))))))

private theorem goodMode_eval (x : Fin q) (j : Fin (2*H)) (old : EnergyState E)
    (next : EnergyState (E+H)) (y : Fin g → Bool) (flags : Bool → Bool) :
    (goodMode w E g).eval (Sum.elim (Sum.elim (FusionStage.queryBits x j old next) y) flags) =
      decide (j.val < w.weight) := by
  apply Bool.eq_iff_iff.mpr
  simp only [goodMode, Expr.eval_disjoin_true, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨r,rfl⟩, he⟩
    have hr : Fin.castLE w.weight_le r = j := of_decide_eq_true he
    exact hr ▸ r.isLt
  · intro h
    refine ⟨_, ⟨⟨j,h⟩,rfl⟩, ?_⟩
    change decide (Fin.castLE w.weight_le (⟨j,h⟩ : Fin w.weight) = j) = true
    simp

private def orientationSign (W : ℕ) (reverse left : Bool) : ℤ :=
  if reverse && left then -sigma W else 1

private theorem unit_sign (W : ℕ) (reverse left : Bool) :
    orientationSign W reverse left = 1 ∨ orientationSign W reverse left = -1 := by
  have h := sigma_mul_self W
  have h' : sigma W = 1 ∨ sigma W = -1 := by
    have hp : (sigma W - 1) * (sigma W + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hp with h | h <;> omega
  cases reverse <;> cases left <;> simp [orientationSign]
  omega

private theorem value_swap {z : ℤ} (hz : z = 1 ∨ z = -1) (o : Bool → Bool) :
    FusionStage.signValue (fun b => o (if z = -1 then !b else b)) = z * CoefficientFrame.value o := by
  rcases hz with rfl | rfl <;> simp [FusionStage.signValue, CoefficientFrame.value]

/-- Input decoding, orientation and padded-mode checks around a signed Fock verifier. -/
noncomputable def frame (reverse left : Bool)
    (f : Frame (CoefficientFrame.Query (E+H) w.weight ⊕ Fin g) Bool) :
    Frame (Input q H E g) Bool :=
  ((f.subst (wired w E g (reverse == left))).withInput).step fun b =>
    .and (goodMode w E g) (.input (.inr (if orientationSign w.weight reverse left = -1 then !b else b)))

private theorem frame_flags (reverse left : Bool)
    (f : Frame (CoefficientFrame.Query (E+H) w.weight ⊕ Fin g) Bool)
    (x : Fin q) (j : Fin (2*H)) (old : EnergyState E) (next : EnergyState (E+H)) (y : Fin g → Bool) :
    (frame w reverse left f).eval (Sum.elim (FusionStage.queryBits x j old next) y) =
      fun b => decide (j.val < w.weight) &&
        (f.subst (wired w E g (reverse == left))).eval (Sum.elim (FusionStage.queryBits x j old next) y)
          (if orientationSign w.weight reverse left = -1 then !b else b) := by
  let z := Sum.elim (FusionStage.queryBits x j old next) y
  let F := f.subst (wired w E g (reverse == left))
  have h : F.withInput.eval z = Sum.elim z (F.eval z) := by
    funext a
    cases a <;> simp
  funext b
  change ((F.withInput.step _).eval z b) = _
  rw [Frame.step_eval, h]
  simp only [Expr.eval, goodMode_eval, Sum.elim_inr, z, F]

/-- The signed sum of the wired verifier is exactly the specified padded coefficient. -/
theorem frame_sum (reverse left : Bool)
    (f : Frame (CoefficientFrame.Query (E+H) w.weight ⊕ Fin g) Bool)
    (hf : ∀ (r : Fin w.weight) (A I J : Index (E+H)),
      ∑ y : Fin g → Bool, CoefficientFrame.value (f.eval (Sum.elim (CoefficientFrame.query r A I J) y)) =
        if left then markedMode ℤ (E+H) w.weight r (dualState ℤ (E+H) A.val) I J
        else oppositeMode ℤ (E+H) w.weight r (dualSign A.val • Pi.single A 1) I J)
    (x : Fin q) (j : Fin (2*H)) (old : EnergyState E) (next : EnergyState (E+H)) :
    (∑ y : Fin g → Bool, FusionStage.signValue ((frame w reverse left f).eval
      (Sum.elim (FusionStage.queryBits x j old next) y))) =
      if hj : j.val < w.weight then w.factors E reverse left (⟨j,hj⟩,next) x old else 0 := by
  simp_rw [frame_flags]
  by_cases h : j.val < w.weight
  · simp only [h, decide_true, Bool.true_and, dite_true, Frame.subst_eval, wired_eval w _ _ _ h]
    simp_rw [value_swap (unit_sign ..), ← Finset.mul_sum, hf]
    cases reverse <;> cases left <;> simp [orientationSign, WireStates.factors, oldIndex, newIndex]
    all_goals first | rfl | exact Or.inl rfl
  · simp [h, FusionStage.signValue]

private theorem inputs_size (oldFirst : Bool) (i : CoefficientFrame.Query (E+H) w.weight ⊕ Fin g) :
    (inputs w E g oldFirst i).size ≤ 2*q+1 := by
  rcases i with (r | i | i | i) | k
  · simp [inputs, Expr.size]
  · have hb := Expr.size_disjoin_le (Finset.univ.toList.map fun a : Fin q =>
        if i.val ∈ (w.labels E a).val then Expr.input (.inl (.inl a) : Input q H E g) else .const false)
        1 (by intro e he; obtain ⟨a,_,rfl⟩ := List.mem_map.mp he; split_ifs <;> rfl)
    simpa [inputs, rom, Nat.mul_comm] using hb
  · by_cases hi : i.val < E <;> cases oldFirst <;> simp [inputs, oldBit, newBit, hi, Expr.size]
  · by_cases hi : i.val < E <;> cases oldFirst <;> simp [inputs, oldBit, newBit, hi, Expr.size]
  · simp [inputs, Expr.size]

/-- The ROM and padded-mode check add polynomially many gates to the underlying kernel. -/
theorem frame_size (reverse left : Bool)
    (f : Frame (CoefficientFrame.Query (E+H) w.weight ⊕ Fin g) Bool) :
    (frame w reverse left f).size ≤ f.size + (w.weight+3*(E+H)+g)*(2*q+1) + 2*(2*w.weight+3) := by
  have hi := Frame.step_size_le (Frame.initial (id : Input q H E g → _))
    (inputs w E g (reverse == left)) _ (inputs_size w _)
  have hw : (wired w E g (reverse == left)).size ≤ (w.weight+3*(E+H)+g)*(2*q+1) := by
    change (wired w E g (reverse == left)).size ≤ _ at hi
    simp only [Frame.initial_size, zero_add, CoefficientFrame.Query, Fintype.card_sum, Fintype.card_fin] at hi
    convert hi using 1
    ring
  have hv : (goodMode w E g).size ≤ 2*w.weight+1 := by
    apply (Expr.size_disjoin_le _ 1 (by intro e he; obtain ⟨_,_,rfl⟩ := List.mem_map.mp he; rfl)).trans
    simp [Nat.mul_comm]
  have bound := Frame.step_size_le (f.subst (wired w E g (reverse == left))).withInput
    (fun b : Bool => .and (goodMode w E g) (.input (.inr
      (if orientationSign w.weight reverse left = -1 then !b else b)))) (2*w.weight+3)
      (fun _ => by simp only [Expr.size]; omega)
  change (frame w reverse left f).size ≤ _ at bound
  simp only [Frame.withInput_size, Frame.subst_size, Fintype.card_bool] at bound
  omega

end Crossing.KernelWrapper

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingKernelAssembly

/-!
# Combining the scalar and exterior word witnesses

A bare mode has one word witness and one scalar witness. A marked mode also guesses the
intermediate derivative subset and a second word witness for its dual coordinate. All the
witness banks are independent, so summing over them gives the product of the integer
entries and, for the marked mode, the required sum over derivative subsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.KernelFrame

set_option synthInstance.maxSize 1024

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open Lemmata.FockCircuits.CrossingCircuit
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit (Expr)
open CoefficientFrame (Query value query multiplier times times_value times_size)
open scoped BigOperators

/-- Occupancy masks of the word, the output state and the input state. -/
abbrev WordQuery (L : ℕ) := Fin L ⊕ Fin L ⊕ Fin L

/-- One deletion flag, mode code and multiplicity code per derivative order. -/
abbrev Packets (L : ℕ) := Fin L × (Unit ⊕ Fin (2*L+1) ⊕ Fin (2*L+1))

/-- Gates checking one normally ordered word. -/
abbrev WordCircuit (L : ℕ) := Frame (WordQuery L ⊕ Packets L) Bool

/-- The basis-state masks supplied to a word circuit. -/
def wordQuery {L : ℕ} (A I J : Index L) : WordQuery L → Bool :=
  Sum.elim (MaskCounter.mask A) (Sum.elim (MaskCounter.mask I) (MaskCounter.mask J))

/-- The integer path sum computed by a word circuit in either of the two fields. -/
def wordEntry {L : ℕ} (dual : Bool) (A I J : Index L) : ℤ :=
  let word := if dual then dualWord A else derivativeWord A
  ∑ p : ModePath L word.length, modeWeight word p I.val J.val

/-- Specification of the reusable single-word checking block. -/
def ChecksWord {L : ℕ} (dual : Bool) (f : WordCircuit L) : Prop := ∀ A I J : Index L,
  ∑ y : Packets L → Bool, value (f.eval (Sum.elim (wordQuery A I J) y)) = wordEntry dual A I J

/-- Guessing one bit per mode enumerates the finite derivative subsets exactly once. -/
def maskEquiv (L : ℕ) : Index L ≃ (Fin L → Bool) where
  toFun := MaskCounter.mask
  invFun x := ⟨(Finset.univ.filter fun i : Fin L => x i).map Fin.valEmbedding,
    Finset.mem_powerset.mpr (by intro k hk; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hk; exact Finset.mem_range.mpr i.isLt)⟩
  left_inv A := by
    apply Subtype.ext
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      MaskCounter.mask, decide_eq_true_eq]
    constructor
    · rintro ⟨j,h,rfl⟩; exact h
    · intro hi; exact ⟨⟨i, Finset.mem_range.mp ((Finset.mem_powerset.mp A.property) hi)⟩, hi, rfl⟩
  right_inv x := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [MaskCounter.mask, Fin.val_inj]

private theorem sum_split {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (f : (A ⊕ B → Bool) → ℤ) :
    ∑ z, f z = ∑ a : A → Bool, ∑ b : B → Bool, f (Sum.elim a b) := by
  rw [← ((Equiv.sumArrowEquivProdArrow A B Bool).symm.sum_comp f), Fintype.sum_prod_type]
  rfl

/-- Separate witness banks for the bare and marked modes. -/
abbrev Hidden : Bool → ℕ → ℕ → Type
  | true, L, W => Fin L ⊕ Packets L ⊕ Packets L ⊕ Fin (CoefficientFrame.bits L W)
  | false, L, W => Packets L ⊕ Fin (CoefficientFrame.bits L W)

instance (marked : Bool) (L W : ℕ) : Fintype (Hidden marked L W) :=
  match marked with
  | false => inferInstanceAs (Fintype (Packets L ⊕ Fin (CoefficientFrame.bits L W)))
  | true => inferInstanceAs (Fintype (Fin L ⊕ Packets L ⊕ Packets L ⊕ Fin (CoefficientFrame.bits L W)))

instance (marked : Bool) (L W : ℕ) : DecidableEq (Hidden marked L W) :=
  match marked with
  | false => inferInstanceAs (DecidableEq (Packets L ⊕ Fin (CoefficientFrame.bits L W)))
  | true => inferInstanceAs (DecidableEq (Fin L ⊕ Packets L ⊕ Packets L ⊕ Fin (CoefficientFrame.bits L W)))

private abbrev BareInput (L W : ℕ) := Query L W ⊕ Hidden false L W
private abbrev MarkInput (L W : ℕ) := Query L W ⊕ Hidden true L W

private def bareWordWire {L W : ℕ} : WordQuery L ⊕ Packets L → BareInput L W :=
  Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl)

private def bareScalarWire {L W : ℕ} : Query L W ⊕ Fin (CoefficientFrame.bits L W) → BareInput L W :=
  Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)

private noncomputable def bareFrame {L : ℕ} (W : ℕ) (deriv : WordCircuit L) : Frame (BareInput L W) Bool :=
  times (deriv.subst (Frame.initial bareWordWire))
    ((CoefficientFrame.frame L W false).subst (Frame.initial bareScalarWire))

private def dualInputs {L W : ℕ} : WordQuery L ⊕ Packets L → Expr (MarkInput L W)
  | .inl (.inl i) => .input (.inl (.inr (.inl i)))
  | .inl (.inr (.inl i)) => .input (.inr (.inl i))
  | .inl (.inr (.inr _)) => .const false
  | .inr p => .input (.inr (.inr (.inl p)))

private def derivInputs {L W : ℕ} : WordQuery L ⊕ Packets L → MarkInput L W
  | .inl (.inl i) => .inr (.inl i)
  | .inl (.inr ij) => .inl (.inr (.inr ij))
  | .inr p => .inr (.inr (.inr (.inl p)))

private def markInputs {L W : ℕ} : Query L W ⊕ Fin (CoefficientFrame.bits L W) → MarkInput L W
  | .inl (.inl r) => .inl (.inl r)
  | .inl (.inr (.inl i)) => .inr (.inl i)
  | .inl (.inr (.inr ij)) => .inl (.inr (.inr ij))
  | .inr x => .inr (.inr (.inr (.inr x)))

private noncomputable def markedFrame {L : ℕ} (W : ℕ) (dual deriv : WordCircuit L) : Frame (MarkInput L W) Bool :=
  times (dual.subst ((Frame.initial id).step dualInputs))
    (times (deriv.subst (Frame.initial derivInputs)) ((CoefficientFrame.frame L W true).subst (Frame.initial markInputs)))

private def vac (L : ℕ) : Index L := ⟨∅, by simp⟩

private theorem value_subst {X Y : Type*} [Fintype X] [Fintype Y] (f : Frame Y Bool)
    (g : Frame X Y) (x : X → Bool) : value ((f.subst g).eval x) = value (f.eval (g.eval x)) := by
  simp only [value, Frame.subst_eval]

private theorem word_deriv {L : ℕ} (A I J : Index L) :
    wordEntry false A I J = matrix ℤ L (Pi.single A 1) I J := by
  rw [matrix_single_paths, one_mul]
  rfl

private theorem word_dual_vac {L : ℕ} (A B : Index L) : wordEntry true A B (vac L) = dualState ℤ L A.val B :=
  (dualState_paths A B).symm

private theorem bare_sum {L W : ℕ} (f : WordCircuit L) (hf : ChecksWord false f)
    (r : Fin W) (A I J : Index L) :
    ∑ y : Hidden false L W → Bool, value ((bareFrame W f).eval (Sum.elim (query r A I J) y)) =
      oppositeMode ℤ L W r (dualSign A.val • Pi.single A 1) I J := by
  rw [sum_split]
  simp only [bareFrame, times_value, value_subst]
  have h1 (p : Packets L → Bool) (s : Fin (CoefficientFrame.bits L W) → Bool) :
      (Frame.initial bareWordWire).eval (Sum.elim (query r A I J) (Sum.elim p s)) = Sum.elim (wordQuery A I J) p := by
    funext k; cases k <;> exact Frame.initial_eval _ _ _
  have h2 (p : Packets L → Bool) (s : Fin (CoefficientFrame.bits L W) → Bool) :
      (Frame.initial bareScalarWire).eval (Sum.elim (query r A I J) (Sum.elim p s)) = Sum.elim (query r A I J) s := by
    funext k; cases k <;> exact Frame.initial_eval _ _ _
  simp only [h1, h2, ← Finset.mul_sum, CoefficientFrame.frame_sum, ← Finset.sum_mul]
  rw [hf A I J, word_deriv]
  simp only [oppositeMode, diagonal, multiplier, Bool.false_eq_true, ite_false, matrix_smul,
    Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private theorem marked_sum {L W : ℕ} (dual deriv : WordCircuit L) (hdual : ChecksWord true dual)
    (hderiv : ChecksWord false deriv) (r : Fin W) (A I J : Index L) :
    ∑ y : Hidden true L W → Bool, value ((markedFrame W dual deriv).eval (Sum.elim (query r A I J) y)) =
      markedMode ℤ L W r (dualState ℤ L A.val) I J := by
  rw [sum_split, ← (maskEquiv L).sum_comp]
  simp_rw [sum_split (B := Packets L ⊕ Fin (CoefficientFrame.bits L W)),
    sum_split (B := Fin (CoefficientFrame.bits L W))]
  let inputs (B : Index L) (p d : Packets L → Bool) (s : Fin (CoefficientFrame.bits L W) → Bool) :
      MarkInput L W → Bool := Sum.elim (query r A I J) (Sum.elim (MaskCounter.mask B) (Sum.elim p (Sum.elim d s)))
  have h1 B p d s : ((Frame.initial id).step (dualInputs (L := L) (W := W))).eval (inputs B p d s) =
      Sum.elim (wordQuery A B (vac L)) p := by
    funext k; rcases k with (i | j | k) | q <;> simp [dualInputs, Expr.eval, inputs, query, wordQuery, vac, MaskCounter.mask]
  have h2 B p d s : (Frame.initial (derivInputs (L := L) (W := W))).eval (inputs B p d s) =
      Sum.elim (wordQuery B I J) d := by
    funext k; rcases k with (i | j | k) | q <;> exact Frame.initial_eval _ _ _
  have h3 B p d s : (Frame.initial (markInputs (L := L) (W := W))).eval (inputs B p d s) =
      Sum.elim (query r B I J) s := by
    funext k; rcases k with (i | j | k | t) | q <;> exact Frame.initial_eval _ _ _
  change ∑ B : Index L, ∑ p, ∑ d, ∑ s, value ((markedFrame W dual deriv).eval (inputs B p d s)) = _
  simp only [markedFrame, times_value, value_subst, h1, h2, h3, ← Finset.mul_sum,
    CoefficientFrame.frame_sum, ← Finset.sum_mul]
  simp only [multiplier, ite_true, markedMode, diagonal]
  split_ifs with h
  · rw [matrix_eq_sum_single]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mark_apply, Int.cast_id]
    apply Finset.sum_congr rfl
    intro B _
    rw [hdual A B (vac L), hderiv B I J, word_dual_vac, word_deriv]
    ring
  · simp

/-- Assemble the two word blocks with a binary signed scalar lookup. -/
noncomputable def assemble {L : ℕ} (marked : Bool) (W : ℕ) (dual deriv : WordCircuit L) :
    Frame (Query L W ⊕ Hidden marked L W) Bool :=
  match marked with
  | true => markedFrame W dual deriv
  | false => bareFrame W deriv

/-- A correctly implemented word checker yields the exact integer mode entry in both orientations. -/
theorem assemble_sum {L W : ℕ} (marked : Bool) (dual deriv : WordCircuit L)
    (hdual : ChecksWord true dual) (hderiv : ChecksWord false deriv) (r : Fin W) (A I J : Index L) :
    ∑ y : Hidden marked L W → Bool, value ((assemble marked W dual deriv).eval (Sum.elim (query r A I J) y)) =
      if marked then markedMode ℤ L W r (dualState ℤ L A.val) I J
      else oppositeMode ℤ L W r (dualSign A.val • Pi.single A 1) I J := by
  cases marked
  · exact bare_sum deriv hderiv r A I J
  · exact marked_sum dual deriv hdual hderiv r A I J

/-- Number of guessed bits when the banks are flattened to a single Boolean witness word. -/
def width (marked : Bool) (L W : ℕ) := Fintype.card (Hidden marked L W)

private theorem width_numeric (n : ℕ) : n + n*(1+(2*n+1)+(2*n+1)) + n*(1+(2*n+1)+(2*n+1)) +
    (n + n*(2*n+1)+1) ≤ (n+2)^6 := by
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

/-- A uniform polynomial bound on all guessed bits. -/
theorem width_le (marked : Bool) (L W : ℕ) : width marked L W ≤ (L+W+2)^100 := by
  let n := L+W
  have hL : L ≤ n := Nat.le_add_right _ _
  have hW : W ≤ n := Nat.le_add_left _ _
  have hb : width marked L W ≤ n + n*(1+(2*n+1)+(2*n+1)) + n*(1+(2*n+1)+(2*n+1)) +
      (n + n*(2*n+1)+1) := by
    cases marked
    · change Fintype.card (Packets L ⊕ Fin (CoefficientFrame.bits L W)) ≤ _
      simp only [Packets, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin,
        CoefficientFrame.bits, CoefficientFrame.cap]
      apply Nat.add_le_add
      · calc
          _ ≤ n*(1+(2*n+1)+(2*n+1)) := by simp only [Nat.add_assoc]; gcongr
          _ ≤ _ := Nat.le_add_left _ _
      · gcongr
    · change Fintype.card (Fin L ⊕ Packets L ⊕ Packets L ⊕ Fin (CoefficientFrame.bits L W)) ≤ _
      simp only [Packets, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin,
        CoefficientFrame.bits, CoefficientFrame.cap, Nat.add_assoc]
      gcongr
  exact (hb.trans (width_numeric n)).trans (Nat.pow_le_pow_right (by omega) (by decide))

private def scalarCost (L W : ℕ) : ℕ :=
  let D := CoefficientFrame.cap L
  let b := CoefficientFrame.bits L W
  3*((L+D+1) + L*((L+D+1)*8)) + (W*(D+1)^3+b)*7 + 2*(W*(D+1)^3*(1+3*b+3)+1)

private theorem scalarCost_numeric (n : ℕ) : scalarCost n n ≤ (n+2)^30 := by
  unfold scalarCost CoefficientFrame.cap CoefficientFrame.bits
  dsimp only
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem assembly_overhead (n : ℕ) : 3*n + n*(1+(2*n+1)+(2*n+1)) ≤ (n+2)^6 := by
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

/-- Polynomial size of the assembled checker from the two polynomial-size word circuits. -/
theorem assemble_size {L W : ℕ} (marked : Bool) (dual deriv : WordCircuit L)
    (hd : dual.size ≤ (L+2)^20) (hv : deriv.size ≤ (L+2)^20) :
    (assemble marked W dual deriv).size ≤ (L+W+2)^100 := by
  let n := L+W
  have hL : L ≤ n := Nat.le_add_right _ _
  have hW : W ≤ n := Nat.le_add_left _ _
  have hbase : 2 ≤ n+2 := by omega
  have mono (k t : ℕ) (h : k ≤ t) : (n+2)^k ≤ (n+2)^t := Nat.pow_le_pow_right (by omega) h
  have hc (m : Bool) : (CoefficientFrame.frame L W m).size ≤ (n+2)^30 := by
    apply (CoefficientFrame.frame_size _ _ _).trans
    change scalarCost L W ≤ _
    apply le_trans _ (scalarCost_numeric n)
    have hd : CoefficientFrame.cap L ≤ CoefficientFrame.cap n := by
      unfold CoefficientFrame.cap
      gcongr
    have hb : CoefficientFrame.bits L W ≤ CoefficientFrame.bits n n :=
      Nat.add_le_add_right (Nat.add_le_add hW hd) 1
    unfold scalarCost
    dsimp only
    repeat' first | assumption | exact le_rfl | apply Nat.add_le_add | apply Nat.mul_le_mul
  have hdu : dual.size ≤ (n+2)^30 := hd.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right hL 2) _).trans (mono _ _ (by decide)))
  have hde : deriv.size ≤ (n+2)^30 := hv.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right hL 2) _).trans (mono _ _ (by decide)))
  have h14 : 14 ≤ (n+2)^30 := (show 14 ≤ 2^4 by decide).trans ((Nat.pow_le_pow_left hbase 4).trans (mono _ _ (by decide)))
  apply le_trans _ (mono 33 100 (by decide))
  calc
    _ ≤ 8*(n+2)^30 := by
      cases marked
      · have ht := times_size (deriv.subst (Frame.initial (bareWordWire (L := L) (W := W))))
          ((CoefficientFrame.frame L W false).subst (Frame.initial bareScalarWire))
        simp only [Frame.subst_size, Frame.initial_size, Nat.zero_add] at ht
        change (bareFrame W deriv).size ≤ _
        change (bareFrame W deriv).size ≤ _ at ht
        have := hc false
        omega
      · have hr := Frame.step_size_le (Frame.initial (id : MarkInput L W → _)) (dualInputs (L := L) (W := W)) 1
          (by rintro ((i|j|k)|p) <;> rfl)
        simp only [Frame.initial_size, WordQuery, Packets, Fintype.card_sum, Fintype.card_prod,
          Fintype.card_unit, Fintype.card_fin, Nat.zero_add, Nat.mul_one] at hr
        have hrow : ((Frame.initial (id : MarkInput L W → _)).step dualInputs).size ≤ (n+2)^30 := by
          apply hr.trans
          apply le_trans _ ((assembly_overhead n).trans (mono _ _ (by decide)))
          rw [show 3*n = n+(n+n) by omega, Nat.add_assoc 1]
          gcongr
        have hs := times_size (deriv.subst (Frame.initial (derivInputs (L := L) (W := W))))
          ((CoefficientFrame.frame L W true).subst (Frame.initial markInputs))
        have ht := times_size (dual.subst ((Frame.initial id).step dualInputs))
          (times (deriv.subst (Frame.initial derivInputs)) ((CoefficientFrame.frame L W true).subst (Frame.initial markInputs)))
        simp only [Frame.subst_size, Frame.initial_size, Nat.zero_add] at hs ht
        change (markedFrame W dual deriv).size ≤ _ at ht ⊢
        have := hc true
        omega
    _ ≤ (n+2)^3*(n+2)^30 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase 3)
    _ = _ := by rw [← pow_add]

end Crossing.Signed.KernelFrame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingWordAmplitude

/-! # Signed binomial-weight lookup for one padded field factor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.WordFrame

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)

private def selectMode {L : ℕ} (m : Fin L) (a : Bool × Fin L) : Expr (Inputs L) :=
  let del := Expr.input (delPort m)
  .and (isMode m a.2) (.and (if a.1 then del else .not del)
    (.input (.inl (.inr (if a.1 then .inr a.2 else .inl a.2)))))

private theorem selectMode_eval {L : ℕ} (m : Fin L) (a : Bool × Fin L)
    (A I J : Finset ℕ) (x : Witnesses L → Bool) :
    (selectMode m a).eval (pack A I J x) = decide ((packet x m).2.1.val = a.2.val ∧
      (packet x m).1 = a.1 ∧ a.2.val ∈ (if a.1 then J else I)) := by
  rcases a with ⟨d,k⟩
  cases d <;> simp only [selectMode, Expr.eval, Bool.false_eq_true, ite_true, ite_false, isMode_eval] <;>
    apply Bool.eq_iff_iff.mpr <;>
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] <;> simp [pack, delPort, packet]

private theorem entry_zero {σ K : Type*} [Fintype K] (z : K → ℤ) (sel : K → Expr σ)
    (b : ℕ) (g : Fin b → σ) (neg : Bool) (x : σ → Bool) (h : ∀ i, (sel i).eval x = false) :
    (Lookup.entry z sel b g neg).eval x = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  rw [Lookup.entry, Expr.eval_disjoin_true] at ht
  obtain ⟨_, he, hh⟩ := ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  split_ifs at hh <;> simp [Expr.eval, h] at hh

private noncomputable def amplitudeExpr {L : ℕ} (dual : Bool) (m : Fin L) (neg : Bool) : Expr (Inputs L) :=
  let z (a : Bool × Fin L) := Padded.coefficient dual a.1 m a.2
  let pad := .and (.not (.input (delPort m))) (.and (Lookup.less _ (modePort m) 1)
      (Lookup.less _ (weightPort m) 1))
  Expr.mux (.input (.inl (.inl m))) (Lookup.entry z (selectMode m) _ (weightPort m) neg)
    (if neg then .const false else pad)

/-- The scalar of the field factor before the exterior and normal-order signs. -/
def amplitudeValue {L : ℕ} (dual : Bool) (m : Fin L) (A I J : Finset ℕ) (g : Padded.Packet L) : ℤ :=
  if m.val ∈ A then
    if g.2.1.val < L ∧ g.2.1.val ∈ (if g.1 then J else I) then
      signedGuess (Padded.coefficient dual g.1 m g.2.1.val) g.2.2.val else 0
  else if g = Padded.padding L then 1 else 0

private theorem signGuess_flag (z : ℤ) (n : ℕ) (neg : Bool) :
    flag (signedGuess z n) neg = decide ((if neg then z < 0 else 0 < z) ∧ n < z.natAbs) := by
  by_cases hn : n < z.natAbs <;> rcases lt_trichotomy z 0 with hz | rfl | hz <;> cases neg <;>
    simp [flag, signedGuess, *, Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, not_lt_of_gt]

private theorem amplitudeExpr_eval {L : ℕ} (dual : Bool) (m : Fin L) (neg : Bool)
    (A I J : Finset ℕ) (x : Witnesses L → Bool) :
    (amplitudeExpr dual m neg).eval (pack A I J x) = flag (amplitudeValue dual m A I J (packet x m)) neg := by
  let g := packet x m
  rw [amplitudeExpr, Expr.eval_mux]
  change (if decide (m.val ∈ A) then _ else _) = _
  by_cases hm : m.val ∈ A
  · simp only [hm, decide_true, ite_true, amplitudeValue]
    by_cases h : g.2.1.val < L ∧ g.2.1.val ∈ (if g.1 then J else I)
    · let i : Bool × Fin L := (g.1, ⟨g.2.1.val, h.1⟩)
      have hi (a : Bool × Fin L) : (selectMode m a).eval (pack A I J x) = decide (i = a) := by
        rw [selectMode_eval]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        change (g.2.1.val = a.2.val ∧ g.1 = a.1 ∧ _) ↔ _
        constructor
        · rintro ⟨hk,hd,_⟩
          exact Prod.ext hd (Fin.ext hk)
        · rintro rfl
          exact ⟨rfl,rfl,h.2⟩
      rw [ite_eq_left h, signGuess_flag, Lookup.entry_eval _ _ _ _ _ i hi]
      rfl
    · have hn (a : Bool × Fin L) : (selectMode m a).eval (pack A I J x) = false := by
        rw [selectMode_eval, decide_eq_false_iff_not]
        rintro ⟨hk,hd,hs⟩
        exact h ⟨by rw [show g.2.1.val = a.2.val from hk]; exact a.2.isLt,
          by simpa only [g, hk, hd] using hs⟩
      rw [ite_eq_right h, entry_zero _ _ _ _ _ _ hn]
      cases neg <;> rfl
  · simp only [hm, decide_false, Bool.false_eq_true, ite_false, amplitudeValue]
    have hpad : g = Padded.padding L ↔ g.1 = false ∧ g.2.1.val < 1 ∧ g.2.2.val < 1 := by
      rcases g with ⟨v,k,u⟩
      change (v,k,u) = (false,0,0) ↔ _
      constructor
      · rintro h; cases h; simp
      · rintro ⟨hd,hk,hu⟩
        change k.val < 1 at hk
        change u.val < 1 at hu
        exact Prod.ext hd (Prod.ext (Fin.ext (by change k.val = 0; omega))
          (Fin.ext (by change u.val = 0; omega)))
    cases neg <;> simp only [ite_true, Bool.false_eq_true, ite_false, Expr.eval, Lookup.less_eval]
    · change ((!g.1) && (decide (g.2.1.val < 1) && decide (g.2.2.val < 1))) =
        flag (if g = Padded.padding L then 1 else 0) false
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      rw [← hpad]
      split_ifs <;> simp_all [flag]
    · by_cases he : g = Padded.padding L <;> simp [flag, he, g] at *

/-- The pair of acceptance outputs for the signed binomial and the validity of the selected mode. -/
noncomputable def amplitude {L : ℕ} (dual : Bool) (m : Fin L) : Frame (Inputs L) Bool :=
  (Frame.initial id).step (amplitudeExpr dual m)

theorem amplitude_eval {L : ℕ} (dual : Bool) (m : Fin L) (A I J : Finset ℕ) (x : Witnesses L → Bool)
    (neg : Bool) :
    (amplitude dual m).eval (pack A I J x) neg = flag (amplitudeValue dual m A I J (packet x m)) neg := by
  simp only [amplitude, Frame.step_eval]
  rw [show (Frame.initial (id : Inputs L → Inputs L)).eval (pack A I J x) = pack A I J x by ext; simp]
  exact amplitudeExpr_eval dual m neg A I J x

theorem amplitude_size {L : ℕ} (dual : Bool) (m : Fin L) :
    (amplitude dual m).size ≤ 100 * (L+1)^2 := by
  apply (Frame.step_size_le (Frame.initial id) (amplitudeExpr dual m) (50*(L+1)^2) ?_).trans
  · simp; omega
  intro neg
  have hs (a : Bool × Fin L) : (selectMode m a).size ≤ 6 * Padded.width L + 10 := by
    rcases a with ⟨d,k⟩
    have hk := isMode_size m k
    cases d <;> simp only [selectMode, Expr.size, ite_true, Bool.false_eq_true, ite_false] <;> omega
  have he := Lookup.entry_size (fun a : Bool × Fin L => Padded.coefficient dual a.1 m a.2)
    (selectMode m) _ (weightPort m) neg _ hs
  have h₁ := Lookup.less_size _ (modePort m) 1
  have h₂ := Lookup.less_size _ (weightPort m) 1
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at he
  cases neg <;> simp only [amplitudeExpr, Expr.mux, Expr.size, Bool.false_eq_true, ite_true, ite_false] <;>
    unfold Padded.width at * <;> nlinarith

end Crossing.Signed.WordFrame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingWordPhase

/-! # Exterior and normal-order signs of a padded field packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.WordFrame

open Lemmata.FockCircuits.FiniteIdentity (Index)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open VPVNP.JointScalar (parallel parallel_size parallel_eval)

private def belowExpr {L : ℕ} (m k : Fin L) : Expr (Inputs L) :=
  .and (.not (Lookup.less _ (modePort m) (k.val+1)))
    (Expr.mux (.input (delPort m)) (.input (.inl (.inr (.inr k)))) (.input (.inl (.inr (.inl k)))))

private noncomputable def below {L : ℕ} (m : Fin L) : Frame (Inputs L) (Fin L) :=
  (Frame.initial id).step (belowExpr m)

private def lowerState {L : ℕ} (g : Padded.Packet L) (I J : Index L) : Index L :=
  ⟨(if g.1 then J.val else I.val).filter (· < g.2.1.val), Finset.mem_powerset.mpr
    ((Finset.filter_subset ..).trans (by cases h : g.1 <;> simp [Finset.mem_powerset.mp]))⟩

private theorem below_eval {L : ℕ} (m : Fin L) (A I J : Index L) (x : Witnesses L → Bool) :
    (below m).eval (pack A.val I.val J.val x) = MaskCounter.mask (lowerState (packet x m) I J) := by
  have hx : (Frame.initial (id : Inputs L → Inputs L)).eval (pack A.val I.val J.val x) =
      pack A.val I.val J.val x := by ext; simp
  funext k
  rw [below, Frame.step_eval, hx, belowExpr, Expr.eval, Expr.eval, Lookup.less_eval, Expr.eval_mux]
  apply Bool.eq_iff_iff.mpr
  cases hd : x (m,.inl ()) <;> simp [MaskCounter.mask, lowerState, Expr.eval, delPort, modePort, packet, pack,
    Function.comp_def, hd, and_comm]

private theorem below_size {L : ℕ} (m : Fin L) :
    (below m).size ≤ L * (3 * Padded.width L + 12) := by
  apply (Frame.step_size_le (Frame.initial id) (belowExpr m) (3*Padded.width L+12) ?_).trans
  · simp
  intro k
  have := Lookup.less_size _ (modePort m) (k.val+1)
  simp only [belowExpr, Expr.mux, Expr.size]
  omega

/-- The number of occupied derivative orders still to be processed. -/
def remaining (T A : Finset ℕ) : ℕ := (A.filter (· ∈ T)).card

private abbrev PhasePorts (L : ℕ) := Inputs L ⊕ (Unit ⊕ Unit)

private def phaseExpr {L : ℕ} (m : Fin L) (neg : Bool) : Expr (PhasePorts L) :=
  let lower : Expr (PhasePorts L) := .input (.inr (.inl ()))
  let normal : Expr (PhasePorts L) := .and (.input (.inl (delPort m))) (.input (.inr (.inr ())))
  let minus := Expr.and (.input (.inl (.inl (.inl m)))) (Expr.mux normal (.not lower) lower)
  if neg then minus else .not minus

/-- The pair of flags recording the product of the exterior and normal-ordering signs. -/
noncomputable def phase {L : ℕ} (m : Fin L) (T : Finset ℕ) : Frame (Inputs L) Bool :=
  let lower := (MaskCounter.parity (fun _ : Fin L => true)).subst (below m)
  let tail := (MaskCounter.parity (fun i : Fin L => decide (i.val ∈ T))).subst
    (Frame.initial (fun i : Fin L => (Sum.inl (Sum.inl i) : Inputs L)))
  (parallel lower tail).withInput.step (phaseExpr m)

/-- Mathematical sign computed by the parity counters. -/
def phaseValue {L : ℕ} (m : Fin L) (T A I J : Finset ℕ) (g : Padded.Packet L) : ℤ :=
  if m.val ∈ A then
    (if g.1 then (-1 : ℤ) ^ remaining T A else 1) *
      insertionSign g.2.1.val ((if g.1 then J else I).erase g.2.1.val)
  else 1

private theorem erase_lower (S : Finset ℕ) (k : ℕ) :
    (S.erase k).filter (· < k) = S.filter (· < k) := by ext; simp; omega

private theorem sign_flag (n : ℕ) (b : Bool) :
    flag ((-1 : ℤ)^n) b = if b then decide (n%2=1) else !(decide (n%2=1)) := by
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> cases b <;> simp [h, flag]

theorem phase_eval {L : ℕ} (m : Fin L) (T : Finset ℕ) (A I J : Index L) (x : Witnesses L → Bool)
    (b : Bool) :
    (phase m T).eval (pack A.val I.val J.val x) b =
      flag (phaseValue m T A.val I.val J.val (packet x m)) b := by
  let g := packet x m
  let S := if g.1 then J.val else I.val
  let n := (S.filter (· < g.2.1.val)).card
  have h₁ : ((MaskCounter.parity (fun _ : Fin L => true)).subst (below m)).eval
      (pack A.val I.val J.val x) () = decide (n % 2 = 1) := by
    rw [Frame.subst_eval, below_eval]
    simpa [lowerState, n, S, g] using MaskCounter.parity_eval_index (fun _ => true) (lowerState g I J)
  have h₂ : ((MaskCounter.parity (fun i : Fin L => decide (i.val ∈ T))).subst
      (Frame.initial (fun i : Fin L => (Sum.inl (Sum.inl i) : Inputs L)))).eval (pack A.val I.val J.val x) () =
      decide (remaining T A.val % 2 = 1) := by
    rw [Frame.subst_eval]
    have hi : (Frame.initial (fun i : Fin L => (Sum.inl (Sum.inl i) : Inputs L))).eval
        (pack A.val I.val J.val x) = MaskCounter.mask A := by ext; simp [pack, MaskCounter.mask]
    rw [hi, MaskCounter.parity_eval_index (fun i => decide (i ∈ T))]
    have he : A.val.filter (fun i => decide (i ∈ T)) = A.val.filter (· ∈ T) := by ext; simp
    rw [he]
    rfl
  have hr : (phase m T).eval (pack A.val I.val J.val x) b =
      let minus := decide (m.val ∈ A.val) &&
        (if g.1 && decide (remaining T A.val % 2 = 1) then !(decide (n % 2 = 1)) else decide (n % 2 = 1))
      if b then minus else !minus := by
    cases b <;>
      simp only [phase, Frame.step_eval, phaseExpr, Bool.false_eq_true, ite_false, ite_true, Expr.eval,
        Expr.eval_mux, Frame.withInput_eval_inl, Frame.withInput_eval_inr, parallel_eval, Sum.elim_inl,
        Sum.elim_inr, h₁, h₂] <;> rfl
  rw [hr]
  have he : insertionSign g.2.1.val (S.erase g.2.1.val) = (-1)^n := by rw [insertionSign, erase_lower]
  by_cases hm : m.val ∈ A.val
  · simp only [phaseValue, hm, ite_true, decide_true, Bool.true_and]
    change _ = flag ((if g.1 then (-1:ℤ) ^ remaining T A.val else 1) * insertionSign g.2.1.val (S.erase g.2.1.val)) b
    rw [he]
    cases hd : g.1
    · simp [sign_flag]
    · simp only [ite_true, Bool.true_and, ← pow_add, sign_flag]
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
        rcases Nat.mod_two_eq_zero_or_one (remaining T A.val) with ht | ht <;> cases b <;>
        simp [Nat.add_mod, hn, ht]
  · cases b <;> simp [phaseValue, hm, flag]

theorem phase_size {L : ℕ} (m : Fin L) (T : Finset ℕ) : (phase m T).size ≤ 120*(L+1)^2 := by
  unfold phase
  apply (Frame.step_size_le _ _ 20 (fun b => ?_)).trans
  · simp only [Frame.withInput_size, parallel_size, Frame.subst_size, Frame.initial_size, zero_add,
      Fintype.card_bool]
    have h₁ := MaskCounter.parity_size (fun _ : Fin L => true)
    have h₂ := MaskCounter.parity_size (fun i : Fin L => decide (i.val ∈ T))
    have h₃ := below_size m
    unfold Padded.width at h₃
    nlinarith
  · cases b <;> simp [phaseExpr, Expr.mux, Expr.size]

end Crossing.Signed.WordFrame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingBalancedLayouts

/-!
# The finite collection of layouts for the border identity

An index specifies an orientation of the antipodal pairs and a balanced
group cut. The geometry is chosen once for each index and is independent
of the table entries at the approximating points.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

variable {D p : ℕ}

/-- Group cuts for which both sides contain between one third and two thirds of the groups. -/
def balancedCuts (D p : ℕ) : Finset (Finset (Fin D ⊕ Fin p)) :=
  Finset.univ.filter fun I ↦ D + p ≤ 3 * I.card ∧ 3 * I.card ≤ 2 * (D + p)

/-- Number of layouts after choosing the crossing orientations and balanced cut. -/
abbrev LayoutIndex (D p : ℕ) := (Fin D → Bool) × ↥(balancedCuts D p)

/-- There are at most `2^(D+ℓ)` networks in the sum, where `ℓ=D+p`. -/
theorem card_layoutIndex_le (D p : ℕ) : Fintype.card (LayoutIndex D p) ≤ 2 ^ (D + (D + p)) := by
  have h : (balancedCuts D p).card ≤ 2 ^ (D + p) := by
    simpa [Fintype.card_sum] using (balancedCuts D p).card_le_univ
  simp only [LayoutIndex, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_coe, pow_add 2 D (D + p)]
  exact Nat.mul_le_mul_left _ h

/-- When there are at least two groups a cut of half their number is balanced. -/
theorem card_layoutIndex_pos (h : 2 ≤ D + p) : 0 < Fintype.card (LayoutIndex D p) := by
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin D ⊕ Fin p))) (n := (D + p)/2)
    (by simp [Fintype.card_sum]; omega)
  have hs : S ∈ balancedCuts D p := by simp [balancedCuts, hS]; omega
  exact Fintype.card_pos_iff.mpr ⟨(fun _ ↦ false, ⟨S, hs⟩)⟩

/-- Geometry data for each network of a fixed fused crossing. -/
structure BalancedPlacements (D p : ℕ) where
  /-- Which of the two cut factors is displaced. -/
  moved : LayoutIndex D p → Bool
  /-- Junction positions in the same Euclidean coordinate system as the external ports. -/
  point : LayoutIndex D p → EuclideanSpace ℝ (Fin D)
  in_ball : ∀ i, ‖point i‖ ≤ 1

/-- Assemble the previously chosen network at an index. -/
noncomputable def BalancedPlacements.net (g : BalancedPlacements D p) (m R : ℕ)
    (i : LayoutIndex D p) : Network D (Fin D × Bool) (fun _ ↦ m) :=
  junctionNetwork m R i.1 i.2.val (g.moved i) (g.point i) (g.in_ball i)

/-- Geometry exists simultaneously for all terms, using the same width bound. -/
theorem exists_balancedPlacements {m R : ℕ} (hD : 441 ≤ D)
    (hp : (p : ℝ) ≤ 21/20 * Real.sqrt D) (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (R : ℝ) ≤ (2 : ℝ) ^ (1/50 * m * Real.sqrt D)) :
    ∃ g : BalancedPlacements D p, ∀ i, (g.net m R i).cost ≤ 2 * D * m - m/500 := by
  have h (i : LayoutIndex D p) := exists_junctionNetwork_saving i.1 i.2.val hD hp
    (Finset.mem_filter.mp i.2.property).2.1 (Finset.mem_filter.mp i.2.property).2.2 hlarge hrank
  choose moved z hz hc using h
  exact ⟨⟨moved, z, hz⟩, hc⟩

end Crossing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ModelSpecialization

/-!
# Specialization at the border

Lemma 2.1 and equation (12.1), in the commutative model. The exact homogeneous
component of each approximant is computed before substitution. The desired target
degree is then read directly from the resulting circuit output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial VPVNP

variable {K F σ τ : Type*} [Field K] [Field F] [Finite σ] {d e s m : ℕ}

private theorem attained_of_circuitSize {k : ℕ} (e : ℕ) {p : MvPolynomial τ K}
    (h : circuitSize p ≤ k) : coeffVector e p ∈ circuitImage K τ e k := by
  obtain ⟨c, hc⟩ := circuitSize_spec p
  exact ⟨_, h, c, congrArg (coeffVector e) hc⟩

/-- Substituting the outputs of a single shared input program into the exact degree-`d`
component costs that program's size once, even at a point of the image closure. -/
theorem geometricApprox_aeval_shared (P : Program K τ m) (a : σ → Ref K τ m) (e : ℕ)
    {p : MvPolynomial σ K} (h : geometricApprox d s p) :
    geometricApprox e (m + 2 * (d + 1)^2 * s)
      (aeval (fun i => (⟨P, a i⟩ : Circuit K τ m).polynomial) (homogeneousComponent d p)) := by
  refine geometricApprox_componentMap h
    (aeval (fun i => (⟨P, a i⟩ : Circuit K τ m).polynomial)).toLinearMap ?_
  intro n hn c
  apply attained_of_circuitSize
  exact (circuitSize_aeval_shared P a _).trans (Nat.add_le_add_left
    ((circuitSize_homogeneousComponent_le d c.polynomial).trans (Nat.mul_le_mul_left _
      ((circuitSize_le_of_circuit c).trans hn))) m)

/-- A projection by variables and scalars adds no input-computation gates. It is applied
after extracting the degree-`d` component of the approximant. -/
theorem geometricApprox_projection (φ : Projection K σ τ) (e : ℕ) {p : MvPolynomial σ K}
    (h : geometricApprox d s p) :
    geometricApprox e (2 * (d + 1)^2 * s) (φ.hom (homogeneousComponent d p)) := by
  refine geometricApprox_componentMap h
    (aeval (fun i => (φ i).elim (X : τ → MvPolynomial τ K) C)).toLinearMap ?_
  intro n hn c
  apply attained_of_circuitSize
  exact (circuitSize_projection_le φ _).trans ((circuitSize_homogeneousComponent_le d c.polynomial).trans
    (Nat.mul_le_mul_left _ ((circuitSize_le_of_circuit c).trans hn)))

/-- Lemma 2.1 over the algebraic closure of the original scalar field. The shared
program for the substituted inputs can compute any polynomials, including affine forms. -/
theorem borderSize_aeval_shared_le (P : Program F τ m) (a : σ → Ref F τ m)
    {p : MvPolynomial σ F} (hp : p.IsHomogeneous d) (e : ℕ) :
    borderSize e (aeval (fun i => (⟨P, a i⟩ : Circuit F τ m).polynomial) p) ≤
      m + 2 * (d + 1)^2 * borderSize d p := by
  let hF := algebraMap F (AlgebraicClosure F)
  let P' := P.subst (S := AlgebraicClosure F) Sum.inl hF
  let a' := fun i => (a i).subst (S := AlgebraicClosure F) Sum.inl hF
  have base i : (⟨P', a' i⟩ : Circuit (AlgebraicClosure F) τ m).polynomial =
      map hF (⟨P, a i⟩ : Circuit F τ m).polynomial :=
    (⟨P, a i⟩ : Circuit F τ m).map_polynomial hF
  apply borderSize_le_iff.mpr
  change geometricApprox e _ (map hF (eval₂ C _ p))
  rw [map_eval₂]
  have h := geometricApprox_aeval_shared P' a' e (borderSize_spec d p)
  rw [homogeneousComponent_eq_self (hp.map hF)] at h
  change geometricApprox e _ (aeval (fun i => map hF (⟨P, a i⟩ : Circuit F τ m).polynomial) (map hF p))
  simpa only [base] using h

/-- Equation (12.1), with the explicit absolute constant 2. Source and target degrees may
differ since some variables may be set to scalars. -/
theorem borderSize_projection_le (φ : Projection F σ τ) {p : MvPolynomial σ F}
    (hp : p.IsHomogeneous d) (e : ℕ) :
    borderSize e (φ.hom p) ≤ 2 * (d + 1)^2 * borderSize d p := by
  let a : σ → Ref F τ 0 := fun i => (φ i).elim .var .const
  have inputs i : (⟨.nil, a i⟩ : Circuit F τ 0).polynomial =
      (φ i).elim X C := by
    cases h : φ i <;> simp [a, h, Circuit.polynomial, Circuit.eval, Ref.read]
  have bound := borderSize_aeval_shared_le .nil a hp e
  change borderSize e (aeval (fun i => (φ i).elim X C) p) ≤ _
  simpa only [inputs, Nat.zero_add] using bound

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeFirstMinimum

/-! # The exact public tie rule for finite coordinate and team scans

The public scan orders finite indices numerically and changes the incumbent
only for a strict improvement. The returned index is smaller than every other
index with the same minimum value.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

variable {β : Type*} [LinearOrder β] {n : ℕ}

/-- Characterization of the index returned by the public first-minimum scan,
including ties and a singleton search range. -/
theorem firstMinimum_eq_iff (f : Fin (n+1) → β) (i : Fin (n+1)) :
    firstMinimum f = i ↔ (∀ j, f i ≤ f j) ∧ ∀ j, f j ≤ f i → i ≤ j := by
  have hsome : (List.finRange (n+1)).argmin f ≠ none := by
    intro hn
    have hm := List.mem_finRange i
    rw [List.argmin_eq_none.mp hn] at hm
    contradiction
  have he : firstMinimum f = i ↔ (List.finRange (n+1)).argmin f = some i := by
    unfold firstMinimum
    cases h : (List.finRange (n+1)).argmin f <;> simp_all
  rw [he, List.argmin_eq_some_iff]
  simp only [List.mem_finRange, List.idxOf_finRange, true_implies, true_and]
  rfl

/-- Checking strict improvements before the advertised index and ordinary
minimality afterwards is equivalent to checking the exact first minimizer. -/
theorem firstMinimum_eq_iff_scan (f : Fin (n+1) → β) (i : Fin (n+1)) :
    firstMinimum f = i ↔ (∀ j < i, f i < f j) ∧ ∀ j, i < j → f i ≤ f j := by
  rw [firstMinimum_eq_iff]
  constructor
  · rintro ⟨h,hfirst⟩
    exact ⟨fun j hj => lt_of_not_ge fun hz => hj.not_ge (hfirst j hz), fun j _ => h j⟩
  · rintro ⟨hleft,hright⟩
    constructor
    · intro j
      rcases lt_trichotomy j i with h|rfl|h
      · exact (hleft j h).le
      · rfl
      · exact hright j h
    · intro j hj
      exact le_of_not_gt fun h => (hleft j h).not_ge hj

end Cube

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeams

/-!
# Greedy assignment of symbol groups to teams

Section 8.2 assigns each group to a team of minimum current weight. We implement
the first-minimum tie rule and prove that every final weight is at most the mean
total weight plus the largest group weight. Rational weights accommodate the
raw-wire charge of one millionth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- The new load vector after assigning a group to a minimum-load team. -/
def assignGroup {r : ℕ} (x : Fin (r+1) → ℚ) (w : ℚ) : Fin (r+1) → ℚ :=
  fun j ↦ x j + if j = firstMinimum x then w else 0

/-- Traverse the group weights in the declared order. -/
def assignGroups {r : ℕ} (ws : List ℚ) (x : Fin (r+1) → ℚ) : Fin (r+1) → ℚ :=
  ws.foldl assignGroup x

private theorem total_assign {r : ℕ} (x : Fin (r+1) → ℚ) (w : ℚ) :
    (∑ j, assignGroup x w j) = (∑ j, x j) + w := by
  simp [assignGroup,Finset.sum_add_distrib]

private theorem sum_nonneg (ws : List ℚ) (hw : ∀ w ∈ ws, 0 ≤ w) : 0 ≤ ws.sum := by
  induction ws with
  | nil => simp
  | cons w ws ih => exact add_nonneg (hw w (by simp)) (ih (fun t ht ↦ hw t (by simp [ht])))

/-- Adding any list of nonnegative group weights preserves the bound on the
largest load above the mean. -/
theorem assignGroups_bound {r : ℕ} (ws : List ℚ) (x : Fin (r+1) → ℚ) (M : ℚ)
    (hw : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ M)
    (hx : ∀ j, x j ≤ (∑ i, x i)/(r+1) + M) (j : Fin (r+1)) :
    assignGroups ws x j ≤ ((∑ i, x i)+ws.sum)/(r+1) + M := by
  induction ws generalizing x with
  | nil => simpa [assignGroups] using hx j
  | cons w ws ih =>
    obtain ⟨h0,hM⟩ := hw w (by simp)
    have hpos : (0 : ℚ) < r+1 := by positivity
    have hmin : x (firstMinimum x) ≤ (∑ i, x i)/(r+1) := by
      apply (le_div_iff₀ hpos).mpr
      simpa [mul_comm] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ firstMinimum_le x i)
    have step (i : Fin (r+1)) : assignGroup x w i ≤ (∑ k, assignGroup x w k)/(r+1) + M := by
      rw [total_assign,add_div]
      by_cases hi : i = firstMinimum x
      · rw [assignGroup,ite_eq_left hi,hi]
        linarith only [hmin,hM,div_nonneg h0 hpos.le]
      · rw [assignGroup,ite_eq_right hi,add_zero]
        linarith only [hx i,div_nonneg h0 hpos.le]
    have ht := ih (assignGroup x w) (fun t ht ↦ hw t (by simp [ht])) step
    simpa only [assignGroups,List.foldl_cons,List.sum_cons,total_assign,add_assoc] using ht

/-- Starting with empty teams, all final weights are at most the mean plus the
maximum admissible group weight. -/
theorem assigned_weight_le {r : ℕ} (ws : List ℚ) (M : ℚ) (hM : 0 ≤ M)
    (hw : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ M) (i : Fin (r+1)) :
    assignGroups ws (fun _ ↦ 0) i ≤ ws.sum/(r+1) + M := by
  simpa using assignGroups_bound ws (fun _ : Fin (r+1) ↦ 0) M hw (by simpa using hM) i

end Cube

end BorderVNP
end Computability
end OAI

end
