module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0107
public import OAI.Computability.BorderVNP.PlaneProof.S0088
public import OAI.Computability.BorderVNP.PlaneProof.S0080
public import OAI.Computability.VPVNP.RAMTapeRoutinePorts
public import OAI.Computability.VPVNP.StructuredStackLoop
public import OAI.Computability.BorderVNP.PlaneProof.S0077
public import OAI.Computability.BorderVNP.PlaneProof.S0030
public import OAI.Computability.BorderVNP.PlaneProof.S0085
public import OAI.Computability.VPVNP.VerifierMachineSplice
public import OAI.Computability.BorderVNP.PlaneProof.S0090
public import OAI.Computability.RationalHitting.UnaryArithmetic
public import Mathlib.Data.Nat.Bitwise

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CoverRelativePlacement

/-!
# Relative position tables for moving whole networks

Normalize the position of a frame into the tie-resolved base tile, retaining
its direction. One finite table, indexed by the low residue and relative
segment type, gives the new relative frame and an integral tile carry. The
modular correction supplies the other factor of the output tile address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open UpperHalfPlane Set BorderVNP.Hecke

/-- Unique quaternion moving a position into the tie-resolved base tile. -/
noncomputable def toBaseTile (z : UpperHalfPlane) : gamma 1 :=
  (existsUnique_mem_planeTile 0 z).exists.choose

/-- The chosen quaternion puts the position in the exact tile. -/
theorem toBaseTile_mem (z : UpperHalfPlane) : gammaSL 1 (toBaseTile z) • z ∈ planeTile 0 :=
  (existsUnique_mem_planeTile 0 z).exists.choose_spec

/-- Multiplying a position by a lattice element changes its normalization by the inverse element. -/
theorem toBaseTile_smul (b : gamma 1) (z : UpperHalfPlane) :
    toBaseTile (gammaSL 1 b • z) = toBaseTile z * b⁻¹ := by
  apply (existsUnique_mem_planeTile 0 (gammaSL 1 b • z)).unique (toBaseTile_mem _)
  rw [map_mul, map_inv, mul_smul, inv_smul_smul]
  exact toBaseTile_mem z

/-- Representative retaining the actual direction after translating the position into the base tile. -/
noncomputable def relativeFrame (x : SL) : SL := gammaSL 1 (toBaseTile (x • I)) * x

/-- Integral tile carry of a frame. -/
noncomputable def frameCarry (x : SL) : gamma 1 := (toBaseTile (x • I))⁻¹

/-- Recover the exact frame from the carry and its representative, including on seams. -/
theorem carry_mul_relative (x : SL) : gammaSL 1 (frameCarry x) * relativeFrame x = x := by
  simp [frameCarry, relativeFrame]

/-- The relative frame lies over the position tile. -/
theorem relativeFrame_mem (x : SL) : relativeFrame x • I ∈ planeTile 0 := by
  rw [relativeFrame,mul_smul]
  exact toBaseTile_mem _

/-- An integral deck translation changes only the tile address. -/
theorem relativeFrame_translate (b : gamma 1) (x : SL) :
    relativeFrame (gammaSL 1 b * x) = relativeFrame x := by
  simp [relativeFrame, mul_smul, toBaseTile_smul, mul_assoc]

/-- Carries transform by the same integral translation as the full frame. -/
theorem frameCarry_translate (b : gamma 1) (x : SL) :
    frameCarry (gammaSL 1 b * x) = b * frameCarry x := by
  simp [frameCarry, mul_smul, toBaseTile_smul]

/-- Low-key table for a fixed relative type. Its frame data are independent of the depth. -/
noncomputable def movedLowFrame (g : SL) {a : ℕ} (low : Deck (1+2*a)) (frame : SL) : SL :=
  g * ((deckTileEquiv (1+2*a) low).out : SL) * frame

private theorem moved_low_factor {g : SL} {a : ℕ} (hg : Clears g a) (b : gamma 1) (frame : SL) : g * (gammaSL 1 b * frame) = gammaSL 1 (baseFrame.symm (correction hg (baseFrame b))) *
      movedLowFrame g (b : Deck (1+2*a)) frame := by
    change g * (gammaSL 1 b * frame) = (baseFrame (baseFrame.symm (correction hg (baseFrame b))) : SL) *
      (g * (lowRepresentative a (baseFrame b) : SL) * frame)
    rw [baseFrame.apply_symm_apply, ← mul_assoc (correction hg (baseFrame b) : SL), correction_formula, mul_assoc]
    rfl

/-- The relative frame after motion is exactly the low-table representative. -/
theorem moved_relative_eq {g : SL} {a : ℕ} (hg : Clears g a) (b : gamma 1) (frame : SL) :
    relativeFrame (g * (gammaSL 1 b * frame)) =
      relativeFrame (movedLowFrame g (b : Deck (1+2*a)) frame) := by
  rw [moved_low_factor hg b frame, relativeFrame_translate]

/-- The low table supplies a finite displacement; the modular correction accounts for
the remaining high digits. Together they give the actual output tile of every frame. -/
theorem moved_carry_eq {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d)
    (b : gamma 1) (frame : SL) :
    (frameCarry (g * (gammaSL 1 b * frame)) : Deck (d+2*a)) =
      placedTile hg hd (fun low => (frameCarry (movedLowFrame g low frame) : Deck (d+2*a)))
        (b : Deck (d+2*a+2*a)) := by
  rw [moved_low_factor hg b frame, frameCarry_translate, QuotientGroup.mk_mul, placedTile]
  congr 1

/-- Finite relative-type catalogs are closed under a fixed finite motion list,
uniformly over all deep levels and all tile addresses. -/
theorem finite_relative_catalog {a : ℕ} {M T : Type*} [Finite M] [Finite T]
    (motion : M → SL) (hg : ∀ i, Clears (motion i) a) (typeFrame : T → SL) :
    ∃ S : Set SL, S.Finite ∧ ∀ i t (b : gamma 1),
      relativeFrame (motion i * (gammaSL 1 b * typeFrame t)) ∈ S := by
  let f (v : M × Deck (1+2*a) × T) := relativeFrame (movedLowFrame (motion v.1) v.2.1 (typeFrame v.2.2))
  refine ⟨range f,finite_range f,?_⟩
  intro i t b
  exact ⟨(i,(b : Deck (1+2*a)),t),(moved_relative_eq (hg i) b (typeFrame t)).symm⟩

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellFragments

/-! # Private scratch banks for the sparse generator's returning routines -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape

/-- Caller-visible input, enclosing loop environment and reversed output bitstream. -/
inductive IO where
  | row | env | out
  deriving DecidableEq

instance : Fintype IO := derive_fintype% _

/-- Values at the three public call-boundary ports. -/
def io (row env out : List Bool) : Stacks IO
  | .row => row
  | .env => env
  | .out => out

/-- A returning finite routine with private work registers beyond its call-boundary ports. -/
structure Fragment (K : Type) where
  /-- Scratch names local to this routine, fixed independently of the input. -/
  Scratch : Type
  /-- Only finitely many work stacks are allocated. -/
  [finite : Fintype Scratch]
  /-- Work stack names can be compared. -/
  [decEq : DecidableEq Scratch]
  /-- Actual elementary instruction table of the routine. -/
  body : FiniteRoutine (K ⊕ Scratch)

attribute [instance] Fragment.finite Fragment.decEq

namespace Fragment

variable {K L : Type} [DecidableEq K] [DecidableEq L]

/-- At entry and normal return every private scratch stack is empty. -/
abbrev bank (r : Fragment K) (s : Stacks K) : Stacks (K ⊕ r.Scratch) := Sum.elim s (fun _ => [])

/-- Actual deterministic instruction sequence of one call, preserving scratch cleanliness. -/
abbrev Runs (r : Fragment K) (n : ℕ) (s u : Stacks K) := r.body.Runs n (r.bank s) (r.bank u)

/-- Expose an ordinary returning routine on all its existing ports. -/
def plain (f : FiniteRoutine K) : Fragment K where
  Scratch := Empty
  body := f.onPorts Sum.inl

/-- Exposing all ports incurs no instructions. -/
theorem runs_plain {f : FiniteRoutine K} {t : ℕ} {s u : Stacks K} (h : f.Runs t s u) :
    (plain f).Runs t s u := by
  apply f.runs_onPorts_framed Sum.inl_injective h (fun _ => rfl) (fun _ => rfl)
  intro p hp
  cases p with
  | inl k => exact (hp k rfl).elim
  | inr e => exact e.elim

/-- Rename public ports to selected registers of a larger caller. -/
def mount (r : Fragment K) (ports : K → L) : Fragment L where
  Scratch := r.Scratch
  body := r.body.onPorts (Sum.map ports id)

/-- Running a mounted fragment leaves every caller port outside its image unchanged. -/
theorem runs_mount (r : Fragment K) {ports : K → L} (hp : Function.Injective ports)
    {t : ℕ} {s u : Stacks K} {a b : Stacks L} (h : r.Runs t s u)
    (hin : ∀ k, a (ports k) = s k) (hout : ∀ k, b (ports k) = u k)
    (hother : ∀ l, (∀ k, ports k ≠ l) → b l = a l) : (r.mount ports).Runs t a b := by
  apply r.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨hp, Function.injective_id⟩) h
  · intro p; cases p with | inl k => exact hin k | inr j => rfl
  · intro p; cases p with | inl k => exact hout k | inr j => rfl
  · intro p hn
    cases p with
    | inl l => exact hother l (fun k hk => hn (.inl k) (congrArg Sum.inl hk))
    | inr j => rfl

/-- Sequence two fragments with disjoint scratch spaces and common call-boundary ports. -/
def seq (a b : Fragment K) : Fragment K where
  Scratch := a.Scratch ⊕ b.Scratch
  body := (a.body.onPorts (Sum.map id Sum.inl)).followedBy (b.body.onPorts (Sum.map id Sum.inr))

/-- Calls can be linked without moving or copying their common registers. -/
theorem runs_seq (a b : Fragment K) {s u v : Stacks K} {t₁ t₂ : ℕ}
    (ha : a.Runs t₁ s u) (hb : b.Runs t₂ u v) : (seq a b).Runs (t₁+t₂) s v := by
  apply FiniteRoutine.Runs.followedBy (t := (seq a b).bank u)
  · apply a.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩) ha
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · intro i hn; cases i with | inl k => exact (hn (.inl k) rfl).elim | inr j => rfl
  · apply b.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩) hb
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · intro i hn; cases i with | inl k => exact (hn (.inl k) rfl).elim | inr j => rfl

end Fragment

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDivision

/-! # Public integer divisions for shortening pools

The divisors in a direction pool and a matched block are fixed constants. Compile the actual
stack division procedure into a shared Boolean circuit on the same most-significant-bit-first
words as the public sort, including zero input and words of length zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open StackFrame ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open RationalHitting RationalHitting.StackLanguage

/-- A polynomial-size Boolean DAG computing Euclidean division by a fixed positive constant. -/
theorem fixed_division_frames (d : ℕ) (hd : 0 < d) :
    ∃ C e : ℕ, ∀ w, ∃ f : Frame (Fin w) (Fin w),
      f.size ≤ C*(w+1)^e ∧ ∀ x, value (f.eval x) = value x / d := by
  let m : {a : ℕ // 0 < a} := ⟨d,hd⟩
  have hpair : Poly (fun x : ℕ => (x,m)) := StackLanguage.Poly.id.pair (StackLanguage.Poly.const m)
  have h : Poly (fun x : ℕ => x / d) := Cover.Frame.quotient_poly.comp hpair
  obtain ⟨p⟩ := h
  obtain ⟨c,hc⟩ := programFrame_size p.program p.input p.output
  let budget : TimeBound := 12*TimeBound.variable^2 +
    .const c * (TimeBound.variable + p.bound + 3)^2
  obtain ⟨C,e,_,_,hg⟩ := budget.growth
  refine ⟨C,e,fun w => ?_⟩
  let run := programFrame p.program p.input p.output w (p.bound.eval (w+1))
  let result := (natDecodeFrame w).subst (run.subst (natEncodeFrame w))
  refine ⟨result,?_,fun x => ?_⟩
  · have hcodec : (natEncodeFrame w).size ≤ 12*(w+1)^2 := (natEncodeFrame_size w).trans (by nlinarith)
    have hcost := hc w (p.bound.eval (w+1))
    simp only [result,Frame.subst_size,natDecodeFrame_size,add_zero]
    apply (Nat.add_le_add hcodec hcost).trans
    calc
      _ ≤ 12*(w+1)^2 + c*((w+1) + p.bound.eval (w+1) + 3)^2 := by gcongr; omega
      _ ≤ _ := by simpa [budget] using hg (w+1) (by omega)
  · have hl : (value x).bits.length ≤ w := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr (value_lt x)
    obtain ⟨t,ht,he⟩ := p.correct (value x)
    have hlen : (code (value x)).length + 1 ≤ w+1 := Nat.add_le_add_right hl 1
    have hrun := programFrame_correct p.program p.input p.output he (W := w) hl
      (ht.trans (p.bound.monotone hlen))
    have hr : (run.subst (natEncodeFrame w)).eval x = padded w (value x / d).bits := by
      funext j
      rw [Frame.subst_eval, natEncodeFrame_correct]
      exact congrFun hrun j
    let q : Fin (2^w) := ⟨value x / d, (Nat.div_le_self _ _).trans_lt (value_lt x)⟩
    have heq : result.eval x = (numberWords w).symm q := by
      funext j
      rw [show result.eval x j = (natDecodeFrame w).eval ((run.subst (natEncodeFrame w)).eval x) j
        by simp only [result, Frame.subst_eval], hr]
      exact congrFun (natDecodeFrame_correct q) j
    rw [heq,value_encode]

end Packing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDeckCandidateWord

/-! # Fixed-width natural score expressions with shared binary multiplication

All operations compute their residues. Exact evaluation consequently requires
a capacity check only on the final result of the expression.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate.Word

open PackedHistogram ParseBatchLookup ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ I : Type*} [Fintype σ] [Fintype I] {w a : ℕ}

private theorem repack (v : Fin (w+a) → Bool) : prepend (v ∘ highPin w) (v ∘ lowPin a) = v := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext j
    refine Fin.cases rfl (fun i => ?_) j
    simpa [prepend, highPin, lowPin, Function.comp_def] using congrFun (ih (v ∘ Fin.succ)) i

/-- Discarding the high field computes reduction modulo the low word capacity. -/
theorem low_value (v : Fin (w+a) → Bool) :
    value (v ∘ lowPin a) = value v % 2^w := by
  have he := congrArg value (repack v)
  rw [value_prepend] at he
  rw [← he, Nat.mul_comm _ (2^w), Nat.mul_add_mod, Nat.mod_eq_of_lt (value_lt _)]

private theorem cast_value {s t : ℕ} (h : s=t) (v : Fin t → Bool) : value (v ∘ Fin.cast h) = value v := by
  subst t
  rfl

/-- Expose the low w bits of any sufficiently long word without adding a gate. -/
noncomputable def trim {s : ℕ} (h : w ≤ s) (f : Frame σ (Fin s)) : Frame σ (Fin w) :=
  f.select (Fin.cast (show w+(s-w)=s by omega) ∘ lowPin (s-w))

theorem trim_value {s : ℕ} (h : w ≤ s) (f : Frame σ (Fin s)) (x : σ → Bool) :
    value ((trim h f).eval x) = value (f.eval x) % 2^w := by
  let eq : w+(s-w)=s := by omega
  let v := f.eval x ∘ Fin.cast eq
  have hbit : (trim h f).eval x = v ∘ lowPin (s-w) := by
    funext j
    exact Frame.select_eval _ _ _ _
  rw [hbit, low_value, cast_value]

private def addExpr (w : ℕ) : Fin w → Expr (Fin w ⊕ Fin w) :=
  addWord (fun j => .input (.inl j)) (fun j => .input (.inr j))

private theorem add_value (x : Fin w ⊕ Fin w → Bool) :
    wordValue x (addExpr w) = (value (x ∘ Sum.inl) + value (x ∘ Sum.inr)) % 2^w := by
  let a : Fin w → Expr (Fin w ⊕ Fin w) := fun j => .input (.inl j)
  let b : Fin w → Expr (Fin w ⊕ Fin w) := fun j => .input (.inr j)
  have h := sumWord_value_carry x false a b
  change ((carryWord false a b).eval x).toNat*2^w + wordValue x (addExpr w) =
    value (x ∘ Sum.inl) + value (x ∘ Sum.inr) + 0 at h
  rw [Nat.add_zero] at h
  rw [← h, Nat.mul_comm _ (2^w), Nat.mul_add_mod]
  exact (Nat.mod_eq_of_lt (value_lt _)).symm

/-- A fixed arithmetic score expression over natural-valued fields. -/
inductive Formula (I : Type*) where
  | var (i : I) | num (n : ℕ) | add (a b : Formula I) | mul (a b : Formula I)

namespace Formula

/-- Unbounded natural semantics of the score expression. -/
def eval (x : I → ℕ) : Formula I → ℕ
  | .var i => x i | .num n => n | .add a b => a.eval x + b.eval x | .mul a b => a.eval x * b.eval x

omit [Fintype I] in
/-- Reducing all field inputs before arithmetic preserves the final residue. -/
theorem eval_mod (p : Formula I) (x : I → ℕ) (m : ℕ) :
    p.eval (fun i => x i % m) % m = p.eval x % m := by
  induction p with
  | var i => simp [eval]
  | num n => rfl
  | add a b ha hb =>
    simp only [eval]
    rw [Nat.add_mod, ha, hb, ← Nat.add_mod]
  | mul a b ha hb =>
    simp only [eval]
    rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]

/-- Number of nodes in the fixed scalar score formula. -/
def nodes : Formula I → ℕ
  | .var _ | .num _ => 1 | .add a b | .mul a b => a.nodes + b.nodes + 1

/-- Compile one arithmetic expression using a full-width local binary multiplier. -/
noncomputable def compile (mul : Frame (Fin w ⊕ Fin w) (Fin (2*w))) : Formula I → Frame (I × Fin w) (Fin w)
  | .var i => Frame.initial (fun j => (i,j))
  | .num n => (Frame.initial id).step (fixed ⟨n%2^w, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
  | .add a b => (Crossing.parallelFrame (a.compile mul) (b.compile mul)).step (addExpr w)
  | .mul a b => (trim (by omega : w ≤ 2*w) mul).subst (Crossing.parallelFrame (a.compile mul) (b.compile mul))

/-- The compiled expression gives the exact residue for every input, even if a subexpression overflows. -/
theorem compile_value (mul : Frame (Fin w ⊕ Fin w) (Fin (2*w)))
    (hm : ∀ x y, value (mul.eval (Sum.elim x y)) = value x * value y)
    (p : Formula I) (z : I × Fin w → Bool) :
    value ((p.compile mul).eval z) = p.eval (fun i => value (fun j => z (i,j))) % 2^w := by
  induction p with
  | var i =>
    have hz : (Frame.initial (fun j : Fin w => (i,j))).eval z = fun j => z (i,j) := funext (Frame.initial_eval _ _)
    simp [compile, hz, eval, Nat.mod_eq_of_lt (value_lt _)]
  | num n =>
    change value (fun j => ((Frame.initial id).step _).eval z j) = n%2^w
    simp only [Frame.step_eval, fixed, StatementCircuit.Expr.eval, ParseBatchCounts.value_encode]
  | add a b ha hb =>
    let t := (Crossing.parallelFrame (a.compile mul) (b.compile mul)).eval z
    have h := add_value t
    simp only [t, Function.comp_def, Crossing.parallelFrame_eval_inl, Crossing.parallelFrame_eval_inr, ha, hb] at h
    change value (fun j => ((Formula.add a b).compile mul).eval z j) = _
    simpa only [compile, Frame.step_eval, wordValue, eval, Nat.add_mod_mod, Nat.mod_add_mod] using h
  | mul a b ha hb =>
    let t := (Crossing.parallelFrame (a.compile mul) (b.compile mul)).eval z
    have he : t = Sum.elim ((a.compile mul).eval z) ((b.compile mul).eval z) := by
      funext j
      cases j <;> simp [t]
    have hz : ((Formula.mul a b).compile mul).eval z = (trim (by omega : w ≤ 2*w) mul).eval t :=
      funext fun j => Frame.subst_eval _ _ _ _
    rw [hz, trim_value, he, hm, ha, hb, Nat.mul_mod_mod, Nat.mod_mul_mod]
    rfl

/-- Word size times a local arithmetic cost bounds every node of a fixed expression. -/
theorem compile_size (mul : Frame (Fin w ⊕ Fin w) (Fin (2*w))) (p : Formula I) :
    (p.compile mul).size ≤ p.nodes * (mul.size + w*(16*w+22) + 1) := by
  induction p with
  | var i => simp [compile]
  | num n =>
    apply (Frame.step_size_le _ _ 1 (fun _ => le_rfl)).trans
    simp [nodes]
    nlinarith
  | add a b ha hb =>
    have h := Frame.step_size_le (Crossing.parallelFrame (a.compile mul) (b.compile mul)) (addExpr w) (16*w+22)
      (fun j => sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) j)
    simp only [Crossing.parallelFrame_size, Fintype.card_fin] at h
    exact h.trans (by simp only [nodes, Nat.add_mul, Nat.one_mul]; omega)
  | mul a b ha hb =>
    simp only [compile, trim, Frame.subst_size, Frame.select_size, Crossing.parallelFrame_size, nodes, Nat.add_mul, Nat.one_mul]
    omega

end Formula
end PackedDeckCandidate.Word

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDeckScore

/-! # Exact conditional-expectation score circuits at one deck refinement

The shifted addresses for a candidate are supplied by the deck multiplier on
the earlier shared frame. All tile rows are accessed through batched weighted
queries. Each relative bin and each of the boundedly many children costs one
pair of histogram batches and a linear number of binary multiplications.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork CoverDeck
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {B G H : Type*} [Fintype B] [Fintype G] [Fintype H] [DecidableEq H]
variable {m k w : ℕ}

/-- Nonnegative prior and candidate counts, plus all translated residue addresses. -/
abbrev Input (B G H : Type*) (m k w : ℕ) :=
  (Bool × B × G × Fin w) ⊕ (Fin m × H × Fin k)

/-- Physical count in a bin before the translation is applied. -/
def counts (x : Input B G H m k w → Bool) (side : Bool) (t : B) (g : G) : ℕ :=
  value fun j => x (.inl (side,t,g,j))

/-- Numerical label of a translated residue, supplied by the deck multiplier. -/
def translated (x : Input B G H m k w → Bool) (i : Fin m) (v : H) : ℕ :=
  value fun j => x (.inr (i,v,j))

/-- Sufficient accumulator width for all translated dot products in a score. -/
abbrev scoreBits (B H : Type*) [Fintype B] [Fintype H] (w : ℕ) := sumBits (B × H) (2*w)

private noncomputable def queryWord (index : H ↪ Fin (2^k)) (side : Bool) (i : Fin m) (v : H) :
    Fin k → Expr (Input B G H m k w) :=
  if side then fun j => .input (.inr (i,v,j)) else fixed (index v)

/-- The source labels and all unshifted query labels are hardwired. Shifted query labels
are input wires, so a variable candidate does not require a quadratic translation table. -/
noncomputable def part (π : G → H) (index : H ↪ Fin (2^k)) (side : Bool) (i : Fin m) (t : B) :
    Frame (Input B G H m k w) (H × Fin w) :=
  queries (layout G H) (fun g => fixed (index (π g))) (fun g j => .input (.inl (side,t,g,j))) (queryWord index side i)

omit [DecidableEq H] in
theorem part_size (π : G → H) (index : H ↪ Fin (2^k)) (side : Bool) (i : Fin m) (t : B) :
    (part (w := w) π index side i t).size ≤ queryCost (batchBits G H) k w := by
  apply (queries_size _ _ _ _ 1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) ?_).trans
  · simp [queryCost, batchBits]
  · intro h j
    cases side <;> exact le_rfl

/-- One translated or unshifted histogram, in the shared physical residue order. -/
theorem part_value [Mul H] (π : G → H) (index : H ↪ Fin (2^k)) (side : Bool) (i : Fin m) (t : B)
    (x : Input B G H m k w → Bool) (c : H)
    (haddr : ∀ v, translated x i v = (index (c*v)).val)
    (fits : ∀ v, histogram π (counts x side t) v < 2^w) (v : H) :
    value (fun j => (part π index side i t).eval x (v,j)) =
      histogram π (counts x side t) (if side then c*v else v) := by
  let vs (g : G) (j : Fin w) : Expr (Input B G H m k w) := .input (.inl (side,t,g,j))
  have src g : wordValue x (vs g) = counts x side t g := rfl
  have eq (h : H) : (∑ g, if (index (π g)).val = (index h).val then wordValue x (vs g) else 0) =
      histogram π (counts x side t) h := by
    simp [histogram, fiber, Finset.sum_filter, src, Fin.val_inj, index.injective.eq_iff]
  have hf (a : ℕ) : (∑ g, if wordValue x (fixed (index (π g))) = a then wordValue x (vs g) else 0) < 2^w := by
    simp only [fixed_value]
    by_cases h : ∃ v, (index v).val = a
    · obtain ⟨u,rfl⟩ := h
      exact (eq u).trans_lt (fits u)
    · have hn (g) : (index (π g)).val ≠ a := fun he => h ⟨π g,he⟩
      simp [hn]
  change value (fun j => (queries (layout G H) _ vs (queryWord index side i)).eval x (v,j)) = _
  rw [queries_value _ _ _ _ _ hf]
  have hq : wordValue x (queryWord index side i v) = (index (if side then c*v else v)).val := by
    cases side with
    | false => exact fixed_value x _
    | true => exact haddr v
  simp only [hq, fixed_value]
  exact eq _

/-- Explicit cost of one child: two histogram batches per relative bin, one binary
multiplication per residue and bin, and one wide shared sum. -/
def childCost (B G H : Type*) [Fintype B] [Fintype G] [Fintype H] (k w C e : ℕ) :=
  1 + (2*Fintype.card B)*queryCost (batchBits G H) k w +
    (1 + Fintype.card (B × H)*(C*(w+1)^e) + queryCost (batchBits (B × H) Unit) 0 (scoreBits B H w))

variable [Group G] [Group H]

/-- For all input-dependent children, compute their integer numerators in independent output
words. Child and residue address wires from an earlier frame can be spliced in once. -/
theorem exists_scores_uniform :
    ∃ C e : ℕ, ∀ (B : Type*) (G : Type*) (H : Type*)
      [Fintype B] [Fintype G] [Fintype H] [DecidableEq H] [Group G] [Group H] (m k w : ℕ) (π : G →* H) (index : H ↪ Fin (2^k)),
      ∃ f : Frame (Input B G H m k w) (Fin m × Fin (scoreBits B H w)),
        f.size ≤ 1 + m * childCost B G H k w C e ∧
        ∀ (x : Input B G H m k w → Bool) (child : Fin m → H),
          (∀ i v, translated x i v = (index (child i * v)).val) →
          (∀ side t v, histogram π (counts x side t) v < 2^w) →
          ∀ i, value (fun j => f.eval x (i,j)) = numerator π (counts x false) (counts x true) (child i) := by
  obtain ⟨C,e,dot⟩ := dotFrames
  refine ⟨C,e,?_⟩
  intro B G H instB instG instH decH groupG groupH m k w π index
  obtain ⟨d,hd,he⟩ := dot (B × H) w
  let hist (i : Fin m) (p : Bool × B) := part (w := w) (⇑π) index p.1 i p.2
  have hb (i : Fin m) := Crossing.exists_parallelFrames (out := fun _ : Bool × B => H × Fin w) (hist i)
  choose both hsize heval using hb
  let pick (p : (B × H) × (Fin w ⊕ Fin w)) : Σ _ : Bool × B, H × Fin w :=
    p.2.elim (fun j => ⟨(true,p.1.1),p.1.2,j⟩) (fun j => ⟨(false,p.1.1),p.1.2,j⟩)
  let one (i : Fin m) := d.subst ((both i).select pick)
  obtain ⟨all,hs,hv⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin m => Fin (scoreBits B H w)) one
  refine ⟨all.select (fun p => ⟨p.1,p.2⟩), ?_, ?_⟩
  · have per (i : Fin m) : (one i).size ≤ childCost B G H k w C e := by
      have h := Finset.sum_le_sum (s := Finset.univ) (fun (p : Bool × B) _ => part_size (w := w) (⇑π) index p.1 i p.2)
      change (∑ p : Bool × B, (hist i p).size) ≤ _ at h
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_bool, Nat.cast_id] at h
      simp only [one, Frame.subst_size, Frame.select_size, childCost]
      exact Nat.add_le_add ((hsize i).trans (Nat.add_le_add_left h _)) hd
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => per i)
    simpa only [Frame.select_size, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using
      hs.trans (Nat.add_le_add_left ht 1)
  · intro x child haddr fits i
    let z := ((both i).select pick).eval x
    have zout (j : Fin (scoreBits B H w)) : (all.select (fun p : Fin m × Fin (scoreBits B H w) => ⟨p.1,p.2⟩)).eval x (i,j) =
        d.eval z j := by simp only [Frame.select_eval, hv, one, Frame.subst_eval, z]
    simp only [zout, he, numerator, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro v _
    have left := part_value (⇑π) index true i t x (child i) (haddr i) (fits true t) v
    have right := part_value (⇑π) index false i t x (child i) (haddr i) (fits false t) v
    simp only [z, Frame.select_eval, pick, Sum.elim_inl, Sum.elim_inr, heval, hist]
    exact congrArg₂ Nat.mul left right

/-- Specialization of the universal cost constants to one tower level. -/
theorem exists_scores :
    ∃ C e : ℕ, ∀ (m k w : ℕ) (π : G →* H) (index : H ↪ Fin (2^k)),
      ∃ f : Frame (Input B G H m k w) (Fin m × Fin (scoreBits B H w)),
        f.size ≤ 1 + m * childCost B G H k w C e ∧
        ∀ (x : Input B G H m k w → Bool) (child : Fin m → H),
          (∀ i v, translated x i v = (index (child i * v)).val) →
          (∀ side t v, histogram π (counts x side t) v < 2^w) →
          ∀ i, value (fun j => f.eval x (i,j)) = numerator π (counts x false) (counts x true) (child i) := by
  obtain ⟨C,e,h⟩ := exists_scores_uniform
  exact ⟨C,e,h B G H⟩

end PackedDeckScore

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverMotionFrames

/-! # Shared Boolean frames for quaternion arithmetic

The stack procedures for modular products and cleared motions each give one
Boolean frame for every cover depth. The frame works simultaneously on all
addresses of that depth. Prefixing a fixed binary modulus or unary depth
costs at most one gate per output wire.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting RationalHitting.StackLanguage BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame Expr)

private def prependExpr (I O : ℕ) (pre : List Bool) (j : Slots O) : Expr (Slots I) :=
  if j.1.val < pre.length then .const (decide (pre[j.1.val]? = j.2))
  else if h : j.1.val - pre.length < I then .input (⟨j.1.val-pre.length,h⟩, j.2)
  else .const (decide ((none : Option Bool) = j.2))

/-- Prefix literal bits to an incoming serialized word, padding or truncating
at the prescribed output width. -/
noncomputable def prependFrame (I O : ℕ) (pre : List Bool) : Frame (Slots I) (Slots O) :=
  (Frame.initial id).step (prependExpr I O pre)

/-- All slots of a bounded input are read from their correct shifted positions. -/
theorem prependFrame_correct (I O : ℕ) (pre x : List Bool) (hx : x.length ≤ I) :
    (prependFrame I O pre).eval (padded I x) = padded O (pre ++ x) := by
  funext ⟨j,b⟩
  rw [prependFrame,Frame.step_eval]
  by_cases h : j.val < pre.length
  · simp [prependExpr,h,padded,List.getElem?_append_left h,
      BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]
  · have he := List.getElem?_append_right (l₂ := x) (le_of_not_gt h)
    by_cases hj : j.val-pre.length < I
    · simp [prependExpr,h,hj,padded,he,
        BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]
    · have hz : x[j.val-pre.length]? = none := List.getElem?_eq_none (by omega)
      simp [prependExpr,h,hj,padded,he,hz,
        BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]

/-- The fixed prefix adds at most one gate per Boolean output wire. -/
theorem prependFrame_size (I O : ℕ) (pre : List Bool) :
    (prependFrame I O pre).size ≤ 3*O := by
  have h := Frame.step_size_le (Frame.initial id) (prependExpr I O pre) 1
    (by intro i; unfold prependExpr; split_ifs <;> rfl)
  simpa [prependFrame,Slots,mul_comm] using h

/-- Simulating any fixed polynomial-time procedure on a polynomial width
uses a polynomial number of shared gates, uniformly in the depth. -/
theorem procedureFrames {A B : Type} {ca : A → List Bool} {cb : B → List Bool} {f : A → B}
    (p : Procedure ca cb f) (widthBound : TimeBound) :
    ∃ C e : ℕ, ∀ d : ℕ,
      let W := widthBound.eval (d+1)
      (programFrame p.program p.input p.output W (p.bound.eval W)).size ≤ C*(d+1)^e := by
  obtain ⟨c,hc⟩ := programFrame_size p.program p.input p.output
  let bound : TimeBound := .const c * (widthBound + p.bound.comp widthBound + 3)^2
  obtain ⟨C,e,_,_,hb⟩ := bound.growth
  refine ⟨C,e,fun d => (hc _ _).trans ?_⟩
  simpa only [bound,TimeBound.eval_mul,TimeBound.eval_pow,TimeBound.eval_add,
    TimeBound.eval_comp,TimeBound.eval_const,TimeBound.eval_numeral] using hb (d+1) (by omega)

/-- Every depth has a single polynomial-size frame for modular multiplication
of the two serialized input addresses. Its output captures the complete product. -/
theorem binaryProduct_frames :
    ∃ C e : ℕ, ∀ l : ℕ, ∃ f : Frame (Slots (80*(l+1))) (Slots (width l)),
      f.size ≤ C*(l+1)^e ∧ ∀ x y : Address l,
      f.eval (padded _ (code ((⟨7^l, by positivity⟩, binaryCoords l x, binaryCoords l y)
        : ProductInput))) = wires l (x*y) := by
  obtain ⟨p,hp⟩ := binaryProduct_bit_steps
  obtain ⟨C,e,hce⟩ := procedureFrames p (80*TimeBound.variable)
  refine ⟨C,e,?_⟩
  intro l
  let W := 80*(l+1)
  let f := programFrame p.program p.input p.output W (p.bound.eval W)
  have hwidth : width l ≤ W := by dsimp [width,W]; omega
  let pick (j : Slots (width l)) : Slots W := (j.1.castLE hwidth,j.2)
  refine ⟨f.select pick, ?_, ?_⟩
  · exact hce l
  · intro x y
    obtain ⟨t,ht,he⟩ := hp l x y
    have hw := binaryProduct_input_length l x y
    have hv := programFrame_correct p.program p.input p.output he (W := W) (by omega) ht
    funext i
    exact (Frame.select_eval ..).trans (congrFun hv (pick i))

/-- A fixed cleared motion acts on canonical deck-address wires at polynomial
cost in the running depth. Its finite low table is built into the program. -/
theorem motionDeck_frames {g : Cover.Frame.SL} {a : ℕ} (hg : Cover.Frame.Clears g a) :
    ∃ C e : ℕ, ∀ d : ℕ, ∃ f : Frame (Slots (width (d+2*a))) (Slots (width d)),
      f.size ≤ C*(d+1)^e ∧ ∀ (hd : 1 ≤ d) (x : Deck (d+2*a)),
      f.eval (deckWires _ x) = deckWires _ (Cover.Frame.motionDeck hg hd x) := by
  obtain ⟨u,v,p,hp⟩ := Cover.Frame.motionDeck_bit_steps hg
  let wt : TimeBound := 30 * (TimeBound.variable + .const (2*a))
  obtain ⟨C,e,hce⟩ := procedureFrames p wt
  let budget : TimeBound := 3*wt + .const C * TimeBound.variable^e
  obtain ⟨D,k,_,_,hbudget⟩ := budget.growth
  refine ⟨D,k,?_⟩
  intro d
  let W := width (d+2*a)
  have hw : wt.eval (d+1) = W := by simp [wt,W,width]; omega
  let pre := codeWord (code (⟨d⟩ : Unary))
  let f := programFrame p.program p.input p.output W (p.bound.eval W)
  let combined := f.subst (prependFrame W W pre)
  have hwidth : width d ≤ W := by dsimp [width,W]; omega
  let pick (j : Slots (width d)) : Slots W := (j.1.castLE hwidth,j.2)
  refine ⟨combined.select pick, ?_, ?_⟩
  · have hs := hce d
    dsimp only at hs
    rw [hw] at hs
    have hh := hbudget (d+1) (by omega)
    simp only [budget,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,hw,
      TimeBound.eval_const,TimeBound.eval_pow,TimeBound.eval_variable] at hh
    simpa only [Frame.select_size,combined,Frame.subst_size] using
      (Nat.add_le_add (prependFrame_size W W pre) hs).trans hh
  · intro hd x
    obtain ⟨t,ht,he⟩ := hp d hd x
    have hx := Cover.Frame.motionDeck_input_length d a (deckAddress _ x).val
    have hv := programFrame_correct p.program p.input p.output he (W := W) (by dsimp [W,width]; omega) ht
    have hpref := prependFrame_correct W W pre (word _ (deckAddress _ x).val) (word_length ..)
    funext i
    change ((f.subst (prependFrame W W pre)).select pick).eval (padded W _) i = _
    rw [Frame.select_eval,Frame.subst_eval,hpref]
    exact congrFun hv (pick i)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellGeneratorDepth

/-! # Fixed address and control depths for private sparse generators -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Address (depth)

/-- Actual limits for the finite generator dispatcher. Sequences do not consume
control depth. A comparison costs two extra arithmetic levels for its compiled
difference `(a-b)+(b-a)`. -/
def Stmt.FitsDepth (d h : ℕ) : Stmt → Prop
  | .nil | .fixed _ => True
  | .read a => depth a ≤ d
  | .bit a b => depth a ≤ d ∧ depth b ≤ d
  | .seq a b => a.FitsDepth d h ∧ b.FitsDepth d h
  | .loop a s => 0 < h ∧ depth a ≤ d ∧ s.FitsDepth d (h-1)
  | .ifEq a b s t => 0 < h ∧ max (depth a) (depth b) + 2 ≤ d ∧ s.FitsDepth d (h-1) ∧ t.FitsDepth d (h-1)

/-- Boolean tests include an addition of the temporary-stack depth at each read. -/
def Term.FitsAddr (d : ℕ) : Term → Prop
  | .lit _ => True
  | .wire a => depth a + 1 ≤ d
  | .paramBit a b => depth a ≤ d ∧ depth b ≤ d
  | .not a => a.FitsAddr d
  | .and a b | .or a b => a.FitsAddr d ∧ b.FitsAddr d

/-- Arbitrarily long sequences of individually fitting records require the same
lexical-control bound. -/
theorem sequence_fitsDepth (l : List Stmt) {d h : ℕ} (hl : ∀ x ∈ l, x.FitsDepth d h) :
    (sequence l).FitsDepth d h := by
  induction l with
  | nil => trivial
  | cons x l ih => exact ⟨hl _ List.mem_cons_self, ih (fun i hi => hl _ (.tail _ hi))⟩

/-- Compiling a local Boolean expression adds no loop or conditional nesting. -/
theorem Term.emit_fitsDepth (a : Term) {d : ℕ} (ha : a.FitsAddr d) (h temp : ℕ) :
    (a.emit temp).FitsDepth d h := by
  induction a generalizing temp with
  | lit _ => trivial
  | wire v => simpa only [emit,Stmt.FitsDepth,FitsAddr,depth,zero_max] using ha
  | paramBit _ _ => exact ha
  | not a ih => exact ⟨ih ha temp,trivial,trivial⟩
  | and a b iha ihb | or a b iha ihb =>
    obtain ⟨h₁,h₂⟩ := ha
    simp only [emit,sequence,List.foldr_cons,List.foldr_nil,Stmt.FitsDepth,flip]
    simp [iha h₁, ihb h₂]

/-- Emitting a Boolean guard preserves its address bound and uses no lexical branching. -/
theorem Term.guard_fitsDepth (a : Term) {d : ℕ} (ha : a.FitsAddr d) (h : ℕ) :
    a.guard.FitsDepth d h := ⟨a.emit_fitsDepth ha h 0,trivial⟩

@[simp] theorem depth_weaken (a : NatExpr) : depth a.weaken = depth a := by
  induction a <;> simp [NatExpr.weaken,depth, *]

@[simp] theorem Term.weaken_fitsAddr (a : Term) (d : ℕ) : a.weaken.FitsAddr d ↔ a.FitsAddr d := by
  induction a <;> simp [weaken,FitsAddr, *]

@[simp] theorem Term.equal_fitsAddr (a b : Term) (d : ℕ) :
    (a.equal b).FitsAddr d ↔ a.FitsAddr d ∧ b.FitsAddr d := by simp [equal,FitsAddr]

/-- A static list of matches is compiled at the same bounded address depth. -/
theorem Term.any_fitsAddr (l : List Term) (d : ℕ) (h : ∀ a ∈ l, a.FitsAddr d) : (Term.any l).FitsAddr d := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨h _ List.mem_cons_self,ih (fun x hx => h _ (.tail _ hx))⟩

namespace Prefix

/-- Prefix initialization uses one loop and one index comparison. -/
theorem initGen_fitsDepth (base cap d h : ℕ) (hd : 5 ≤ d) (hh : 2 ≤ h) : (initGen base cap).FitsDepth d h := by
  dsimp only [initGen, Stmt.FitsDepth]
  refine ⟨by omega,by simp [depth],by omega,by simp [depth]; omega,?_,?_⟩ <;>
    apply Term.guard_fitsDepth <;> simp [flagTerm,Term.FitsAddr,depth] <;> omega

/-- The per-row generator adds only a constant to the caller's symbolic address
depth, even when the row index comes from an enclosing box-copy loop. -/
theorem stepGen_fitsDepth (base cap : ℕ) (i : NatExpr) (m : Term) {d h : ℕ}
    (hi : depth i + 5 ≤ d) (hm : m.FitsAddr d) (hh : 2 ≤ h) : (stepGen base cap i m).FitsDepth d h := by
  dsimp only [stepGen, Stmt.FitsDepth]
  refine ⟨by omega,by simp [depth],by omega,by simp [depth]; omega,?_,?_⟩ <;>
    apply Term.guard_fitsDepth <;> simp [rowTest,Term.FitsAddr,flagTerm,depth,hm] <;> omega

/-- Three levels of lexical control suffice for a complete prefix table. -/
theorem generator_fitsDepth (base copies cap : ℕ) (m : NatExpr → Term) {d h : ℕ}
    (hd : 5 ≤ d) (hm : (m (.index 0)).FitsAddr d) (hh : 3 ≤ h) :
    (generator base copies cap m).FitsDepth d h :=
  ⟨initGen_fitsDepth _ _ _ _ hd (by omega),by omega,by simp [depth],
    stepGen_fitsDepth _ _ _ _ (by simpa [depth] using hd) hm (by omega)⟩

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellBitFeasible

/-! # Reading an indexed bit from a binary word in polynomial time

The index itself is binary. The bounded scan runs at most once per digit of the word,
including when the numerical index lies far beyond the end.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open RationalHitting RationalHitting.StackLanguage Function

private def tailProcedure : Procedure BitWord.val BitWord.val (fun w => ⟨w.val.tail⟩) where
  Registers := Unit
  finite := inferInstance
  decEq := inferInstance
  input := ()
  output := ()
  program := .drop ()
  bound := TimeBound.variable
  correct w := by
    refine ⟨1, by simp, ?_⟩
    simpa [single] using Eval.drop () (single () w.val)
  size w := by simp; omega

private def headProcedure : Procedure BitWord.val boolCode (fun w => w.val.headD false) where
  Registers := Unit
  finite := inferInstance
  decEq := inferInstance
  input := ()
  output := ()
  program := .branch () (.push () false) (.seq (clear ()) (.push () false))
    (.seq (clear ()) (.push () true))
  bound := 2*TimeBound.variable + 4
  correct w := by
    rcases w with ⟨_ | ⟨b,l⟩⟩
    · refine ⟨2, by simp, ?_⟩
      have h : Eval (.push () false) (single () []) (single () [false]) 1 := by
        simpa [single] using Eval.push () false (single () [])
      exact Eval.branchNone (by simp) h
    · have h := Eval.seq (eval_clear_single () (b::l)) (Eval.push () b (fun _ : Unit => []))
      have e : Eval (.seq (clear ()) (.push () b)) (single () (b::l)) (single () [b])
          (2*(b::l).length + 3) := by convert h using 1 <;> simp [single]; omega
      refine ⟨1 + (2*(b::l).length + 3), by simp; omega, ?_⟩
      cases b
      · exact Eval.branchFalse (ls := l) (by simp) e
      · exact Eval.branchTrue (ls := l) (by simp) e
  size w := by simp

private abbrev BitState := BitWord × ℕ

private def step (s : BitState) : BitState :=
  if s.2 = 0 then s else (⟨s.1.val.tail⟩,s.2-1)

open Address
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0107 (nat_sub)

private theorem step_poly : Poly step := by
  have hp : Poly (fun s : BitState => s.2-1) := nat_sub.comp (show Poly (fun s : BitState => (s.2,1)) by fun_prop)
  have ht : Poly (fun s : BitState => BitWord.mk s.1.val.tail) :=
    (show Poly (fun w : BitWord => BitWord.mk w.val.tail) from ⟨tailProcedure⟩).comp Poly.fst
  exact (Poly.cond (Poly.natZero.comp Poly.snd) Poly.id (ht.pair hp)).of_eq (by simp [step])

private theorem step_size (s : BitState) : (Coding.code (step s)).length ≤ (Coding.code s).length := by
  by_cases h : s.2 = 0
  · simp [step, h]
  · change (pairCode BitWord.val Nat.bits (step s)).length ≤ (pairCode BitWord.val Nat.bits s).length
    simp only [step, h, ↓reduceIte]
    simp only [pairCode_length, Nat.size_eq_bits_len, List.length_tail]
    have := Nat.size_le_size (Nat.sub_le s.2 1)
    omega

private theorem iterate_size (s : BitState) (k : ℕ) :
    (Coding.code (step^[k] s)).length ≤ (Coding.code s).length := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [iterate_succ_apply']; exact (step_size _).trans ih

private theorem scan_correct (l : List Bool) (i : ℕ) :
    ((step^[l.length] (⟨l⟩,i)).1.val.headD false) = l.getD i false := by
  induction l generalizing i with
  | nil => simp
  | cons b l ih =>
    cases i with
    | zero =>
      have fixed : step (⟨b::l⟩,0) = (⟨b::l⟩,0) := rfl
      rw [iterate_fixed fixed]; rfl
    | succ i =>
      rw [List.length_cons, iterate_succ_apply]
      exact ih i

/-- A concrete binary stack procedure for arbitrary bit positions. Its clock is polynomial
in the binary input length even when the requested bit is beyond the word. -/
theorem testBit_poly : Poly (fun a : ℕ × ℕ => a.1.testBit a.2) := by
  have hi := step_poly.iterate TimeBound.variable (by
    intro n s i _
    have h := iterate_size s i
    simp only [TimeBound.eval_variable, pairCode_length]
    omega)
  have hw : Poly (fun n : ℕ => BitWord.mk n.bits) :=
    (Feasible.id Nat.bits).recode _ _ _ id (by intro n; rfl) (by intro n; rfl)
  have hs : Poly (fun a : ℕ × ℕ => (Unary.mk a.1.bits.length, (BitWord.mk a.1.bits,a.2))) :=
    (Poly.natBitLength.comp Poly.fst).pair ((hw.comp Poly.fst).pair Poly.snd)
  have hh : Poly (fun w : BitWord => w.val.headD false) := ⟨headProcedure⟩
  apply (hh.comp (Poly.fst.comp (hi.comp hs))).of_eq
  intro a
  rw [scan_correct, Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]
  rfl

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end
