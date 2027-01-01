module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0036
public import OAI.Computability.VPVNP.StructuredStackClock
public import Mathlib.Tactic.DeriveFintype
public import OAI.Computability.BorderVNP.PlaneProof.S0039
public import OAI.Computability.BorderVNP.PlaneProof.S0028
public import OAI.Computability.BorderVNP.PlaneProof.S0040
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import OAI.Computability.BorderVNP.PlaneProof.S0029
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.MeasureTheory.Measure.Prod
public import OAI.Computability.BorderVNP.PlaneProof.S0004
public import OAI.Computability.BorderVNP.PlaneProof.S0015
public import OAI.Computability.VPVNP.VerifierMachineSplice
public import OAI.Computability.BorderVNP.PlaneProof.S0006
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Cast.Lemmas

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellBytecode

/-! # Elementary private instructions for the cell validator

The instruction stream and all intermediate Boolean values live on stacks. Offsets count
backwards from the most recently produced value. A read scans the stack and restores it.
One guess is one genuine binary branch, even if the bit is never used.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro

open VPVNP.RAMTape

/-- Instructions for Boolean tests and signed weights inside one cell. -/
inductive Op where
  | literal (bit : Bool)
  | guess
  | read (offset : ℕ)
  | nand
  | guard
  | sign
  deriving DecidableEq

/-- Prefix code for a single instruction. A read offset is unary in the private working copy. -/
def Op.bits : Op → List Bool
  | .literal b => [false, b]
  | .guess => [true, false]
  | .read k => [true, true, false] ++ List.replicate k true ++ [false]
  | .nand => [true, true, true, false]
  | .guard => [true, true, true, true, false]
  | .sign => [true, true, true, true, true]

/-- Three independent bit stacks used by the finite instruction interpreter. -/
inductive Port where
  | stream | values | scratch
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Accumulated guard and sign, retained across all instructions. -/
structure Flags where
  /-- All checks up to this point passed. -/
  ok : Bool
  /-- Parity of the selected negative factors. -/
  minus : Bool
  deriving DecidableEq, Fintype

/-- Finite control for prefix decoding, a temporary Boolean, and the two sweeps of a read. -/
inductive Phase where
  | fetch | literal | second | third | fourth | fifth
  | choose | emit (b : Bool) | seek | advance | save (b : Bool)
  | restore (b : Bool) | putBack (value bit : Bool) | pick | replace (b : Bool)
  | nandFirst | nandSecond (b : Bool) | guard | sign | stop | bad
  deriving DecidableEq, Fintype

/-- A complete instruction-boundary control label. -/
abbrev State := Flags × Phase

private def decode (f : Flags) (lo hi : Phase) : Option Bool → State
  | none => (f, .bad)
  | some false => (f, lo)
  | some true => (f, hi)

/-- Fixed signed stack machine. Unused suffixes of a truncated instruction reject. -/
def code : StackCode Port State
  | (f, .fetch) => .pop .stream fun v => v.elim (f,.stop) (fun b => (f, if b then .second else .literal))
  | (f, .literal) => .pop .stream fun v => v.elim (f,.bad) (fun b => (f,.emit b))
  | (f, .second) => .pop .stream (decode f .choose .third)
  | (f, .third) => .pop .stream (decode f .seek .fourth)
  | (f, .fourth) => .pop .stream (decode f .nandFirst .fifth)
  | (f, .fifth) => .pop .stream (decode f .guard .sign)
  | (f, .choose) => .choose (f,.emit false) (f,.emit true)
  | (f, .emit b) => .push .values b (f,.fetch)
  | (f, .seek) => .pop .stream (decode f .pick .advance)
  | (f, .advance) => .pop .values fun v => v.elim (f,.seek) (fun b => (f,.save b))
  | (f, .save b) => .push .scratch b (f,.seek)
  | (f, .pick) => .pop .values fun v => v.elim (f,.restore false) (fun b => (f,.replace b))
  | (f, .replace b) => .push .values b (f,.restore b)
  | (f, .restore b) => .pop .scratch fun v => v.elim (f,.emit b) (fun x => (f,.putBack b x))
  | (f, .putBack b x) => .push .values x (f,.restore b)
  | (f, .nandFirst) => .pop .values fun v => (f, .nandSecond (v.getD false))
  | (f, .nandSecond b) => .pop .values fun v => (f, .emit (!(b && v.getD false)))
  | (f, .guard) => .pop .values fun v => (⟨f.ok && v.getD false, f.minus⟩,.fetch)
  | (f, .sign) => .pop .values fun v => (⟨f.ok, f.minus ^^ v.getD false⟩,.fetch)
  | (f, .stop) => .halt f.ok
  | (_, .bad) => .halt false

/-- Only a successful terminal contributes its accumulated sign. -/
def negative : State → Bool := fun q => q.1.minus

/-- Input stream, persistent Boolean values and scan scratch. -/
def bank (stream values scratch : List Bool) : Stacks Port
  | .stream => stream
  | .values => values
  | .scratch => scratch

@[simp] private theorem setStream (s v a s' : List Bool) :
    Function.update (bank s v a) .stream s' = bank s' v a := by funext i; cases i <;> simp [bank]

@[simp] private theorem setValues (s v a v' : List Bool) :
    Function.update (bank s v a) .values v' = bank s v' a := by funext i; cases i <;> simp [bank]

@[simp] private theorem setScratch (s v a a' : List Bool) :
    Function.update (bank s v a) .scratch a' = bank s v a' := by funext i; cases i <;> simp [bank]

local macro "machine_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil,
    Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode,
    Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])

private theorem seek_run (f : Flags) (s a : List Bool) (k : ℕ) (v : List Bool) :
    ∃ t ≤ 3*k+1, StackRuns code t (f,.seek) (bank (List.replicate k true ++ false :: s) v a)
      (f,.pick) (bank s (v.drop k) ((v.take k).reverse ++ a)) := by
  induction k generalizing v a with
  | zero =>
    refine ⟨1, by omega, ?_⟩
    simp only [List.replicate_zero, List.nil_append, List.drop_zero, List.take_zero, List.reverse_nil]
    machine_step
    exact .nil ..
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    cases v with
    | nil =>
      obtain ⟨t, ht, h⟩ := ih a []
      refine ⟨t+1+1, by omega, ?_⟩
      machine_step
      machine_step
      simpa using h
    | cons x v =>
      obtain ⟨t, ht, h⟩ := ih (x::a) v
      refine ⟨t+1+1+1, by omega, ?_⟩
      machine_step
      machine_step
      machine_step
      simpa using h

private theorem restore_run (f : Flags) (s : List Bool) (b : Bool) (a v : List Bool) :
    StackRuns code (2*a.length+1) (f,.restore b) (bank s v a)
      (f,.emit b) (bank s (a.reverse ++ v) []) := by
  induction a generalizing v with
  | nil =>
    simp only [List.length_nil, mul_zero, zero_add, List.reverse_nil, List.nil_append]
    machine_step
    exact .nil ..
  | cons x a ih =>
    rw [List.length_cons, Nat.mul_succ, show 2*a.length+2+1=(2*a.length+1)+1+1 by omega]
    machine_step
    machine_step
    simpa using ih (x::v)

private theorem pick_run (f : Flags) (s a v : List Bool) :
    ∃ t ≤ 2, StackRuns code t (f,.pick) (bank s v a) (f,.restore (v.head?.getD false)) (bank s v a) := by
  cases v with
  | nil => refine ⟨1, by decide, ?_⟩; machine_step; exact .nil ..
  | cons b v => refine ⟨2, by decide, ?_⟩; machine_step; machine_step; exact .nil ..

/-- A read copies the selected bit and leaves all earlier bits at their original addresses
under the new top. Out-of-range reads copy a zero. -/
theorem read_run (f : Flags) (s v : List Bool) (k : ℕ) :
    ∃ t ≤ 5*k+8, StackRuns code t (f,.fetch) (bank ((Op.read k).bits ++ s) v [])
      (f,.fetch) (bank s (((v.drop k).head?.getD false) :: v) []) := by
  obtain ⟨t, ht, h⟩ := seek_run f s [] k v
  rw [List.append_nil] at h
  obtain ⟨u, hu, hp⟩ := pick_run f s (v.take k).reverse (v.drop k)
  have r := restore_run f s ((v.drop k).head?.getD false) (v.take k).reverse (v.drop k)
  rw [List.length_reverse, List.reverse_reverse, List.take_append_drop] at r
  have emit : StackRuns code 1 (f,.emit ((v.drop k).head?.getD false)) (bank s v [])
      (f,.fetch) (bank s (((v.drop k).head?.getD false) :: v) []) := by machine_step; exact .nil ..
  have all := (((h.trans hp).trans r).trans emit)
  have hk : (v.take k).length ≤ k := by simp
  refine ⟨t+u+(2*(v.take k).length+1)+1+1+1+1, ?_, ?_⟩
  · exact show t+u+(2*(v.take k).length+1)+1+1+1+1 ≤ 5*k+8 by omega
  simp [Op.bits]
  machine_step
  machine_step
  machine_step
  simpa using all


/-- Stack and flag effect of one private instruction with its choice bit supplied. -/
def Op.effect (f : Flags) (v : List Bool) (choice : Bool) : Op → Flags × List Bool
  | .literal b => (f, b :: v)
  | .guess => (f, choice :: v)
  | .read k => (f, (v.drop k).head?.getD false :: v)
  | .nand => (f, (!(v.head?.getD false && v.tail.head?.getD false)) :: v.tail.tail)
  | .guard => (⟨f.ok && v.head?.getD false, f.minus⟩, v.tail)
  | .sign => (⟨f.ok, f.minus ^^ v.head?.getD false⟩, v.tail)

/-- A uniform branch clock for one instruction at any initial stack contents. -/
def Op.ticks : Op → ℕ
  | .literal _ => 3
  | .guess => 4
  | .read k => 5*k+8
  | .nand => 7
  | .guard | .sign => 6

private theorem deterministic_run (o : Op) (ho : o ≠ .guess) (f : Flags) (s v : List Bool) :
    ∃ t ≤ o.ticks, StackRuns code t (f,.fetch) (bank (o.bits ++ s) v [])
      ((o.effect f v false).1,.fetch) (bank s (o.effect f v false).2 []) := by
  cases o with
  | guess => exact (ho rfl).elim
  | read k => exact read_run f s v k
  | literal b =>
    refine ⟨3, le_rfl, ?_⟩
    simp only [Op.bits, List.cons_append, List.nil_append, Op.effect]
    iterate 3 machine_step
    exact .nil ..
  | nand =>
    refine ⟨7, le_rfl, ?_⟩
    simp only [Op.bits, List.cons_append, List.nil_append, Op.effect]
    iterate 7 machine_step
    exact .nil ..
  | guard | sign =>
    refine ⟨6, le_rfl, ?_⟩
    simp only [Op.bits, List.cons_append, List.nil_append, Op.effect]
    iterate 6 machine_step
    exact .nil ..

private theorem guess_decode (f : Flags) (s v : List Bool) :
    StackRuns code 2 (f,.fetch) (bank (Op.guess.bits ++ s) v []) (f,.choose) (bank s v []) := by
  simp only [Op.bits, List.cons_append, List.nil_append]
  iterate 2 machine_step
  exact .nil ..

/-- Contiguous binary encoding of the whole working instruction stream. -/
def stream (program : List Op) : List Bool := program.flatMap Op.bits

/-- Worst-case branch clock, including the end-of-stream test and terminal instruction. -/
def budget (program : List Op) : ℕ := (program.map Op.ticks).sum + 2

/-- Signed private multiplicity, summing both children only at genuine fresh guesses. -/
def value : List Op → Flags → List Bool → ℤ
  | [], f, _ => TeamTape.haltWeight f.ok f.minus
  | .guess :: ops, f, v => value ops f (false :: v) + value ops f (true :: v)
  | o :: ops, f, v => let (f', v') := o.effect f v false; value ops f' v'

private theorem value_deterministic {o : Op} (h : o ≠ .guess) (ops : List Op)
    (f : Flags) (v : List Bool) :
    value (o :: ops) f v = value ops (o.effect f v false).1 (o.effect f v false).2 := by
  cases o <;> first | rfl | exact (h rfl).elim

/-- On every initial value stack every branch of the actual finite machine stops at this
clock and its signed sum is exactly the instruction-stream semantics. -/
theorem execute (ops : List Op) (f : Flags) (v : List Bool) (t : ℕ) (ht : budget ops ≤ t) :
    StopsWithin code t (f,.fetch) (bank (stream ops) v []) ∧
      TeamStack.paths code negative t (f,.fetch) (bank (stream ops) v []) = value ops f v := by
  induction ops generalizing f v t with
  | nil =>
    have h : 2 ≤ t := ht
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm 2 l]
    simp only [stream, List.flatMap_nil, StopsWithin, code, bank, TeamStack.paths,
      List.head?_nil, Option.elim_none, negative, value, true_and]
  | cons o ops ih =>
    have h : o.ticks + budget ops ≤ t := by simpa [budget, Nat.add_assoc] using ht
    change StopsWithin code t (f,.fetch) (bank (o.bits ++ stream ops) v []) ∧
      TeamStack.paths code negative t (f,.fetch) (bank (o.bits ++ stream ops) v []) = _
    by_cases hg : o = .guess
    · subst o
      change 4 + budget ops ≤ t at h
      obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ t by omega)
      have hb : budget ops ≤ l := by omega
      have hlo := ih f (false::v) l hb
      have hhi := ih f (true::v) l hb
      have hd := guess_decode f (stream ops) v
      rw [show t = (l+1+1)+2 by omega, hd.stopsWithin_iff, TeamGuard.runs_paths hd negative]
      simp only [StopsWithin, code, TeamStack.paths, setValues, bank, value]
      exact ⟨⟨hlo.1, hhi.1⟩, congrArg₂ (·+·) hlo.2 hhi.2⟩
    · obtain ⟨d, hd, run⟩ := deterministic_run o hg f (stream ops) v
      have he : t = t-d+d := by omega
      rw [he, run.stopsWithin_iff, TeamGuard.runs_paths run negative, value_deterministic hg]
      exact ih _ _ _ (by omega)

/-- The physical cost of decoding the bytecode is linear in the length of its private
working stream. The read offset is paid for on each use. -/
theorem budget_le (ops : List Op) : budget ops ≤ 5*(stream ops).length+2 := by
  induction ops with
  | nil => simp [budget, stream]
  | cons o ops ih =>
    have h : o.ticks ≤ 5*o.bits.length := by
      cases o <;> simp [Op.ticks, Op.bits]
      omega
    change (o.ticks + (ops.map Op.ticks).sum) + 2 ≤ 5*(o.bits ++ stream ops).length+2
    rw [List.length_append, Nat.mul_add]
    unfold budget at ih
    omega

end CellMacro

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchVertexCodes

/-! # Short names for vertices and their truth-table rows in Lemma 2.3 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open ParseBatch ParseBatchCounts

/-- The volume bound of Lemma 2.3 permits a site and its at most three bits of
input to be addressed with only a fixed constant plus four logarithms. -/
theorem entry_address_capacity (m r : ℕ) :
    8 * (180000000 * (m*r) * (Nat.clog 2 (2*m*r)+3)^3) ≤
      2 ^ (38 + 4 * Nat.clog 2 (2*m*r)) := by
  let l := Nat.clog 2 (2*m*r)
  have hmr : m*r ≤ 2^l := (show m*r ≤ 2*m*r by nlinarith).trans (Nat.le_pow_clog (by decide) _)
  have hl : l + 3 ≤ 4 * 2^l := by have := l.lt_two_pow_self; have := Nat.two_pow_pos l; omega
  calc
    _ ≤ 8 * (180000000 * (2^l) * (4 * 2^l)^3) := by gcongr
    _ = (8*180000000*64) * (2^l)^4 := by ring
    _ ≤ (2^38) * (2^l)^4 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by rw [pow_add, Nat.mul_comm 4 _, pow_mul]

/-- A truth-table row is a site with one Boolean value for each of its incident
endpoints. This includes external pins in the count. -/
abbrev Entry {X W T : Type} [Fintype X] [Fintype W] [Fintype T] (L : Layout X W T) :=
  Σ v : L.Site, {e : L.Endpoint // L.incident e = v} → Bool

open scoped Classical in
/-- A physical table entry has an injective binary identifier of logarithmic
length, including the arguments at the site, in every batch network satisfying
the proved volume and degree bounds. -/
theorem entry_encoding {X W T : Type} [Fintype X] [Fintype W] [Fintype T] (L : Layout X W T)
    (m r : ℕ) (hvol : Fintype.card L.Site ≤ 180000000*(m*r)*(Nat.clog 2 (2*m*r)+3)^3)
    (hdeg : ∀ v : L.Site, (Finset.univ.filter fun e : L.Endpoint => L.incident e = v).card ≤ 3) :
    Nonempty (Entry L ↪ (Fin (38 + 4*Nat.clog 2 (2*m*r)) → Bool)) := by
  classical
  let (v : L.Site) : Fintype {e : L.Endpoint // L.incident e = v} := Fintype.ofFinite _
  have hentry : Fintype.card (Entry L) ≤ 8 * Fintype.card L.Site := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _v : L.Site, 8 := by
        apply Finset.sum_le_sum
        intro v _
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype]
        exact (Nat.pow_le_pow_right (by decide : 0 < 2) (hdeg v)).trans_eq (by decide)
      _ = 8 * Fintype.card L.Site := by simp [Nat.mul_comm]
  have bound := hentry.trans ((Nat.mul_le_mul_left _ hvol).trans (entry_address_capacity m r))
  exact ⟨(Fintype.equivFin (Entry L)).toEmbedding.trans
    ((Fin.castLEEmb bound).trans (numberWords _).symm.toEmbedding)⟩

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverFrameBins

/-!
# One rational distribution for all the frame bins

At every sufficiently large Cesàro length the finite rational distribution
on words approximates the Haar masses of every set in a prescribed finite
family of Borel continuity sets, uniformly in the starting frame. The upper
estimate uses a continuous thickening of the closure. The same estimate for
the complement gives the lower estimate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open BoundedContinuousFunction Finset Filter MeasureTheory Set
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]

/-- Expectation over the actual finite rational word distribution. -/
noncomputable def wordMean (n : ℕ) (x : G) (f : Cosets Γ → ℝ) : ℝ :=
  ∑ s : Samples (Cosets (intersection Γ z)) n, (weight _ n s : ℝ) *
    f (coset Γ (motion (step Γ z) s.1 s.2 * x))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem wordMean_mono {f h : Cosets Γ → ℝ} (le : f ≤ h) (n : ℕ) (x : G) :
    wordMean Γ z n x f ≤ wordMean Γ z n x h := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  apply sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left (le _) (Rat.cast_nonneg.mpr (weight_pos _ s).le)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem wordMean_compl (n : ℕ) (x : G) (B : Set (Cosets Γ)) :
    wordMean Γ z n x (Bᶜ.indicator (fun _ => 1)) + wordMean Γ z n x (B.indicator (fun _ => 1)) = 1 := by
  classical
  have hind (y : Cosets Γ) :
      Bᶜ.indicator (fun _ => (1 : ℝ)) y + B.indicator (fun _ => (1 : ℝ)) y = 1 := by
    by_cases h : y ∈ B <;> simp [Set.indicator, h]
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  simp only [wordMean, ← sum_add_distrib, ← mul_add, hind, mul_one]
  exact_mod_cast sum_weight (I := Cosets (intersection Γ z)) n

variable [CompactSpace (Cosets Γ)]

/-- The bounded-function average and the finite rational word expectation agree at every frame. -/
theorem mean_eq_wordMean (f : Cosets Γ →ᵇ ℝ) (n : ℕ) (x : G) :
    CoverFrameMixing.mean (operator Γ z) f n (coset Γ x) = wordMean Γ z n x f := by
  have it (i : ℕ) : (fun y => (operator Γ z)^[i] f y) = (average Γ z)^[i] f := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (average Γ z)]
      exact congrArg (average Γ z) ih
  rw [wordMean, ← cesaro_words]
  simp only [CoverFrameMixing.mean, BoundedContinuousFunction.smul_apply, smul_eq_mul,
    BoundedContinuousFunction.sum_apply, sum_fin_eq_sum_range]
  congr 1
  apply sum_congr rfl
  intro j hj
  simpa only [dite_eq_left (mem_range.mp hj)] using congrFun (it j) (coset Γ x)

variable [MeasurableSpace (Cosets Γ)] [OpensMeasurableSpace (Cosets Γ)]
    (μ : Measure (Cosets Γ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

private theorem eventually_upper [TopologicalSpace.PseudoMetrizableSpace (Cosets Γ)]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ x, operator Γ z f x ∂μ) = ∫ x, f x ∂μ)
    (hdense : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G))
    (B : Set (Cosets Γ)) (hB : μ (frontier B) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : G, wordMean Γ z n x (B.indicator (fun _ => 1)) < μ.real B + ε := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (Cosets Γ)
  have hpos (j : ℕ) : 0 < (1:ℝ) / (j+1) := by positivity
  let f (j : ℕ) : Cosets Γ →ᵇ ℝ := mkOfCompact
    ⟨fun y => (thickenedIndicator (hpos j) (closure B) y : ℝ),
      NNReal.continuous_coe.comp (thickenedIndicator (hpos j) (closure B)).continuous⟩
  have hconv : Tendsto (fun j => ∫ y, f j y ∂μ) atTop (𝓝 (μ.real B)) := by
    have h := tendsto_integral_thickenedIndicator_of_isClosed μ (isClosed_closure (s:=B))
      hpos tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [Measure.real_def, measure_closure_of_null_frontier hB] at h
  obtain ⟨j,hj⟩ := (hconv.eventually_lt_const (by linarith : μ.real B < μ.real B + ε / 2)).exists
  have hdom : B.indicator (fun _ => (1:ℝ)) ≤ f j := by
    intro y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      exact NNReal.coe_le_coe.mpr (one_le_thickenedIndicator_apply _ (hpos j) (subset_closure hy))
    · rw [indicator_of_notMem hy]
      exact (thickenedIndicator (hpos j) (closure B) y).coe_nonneg
  have hnear := Metric.tendsto_nhds.mp (frame_means_tendsto Γ z μ hμ hdense (f j)) (ε/2) (by linarith)
  filter_upwards [hnear] with n hn x
  have h := lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist (coset Γ x)) hn
  change dist (CoverFrameMixing.mean (operator Γ z) (f j) n (coset Γ x)) (∫ y, f j y ∂μ) < ε/2 at h
  rw [mean_eq_wordMean, Real.dist_eq] at h
  linarith [(abs_lt.mp h).2, wordMean_mono Γ z hdom n x]

/-- Lemma 5.2's uniform bin estimate on a compact metrizable frame quotient.
The same finite rational sample distribution works for every starting frame and every listed bin. -/
theorem finite_frame_bins [TopologicalSpace.PseudoMetrizableSpace (Cosets Γ)]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ x, operator Γ z f x ∂μ) = ∫ x, f x ∂μ)
    (hdense : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G))
    {I : Type*} [Finite I] (B : I → Set (Cosets Γ)) (hB : ∀ i, MeasurableSet (B i))
    (hnull : ∀ i, μ (frontier (B i)) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (i : I) (x : G),
      |wordMean Γ z n x ((B i).indicator (fun _ => 1)) - μ.real (B i)| < ε := by
  rw [Filter.eventually_all]
  intro i
  have hlo := eventually_upper Γ z μ hμ hdense (B i) (hnull i) hε
  have hhi := eventually_upper Γ z μ hμ hdense (B i)ᶜ (by simpa [frontier_compl] using hnull i) hε
  filter_upwards [hlo,hhi] with n lo hi x
  have hv := hi x
  rw [measureReal_compl (hB i), probReal_univ] at hv
  exact abs_lt.mpr ⟨by linarith [wordMean_compl Γ z n x (B i)], by linarith [lo x]⟩

end Hecke

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochCrossingBins

/-!
# Canonical endpoint bins for the signed directions

For a compact window of the hyperbolic product and a prescribed multiset
of component speeds, the ideal position law and independent Haar-angle law
supply finite addresses with the properties used in (6.3): signed flips
permute addresses, preserve their probabilities, and preserve null-boundary
tests. Actual segment endpoints in a common bin are uniformly close for
both orientations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open MeasureTheory Set

variable {D : ℕ}

/-- The product of the ideal center law and the speed/angle law in one class. -/
noncomputable def configurationLaw (position : Measure (HyperbolicHost (Cube D)))
    (speed : Cube D → ℝ) := position.prod (idealDirectionLaw speed)

/-- Canonical bins on the actual hyperbolic configuration space, with each
`A_j` and the exact ideal probabilities exported together. -/
theorem canonical_crossing_bins {η : ℝ} (hη : 0 < η) :
    ∃ h > 0, ∀ s ∈ Ioc (0 : ℝ) h, ∀ (position : Measure (HyperbolicHost (Cube D))) [SFinite position]
      (speed : Cube D → ℝ) {K : Set (HyperbolicHost (Cube D))}, IsCompact K → ∃ (n : ℕ)
      (code : HyperbolicHost (Cube D) × Direction D ℂ → Fin n) (A : Fin D → Equiv.Perm (Fin n)),
      (∀ j c v, code (c, signedFlip j v) = A j (code (c,v))) ∧
      (∀ b, MeasurableSet (code ⁻¹' {b}) ∧ configurationLaw position speed (frontier (code ⁻¹' {b})) = 0) ∧
      (∀ j b, configurationLaw position speed (code ⁻¹' {A j b}) = configurationLaw position speed (code ⁻¹' {b})) ∧
      (∀ c ∈ K, ∀ v : Direction D ℂ, ‖v‖ = 1 → Function.Injective (fun j => A j (code (c,v)))) ∧
      ∀ c ∈ K, ∀ c' ∈ K, ∀ v v' : Direction D ℂ, ‖v‖ ≤ 1 → ‖v'‖ ≤ 1 →
        code (c,v) = code (c',v') → ∀ b : Bool,
          dist (shiftTo c (productLine (if b then v else -v) s))
            (shiftTo c' (productLine (if b then v' else -v') s)) ≤ η*s := by
  classical
  obtain ⟨h,hh,hhook⟩ := uniform_product_hooks (I := Cube D) (show 0 < η/3 by positivity)
  refine ⟨h,hh,?_⟩
  intro s hs position inst speed K hK
  let G := signedFactorGroup (Cube D)
  let H := HyperbolicHost (Cube D)
  let V := Direction D ℂ
  let μ := configurationLaw position speed
  let : Fintype G := Fintype.ofFinite _
  let : MulAction G H := {
    smul := fun _ c => c
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl }
  let : ContinuousConstSMul G H := ⟨fun _ => continuous_id⟩
  let : SFinite μ := by dsimp [μ, configurationLaw]; infer_instance
  let : SMulInvariantMeasure G (H × V) μ := {
    measure_preimage_smul := fun g {E} hE => by
      have hdir := measurePreserving_smul g (idealDirectionLaw speed)
      have h := (MeasurePreserving.id position).prod hdir
      exact h.measure_preimage hE.nullMeasurableSet }
  let S := K ×ˢ Metric.closedBall (0 : V) 1
  have hS : IsCompact S := hK.prod (isCompact_closedBall _ _)
  obtain ⟨bins,hnull,hfine,hend⟩ := exists_endpointBins (G := G) μ hS Prod.fst Prod.snd
    continuous_fst.continuousOn continuous_snd.continuousOn
    (fun x hx => by simpa [Metric.mem_closedBall] using hx.2) hη hs.1 (hhook s ⟨hs.1.le,hs.2⟩)
  let e := Fintype.equivFin bins.Address
  choose g hg using (exists_signedFactor_smul (D := D))
  let perm (j : Fin D) := e.symm.trans ((bins.perm (g j)).trans e)
  let code := e ∘ bins.code
  have hcode (a : bins.Address) : code ⁻¹' {e a} = bins.code ⁻¹' {a} := by
    ext x
    exact e.injective.eq_iff
  refine ⟨_,code,perm,?_,?_,?_,?_,?_⟩
  · intro j c v
    have he := bins.equivariant (g j) (c,v)
    change bins.code (c, g j • v) = _ at he
    rw [hg] at he
    simpa only [code, perm, Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply] using congrArg e he
  · intro b
    obtain ⟨a,rfl⟩ := e.surjective b
    rw [hcode]
    exact hnull a
  · intro j b
    obtain ⟨a,rfl⟩ := e.surjective b
    simp only [perm, Equiv.trans_apply, Equiv.symm_apply_apply, hcode]
    exact bins.ideal_mass μ (g j) a
  · intro c hc v hu j k hjk
    by_contra hj
    let vj := signedFlip j v
    let vk := signedFlip k v
    have hjn : ‖vj‖ = 1 := (signedFlip_orthonormal v hu).1 j
    have hkn : ‖vk‖ = 1 := (signedFlip_orthonormal v hu).1 k
    have he : bins.code (c,vj) = bins.code (c,vk) := by
      have e1 := bins.equivariant (g j) (c,v)
      have e2 := bins.equivariant (g k) (c,v)
      change bins.code (c,g j • v) = _ at e1
      change bins.code (c,g k • v) = _ at e2
      rw [hg] at e1 e2
      have e3 := e.injective (by simpa only [perm, code, Equiv.trans_apply, Function.comp_apply,
        Equiv.symm_apply_apply] using hjk)
      exact e1.trans (e3.trans e2.symm)
    have hdist := hfine (c,vj) ⟨hc,by simpa [Metric.mem_closedBall] using hjn.le⟩ (c,vk) he
    rw [dist_prod_same_left, dist_eq_norm] at hdist
    have hs : ‖vj - vk‖^2 = 2 := by
      rw [norm_sub_sq_real, hjn, hkn, signedFlip_orthogonal hj]
      norm_num
    nlinarith only [hs, hdist, norm_nonneg (vj-vk)]
  · intro c hc c' hc' v v' hv hv' he b
    apply hend (c,v) ⟨hc,by simpa [Metric.mem_closedBall] using hv⟩
      (c',v') ⟨hc',by simpa [Metric.mem_closedBall] using hv'⟩ (e.injective he) b

end Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedWordCircuit

/-! # Shared Boolean circuits for public width calculations

Widths and interval offsets in §§6–7 are binary words. This compiler supplies the local
arithmetic of the sparse descriptor pass. Each occurrence of an operation contributes a
quadratic number of Boolean gates in the word length and reads its inputs by gate references.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Word

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Width operations used to delimit the selected prefix and retain both unused pieces. -/
inductive Op where
  | add | sub | minimum | maximum
  deriving DecidableEq

/-- Numerical semantics; subtraction saturates at zero. -/
def Op.apply : Op → ℕ → ℕ → ℕ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .minimum => min
  | .maximum => max

private def formula (w : ℕ) (op : Op) (j : Fin w) : Expr (Fin w ⊕ Fin w) :=
  let a := fun i => StatementCircuit.Expr.input (.inl i)
  let b := fun i => StatementCircuit.Expr.input (.inr i)
  match op with
  | .add => addWord a b j
  | .sub => mux (leExpr Sum.inr Sum.inl) (subWord a b j) (.const false)
  | .minimum => mux (leExpr Sum.inl Sum.inr) (a j) (b j)
  | .maximum => mux (leExpr Sum.inl Sum.inr) (b j) (a j)

private theorem zero_value (w : ℕ) : value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa only [value, Bool.toNat_false, zero_mul, zero_add] using ih

private theorem eval_formula (w : ℕ) (op : Op) (x : Fin w ⊕ Fin w → Bool)
    (fits : op.apply (value (x ∘ Sum.inl)) (value (x ∘ Sum.inr)) < 2^w) :
    value (fun j => (formula w op j).eval x) =
      op.apply (value (x ∘ Sum.inl)) (value (x ∘ Sum.inr)) := by
  let a : Fin w → Expr (Fin w ⊕ Fin w) := fun i => .input (.inl i)
  let b : Fin w → Expr (Fin w ⊕ Fin w) := fun i => .input (.inr i)
  cases op with
  | add => exact addWord_value x a b fits
  | sub =>
    by_cases h : value (x ∘ Sum.inr) ≤ value (x ∘ Sum.inl)
    · simp only [Op.apply, formula, mux_eval, leExpr_eval, h, decide_true, ite_true]
      exact subWord_value x a b h
    · simp only [formula, mux_eval, leExpr_eval, h, decide_false, Bool.false_eq_true, ite_false,
        StatementCircuit.Expr.eval, zero_value, Op.apply, Nat.sub_eq_zero_of_le (le_of_not_ge h)]
  | minimum =>
    by_cases h : value (x ∘ Sum.inl) ≤ value (x ∘ Sum.inr)
    · simp only [formula, mux_eval, leExpr_eval, h, decide_true, ite_true, StatementCircuit.Expr.eval,
        Op.apply, min_eq_left h]; rfl
    · simp only [formula, mux_eval, leExpr_eval, h, decide_false, Bool.false_eq_true, ite_false,
        StatementCircuit.Expr.eval, Op.apply, min_eq_right (le_of_not_ge h)]; rfl
  | maximum =>
    by_cases h : value (x ∘ Sum.inl) ≤ value (x ∘ Sum.inr)
    · simp only [formula, mux_eval, leExpr_eval, h, decide_true, ite_true, StatementCircuit.Expr.eval,
        Op.apply, max_eq_right h]; rfl
    · simp only [formula, mux_eval, leExpr_eval, h, decide_false, Bool.false_eq_true, ite_false,
        StatementCircuit.Expr.eval, Op.apply, max_eq_left (le_of_not_ge h)]; rfl

private theorem formula_size (w : ℕ) (op : Op) (j : Fin w) :
    (formula w op j).size ≤ 100 * (w + 1) := by
  let a : Fin w → Expr (Fin w ⊕ Fin w) := fun i => .input (.inl i)
  let b : Fin w → Expr (Fin w ⊕ Fin w) := fun i => .input (.inr i)
  have ha (i : Fin w) : (a i).size ≤ 1 := le_rfl
  have hb (i : Fin w) : (b i).size ≤ 1 := le_rfl
  have hsum := sumWord_size_le false a b 1 ha hb j
  have hsub := subWord_size_le a b 1 ha hb j
  cases op <;> simp only [formula, addWord, mux, StatementCircuit.Expr.size, leExpr_size] <;>
    dsimp [a,b] at hsum hsub <;> omega

/-- A straight-line formula on binary descriptor fields. -/
inductive WidthExpr (I : Type*) where
  | field (i : I)
  | const (n : ℕ)
  | binary (op : Op) (a b : WidthExpr I)

namespace WidthExpr

variable {I : Type*}

/-- Unbounded natural-number value of a descriptor expression. -/
def eval (x : I → ℕ) : WidthExpr I → ℕ
  | .field i => x i
  | .const n => n
  | .binary op a b => op.apply (a.eval x) (b.eval x)

/-- Every intermediate result fits the installed binary word width. -/
def Fits (w : ℕ) (x : I → ℕ) : WidthExpr I → Prop
  | .field i => x i < 2^w
  | .const n => n < 2^w
  | .binary op a b => a.Fits w x ∧ b.Fits w x ∧ op.apply (a.eval x) (b.eval x) < 2^w

/-- Number of nodes of the descriptor expression. -/
def nodes : WidthExpr I → ℕ
  | .field _ | .const _ => 1
  | .binary _ a b => a.nodes + b.nodes + 1

variable [Fintype I]

/-- Actual AND/OR/NOT gate fragment exposing the word at its output pins. -/
noncomputable def frame (w : ℕ) : WidthExpr I → Frame (I × Fin w) (Fin w)
  | .field i => Frame.initial (fun j => (i,j))
  | .const n => (Frame.initial (id : I × Fin w → _)).step (fun j =>
      .const ((ParseBatchCounts.numberWords w).symm ⟨n % 2^w, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ j))
  | .binary op a b => (Crossing.parallelFrame (frame w a) (frame w b)).step (formula w op)

/-- The evaluator implements natural-number arithmetic on every well-sized record. -/
theorem frame_value (w : ℕ) (e : WidthExpr I) (x : I × Fin w → Bool)
    (h : e.Fits w (fun i => value (fun j => x (i,j)))) :
    value (fun j => (e.frame w).eval x j) = e.eval (fun i => value (fun j => x (i,j))) := by
  induction e with
  | field i => simp [frame, eval]
  | const n =>
    change n < 2^w at h
    simp only [frame, Frame.step_eval, StatementCircuit.Expr.eval, eval]
    exact (ParseBatchCounts.value_encode (w := w) ⟨n % 2^w, Nat.mod_lt _ (Nat.two_pow_pos _)⟩).trans (Nat.mod_eq_of_lt h)
  | binary op a b ia ib =>
    obtain ⟨ha,hb,hop⟩ := h
    let z := (Crossing.parallelFrame (frame w a) (frame w b)).eval x
    have hleft : value (z ∘ Sum.inl) = a.eval (fun i => value (fun j => x (i,j))) := by
      simpa [z,Function.comp_def] using ia ha
    have hright : value (z ∘ Sum.inr) = b.eval (fun i => value (fun j => x (i,j))) := by
      simpa [z,Function.comp_def] using ib hb
    have hbound : op.apply (value (z ∘ Sum.inl)) (value (z ∘ Sum.inr)) < 2^w := by
      rwa [hleft,hright]
    simpa only [frame, Frame.step_eval, eval, ← hleft, ← hright] using eval_formula w op z hbound

/-- The size depends on the number of static arithmetic operations and word bits, regardless
of the widths that the public records represent. -/
theorem frame_size (w : ℕ) (e : WidthExpr I) :
    (e.frame w).size ≤ e.nodes * (100 * (w+1)^2) := by
  induction e with
  | field i => simp [frame]
  | const n =>
    have h := Frame.step_size_le (Frame.initial (id : I × Fin w → _))
      (fun j => StatementCircuit.Expr.const ((ParseBatchCounts.numberWords w).symm ⟨n%2^w, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ j))
      1 (fun _ => le_rfl)
    simp only [Frame.initial_size, Fintype.card_fin, zero_add, mul_one] at h
    exact h.trans (by simp [nodes]; nlinarith)
  | binary op a b ia ib =>
    have h := Frame.step_size_le (Crossing.parallelFrame (frame w a) (frame w b)) (formula w op)
      (100*(w+1)) (formula_size w op)
    simp only [Crossing.parallelFrame_size, Fintype.card_fin] at h
    change ((Crossing.parallelFrame (a.frame w) (b.frame w)).step (formula w op)).size ≤ _
    apply h.trans
    simp only [nodes, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add ia ib) (by nlinarith)

end WidthExpr
end Packing.Word

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDeckEnergy

/-! # The true score increment controls the next pack's contribution to (6.2)

The candidate selector and the deck refinement together give an increment no
larger than the full one-pack expectation. Averaging the cross term cancels it
against the actual pack mean, even though all cable bits of the pack move
together. The squared norm of the mean is then subtracted from the raw budget.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckEnergy

open CoverDeck PackedDeckCandidate Finset

variable {B G J : Type*} [Fintype B] [Fintype G] [Group G] [Fintype J]

/-- Squared norm on the tile and relative-bin arrays, in exact rational arithmetic. -/
def energy (f : B → G → ℚ) : ℚ := ∑ b, ∑ g, (f b g)^2

/-- Squared norm of the current centered counts in the physical bank. -/
def bankEnergy (A : B → G → ℕ) (base : B → ℚ) := energy (fun b g => (A b g : ℚ) - base b)

/-- One pack's raw second-moment budget, using only the finite candidates. Deck translation
preserves each candidate's raw squared norm. -/
def rawBudget (prob : J → ℚ) (C : J → B → G → ℕ) : ℚ :=
  ∑ j, prob j * energy (fun b g => (C j b g : ℚ))

private def sampleWeight (prob : J → ℚ) (s : J × G) : ℚ := prob s.1 / Fintype.card G

private theorem mass (prob : J → ℚ) (hp : ∑ j, prob j = 1) : ∑ s : J × G, sampleWeight prob s = 1 := by
  have hn : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simpa [sampleWeight, Fintype.sum_prod_type, nsmul_eq_mul, mul_div_cancel₀ _ hn, hn] using hp

omit [Fintype B] in
private theorem firstMoment (prob : J → ℚ) (C : J → B → G → ℕ) (b : B) (x : G) :
    (∑ s : J × G, sampleWeight prob s * C s.1 b (s.2*x)) = PackedDeckMean.mean prob C b 1 := by
  rw [PackedDeckMean.mean_eq prob C b 1, ← PackedDeckMean.mean_eq prob C b x]
  simp only [sampleWeight, Fintype.sum_prod_type, ← Finset.mul_sum, div_eq_mul_inv, PackedDeckMean.mean]
  apply sum_congr rfl
  intro j _
  ring

private theorem scalarVariance {S : Type*} [Fintype S] (p f : S → ℚ) (μ z : ℚ)
    (hp : ∑ s, p s = 1) (hf : ∑ s, p s*f s = μ) :
    (∑ s, p s*((f s-μ)^2 + 2*z*(f s-μ))) = (∑ s, p s*(f s)^2) - μ^2 := by
  have ht (s : S) : p s*((f s-μ)^2+2*z*(f s-μ)) =
      p s*(f s)^2 + (p s*f s)*(2*z-2*μ) + p s*(μ^2-2*z*μ) := by ring
  simp only [ht, sum_add_distrib, ← sum_mul, hf, hp, one_mul]
  ring

private theorem translate_energy (C : B → G → ℕ) (h : G) :
    energy (fun b g => (C b (h*g) : ℚ)) = energy (fun b g => (C b g : ℚ)) := by
  unfold energy
  apply sum_congr rfl
  intro b _
  exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => (C b g : ℚ)^2)

/-- The expected rational increment is the raw budget minus exactly the squared pack mean.
In particular, prior centered counts make no contribution to this expectation. -/
theorem average_increment (prob : J → ℚ) (hp : ∑ j, prob j = 1) (A : B → G → ℕ)
    (C : J → B → G → ℕ) (base : B → ℚ) :
    let μ := fun b => PackedDeckMean.mean prob C b 1
    (∑ j, prob j * uniformScore A (C j) base μ) = rawBudget prob C - energy (fun (b : B) (_ : G) => μ b) := by
  intro μ
  let p := sampleWeight (G := G) prob
  let f (s : J × G) (b : B) (x : G) : ℚ := C s.1 b (s.2*x)
  let z (b : B) (x : G) : ℚ := (A b x : ℚ) - base b
  have average (g : J × G → ℚ) :
      (∑ j, prob j*((∑ h, g (j,h)) / Fintype.card G)) = ∑ s, p s*g s := by
    simp only [Fintype.sum_prod_type, p, sampleWeight, ← mul_sum, div_eq_mul_inv]
    apply sum_congr rfl
    intro j _
    ring
  let inc (s : J × G) := increment z (fun b g => (C s.1 b g : ℚ)) μ s.2
  change (∑ j, prob j*((∑ h, inc (j,h)) / Fintype.card G)) = _
  rw [average inc]
  change (∑ s, p s * ∑ b, ∑ x, ((f s b x-μ b)^2+2*z b x*(f s b x-μ b))) = _
  have cent (b : B) (x : G) := scalarVariance p (fun s => f s b x) (μ b) (z b x)
    (mass prob hp) (firstMoment prob C b x)
  calc
    _ = ∑ b, ∑ x, ∑ s, p s*((f s b x-μ b)^2 + 2*z b x*(f s b x-μ b)) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ b, ∑ x, ((∑ s, p s*(f s b x)^2) - μ b^2) := by simp only [cent]
    _ = (∑ s, p s*energy (f s)) - energy (fun (b : B) (_ : G) => μ b) := by
      simp only [energy, sum_sub_distrib, mul_sum]
      congr 1
      rw [sum_comm (f := fun s : J × G => fun b : B => ∑ x : G, p s * f s b x ^ 2)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp only [f, translate_energy, Fintype.sum_prod_type, p, sampleWeight, sum_const, card_univ,
        nsmul_eq_mul, rawBudget]
      have hn : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      congr 1
      apply sum_congr rfl
      intro j _
      field_simp

/-- Applying a selected candidate and translation to the physical count bank changes its squared
deviation by the exact score increment. -/
theorem bank_step (A C : B → G → ℕ) (base μ : B → ℚ) (h : G) :
    bankEnergy (fun b x => A b x + C b (h*x)) (fun b => base b+μ b) =
      bankEnergy A base + increment (fun b g => (A b g : ℚ)-base b) (fun b g => (C b g : ℚ)) μ h := by
  simp only [bankEnergy, energy, increment, Nat.cast_add, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  exact sum_congr rfl fun _ _ => by ring

/-- The actual motion chosen by the finite-list and digit circuits spends at most this pack's
raw energy budget. The hypothesis is their verified one-pack score comparison. -/
theorem bank_step_le (prob : J → ℚ) (hp : ∑ j, prob j = 1) (A : B → G → ℕ)
    (C : J → B → G → ℕ) (base : B → ℚ) (j : J) (h : G)
    (picked : increment (fun b g => (A b g : ℚ)-base b) (fun b g => (C j b g : ℚ))
        (fun b => PackedDeckMean.mean prob C b 1) h ≤
      ∑ u, prob u * uniformScore A (C u) base (fun b => PackedDeckMean.mean prob C b 1)) :
    bankEnergy (fun b x => A b x+C j b (h*x)) (fun b => base b+PackedDeckMean.mean prob C b 1) ≤
      bankEnergy A base + rawBudget prob C := by
  rw [bank_step]
  apply add_le_add_right
  exact picked.trans ((average_increment prob hp A C base).le.trans (sub_le_self _
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)))

end PackedDeckEnergy

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelChoice

/-!
# Deterministically balanced cell labels

The public greedy choice of labels realizes Lemma 8.2's two simultaneous budgets.
The statement works for any supplied visiting order covering the cells.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset

variable {C E A : Type*} [Fintype C] [DecidableEq C] [Fintype E] [Fintype A]

/-- The specific greedy output obeys the cable and incoming-data bounds simultaneously. -/
theorem chosen_labels_balanced (z : ℕ) (src dst : E → C) (recv : A → C)
    (cs : List C) (hcs : cs.toFinset = univ) (W : ℝ) (M : ℕ)
    (hne : ∀ e, src e ≠ dst e)
    (hcable : (Fintype.card E : ℝ) ≤ 2*W) (hdata : (Fintype.card A : ℝ) ≤ W)
    (hE : ∀ c, (univ.filter (fun e ↦ c ∈ ({src e,dst e} : Finset C))).card ≤ M)
    (hA : ∀ c, (univ.filter (fun b ↦ c = recv b)).card ≤ M)
    (hbudget : (z+1 : ℝ)^2 * (4*W*M) + (z+1) * (W*M) ≤ (W / (z+1 : ℝ)^2)^2) :
    let x := chooseLabels (deviation (L := Fin (z+1)) src dst recv) cs ∅ (fun _ ↦ 0)
    (∀ u v, load (cable src dst u v) x ≤ 4*W/(z+1 : ℝ)^2) ∧
      ∀ u, load (datum recv u) x ≤ 4*W/(z+1 : ℝ) := by
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
    balanced_of_le_mean (L := Fin (z+1)) src dst recv W M hne hcable hdata hE hA
      (by simpa using hbudget) _ (chooseLabels_le_mean _ cs hcs (fun _ ↦ 0))

end Cube.Balancing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScoreUpdates

/-!
# Updating the balancing score from incident descriptors

A trial label changes only the mean records touching that cell and the covariance
records indexed at it. One can consequently keep two running values per bin and
obtain the exact next score from the local lists. All arithmetic in the public
update is rational, including for the original integer cable widths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset
open scoped BigOperators

variable {C L E : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L]
  [Fintype E] [DecidableEq E]

/-- Rational mean of one bit-pattern after pinning a partial labeling. -/
def probability (p : Pattern C L) (s : Finset C) (x : C → L) : ℚ :=
  if ∀ c ∈ p.sites ∩ s, x c = p.value c then
    (Fintype.card L : ℚ)⁻¹ ^ (p.sites \ s).card else 0

/-- Rational joint mean for two bit-patterns. -/
def joint (p q : Pattern C L) (s : Finset C) (x : C → L) : ℚ :=
  if ∀ c ∈ p.sites ∩ q.sites, p.value c = q.value c then
    probability ⟨p.sites ∪ q.sites, fun c ↦ if c ∈ p.sites then p.value c else q.value c⟩ s x
  else 0

/-- Rational public arithmetic gives the exact real conditional mean. -/
theorem probability_cast (p : Pattern C L) (s : Finset C) (x : C → L) :
    (probability p s x : ℝ) = pinnedChance p s x := by
  unfold probability pinnedChance
  split <;> simp

/-- Rational joint means give the actual real conditional joint means. -/
theorem joint_cast (p q : Pattern C L) (s : Finset C) (x : C → L) :
    (joint p q s x : ℝ) = jointChance p q s x := by
  unfold joint jointChance
  split
  · exact probability_cast _ _ _
  · norm_num

/-- One compressed mean record with rational multiplicity. -/
def meanRecord (p : E → Pattern C L) (w : E → ℚ) (s : Finset C) (x : C → L) (e : E) :=
  w e * probability (p e) s x

/-- One covariance record for an ordered pair of compressed descriptors. -/
def covRecord (p : E → Pattern C L) (w : E → ℚ) (s : Finset C) (x : C → L) (e : E × E) :=
  w e.1*w e.2*(joint (p e.1) (p e.2) s x -
    probability (p e.1) s x * probability (p e.2) s x)

/-- The mean and variance values maintained for one label bin. -/
def moments (p : E → Pattern C L) (w : E → ℚ) (s : Finset C) (x : C → L) : ℚ × ℚ :=
  (∑ e, meanRecord p w s x e, ∑ e ∈ overlapRecords (fun i ↦ (p i).sites), covRecord p w s x e)

/-- Exact squared-deviation score from the two cached rational values. -/
def score (m : ℚ) (v : ℚ × ℚ) := (v.1-m)^2 + v.2

omit [DecidableEq E] in
/-- The cached rational score equals the conditional mean of the squared deviation. -/
theorem score_cast [Nonempty L] (p : E → Pattern C L) (w : E → ℚ) (m : ℚ)
    (s : Finset C) (x : C → L) :
    (score m (moments p w s x) : ℝ) =
      𝔼 y, ((∑ e, (w e : ℝ)*hit (p e) (fill s x y))-(m:ℝ))^2 := by
  rw [sparse_conditional_score]
  simp only [score,moments,meanRecord,covRecord,overlapRecords,Finset.sum_filter]
  simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_pow,Rat.cast_sum,Rat.cast_mul,apply_ite Rat.cast,
    Rat.cast_zero,joint_cast,probability_cast,Fintype.sum_prod_type]

private theorem sum_update {T : Type*} [DecidableEq T] (I J : Finset T) (hJ : J ⊆ I)
    (f g : T → ℚ) (hout : ∀ e ∈ I, e ∉ J → f e = g e) :
    (∑ e ∈ I, f e) + ∑ e ∈ J, (g e-f e) = ∑ e ∈ I, g e := by
  rw [← Finset.sum_sdiff hJ (f := f), ← Finset.sum_sdiff hJ (f := g),
    Finset.sum_sub_distrib]
  have eq := Finset.sum_congr (s₁ := I \ J) rfl (fun e he ↦ hout e (mem_sdiff.mp he).1 (mem_sdiff.mp he).2)
  rw [eq]; ring

/-- Update the two public cached values using only incident mean and covariance
record IDs. Both lists can be constructed from the public endpoint data in advance. -/
def updateMoments (p : E → Pattern C L) (w : E → ℚ) (s : Finset C) (x : C → L) (c : C) (v : L)
    (meanIDs : Finset E) (covIDs : Finset (E × E)) (old : ℚ × ℚ) : ℚ × ℚ :=
  let s' := insert c s
  let x' := Function.update x c v
  (old.1 + ∑ e ∈ meanIDs, (meanRecord p w s' x' e - meanRecord p w s x e),
    old.2 + ∑ e ∈ covIDs, (covRecord p w s' x' e - covRecord p w s x e))

/-- The public endpoint-indexed update agrees with recalculating the full moments. -/
theorem updateMoments_eq (p : E → Pattern C L) (w : E → ℚ) (s : Finset C) (x : C → L)
    (c : C) (v : L) :
    let meanIDs := incident (fun e ↦ (p e).sites) c
    let covIDs := (overlapRecords (fun e ↦ (p e).sites)).filter fun e ↦
      c ∈ (p e.1).sites ∪ (p e.2).sites
    updateMoments p w s x c v meanIDs covIDs (moments p w s x) =
      moments p w (insert c s) (Function.update x c v) := by
  dsimp only [moments,updateMoments]
  apply Prod.ext
  · apply sum_update _ _ (Finset.subset_univ _)
    intro e _ h
    have hc : c ∉ (p e).sites := by simpa [incident] using h
    unfold meanRecord
    congr 1
    apply Rat.cast_injective (α := ℝ)
    rw [probability_cast,probability_cast,pinnedChance_unchanged _ _ _ _ hc]
  · apply sum_update _ _ (Finset.filter_subset _ _)
    intro e he hn
    have hc : c ∉ (p e.1).sites ∪ (p e.2).sites := fun h ↦ hn (mem_filter.mpr ⟨he,h⟩)
    unfold covRecord
    congr 1
    apply Rat.cast_injective (α := ℝ)
    push_cast
    simp only [joint_cast,probability_cast,covariance_unchanged _ _ _ _ _ hc v]

end Cube.Balancing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalEnds

/-! # Physical packet-end slots on the padded ordered label pairs

Each scalar wire bit has a slot in an ordered pair of labels and an offset
in that pair. A pair differing in every coordinate is assigned to its
subcube, orientation, and block. The remaining pairs keep singleton wires.
At a cube end the first Boolean tag refers to its source and the second
to its destination; singleton ends refer to the same independent bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open scoped Classical

/-- An ordinal among the padded wires of a public ordered label pair. -/
abbrev Slot (n d blocks width : ℕ) :=
  (Label (n+1) d × Label (n+1) d) × Fin (blocks * width)

/-- Wires whose ordered labels share a symbol stay as singletons. -/
abbrev SingleSlot (n d blocks width : ℕ) :=
  {p : Label (n+1) d × Label (n+1) d // ¬∀ i, p.1 i ≠ p.2 i} × Fin (blocks * width)

private def cornerEquiv (n : ℕ) : (Fin n → Bool) ≃ Vertex n :=
  Equiv.piCongrRight fun _ => finTwoEquiv.symm

/-- Split a bit slot into its unique full packet incidence or singleton bit,
retaining the public pair order and contiguous within-pair block numbers. -/
def splitSlot (n d blocks width : ℕ) :
    Slot n d blocks width ≃
      (Packet n d blocks × (Vertex n × Fin width)) ⊕ SingleSlot n d blocks width := by
  let differ (p : Label (n+1) d × Label (n+1) d) := ∀ i, p.1 i ≠ p.2 i
  let pieces := ((Equiv.sumCompl differ).symm.prodCongr (Equiv.refl (Fin (blocks * width)))).trans
    (Equiv.sumProdDistrib _ _ _)
  let packet := ((Equiv.refl (FullPair (n+1) d)).prodCongr finProdFinEquiv.symm).trans
    ((packetEquiv n d blocks width).trans ((Equiv.refl _).prodCongr
      ((cornerEquiv n).prodCongr (Equiv.refl _))))
  exact pieces.trans (Equiv.sumCongr packet (Equiv.refl _))

/-- Read one original end from the local bits of a cube or its retained singleton. -/
def readEnd {n d blocks width : ℕ} (single : SingleSlot n d blocks width → Bool)
    (ends : Packet n d blocks → Vertex n × Bool → Fin width → Bool)
    (dst : Bool) (slot : Slot n d blocks width) : Bool :=
  match splitSlot n d blocks width slot with
  | .inl (p, i, j) => ends p (i, dst) j
  | .inr s => single s

/-- Before expanding any packets, their two end words agree. This is a
bijection between all shared bit assignments on padded slots and the
singleton bits together with one word per antipodal pair in every packet. -/
def commonEquiv (n d blocks width : ℕ) :
    (Slot n d blocks width → Bool) ≃
      (SingleSlot n d blocks width → Bool) ×
        (Packet n d blocks → Vertex n → Fin width → Bool) :=
  ((splitSlot n d blocks width).arrowCongr (Equiv.refl _)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.prodComm _ _).trans
      ((Equiv.refl _).prodCongr ((Equiv.curry _ _ _).trans
        (Equiv.piCongrRight fun _ => Equiv.curry _ _ _)))))

/-- With shared antipodal bits, reading either end is inverse to the slot
reindexing, including pairs with no live wires and empty block families. -/
theorem readEnd_common {n d blocks width : ℕ} (single : SingleSlot n d blocks width → Bool)
    (pairs : Packet n d blocks → Vertex n → Fin width → Bool) (dst : Bool)
    (slot : Slot n d blocks width) :
    readEnd single (fun p e => pairs p e.1) dst slot =
      (commonEquiv n d blocks width).symm (single, pairs) slot := by
  change _ = Sum.elim (fun s => pairs s.1 s.2.1 s.2.2) single (splitSlot n d blocks width slot)
  unfold readEnd
  cases splitSlot n d blocks width slot <;> rfl

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeDeclaration

/-!
# Uniqueness of the pair-length declaration

Given the selectors in Section 8.2, the label-pair row of each packet or singleton
depends on the chosen grouping coordinate. Its contributions to all coordinate cuts
are independent of that choice. Summing rows therefore recovers the same global cut
vector for every proposed grouping, forcing the least minimizing coordinate and then
each individual row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

variable {E R : Type*} [Fintype E] [Fintype R] [DecidableEq R] {n : ℕ}

/-- Pair subtotals with rows defined by the proposed coordinate. The row type
can, in particular, be the unordered pairs of alphabet symbols including repetitions. -/
def subtotals (row : Fin (n+1) → E → R) (cross : E → Fin (n+1) → ℕ)
    (i : Fin (n+1)) (r : R) (j : Fin (n+1)) :=
  ∑ e : E, if row i e = r then cross e j else 0

/-- Every packet and singleton contributes to exactly one row. -/
theorem sum_subtotals (row : Fin (n+1) → E → R) (cross : E → Fin (n+1) → ℕ)
    (i j : Fin (n+1)) : ∑ r : R, subtotals row cross i r j = ∑ e, cross e j := by
  unfold subtotals
  rw [Finset.sum_comm]
  simp

/-- A passing declaration satisfies every local row check and the public least-minimizer rule. -/
def passes (row : Fin (n+1) → E → R) (cross : E → Fin (n+1) → ℕ)
    (decl : Fin (n+1) × (R → Fin (n+1) → ℕ)) : Prop :=
  (∀ r j, decl.2 r j = subtotals row cross decl.1 r j) ∧
    decl.1 = firstMinimum (fun j ↦ ∑ r, decl.2 r j)

/-- Each tuple of valid selectors has exactly one passing coordinate and length declaration. -/
theorem existsUnique_declaration (row : Fin (n+1) → E → R) (cross : E → Fin (n+1) → ℕ) :
    ∃! decl, passes row cross decl := by
  let i := firstMinimum (fun j ↦ ∑ e, cross e j)
  refine ⟨(i,subtotals row cross i), ⟨fun _ _ ↦ rfl, ?_⟩, ?_⟩
  · simp only [sum_subtotals,i]
  · rintro ⟨k,rows⟩ ⟨hrows,hk⟩
    change (∀ r j, rows r j = subtotals row cross k r j) at hrows
    change k = firstMinimum (fun j ↦ ∑ r, rows r j) at hk
    simp_rw [hrows,sum_subtotals] at hk
    exact Prod.ext hk (by ext r j; exact (hrows r j).trans (by rw [hk]))

end Cube

end BorderVNP
end Computability
end OAI

end
