module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0048
public import OAI.Computability.BorderVNP.PlaneProof.S0038
public import OAI.Computability.BorderVNP.PlaneProof.S0012
public import OAI.Computability.BorderVNP.PlaneProof.S0004
public import OAI.Computability.BorderVNP.PlaneProof.S0049
public import OAI.Computability.BorderVNP.PlaneProof.S0005
public import OAI.Computability.BorderVNP.PlaneProof.S0039
public import OAI.Computability.BorderVNP.PlaneProof.S0018
public import OAI.Computability.BorderVNP.PlaneProof.S0013
public import OAI.Computability.BorderVNP.PlaneProof.S0050
public import Mathlib.Data.Nat.Bits
public import OAI.Computability.BorderVNP.PlaneProof.S0047
public import OAI.Computability.BorderVNP.PlaneProof.S0006
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ParseBatchVerifierLeavesQuery

/-!
# Ordered parse choices after the physical leaf test

Successful decoding determines one word per row. Replacing the mathematical
multiset predicate by the compiled gate test thus preserves the parse bijection.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLeaves

open VPVNP VPVNP.ParseGrammar BorderVNP.ParseRecords

variable {m g n b : ℕ}

/-- After the raw records are decoded, the circuit tests the leaf predicate on their
actual decoded list. -/
theorem frame_eval_of_readBlock (d : Fin n) (q : Fin m → Bool)
    (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool)
    {rs : List (GrammarLabel (Fin m × Bool) (Fin g) n)}
    (hread : readBlock m g n (List.ofFn bs) = some rs)
    (hm : m = d.val+1) (hcap : 2*d.val+1 ≤ 2^b) :
    (frame m g n (2*d.val+1) b).eval (Sum.elim q (fun ij => bs ij.1 ij.2)) () = true ↔
      Matches d (fun i => (i,q i)) rs := by
  have hc := readBlock_eq_some_iff.mp hread
  have hl : 2*d.val+1 = rs.length := by simpa using congrArg List.length hc
  let a (i : Fin (2*d.val+1)) := rs[i.val]'(hl ▸ i.isLt)
  have ha : List.ofFn a = rs := by
    apply List.ext_getElem
    · simpa using hl
    · intro j hj hk; simp only [List.getElem_ofFn, a]
  rw [← ha, List.map_ofFn] at hc
  have hraw : ∀ i, unpack m g n (fieldsOfBits (bs i)) = some (a i) := fun i =>
    unpack_bits_iff.mpr (congrFun (List.ofFn_injective hc) i)
  simpa only [ha, Sum.elim_inl] using frame_eval_of_unpacked d (Sum.elim q (fun ij => bs ij.1 ij.2))
    a hraw rfl hm hcap

/-- Valid raw guesses using the physical leaf check are counted once for each ordered
parse contributing the queried monomial. No sorting permutation is a witness. -/
noncomputable def queryEquiv (d : Fin n) (h : Fin g) (q : Fin m → Bool)
    (hm : m = d.val+1) (hcap : 2*d.val+1 ≤ 2^b) :
    ParseChoice (Fin g) d q ≃
      {bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool //
        ∃ rs, readBlock m g n (List.ofFn bs) = some rs ∧ Valid d h rs ∧
          (frame m g n (2*d.val+1) b).eval (Sum.elim q (fun ij => bs ij.1 ij.2)) () = true} := by
  refine (queryBitsEquiv d h q).trans (Equiv.subtypeEquivRight fun bs => ?_)
  constructor
  · rintro ⟨rs, hd, hv, hm'⟩
    exact ⟨rs, hd, hv, (frame_eval_of_readBlock d q bs hd hm hcap).mpr hm'⟩
  · rintro ⟨rs, hd, hv, hf⟩
    exact ⟨rs, hd, hv, (frame_eval_of_readBlock d q bs hd hm hcap).mp hf⟩

end ParseBatchLeaves

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchVerifierLeavesBatch

/-! # Near-linear leaf checks on a batch of coefficient queries -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLeaves

open VPVNP VPVNP.VerifierNetwork BorderVNP.ParseRecords

variable {m g n r : ℕ}

/-- The one-tree gate bound when the sorting lanes and record words fit the logarithmic
width of the query batch. -/
theorem frame_size_per_query (d : Fin n) (hm : m = d.val + 1) (hr : 0 < r)
    (hwidth : max m (max g n) + 1 ≤ 2*m*r) :
    (frame m g n (2*d.val+1) (Nat.clog 2 (2*d.val+1))).size ≤
      600*m*(Nat.clog 2 (2*m*r)+3)^3 := by
  let rows := 2*d.val+1
  let b := Nat.clog 2 rows
  let L := Nat.clog 2 (2*m*r)
  have hrows : rows ≤ 2*m := by dsimp [rows]; omega
  have hcap : 2^b ≤ 4*m :=
    (TeamSorting.padding_lt_twice (show 0 < rows by dsimp [rows]; omega)).le.trans
      ((Nat.mul_le_mul_left 2 hrows).trans_eq (by ring))
  have hb : b ≤ L := Nat.clog_mono_right 2 (hrows.trans (Nat.le_mul_of_pos_right _ hr))
  have hw : recordWidth m g n ≤ L := Nat.clog_mono_right 2 hwidth
  apply (frame_size m g n rows b).trans
  change 2 * (b^2 * (2^b * (24*(recordWidth m g n + 2)+1))) +
    12*(2^b*(recordWidth m g n + 2))+2 ≤ 600*m*(L+3)^3
  calc
    _ ≤ 2 * (L^2 * (4*m * (24*(L+2)+1))) + 12*(4*m*(L+2))+2 := by gcongr
    _ ≤ 600*m*(L+3)^3 := by ring_nf; omega

/-- A single shared-gate frame checks all r leaf multisets. For logarithmic-width
table fields, it uses at most 1 + 600 m r (⌈log₂(2mr)⌉+3)³ gates. Each query
sees only its own preorder block. -/
theorem exists_batch (d : Fin n) (hm : m = d.val+1) (hr : 0 < r)
    (hwidth : max m (max g n) + 1 ≤ 2*m*r) :
    ∃ f : Frame (Fin r × Inputs m g n (2*d.val+1)) (Fin r),
      f.size ≤ 1 + 600*(m*r)*(Nat.clog 2 (2*m*r)+3)^3 ∧
      ∀ x t (a : Fin (2*d.val+1) → GrammarLabel (Fin m × Bool) (Fin g) n),
        (∀ i, unpack m g n (fieldsOfBits (fun j => x (t,.inr (i,j)))) = some (a i)) →
        (f.eval x t = true ↔ Matches d (fun i => (i,x (t,.inl i))) (List.ofFn a)) := by
  let rows := 2*d.val+1
  let F := frame m g n rows (Nat.clog 2 rows)
  let one (t : Fin r) := F.subst (Frame.initial (fun i => (t,i)))
  obtain ⟨p, hp, he⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin r => Unit) one
  refine ⟨p.select (fun t => ⟨t,()⟩), ?_, ?_⟩
  · rw [Frame.select_size]
    simp only [one, Frame.subst_size, Frame.initial_size, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hp
    refine hp.trans (Nat.add_le_add_left ?_ 1)
    exact (Nat.mul_le_mul_left r (frame_size_per_query d hm hr hwidth)).trans_eq (by ring)
  · intro x t a ha
    rw [Frame.select_eval, he]
    let wire : Inputs m g n rows → Fin r × Inputs m g n rows := fun i => (t,i)
    have e : (Frame.initial wire).eval x = fun i => x (t,i) := by
      funext i; simp [wire]
    change (F.subst (Frame.initial wire)).eval x () = true ↔ _
    rw [Frame.subst_eval, e]
    exact frame_eval_of_unpacked (b := Nat.clog 2 rows) d (fun i => x (t,i)) a ha rfl hm
      (Nat.le_pow_clog (by decide) rows)

end ParseBatchLeaves

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchVerifierHistogram

/-!
# Physical verification of the occurrence histogram

A use row exposes only its label bits. Each possible label has a rank word and a count word.
Sorting the end markers verifies all ranks. One binary arithmetic scan verifies all the
counts. Thus for fixed use labels there is exactly one accepting assignment to the extra bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {U P : Type*} {a b : ℕ}

/-- Input labels of all occurrences, followed by both guessed words for every label. -/
abbrev HistogramPin (U : Type*) (a b : ℕ) := (U × Fin a) ⊕ ArithmeticPin (2 ^ a) b

/-- Decode a bit string for each occurrence as its numerical label. -/
noncomputable def useLabel (x : U × Fin a → Bool) (u : U) : Fin (2 ^ a) :=
  numberWords a (fun j => x (u, j))

private def rankPin : MarkerPins U a b → HistogramPin U a b
  | .inl x => .inl x
  | .inr (i, j) => .inr (i, false, j)

variable [Fintype U] [Fintype P]

/-- Conjoin the sorting and nonwrapping arithmetic circuits on the same guessed rank words. -/
noncomputable def histogramFrame (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) :
    Frame (HistogramPin U a b) Unit :=
  (Crossing.parallelFrame ((markerFrame layout).subst (Frame.initial rankPin))
    ((countArithmeticFrame (2 ^ a) b).subst (Frame.initial Sum.inr))).step
      fun _ => .and (.input (.inl ())) (.input (.inr ()))

/-- The physical histogram test accepts exactly the true ranks and counts of the input labels. -/
theorem histogramFrame_eval (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P)
    (z : HistogramPin U a b → Bool) :
    (histogramFrame layout).eval z () = true ↔
      (∀ i, pinValue (z ∘ Sum.inr) i false = markerRank (useLabel (z ∘ Sum.inl)) i) ∧
      (∀ i, pinValue (z ∘ Sum.inr) i true = useCount (useLabel (z ∘ Sum.inl)) i) := by
  have h₁ : (Frame.initial (rankPin : MarkerPins U a b → HistogramPin U a b)).eval z = z ∘ rankPin :=
    funext fun i => Frame.initial_eval rankPin z i
  have h₂ : (Frame.initial (Sum.inr : ArithmeticPin (2 ^ a) b → HistogramPin U a b)).eval z =
      z ∘ Sum.inr := funext fun i => Frame.initial_eval Sum.inr z i
  rw [histogramFrame, Frame.step_eval]
  simp only [StatementCircuit.Expr.eval, Bool.and_eq_true, Crossing.parallelFrame_eval_inl,
    Crossing.parallelFrame_eval_inr, Frame.subst_eval, h₁, h₂, markerFrame_eval, countArithmeticFrame_eval]
  change ((∀ i, pinValue (z ∘ Sum.inr) i false = markerRank (useLabel (z ∘ Sum.inl)) i) ∧
    RankEquations (fun i => pinValue (z ∘ Sum.inr) i false) (fun i => pinValue (z ∘ Sum.inr) i true)) ↔ _
  apply and_congr_right
  intro h
  rw [funext h, rankEquations_markerRank_iff, funext_iff]

omit [Fintype P] in
/-- Explicit gate budget for one sort, one arithmetic pass, and the final conjunction. -/
theorem histogramFrame_size (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) :
    (histogramFrame layout).size ≤
      2 ^ b * ((b+1+a+1) + b^2*(24*(b+1+a+1)+1) + (3*b+4)+2) +
        1300 * (2 ^ a + 1) * (b + 1) ^ 2 + 4 := by
  unfold histogramFrame
  apply (Frame.step_size_le _ _ 3 (fun _ => le_rfl)).trans
  simp only [Frame.subst_size, Frame.initial_size, zero_add, Crossing.parallelFrame_size,
    Fintype.card_unit, one_mul]
  have h₁ := markerFrame_size layout
  have h₂ := countArithmeticFrame_size (2 ^ a) b
  omega

private theorem capacity (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) :
    Fintype.card U + 2 ^ a ≤ 2 ^ b := by
  have h := Fintype.card_congr layout
  simp only [Rows, Fintype.card_fin, Fintype.card_sum] at h
  omega

/-- In a valid padded layout there are at least as many slots as distinct labels.
Consequently the gate count is linear in the padded length times the cube of its bit width. -/
theorem histogramFrame_size_per_row (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) :
    (histogramFrame layout).size ≤ 3000 * 2 ^ b * (b + 2) ^ 3 := by
  have hcap := capacity layout
  have hpow : 2 ^ a ≤ 2 ^ b := by omega
  have hab := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hrows := Nat.two_pow_pos b
  have htwice : 2 ^ a + 1 ≤ 2 * 2 ^ b := by omega
  apply (histogramFrame_size layout).trans
  calc
    _ ≤ 2 ^ b * ((b+1+b+1) + b^2*(24*(b+1+b+1)+1) + (3*b+4)+2) +
        1300 * (2 * 2 ^ b) * (b+1)^2 + 4 := by gcongr
    _ ≤ _ := by ring_nf; omega

private theorem fits (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) (label : U → Fin (2 ^ a))
    (i : Fin (2 ^ a)) (isCount : Bool) :
    (if isCount then useCount label i else markerRank label i) < 2 ^ b := by
  have h := capacity layout
  have rank : (Finset.univ.filter fun u => label u ≤ i).card ≤ Fintype.card U :=
    (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  have count : (Finset.univ.filter fun u => label u = i).card ≤ Fintype.card U :=
    (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  have := i.isLt
  cases isCount <;> simp only [Bool.false_eq_true, ite_false, ite_true, useCount, markerRank] <;> omega

/-- Unique numerical guess for fixed use-label pins, written in the same MSB-first
encoding read by the verifier. -/
noncomputable def canonicalGuess (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P)
    (x : U × Fin a → Bool) : ArithmeticPin (2 ^ a) b → Bool :=
  fun (i, isCount, j) => (numberWords b).symm
    ⟨if isCount then useCount (useLabel x) i else markerRank (useLabel x) i,
      fits layout (useLabel x) i isCount⟩ j

/-- Decoding either word of the canonical guess recovers the prescribed natural number. -/
theorem canonicalGuess_value (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) (x : U × Fin a → Bool)
    (i : Fin (2 ^ a)) (isCount : Bool) :
    pinValue (canonicalGuess layout x) i isCount =
      if isCount then useCount (useLabel x) i else markerRank (useLabel x) i := by
  unfold pinValue canonicalGuess
  exact value_encode _

/-- Once the occurrence label bits are fixed, the whole circuit accepts precisely one
assignment to the guessed rank and count bits. -/
theorem histogramFrame_eval_iff_eq_canonicalGuess (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P)
    (x : U × Fin a → Bool) (g : ArithmeticPin (2 ^ a) b → Bool) :
    (histogramFrame layout).eval (Sum.elim x g) () = true ↔ g = canonicalGuess layout x := by
  rw [histogramFrame_eval]
  change ((∀ i, pinValue g i false = markerRank (useLabel x) i) ∧
    (∀ i, pinValue g i true = useCount (useLabel x) i)) ↔ _
  constructor
  · rintro ⟨hr, hc⟩
    funext ⟨i, s, j⟩
    have hv : pinValue g i s = pinValue (canonicalGuess layout x) i s := by
      rw [canonicalGuess_value]
      cases s
      · exact hr i
      · exact hc i
    exact congrFun (value_injective b hv) j
  · rintro rfl
    exact ⟨fun i => canonicalGuess_value layout x i false, fun i => canonicalGuess_value layout x i true⟩

/-- The certificate multiplicity for each batch of fixed labels is exactly one. -/
theorem histogramFrame_uniqueGuess (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P)
    (x : U × Fin a → Bool) :
    ∃! g : ArithmeticPin (2 ^ a) b → Bool, (histogramFrame layout).eval (Sum.elim x g) () = true :=
  ⟨canonicalGuess layout x, (histogramFrame_eval_iff_eq_canonicalGuess layout x _).mpr rfl,
    fun g hg => (histogramFrame_eval_iff_eq_canonicalGuess layout x g).mp hg⟩

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchBitCounts

/-! # Identifying the sorted-key counts with the raw bit contraction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch

open VPVNP BorderVNP.ParseRecords BorderVNP.ParseBatchCounts
open scoped Classical

variable {m g n r k : ℕ}

private theorem count_ofFn_sum {A : Type*} [DecidableEq A] {N : ℕ} (v : Fin N → A) (a : A) :
    (List.ofFn v).count a = ∑ i, if v i = a then 1 else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih, beq_iff_eq]
    omega

/-- Flattening all the block and slot addresses gives precisely the multiplicity used
by the end-marker count. The sort key may use any injective numbering of the table labels. -/
theorem uses_eq_useCount (d : Fin n) (bs : Guess m g n r d)
    (records : Fin r × Fin (2*d.val+1) → GrammarLabel (Fin m × Bool) (Fin g) n)
    (hbits : ∀ i j, bs i j = packBits (records (i,j)))
    (key : GrammarLabel (Fin m × Bool) (Fin g) n ↪ Fin k)
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    uses d bs t = useCount (key ∘ records) (key t) := by
  simp only [uses, useCount, Finset.card_filter, Fintype.sum_prod_type, count_ofFn_sum,
    hbits, packBits_injective.eq_iff, Function.comp_apply, key.injective.eq_iff]

end ParseBatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchGraphFiber

/-!
# A finite cut of the graph fiber with short coefficients

The rational graph chart has a common denominator of degree one. Effective separation
therefore defines its fiber above the prescribed coefficients by equations of bounded
degree in the homogeneous parameter coordinates alone. Noetherianity lets us use a finite
subset of these equations without increasing their degree. Short coordinate pins in a
finite subfield then give a finite, nonempty fiber by the one-parameter Macaulay test.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate VPVNP.SliceGeometry

variable {h : ℕ} {ι K : Type*} [Field K] [IsAlgClosed K] [Fintype ι]

/-- An effective degree cutoff for all graph fiber equations. -/
def graphFiberDegree (h d : ℕ) : ℕ := max 3 (2 * perronSimplexBound (h + 2) (d + 3))

/-- The fiber in standard chart `k`, listing the homogeneous parameters in finite order. -/
def graphFiber (Y : ι → MvPolynomial (Fin h) K) (c : ι → K) (k : Option (Fin h)) :
    Set (Fin (h+1) → K) :=
  {z | Sum.elim (z ∘ (_root_.finSuccEquiv h).symm) c ∈ zeroLocus K (RingHom.ker (graphChartMap Y k))}

private theorem bounded_chart_equations (Y : ι → MvPolynomial (Fin h) K) (d : ℕ)
    (hY : ∀ i, (Y i).totalDegree ≤ d) (k : Option (Fin h))
    (hk : homogeneousParameters (Fin h) K k ≠ 0) (w : Option (Fin h) ⊕ ι → K)
    (hw : w ∉ zeroLocus K (RingHom.ker (graphChartMap Y k))) :
    ∃ p : MvPolynomial (Option (Fin h) ⊕ ι) K, p.totalDegree ≤ graphFiberDegree h d ∧
      graphChartMap Y k p = 0 ∧ eval w p = 1 := by
  let inc := algebraMap (MvPolynomial (Fin h) K) (ParameterField (Fin h) K)
  let u : Option (Fin h) → MvPolynomial (Fin h) K := fun i => i.elim 1 X
  have ui (j : Option (Fin h)) : inc (u j) = homogeneousParameters (Fin h) K j := by
    cases j <;> simp [u, homogeneousParameters, inc]
  let b := u k
  let a : Option (Fin h) ⊕ ι → MvPolynomial (Fin h) K := Sum.elim u (fun i => Y i * b)
  have hden : inc b ≠ 0 := (ui k) ▸ hk
  have hb : b ≠ 0 := fun e => hden (by rw [e, map_zero])
  have hud (j : Option (Fin h)) : (u j).totalDegree ≤ 1 := by cases j <;> simp [u]
  have had (j) : (a j).totalDegree ≤ d+1 := by
    cases j with
    | inl j => exact (hud j).trans (by omega)
    | inr i => exact (totalDegree_mul ..).trans (Nat.add_le_add (hY i) (hud k))
  have eq (p : MvPolynomial (Option (Fin h) ⊕ ι) K) :
      aeval (fun j => inc (a j) / inc b) p = graphChartMap Y k p := by
    rw [← graphChartAlgHom_toRingHom]
    change aeval _ p = aeval _ p
    congr 2
    funext j
    cases j with
    | inl j => exact congrArg₂ (· / ·) (ui j) (ui k)
    | inr i =>
      change inc (Y i * b) / inc b = inc (eval₂Hom C Y (X i))
      rw [map_mul, mul_div_cancel_right₀ _ hden, eval₂Hom_X']
  rw [mem_zeroLocus_iff] at hw
  push Not at hw
  obtain ⟨q, hq, hqw⟩ := hw
  obtain ⟨p, hp, hz, he⟩ := bounded_rational_separator b a w hb ((hud k).trans (by omega)) had q
    (by rw [eq]; exact hq) (by simpa using hqw)
  exact ⟨p, hp.trans (le_max_right ..), (eq p) ▸ hz, he⟩

/-- The geometric fiber has bounded-degree defining equations in the chart coordinates
only. The number of outputs affects neither the degree cutoff nor the number of
variables in the returned polynomials. -/
theorem graphFiber_equations (Y : ι → MvPolynomial (Fin h) K) (c : ι → K) (d : ℕ)
    (hY : ∀ i, (Y i).totalDegree ≤ d) (k : Option (Fin h))
    (hk : homogeneousParameters (Fin h) K k ≠ 0) :
    ∃ S : Finset (MvPolynomial (Fin (h+1)) K),
      (∀ q ∈ S, q.totalDegree ≤ graphFiberDegree h d) ∧
      graphFiber Y c k = {z | ∀ q ∈ S, eval z q = 0} := by
  classical
  let g : Option (Fin h) ⊕ ι → MvPolynomial (Fin (h+1)) K :=
    Sum.elim (fun j => X ((_root_.finSuccEquiv h).symm j)) (fun i => C (c i))
  let P := {p : MvPolynomial (Option (Fin h) ⊕ ι) K |
    p.totalDegree ≤ graphFiberDegree h d ∧ graphChartMap Y k p = 0}
  let U := aeval g '' P
  have evalg (z : Fin (h+1) → K) (p : MvPolynomial (Option (Fin h) ⊕ ι) K) :
      eval z (aeval g p) = eval (Sum.elim (z ∘ (_root_.finSuccEquiv h).symm) c) p := by
    rw [map_aeval]
    have idc : (eval z).comp (algebraMap K (MvPolynomial (Fin (h+1)) K)) = RingHom.id K := by
      ext x; simp
    rw [idc]
    change eval₂Hom (RingHom.id K) _ p = eval₂Hom (RingHom.id K) _ p
    congr 2
    funext j; cases j <;> simp [g]
  have hu : graphFiber Y c k = zeroLocus K (Ideal.span U) := by
    ext z
    rw [zeroLocus_span]
    change (_ ∈ zeroLocus K _) ↔ ∀ q ∈ U, aeval z q = 0
    constructor
    · intro hz q hq
      obtain ⟨p, hp, rfl⟩ := hq
      simpa only [aeval_eq_eval, evalg] using hz p hp.2
    · intro hall
      by_contra hz
      obtain ⟨p, hp, he, h1⟩ := bounded_chart_equations Y d hY k hk _ hz
      have := hall (aeval g p) ⟨p, ⟨hp, he⟩, rfl⟩
      rw [aeval_eq_eval, evalg, h1] at this
      exact one_ne_zero this
  obtain ⟨S, hsub, hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset U).mp
    (IsNoetherian.noetherian (Ideal.span U))
  refine ⟨S, fun q hq => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hsub hq
    exact (totalDegree_affine_substitution p g (fun i => by cases i <;> simp [g])).trans hp.1
  · rw [hu, show Ideal.span U = Ideal.span (↑S : Set _) from hs, zeroLocus_span]
    simp [aeval_eq_eval]

/-- A genuine image-closure point has a finite nonempty chart fiber after coordinate
pinning. All added hyperplane constants belong to a finite extension of the displayed
size, even when the output vector has exponentially many coordinates. -/
theorem exists_short_pinned_graphFiber (E₀ : Type*) [Field E₀] [Fintype E₀] [Algebra E₀ K]
    (Y : ι → MvPolynomial (Fin h) K) (c : ι → K) (d : ℕ) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (hc : c ∈ imageClosure (Set.range (fun a : Fin h → K => fun i => eval a (Y i)))) :
    ∃ (k : Option (Fin h)) (E : IntermediateField E₀ K),
      homogeneousParameters (Fin h) K k ≠ 0 ∧ Finite E ∧
      Nat.card E ≤ Fintype.card E₀ * max (fiberPinBound (h+1) (graphFiberDegree h d)) 1 ∧
      ∃ (s : Finset (Fin (h+1))) (a : Fin (h+1) → E),
        let V := pinnedPoints (graphFiber Y c k) s a
        V.Nonempty ∧ V.Finite ∧ V.ncard ≤ fiberPinBound (h+1) (graphFiberDegree h d) ^ (h+1) := by
  classical
  obtain ⟨k, z, hk, _, hz⟩ := exists_graphChart_point Y c hc
  obtain ⟨S, hS, he⟩ := graphFiber_equations Y c d hY k hk
  have hmem : z ∘ (_root_.finSuccEquiv h) ∈ graphFiber Y c k := by
    change Sum.elim ((z ∘ (_root_.finSuccEquiv h)) ∘ (_root_.finSuccEquiv h).symm) c ∈ zeroLocus K (RingHom.ker (graphChartMap Y k))
    simpa [Function.comp_assoc] using hz
  have hv : graphFiber Y c k = {x | ∀ q : S, eval x q.val = 0} := by simp [he]
  rw [hv] at hmem
  obtain ⟨E, hf, hbound, hcut⟩ := exists_small_fiber_pins E₀ K (d := graphFiberDegree h d)
    (le_max_left ..) (fun q : S => q.val) (fun q => hS _ q.property) ⟨_, hmem⟩
  exact ⟨k, E, hk, hf, hbound, hv ▸ hcut⟩

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchSpecializationParse

/-!
# Specialization of the actual universal parse table

A border circuit for an integral input polynomial puts its entire degree-component
vector in the closure of the table image over the algebraic closure of the ground
field. The degrees and binary coefficient heights needed in Section 9 come from
the integral parse counts of Section 2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseTable

open MvPolynomial VPVNP BranchSpecialization

/-- Polynomial bound on the binary logarithm of the integral coordinate norm in
the table of degree `k + 1`, with `v` variables and gate budget `s`. -/
def tableHeightExponent (v k s : ℕ) : ℕ :=
  2 * k + (v + s + 1) * (2 * k) + v * (k + 1)

/-- Every entry of the universal coefficient map has parameter degree at most
twice the output degree minus one. -/
theorem table_degree_le (V : Type*) [Fintype V] (k s : ℕ) (e : DegreeMonomial V (k + 1)) :
    (table V k s e).totalDegree ≤ 2 * k + 1 :=
  coordinate_degree (Fin.last k) (0 : State V s) e.val

/-- The binary coefficient height bound follows from counting all ordered parses,
including the terms of the table for monomials with repeated variables. -/
theorem table_norm_le (V : Type*) [Fintype V] (k s : ℕ) (e : DegreeMonomial V (k + 1)) :
    coefficientNorm (table V k s e) ≤ 2 ^ tableHeightExponent (Fintype.card V) k s := by
  have h := coordinate_norm_le (Fin.last k) (0 : State V s) e.val
  rw [← intCast_coefficientNorm] at h
  have h' : coefficientNorm (table V k s e) ≤
      4 ^ k * (Fintype.card V + s + 1) ^ (2 * k) * Fintype.card V ^ (k + 1) := by
    simpa only [table, State, Fintype.card_fin, Fin.val_last] using Int.ofNat_le.mp h
  calc
    _ ≤ _ := h'
    _ ≤ 4 ^ k * (2 ^ (Fintype.card V + s + 1)) ^ (2 * k) *
          (2 ^ Fintype.card V) ^ (k + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _))
        (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _)
    _ = _ := by simp only [tableHeightExponent, pow_add, pow_mul]; norm_num

/-- A geometric border circuit over any ground field gives the image-closure
hypothesis of Section 9 with the integral coefficient vector of the input. -/
theorem tableClosure_of_borderApprox_int {F V : Type*} [Field F] [Fintype V]
    (p : MvPolynomial V ℤ) (k s : ℕ)
    (hp : BorderApprox (k + 1) s (map (Int.castRingHom F) p)) :
    Int.castRingHom (AlgebraicClosure F) ∘ coeffVector (k + 1) p ∈ imageClosure
      (polynomialImage (fun i => map (Int.castRingHom (AlgebraicClosure F)) (table V k s i))) := by
  have hc : (algebraMap F (AlgebraicClosure F)).comp (Int.castRingHom F) =
      Int.castRingHom (AlgebraicClosure F) := Subsingleton.elim _ _
  rw [BorderApprox, map_map, hc] at hp
  have h := geometricApprox_mem_tableClosure V hp
  simpa only [polynomialImage, coeffVector_map, eval_map] using h

/-- Explicit binary exponent for a prime preserving the universal table closure,
including an exclusion integer with `e`-bit absolute value. -/
noncomputable def tablePrimeExponent (V : Type*) [Fintype V] (k s e : ℕ) : ℕ :=
  let h := Fintype.card (GrammarLabel V (State V s) (k + 1))
  let d := 2 * k + 1
  primeExponent h d (separatingDegree h d) (tableHeightExponent (Fintype.card V) k s) e

/-- With a characteristic-zero border circuit, the entire reduced degree-component
vector lies in the image closure of the universal table at a prime avoiding the
fixed bad denominators. The same prime works for every infinite extension. -/
theorem exists_prime_preserving_tableClosure {F V : Type*} [Field F] [CharZero F] [Fintype V]
    (p : MvPolynomial V ℤ) (k s e : ℕ) (z : ℤ) (hz : z ≠ 0) (he : z.natAbs ≤ 2 ^ e)
    (hp : BorderApprox (k + 1) s (map (Int.castRingHom F) p)) :
    ∃ t : ℕ, t.Prime ∧ t ≤ 2 ^ tablePrimeExponent V k s e ∧ ¬ (t : ℤ) ∣ z ∧
      ∀ (K : Type*) [Field K] [CharP K t] [Infinite K],
        Int.castRingHom K ∘ coeffVector (k + 1) p ∈ imageClosure (polynomialImage
          (fun i => map (Int.castRingHom K) (table V k s i))) :=
  exists_prime_preserving_imageClosure (E := AlgebraicClosure F) (table V k s)
    (coeffVector (k + 1) p) _ _ e z hz he (table_degree_le V k s) (table_norm_le V k s)
    (tableClosure_of_borderApprox_int p k s hp)

/-- The prime has polynomial bit length in the Section 9 parameter whenever
the number of variables, output degree, gate budget and exclusion bit length
are polynomially bounded in that parameter. -/
theorem polynomiallyBounded_tablePrimeExponent {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {k s e : ℕ → ℕ} (hv : PolynomiallyBounded fun n => Fintype.card (V n))
    (hk : PolynomiallyBounded k) (hs : PolynomiallyBounded s) (he : PolynomiallyBounded e) :
    PolynomiallyBounded fun n => tablePrimeExponent (V n) (k n) (s n) (e n) := by
  have ht := (hv.add hs).add (.const 1)
  have hh := ((ht.mul hv).add (((hk.add (.const 1)).pow 2).mul (ht.pow 3))).of_le
    (fun n => parameter_count_le (V n) (k n) (s n))
  have h2 := (PolynomiallyBounded.const 2).mul hk
  have hd := h2.add (.const 1)
  have hb := (h2.add (ht.mul h2)).add (hv.mul (hk.add (.const 1)))
  exact polynomiallyBounded_perron_primeExponent hh hd.clog hb.clog he.clog

/-- A single polynomial bounds the prime bit length for all parse tables whose
individual numeric parameters are at most `M`. The table may be chosen
nonuniformly, and the sizes `M` need not run through all natural numbers. -/
theorem exists_uniform_tablePrimeExponent_bound :
    ∃ A C : ℕ, ∀ (V : Type*) [Fintype V] (k s e M : ℕ),
      Fintype.card V ≤ M → k ≤ M → s ≤ M → e ≤ M → tablePrimeExponent V k s e ≤ A * (M + 1) ^ C := by
  let states (M : ℕ) := M + M + 1
  let count (M : ℕ) := states M * M + (M + 1) ^ 2 * states M ^ 3
  let degree (M : ℕ) := 2 * M + 1
  let cost (M : ℕ) := primeExponent (count M) (degree M) (separatingDegree (count M) (degree M))
    (tableHeightExponent M M M) M
  have hi := PolynomiallyBounded.id
  have hs := (hi.add hi).add (.const 1)
  have hh := (hs.mul hi).add (((hi.add (.const 1)).pow 2).mul (hs.pow 3))
  have ht := (PolynomiallyBounded.const 2).mul hi
  have hcost : PolynomiallyBounded cost := polynomiallyBounded_perron_primeExponent hh
    (ht.add (.const 1)).clog ((ht.add (hs.mul ht)).add (hi.mul (hi.add (.const 1)))).clog hi.clog
  obtain ⟨A, C, hAC⟩ := hcost.exists_global_bound
  refine ⟨A, C, fun V _ k s e M hv hk hs he => LE.le.trans ?_ (hAC M)⟩
  let h := Fintype.card (GrammarLabel V (State V s) (k + 1))
  have hcard : h ≤ count M := (parameter_count_le V k s).trans (by dsimp [count, states]; gcongr)
  have hdeg : 2 * k + 1 ≤ degree M := by dsimp [degree]; omega
  have hsep : separatingDegree h (2 * k + 1) ≤ separatingDegree (count M) (degree M) := by
    dsimp [separatingDegree, RadicalCertificate.perronSimplexBound, RadicalCertificate.perronRadius]
    gcongr
    omega
  have hheight : tableHeightExponent (Fintype.card V) k s ≤ tableHeightExponent M M M := by
    dsimp [tableHeightExponent]
    gcongr
  change primeExponent h (2 * k + 1) (separatingDegree h (2 * k + 1)) _ _ ≤ _
  dsimp only [cost, primeExponent]
  gcongr

end ParseTable

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResiduePinsPolynomial

/-! # Residue pins for an ordinary input polynomial

This is the coefficient indexing of (10.1): a monomial of the input polynomial has
zero exponent of the Laurent parameter. Its matrix is weighted by the coefficient
of that monomial. The degree bound on the complete polynomial supplies all coordinate
bounds needed by the finite test space.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox Module Matrix
open scoped Matrix BigOperators Classical

variable {σ ι β E κ : Type*} [Field E] [Field κ] [Fintype σ] [Fintype ι] [Fintype β]

/-- The exponents of an ordinary polynomial in the mixed chart. -/
def polynomialIndex : (σ →₀ ℕ) →+ ((σ → ℕ) × ℤ) where
  toFun d := (d, 0)
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

/-- Embed a polynomial in the chart with no dependence on the invertible parameter. -/
noncomputable def polynomialChart : MvPolynomial σ E →+* Mixed σ E :=
  AddMonoidAlgebra.mapDomainRingHom E polynomialIndex

/-- Evaluating an ordinary polynomial in the chart agrees with formal polynomial evaluation. -/
theorem polynomialChart_eval {A : Type*} [CommRing A] (φ : E →+* A) (x : σ → A)
    (t : Aˣ) : (mixedEval φ x t).comp polynomialChart = MvPolynomial.eval₂Hom φ x := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [MvPolynomial.eval₂Hom_C]
    change mixedEval φ x t (AddMonoidAlgebra.mapDomain polynomialIndex (.single 0 c)) = φ c
    rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
    simp
  · intro i
    rw [MvPolynomial.eval₂Hom_X']
    change mixedEval φ x t (AddMonoidAlgebra.mapDomain polynomialIndex
      (.single (Finsupp.single i 1) 1)) = x i
    rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
    simp only [polynomialIndex, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_one, one_mul,
      zpow_zero, Units.val_one]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [Finsupp.single_eq_of_ne hj]
    · simp

/-- The eigenvector identity for every degree-bounded ordinary polynomial regular at the
branch with value in the prime field. The matrix indices on the left are its own monomials. -/
theorem polynomial_eigenvector (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E]
    [Algebra (ZMod p) κ] [CharP κ p] [PerfectRing κ p]
    (φ : E →+* LaurentSeries κ) (x : σ → LaurentSeries κ) (t : (LaurentSeries κ)ˣ)
    (η₀ : LaurentSeries κ) (B : Basis β (ZMod p) E) (L u : ℕ) (hq : 2 ≤ p ^ u)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E)
    (hCartier : CartierCompatibility p φ x t η₀ u g root)
    (A : MvPolynomial σ E) (hL : A.totalDegree ≤ L) (z : ZMod p)
    (hregular : 0 ≤ (MvPolynomial.eval₂ φ x A).order)
    (hvalue : (MvPolynomial.eval₂ φ x A).coeff 0 = algebraMap (ZMod p) κ z)
    (hpole : ∀ i : Index β σ (radius L (∑ j, (g j).totalDegree)),
      -((p ^ u : ℕ) : ℤ) ≤ (evaluate φ x t (test B i) * η₀).order) :
    let H := radius L (∑ j, (g j).totalDegree)
    let Ω := pin B H (testFunctional p φ x t η₀)
    (∑ μ ∈ A.support,
      weights B H (p ^ u) (by omega) g root (mixedIndex (polynomialIndex μ)) (A.coeff μ)) *ᵥ Ω =
        z • Ω := by
  let H := radius L (∑ j, (g j).totalDegree)
  let F := mixedToLaurent (polynomialChart A)
  let I := mixedIndex.comp (polynomialIndex (σ := σ))
  have hcoeff : F.coeff = A.coeff.mapDomain I := by
    change (A.coeff.mapDomain polynomialIndex).mapDomain mixedIndex = _
    exact Finsupp.mapDomain_comp.symm
  have hb (d : Exponent σ) (hd : d ∈ F.coeff.support) :
      d none = 0 ∧ ∀ i, 0 ≤ d (some i) ∧ d (some i) ≤ L := by
    rw [hcoeff] at hd
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hd)
    refine ⟨rfl, fun i => ⟨Int.natCast_nonneg _, ?_⟩⟩
    change (μ i : ℤ) ≤ (L : ℤ)
    exact_mod_cast (MvPolynomial.le_degreeOf_of_mem_support i hμ).trans
      ((A.degreeOf_le_totalDegree i).trans hL)
  have heval : evaluate φ x t F = MvPolynomial.eval₂ φ x A := by
    rw [show F = mixedToLaurent (polynomialChart A) from rfl, evaluate_embed]
    exact RingHom.congr_fun (polynomialChart_eval φ x t) A
  have he := eigenvector p φ x t η₀ B L u hq g root hCartier F z hb
    (heval ▸ hregular) (heval ▸ hvalue) hpole
  let W := weights B H (p ^ u) (by omega) g root
  have hs : F.coeff.sum (fun d c => W d c) = A.coeff.sum (fun μ a => W (I μ) a) := by
    rw [hcoeff]
    exact Finsupp.sum_mapDomain_index_addMonoidHom (fun d => (W d).toAddMonoidHom)
  change F.coeff.sum (fun d c => W d c) *ᵥ _ = _ at he
  rw [hs] at he
  exact he

end ResiduePins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseGenerator

/-! # Private bounded-loop generators for sparse cell records

Loop variables are lexical indices, with index zero for the innermost copy or lane.
The generator describes private instructions before their reads are expanded into unary.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro (Op)

/-- An integer expression over constants and enclosing loop counters. -/
inductive NatExpr where
  | lit (n : ℕ)
  | index (depth : ℕ)
  | add (a b : NatExpr)
  | mul (a b : NatExpr)
  | sub (a b : NatExpr)
  deriving DecidableEq

/-- Evaluate a generator address without reading any nondeterministic wire bits. -/
def NatExpr.eval (env : List ℕ) : NatExpr → ℕ
  | .lit n => n
  | .index i => env.getD i 0
  | .add a b => a.eval env + b.eval env
  | .mul a b => a.eval env * b.eval env
  | .sub a b => a.eval env - b.eval env

/-- Instructions in the private generator, with lexical bounds and addresses.
`bit` extracts a bit of an index or a parameter at expansion time. `fixed` emits
one instruction without inspecting the value bank. -/
inductive Stmt where
  | nil
  | fixed (op : Op)
  | read (address : NatExpr)
  | bit (value index : NatExpr)
  | seq (left right : Stmt)
  | loop (bound : NatExpr) (body : Stmt)
  | ifEq (a b : NatExpr) (yes no : Stmt)
  deriving DecidableEq

/-- Privately unfold the loops, emitting the elementary stack instructions in order. -/
def Stmt.expand (s : Stmt) (env : List ℕ) : List Op :=
  match s with
  | .nil => []
  | .fixed op => [op]
  | .read a => [.read (a.eval env)]
  | .bit v i => [.literal ((v.eval env).testBit (i.eval env))]
  | .seq a b => a.expand env ++ b.expand env
  | .loop bound body => (List.range (bound.eval env)).flatMap fun i => body.expand (i :: env)
  | .ifEq a b yes no => if a.eval env = b.eval env then yes.expand env else no.expand env

/-- Concatenate generator fragments without duplicating either branch of an iteration. -/
def sequence (fs : List Stmt) : Stmt := fs.foldr Stmt.seq .nil

/-- Concatenation emits each component's working bytecode consecutively. -/
theorem expand_sequence (fs : List Stmt) (env : List ℕ) :
    (sequence fs).expand env = fs.flatMap (fun s => s.expand env) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [sequence, Stmt.expand] at ih ⊢; exact ih

/-- Prefix framing used for natural-number fields in private generator literals. -/
def encodeNat (n : ℕ) : List Bool := n.bits.flatMap (fun b => [true, b]) ++ [false]

/-- Binary-tagged prefix representation of an address expression. -/
def NatExpr.code : NatExpr → List Bool
  | .lit n => [false, false, false] ++ encodeNat n
  | .index d => [false, false, true] ++ encodeNat d
  | .add a b => [false, true, false] ++ a.code ++ b.code
  | .mul a b => [false, true, true] ++ a.code ++ b.code
  | .sub a b => [true, false, false] ++ a.code ++ b.code

/-- Compact command encoding. A loop stores its body only once and uses binary
integer fields in read offsets, including offsets of fixed read instructions. -/
def Stmt.code : Stmt → List Bool
  | .nil => [false, false, false]
  | .fixed (.read k) => [false, true, false] ++ (NatExpr.lit k).code
  | .fixed op => [false, false, true] ++ op.bits
  | .read a => [false, true, false] ++ a.code
  | .bit a b => [false, true, true] ++ a.code ++ b.code
  | .seq a b => [true, false, false] ++ a.code ++ b.code
  | .loop n body => [true, false, true] ++ n.code ++ body.code
  | .ifEq a b yes no => [true, true, false] ++ a.code ++ b.code ++ yes.code ++ no.code

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenAdaptiveTree

/-!
# The actual adaptive K-ary history tree inside one shortening epoch

Each node stores its K distinct predecessor histories and its new joint
profile. For an arbitrary tuple of initial packs the histories are finite.
The associated numerical batch is indexed by these same nodes and keeps
the exact predecessor projections used in the tensor expansion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Packing Finset
open scoped Classical

universe u

/-- The ordered original leaves of a single depth-n node. -/
def Leaves (k : ℕ) (A : Type u) : ℕ → Type u
  | 0 => A
  | n+1 => Fin k → Leaves k A n

/-- Public free ports after n stages, with each child's indices kept distinct. -/
def Port (k : ℕ) (P : Type) : ℕ → Type
  | 0 => P
  | n+1 => Fin k × Port k P n

/-- The bit width of a free port is inherited from its original leaf. -/
def width {P : Type} (bits : P → ℕ) (k : ℕ) : (n : ℕ) → Port k P n → ℕ
  | 0 => bits
  | n+1 => fun p => width bits k n p.2

/-- The independent tensor product of the given K^n input packs. -/
def parallelLeaves {D k : ℕ} {P : Type} {bits : P → ℕ} {R A : Type*}
    (leaf : A → Pack D P bits R) : (n : ℕ) → Leaves k A n → Pack D (Port k P n) (width bits k n) R
  | 0, x => leaf x
  | n+1, x => parallelPacks (fun i => parallelLeaves leaf n (x i))

/-- One bounded-height family of adaptive profile choices on the actual
child states. No stage is requested beyond the final round. -/
structure System (k b : ℕ) (A : ℕ → Type u) where
  /-- Profile enumeration and output state of a step after its inputs are known. -/
  choose : ∀ n, n < b → (Fin k → A n) → ProfileSum (A (n+1))

/-- A node history names a physical state at its stage. The set of all
possible starting states may be infinite; each fixed input tuple has
only finitely many attainable histories. -/
structure Layer (A : Type u) where
  /-- History and its initial leaf names. -/
  Name : Type u
  /-- The chosen output state. -/
  state : Name → A

namespace System

variable {k b : ℕ} {A : ℕ → Type u} (S : System k b A)

/-- Nodes store predecessor names and the attained profile of their actual child states. -/
def layer : (j : ℕ) → Layer (A j)
  | 0 => ⟨A 0,id⟩
  | n+1 =>
    let old := layer n
    { Name := Σ c : Fin k → old.Name, Σ h : PLift (n < b), (S.choose n h.down (fun i => old.state (c i))).Index
      state := fun z => (S.choose n z.2.1.down (fun i => old.state (z.1 i))).term z.2.2 }

/-- The true predecessor projections and measured state quantities give
the numerical Batch for the finite-stage recurrence. -/
def batch (W X : ∀ n, A n → ℝ) : Batch k where
  Packs := fun n => (S.layer n).Name
  child := fun p => p.1
  length := fun {n} p => W n ((S.layer n).state p)
  concentration := fun {n} p => X n ((S.layer n).state p)

/-- Lift a fixed parent profile into the global node history above the
specified child histories, retaining all those histories. -/
def nextNames (j : ℕ) (hj : j < b) (c : Fin k → (S.layer j).Name) : ProfileSum (S.layer (j+1)).Name :=
  let p := S.choose j hj (fun i => (S.layer j).state (c i))
  ⟨p.Index,p.finite,fun q => ⟨c,⟨⟨hj⟩,q⟩⟩⟩

/-- All attainable histories above an arbitrary fixed tuple of original
leaf states. Distinct profile choices retain separate summands. -/
def histories : (n : ℕ) → n ≤ b → Leaves k (A 0) n → ProfileSum (S.layer n).Name
  | 0, _, a => ⟨PUnit,inferInstance,fun _ => a⟩
  | n+1, hn, a => combineProfiles (fun i => histories n (by omega) (a i)) (S.nextNames n (by omega))

variable {D : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} [CommSemiring R]
variable (pack : ∀ n, A n → Pack D (Port k P n) (width bits k n) R)

/-- A pointwise tensor identity on the concrete K child packs for each
attained next-stage profile. -/
def Exact : Prop :=
  ∀ j (hj : j < b) (c : Fin k → A j) (x : Ports (width bits k (j+1))),
    (parallelPacks (fun i => pack j (c i))).tensor x =
      ∑ q, (pack (j+1) ((S.choose j hj c).term q)).tensor x

set_option maxHeartbeats 1200000 in
/-- For every arbitrary input leaf tuple, the sum on the actual dependent
profile histories gives its full independent tensor product. -/
theorem tensor_histories (exact : S.Exact pack) (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (x : Ports (width bits k n)) :
    (parallelLeaves (pack 0) n a).tensor x =
      ∑ q, (pack n ((S.layer n).state ((S.histories n hn a).term q))).tensor x := by
  induction n with
  | zero =>
    exact (Fintype.sum_unique (fun _ : PUnit => (pack 0 a).tensor x)).symm
  | succ n ih =>
    let H := fun i : Fin k => S.histories n (by omega) (a i)
    let z := fun (i : Fin k) (t : (H i).Index) => (S.layer n).state ((H i).term t)
    refine (Network.parallel_value (fun i => (parallelLeaves (pack 0) n (a i)).layout)
      (fun i => (parallelLeaves (pack 0) n (a i)).table) x).trans ?_
    trans ∏ i : Fin k, ∑ h : (H i).Index, (pack n (z i h)).tensor (fun p => x (i,p))
    · exact prod_congr rfl fun i _ => ih (by omega) (a i) (fun p => x (i,p))
    rw [Fintype.prod_sum]
    change _ = ∑ y : Σ c : ∀ i, (H i).Index, (S.choose n (by omega) (fun i => z i (c i))).Index,
      (pack (n+1) ((S.choose n (by omega) (fun i => z i (y.1 i))).term y.2)).tensor x
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro c _
    exact (Network.parallel_value (fun i => (pack n (z i (c i))).layout)
      (fun i => (pack n (z i (c i))).table) x).symm.trans (exact n (by omega) (fun i => z i (c i)) x)

end System
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverFrameProducts

/-!
# Independently moving the factors of the product host

The discrete law consists of genuine atoms at the images of a starting frame
under finite rational words. Its weak convergence is uniform in starting
frames. The product of independently sampled words converges weakly to the
product Haar law, which gives a simultaneous estimate on any finite collection
of continuity bins in the full product space.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open BoundedContinuousFunction Filter Finset Set MeasureTheory
open scoped Topology ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]
    [MeasurableSpace (Cosets Γ)]

/-- The finite atomic measure of rational motions of one specified frame. -/
noncomputable def wordLaw (n : ℕ) (x : G) : ProbabilityMeasure (Cosets Γ) :=
  ⟨∑ s : Samples (Cosets (intersection Γ z)) n,
      ENNReal.ofReal (weight _ n s) • Measure.dirac (coset Γ (motion (step Γ z) s.1 s.2 * x)),
    ⟨by
      have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
      simp only [Measure.finsetSum_apply, Measure.smul_apply, measure_univ,
        smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => Rat.cast_nonneg.mpr (weight_pos n s).le)]
      have hs : (∑ s : Samples (Cosets (intersection Γ z)) n, (weight _ n s : ℝ)) = 1 := by
        exact_mod_cast sum_weight (I := Cosets (intersection Γ z)) n
      rw [hs, ENNReal.ofReal_one]⟩⟩

variable [OpensMeasurableSpace (Cosets Γ)]

omit [IsTopologicalGroup G] in
/-- Integrating a continuous observable against the word law gives its rational sample mean. -/
theorem integral_wordLaw (f : Cosets Γ →ᵇ ℝ) (n : ℕ) (x : G) :
    (∫ u, f u ∂(wordLaw Γ z n x).toMeasure) = wordMean Γ z n x f := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  rw [wordLaw, ProbabilityMeasure.coe_mk, integral_finsetSum_measure]
  · simp only [wordMean, integral_smul_measure, integral_dirac' _ _ f.continuous.stronglyMeasurable,
      ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (weight_pos n _).le), smul_eq_mul]
  · intro s _
    exact (integrable_dirac' f.continuous.stronglyMeasurable (by simp)).smul_measure
      ENNReal.ofReal_ne_top

variable [CompactSpace (Cosets Γ)]
    (μ : Measure (Cosets Γ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

/-- Weak convergence even if the starting frame varies arbitrarily with the sample length. -/
theorem wordLaw_tendsto {Y : Type*} {l : Filter Y} {N : Y → ℕ} (x : Y → G)
    (hN : Tendsto N l atTop)
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ y, operator Γ z f y ∂μ) = ∫ y, f y ∂μ)
    (hd : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G)) :
    Tendsto (fun y => wordLaw Γ z (N y) (x y)) l (𝓝 μ.toProbabilityMeasure) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp only [integral_wordLaw, ← mean_eq_wordMean]
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hN (Metric.tendsto_nhds.mp (frame_means_tendsto Γ z μ hμ hd f) ε hε)] with y hy
  exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist
    (f := CoverFrameMixing.mean (operator Γ z) f (N y)) (g := const _ (∫ u, f u ∂μ))
    (coset Γ (x y))) hy

/-- Independent samples in all the factors of a product host. -/
noncomputable def productLaw {I : Type*} [Fintype I] (n : ℕ) (x : I → G) :
    ProbabilityMeasure (I → Cosets Γ) :=
  ProbabilityMeasure.pi (α := fun _ : I => Cosets Γ) (fun i : I => wordLaw Γ z n (x i))

private theorem product_tendsto {I : Type*} [Fintype I]
    [SecondCountableTopology (Cosets Γ)] [TopologicalSpace.PseudoMetrizableSpace (Cosets Γ)]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ y, operator Γ z f y ∂μ) = ∫ y, f y ∂μ)
    (hd : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G)) :
    Tendsto (fun s : ℕ × (I → G) => productLaw Γ z s.1 s.2)
      ((atTop : Filter ℕ) ×ˢ (⊤ : Filter (I → G)))
      (𝓝 (ProbabilityMeasure.pi (α := fun _ : I => Cosets Γ) (fun _ : I => μ.toProbabilityMeasure))) := by
  let F := (atTop : Filter ℕ) ×ˢ (⊤ : Filter (I → G))
  have hcoord (i : I) : Tendsto (fun s : ℕ × (I → G) => wordLaw Γ z s.1 (s.2 i)) F
      (𝓝 μ.toProbabilityMeasure) :=
    wordLaw_tendsto Γ z μ (fun (s : ℕ × (I → G)) => s.2 i) tendsto_fst hμ hd
  have ht := tendsto_pi_nhds.mpr hcoord
  exact (ProbabilityMeasure.continuous_pi (α := fun _ : I => Cosets Γ)).continuousAt.tendsto.comp ht

/-- The joint error in any finite collection of product bins is uniformly small,
including bins that couple several coordinates. The product law corresponds
to independent choices for all the surface factors. -/
theorem product_bin_estimate {I J : Type*} [Fintype I] [Finite J]
    [SecondCountableTopology (Cosets Γ)] [TopologicalSpace.PseudoMetrizableSpace (Cosets Γ)]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ y, operator Γ z f y ∂μ) = ∫ y, f y ∂μ)
    (hd : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G))
    (B : J → Set (I → Cosets Γ)) (hB : ∀ j, (Measure.pi (fun _ : I => μ)) (frontier (B j)) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j (x : I → G),
      |(productLaw Γ z n x).toMeasure.real (B j) -
        (Measure.pi (fun _ : I => μ)).real (B j)| < ε := by
  rw [Filter.eventually_all]
  intro j
  let L := (atTop : Filter ℕ) ×ˢ (⊤ : Filter (I → G))
  let target := ProbabilityMeasure.pi (α := fun _ : I => Cosets Γ) (fun _ : I => μ.toProbabilityMeasure)
  let law (s : ℕ × (I → G)) := productLaw Γ z s.1 s.2
  have ht : Tendsto law L (𝓝 target) :=
    product_tendsto Γ z μ hμ hd
  have he := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht (hB j)
  have hr := (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp he
  have hab := Metric.tendsto_nhds.mp hr ε hε
  change {s : ℕ × (I → G) | dist ((law s).toMeasure (B j)).toReal (target.toMeasure (B j)).toReal < ε} ∈ L at hab
  exact (Filter.mem_prod_top.mp hab : ∀ᶠ n in atTop, ∀ x,
    dist ((law (n,x)).toMeasure (B j)).toReal (target.toMeasure (B j)).toReal < ε)

end Hecke

end BorderVNP
end Computability
end OAI

end
