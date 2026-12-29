module

public import SpechtRankSeparation.ActiveSplit

/-! Pair pools with the two active parties on each edge. The three local
degrees in a pool need not agree. -/
@[expose] public section
noncomputable section
open Finset

namespace SpechtRankSeparation.Pools
open Split

variable {N m n r : ℕ}
abbrev Input (n : ℕ) := Cube.V (Fin n)

def vac (n : ℕ) : Harmonic n 0 :=
  ⟨fun s => if s = ∅ then 1 else 0, by
    constructor
    · intro s hs
      simp [show s ≠ ∅ by simpa using hs]
    · funext s
      simp [down]⟩

open scoped Classical in
def raw (x y z : Input N) (q : Quad N) : ℂ :=
  if good q then x (q.1 ∪ q.2.1 ∪ q.2.2.1) * y (q.1 ∪ q.2.2.1 ∪ q.2.2.2) *
    z (q.1 ∪ q.2.2.2 ∪ q.2.1) else 0

def total (x y z : Input N) : ℂ := ∑ q, raw x y z q

def NoTriple (x y z : Input N) : Prop := ∀ q, raw x y z q ≠ 0 → q.1 = ∅

theorem only_top (x y z : Harmonic N (2*r)) (h : NoTriple x.val y.val z.val)
    (j : ℕ) : F N (2*r) j x y z = if j = r then total x.val y.val z.val else 0 := by
  classical
  rw [F_as_sum,total,ite_sum_zero]
  apply sum_congr rfl
  rintro ⟨Z,A,B,C⟩ _
  change (if A.card = j then raw x.val y.val z.val (Z,A,B,C) else 0) = _
  by_cases hv : raw x.val y.val z.val (Z,A,B,C) = 0
  · simp [hv]
  have hz : Z = ∅ := h _ hv
  have hv' : term x y z (Z,A,B,C) ≠ 0 := hv
  unfold term at hv'
  split at hv'
  · rename_i hg
    have hdeg := value_degree x y z Z A B C hg hv'
    rw [hz,card_empty] at hdeg
    simp only [show A.card = r by omega,eq_comm (a := r) (b := j)]
  · exact False.elim (hv' rfl)

def prod (e : Fin N ≃ Fin m ⊕ Fin n) (x : Input m) (u : Input n) : Input N :=
  combine e (fun a b => x a * u b)

theorem prod_raw (e : Fin N ≃ Fin m ⊕ Fin n) (x y z : Input m) (u v w : Input n)
    (q : Quad N) :
    raw (prod e x u) (prod e y v) (prod e z w) q =
      raw x y z (splitQuad e q).1 * raw u v w (splitQuad e q).2 := by
  classical
  by_cases h : good q
  · obtain ⟨hl,hr⟩ := (split_good e q).mp h
    simp only [raw,h,hl,hr,↓reduceIte]
    simp only [prod,combine,split_union,splitQuad,Equiv.coe_fn_mk]
    ring
  · rw [split_good e q] at h
    unfold raw
    rw [split_good e q]
    rcases not_and_or.mp h with hl | hr <;> simp [*]

theorem prod_total (e : Fin N ≃ Fin m ⊕ Fin n) (x y z : Input m) (u v w : Input n) :
    total (prod e x u) (prod e y v) (prod e z w) = total x y z * total u v w := by
  let f (q : Quad m × Quad n) := raw x y z q.1 * raw u v w q.2
  calc
    _ = ∑ q : Quad N, f (splitQuad e q) := sum_congr rfl (fun q _ => prod_raw e x y z u v w q)
    _ = ∑ q, f q := (splitQuad e).sum_comp f
    _ = _ := by simp only [Fintype.sum_prod_type f,f,total,sum_mul]; simp only [mul_sum]

theorem prod_noTriple (e : Fin N ≃ Fin m ⊕ Fin n) {x y z : Input m} {u v w : Input n}
    (h : NoTriple x y z) (h' : NoTriple u v w) :
    NoTriple (prod e x u) (prod e y v) (prod e z w) := by
  intro q hq
  rw [prod_raw,mul_ne_zero_iff] at hq
  have h₁ : (split e q.1).1 = ∅ := h _ hq.1
  have h₂ : (split e q.1).2 = ∅ := h' _ hq.2
  have hc := split_card e q.1
  rw [h₁,h₂,card_empty] at hc
  exact card_eq_zero.mp hc.symm

theorem raw_12 (x y : Input n) (Z A B C : Finset (Fin n)) :
    raw x y (vac n).val (Z,A,B,C) =
      if Z = ∅ then (if A = ∅ then (if C = ∅ then x B * y B else 0) else 0) else 0 := by
  classical
  by_cases hZ : Z = ∅
  · subst Z
    by_cases hA : A = ∅
    · subst A
      by_cases hC : C = ∅
      · subst C; simp [raw,good,vac]
      · simp [raw,vac,hC]
    · simp [raw,vac,hA]
  · simp [raw,vac,hZ]

theorem raw_23 (y z : Input n) (Z A B C : Finset (Fin n)) :
    raw (vac n).val y z (Z,A,B,C) =
      if Z = ∅ then (if A = ∅ then (if B = ∅ then y C * z C else 0) else 0) else 0 := by
  classical
  by_cases hZ : Z = ∅
  · subst Z
    by_cases hA : A = ∅
    · subst A
      by_cases hB : B = ∅
      · subst B; simp [raw,good,vac]
      · simp [raw,vac,hB]
    · simp [raw,vac,hA]
  · simp [raw,vac,hZ]

theorem raw_31 (z x : Input n) (Z A B C : Finset (Fin n)) :
    raw x (vac n).val z (Z,A,B,C) =
      if Z = ∅ then (if B = ∅ then (if C = ∅ then z A * x A else 0) else 0) else 0 := by
  classical
  by_cases hZ : Z = ∅
  · subst Z
    by_cases hB : B = ∅
    · subst B
      by_cases hC : C = ∅
      · subst C; simp [raw,good,vac,mul_comm]
      · simp [raw,vac,hC]
    · simp [raw,vac,hB]
  · simp [raw,vac,hZ]

theorem vac_12 (x y : Input n) :
    NoTriple x y (vac n).val ∧ total x y (vac n).val = Cube.dot x y := by
  constructor
  · rintro ⟨Z,A,B,C⟩ hv
    by_contra hz
    simp [raw_12,show Z ≠ ∅ from hz] at hv
  · simp [total,Fintype.sum_prod_type,raw_12,Cube.dot]

theorem vac_23 (y z : Input n) :
    NoTriple (vac n).val y z ∧ total (vac n).val y z = Cube.dot y z := by
  constructor
  · rintro ⟨Z,A,B,C⟩ hv
    by_contra hz
    simp [raw_23,show Z ≠ ∅ from hz] at hv
  · simp [total,Fintype.sum_prod_type,raw_23,Cube.dot]

theorem vac_31 (z x : Input n) :
    NoTriple x (vac n).val z ∧ total x (vac n).val z = Cube.dot z x := by
  constructor
  · rintro ⟨Z,A,B,C⟩ hv
    by_contra hz
    simp [raw_31,show Z ≠ ∅ from hz] at hv
  · simp [total,Fintype.sum_prod_type,raw_31,Cube.dot]

open Module

def pairingH (n r : ℕ) : Harmonic n r →ₗ[ℂ] Dual ℂ (Harmonic n r) where
  toFun x := (Cube.dot x.val).domRestrict (Harmonic n r)
  map_add' _ _ := by
    apply LinearMap.ext
    intro z
    simp [LinearMap.domRestrict_apply,Cube.dot,add_mul,sum_add_distrib]
  map_smul' _ _ := by
    apply LinearMap.ext
    intro z
    simp [LinearMap.domRestrict_apply,Cube.dot,mul_assoc,mul_sum]

def bar (x : Harmonic n r) : Harmonic n r :=
  ⟨fun s => starRingEnd ℂ (x.val s), by
    constructor
    · intro s hs
      simp [x.property.1 s hs]
    · funext s
      have h := congrFun x.property.2 s
      change down x.val s = 0 at h
      simp only [down,← map_sum,Pi.zero_apply]
      rw [show ∑ i ∈ sᶜ, x.val (insert i s) = 0 from h,map_zero]⟩

theorem pairingH_onto (n r : ℕ) : Function.Surjective (pairingH n r) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have h : ∑ s, x.val s * starRingEnd ℂ (x.val s) = 0 :=
    LinearMap.congr_fun (show pairingH n r x = 0 from hx) (bar x)
  have hr : ∑ s, Complex.normSq (x.val s) = 0 := by
    apply Complex.ofReal_eq_zero.mp
    simp only [Complex.mul_conj] at h
    change Complex.ofRealHom _ = 0
    rw [map_sum]
    exact h
  apply Subtype.ext
  funext s
  exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun s _ => Complex.normSq_nonneg (x.val s))).mp hr s (mem_univ _))

theorem paired_bases (hr : 1 ≤ r) (hn : 2*r ≤ n) :
    ∃ X Y : Fin (d n r) → Harmonic n r, ∀ i j,
      Cube.dot (X i).val (Y j).val = if i = j then 1 else 0 := by
  let B := finBasisOfFinrankEq ℂ (Harmonic n r) (finrank_harmonic hr hn)
  have hh := fun i => pairingH_onto n r (B.coord i)
  refine ⟨fun i => Classical.choose (hh i), B, ?_⟩
  intro i j
  change pairingH n r (Classical.choose (hh i)) (B j) = _
  rw [Classical.choose_spec (hh i), Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
  simp [eq_comm]

def splitThree (n : ℕ) : Fin (3*n) ≃ Fin n ⊕ Fin (n+n) :=
  (finCongr (by omega : 3*n = n+(n+n))).trans finSumFinEquiv.symm

def triple {a b c k : ℕ} (h : k = a+(b+c)) (x : Harmonic n a) (y : Harmonic n b)
    (z : Harmonic n c) : Harmonic (3*n) k :=
  join (splitThree n) h x (join finSumFinEquiv.symm rfl y z)

theorem pair_formula (x₁ x₂ y₂ y₃ z₃ z₁ : Harmonic n r) (j : ℕ) :
    F (3*n) (2*r) j
      (triple (by omega : 2*r = r+(r+0)) x₁ x₂ (vac n))
      (triple (by omega : 2*r = 0+(r+r)) (vac n) y₂ y₃)
      (triple (by omega : 2*r = r+(0+r)) z₁ (vac n) z₃) =
    if j = r then Cube.dot z₁.val x₁.val *
      (Cube.dot x₂.val y₂.val * Cube.dot y₃.val z₃.val) else 0 := by
  obtain ⟨h₁,f₁⟩ := vac_31 z₁.val x₁.val
  obtain ⟨h₂,f₂⟩ := vac_12 x₂.val y₂.val
  obtain ⟨h₃,f₃⟩ := vac_23 y₃.val z₃.val
  have H := prod_noTriple (splitThree n) h₁ (prod_noTriple finSumFinEquiv.symm h₂ h₃)
  rw [only_top _ _ _ H]
  change (if j = r then total
    (prod (splitThree n) x₁.val (prod finSumFinEquiv.symm x₂.val (vac n).val))
    (prod (splitThree n) (vac n).val (prod finSumFinEquiv.symm y₂.val y₃.val))
    (prod (splitThree n) z₁.val (prod finSumFinEquiv.symm (vac n).val z₃.val)) else 0) = _
  rw [prod_total,prod_total,f₁,f₂,f₃]

end SpechtRankSeparation.Pools

namespace SpechtRankSeparation
open Pools

def MM (m : ℕ) (ab bc ca : Fin m × Fin m) : ℂ :=
  if ab.1=ca.2 ∧ ab.2=bc.1 ∧ bc.2=ca.1 then 1 else 0

theorem three_pools {u J : ℕ} (hJ : 1 ≤ J) (hu : 2*J ≤ u) :
    ∃ X Y Z : Fin (d u J) × Fin (d u J) → Harmonic (3*u) (2*J),
      (∀ i < J, ∀ ab bc ca, F (3*u) (2*J) i (X ab) (Y bc) (Z ca) = 0) ∧
      ∀ ab bc ca, F (3*u) (2*J) J (X ab) (Y bc) (Z ca) = MM (d u J) ab bc ca := by
  obtain ⟨P,Q,h⟩ := paired_bases hJ hu
  refine ⟨fun ab => triple (by omega : 2*J = J+(J+0)) (Q ab.1) (P ab.2) (vac u),
    fun bc => triple (by omega : 2*J = 0+(J+J)) (vac u) (Q bc.1) (P bc.2),
    fun ca => triple (by omega : 2*J = J+(0+J)) (P ca.2) (vac u) (Q ca.1), ?_, ?_⟩
  · intro i hi ab bc ca
    rw [pair_formula]
    simp [hi.ne]
  · intro ab bc ca
    rw [pair_formula,h,h,h]
    unfold MM
    split_ifs <;> grind

end SpechtRankSeparation
