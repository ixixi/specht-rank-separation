module

public import SpechtRankSeparation.Rank
public import SpechtRankSeparation.BlockBasis
public import SpechtRankSeparation.BlockPrice

/-! The invariant flag for all two-row shapes. Its length can be zero.
Only the spanning assertion uses the Kronecker coefficient. -/
@[expose] public section
noncomputable section
open Finset Module
namespace SpechtRankSeparation.Outside
open Pools Split
variable {N t J : ℕ}

def length (N t : ℕ) := t/2+1 - ((3*t-N+1)/2)

theorem length_iff : J < length N t ↔
    2*J ≤ t ∧ 2*t+2*J ≤ N ∧ (2*t+2*J = N → t%2 = 0) := by
  unfold length
  omega

theorem stable (h : 3*t ≤ N) : length N t = t/2+1 := by unfold length; omega

def fourCoeff (s : Finset (Fin 4)) : ℤ :=
  if s.card = 2 then if s = {0,3} ∨ s = {1,2} then -2 else 1 else 0

set_option maxRecDepth 4096 in
theorem four_down (s : Finset (Fin 4)) : ∑ i ∈ sᶜ, fourCoeff (insert i s) = 0 := by
  have h : ∀ s : Finset (Fin 4), ∑ i ∈ sᶜ, fourCoeff (insert i s) = 0 := by decide +kernel
  exact h s

def four : Harmonic 4 2 :=
  ⟨fun s => fourCoeff s,by
    constructor
    · intro s hs
      simp [fourCoeff,hs]
    · funext s
      simp only [down,Pi.zero_apply]
      exact_mod_cast four_down s⟩

theorem four_eval : F 4 2 0 four four four = -12 := by
  have h : ∑ s ∈ (univ : Finset (Fin 4)).powersetCard 2,
      fourCoeff s * fourCoeff s * fourCoeff s = -12 := by decide +kernel
  rw [Pivot.diagonal_form]
  simp only [four]
  exact_mod_cast h

theorem diagonal (hn : 2*t ≤ N) (hp : 2*t = N → t%2 = 0) :
    ∃ x : Harmonic N t, F N t 0 x x x ≠ 0 := by
  induction t using Nat.strong_induction_on generalizing N with
  | h t ih =>
    by_cases h : 3*t ≤ N
    · exact diagonal_nonzero h
    have ht : 2 ≤ t := by omega
    obtain ⟨x,hx⟩ := ih (t-2) (by omega) (N := N-4) (by omega) (by omega)
    let e := (finCongr (by omega : N = 4+(N-4))).trans finSumFinEquiv.symm
    refine ⟨join e (by omega : t = 2+(t-2)) four x,?_⟩
    rw [join_F]
    simp [four_eval,hx]

theorem nonzero {c : ℕ → ℂ} (hj : J < length N t) (hc : c J ≠ 0) : T N t J c ≠ 0 := by
  obtain ⟨hj,hn,hp⟩ := length_iff.mp hj
  obtain ⟨x,y,z,h⟩ := Active.padding J
  obtain ⟨u,hu⟩ := diagonal (show 2*(t-2*J) ≤ N-6*J by omega) (by omega)
  let e := (finCongr (by omega : N = 6*J+(N-6*J))).trans finSumFinEquiv.symm
  have hT := join_T e (by omega : t = 2*J+(t-2*J)) x y z u u u c (J := J)
    (fun i hi => by simp [h,hi.ne])
  intro he
  simp [he,h,hc,hu] at hT

def basisTerm (N t : ℕ) (i : Fin (length N t)) : Invariants N t :=
  invariantF N t ⟨i,by have := (length_iff.mp i.isLt).1; omega⟩

theorem truncate {c : Fin (length N t) → ℂ} {i : Fin (length N t)} (hi : c i ≠ 0) :
    ∃ (j : ℕ) (d : ℕ → ℂ), j < length N t ∧ d j ≠ 0 ∧
      (∑ k, c k • basisTerm N t k).val = T N t j d := by
  classical
  let s := univ.filter fun k => c k ≠ 0
  have hs : s.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let m := s.max' hs
  let d : ℕ → ℂ := fun k => if h : k < length N t then c ⟨k,h⟩ else 0
  have hdm : d m ≠ 0 := by
    have : c m ≠ 0 := (mem_filter.mp (s.max'_mem hs)).2
    simpa only [d,dite_eq_left m.isLt] using this
  refine ⟨m,d,m.isLt,hdm,?_⟩
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul_of_tower, basisTerm, invariantF]
  let f : ℕ → CForm N t := fun k => d k • F N t k
  have he : ∑ k, c k • F N t k.val = ∑ k ∈ range (length N t), f k := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro k _
    simp only [f,d,dite_eq_left k.isLt]
  have hsub : ∑ k ∈ range (m.val+1), f k = ∑ k ∈ range (length N t), f k := by
    apply sum_subset (range_mono (by omega))
    intro k hk hk'
    have hk₀ := mem_range.mp hk
    have hzero : c ⟨k,hk₀⟩ = 0 := by
      by_contra h
      have hle : (⟨k,hk₀⟩ : Fin (length N t)) ≤ m :=
        s.le_max' _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      exact hk' (mem_range.mpr (Nat.lt_succ_of_le hle))
    simp only [f,d,dite_eq_left hk₀,hzero,zero_smul]
  rw [he,← hsub]
  funext x y z
  simp [f,T,Finset.sum_apply]

theorem flag_independent : LinearIndependent ℂ (basisTerm N t) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra hi
  obtain ⟨j,d,hj,hd,he⟩ := truncate hi
  rw [hc] at he
  exact nonzero hj hd he.symm

theorem flag_complete (hd : Module.rank ℂ (Invariants N t) = length N t) :
    Submodule.span ℂ (Set.range (basisTerm N t)) = ⊤ := by
  have : Module.Finite ℂ (Invariants N t) := Module.finite_of_rank_eq_nat hd
  have hd : finrank ℂ (Invariants N t) = length N t := by simpa [finrank] using congrArg Cardinal.toNat hd
  rcases (length N t).eq_zero_or_pos with h|h
  · have : Subsingleton (Invariants N t) := Module.finrank_zero_iff.mp (hd.trans h)
    exact top_unique fun f _ => by rw [Subsingleton.elim f 0]; exact Submodule.zero_mem _
  have : Nonempty (Fin (length N t)) := ⟨⟨0,h⟩⟩
  exact (flag_independent (N := N) (t := t)).span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin,hd])

theorem expand
    (hd : Module.rank ℂ (Invariants N t) = length N t) (f : Invariants N t) (hf : f ≠ 0) :
    ∃ j c, j < length N t ∧ c j ≠ 0 ∧ T N t j c = f.val := by
  have hm : f ∈ Submodule.span ℂ (Set.range (basisTerm N t)) := by rw [flag_complete hd]; simp
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
  have hi : ∃ i, c i ≠ 0 := by
    by_contra! h
    exact hf (by rw [← hc]; simp [h])
  obtain ⟨i,hi⟩ := hi
  obtain ⟨j,d,hj,hd,he⟩ := truncate hi
  exact ⟨j,d,hj,hd,he.symm.trans (congrArg Subtype.val hc)⟩



end SpechtRankSeparation.Outside
