module

public import SpechtRankSeparation.BoundaryPartition
public import SpechtRankSeparation.Polytabloid

/-! The norm identity and the exact sequence of consecutive subset layers. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.TwoRow
open Cube BoundaryWork

variable {N k : ℕ}

def conjVec (x : V (Fin N)) : V (Fin N) := fun s => starRingEnd ℂ (x s)

lemma adjoint (x y : V (Fin N)) : dot x (down y) = dot (up x) y :=
  DFunLike.congr_fun (dual_lower x) y

lemma symmetric (x y : V (Fin N)) : dot x y = dot y x := by
  simp only [dot,LinearMap.coe_mk,AddHom.coe_mk]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma hermitian (x : V (Fin N)) :
    dot (conjVec x) x = ((∑ s, Complex.normSq (x s) : ℝ) : ℂ) := by
  rw [symmetric]
  simp only [dot,conjVec,LinearMap.coe_mk,AddHom.coe_mk,Complex.mul_conj,Complex.ofReal_sum]

lemma commute_vec (x : Layer N k) :
    down (up x.val) - up (down x.val) = ((N:ℂ) - 2*k) • x.val := by
  funext s
  rw [Pi.sub_apply,commute,Fintype.card_fin,Pi.smul_apply,smul_eq_mul]
  by_cases h : s.card = k
  · rw [h]
  rw [layer_hom x s h,mul_zero,mul_zero]

/-- Hermitian proof of injectivity, valid also on layer zero. -/
theorem energy (x : Layer N k) :
    ∑ s, Complex.normSq (up x.val s) = (∑ s, Complex.normSq (down x.val s)) +
      ((N:ℝ) - 2*k) * ∑ s, Complex.normSq (x.val s) := by
  have hu : up (conjVec x.val) = conjVec (up x.val) := by
    funext s; simp [up,conjVec]
  have hd : down (conjVec x.val) = conjVec (down x.val) := by
    funext s; simp [down,conjVec]
  have he := congrArg (dot (conjVec x.val)) (commute_vec x)
  rw [map_sub,adjoint,hu,symmetric (conjVec x.val) (up _),← adjoint (down x.val),hd,symmetric (down _),map_smul,
    smul_eq_mul,hermitian,hermitian,hermitian] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_natCast,Complex.ofReal_ofNat]
  exact (sub_eq_iff_eq_add'.mp he)

lemma DU_mem (x : Layer N k) :
    down (up x.val) ∈ coord ((univ : Finset (Fin N)).powersetCard k) := by
  intro s hs
  have h : s.card ≠ k := fun hc => hs (mem_powersetCard.mpr ⟨subset_univ _,hc⟩)
  exact Active.lower_support (up_layer x.val (layer_hom x)) 1 s (by omega)

def DU (N k : ℕ) : Layer N k →ₗ[ℂ] Layer N k :=
  ((lower.comp raise).comp (coord ((univ : Finset (Fin N)).powersetCard k)).subtype).codRestrict
    (coord (univ.powersetCard k)) DU_mem

lemma DU_injective (hk : 2*k < N) : Function.Injective (DU N k) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hzero : down (up x.val) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
  have he := commute_vec x
  rw [hzero,zero_sub,neg_eq_iff_eq_neg] at he
  have h : ∀ s ⊆ (univ : Finset (Fin N)), s.card = k →
      up (downOn univ x.val) s = -((N-2*k:ℕ):ℂ) * x.val s := by
    intro s _ _
    change up (down x.val) s = _
    rw [he,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_sub hk.le,Nat.cast_mul,Nat.cast_ofNat,
      neg_mul]
  apply Subtype.ext
  funext s
  by_cases hs : s.card = k
  · exact no_negative_eigen x.val (by simpa using hk.le : 2*k ≤ (univ : Finset (Fin N)).card)
      (Nat.sub_pos_of_lt hk) h s (subset_univ s) hs
  exact layer_hom x s hs

theorem lowering_onto (hk : 2*k < N) (y : Layer N k) :
    ∃ x : Layer N (k+1), down x.val = y.val := by
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    rfl).mp (DU_injective hk) y
  have hv : up x.val ∈ coord (univ.powersetCard (k+1)) :=
    fun s hs => up_layer x.val (layer_hom x) s
      (fun hc => hs (mem_powersetCard.mpr ⟨subset_univ _,hc⟩))
  exact ⟨⟨_,hv⟩,congrArg Subtype.val hx⟩

end SpechtRankSeparation.TwoRow
