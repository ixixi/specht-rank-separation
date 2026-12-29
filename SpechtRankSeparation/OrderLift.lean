module
public import SpechtRankSeparation.OrderCover

/-! Opposite pivot choices yield a triangular disjoint-union tensor
after correcting each receiver on a four-point-per-unit reserve. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.Order
open Bidir Pools Active Split Pivot Cube

variable {n r H : ℕ}

def Top (k : Finset (Fin n) → ℤ) (S : Finset (Fin n)) (x : Input n) (p : Prop) : Prop :=
  (p → x S = 1) ∧ (∀ A, x A ≠ 0 → p ∧ k S ≤ k A)

theorem top_left (S : Finset (Fin n)) (r : ℕ) :
    ∃ x : Harmonic n r, Top weight S x.val (S ∈ pivots r weight) := by
  by_cases h : S ∈ pivots r weight
  · obtain ⟨x,hx,hy⟩ := normalized h
    exact ⟨x,fun _ => hx,fun _ hv => ⟨h,hy _ hv⟩⟩
  · exact ⟨0,by simp [Top,h]⟩

theorem top_right (S : Finset (Fin n)) (r H : ℕ) :
    ∃ y : Input n, Hom r y ∧ down^[2*H+1] y = 0 ∧
      Top (-weight) S y (S ∈ reversePts n r (2*H)) := by
  classical
  by_cases h : S ∈ reversePts n r (2*H)
  · obtain ⟨x,hx,hk⟩ := (mem_filter.mp h).2
    let y : shortSpace n r (2*H) := (x.val S)⁻¹ • x
    have hd : (lower ^ (2*H+1)) y.val = 0 := y.property.2
    rw [Module.End.pow_apply] at hd
    refine ⟨y.val,fun s hs => y.property.1 s (by simp [hs]),hd,
      fun _ => by simp [y,hx],fun s hs => ⟨h,?_⟩⟩
    have h₀ : x.val s ≠ 0 := fun he => hs (by simp [y,he])
    simpa using hk s h₀
  · have hd : (lower ^ (2*H+1)) (0 : Input n) = 0 := map_zero _
    rw [Module.End.pow_apply] at hd
    exact ⟨0,by simp [Hom],hd,by simp [Top,h]⟩

theorem triangular {S U V : Finset (Fin n)} {x y z : Input n} {p q w : Prop}
    (hx : Hom (2*r) x) (hy : Hom r y) (hz : Hom r z)
    (hX : Top weight S x p) (hY : Top (-weight) U y q) (hZ : Top (-weight) V z w)
    (hu : U.card = r) (hv : V.card = r) :
    Lead (compatible S U V ∧ p ∧ q ∧ w) (-weight S + weight U + weight V) (total x y z) := by
  classical
  rw [total_sum hx hy hz]
  have key (a b : Finset (Fin n))
      (h : (if Disjoint a b then x (a ∪ b) * y b * z a else 0) ≠ 0)
      (hle : -weight S + weight U + weight V ≤ 0) :
      a = V ∧ b = U ∧ compatible S U V ∧ p ∧ q ∧ w := by
    by_cases hab : Disjoint a b
    · simp only [hab,↓reduceIte,mul_ne_zero_iff] at h
      obtain ⟨hp,h₁⟩ := hX.2 _ h.1.1
      obtain ⟨hq,h₂⟩ := hY.2 _ h.1.2
      obtain ⟨hw,h₃⟩ := hZ.2 _ h.2
      simp only [Pi.neg_apply,neg_le_neg_iff] at h₂ h₃
      have hw' : weight (a ∪ b) = weight a + weight b := sum_union hab
      have ha : a = V := weight_inj (by omega)
      have hb : b = U := weight_inj (by omega)
      have hS : S = a ∪ b := weight_inj (by omega)
      exact ⟨ha,hb,⟨by rw [← ha,← hb,union_comm b,hS],by rw [← ha,← hb]; exact hab.symm⟩,hp,hq,hw⟩
    · simp [hab] at h
  constructor
  · rintro ⟨⟨hs,hd⟩,hp,hq,hw⟩
    have he : weight S = weight U + weight V := by rw [hs]; exact sum_union hd
    have ht : -weight S + weight U + weight V = 0 := by omega
    refine ⟨ht,?_⟩
    rw [sum_eq_single_of_mem V (mem_powersetCard.mpr ⟨subset_univ _,hv⟩)]
    · rw [sum_eq_single_of_mem U (mem_powersetCard.mpr ⟨subset_univ _,hu⟩)]
      · rw [ite_eq_left hd.symm,union_comm V,← hs,hX.1 hp,hY.1 hq,hZ.1 hw,one_mul,one_mul]
      · intro b _ hb
        exact by_contra fun h => hb (key _ _ h ht.le).2.1
    · intro a _ ha
      exact sum_eq_zero fun _ _ => by_contra fun h => ha (key _ _ h ht.le).1
  · intro hs hw
    obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero hs
    obtain ⟨b,_,hb⟩ := exists_ne_zero_of_sum_ne_zero ha
    exact (key a b hb hw).2.2

theorem buffer (H : ℕ) :
    ∃ X : Harmonic (4*H) (2*H), ∃ Y Z : Harmonic (4*H) H, total X.val Y.val Z.val = 1 := by
  rw [show 4*H = 3*H+H by omega]
  obtain ⟨X,Y,Z,h⟩ := (Bidir.head Unit Unit Unit H).close
  exact ⟨X (),Y (),Z (),h () () ()⟩

theorem adjust (x : Harmonic n (2*r)) {y z : Input n}
    (hy : Hom r y) (hz : Hom r z)
    (dy : down^[2*H+1] y = 0) (dz : down^[2*H+1] z = 0)
    (X : Harmonic (4*H) (2*H)) (Y Z : Harmonic (4*H) H)
    (hbuf : total X.val Y.val Z.val = 1) :
    total (join finSumFinEquiv.symm (by omega : 2*(r+H)=2*r+2*H) x X).val
      (correct finSumFinEquiv.symm hy dy Y (by omega)).val
      (correct finSumFinEquiv.symm hz dz Z (by omega)).val = total x.val y z := by
  classical
  let e : Fin (n+4*H) ≃ Fin n ⊕ Fin (4*H) := finSumFinEquiv.symm
  let M := prod e x.val X.val
  let N := (correct e hy dy Y (by omega)).val
  let O := (correct e hz dz Z (by omega)).val
  have hh : Hom (2*(r+H)) M := by rw [mul_add]; exact prod_layer e x.property.1 X.property.1
  have eq : total M (prod e y Y.val) (prod e z Z.val) = total x.val y z := by
    rw [show M = _ from rfl,prod_total,hbuf,mul_one]
  refine Eq.trans ?_ eq
  apply sum_congr rfl
  rintro ⟨F,A,B,C⟩ _
  have key {v w : Input (n+4*H)} (hv : Hom (r+H) v) (hw : Hom (r+H) w)
      (bv : ∀ S, v S ≠ 0 → (split e S).1.card ≤ r)
      (bw : ∀ S, w S ≠ 0 → (split e S).1.card ≤ r)
      (h : raw M v w (F,A,B,C) ≠ 0) :
      F = ∅ ∧ C = ∅ ∧ (split e B).1.card = r ∧ (split e A).1.card = r := by
    obtain ⟨hf,hc,hab,h₁,h₂,h₃⟩ := sender_only hh hv hw h
    have he := Hom.exact x.property.1 (prod_ne h₁).1
    rw [split_union,card_union_of_disjoint ((split_disjoint e _ _).mp hab).1] at he
    have := bv _ h₂
    have := bw _ h₃
    exact ⟨hf,hc,by omega,by omega⟩
  by_cases hi : F = ∅ ∧ C = ∅ ∧ (split e B).1.card = r ∧ (split e A).1.card = r
  · obtain ⟨rfl,rfl,hb,ha⟩ := hi
    change raw M N O _ = _
    simp only [N,O,raw,empty_union,union_empty,correct_base e hy dy Y _ _ hb,
      correct_base e hz dz Z _ _ ha]
  · have hl := key (correct e hy dy Y (by omega)).property.1 (correct e hz dz Z (by omega)).property.1
      (correct_le _ _ _ _ _) (correct_le _ _ _ _ _)
    have hr := key (prod_layer e hy Y.property.1) (prod_layer e hz Z.property.1)
      (fun _ h => (hy.exact (prod_ne h).1).le) (fun _ h => (hz.exact (prod_ne h).1).le)
    exact (by_contra fun h => hi (hl h)).trans (by_contra fun h => hi (hr h)).symm

end SpechtRankSeparation.Order
