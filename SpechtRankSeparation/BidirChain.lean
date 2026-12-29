module

public import SpechtRankSeparation.BidirCut

/-! Build a chain one layer at a time. The prefix has already absorbed all
receiver corrections; the sender is a function of an arbitrary harmonic suffix.
The suffix does not need to factor. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.Bidir
open Split Pools Cube Active

variable {m n N a d s t r h i k k' : ℕ} {A B C : Type}

def Chain (m t k : ℕ) (T : A → B → C → ℂ) : Prop :=
  ∃ Y : B → Harmonic m t, ∃ Z : C → Harmonic m t,
  ∀ {N n s : ℕ} (e : Fin N ≃ Fin m ⊕ Fin n) (x : Harmonic n (2*s)), 4*s+k ≤ n →
  ∀ j, ∃ X : Harmonic N (2*(t+s)),
    (∀ S, X.val S ≠ 0 → ∃ U ⊆ (split e S).2, x.val U ≠ 0) ∧
    ∀ b c {u v : Input n}, Hom s u → Hom s v →
       total X.val (prod e (Y b).val u) (prod e (Z c).val v) = T j b c * total x.val u v

theorem empty_total (m : ℕ) : total (vac m).val (vac m).val (vac m).val = 1 := by
  rw [(vac_12 _ _).2]
  simp [dot,vac]

theorem start (A B C : Type) : Chain 0 0 0 (fun (_ : A) (_ : B) (_ : C) => 1) := by
  refine ⟨fun _ => vac 0,fun _ => vac 0,?_⟩
  intro N n s e x _ _
  refine ⟨join e (by omega) (vac 0) x,?_,?_⟩
  · intro S h
    exact ⟨_,Subset.rfl,(prod_ne (e := e) (x := (vac 0).val) (y := x.val) h).2⟩
  intro b c u v _ _
  rw [show (join e (by omega : 2*(0+s)=0+2*s) (vac 0) x).val = prod e (vac 0).val x.val by rfl,
    prod_total,empty_total]

theorem corr_factor (f : Fin N ≃ Fin n ⊕ Fin d) {x : Input n}
    (hx : Hom (2*r) x) (hd : down^[h+1] x = 0) (X : Harmonic d (2*s))
    (hy : 2*(2*s)+h ≤ d) {y z : Input n} {u v : Input d}
    (hb : Hom r y) (hc : Hom r z) (hu : Hom s u) (hv : Hom s v) :
    total (correct f hx hd X hy).val (prod f y u) (prod f z v) =
    total x y z * total X.val u v := by
  classical
  rw [← prod_total f]
  apply sum_congr rfl
  rintro ⟨O,A,B,C⟩ _
  have key {w : Input N} (hw : Hom (2*(r+s)) w)
      (H : raw w (prod f y u) (prod f z v) (O,A,B,C) ≠ 0) :
      (split f (O ∪ A ∪ B)).1.card = 2*r := by
    obtain ⟨hO,_,hab,_,hB,hA⟩ := sender_only hw (prod_layer f hb hu) (prod_layer f hc hv) H
    rw [hO,empty_union,split_union,card_union_of_disjoint ((split_disjoint f _ _).mp hab).1,
      hb.exact (prod_ne hB).1,hc.exact (prod_ne hA).1]
    omega
  by_cases H : (split f (O ∪ A ∪ B)).1.card = 2*r
  · simp only [raw,correct_base f hx hd X hy _ H]
  · have he : Hom (2*(r+s)) (correct f hx hd X hy).val := by
      rw [mul_add]; exact (correct f hx hd X hy).property.1
    have hp : Hom (2*(r+s)) (prod f x X.val) := by
      rw [mul_add]; exact prod_layer f hx X.property.1
    exact (by_contra fun hh => H (key he hh)).trans (by_contra fun hh => H (key hp hh)).symm

theorem Chain.extend {T : A → B → C → ℂ} (g : Chain m t k T)
    (e : Fin a ≃ Fin m ⊕ Fin n) (x : A → Input n) (y : B → Input n) (z : C → Input n)
    (hx : ∀ j, Hom (2*r) (x j)) (hy : ∀ j, Hom r (y j)) (hz : ∀ j, Hom r (z j))
    (dd : ∀ j, down^[h+1] (x j) = 0)
    (dy : ∀ j, down^[i+1] (y j) = 0) (dz : ∀ j, down^[i+1] (z j) = 0)
    (hp : 2*t+i ≤ m) (hk : h ≤ k') (hn : 4*r+k ≤ n+k') :
    Chain a (t+r) k' (fun j b c => T j b c * total (x j) (y b) (z c)) := by
  obtain ⟨Y,Z,G⟩ := g
  let U := fun b => correct (turn e) (hy b) (dy b) (Y b) hp
  let V := fun c => correct (turn e) (hz c) (dz c) (Z c) hp
  have he : r+t = t+r := by omega
  refine ⟨fun b => ⟨(U b).val,he ▸ (U b).property⟩,fun c => ⟨(V c).val,he ▸ (V c).property⟩,?_⟩
  intro N d s f X hd j
  let w := correct finSumFinEquiv.symm (hx j) (dd j) X (show 2*(2*s)+h ≤ d by omega)
  have eq : 2*r+2*s = 2*(r+s) := by omega
  let w' : Harmonic (n+d) (2*(r+s)) := ⟨w.val,eq ▸ w.property⟩
  obtain ⟨X',hm,ht⟩ := G (stretch e f) w' (by omega) j
  have eq' : 2*(t+(r+s)) = 2*(t+r+s) := by omega
  refine ⟨⟨X'.val,eq' ▸ X'.property⟩,?_,?_⟩
  · intro S hS
    obtain ⟨W,hW,hW'⟩ := hm S hS
    obtain ⟨L,hL,hL'⟩ := correct_mono finSumFinEquiv.symm (hx j) (dd j) X
      (show 2*(2*s)+h ≤ d by omega) _ hW'
    refine ⟨L,hL.trans ?_,hL'⟩
    rw [← show (split finSumFinEquiv.symm (split (stretch e f) S).2).2 = (split f S).2 by
      rw [(stretch_split e f S).2]]
    intro i hi
    exact (split_mem₂ _ _ _).mpr (hW ((split_mem₂ _ _ _).mp hi))
  intro b c u v hu hv
  have hbound : ∀ S, X'.val S ≠ 0 → 2*(r+s) ≤ (split (stretch e f) S).2.card := by
    intro S hs
    obtain ⟨L,hL,hL'⟩ := hm _ hs
    exact (Hom.exact w'.property.1 hL').symm.le.trans (card_le_card hL)
  have hU : Hom (t+r) (U b).val := by rw [← he]; exact (U b).property.1
  have hV : Hom (t+r) (V c).val := by rw [← he]; exact (V c).property.1
  have hX : Hom (2*(t+r+s)) X'.val := by rw [← eq']; exact X'.property.1
  have hkey := cut_total e f hX hbound hU hV (prod_layer e (Y b).property.1 (hy b))
    (prod_layer e (Z c).property.1 (hz c))
    (fun S hS => by simpa only [turn_split] using correct_le (turn e) (hy b) (dy b) (Y b) hp S hS)
    (fun S hS => by simpa only [turn_split] using correct_le (turn e) (hz c) (dz c) (Z c) hp S hS)
    (fun _ hS => ((hy b).exact (prod_ne hS).2).le)
    (fun _ hS => ((hz c).exact (prod_ne hS).2).le)
    (fun S hS => by
      rw [show (U b).val S = _ from correct_base (turn e) (hy b) (dy b) (Y b) hp S
        (by rw [turn_split]; exact hS)]
      simp [prod,combine,turn_split,mul_comm])
    (fun S hS => by
      rw [show (V c).val S = _ from correct_base (turn e) (hz c) (dz c) (Z c) hp S
        (by rw [turn_split]; exact hS)]
      simp [prod,combine,turn_split,mul_comm]) hu hv
  dsimp only
  rw [hkey,prod_assoc,prod_assoc,ht b c (prod_layer _ (hy b) hu) (prod_layer _ (hz c) hv)]
  change T j b c * total w.val _ _ = _
  unfold w
  rw [corr_factor _ _ _ _ _ (hy b) (hz c) hu hv,mul_assoc]

end SpechtRankSeparation.Bidir
