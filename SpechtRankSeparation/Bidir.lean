module

public import SpechtRankSeparation.BidirHead

/-! Exact bidirectional restriction to all ordered disjoint pairs. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.Bidir
open Split Pools Cube Active

variable {n r K : ℕ} {A B C : Type}

theorem repeat_chain (hn : 4*r ≤ n)
    (x : Fin K → A → Input n) (y : Fin K → B → Input n) (z : Fin K → C → Input n)
    (hx : ∀ i j, Hom (2*r) (x i j)) (hy : ∀ i j, Hom r (y i j)) (hz : ∀ i j, Hom r (z i j)) :
    Chain (K*n+6*r) (r*(K+2)) (2*r)
      (fun a b c => ∏ i, total (x i a) (y i b) (z i c)) := by
  induction K with
  | zero =>
    simpa [mul_assoc,mul_comm,mul_left_comm] using head A B C (2*r)
  | succ K ih =>
    have h := ih (fun i => x i.castSucc) (fun i => y i.castSucc) (fun i => z i.castSucc)
      (fun i => hx i.castSucc) (fun i => hy i.castSucc) (fun i => hz i.castSucc)
    let e := (finCongr (by ring : (K+1)*n+6*r = K*n+6*r+n)).trans finSumFinEquiv.symm
    have hp : 2*(r*(K+2))+r ≤ K*n+6*r := by nlinarith [Nat.mul_le_mul_left K hn]
    have h' := h.extend e (x (Fin.last K)) (y (Fin.last K)) (z (Fin.last K))
      (hx _) (hy _) (hz _) (fun a => full_down (hx _ a)) (fun b => full_down (hy _ b))
      (fun c => full_down (hz _ c)) hp (le_refl (2*r)) (by omega)
    rw [show r*(K+1+2) = r*(K+2)+r by ring]
    simpa only [Fin.prod_univ_castSucc] using h'

theorem one_center (hn : 4*r ≤ n)
    (x : Fin K → A → Input n) (y : Fin K → B → Input n) (z : Fin K → C → Input n)
    (hx : ∀ i j, Hom (2*r) (x i j)) (hy : ∀ i j, Hom r (y i j)) (hz : ∀ i j, Hom r (z i j)) :
    ∃ X : A → Harmonic (K*n+8*r) (2*(r*(K+2))),
    ∃ Y : B → Harmonic (K*n+8*r) (r*(K+2)), ∃ Z : C → Harmonic (K*n+8*r) (r*(K+2)),
      ∀ a b c, total (X a).val (Y b).val (Z c).val = ∏ i, total (x i a) (y i b) (z i c) := by
  rw [show K*n+8*r = K*n+6*r+2*r by omega]
  exact (repeat_chain hn x y z hx hy hz).close

def atom (S : Finset (Fin n)) : Input n := fun s => if s = S then 1 else 0

theorem atom_support {S : Finset (Fin n)} (h : S.card = r) : Hom r (atom S) :=
  fun s hs => ite_eq_right (show s ≠ S from fun he => hs (he ▸ h))

def compatible (S U V : Finset (Fin n)) := S = U ∪ V ∧ Disjoint U V

open scoped Classical in
theorem atom_eval {S U V : Finset (Fin n)} (hs : S.card = 2*r) (hu : U.card = r) (hv : V.card = r) :
    total (atom S) (atom U) (atom V) = if compatible S U V then 1 else 0 := by
  rw [total_sum (atom_support hs) (atom_support hu) (atom_support hv)]
  rw [sum_eq_single_of_mem V (mem_powersetCard.mpr ⟨subset_univ _,hv⟩)]
  · rw [sum_eq_single_of_mem U (mem_powersetCard.mpr ⟨subset_univ _,hu⟩)]
    · simp only [compatible,atom,ite_true,mul_one]
      have : Disjoint U V ↔ Disjoint V U := disjoint_comm
      rw [union_comm V U]
      split_ifs <;> grind
    · intro b _ h
      simp [atom,h]
  · intro a _ h
    simp [atom,h]

open scoped Classical in
theorem extract (hn : 4*r ≤ n)
    (S : Fin K → A → Finset (Fin n)) (U : Fin K → B → Finset (Fin n))
    (V : Fin K → C → Finset (Fin n))
    (hs : ∀ i a, (S i a).card = 2*r) (hu : ∀ i b, (U i b).card = r)
    (hv : ∀ i c, (V i c).card = r) :
    ∃ X : A → Harmonic (K*n+8*r) (2*(r*(K+2))),
    ∃ Y : B → Harmonic (K*n+8*r) (r*(K+2)), ∃ Z : C → Harmonic (K*n+8*r) (r*(K+2)),
      ∀ a b c, total (X a).val (Y b).val (Z c).val =
        if ∀ i, compatible (S i a) (U i b) (V i c) then 1 else 0 := by
  obtain ⟨X,Y,Z,h⟩ := one_center hn
    (fun i a => atom (S i a)) (fun i b => atom (U i b)) (fun i c => atom (V i c))
    (fun i a => atom_support (hs i a)) (fun i b => atom_support (hu i b))
    (fun i c => atom_support (hv i c))
  refine ⟨X,Y,Z,?_⟩
  intro a b c
  rw [h]
  split
  · rename_i he
    exact prod_eq_one fun i _ => (atom_eval (hs i a) (hu i b) (hv i c)).trans (ite_eq_left (he i))
  · rename_i he
    obtain ⟨i,hi⟩ := not_forall.mp he
    exact prod_eq_zero (mem_univ i) ((atom_eval (hs i a) (hu i b) (hv i c)).trans (ite_eq_right hi))


abbrev Points (n k : ℕ) := ↥((univ : Finset (Fin n)).powersetCard k)

abbrev FullRow (n r K : ℕ) :=
  (Fin K → Points n (2*r)) × (Fin K → Points n r) × (Fin K → Points n r)

open scoped Classical in
def partition (a b c : FullRow n r K) : ℂ :=
  if ∀ i, compatible (a.1 i).val (b.2.1 i).val (c.2.2 i).val then 1 else 0

theorem full_partition (hn : 4*r ≤ n) (K : ℕ) :
    ∃ X Y Z : FullRow n r K → Harmonic (3*(K*n+8*r)) (2*(2*(r*(K+2)))),
      ∀ a b c j, F _ _ j (X a) (Y b) (Z c) =
        if j = 2*(r*(K+2)) then
          partition a b c * (partition b c a * partition c a b) else 0 := by
  let U := fun (i : Fin K) (a : Fin K → Points n (2*r)) => (a i).val
  let V := fun (i : Fin K) (a : Fin K → Points n r) => (a i).val
  obtain ⟨X,Y,Z,H⟩ := extract hn U V V
    (fun _ _ => (mem_powersetCard.mp (Subtype.property _)).2)
    (fun _ _ => (mem_powersetCard.mp (Subtype.property _)).2)
    (fun _ _ => (mem_powersetCard.mp (Subtype.property _)).2)
  refine ⟨fun a => triple (by omega) (X a.1) (Z a.2.2) (Y a.2.1),
          fun b => triple (by omega) (Y b.2.1) (X b.1) (Z b.2.2),
          fun c => triple (by omega) (Z c.2.2) (Y c.2.1) (X c.1),?_⟩
  intro a b c j
  have noT (x y z) := noTriple_of_degree (X x).property.1 (Y y).property.1 (Z z).property.1
  rw [triple_formula _ _ _ _ _ _ _ _ _ (noT _ _ _) (noT _ _ _) (noT _ _ _),H,H,H]
  rfl

end SpechtRankSeparation.Bidir
