module
public import SpechtRankSeparation.OrderDensity

/-! Polynomially many simultaneous permutations suffice to cover every
ordered disjoint pair. The proof is a finite union bound over words. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.Order
open Vacant
variable {n r H : ℕ}

theorem shrink {a b : ℕ} (k : ℕ) (h : a+b ≤ (k+1)*b) :
    2*a^(k+1) ≤ (a+b)^(k+1) := by
  have hh (j : ℕ) : a^(j+1) + (j+1)*b*a^j ≤ (a+b)^(j+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ ≤ (a^(j+1)+(j+1)*b*a^j)*(a+b) := by
          rw [pow_succ a (j+1),pow_succ a j]
          linarith [Nat.zero_le ((j+1)*b*a^j*b)]
        _ ≤ _ := by rw [pow_succ (a+b) (j+1)]; exact Nat.mul_le_mul_right _ ih
  have hx := Nat.mul_le_mul_right (a^k) (show a ≤ (k+1)*b by omega)
  linarith [hh k,pow_succ a k]

def length (n : ℕ) := 4*(n+1)^2

def missed (r H : ℕ) (e : Link n) : Finset (Fin (length n) → Perm n) :=
  univ.filter fun f => ∀ i, f i ∉ good r H e

theorem missed_bound (hn : 4*r ≤ n) (hp : 4*(n+1) ≤ 3^(2*H)*(n-4*r+1))
    (e : Link n) (he : e ∈ pairs n r) :
    2^(2*(n+1)) * (missed r H e).card ≤ Fintype.card (Fin (length n) → Perm n) := by
  let U := (good r H e)ᶜ
  let a := U.card
  let b := (good r H e).card
  have hh : a+b = Fintype.card (Perm n) := by
    rw [add_comm]; exact card_add_card_compl _
  have hle : (missed r H e).card ≤ a^(length n) := by
    let F : ↥(missed r H e) → Fin (length n) → ↥U :=
      fun f i => ⟨f.val i, mem_compl.mpr ((mem_filter.mp f.property).2 i)⟩
    have hF : Function.Injective F := fun x y h => Subtype.ext
      (funext fun i => congrArg Subtype.val (congrFun h i))
    simpa only [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] using
      Fintype.card_le_of_injective F hF
  have hb : 2*a^(2*(n+1)) ≤ (a+b)^(2*(n+1)) := by
    rw [show 2*(n+1) = (2*n+1)+1 by omega]
    exact shrink _ (by rw [hh,show 2*n+1+1=2*(n+1) by omega]; exact fraction hn hp e he)
  have hpow := Nat.pow_le_pow_left hb (2*(n+1))
  rw [mul_pow,← pow_mul,← pow_mul,show 2*(n+1)*(2*(n+1)) = length n by unfold length; ring,hh] at hpow
  rw [Fintype.card_fun,Fintype.card_fin]
  exact (Nat.mul_le_mul_left _ hle).trans hpow

theorem cover (hn : 4*r ≤ n) (hp : 4*(n+1) ≤ 3^(2*H)*(n-4*r+1)) :
    ∃ f : Fin (length n) → Perm n, ∀ e ∈ pairs n r, ∃ i, f i ∈ good r H e := by
  let M := (pairs n r).biUnion (missed r H)
  let N := Fintype.card (Fin (length n) → Perm n)
  have hV : (pairs n r).card < 2^(2*(n+1)) := by
    have h := card_le_univ (pairs n r)
    simp only [Link,Blk,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,← pow_add] at h
    exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have hlt : M.card < N := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^(2*(n+1)))
    calc
      _ ≤ 2^(2*(n+1)) * ∑ e ∈ pairs n r, (missed r H e).card :=
        Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ (pairs n r).card * N := by
        rw [mul_sum,← smul_eq_mul (pairs n r).card N,← sum_const]
        exact sum_le_sum fun e he => missed_bound hn hp e he
      _ < _ := Nat.mul_lt_mul_of_pos_right hV Fintype.card_pos
  obtain ⟨f,_,hf⟩ := exists_mem_notMem_of_card_lt_card (show M.card < (univ : Finset
    (Fin (length n) → Perm n)).card by rw [card_univ]; exact hlt)
  refine ⟨f,fun e he => ?_⟩
  by_contra! h
  exact hf (mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨mem_univ _,h⟩⟩)

end SpechtRankSeparation.Order
