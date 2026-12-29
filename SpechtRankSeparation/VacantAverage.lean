module

public import SpechtRankSeparation.VacantCollision

/-! A single weighted deletion test handles both crowded receivers
and oversized stars. All estimates use integer double counting. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.Vacant
variable {q p l d D : ℕ} [NeZero q]

theorem adj_sum {S : Finset (ZMod q)} (hS : ProgressionFree S)
    {e : Link p} (he : e ∈ pairs p l) (f : Link p → Blk p)
    (hf : ∀ u, f u = f e → center e = center u ∨ e.1 = u.1 ∨ e.2 = u.2) :
    q * ∑ ω ∈ event S e, (adj (live S l ω) f e).card ≤
      (adj (pairs p l) f e).card * (event S e).card := by
  have h (ω) : adj (live S l ω) f e =
      (adj (pairs p l) f e).filter (fun u => ω ∈ event S u) := by
    ext u
    simp only [adj,live,mem_filter]
    tauto
  have hi (ω) : (adj (live S l ω) f e).card =
      ∑ u ∈ adj (pairs p l) f e, if ω ∈ event S u then 1 else 0 := by
    rw [h,sum_boole,Nat.cast_id]
  simp only [hi]
  rw [sum_comm,mul_sum,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro u hu
  obtain ⟨hu,hne,hf'⟩ := mem_filter.mp hu
  rw [sum_boole,Nat.cast_id,show (event S e).filter (fun ω => ω ∈ event S u) =
    event S e ∩ event S u by ext; simp,event_card]
  exact collide hS he hu hne (hf _ hf')

def cost (d D : ℕ) (T : Finset (Link p)) (e : Link p) : ℕ :=
  D*((adj T Prod.fst e).card + (adj T Prod.snd e).card) + d*(adj T center e).card

def kept (d D : ℕ) (T : Finset (Link p)) :=
  T.filter fun e => 2*cost d D T e ≤ D

theorem survives {S : Finset (ZMod q)} (hS : ProgressionFree S) (hq : q = 12*d)
    (h₁ : (p-l).choose l = d) (h₂ : (2*l).choose l = D) (hD : 0 < D)
    {e : Link p} (he : e ∈ pairs p l) :
    (event S e).card ≤ 2*(univ.filter (fun ω => e ∈ kept d D (live S l ω))).card := by
  have hF := (adj_sum hS he Prod.fst (fun _ h => Or.inr (Or.inl h.symm))).trans
    (Nat.mul_le_mul_right _ ((adj_fst he).trans h₁.le))
  have hG := (adj_sum hS he Prod.snd (fun _ h => Or.inr (Or.inr h.symm))).trans
    (Nat.mul_le_mul_right _ ((adj_snd he).trans h₁.le))
  have hH := (adj_sum hS he center (fun _ h => Or.inl h.symm)).trans
    (Nat.mul_le_mul_right _ ((adj_center he).trans h₂.le))
  let T := fun ω => cost d D (live S l ω) e
  let E := event S e
  have htot : 4 * (∑ ω ∈ E, T ω) ≤ D * E.card := by
    apply Nat.le_of_mul_le_mul_left _ (NeZero.pos q)
    calc
      _ = 4 * (D*((q*∑ ω ∈ E, (adj (live S l ω) Prod.fst e).card) +
                (q*∑ ω ∈ E, (adj (live S l ω) Prod.snd e).card)) +
                d*(q*∑ ω ∈ E, (adj (live S l ω) center e).card)) := by
          simp only [T,cost,sum_add_distrib,← mul_sum]; ring
      _ ≤ 4*(D*(d*E.card+d*E.card) + d*(D*E.card)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add hF hG))
            (Nat.mul_le_mul_left _ hH))
      _ = _ := by conv_rhs => lhs; rw [hq]
                  ring
  have hgood : univ.filter (fun ω => e ∈ kept d D (live S l ω)) =
      E.filter (fun ω => 2*T ω ≤ D) := by
    ext ω
    constructor
    · intro hh
      obtain ⟨h₁,h₂⟩ := mem_filter.mp (mem_filter.mp hh).2
      exact mem_filter.mpr ⟨(mem_filter.mp h₁).2,h₂⟩
    · intro hh
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hh
      exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_filter.mpr ⟨he,h₁⟩,h₂⟩⟩
  rw [hgood]
  have hb : (E.filter (fun ω => ¬ 2*T ω ≤ D)).card * D ≤ 2 * ∑ ω ∈ E, T ω := by
    rw [← smul_eq_mul,← sum_const,mul_sum]
    exact (sum_le_sum fun ω h => (lt_of_not_ge (mem_filter.mp h).2).le).trans
      (sum_le_sum_of_subset (filter_subset _ _))
  have := card_filter_add_card_filter_not (s := E) (fun ω => 2*T ω ≤ D)
  change E.card ≤ _
  apply Nat.le_of_mul_le_mul_right _ hD
  have heq := congrArg (fun a => a * D) this
  rw [add_mul] at heq
  rw [mul_comm D] at htot
  rw [mul_assoc]
  omega

theorem many {S : Finset (ZMod q)} (hS : ProgressionFree S) (hq : q = 12*d)
    (h₁ : (p-l).choose l = d) (h₂ : (2*l).choose l = D) (hD : 0 < D) :
    ∃ ω : Sample p q, p.choose l * S.card ≤ 288*d*(kept d D (live S l ω)).card := by
  have hs : (pairs p l).card * (Fintype.card (Weight p q) * S.card) ≤
      2 * ∑ ω : Sample p q, (kept d D (live S l ω)).card := by
    rw [← smul_eq_mul,← sum_const]
    trans ∑ e ∈ pairs p l, 2*(univ.filter (fun ω => e ∈ kept d D (live S l ω))).card
    · apply sum_le_sum
      intro e he
      rw [← event_card S e]
      exact survives hS hq h₁ h₂ hD he
    rw [← mul_sum]
    apply le_of_eq
    congr 1
    have ht (e : Link p) : (univ.filter (fun ω => e ∈ kept d D (live S l ω))).card = ∑ ω, if e ∈ kept d D (live S l ω) then 1 else 0 := by rw [sum_boole,Nat.cast_id]
    simp only [ht]
    rw [sum_comm]
    apply sum_congr rfl
    intro ω _
    rw [sum_boole,Nat.cast_id]
    congr 1
    ext e
    exact ⟨fun hh => (mem_filter.mp hh).2,fun hh =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hh).1).1,hh⟩⟩
  have htotal : ∑ _ω : Sample p q, (p.choose l * S.card) ≤
      ∑ ω : Sample p q, 288*d*(kept d D (live S l ω)).card := by
    rw [sum_const,card_univ,smul_eq_mul,← mul_sum]
    rw [pairs_card,h₁] at hs
    simp only [Sample,Fintype.card_prod,ZMod.card]
    calc
      _ = 144*d*(p.choose l*d*(Fintype.card (Weight p q)*S.card)) := by
        have hqq : q*q = (12*d)*(12*d) := by rw [hq]
        rw [hqq]
        ring
      _ ≤ _ := by linarith [Nat.mul_le_mul_left (144*d) hs]
  obtain ⟨ω,_,hw⟩ := exists_le_of_sum_le univ_nonempty htotal
  exact ⟨ω,hw⟩

end SpechtRankSeparation.Vacant
