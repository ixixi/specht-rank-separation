module
public import SpechtRankSeparation.BidirCut
public import SpechtRankSeparation.FlagBernoulli

/-! Ordered disjoint triples, their restriction to layers, and the harmonic
partition tensor. Coordinates outside the specified layer vanish. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.BoundaryWork
open Bernoulli Cube Pools

abbrev Layer (n t : ℕ) := ↥(coord ((univ : Finset (Fin n)).powersetCard t))

variable {n u v w : ℕ}

def separate (a b c : Finset (Fin n)) := Disjoint a b ∧ Disjoint (a ∪ b) c

open scoped Classical in
def part (x y z : Input n) : ℂ :=
  ∑ a, ∑ b, ∑ c, if separate a b c then x a * y b * z c else 0

def B (m : ℕ) (x y z : Layer (3*m) m) := part x.val y.val z.val

def Q (n u v w : ℕ) (x : Harmonic n u) (y : Harmonic n v) (z : Harmonic n w) :=
  part x.val y.val z.val

def W (m : ℕ) (x y z : Harmonic (3*m) m) := Q (3*m) m m m x y z

theorem layer_hom (x : Layer n u) : Bidir.Hom u x.val :=
  fun s hs => x.property s (by simp [hs])

theorem sep_size {a b c : Finset (Fin n)} :
    separate a b c ↔ (a ∪ b ∪ c).card = a.card + b.card + c.card := by
  constructor
  · intro h
    rw [card_union_of_disjoint h.2,card_union_of_disjoint h.1]
  intro h
  have h₁ := card_union_le a b
  have h₂ := card_union_le (a ∪ b) c
  exact ⟨card_union_eq_card_add_card.mp (by omega),card_union_eq_card_add_card.mp (by omega)⟩

theorem sep_le {a b c : Finset (Fin n)} (h : separate a b c) :
    a.card + b.card + c.card ≤ n :=
  (sep_size.mp h).symm.le.trans (by simpa using card_le_univ (a ∪ b ∪ c))

theorem part_cycle (x y z : Input n) : part x y z = part y z x := by
  classical
  unfold part
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro a _
  have hs : separate a b c ↔ separate b c a := by simp [separate,disjoint_union_left,
    disjoint_comm (a := b) (b := a),disjoint_comm (a := c) (b := a),and_comm,and_left_comm]
  simp only [hs]
  split <;> ring

end SpechtRankSeparation.BoundaryWork
