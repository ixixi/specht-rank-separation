module
public import SpechtRankSeparation.PaperInputs
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Nat.Choose.Sum

/-! Unsigned partitions in three blocks. We keep a single point throughout,
including when we rotate the selected sector into two further blocks. -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace SpechtRankSeparation.Sites
open BoundaryWork Paper

variable {n m p : ℕ}

abbrev Slots (m : ℕ) := Finset (Fin m)

/-- Concatenation with an explicit identification of the total length. -/
def join (h : n + m = p) (x : Slots n) (y : Slots m) : Slots p :=
  (x.disjSum y).map (finSumFinEquiv.trans (finCongr h)).toEmbedding

theorem join_card (h : n + m = p) (x : Slots n) (y : Slots m) :
    (join h x y).card = x.card + y.card := by simp [join]

theorem join_disjoint (h : n + m = p) (x y : Slots n) (a b : Slots m) :
    Disjoint (join h x a) (join h y b) ↔ Disjoint x y ∧ Disjoint a b := by
  rw [join, join, disjoint_map]
  simp [disjoint_left, Sum.forall]

theorem join_union (h : n + m = p) (x y : Slots n) (a b : Slots m) :
    join h x a ∪ join h y b = join h (x ∪ y) (a ∪ b) := by
  rw [join, join, ← map_union, join]
  congr 1
  ext i
  cases i <;> simp

theorem join_separate (h : n + m = p) (x y z : Slots n) (a b c : Slots m) :
    separate (join h x a) (join h y b) (join h z c) ↔
      separate x y z ∧ separate a b c := by
  simp only [separate, join_union, join_disjoint]
  tauto

/-- The full unsigned tensor, before specifying cardinalities on the three legs. -/
def full (m : ℕ) : Array3 (Slots m) := fun x y z =>
  if separate x y z ∧ x.card + y.card + z.card = m then 1 else 0

theorem full_join (h : n + m = p) (x y z : Slots n) (a b c : Slots m) :
    full p (join h x a) (join h y b) (join h z c) = full n x y z * full m a b c := by
  by_cases hx : separate x y z
  · by_cases ha : separate a b c
    · have hb := sep_le hx
      have hc := sep_le ha
      simp only [full, join_separate, join_card, hx, ha, true_and, ite_mul, one_mul, zero_mul,
        ← ite_and]
      exact if_congr (by omega) rfl rfl
    · simp [full, join_separate, ha]
  · simp [full, join_separate, hx]

theorem full_mul_le (φ : Point) (n m : ℕ) :
    φ.val (full n) * φ.val (full m) ≤ φ.val (full (n+m)) := by
  let f := fun x : Slots n × Slots m => join (p := n+m) rfl x.1 x.2
  rw [← φ.tensor]
  simpa only [f, full_join] using φ.restrict (full (n+m)) f f f

theorem full_pow_le (φ : Point) (m : ℕ) :
    φ.val (full 1) ^ m ≤ φ.val (full m) := by
  induction m with
  | zero =>
    rw [pow_zero]
    have hu : full 0 ∅ ∅ ∅ ≠ 0 := by simp [full, separate]
    exact (φ.nonzero hu).le (φ.upper _)
  | succ m ih =>
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right ih (φ.nonneg _)).trans (full_mul_le φ m 1)

abbrev Count (m : ℕ) := Σ k : Fin (m+1), Fin (k.val+1)

theorem count_card (m : ℕ) : Fintype.card (Count m) = (m+2).choose 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1)]
  simpa using Nat.sum_range_add_choose m 1

def Count.left (k : Count m) := k.2.val
def Count.mid (k : Count m) := k.1.val - k.2.val
def Count.right (k : Count m) := m - k.1.val

theorem count_total (k : Count m) : k.left + k.mid + k.right = m := by
  unfold Count.left Count.mid Count.right
  omega

def sector (k : Count m) : Array3 (Slots m) := fun x y z =>
  if x.card = k.left ∧ y.card = k.mid ∧ z.card = k.right ∧ separate x y z then 1 else 0

theorem full_sum (x y z : Slots m) :
    full m x y z = ∑ k : Count m, sector k x y z := by
  by_cases h : separate x y z ∧ x.card+y.card+z.card = m
  · let k : Count m := ⟨⟨x.card + y.card, by omega⟩, ⟨x.card, by simp⟩⟩
    rw [sum_eq_single k]
    · rw [full, ite_eq_left h, sector, ite_eq_left]
      refine ⟨rfl, ?_, ?_, h.1⟩ <;> simp only [Count.mid, Count.right, k] <;> omega
    · rintro ⟨⟨b,hb⟩, ⟨a,ha⟩⟩ _ hk
      apply ite_eq_right
      intro he
      simp only [Count.left, Count.mid, Count.right] at he
      apply hk
      obtain rfl : b = x.card + y.card := by omega
      obtain rfl : a = x.card := by omega
      rfl
    · simp
  · rw [full, ite_eq_right h]
    symm
    apply sum_eq_zero
    intro k _
    apply ite_eq_right
    rintro ⟨hx, hy, hz, hs⟩
    exact h ⟨hs, by rw [hx,hy,hz,count_total]⟩

theorem sector_lower (φ : Point) (m : ℕ) :
    ∃ k : Count m, φ.val (full 1)^m / ((m+2).choose 2:ℝ) ≤ φ.val (sector k) := by
  let : Nonempty (Count m) := ⟨⟨0, 0⟩⟩
  obtain ⟨k,hk⟩ := ((φ.lower (full m)).mono (full_pow_le φ m)).some_le sector full_sum
  rw [count_card] at hk
  exact ⟨k, hk.le (φ.upper _)⟩

open Bidir

/-- The same sector with the three index types restricted to their layers. -/
def piece (m a b c : ℕ) (x : Points m a) (y : Points m b) (z : Points m c) : ℂ :=
  if separate x.val y.val z.val then 1 else 0

def project {a : ℕ} (ha : a ≤ m) (x : Slots m) : Points m a :=
  if h : x.card = a then ⟨x,mem_powersetCard.mpr ⟨subset_univ _, h⟩⟩
  else
    let ex := Finset.exists_subset_card_eq
      (show a ≤ (univ : Slots m).card by simpa using ha)
    ⟨ex.choose,mem_powersetCard.mpr ex.choose_spec⟩

theorem project_eq {a : ℕ} (ha : a ≤ m) (x : Slots m) (hx : x.card = a) :
    (project ha x).val = x := by simp [project, hx]

theorem sector_le (φ : Point) (k : Count m) :
    φ.val (sector k) ≤ φ.val (piece m k.left k.mid k.right) := by
  have hk := count_total k
  have ha : k.left ≤ m := by omega
  have hb : k.mid ≤ m := by omega
  have hc : k.right ≤ m := by omega
  let matchCard := fun (a : ℕ) (x : Slots m) => if x.card = a then (1:ℂ) else 0
  refine le_of_eq_of_le ?_ (φ.select (piece m k.left k.mid k.right)
    (project ha) (project hb) (project hc)
    (matchCard k.left) (matchCard k.mid) (matchCard k.right))
  congr 1
  funext x y z
  by_cases hx : x.card = k.left
  · by_cases hy : y.card = k.mid
    · by_cases hz : z.card = k.right
      · simp [sector, piece, matchCard, hx, hy, hz,
          project_eq ha x hx, project_eq hb y hy, project_eq hc z hz]
      · simp [sector, matchCard, hz]
    · simp [sector, matchCard, hy]
  · simp [sector, matchCard, hx]

variable {a b c : ℕ}

def concatenate (h : a+b+c=m) (u : Points m a × Points m b × Points m c) : Paper.Sets m :=
  ⟨join (show m+(m+m)=3*m by omega) u.1.val (join rfl u.2.1.val u.2.2.val),
    mem_powersetCard.mpr ⟨subset_univ _, by
      rw [join_card, join_card, (mem_powersetCard.mp u.1.property).2,
        (mem_powersetCard.mp u.2.1.property).2, (mem_powersetCard.mp u.2.2.property).2]
      omega⟩⟩

theorem unsigned_concatenate (h : a+b+c=m)
    (u : Points m a × Points m b × Points m c)
    (v : Points m b × Points m c × Points m a)
    (w : Points m c × Points m a × Points m b) :
    unsigned m (concatenate h u) (concatenate (by omega) v) (concatenate (by omega) w) =
      piece m a b c u.1 v.1 w.1 *
       (piece m b c a u.2.1 v.2.1 w.2.1 * piece m c a b u.2.2 v.2.2 w.2.2) := by
  simp only [unsigned, concatenate, join_separate, piece, ite_mul, one_mul, zero_mul, ← ite_and]

theorem piece_product (φ : Point) (h : a+b+c=m) :
    φ.val (piece m a b c) * (φ.val (piece m b c a) * φ.val (piece m c a b)) ≤
      φ.val (unsigned m) := by
  rw [← φ.tensor (piece m b c a), ← φ.tensor]
  simp_rw [← unsigned_concatenate h]
  exact φ.restrict _ _ _ _

/-- Cyclic invariance on arbitrary rectangular arrays. -/
def Cyclic (φ : Point) : Prop :=
  ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (f : I → J → K → ℂ),
    φ.val (fun j k i => f i j k) = φ.val f

theorem piece_cycle {φ : Point} (hc : Cyclic φ) (m a b c : ℕ) :
    φ.val (piece m b c a) = φ.val (piece m a b c) := by
  rw [← hc (piece m a b c)]
  congr 1
  funext x y z
  simp only [piece, separate, disjoint_union_left, disjoint_comm (a:=z.val) (b:=x.val),
    disjoint_comm (a:=z.val) (b:=y.val), and_left_comm, and_comm]

theorem unsigned_lower_of_cycle {φ : Point} (hc : Cyclic φ) (m : ℕ) :
    (φ.val (full 1)^m / ((m+2).choose 2:ℝ))^3 ≤ φ.val (unsigned m) := by
  obtain ⟨k, hk⟩ := sector_lower φ m
  have hh := hk.trans (sector_le φ k)
  have hb := piece_product φ (count_total k)
  rw [piece_cycle hc m k.mid k.right k.left, piece_cycle hc m k.left k.mid k.right,
    ← mul_assoc, ← pow_two, ← pow_succ] at hb
  have hp := φ.nonneg (full 1)
  exact (pow_le_pow_left₀ (by positivity) hh 3).trans hb

theorem liuSites_of_cycle {φ : Point} (hc : Cyclic φ) (h : 2 ≤ φ.val (full 1)) :
    Paper.LiuSites φ := by
  intro m _
  have hn : (0:ℝ) < ((m+2).choose 2:ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ m+2)
  have hl : ((2:ℝ)^m / ((m+2).choose 2:ℝ))^3 ≤ φ.val (unsigned m) :=
    (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h m) hn.le) 3).trans
        (unsigned_lower_of_cycle hc m)
  have hp : (0:ℝ) < ((2:ℝ)^m / ((m+2).choose 2:ℝ))^3 := by positivity
  refine ⟨hp.trans_le hl, ?_⟩
  have hh := log_le_log hp hl
  rw [log_pow, log_div (by positivity) hn.ne', log_pow] at hh
  simp only [logb]
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  push_cast at hh
  field_simp
  linarith

end SpechtRankSeparation.Sites
