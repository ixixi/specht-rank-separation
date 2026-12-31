module
public import SpechtRankSeparation.Sharp
public import SpechtRankSeparation.Paper

/-! Compare two forms on the same module, keeping the rank choice on each side independent. -/
@[expose] public section
noncomputable section
open Real Filter Topology
namespace SpechtRankSeparation.Paper

def initial (n : ℕ) : Entry :=
  ⟨6*(n+1),2*(n+1),0,fun j => if j = 0 then 1 else 0,
   by omega,by omega,by omega,by simp⟩

def terminal (n : ℕ) : Entry :=
  ⟨6*(n+1),2*(n+1),n+1,fun j => if j = n+1 then 1 else 0,
   by omega,by omega,by omega,by simp⟩

theorem between_ranks {R : Entry → ℝ}
    (hr : R = arank ∨ R = rank ∨ R = symRank) (e : Entry) :
    arank e ≤ R e ∧ R e ≤ symRank e := by
  obtain ⟨_,_,ha,hs,_⟩ := rank_bounds e
  rcases hr with rfl|rfl|rfl
  · exact ⟨le_rfl,ha.trans hs⟩
  · exact ⟨ha,hs⟩
  · exact ⟨ha.trans hs,le_rfl⟩

theorem gap_positive : 0 < 1 - binEntropy (1/3) / log 2 := by
  rw [sub_pos,div_lt_iff₀ (log_pos (by norm_num : (1:ℝ) < 2)),one_mul]
  exact binEntropy_lt_log_two.mpr (by norm_num)

theorem gap_of_sites {ψ : Point} (h : LiuSites ψ)
    (R S : Entry → ℝ)
    (hr : R = arank ∨ R = rank ∨ R = symRank)
    (hs : S = arank ∨ S = rank ∨ S = symRank) :
    Tendsto (fun n => logb 2 (R (terminal n) / S (initial n)) / (terminal n).N)
      atTop (𝓝 (1 - binEntropy (1/3) / log 2)) := by
  have h₁ := Sharp.last_exponent (BoundaryWork.input h.toLiu) terminal (between_ranks hr)
    (Eventually.of_forall fun _ => rfl)
    (tendsto_atTop_mono (fun n => show n ≤ (terminal n).J from Nat.le_succ n) tendsto_id)
  have h₂ := Sharp.first_exponent initial (between_ranks hs)
    (Eventually.of_forall fun n => by simp [initial]; omega)
    (tendsto_atTop_mono (fun n => show n ≤ (initial n).t from by simp [initial]; omega) tendsto_id)
  have hp (F : Entry → ℝ) (hf : F = arank ∨ F = rank ∨ F = symRank) (e : Entry) : 0 < F e :=
    (e.dim_pos.trans_le (rank_bounds e).2.1).trans_le (between_ranks hf e).1
  refine (h₁.sub h₂).congr' (Eventually.of_forall fun n => ?_)
  dsimp only [logb]
  rw [log_div (hp R hr _).ne' (hp S hs _).ne',sub_div,sub_div]
  rfl

end SpechtRankSeparation.Paper
