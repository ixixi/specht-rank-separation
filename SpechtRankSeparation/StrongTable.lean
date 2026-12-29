module

public import SpechtRankSeparation.StrongBounds

/-! Ten intervals have nineteen positive ends, counted with multiplicity.
Each certificate is rechecked by kernel reduction over the rationals. -/

@[expose] public section
namespace SpechtRankSeparation.Strong

open Real Num
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1000

def Endpoint (b : ℕ) (a : ℝ) : Prop :=
  ∀ x : ℝ, b = 0 ∨ tilt b (a / κ b) x → target a < rate b a x

private lemma block {a : ℚ} {b : ℕ} {w : BlockWitness}
    (h : w.valid b a) : Endpoint b (a:ℝ) := by
  intro x hx
  exact BlockWitness.sound h (hx.resolve_left h.1.ne')

theorem corner : target (1/3) < log 2 := by
  let u : LogWitness := ⟨-2, 142857142/1000000000⟩
  let v : LogWitness := ⟨-1, 142857142/1000000000⟩
  have h : u.valid (1/3) ∧ v.valid (1-1/3) ∧
      boundTarget (1/3) u v < 693147180/1000000000 := by
    unfold u v
    decide +kernel
  have hl := boundTarget_sound (a:=1/3) (by decide +kernel) (by decide +kernel) h.1 h.2.1
  have hm := (Rat.cast_lt (K:=ℝ)).mpr h.2.2
  push_cast at hl hm
  linarith only [hl, hm, Real.log_two_gt_d9]

theorem pairEnd : Endpoint 0 (1/1000) := by
  intro x _
  have h := pair_sound (a:=1/1000)
    (u:=⟨-10, 11857707/1000000000⟩) (v:=⟨-1, 332888592/1000000000⟩)
    (p:=⟨9, 131221719/1000000000⟩) (q:=⟨0, 750562/1000000000⟩)
    (by decide +kernel) x
  push_cast at h
  exact h

theorem left785 : Endpoint 785 (1/1000) := by
  have h := block (b:=785) (a:=1/1000) (w:=⟨471632711/1099511627776, 58954089/137438953472,
    ⟨-10, 11857707/1000000000⟩, ⟨-1, 332888592/1000000000⟩,
    ⟨-2, 231066233/1000000000⟩, ⟨11, 64688116/1000000000⟩⟩) (by decide +kernel)
  push_cast at h
  exact h

theorem right785 : Endpoint 785 (7/1000) := by
  have h := block (b:=785) (a:=7/1000) (w:=⟨11664401939/1099511627776, 2916100485/274877906944,
    ⟨-8, 283667621/1000000000⟩, ⟨-1, 330207635/1000000000⟩,
    ⟨11, 318117864/1000000000⟩, ⟨6, 191215344/1000000000⟩⟩) (by decide +kernel)
  push_cast at h
  exact h

theorem left118 : Endpoint 118 (7/1000) := by
  have h := block (b:=118) (a:=7/1000) (w:=⟨4193592239/1099511627776, 262099515/68719476736,
    ⟨-8, 283667621/1000000000⟩, ⟨-1, 330207635/1000000000⟩,
    ⟨-1, 62846323/1000000000⟩, ⟨8, 11942551/1000000000⟩⟩) (by decide +kernel)
  push_cast at h
  exact h

theorem right118 : Endpoint 118 (13/500) := by
  have h := block (b:=118) (a:=13/500) (w:=⟨345129887/8589934592, 44176625537/1099511627776,
    ⟨-6, 249249249/1000000000⟩, ⟨-1, 321573948/1000000000⟩,
    ⟨6, 235390652/1000000000⟩, ⟨4, 217393255/1000000000⟩⟩) (by decide +kernel)
  push_cast at h
  exact h

theorem left34 : Endpoint 34 (13/500) := by
  have h := block (b:=34) (a:=13/500) (w:=⟨5006067697/274877906944, 20024270789/1099511627776,
    ⟨-6, 249249249/1000000000⟩, ⟨-1, 321573948/1000000000⟩,
    ⟨-1, 257684079/1000000000⟩, ⟨5, 263597108/1000000000⟩⟩) (by decide +kernel)
  push_cast at h
  exact h

theorem right34 : Endpoint 34 (63/1000) := by
  have h := block (b:=34) (a:=63/1000) (w:=⟨27446070381/274877906944, 109784281525/1099511627776,
    ⟨-4, 3984063/1000000000⟩, ⟨-1, 304105775/1000000000⟩,
    ⟨4, 208471146/1000000000⟩, ⟨3, 111861136/1000000000⟩⟩) (by decide +kernel)
  push_cast at h
  exact h

theorem left15 : Endpoint 15 (63/1000) := by
  have h := block (b:=15) (a:=63/1000) (w:=⟨60612394677/1099511627776, 30306197339/549755813888,
    ⟨-4, 3984063/1000000000⟩, ⟨-1, 304105775/1000000000⟩,
    ⟨0, 105745574/1000000000⟩, ⟨4, 62684332/1000000000⟩⟩) (by decide +kernel)
  push_cast at h
  exact h

theorem right15 : Endpoint 15 (59/500) := by
  have h := block (b:=15) (a:=59/500) (w:=⟨54398399637/274877906944, 217593598549/1099511627776,
    ⟨-4, 307479224/1000000000⟩, ⟨-1, 276410998/1000000000⟩,
    ⟨3, 272976657/1000000000⟩, ⟨2, 116320046/1000000000⟩⟩) (by decide +kernel)
  push_cast at h
  exact h

theorem left8 : Endpoint 8 (59/500) := by
  have h := block (b:=8) (a:=59/500) (w:=⟨125506330761/1099511627776, 62753165381/549755813888,
    ⟨-4, 307479224/1000000000⟩, ⟨-1, 276410998/1000000000⟩,
    ⟨0, 157657012/1000000000⟩, ⟨3, 45380630/1000000000⟩⟩) (by decide +kernel)
  push_cast at h
  exact h

theorem right8 : Endpoint 8 (17/100) := by
  have h := block (b:=8) (a:=17/100) (w:=⟨155146749785/549755813888, 310293499571/1099511627776,
    ⟨-3, 152542372/1000000000⟩, ⟨-1, 248120300/1000000000⟩,
    ⟨2, 223746064/1000000000⟩, ⟨1, 278428586/1000000000⟩⟩) (by decide +kernel)
  push_cast at h
  exact h

theorem left6 : Endpoint 6 (17/100) := by
  have h := block (b:=6) (a:=17/100) (w:=⟨115831685383/549755813888, 231663370767/1099511627776,
    ⟨-3, 152542372/1000000000⟩, ⟨-1, 248120300/1000000000⟩,
    ⟨1, 35978470/1000000000⟩, ⟨2, 85312960/1000000000⟩⟩) (by decide +kernel)
  push_cast at h
  exact h

theorem right6 : Endpoint 6 (109/500) := by
  have h := block (b:=6) (a:=109/500) (w:=⟨216258763373/549755813888, 432517526747/1099511627776,
    ⟨-3, 271137026/1000000000⟩, ⟨-1, 219968798/1000000000⟩,
    ⟨2, 224669635/1000000000⟩, ⟨1, 119354035/1000000000⟩⟩) (by decide +kernel)
  push_cast at h
  exact h

theorem left5 : Endpoint 5 (109/500) := by
  have h := block (b:=5) (a:=109/500) (w:=⟨364074960173/1099511627776, 182037480087/549755813888,
    ⟨-3, 271137026/1000000000⟩, ⟨-1, 219968798/1000000000⟩,
    ⟨1, 227679688/1000000000⟩, ⟨1, 203189539/1000000000⟩⟩) (by decide +kernel)
  push_cast at h
  exact h

theorem right5 : Endpoint 5 (247/1000) := by
  have h := block (b:=5) (a:=247/1000) (w:=⟨126029582361/274877906944, 504118329445/1099511627776,
    ⟨-3, 327956989/1000000000⟩, ⟨-1, 201915403/1000000000⟩,
    ⟨2, 166637294/1000000000⟩, ⟨1, 43304492/1000000000⟩⟩) (by decide +kernel)
  push_cast at h
  exact h

theorem left4 : Endpoint 4 (247/1000) := by
  have h := block (b:=4) (a:=247/1000) (w:=⟨383289879209/1099511627776, 191644939605/549755813888,
    ⟨-3, 327956989/1000000000⟩, ⟨-1, 201915403/1000000000⟩,
    ⟨1, 71441156/1000000000⟩, ⟨1, 178411342/1000000000⟩⟩) (by decide +kernel)
  push_cast at h
  exact h

theorem right4 : Endpoint 4 (3/10) := by
  have h := block (b:=4) (a:=3/10) (w:=⟨345720220329/549755813888, 691440440659/1099511627776,
    ⟨-2, 90909090/1000000000⟩, ⟨-1, 166666666/1000000000⟩,
    ⟨2, 203140789/1000000000⟩, ⟨0, 227851540/1000000000⟩⟩) (by decide +kernel)
  push_cast at h
  exact h

theorem left3 : Endpoint 3 (3/10) := by
  have h := block (b:=3) (a:=3/10) (w:=⟨482754998025/1099511627776, 241377499013/549755813888,
    ⟨-2, 90909090/1000000000⟩, ⟨-1, 166666666/1000000000⟩,
    ⟨0, 328895003/1000000000⟩, ⟨1, 64891151/1000000000⟩⟩) (by decide +kernel)
  push_cast at h
  exact h

theorem right3 : Endpoint 3 (1/3) := by
  have h := block (b:=3) (a:=1/3) (w:=⟨366503875925/549755813888, 733007751851/1099511627776,
    ⟨-2, 142857142/1000000000⟩, ⟨-1, 142857142/1000000000⟩,
    ⟨1, 289473684/1000000000⟩, ⟨0, 199999999/1000000000⟩⟩) (by decide +kernel)
  push_cast at h
  exact h

end
end SpechtRankSeparation.Strong
