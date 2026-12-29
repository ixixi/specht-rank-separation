module
public import SpechtRankSeparation.StrongBounds

@[expose] public section
noncomputable section
namespace SpechtRankSeparation.Strong.PaperMargins

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000

def epsilon : ℚ := 635 / 10000000

def blockGap (b : ℕ) (a : ℚ) (w : Strong.BlockWitness) : ℚ :=
  3/(4*(b:ℚ)) * (offsetBound b + κ b * (w.p.lo + (3*(a / κ b)*b/2)*w.q.lo))
    - boundTarget a w.u w.v

def pairGap (a : ℚ) (u v p q : Num.LogWitness) : ℚ :=
  3/4*((3*a/2)*p.lo + (1-3*a/2)*q.lo) - boundTarget a u v

theorem pair :
    let a : ℚ := 1/1000
    let u : Num.LogWitness := ⟨-10, 11857707/1000000000⟩
    let v : Num.LogWitness := ⟨-1, 332888592/1000000000⟩
    let p : Num.LogWitness := ⟨9, 131221719/1000000000⟩
    let q : Num.LogWitness := ⟨0, 750562/1000000000⟩
    u.valid a ∧ v.valid (1-a) ∧ p.valid (3*a/2)⁻¹ ∧ q.valid (1-3*a/2)⁻¹ ∧
      epsilon < pairGap a u v p q := by
  dsimp only
  decide +kernel

theorem left785 :
    let w : Strong.BlockWitness := ⟨471632711/1099511627776, 58954089/137438953472,
    ⟨-10, 11857707/1000000000⟩, ⟨-1, 332888592/1000000000⟩,
    ⟨-2, 231066233/1000000000⟩, ⟨11, 64688116/1000000000⟩⟩
    w.valid 785 (1/1000) ∧ epsilon < blockGap 785 (1/1000) w := by
  dsimp only
  decide +kernel

theorem right785 :
    let w : Strong.BlockWitness := ⟨11664401939/1099511627776, 2916100485/274877906944,
    ⟨-8, 283667621/1000000000⟩, ⟨-1, 330207635/1000000000⟩,
    ⟨11, 318117864/1000000000⟩, ⟨6, 191215344/1000000000⟩⟩
    w.valid 785 (7/1000) ∧ epsilon < blockGap 785 (7/1000) w := by
  dsimp only
  decide +kernel

theorem left118 :
    let w : Strong.BlockWitness := ⟨4193592239/1099511627776, 262099515/68719476736,
    ⟨-8, 283667621/1000000000⟩, ⟨-1, 330207635/1000000000⟩,
    ⟨-1, 62846323/1000000000⟩, ⟨8, 11942551/1000000000⟩⟩
    w.valid 118 (7/1000) ∧ epsilon < blockGap 118 (7/1000) w := by
  dsimp only
  decide +kernel

theorem right118 :
    let w : Strong.BlockWitness := ⟨345129887/8589934592, 44176625537/1099511627776,
    ⟨-6, 249249249/1000000000⟩, ⟨-1, 321573948/1000000000⟩,
    ⟨6, 235390652/1000000000⟩, ⟨4, 217393255/1000000000⟩⟩
    w.valid 118 (13/500) ∧ epsilon < blockGap 118 (13/500) w := by
  dsimp only
  decide +kernel

theorem left34 :
    let w : Strong.BlockWitness := ⟨5006067697/274877906944, 20024270789/1099511627776,
    ⟨-6, 249249249/1000000000⟩, ⟨-1, 321573948/1000000000⟩,
    ⟨-1, 257684079/1000000000⟩, ⟨5, 263597108/1000000000⟩⟩
    w.valid 34 (13/500) ∧ epsilon < blockGap 34 (13/500) w := by
  dsimp only
  decide +kernel

theorem right34 :
    let w : Strong.BlockWitness := ⟨27446070381/274877906944, 109784281525/1099511627776,
    ⟨-4, 3984063/1000000000⟩, ⟨-1, 304105775/1000000000⟩,
    ⟨4, 208471146/1000000000⟩, ⟨3, 111861136/1000000000⟩⟩
    w.valid 34 (63/1000) ∧ epsilon < blockGap 34 (63/1000) w := by
  dsimp only
  decide +kernel

theorem left15 :
    let w : Strong.BlockWitness := ⟨60612394677/1099511627776, 30306197339/549755813888,
    ⟨-4, 3984063/1000000000⟩, ⟨-1, 304105775/1000000000⟩,
    ⟨0, 105745574/1000000000⟩, ⟨4, 62684332/1000000000⟩⟩
    w.valid 15 (63/1000) ∧ epsilon < blockGap 15 (63/1000) w := by
  dsimp only
  decide +kernel

theorem right15 :
    let w : Strong.BlockWitness := ⟨54398399637/274877906944, 217593598549/1099511627776,
    ⟨-4, 307479224/1000000000⟩, ⟨-1, 276410998/1000000000⟩,
    ⟨3, 272976657/1000000000⟩, ⟨2, 116320046/1000000000⟩⟩
    w.valid 15 (59/500) ∧ epsilon < blockGap 15 (59/500) w := by
  dsimp only
  decide +kernel

theorem left8 :
    let w : Strong.BlockWitness := ⟨125506330761/1099511627776, 62753165381/549755813888,
    ⟨-4, 307479224/1000000000⟩, ⟨-1, 276410998/1000000000⟩,
    ⟨0, 157657012/1000000000⟩, ⟨3, 45380630/1000000000⟩⟩
    w.valid 8 (59/500) ∧ epsilon < blockGap 8 (59/500) w := by
  dsimp only
  decide +kernel

theorem right8 :
    let w : Strong.BlockWitness := ⟨155146749785/549755813888, 310293499571/1099511627776,
    ⟨-3, 152542372/1000000000⟩, ⟨-1, 248120300/1000000000⟩,
    ⟨2, 223746064/1000000000⟩, ⟨1, 278428586/1000000000⟩⟩
    w.valid 8 (17/100) ∧ epsilon < blockGap 8 (17/100) w := by
  dsimp only
  decide +kernel

theorem left6 :
    let w : Strong.BlockWitness := ⟨115831685383/549755813888, 231663370767/1099511627776,
    ⟨-3, 152542372/1000000000⟩, ⟨-1, 248120300/1000000000⟩,
    ⟨1, 35978470/1000000000⟩, ⟨2, 85312960/1000000000⟩⟩
    w.valid 6 (17/100) ∧ epsilon < blockGap 6 (17/100) w := by
  dsimp only
  decide +kernel

theorem right6 :
    let w : Strong.BlockWitness := ⟨216258763373/549755813888, 432517526747/1099511627776,
    ⟨-3, 271137026/1000000000⟩, ⟨-1, 219968798/1000000000⟩,
    ⟨2, 224669635/1000000000⟩, ⟨1, 119354035/1000000000⟩⟩
    w.valid 6 (109/500) ∧ epsilon < blockGap 6 (109/500) w := by
  dsimp only
  decide +kernel

theorem left5 :
    let w : Strong.BlockWitness := ⟨364074960173/1099511627776, 182037480087/549755813888,
    ⟨-3, 271137026/1000000000⟩, ⟨-1, 219968798/1000000000⟩,
    ⟨1, 227679688/1000000000⟩, ⟨1, 203189539/1000000000⟩⟩
    w.valid 5 (109/500) ∧ epsilon < blockGap 5 (109/500) w := by
  dsimp only
  decide +kernel

theorem right5 :
    let w : Strong.BlockWitness := ⟨126029582361/274877906944, 504118329445/1099511627776,
    ⟨-3, 327956989/1000000000⟩, ⟨-1, 201915403/1000000000⟩,
    ⟨2, 166637294/1000000000⟩, ⟨1, 43304492/1000000000⟩⟩
    w.valid 5 (247/1000) ∧ epsilon < blockGap 5 (247/1000) w := by
  dsimp only
  decide +kernel

theorem left4 :
    let w : Strong.BlockWitness := ⟨383289879209/1099511627776, 191644939605/549755813888,
    ⟨-3, 327956989/1000000000⟩, ⟨-1, 201915403/1000000000⟩,
    ⟨1, 71441156/1000000000⟩, ⟨1, 178411342/1000000000⟩⟩
    w.valid 4 (247/1000) ∧ epsilon < blockGap 4 (247/1000) w := by
  dsimp only
  decide +kernel

theorem right4 :
    let w : Strong.BlockWitness := ⟨345720220329/549755813888, 691440440659/1099511627776,
    ⟨-2, 90909090/1000000000⟩, ⟨-1, 166666666/1000000000⟩,
    ⟨2, 203140789/1000000000⟩, ⟨0, 227851540/1000000000⟩⟩
    w.valid 4 (3/10) ∧ epsilon < blockGap 4 (3/10) w := by
  dsimp only
  decide +kernel

theorem left3 :
    let w : Strong.BlockWitness := ⟨482754998025/1099511627776, 241377499013/549755813888,
    ⟨-2, 90909090/1000000000⟩, ⟨-1, 166666666/1000000000⟩,
    ⟨0, 328895003/1000000000⟩, ⟨1, 64891151/1000000000⟩⟩
    w.valid 3 (3/10) ∧ epsilon < blockGap 3 (3/10) w := by
  dsimp only
  decide +kernel

theorem right3 :
    let w : Strong.BlockWitness := ⟨366503875925/549755813888, 733007751851/1099511627776,
    ⟨-2, 142857142/1000000000⟩, ⟨-1, 142857142/1000000000⟩,
    ⟨1, 289473684/1000000000⟩, ⟨0, 199999999/1000000000⟩⟩
    w.valid 3 (1/3) ∧ epsilon < blockGap 3 (1/3) w := by
  dsimp only
  decide +kernel

end SpechtRankSeparation.Strong.PaperMargins
