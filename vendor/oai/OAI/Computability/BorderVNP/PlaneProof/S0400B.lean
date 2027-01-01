module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0393
public import OAI.Computability.BorderVNP.PlaneProof.S0330
public import OAI.Computability.BorderVNP.PlaneProof.S0391
public import OAI.Computability.BorderVNP.PlaneProof.S0098

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedCompleteInnerHistory

/-! # All crossing cables in a named program's attained physical histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Adaptive
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ}

namespace SourcePath

variable [Fintype P] {p : SourcePath b e h H ν} {last high : ℕ}
    {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type*}
    {keep : ∀ j, p.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0 < k}
    {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes)

local notation "A" => NamedState.Admissible (p.NamedGood last high V E w cap keep)

/-- On every selected inner histogram, the original site's complete charge mask survives
the prescribed per-child motions, interval replacement, and all dense directory saves. -/
theorem NamedRun.terminal_coversCrossings (flat : Fin (k^b) → A 0)
    (base : ∀ i, (flat i).val.placed.CoversCrossings) (q : r.program.Hist flat) :
    (r.program.terminal flat q).CoversCrossings := by
  let F := r.program
  let ok := fun z : A 0 => z.val.placed.CoversCrossings
  have cover (j : ℕ) (z : (F.system.layer j).Name) (hz : F.system.fromInputs ok j z) :
      ((F.system.layer j).state z).val.placed.CoversCrossings := by
    induction j with
    | zero => exact hz
    | succ j ih =>
      let i : Fin b := ⟨j,z.2.1.down⟩
      let c := fun a => (F.system.layer j).state (z.1 a)
      change (F.advance i c z.2.2).val.placed.CoversCrossings
      rw [r.stored i c z.2.2]
      exact ((p.pattern i).receiptAt_coversCrossings (r.installed i c).receipt
        (fun a => ih (z.1 a) (hz a)) z.2.2).dense _
  exact cover b _ (F.system.fromInputs_histories ok b le_rfl _ (allLeaves_of_flat ok b flat base) q)

end SourcePath

namespace SiteSchedule

variable [Fintype P] {S : SiteSchedule e} {d : ℕ} {A : ℕ → Type*} {view : S.GeometricView d P bits A}
    {F : S.EnrichedProgram d view} {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
    (run : EnrichedExecution F input route)

/-- On a complete physical terminal, the public rounding mask is exactly the test
that its endpoints land in different cells after the selected motion. -/
theorem EnrichedExecution.active_iff_crossing (q : F.Hist run.flat)
    (complete : (F.terminal run.flat q).CoversCrossings) (c : (F.terminal run.flat q).pack.layout.Edge) :
    let p := F.terminal run.flat q
    let s := (run.output.out q).routes
    s.active c ↔ reduceMove (d+1) (s.origin (p.pack.layout.src c)) ≠
      reduceMove (d+1) (s.origin (p.pack.layout.dst c)) := by
  let p := F.terminal run.flat q
  dsimp only
  rw [run.output.charges q c,run.output.origins,run.output.origins]
  refine ⟨And.right,fun hc => ⟨?_,hc⟩⟩
  have hs : p.site (p.pack.layout.src c) ≠ p.site (p.pack.layout.dst c) := by
    intro h
    exact hc (congrArg (fun x => productAddress (d+1)
      (productMotion (d+2) (Equiv.refl _) (fun i => S.clears (run.selected q i))
        (levelCast (S.finish_level d) x))) h)
  exact (p.active_iff c).mpr ⟨complete c hs,hs⟩

end SiteSchedule
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalRoutingCapacity

/-! # Size of the final cable, placement and cell address directories

The rectangular terminal history and the four exterior cable slots per
team and original tile are both charged. The original bottom descriptions
are counted once per bundle, and the final cell catalog is bounded by the
initial deck cover. These are bounds on the actual padded field arrays.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter
open scoped Classical

/-- All rows charged by the routing output compiler, including the padded
exterior intervals, original bundles and receiving group slots. -/
def routingRows (s : Shape) (cells original live : ℕ) : ℕ :=
  1+CellAddressCircuit.count s.sites (s.edges+4*live) live cells+original+live

/-- The three occurrences of an old edge come from the cable table and
its two ends. Four slots per team/tile bound the grouped exterior widths. -/
theorem routingRows_le (s : Shape) {C tiles original live : ℕ}
    (cells : C ≤ tiles) (bundles : original ≤ live) :
    routingRows s C original live ≤ 3*s.volume tiles+15*live := by
  unfold routingRows CellAddressCircuit.count Shape.volume; omega

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Uniform bound on the actual final arrays of the selected geometric schedule.
It includes empty cells, old cable holes, exterior holes, and the one-copy
private description rows behind the final receiving blocks. -/
theorem eventually_routing_rows {a x : ℕ} (scale : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let tiles := CoverScale.sites (Cube D) start
      let T := epochs scale.τ n
      let fan := S.fanIn^S.rounds
      let live := teams scale.α scale.τ fan n*tiles
      ∀ C ≤ tiles, (routingRows (boundary S start T) C (fan^T*tiles) live : ℝ) ≤ r*(n:ℝ)^(91/100:ℝ) := by
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  let A : ℝ := dirs+3
  let g := PublicCapacity.epochFactor e S.fanIn S.rounds (interiors S) (bins S)
  have hg : 1 ≤ g := epochFactor_pos e S.positiveFanIn _ _ _
  have ht : 0 ≤ (scale.τ:ℝ) := by exact_mod_cast scale.tau_pos.le
  have hα : 0 ≤ (scale.α:ℝ) := by exact_mod_cast scale.alpha_pos.le
  have rate := scale.rate hg (epochGrowth_bounds S x).2.2.2.2.1
  have fan := epochCopies_pos S
  have copies := scale.rate fan (epochGrowth_bounds S x).2.1
  have gap := eventually_rpow_gap (show 2*(scale.α:ℝ)+(9/10:ℝ)<91/100 by linarith [scale.alpha_small]) (18*A)
  filter_upwards [eventually_grid_volume (Cube D) dirs,eventually_ranges S scale (fun _ => 0) (fun _ => 0),
    gap,eventually_ge_atTop 1] with n initial range absorb hn
  intro r hr start tiles T f live C hC
  let bot := bottom (D:=D) start
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos := zero_lt_one.trans_le hn'
  have low : (bot.volume tiles : ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) := initial r hr
  have tileCap : (tiles:ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) := by
    apply le_trans _ low; exact_mod_cast (show tiles ≤ bot.volume tiles by unfold Shape.volume; omega)
  have hrow := epochRows_le e S.positiveFanIn S.rounds (interiors S) tiles (bins S)
    (seedCount S start) (range r hr).1 bot T
  have grow : ((g^T:ℕ):ℝ) ≤ (n:ℝ)^(2*(scale.α:ℝ)) := by
    push_cast
    apply (epoch_growth_le (by exact_mod_cast hg : 1 ≤ (g:ℝ)) hn ht rate).trans
    exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  have ts : (teams scale.α scale.τ f n:ℝ) ≤ (n:ℝ)^(2*(scale.α:ℝ)) :=
    teams_le fan hn ht (copies.trans (by linarith))
  have atLeast : 1 ≤ width n scale.α := Nat.le_floor (by simpa using Real.one_le_rpow hn' hα)
  have count : f^T*tiles ≤ live := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ atLeast)
  have raw := routingRows_le (boundary S start T) hC count
  have bc : ((boundary S start T).volume tiles:ℝ) ≤ ((g^T:ℕ):ℝ)*bot.volume tiles := by exact_mod_cast hrow
  calc
    _ ≤ 3*((boundary S start T).volume tiles:ℝ)+15*(live:ℝ) := by exact_mod_cast raw
    _ ≤ 3*((n:ℝ)^(2*(scale.α:ℝ))*(A*(r*(n:ℝ)^(9/10:ℝ))))+
        15*((n:ℝ)^(2*(scale.α:ℝ))*(A*(r*(n:ℝ)^(9/10:ℝ)))) := by
      apply add_le_add (mul_le_mul_of_nonneg_left (bc.trans (mul_le_mul grow low (by positivity) (by positivity))) (by norm_num))
      dsimp only [live]; push_cast
      exact mul_le_mul_of_nonneg_left (mul_le_mul ts tileCap (by positivity) (by positivity)) (by norm_num)
    _ = r*(18*A*(n:ℝ)^(2*(scale.α:ℝ)+(9/10:ℝ))) := by rw [Real.rpow_add pos]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left absorb (by positivity)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end
