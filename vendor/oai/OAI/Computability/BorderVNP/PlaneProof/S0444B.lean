module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0438
public import OAI.Computability.BorderVNP.PlaneProof.S0407B
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part01
public import OAI.Computability.BorderVNP.PlaneProof.S0406B
public import OAI.Computability.BorderVNP.PlaneProof.S0438B
public import OAI.Computability.BorderVNP.PlaneProof.S0392
public import OAI.Computability.BorderVNP.PlaneProof.S0385
public import OAI.Computability.BorderVNP.PlaneProof.S0427
public import OAI.Computability.BorderVNP.PlaneProof.S0414

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenSelectedSchemas

/-! # Fixed cumulative record formats for all physical epochs

A child first receives its subdivision records. The subsequent path has one
complete copy of this child format at each of its leaves. Flattening and the
outer return use the format of the path's root without appending another
record. All types are fixed by the public schedule and capacities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Shortening Shortening.PublicCapacity Cover Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : Normalized.SiteSchedule e) (start w : ℕ)

/-- Full old endpoint/relay block installed separately for each child at the start of an epoch. -/
noncomputable def installed (t : ℕ) (prior : Format) : Format :=
  prior.append (Format.subdivision (boundaryShape S start t).edges (portSlots S start t 0) (interiors S) w)

/-- The public template for this epoch, beginning with one already subdivided child. -/
noncomputable def pathFrom (t : ℕ) (prior : Format) (j : ℕ) : Format :=
  inner S.source S.last (S.high (EnrichedOuter.offset S start t)) S.fanIn (fun i => (before S start t i).edges)
    (portSlots S start t 0) w (installed S start w t prior) j

/-- The cumulative format at each actual outer boundary. The root of the complete inner tree
is also the source tape of the flattened outer return. -/
noncomputable def epoch (base : Format) : ℕ → Format
  | 0 => base
  | t+1 => pathFrom S start w t (epoch base t) S.rounds

/-- Actual inner state format of an epoch entered with the full saved previous history. -/
noncomputable def stage (base : Format) (t j : ℕ) : Format :=
  pathFrom S start w t (epoch S start w base t) j

/-- The original bottom frame supplies exactly this initial format. -/
@[simp] theorem epoch_zero (base : Format) : epoch S start w base 0 = base := rfl

/-- Subdivision is the first chronological append in each of the outer fan's true children. -/
theorem stage_zero (base : Format) (t : ℕ) :
    stage S start w base t 0 = installed S start w t (epoch S start w base t) := rfl

/-- Flattening ports and final outer placement reuse the root format of the attained inner path. -/
theorem epoch_next (base : Format) (t : ℕ) :
    epoch S start w base (t+1) = stage S start w base t S.rounds := rfl

/-- The named nested-port capacity equals the row-major exterior port count of the same schedule. -/
theorem stage_ports (t j : ℕ) : Parallel.nestedCapacity S.fanIn (portSlots S start t 0) j = portSlots S start t j := by
  rw [nested_ports]; simp [portSlots]

/-- Real seed cardinality on an attained epoch, before any histogram is read. -/
theorem stage_seeds {T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) (i : Fin S.rounds) :
    Fintype.card (Seeds S.source S.last (S.high (EnrichedOuter.offset S start t)) i) = seedCount S start t i :=
  stageSeeds_offset S deep ht i

/-- Exact successor format in the physical schedule's child, cable, argument and seed order.
The inherited port count is the named replay's nested capacity, measured by `stage_ports`. -/
theorem stage_next (base : Format) (t : ℕ) (i : Fin S.rounds) :
    stage S start w base t (i.val+1) =
      innerRound S.source S.last (S.high (EnrichedOuter.offset S start t)) S.fanIn
        (fun j => (before S start t j).edges) (portSlots S start t 0) w i
        (stage S start w base t i.val) :=
  inner_next S.source S.last (S.high (EnrichedOuter.offset S start t)) S.fanIn
    (fun j => (before S start t j).edges) (portSlots S start t 0) w
    (installed S start w t (epoch S start w base t)) i

/-- Complete raw public output at a saved outer site/cable boundary. -/
noncomputable abbrev outerPins (base : Format) (t : ℕ) :=
  (epoch S start w base t).Output (EnrichedOuter.Boundary.Pins S start (boundaryShape S start) w t)
    (boundaryShape S start t).sites w w

/-- Complete named inner output, including the two measured per-site widths and all retained records. -/
noncomputable abbrev stagePins (base : Format) (t j : ℕ) :=
  (stage S start w base t j).Output
    (S.source.StatePins S.last (S.high (EnrichedOuter.offset S start t))
      (fun i => (before S start t i).sites) (fun i => (before S start t i).edges) w j)
    (before S start t j).sites w w

/-- Total state dimensions after adding the earlier record chronology to the returned route. -/
theorem outerPins_card (base : Format) (t : ℕ) :
    Fintype.card (outerPins S start w base t) =
      Fintype.card (EnrichedOuter.Boundary.Pins S start (boundaryShape S start) w t) +
      (boundaryShape S start t).sites*(2*w) +
      (Fintype.card (epoch S start w base t).Rows*(1+w)+Fintype.card (epoch S start w base t).Payload) :=
  Format.output_card ..

/-- The actual inputs and outputs of subdivision include all leaves of the inner combining tree. -/
theorem pre_card (base : Format) (t : ℕ) :
    Fintype.card (Fin (EnrichedOuter.fan S) × outerPins S start w base t) =
      S.fanIn^S.rounds * Fintype.card (outerPins S start w base t) ∧
    Fintype.card (Fin (EnrichedOuter.fan S) × stagePins S start w base t 0) =
      S.fanIn^S.rounds * Fintype.card (stagePins S start w base t 0) := by
  simp only [Fintype.card_prod,Fintype.card_fin,EnrichedOuter.fan,true_and]

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkMeasuredSeed

/-! # Rectangular gate bound at the width-bearing grouped seed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.PublicCapacity
open Packing Packing.Inherited.WorkWords SelectedSchedule Diagonal TeamScales Filter
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {σ : Type} [Fintype σ]

/-- Every two-gate geometric initializer of the actual grouped seed pays for its two full
width passes and leaf guard within the bottom rectangle. -/
theorem seedWidthFrame_rowWork
    (base : Frame σ (Pins S (d+1) (boundary S (d+1)) (60*logWidth r n) 0)) (small : base.size ≤ 2)
    (edgeFit : (boundary S (d+1) 0).edges ≤ 2^(60*logWidth r n)) (hL : 1 ≤ logWidth r n) :
    (seedWidthFrame S plan base).size+1 ≤ rowWork (3+64000*66^3) (CoverScale.sites (Cube D) (d+1))
      (logWidth r n) 3 (bottom (D:=D) (d+1)) := by
  unfold seedWidthFrame
  apply BottomPrep.frame_rowWork _ _ _ _ _ _ _ _ _ _ small _ edgeFit rfl hL
  rw [gridShape_zero]
  exact le_rfl

/-- The cable range in the initial width computation follows uniformly from the calibrated
cover. Thus the cubic leaf bound holds for every realized seed plan at the chosen depth. -/
theorem eventually_seedWidthFrame_rowWork {a x : ℕ} (scales : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let d := CoverScale.initialDepth (Cube D) r n-1
      let L := logWidth r n
      ∀ {T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
        {σ : Type} [Fintype σ] (base : Frame σ (Pins S (d+1) (boundary S (d+1)) (60*L) 0)),
        base.size ≤ 2 → (seedWidthFrame S plan base).size+1 ≤
          rowWork (3+64000*66^3) (CoverScale.sites (Cube D) (d+1)) L 3 (bottom (D:=D) (d+1)) := by
  filter_upwards [eventually_boundaries S scales,eventually_ge_atTop 1] with n rows hn
  intro r hr d L T copies headerFactor Q plan σ _ base small
  have hs : 1 ≤ CoverScale.initialDepth (Cube D) r n := Nat.succ_pos _
  have depth : d+1 = CoverScale.initialDepth (Cube D) r n := by dsimp only [d]; omega
  let start := CoverScale.initialDepth (Cube D) r n
  have hL : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (by decide : 1≤Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr]))
  have fit : r*n ≤ 2^(60*L) := by
    have pow : 2*n*r ≤ 2^L := by
      rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
      exact Nat.le_pow_clog (by decide) _
    exact (show r*n ≤ 2*n*r by nlinarith).trans (pow.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  apply seedWidthFrame_rowWork S plan base small _ hL
  rw [depth]
  exact (show (boundary S start 0).edges ≤ (boundary S start 0).volume (CoverScale.sites (Cube D) start)
    by dsimp only [Shape.volume]; omega).trans (((rows r hr).1 0 (Nat.zero_le _)).trans fit)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenSchemaMeasures

/-! # Exact scalar and row counts of the physical frozen tape combinators

The word count traverses the actual ordered source list and sums each stored tag
list. The pin counts include the entire reserved finite types, including holes.
Parallel copying and chronological append act additively on all four counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Shortening CellPacketGeometry.History

variable {R B R' B' : Type}

/-- Parallel children repeat the complete ordered source list once per child. -/
theorem Schema.parallel_length (S : Schema R B) (k : ℕ) :
    (S.parallel k).rows.length = k*S.rows.length := by
  have h (xs : List (Fin k)) : (xs.flatMap (fun i => S.rows.map (i,·))).length = xs.length*S.rows.length := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]; omega
  simpa only [Schema.parallel,List.length_finRange] using h (List.finRange k)

/-- All tag lists are retained with every parallel copy, including disabled candidates. -/
theorem Schema.parallel_words (S : Schema R B) (k : ℕ) :
    tagWords (S.parallel k) = k*tagWords S := by
  let sum := fun xs : List (Fin k × R) => (xs.map (fun z => (S.tags z.2).length)).sum
  have h (xs : List (Fin k)) : sum (xs.flatMap (fun i => S.rows.map (i,·))) = xs.length*tagWords S := by
    induction xs with
    | nil => simp [sum]
    | cons a xs ih =>
      simp only [sum,tagWords,List.flatMap_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def,
        List.length_cons,Nat.succ_mul] at ih ⊢
      omega
  simpa only [sum,tagWords,Schema.parallel,List.length_finRange] using h (List.finRange k)

/-- Chronological append preserves every slot, in order. -/
theorem Schema.append_length (S : Schema R B) (T : Schema R' B') :
    (S.append T).rows.length = S.rows.length+T.rows.length := by simp [Schema.append]

/-- The two stored blocks' scalar tag words occupy disjoint successive source intervals. -/
theorem Schema.append_words (S : Schema R B) (T : Schema R' B') :
    tagWords (S.append T) = tagWords S+tagWords T := by
  simp only [tagWords,Schema.append,List.map_append,List.sum_append,List.map_map,Function.comp_def,Sum.elim_inl,Sum.elim_inr]

/-- Four finite source costs needed by the routing geometry and packet compiler. -/
inductive Measure where
  /-- The entire type of possible record slots. -/
  | slots
  /-- Number of entries traversed by the public physical roster. -/
  | rows
  /-- Number of scalar positions represented by that roster's relocation tags. -/
  | words
  /-- The entire type of immutable scalar-bit pins. -/
  | payload

/-- Read the cost of the actual named physical format. -/
def Measure.count : Measure → Format → ℕ
  | .slots,S => Fintype.card S.Rows
  | .rows,S => S.schema.rows.length
  | .words,S => tagWords S.schema
  | .payload,S => Fintype.card S.Payload

/-- Complete finite cost of all child copies. -/
theorem Measure.parallel (M : Measure) (S : Format) (k : ℕ) : M.count (S.parallel k) = k*M.count S := by
  cases M
  · change Fintype.card (Fin k × S.Rows) = _
    simp [count]
  · exact S.schema.parallel_length k
  · exact S.schema.parallel_words k
  · change Fintype.card (Fin k × S.Payload) = _
    simp [count]

/-- Complete finite cost of a chronological splice. -/
theorem Measure.append (M : Measure) (S T : Format) : M.count (S.append T) = M.count S+M.count T := by
  cases M
  · change Fintype.card (S.Rows ⊕ T.Rows) = _
    simp [count]
  · exact S.schema.append_length T.schema
  · exact S.schema.append_words T.schema
  · change Fintype.card (S.Payload ⊕ T.Payload) = _
    simp [count]

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The three actual fresh block types introduced by one combining node. -/
noncomputable def freshFormat (A : Type) [Fintype A] (old np w : ℕ) : Format :=
  Format.ofSchema ((LayerRows.schema old D np w).append
    ((Birth.schema e (0,false) A w).append (HookTape.schema old D w)))

/-- The actual node writer preserves all prior child slots and appends exactly
the retained interval, birth, and hook formats. -/
theorem Measure.round (M : Measure) (A : Type) [Fintype A] (k old np w : ℕ) (S : Format) :
    M.count (Format.round e A k old np w S) = k*M.count S+M.count (freshFormat e A old np w) := by
  change M.count ((S.parallel k).append (freshFormat e A old np w)) = _
  rw [M.append,M.parallel]

end Packing.Inherited.FrozenTape

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Shortening Shortening.PublicDenseReceipt PackedHistoryCircuit.Normalized

variable {D m b : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {h H ν : ℝ}
    (path : SourcePath b e h H ν) (last high k : ℕ) (E : ℕ → ℕ) (np w : ℕ)

/-- Fresh source cost at an attained inner index. Indices outside the path have
no physical node and contribute no block. -/
noncomputable def innerIncrement (M : Measure) (j : ℕ) : ℕ :=
  if hj : j < b then M.count (freshFormat e (Seeds path last high ⟨j,hj⟩)
    (k*E j) (Parallel.nestedCapacity k np (j+1)) w) else 0

/-- All four measures follow the exact integer recurrence of the true inner
format, with the row counts and tag words read directly from the stored schema. -/
theorem inner_count (M : Measure) (base : Format) {j : ℕ} (hj : j ≤ b) :
    M.count (inner path last high k E np w base j) =
      combineSlots k (innerIncrement path last high k E np w M) (M.count base) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have lt : j < b := hj
    rw [inner_next path last high k E np w base ⟨j,lt⟩,innerRound,Measure.round,combineSlots,ih lt.le]
    simp only [innerIncrement,dite_eq_left lt]

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkNamedCost

/-! # Sparse work overhead on the named compiler's canonical histogram pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicParallel
open Shortening.PublicEndpoints Packing Packing.Inherited Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes)

local notation3 "Seeds" i => Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (Fin.val i+1))
local notation3 "Words" j => WithWidths (src.StatePins last high V E w j) (V j) w
local notation3 "Pins" => Pin (Cube D) (fun i => (src.pattern i).bins.Bin) (src.asPath.depth last high) e.count (fun _ => w)
local notation3 "At" j => NamedState.Admissible (src.NamedGood last high V E w cap keep) j
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1)))))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w)

/-- The actual scheduled geometry is shared. All additional gates are charged
to its live-capacity rectangle, the grouped ports and the seed population. -/
theorem widthSteps_cubic (i : Fin b) {R W : ℕ}
    (rows : 1+CellAddressCircuit.count (V (i.val+1)) (E (i.val+1)) (k*Parallel.nestedCapacity k np i.val) (V (i.val+1)) ≤ R)
    (seeds : Fintype.card (Seeds i) ≤ R) (width : w ≤ W) (depth : Nat.clog 2 R ≤ W) :
    (r.widthSteps header rect fits i.val i.isLt).size ≤ (nodes i).size +
      (4100+100*(2*e.count+1+birthNodes e))*R*(W+1)^3 := by
  have size : (r.widthSteps header rect fits i.val i.isLt).size = (r.widthNode header rect fits i).size :=
    scheduled_size ..
  rw [size]
  exact jointAt_cubic e (r.widthSeed i).toEmbedding (header.nested k V i.val) (rect i) (fits i)
    (nodes i) rows seeds width depth

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenPrepFreshCost

/-! # Gate count for freshly frozen subdivision records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.PrepBatch

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicEndpoints PackedHistoryCircuit WorkWords
open CellAddressCircuit Subdivision VPVNP.VerifierNetwork ParseBatchSort
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0414 (view_cubic prefix_size)

variable {k w np extra : ℕ} {s : Shape} (T : Format)
    {Old A B : Type} [Fintype Old] [Fintype B]
    (prior : Inputs A s.sites s.edges w w → Old) (ports : WorkWords.Ports np)
    (fit : (s.subdivide extra).sites ≤ 2^w)

private theorem dimensions (s m np extra : ℕ) :
    let R := 8*(extra+1)*(s+m+np+1)
    1+CellAddressCircuit.count s m np s ≤ R ∧
      1+CellAddressCircuit.count (s+extra*m) ((extra+1)*m) np (s+extra*m) ≤ R ∧
      s+(m+m+np)+1 ≤ R ∧ Fintype.card (Gates.Row m np extra) ≤ R := by
  simp only [Gates.Row,Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,CellAddressCircuit.count]
  constructor
  · nlinarith only [Nat.zero_le (extra*s),Nat.zero_le (extra*m),Nat.zero_le (extra*np),Nat.zero_le extra]
  constructor
  · nlinarith only [Nat.zero_le (extra*s),Nat.zero_le (extra*m),Nat.zero_le (extra*np),Nat.zero_le extra]
  constructor <;> nlinarith only [Nat.zero_le (extra*s),Nat.zero_le (extra*m),Nat.zero_le (extra*np),Nat.zero_le extra]

set_option maxHeartbeats 1500000 in
/-- The two site-address scans, both prefix lookups and every newly frozen
record cost a cubic word factor per allocated site, cable or port. The old
owner-key queries retain their separate charge. -/
theorem leafCharge_cubic (i : Fin k) (W : ℕ) (hw : w ≤ W)
    (hlog : Nat.clog 2 (8*(extra+1)*(s.sites+s.edges+np+1)) ≤ W) :
    leafCharge (B := B) T prior ports fit i ≤
      lookupCost s.sites (Fintype.card T.Rows) w w + 15000*(8*(extra+1)*(s.sites+s.edges+np+1))*(W+1)^3 := by
  let R := 8*(extra+1)*(s.sites+s.edges+np+1)
  let unit := R*(W+1)^3
  let old := oldFields (B := B) T prior ports fit i
  let new := newFields (B := B) (Old := Old) T ports fit i
  let col := siteWord (s := s) (w := w) (B := B) (Old := Old) (extra := extra) T i
  let present := hopPresent (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T i
  obtain ⟨rows₀,rows₁,prefixRows,rows⟩ := dimensions s.sites s.edges np extra
  have oldSize : (Views.frame old).size ≤ 3200*unit := (view_cubic old rows₀ ⟨hw,hw,hlog⟩).trans_eq (by ring)
  have newSize : (Views.frame new).size ≤ 3200*unit := (view_cubic new rows₁ ⟨hw,hw,hlog⟩).trans_eq (by ring)
  have prefixes (b : Bool) : (Layer.prefixFrame old (col b)).size ≤ 1000*unit := by
    have log := (Nat.clog_mono_right 2 ((Nat.le_succ _).trans prefixRows)).trans hlog
    exact (prefix_size old (col b)).trans ((lookupCost_cubic s.sites (s.edges+s.edges+np) w w W log hw hw).trans
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 prefixRows)).trans_eq (by ring)))
  let Q := Fintype.card (Gates.Row s.edges np extra)
  have command : Q*(1+w+6*w)*(30*(w+w)+18) ≤ 500*unit := by
    rw [Nat.mul_assoc]
    have factor : (1+w+6*w)*(30*(w+w)+18) ≤ 500*(W+1)^3 := by
      calc _ ≤ (1+W+6*W)*(30*(W+W)+18) := by gcongr
           _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
    exact (Nat.mul_le_mul rows factor).trans_eq (by ring)
  have emission : Q*(4500*(w+1)^2) ≤ 4500*unit := by
    have factor : (w+1)^2 ≤ (W+1)^3 :=
      (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2 ≤ 3))
    exact (Nat.mul_le_mul rows (Nat.mul_le_mul_left 4500 factor)).trans_eq (by ring)
  have scan := Gates.inputs_size old new (col false) (col true) present
  change (Gates.inputs old new (col false) (col true) present).size ≤
    (Views.frame old).size + ((Views.frame new).size +
      ((Layer.prefixFrame old (col false)).size + (Layer.prefixFrame old (col true)).size)) +
    Q*(1+w+6*w)*(30*(w+w)+18) at scan
  have p₀ := prefixes false
  have p₁ := prefixes true
  have pos : 0 < unit := by dsimp [unit,R]; positivity
  unfold leafCharge
  apply Nat.add_le_add_left
  change (Gates.inputs old new (col false) (col true) present).size + 1 + Q*(4500*(w+1)^2) ≤ 15000*R*(W+1)^3
  rw [Nat.mul_assoc 15000 R]
  change _ ≤ 15000*unit
  have sum := Nat.add_le_add (Nat.add_le_add oldSize (Nat.add_le_add newSize (Nat.add_le_add p₀ p₁))) command
  refine (Nat.add_le_add (Nat.add_le_add_right (scan.trans sum) 1) emission).trans ?_
  omega

/-- Closed near-linear bound at the true subdivision widths. Its sorting
depth depends logarithmically on the incoming rectangle and the hop count. -/
theorem leafCharge_polynomial (i : Fin k) :
    leafCharge (B := B) T prior ports fit i ≤
      lookupCost s.sites (Fintype.card T.Rows) w w + 15000*(8*(extra+1)*(s.sites+s.edges+np+1))*
        (w + Nat.clog 2 (s.sites+2*s.edges+np+2) + Nat.clog 2 (8*(extra+1)) + 1)^3 := by
  apply leafCharge_cubic T prior ports fit i _ (by omega)
  have base : s.sites+s.edges+np+1 ≤ s.sites+2*s.edges+np+2 := by omega
  apply Nat.clog_le_of_le_pow
  rw [pow_add,pow_add]
  have a := Nat.le_pow_clog (by decide : 1<2) (8*(extra+1))
  have b := base.trans (Nat.le_pow_clog (by decide : 1<2) (s.sites+2*s.edges+np+2))
  exact (Nat.mul_le_mul a b).trans (by
    rw [Nat.mul_comm (2^Nat.clog 2 (8*(extra+1))) _]
    gcongr
    exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) w))

end Packing.Inherited.FrozenTape.PrepBatch

end BorderVNP
end Computability
end OAI

end
