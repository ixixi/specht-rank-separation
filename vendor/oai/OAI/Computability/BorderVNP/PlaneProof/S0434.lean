module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0427B
public import OAI.Computability.BorderVNP.PlaneProof.S0408B
public import OAI.Computability.BorderVNP.PlaneProof.S0351
public import OAI.Computability.BorderVNP.PlaneProof.S0343
public import OAI.Computability.BorderVNP.PlaneProof.S0426
public import OAI.Computability.BorderVNP.PlaneProof.S0420
public import OAI.Computability.BorderVNP.PlaneProof.S0140

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryPaidBoxShape

/-! # At most one known paid template per static history row

An empty initial roster passes unchanged through subdivisions and parallel
copies. Each newly installed seed site has either an empty roster or the one
public table of its designated paid site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.BoxRoster

open Crossing CellSparse Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (number : e.Entry → ℕ)

/-- Exact two possible shapes of an erased public slot. -/
def Known (tables : List (List Factor)) : Prop :=
  tables=[] ∨ ∃ (a : Fin e.count) (v : (e.net a).Site), tables=[[PaidBox.tableFactor e number a v]]

private theorem template_known (t : TemplateSite e) : Known e number (template e number t) := by
  rcases t with _ | u | ⟨a,v⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨a,v,rfl⟩

private theorem sewn_known {s n : ℕ} (base : Fin s → List (List Factor)) (h : ∀ i, Known e number (base i))
    (i : Fin (siteCapacity e s n)) : Known e number (sewn e number base i) := by
  unfold sewn
  split
  · exact h _
  · exact template_known e number _

/-- A fixed inner sequence preserves the zero-or-one-paid-table classification. -/
theorem steps_known {b k : ℕ} {V : ℕ → ℕ} (seeds : Fin b → ℕ)
    (rect : ∀ i : Fin b, V (i.val+1)=siteCapacity e (k*V i.val) (seeds i))
    (base : Fin (V 0) → List (List Factor)) (h : ∀ i, Known e number (base i)) (j : ℕ) (r : Fin (V j)) :
    Known e number (steps e number seeds rect base j r) := by
  induction j with
  | zero => exact h r
  | succ j ih =>
    rw [steps]
    split
    · exact sewn_known e number _ (fun _ => ih _) _
    · exact Or.inl rfl

end Packing.Inherited.BoxRoster

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited CellSparse EnrichedOuter Diagonal.ExternalSew
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    (start : ℕ) (number : e.Entry → ℕ)

/-- Every slot of the canonical erased outer history is either empty or the
genuine one-copy body of a specific paid template of the fixed identity. -/
theorem historyRoster_known (t : ℕ) (i : Fin (boundaryShape S start t).sites) :
    BoxRoster.Known e number (historyRoster S start number (fun _ => []) t i) := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [historyRoster]
    apply BoxRoster.steps_known
    intro j
    unfold BoxRoster.subdivided
    split
    · exact ih _
    · exact Or.inl rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule

namespace Diagonal.ExternalSew

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited CellSparse PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {start T : ℕ} (dir : Directory.Layout) (count : dir.entries=(fan S)^T*dir.sites) (number : e.Entry → ℕ)
    (pos : 0<(SelectedSchedule.boundaryShape S start T).sites)

/-- The actual immutable box list is empty, one paid table, or one opaque
original delivery key. It never contains a copy-expanded payload. -/
theorem scheduledBoxes_cases (i : Fin (SelectedSchedule.boundaryShape S start T).sites) :
    let bs := scheduledBoxes dir count number pos i
    bs=[] ∨ (∃ a v, bs=[.inl [PaidBox.tableFactor e number a v]]) ∨ ∃ j, bs=[.inr j] := by
  intro bs
  dsimp only [bs,scheduledBoxes]
  cases Function.partialInv _ i with
  | some j => exact Or.inr (Or.inr ⟨j,rfl⟩)
  | none =>
    rcases SelectedSchedule.historyRoster_known S start number T i with hx | ⟨a,v,hx⟩
    · exact Or.inl (by rw [hx]; rfl)
    · exact Or.inr (Or.inl ⟨a,v,by rw [hx]; rfl⟩)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCubePrimitiveScales

/-! # Scaled operands of the selected cube's native memory allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ}

/-- The rounded alphabet, exterior volume and block count used by the native
header installation have positive size. Its million-scaled team budget fits
the actual arithmetic word. -/
theorem JointSchedule.eventually_cube_primitives {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let ξ := (s.τ:ℝ)/5
      let symbols := Cube.alphabet s.α n
      let X := R*exterior ξ r n
      let blocks := blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1))
      1 ≤ symbols ∧ symbols ≤ n ∧ R ≤ n ∧ 1 ≤ X ∧ X ≤ (r*n+1)^2 ∧
        0 < blocks ∧ 1000000 < 2^b.physical.word n ∧ 1000000*X < 2^b.physical.word n := by
  filter_upwards [b.eventually_lengths 0,b.eventually_word_capacity 1000000 2,eventually_ge_atTop 1]
    with n lengths room hn
  intro r R ξ symbols X blocks
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have τpos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have xpos : 0 < 1-ξ := by dsimp only [ξ]; linarith only [s.alpha_small,s.tau_small]
  have sy : 0 < symbols := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by positivity : 0 < (n:ℝ)) _)
  have sb : symbols ≤ n := Nat.ceil_le.mpr ((Real.rpow_le_rpow_of_exponent_le one
    (by linarith only [s.alpha_small] : 3*(s.α:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have teams : R ≤ n := by
    have bounded := lengths.teams.2.trans ((Real.rpow_le_rpow_of_exponent_le one
      (by linarith only [s.alpha_small] : 2*(s.α:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
    exact_mod_cast bounded
  have lane : TeamScales.width n (1-ξ) ≤ n := by
    have upper := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le one
      (by dsimp only [ξ]; linarith only [τpos] : 1-ξ ≤ 1))
    simpa [TeamScales.width] using upper
  have lanePos : 1 ≤ TeamScales.width n (1-ξ) := Nat.le_floor (by simpa using Real.one_le_rpow one xpos.le)
  have hr := stretch_one b.ρ n
  have xp : 0 < X := Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos hr lanePos)
  have nn : n ≤ r*n+1 := (Nat.le_mul_of_pos_left n hr).trans (Nat.le_succ _)
  have size : X ≤ (r*n+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (teams.trans nn) ((Nat.mul_le_mul_left r lane).trans (Nat.le_succ _))
  have blockPos : 0 < blocks := Nat.ceil_pos.mpr (div_pos (by positivity)
    (Nat.cast_pos.mpr (Nat.mul_pos cube.block_pos (pow_pos (pow_pos sy _) _))))
  have million := (Nat.mul_le_mul_left 1000000 size).trans_lt room.2.2.1
  exact ⟨sy,sb,teams,xp,size,blockPos,(Nat.le_mul_of_pos_right _ xp).trans_lt million,million⟩

/-- The actual fixed cube allocates at least one endpoint bit in each packet
bank, including a packet whose selector or supply width is zero. -/
theorem FixedCube.packet_bank_pos {K : Type*} [Field K] (cube : FixedCube K) :
    0 < Cube.Tally.bankWidth cube.pred cube.b cube.h cube.copies cube.width := by
  have ends : 0 < Fintype.card (Cube.Ends cube.pred)*(cube.h*cube.b) :=
    Nat.mul_pos Fintype.card_pos cube.block_pos
  unfold Cube.Tally.bankWidth Cube.Tally.supplyBase
  omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedTaskArena

/-! # Length-only scalar choices for the owned cells and the residue-entry query

The three-word call directory, compact seven-word tasks, scratch and burst
windows lie above all original routed inputs. The materialized cell and cube
reports lie above those windows. The Fourier query uses the one length-only
address reached by the aligned tally computation on every accepted history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyAllocation

/-- Remaining public geometry, finite report and compiled task dimensions. -/
structure Parameters where
  /-- Length-only upper bounds on report sites, bits, vertices and supplemental words. -/
  report : Bounds
  /-- Absolute sorted primary descriptor word base, reconstructed from the geometry. -/
  sorted : ℕ
  /-- Width of the primary descriptor sort. -/
  padded : ℕ
  /-- First stop marker of the primary descriptor sort. -/
  stops : ℕ
  /-- Absolute result bank of the marked bundle sort. -/
  bundlePayload : ℕ
  /-- Absolute inverse-rank bank of the marked bundle sort. -/
  bundleInverse : ℕ
  /-- Reserved use and count bits between supplied data and opaque originals. -/
  privateGap : ℕ
  /-- Scratch words reserved for each potential cell. -/
  scratchStride : ℕ
  /-- Burst words reserved for each potential cell. -/
  burstStride : ℕ
  /-- Width of each original-site scalar field. -/
  siteWidth : ℕ
  /-- Length-only upper bound on the opaque body of an original box. -/
  bodyCap : ℕ
  /-- Number of curve parameters preceding the gadget-count coordinates. -/
  parameters : ℕ

/-- The physical placement combines the cube, fixed signed table and sparse report bounds. -/
structure Layout where
  /-- Cube, shared routing and host-input allocation. -/
  cube : CubeArena.Layout
  /-- Position IDs in the fixed cube identity. -/
  id : TableEntry cube.n cube.b cube.h cube.K cube.s → ℕ
  /-- Report and geometry scalar dimensions. -/
  p : Parameters

/-- Reserve genuine cable and free-literal fragments, their stable bucket
and the compact external payloads below all typed windows. -/
noncomputable def Layout.fragments (l : Layout) : FragmentArena.Layout :=
  ⟨CubeConstants.arenaEnd l.cube.stop l.id,l.cube.cables,l.cube.maxRows,l.cube.cells,l.p.scratchStride⟩

/-- Before the owned-cell scan, allocate its true counters, supplemental outputs,
six- and four-word rows and original bundle ordinal tables. -/
noncomputable def Layout.before (l : Layout) : BeforeTasks :=
  ⟨l.fragments.limit,l.p.report⟩

/-- The sparse fragment and report ranges lie above all fixed cube operands. -/
theorem Layout.constants_le_before (l : Layout) : CubeConstants.arenaEnd l.cube.stop l.id ≤ l.before.start := by
  change l.fragments.start ≤ l.fragments.limit
  rw [l.fragments.footprint]
  omega

/-- Windows matching the native seven-word task producer. -/
noncomputable def Layout.tasks (l : Layout) (team frame offsets control : ℕ) : TypedTaskBuilder.Layout :=
  let empty : TypedTaskBuilder.Layout := {
    frame := frame, team := team, cells := l.cube.cells, cables := l.cube.cables,
    calls := 0, banks := l.cube.hostDirectory, offsets := offsets, tasks := 0, control := control,
    sorted := l.p.sorted, padded := l.p.padded, stops := l.p.stops, scratch := 0, bursts := 0,
    scratchStride := 0, burstStride := 0, tails := l.before.tailWidths }
  empty.windows l.before.limit l.p.scratchStride l.p.burstStride

/-- Runtime operand buffers start after every task scratch and burst interval. -/
noncomputable def Layout.after (l : Layout) : AfterTasks :=
  let t := l.tasks 0 0 0 0
  ⟨t.windowsEnd l.before.limit l.p.scratchStride l.p.burstStride,l.p.report⟩

/-- The exact 37 natural values emitted as constant geometry output columns. -/
noncomputable def Layout.controls (l : Layout) : ℕ → ℕ :=
  let t := l.tasks 0 0 0 0
  let core : ℕ → ℕ
    | 0 => l.p.sorted | 1 => l.p.padded | 2 => l.p.stops
    | 3 => t.scratch | 4 => t.bursts | 5 => t.scratchStride | 6 => t.burstStride
    | 8 => l.p.privateGap | 9 => l.cube.cellBank | 10 => l.cube.cellStride
    | 20 => l.p.bundlePayload | 21 => l.p.bundleInverse | _ => 0
  l.fragments.controls (l.after.controls l.p.siteWidth l.p.bodyCap (l.before.controls core))

/-- Coordinate dimension of the signed residue matrix query. -/
def Layout.dim (l : Layout) := l.p.parameters+l.p.report.gadgets

/-- This absolute source is encoded once in the supplied entry-reader circuit
and is valid for every realized operand count and cube selector choice. -/
noncomputable def Layout.tallyBits (l : Layout) :=
  l.after.localBase+l.dim+l.cube.teams*l.dim+l.dim+l.dim+1

/-- The source encoded in the literal packet equals the true native serializer’s
output, even though the realized number of report and cube records can vary. -/
theorem Layout.tallyBits_actual (l : Layout) {e : ℕ} (fit : e ≤ l.p.report.operands)
    (raw team width w : ℕ) :
    ((l.after.arenaFor e raw l.dim l.cube.teams team width).bitFrame w).dst=l.tallyBits :=
  (l.after.fixed_outputs fit raw l.dim l.cube.teams team width w).2.2.2

/-- Initial tally fields. The operand and vertex counts are subsequently set
by the native cell, cube and sparse suffix scans. -/
noncomputable def Layout.reportFields (l : Layout) (raw team subtotalWidth : ℕ) (old : ℕ → ℕ) : ℕ → ℕ :=
  let t := l.tasks 0 0 0 0
  let base : ℕ → ℕ
    | 33 => l.dim | 35 => 0 | 36 => raw | 38 => l.cube.teams | 39 => team | 40 => subtotalWidth
    | 46 => 0 | 89 => t.tasks | 90 => 0 | 95 => l.p.parameters | i => old i
  l.after.frameFields base

/-- True extended literal words for all lookup, receiving-cell, and tally
scalars, preserving the independently placed geometry and static cube header. -/
noncomputable def Layout.extension {w : ℕ} (l : Layout) (raw team subtotalWidth : ℕ)
    (old : Fin 81 → Word w) (j : Fin 81) : Word w :=
  let cube := l.cube.extension old
  let previous : ℕ → ℕ := fun k ↦ (cube ⟨min (k-31) 80,by omega⟩).val
  TeamTapeInputEmit.word w (l.reportFields raw team subtotalWidth previous (31+j.val))

/-- Ordinary operand entries 15 and 16 designate the true call and count
words while the existing contiguous routing-address operands are supplied
from the same cube arena. -/
noncomputable def Layout.bootOperand (l : Layout) (frame : ℕ) : ℕ → Option ℕ
  | 15 => some l.before.limit
  | 16 => some l.cube.cells
  | i => l.cube.bootOperand frame i

/-- Physical consumer directories agree on the bank, stride and supplemental
locations. These equalities also pin the two marked bundle-sort result bases. -/
theorem Layout.consumer_words (l : Layout) :
    l.controls 7=l.before.tailWidths ∧ l.controls 8=l.p.privateGap ∧
    l.controls 9=l.cube.cellBank ∧ l.controls 10=l.cube.cellStride ∧
    l.controls 17=l.before.six ∧ l.controls 18=l.before.ranges ∧ l.controls 19=l.before.bundleTable ∧
    l.controls 20=l.p.bundlePayload ∧ l.controls 21=l.p.bundleInverse ∧
    l.controls 25=l.after.packed ∧ l.controls 26=l.after.refs :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportAllocatedWrites

/-! # Persistent report writes in the actual global-cell and post-task allocations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open DiagonalTallyAllocation RoutingISA

/-- The actual source and output bank assignments and the physical volume ceilings.
The finite global ordinal is shared by the receive bank, counters, width and supplement. -/
structure ReportAllocation (pre : BeforeTasks) (post : AfterTasks) (banks : CellBanks.Layout)
    (l : ReportLayout) (cs : List (ReportCell l)) (q : ReportCursor) : Prop where
  /-- The receiving banks have one index per physical cell. The later report tables can reserve more rows. -/
  bankCells : banks.cells ≤ pre.bound.cells
  postCells : post.bound.cells=pre.bound.cells
  /-- Public frame, receive banks and earlier source data precede the pre-task scratch. -/
  frameBefore : l.frame+96 ≤ banks.bankStart
  bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start
  /-- Typed call windows fit between the two named partitions. -/
  preBefore : pre.limit ≤ post.start
  /-- Actual pre-task pointers. -/
  headers : l.headers=pre.six
  table : l.bundleTable=pre.bundleTable
  widths : l.tailWidths=pre.tailWidths
  supplement : l.supplement=pre.supplement
  stride : l.supplementStride=pre.bound.supplementStride
  counters : l.counters=pre.counters
  /-- Fixed dimensional controls and actual initial global cursors. -/
  gadgets : l.gadgets=post.bound.gadgets
  countWidth : l.countWidth=post.bound.countWidth
  initial : q=⟨post.packed,post.descriptors,post.refs,0⟩
  /-- One distinct global cell number per genuine owned row. -/
  owned : ∃ ix : Fin cs.length ↪ Fin banks.cells, ∀ i, cs[i].number=(ix i).val
  /-- Receiving-bank base and true original-plus-guessed width of each row. -/
  receiving : ∀ c∈cs, c.external=banks.bank c.number ∧ c.supplied+c.tailWidth ≤ banks.stride
  /-- Actual supplemental record words of each owned cell. -/
  supplements : ∀ c∈cs, supplementWords c.bundles ≤ pre.bound.supplementStride
  /-- Total genuine original bundle count, maximum one-copy marks, and expanded weighted copies. -/
  bundleCount : (cs.map fun c => c.bundles.length).sum ≤ post.bound.bundles
  marked : ∀ c∈cs, ∀ b∈c.bundles, b.positions.length ≤ post.bound.marked
  uses : teamWeighted cs ≤ post.bound.uses

/-- Restrict the actual finite global cell order to the team's owned subset. -/
theorem ownedIndex_of_equiv {l : ReportLayout} {cs : List (ReportCell l)} {C : ℕ} {Team : Type*}
    (team : Fin C → Team) (t : Team) (cells : Fin cs.length ≃ {c : Fin C // team c=t})
    (num : ∀ i, cs[i].number=(cells i).val.val) :
    ∃ ix : Fin cs.length ↪ Fin C, ∀ i, cs[i].number=(ix i).val :=
  ⟨cells.toEmbedding.trans (Function.Embedding.subtype _),num⟩

private theorem bundle_packed_le (bs : List ReportBundle) (W : ℕ)
    (h : ∀ b∈bs, b.positions.length ≤ W) : packedWords bs ≤ bs.length*(1+3*W) := by
  induction bs with
  | nil => simp [packedWords]
  | cons b bs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    have hb := ih tail
    unfold packedWords at hb ⊢
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.succ_mul bs.length]
    omega

theorem teamPacked_le {l : ReportLayout} (cs : List (ReportCell l)) (W : ℕ)
    (h : ∀ c∈cs, ∀ b∈c.bundles, b.positions.length ≤ W) :
    teamPacked cs ≤ (cs.map fun c => c.bundles.length).sum*(1+3*W) := by
  induction cs with
  | nil => simp [teamPacked]
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    have hc := bundle_packed_le c.bundles W head
    have ht := ih tail
    unfold teamPacked at ht ⊢
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    omega

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

theorem ReportAllocation.owned_le (h : ReportAllocation pre post banks l cs q) :
    cs.length ≤ pre.bound.cells := by
  obtain ⟨ix,_⟩ := h.owned
  apply le_trans _ h.bankCells
  simpa using Fintype.card_le_of_injective ix ix.injective

/-- Each actual owned cell has a bank in the physical receive arena. -/
theorem ReportAllocation.bankNumber (h : ReportAllocation pre post banks l cs q)
    (c : ReportCell l) (hc : c∈cs) : c.number < banks.cells := by
  obtain ⟨ix,num⟩ := h.owned
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
  exact (num ⟨i,hi⟩) ▸ (ix ⟨i,hi⟩).isLt

theorem ReportAllocation.number_lt (h : ReportAllocation pre post banks l cs q)
    (c : ReportCell l) (hc : c∈cs) : c.number < pre.bound.cells := (h.bankNumber c hc).trans_le h.bankCells

/-- Exact terminal packed, reference and descriptor cursors stay in the three real
reservations, including the separating one-word gaps. -/
theorem ReportAllocation.ends (h : ReportAllocation pre post banks l cs q) :
    let e := cs.foldl (fun a c => c.after a) q
    e.packed<post.refs ∧ e.refs<post.descriptors ∧ e.descriptors<post.fresh := by
  have length : cs.length ≤ post.bound.cells := h.postCells ▸ h.owned_le
  have p := (teamPacked_le cs post.bound.marked h.marked).trans (Nat.mul_le_mul_right _ h.bundleCount)
  have g := Nat.mul_le_mul_right post.bound.gadgets length
  have r := Nat.mul_le_mul_right post.bound.countWidth g
  have u := h.uses
  obtain ⟨ep,er,ed⟩ := cells_fold_fields cs q
  rw [h.gadgets,h.countWidth,← Nat.mul_assoc] at er
  rw [h.gadgets] at ed
  simp only [h.initial] at ep er ed ⊢
  have rp : post.refs=post.packed+post.bound.bundles*(1+3*post.bound.marked)+1 := rfl
  have dr : post.descriptors=post.refs+(post.bound.cells*post.bound.gadgets*post.bound.countWidth+post.bound.uses)+1 := rfl
  have fd : post.fresh=post.descriptors+5*(post.bound.cells*post.bound.gadgets+post.bound.uses+post.bound.vertices)+1 := rfl
  omega

/-- Every indexed destination is below the next global physical bank. -/
theorem ReportAllocation.banksOrdered (h : ReportAllocation pre post banks l cs q)
    (c : ReportCell l) (hc : c∈cs) : c.banksOrdered q.packed := by
  have n := h.number_lt c hc
  have sb := h.supplements c hc
  obtain ⟨base,room⟩ := h.receiving c hc
  have ext := Nat.mul_le_mul_right banks.stride (h.bankNumber c hc)
  have su := Nat.mul_le_mul_right pre.bound.supplementStride n
  rw [Nat.succ_mul] at ext su
  have before := h.bankBefore
  have last : pre.counters+2*pre.bound.cells ≤ pre.limit := by
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four,
      BeforeTasks.merged]
    omega
  have after : post.start ≤ post.packed := by
    simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]
    omega
  have middle := h.preBefore
  simp only [ReportCell.banksOrdered,base,CellBanks.Layout.bank,h.initial,h.widths,h.supplement,h.stride,h.counters]
  change banks.bankStart+c.number*banks.stride+c.supplied+c.tailWidth ≤ pre.start ∧
    pre.start+c.number+1 ≤ pre.start+pre.bound.cells ∧
    pre.supplement+c.number*pre.bound.supplementStride+supplementWords c.bundles ≤
      pre.supplement+pre.bound.cells*pre.bound.supplementStride ∧ pre.counters+2*c.number+2 ≤ post.packed
  omega

private theorem ReportAllocation.separateRows (h : ReportAllocation pre post banks l cs q)
    (c d : ReportCell l) (hc : c∈cs) (hd : d∈cs) (ne : c.number ≠ d.number) : c.banksApart d := by
  obtain ⟨cbase,cr⟩ := h.receiving c hc
  obtain ⟨dbase,dr⟩ := h.receiving d hd
  have csup := h.supplements c hc
  have dsup := h.supplements d hd
  simp only [ReportCell.banksApart,cbase,dbase,CellBanks.Layout.bank,h.stride]
  rcases lt_or_gt_of_ne ne with hn|hn
  all_goals
    have hr := Nat.mul_le_mul_right banks.stride hn
    have hs := Nat.mul_le_mul_right pre.bound.supplementStride hn
    rw [Nat.succ_mul] at hr hs
    omega

/-- Physical stores for every true owned cell start at or above the receiving arena. -/
theorem ReportAllocation.aboveBankStart (h : ReportAllocation pre post banks l cs q)
    (s : ReportWrite) (hs : s∈cellWrites cs q) : banks.bankStart ≤ s.address := by
  have bb := h.bankBefore
  have ab := h.preBefore
  have ps : pre.start ≤ pre.limit := by rw [pre.footprint]; omega
  have preS : pre.start ≤ pre.supplement := Nat.le_add_right ..
  have preC : pre.supplement ≤ pre.counters := Nat.le_add_right ..
  have lower : post.start ≤ post.packed := by
    simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]
    omega
  have r : post.packed ≤ post.refs := by unfold AfterTasks.refs; omega
  have d : post.refs ≤ post.descriptors := by unfold AfterTasks.descriptors; omega
  rcases cellWrites_range cs q s hs with stream|⟨c,hc,cell⟩
  · simp only [cursorRange,ReportWrite.within,h.initial] at stream
    omega
  · have base := (h.receiving c hc).1
    simp only [cellRange,ReportWrite.within,base,CellBanks.Layout.bank,h.widths,BeforeTasks.tailWidths,
      h.supplement,h.counters] at cell
    omega

/-- Every cell store preserves the earlier shared frame. -/
theorem ReportAllocation.afterFrame (h : ReportAllocation pre post banks l cs q)
    (s : ReportWrite) (hs : s∈cellWrites cs q) : l.frame+96 ≤ s.address :=
  h.frameBefore.trans (h.aboveBankStart s hs)

/-- The low writes stop before the merged counters. High writes stay inside the
actual packed-to-descriptor stream, even when the reserved maxima are larger. -/
theorem ReportAllocation.write_bank_interval (h : ReportAllocation pre post banks l cs q)
    (s : ReportWrite) (hs : s∈cellWrites cs q) :
    s.address+s.data.length ≤ pre.merged ∨
      s.within post.packed (cs.foldl (fun a c => c.after a) q).descriptors := by
  rcases cellWrites_range cs q s hs with streams|⟨c,hc,cell⟩
  · right
    obtain ⟨ep,er,_⟩ := h.ends
    obtain ⟨_,_,ed⟩ := cells_fold_fields cs q
    have r : post.packed ≤ post.refs := by unfold AfterTasks.refs; omega
    have d : post.refs ≤ post.descriptors := by unfold AfterTasks.descriptors; omega
    simp only [cursorRange,ReportWrite.within,h.initial] at streams ep er ed ⊢
    omega
  · left
    obtain ⟨ext,width,supp,_⟩ := h.banksOrdered c hc
    have n := h.number_lt c hc
    have wc : pre.tailWidths ≤ pre.supplement := Nat.le_add_right ..
    have sc : pre.supplement ≤ pre.counters := Nat.le_add_right ..
    simp only [cellRange,ReportWrite.within,h.widths,h.supplement,h.counters] at cell ext width supp
    change s.address+s.data.length ≤ pre.counters+2*pre.bound.cells
    omega

/-- Cell writes leave untouched the task windows and cube lookup banks. -/
theorem ReportAllocation.outsideMiddle (h : ReportAllocation pre post banks l cs q)
    (s : ReportWrite) (hs : s∈cellWrites cs q) : s.address+s.data.length ≤ pre.merged ∨ post.packed ≤ s.address :=
  (h.write_bank_interval s hs).imp_right And.left

/-- Every report store ends before the typed call windows or lies between the
post-task packed base and the true terminal five-word descriptor cursor. -/
theorem ReportAllocation.write_zone (h : ReportAllocation pre post banks l cs q)
    (s : ReportWrite) (hs : s∈cellWrites cs q) :
    s.address+s.data.length ≤ pre.limit ∨
      post.packed ≤ s.address ∧ s.address+s.data.length ≤ (cs.foldl (fun a c => c.after a) q).descriptors := by
  apply (h.write_bank_interval s hs).imp_left
  intro low
  simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four]
  omega

/-- All native store blocks, including the final frame-35 count, are pairwise
disjoint in the allocated receiving, pre-task and post-task banks. -/
theorem ReportAllocation.prepareWrites_pairwise (h : ReportAllocation pre post banks l cs q) :
    (prepareWrites cs q).Pairwise ReportWrite.apart := by
  have distinct : cs.Pairwise ReportCell.banksApart := by
    obtain ⟨ix,num⟩ := h.owned
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    apply h.separateRows _ _ (List.getElem_mem ..) (List.getElem_mem ..)
    change cs[(⟨i,hi⟩ : Fin cs.length)].number ≠ cs[(⟨j,hj⟩ : Fin cs.length)].number
    rw [num,num]
    intro eq
    have x := ix.injective (Fin.ext eq)
    exact (Nat.ne_of_lt lt) (congrArg Fin.val x)
  obtain ⟨p,r,_⟩ := h.ends
  rw [prepareWrites,List.pairwise_append]
  refine ⟨cellWrites_pairwise cs q h.banksOrdered distinct ?_,by simp,?_⟩
  · have qr : q.refs=post.refs := h.initial ▸ rfl
    have qd : q.descriptors=post.descriptors := h.initial ▸ rfl
    exact ⟨p.le.trans qr.ge,r.le.trans qd.ge⟩
  · intro s hs t ht
    obtain rfl := List.mem_singleton.mp ht
    right
    have a := h.afterFrame s hs
    simp
    omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end
