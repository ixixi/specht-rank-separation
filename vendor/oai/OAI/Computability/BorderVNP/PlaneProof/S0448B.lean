module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0398
public import OAI.Computability.BorderVNP.PlaneProof.S0441
public import OAI.Computability.BorderVNP.PlaneProof.S0387
public import OAI.Computability.BorderVNP.PlaneProof.S0259
public import OAI.Computability.BorderVNP.PlaneProof.S0439B
public import OAI.Computability.BorderVNP.PlaneProof.S0441B
public import OAI.Computability.BorderVNP.PlaneProof.S0420
public import OAI.Computability.BorderVNP.PlaneProof.S0140

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalEnrichedGuardedHistory

/-! # Original verifier choices on a fixed accepted public history

The positive program first chooses one shared history. Within its fiber the
guarded integer cell assignments are equivalent to the actual summands of the
numbered expansion. The raw field values do not affect this equivalence. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance guardedHistoryBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j


open BorderVNP.Cube.Physical NativeAssignments Packing.CellAddresses Packing.BottomReports
open Packing.Inherited Site.Programs ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar

variable (q : (packHistory bottom M.epoch T).Index)
    (code : PairedParameters k s ↪ ℕ) {ns se np : ℕ} (origSite : (W.routedFine position).Site ↪ Fin ns)
    (origEdge : (W.routedFine position).Edge ↪ Fin se) (origPort : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)

local notation3 (prettyPrint := false) "net" => network p fit position free count M bottom installed q
local notation3 (prettyPrint := false) "occurrences" => tags p fit W position free count M bottom installed y hy pos hg q
local notation3 (prettyPrint := false) "leaves" => (EnrichedOuter.fan S)^T
local notation3 (prettyPrint := false) "origins" => Fin leaves × (Fin axes → Deck (gridDepth+2))
local notation3 (prettyPrint := false) "slabs" => fun j : origins => W.seedSlab position code origSite origEdge origPort j.2
local notation3 (prettyPrint := false) "decode" => W.bottomChoicesEquiv position origEdge slabs (fun _ => rfl)
local notation3 (prettyPrint := false) "teams" => (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count).symm

variable {cells cn cd cb ch cK cs sv ed pt demand : ℕ}
    (tile : (network p fit position free count M bottom installed q).Site → Fin cells)
    (siteID : (network p fit position free count M bottom installed q).Site ↪ Fin sv)
    (edgeID : (network p fit position free count M bottom installed q).Edge ↪ Fin ed)
    (portID : FreeBlock R (tileCount axes gridDepth) ↪ Fin pt)
    (state : Site.Programs (network p fit position free count M bottom installed q))
    (host : (Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2))) ↪
      (network p fit position free count M bottom installed q).Site)
    (recv : Fin demand → Fin cells) (demandWidth : Fin demand → ℕ)
    {edges : ℕ} (cross : (network p fit position free count M bottom installed q).CrossingEdge tile ≃ Fin edges)
    (hd : 0 < cd) (hb : 0 < ch*cb) {load : ℝ} {cellBound : ℕ}
    (budget : PackedLabelBudget (network p fit position free count M bottom installed q) tile recv demandWidth
      load cellBound (cd^(cn+1)))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))
    (num : Gadget ↪ ℕ) (owner : Fin sv → ℕ) (report : Fin cells → List (List ℕ))

local notation3 (prettyPrint := false) "orderC" => List.finRange cells
private theorem all_cells (c : ℕ) : (List.finRange c).toFinset = Finset.univ := by ext; simp
local notation3 (prettyPrint := false) "placement" => PacketPlacement.ofNativeMean (K := cK) teams cs net tile recv demandWidth cross orderC
  (List.nodup_finRange _) (all_cells _) hd hb budget
local notation3 (prettyPrint := false) "slots" => meanPackedEmbedding net tile recv demandWidth cross orderC (List.nodup_finRange _)
  (all_cells _) cn cd hd hb budget
local notation3 (prettyPrint := false) "owners" => fun sel : Packet cn cd (blocksFor load (ch*cb) (cd^(cn+1))) → Selector cn cK ch =>
  greedyOwner R cb cs (meanPackedLabel net tile recv demandWidth orderC cn cd hd) recv demandWidth sel
local notation3 (prettyPrint := false) "cellBank" => (c : Fin cells) → Fin (externalBase net tile c (placedSize net state)) → Bool
local notation3 (prettyPrint := false) "guard" => GuardedCores net tile siteID edgeID portID state owners slots bank owner report

/-- Recover the original private assignment of every verifier copy and one
passing path of the exact packet on this history. Both directions use the
same original fine cable numbering and physical shared payload. -/
noncomputable def guardedMeanHistoryEquiv
    (widths : ∀ j : origins, (state (host j)).birth.work = copies*(slabs j).stride)
    (model : ∀ z, TagModels net edgeID portID state (occurrences (decode z)).tags num
      (carryPred host (birthPredicate slabs (fun _ => copies) z)))
    (stored : ∀ v, owner (siteID v) = (tile v).val)
    (locality : ∀ v, (state v).birth.Local)
    (schema : ∀ v, (state v).program.Schema) (relative : ∀ v, (state v).program.RelativeBoxes) :
    {a : Routed (b := cb) (s := cs) owners × cellBank // guard a.1 a.2} ≃
      (Σ z : Fin leaves → Fin copies → W.Hidden position, (placement).Passing (occurrences z) bank cubePos) :=
  nativeMeanCoreEquiv net tile siteID edgeID portID state host slabs (fun _ => copies) widths teams recv
    demandWidth cross orderC (List.nodup_finRange _) (all_cells _) hd hb budget bank num decode occurrences model
    owner report stored locality schema relative cubePos


local notation3 (prettyPrint := false) "pinned" => PinnedRaw (s := cs) net tile state owners slots

/-- On the actual routing domain, remove the duplicate endpoint padding
proof and recover the original assignments. The chosen exterior payload and
the local unverified core vectors pass unchanged to the inverse cell map. -/
noncomputable def guardedPinnedMeanHistoryEquiv
    (widths : ∀ j : origins, (state (host j)).birth.work = copies*(slabs j).stride)
    (model : ∀ z, TagModels net edgeID portID state (occurrences (decode z)).tags num
      (carryPred host (birthPredicate slabs (fun _ => copies) z)))
    (stored : ∀ v, owner (siteID v) = (tile v).val)
    (locality : ∀ v, (state v).birth.Local)
    (schema : ∀ v, (state v).program.Schema) (relative : ∀ v, (state v).program.RelativeBoxes) :
    {a : pinned // guard a.1.val a.2} ≃
      (Σ z : Fin leaves → Fin copies → W.Hidden position, (placement).Passing (occurrences z) bank cubePos) :=
  (pinnedGuardsEquiv net tile siteID edgeID portID state owners slots bank owner report).trans
    (nativeMeanCoreEquiv net tile siteID edgeID portID state host slabs (fun _ => copies) widths teams recv
      demandWidth cross orderC (List.nodup_finRange _) (all_cells _) hd hb budget bank num decode occurrences model
      owner report stored locality schema relative cubePos)

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReportBatchFiber

/-! # The ordered batch of checked reports and genuine private auxiliary tapes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse Packing.BottomReports FiniteDiagonal.CellTrace
open scoped Classical

/-- Data fixed before an owned cell guesses its counts and source uses. -/
structure AssignedCell (l : ReportLayout) where
  /-- The per-cell report whose tape is filled with the guessed bits. -/
  report : ReportCell l
  /-- The directory before the bundle-use records are appended. -/
  initial : Directory
  /-- Number of private Boolean wires assigned by this cell. -/
  privateWires : ℕ
  /-- The values on those private wires. -/
  assignment : Fin privateWires → Bool
  /-- Boundary bits following the private assignment. -/
  boundary : List Bool
  /-- The ordered bundles whose uses are recorded in the report. -/
  bundles : List Bundle
  /-- Observed guard outcomes and their optional indices, in order. -/
  observations : List (Bool × Option ℕ)

variable {l : ReportLayout}

/-- Concatenate the private assignment and the boundary bits. -/
def AssignedCell.pre (s : AssignedCell l) := List.ofFn s.assignment ++ s.boundary

/-- Append bundle-use records after the private, boundary and count fields. -/
def AssignedCell.augmented (s : AssignedCell l) := appendRows s.initial
  (supplements (s.privateWires+s.boundary.length+l.gadgets*l.countWidth) s.bundles)

/-- The canonical report tail determined by the observations and bundle uses. -/
noncomputable def AssignedCell.spelling (s : AssignedCell l) :=
  canonicalTail s.observations l.gadgets l.countWidth s.pre s.bundles

/-- Local data of a genuine passing assignment, stated entirely in terms
of the stored source, true count range, and the actual typed clock. -/
structure AssignedCell.Passing (s : AssignedCell l) (w order : ℕ) : Prop where
  positiveWord : 0 < w
  unsigned : s.initial.SignFree
  layout : s.initial.reportedCounts=countFields (s.privateWires+s.boundary.length) l.gadgets l.countWidth
  seen : ∀ t, s.initial.guardedObservations (lookup (s.pre++t))=some s.observations
  core : ∀ b ∈ s.bundles, b.CorePass s.pre
  uses : (s.report.bundles.map ReportBundle.useCount).sum=(s.bundles.map Bundle.useBits).sum
  range : ∀ i ∈ s.observations.filterMap Prod.snd, i < l.gadgets
  fit : ∀ i : Fin l.gadgets, (s.observations.filterMap Prod.snd).count i.val < 2^l.countWidth
  widths : s.initial.ProfileWidths
  clock : ∀ x : Fin s.report.tailWidth → Bool,
    Copied.FitsClock s.augmented w order s.privateWires (s.boundary++List.ofFn x)

theorem AssignedCell.spelling_length {s : AssignedCell l} {w order : ℕ} (h : s.Passing w order) :
    s.spelling.length=s.report.tailWidth := by
  simp only [spelling,canonicalTail,List.length_append,countPart_length,useTape_length,ReportCell.tailWidth,h.uses]

/-- The copied evaluator accepts this report on the augmented directory with the specified return. -/
def AssignedCell.Returns (s : AssignedCell l) (w order : ℕ) (r : ReportCell l) (ret : List Bool × Bool) : Prop :=
  Copied.Accepted s.augmented w order s.assignment (s.boundary++r.bits) ret.1 ret.2

/-- Classification at the arbitrary physical cursor of this cell in its
team's raw report choice stream. -/
theorem AssignedCell.native (s : AssignedCell l) (w order : ℕ) (h : s.Passing w order) :
    ∃ u : List Bool, ∀ (a : ℕ → Bool) (p : ℕ) (ret : List Bool × Bool),
      s.Returns w order (s.report.withTape a p) ret ↔
      (s.report.withTape a p).bits=s.spelling ∧ ret=(u,false) := by
  obtain ⟨u,hu⟩ := fixed_native_cell s.report s.initial s.assignment s.boundary s.bundles s.observations
    h.unsigned h.layout h.seen h.core h.uses h.range h.fit h.positiveWord h.widths h.clock
  refine ⟨u,fun a p ret => ?_⟩
  rw [Returns,ReportCell.withTape_bits]
  rcases ret with ⟨t,sg⟩
  exact (hu (fun i => a (p+i.val)) t sg).trans (by simp only [Prod.mk.injEq]; rfl)

/-- Per-cell native tape and sign in exactly the order of the report batch. -/
def BatchReturns (w order : ℕ) : List (AssignedCell l) → List (ReportCell l) → List (List Bool × Bool) → Prop
  | [],[],[] => True
  | s::ss,r::rs,t::ts => s.Returns w order r t ∧ BatchReturns w order ss rs ts
  | _,_,_ => False

/-- All successful native cells in a team force exactly one raw report byte
string and exactly one residual tape per cell. Conversely these prescribed
choices return, with positive sign at every cell. -/
theorem batch_native (w order : ℕ) (ss : List (AssignedCell l)) (ok : ∀ s ∈ ss, s.Passing w order) :
    ∃ aux : List (List Bool), ∀ (a : ℕ → Bool) (p : ℕ) (returns : List (List Bool × Bool)),
      let rows := tapeCells a p (ss.map AssignedCell.report)
      BatchReturns w order ss rows returns ↔
        reportBits rows = ss.flatMap AssignedCell.spelling ∧ returns=aux.map (fun u => (u,false)) := by
  induction ss with
  | nil =>
    refine ⟨[],fun a p returns => ?_⟩
    cases returns <;> simp [tapeCells,BatchReturns,reportBits]
  | cons s ss ih =>
    obtain ⟨u,hu⟩ := s.native w order (ok s List.mem_cons_self)
    obtain ⟨us,hus⟩ := ih (fun s h => ok s (.tail _ h))
    refine ⟨u::us,fun a p returns => ?_⟩
    cases returns with
    | nil => simp [tapeCells,BatchReturns]
    | cons t ts =>
      simp only [List.map_cons,tapeCells,BatchReturns,hu,hus,reportBits,List.flatMap_cons,List.cons.injEq]
      have len : (s.report.withTape a p).bits.length = s.spelling.length := by
        rw [ReportCell.bits_length,ReportCell.withTape_tailWidth,s.spelling_length (ok s List.mem_cons_self)]
      constructor
      · rintro ⟨⟨hr,ht⟩,hs,hts⟩
        exact ⟨congrArg₂ List.append hr hs,ht,hts⟩
      · rintro ⟨eqn,ht,hts⟩
        obtain ⟨hr,hs⟩ := List.append_inj eqn len
        exact ⟨⟨hr,ht⟩,hs,hts⟩

/-- The canonical batch word always has the exact length of the report
arena. This lets a real native choice tape realize it, including an empty
batch, empty gadget fields and zero-use sites. -/
theorem batch_spelling_length (w order : ℕ) (ss : List (AssignedCell l)) (ok : ∀ s ∈ ss, s.Passing w order) :
    (ss.flatMap AssignedCell.spelling).length=(reportBits (ss.map AssignedCell.report)).length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.flatMap_cons,List.map_cons,reportBits,List.length_append,ReportCell.bits_length]
    exact congrArg₂ Nat.add (s.spelling_length (ok s List.mem_cons_self)) (ih (fun v hv => ok v (.tail _ hv)))

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalAlignedTally

/-! # The length-aligned native subtotal program serializes the physical path's monomial data

The native common prefix is expressed using current physical owners. After each local
row is checked, its column totals supply the original mathematical parameter powers and
gadget multiplicities at the exact little-endian addresses used by the residue reader.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM
open DiagonalTallyMaterialize RoutingISA
open DiagonalResidueRAM (word)
open scoped BigOperators Classical

variable {n d blocks b h K s D B T H U w : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry (Fin H) (Fin U)))
    (x : Ports bits) (pos : Packet n d blocks → TableEntry n b h K s → Fin U)
    (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
    (label : Cell → Label (n+1) d) (team : Fin d → Fin T)
    (a : Path N cell n d blocks b h K s) (t : Fin T)
    (o : Orders tags words label team a t) (uses : PowerSlot (Fin T) (Fin H) B → UseRead)
    (cells : ∀ c : Cell, CellRead {v : N.Site // cell v = c} U)
    (packets : Packet n d blocks × Vertex (n+1) → PacketRead)

/-- Actual aligned RAM execution from the operand directory and physical broadcast. The low-to-high
word bits at the end are the totals of the physical path tally for this same assignment.
This remains valid when the selected gadget scalar is zero in the ambient field. -/
theorem aligned_path_tallies (arena : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (state : Bank w) (mem : Memory w) (ptr : ℕ) (hT : arena.teams = T) (dim : arena.dim = H+U)
    (own : arena.team = t.val)
    (useBit : ∀ i, (uses i).bit = words.localUse (pathEdges slot a) (fun _ p => x p.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v = c}) g,
      (((cells c).observed v).filterMap Prod.snd).count g.val =
        (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g) :
    ∀ os : List Operand, (os.map Operand.pair).Perm
      ((operands tags pos words label team a t o uses cells packets).map Operand.pair) →
    let rows := fun (i : Fin arena.teams) (j : Fin arena.dim) =>
      physicalRow slot tags x pos words label team a (Fin.cast hT i) (Fin.cast dim j)
    arena.alignedSeed pub mem ptr → arena.Fits w (pub 0).val → (pub 0).val+101 < 2^w →
    supplied mem arena.fresh ptr os →
    (∀ q, operandReads ptr os q → outsidePointers (pub 0).val q ∧ q ≠ (pub 0).val+34) →
    (∀ q, arena.raw≤q → q<arena.raw+(arena.teams*arena.dim)*arena.width → outsidePointers (pub 0).val q ∧ q ≠ (pub 0).val+34) →
    arena.count = o.nUse + o.nCell*U + o.nVertex →
    DiagonalTallyBits.WordsAt mem arena.raw (DiagonalTallyRAM.broadcast arena.width rows) →
    (∀ i c, rows i c < 2^arena.width) → (∀ c, ∑ i, rows i c < 2^w) →
    ∃ es z mz, Runs pub mac alignedAllocateAndEvaluate state mem es z mz ∧
      traceCost es ≤ alignTallies.slots+allocateTallies.slots + arena.work w os ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) ∧
      ∀ c : Fin (H+U), ∀ j<w, mz ((arena.bitFrame w).dst+(c.val*w+j)) =
        word w (((∑ i : Fin T, tallyRow (pathTally slot tags x pos words label team a) i c).testBit j).toNat) := by
  intro os perm rows seed fit dir ops sep raw count bits rowFit sumFit
  have localCounts (c : Fin arena.dim) : arena.localRow os c.val = rows ⟨arena.team,fit.team⟩ c := by
    have castTeam : Fin.cast hT ⟨arena.team,fit.team⟩ = t := Fin.ext own
    unfold rows
    rw [castTeam]
    exact (increment_pair_perm perm arena.frame.localBase c.val).trans
      (increment_eq_row slot tags x pos words label team a t o uses cells packets arena.frame.localBase
        (Fin.cast dim c) useBit siteID)
  obtain ⟨es,z,mz,run,cost,good,result⟩ := alignedAllocateAndEvaluate_natural_runs arena pub mac state mem os ptr rows
    seed fit dir ops sep raw ((by simpa only [List.length_map] using perm.length_eq : os.length =
      (operands tags pos words label team a t o uses cells packets).length).trans
      ((operands_length tags pos words label team a t o uses cells packets).trans count.symm))
    (fun op hm => by
      obtain ⟨other,ho,eq⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map.mpr ⟨op,hm,rfl⟩))
      rw [←eq,dim]
      exact operands_coordinates tags pos words label team a t o uses cells packets other ho)
    bits localCounts rowFit sumFit
  refine ⟨es,z,mz,run,cost,good,fun c j hj => ?_⟩
  have value := result (Fin.cast dim.symm c) j hj
  have eq : (∑ i, rows i (Fin.cast dim.symm c)) =
      ∑ i : Fin T, tallyRow (pathTally slot tags x pos words label team a) i c := by
    change (∑ i, physicalRow slot tags x pos words label team a ((finCongr hT) i) (Fin.cast dim (Fin.cast dim.symm c))) = _
    rw [Fin.cast_cast,Fin.cast_eq_self,(finCongr hT).sum_comp (fun i => physicalRow slot tags x pos words label team a i c),
      sum_physicalRow]
  exact value.trans (congrArg (fun z : ℕ => word w (z.testBit j).toNat) eq)

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsAllocation

/-! # Disjoint physical regions of the finite report preparer

Each owned global cell has one fixed-stride receiving bank, one tail width
and two supplement counters. These same allocated intervals supply all
chronological header reads, including when the field-report width is zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open RoutingISA DiagonalTallyAllocation

/-- Actual frame pointers of the finite preparer in the public pre-task allocation. -/
def allocatedLayout (pre : BeforeTasks) (frame control scalars digits : ℕ) : Layout :=
  ⟨frame,control,pre.six,pre.counters,pre.tailWidths,scalars,digits⟩

/-- This row lies in the receive-bank reservation for its true global cell. -/
def Row.InBank (r : Row) (banks : CellBanks.Layout) : Prop :=
  r.number < banks.cells ∧ r.base=banks.bank r.number ∧ r.canonical+r.bits.length ≤ banks.stride

variable {pre : BeforeTasks} {banks : CellBanks.Layout} {frame control scalars digits : ℕ}
local notation "alloc" => allocatedLayout pre frame control scalars digits

private theorem prefixBounds (pre : BeforeTasks) :
    pre.tailWidths=pre.start ∧ pre.tailWidths+pre.bound.cells ≤ pre.counters ∧
    pre.counters+2*pre.bound.cells ≤ pre.four ∧ pre.four+4*pre.bound.cells=pre.six ∧
    pre.six+6*pre.bound.cells ≤ pre.limit := by
  simp only [BeforeTasks.tailWidths,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.four,
    BeforeTasks.merged,BeforeTasks.six,BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges]
  exact ⟨trivial,by omega,by omega,trivial,by omega⟩

private theorem bankEnd {r : Row} (hr : r.InBank banks) :
    r.start+r.bits.length ≤ banks.bankStart+banks.cells*banks.stride := by
  obtain ⟨num,base,len⟩ := hr
  have endBank := Nat.mul_le_mul_right banks.stride (show r.number+1 ≤ banks.cells by omega)
  simp only [Nat.add_mul,Nat.one_mul] at endBank
  simp only [Row.start,base,CellBanks.Layout.bank]
  omega

/-- The counter pair, width, and guessed bits of an actual row are separated
using the single receive-bank and pre-task partition endpoints. -/
theorem row_separated_le {r : Row} (hr : r.InBank banks) (cells : banks.cells ≤ pre.bound.cells)
    (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start) : r.Separated alloc := by
  have hb := bankEnd hr
  have num := hr.1
  have ⟨ts,tc,cf,_,_⟩ := prefixBounds pre
  unfold Row.Separated
  simp only [allocatedLayout]
  refine ⟨⟨by omega,by omega⟩,?_⟩
  intro a h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h <;> right <;> omega

private theorem bankApart {r z : Row} (hr : r.InBank banks) (hz : z.InBank banks)
    (distinct : r.number ≠ z.number) : r.start+r.bits.length ≤ z.base ∨ z.start+z.bits.length ≤ r.base := by
  obtain ⟨_,rb,rf⟩ := hr
  obtain ⟨_,zb,zf⟩ := hz
  simp only [Row.start,rb,zb,CellBanks.Layout.bank]
  rcases lt_or_gt_of_ne distinct with h|h
  · have bound := Nat.mul_le_mul_right banks.stride (show r.number+1 ≤ z.number by omega)
    simp only [Nat.add_mul,Nat.one_mul] at bound
    left; omega
  · have bound := Nat.mul_le_mul_right banks.stride (show z.number+1 ≤ r.number by omega)
    simp only [Nat.add_mul,Nat.one_mul] at bound
    right; omega

/-- Specialization to an allocation of exactly the physical cell count. -/
theorem row_separated {r : Row} (hr : r.InBank banks) (cells : banks.cells=pre.bound.cells)
    (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start) : r.Separated alloc :=
  row_separated_le hr cells.le bankBefore

/-- Distinct genuine global row numbers ensure that every write of one row
lies outside every write of the other, even for adjacent counter pairs. -/
theorem row_apart_le {r z : Row} (hr : r.InBank banks) (hz : z.InBank banks)
    (cells : banks.cells ≤ pre.bound.cells) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (distinct : r.number ≠ z.number) (a : ℕ) (ha : ¬ r.Outside alloc a) : z.Outside alloc a := by
  have rEnd := bankEnd hr
  have zEnd := bankEnd hz
  have rn := hr.1
  have zn := hz.1
  have ⟨ts,tc,cf,_,_⟩ := prefixBounds pre
  have adj := bankApart hr hz distinct
  unfold Row.Outside at ha ⊢
  simp only [allocatedLayout] at ha ⊢
  have rstart : r.base ≤ r.start := Nat.le_add_right ..
  have zstart : z.base ≤ z.start := Nat.le_add_right ..
  omega

/-- Specialization to an allocation of exactly the physical cell count. -/
theorem row_apart {r z : Row} (hr : r.InBank banks) (hz : z.InBank banks)
    (cells : banks.cells=pre.bound.cells) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (distinct : r.number ≠ z.number) (a : ℕ) (ha : ¬ r.Outside alloc a) : z.Outside alloc a :=
  row_apart_le hr hz cells.le bankBefore distinct a ha

/-- Previously delivered input bits survive all row stores, including the
new report bits for the same cell. -/
theorem supplied_outside_of_banks {r z : Row} (hr : r.InBank banks) (hz : z.InBank banks)
    (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (same : r.number=z.number → r=z) {i : ℕ} (hi : i < r.canonical) : z.Outside alloc (r.base+i) := by
  have rend := bankEnd hr
  have zn := hz.1
  have ⟨ts,tc,_,_,_⟩ := prefixBounds pre
  by_cases eq : r.number=z.number
  · obtain rfl := same eq
    simp only [Row.Outside,allocatedLayout,Row.start] at *
    omega
  · have adj := bankApart hr hz eq
    simp only [Row.Outside,allocatedLayout,Row.start] at *
    omega

/-- Specialization to an allocation of exactly the physical cell count. -/
theorem supplied_outside {r z : Row} (hr : r.InBank banks) (hz : z.InBank banks)
    (cells : banks.cells=pre.bound.cells) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (same : r.number=z.number → r=z) {i : ℕ} (hi : i < r.canonical) : z.Outside alloc (r.base+i) := by
  have rend := bankEnd hr
  have zn := hz.1
  have ⟨ts,tc,_,_,_⟩ := prefixBounds pre
  by_cases eq : r.number=z.number
  · obtain rfl := same eq
    simp only [Row.Outside,allocatedLayout,Row.start] at *
    omega
  · have adj := bankApart hr hz eq
    simp only [Row.Outside,allocatedLayout,Row.start] at *
    omega

/-- The entire report and counter region precedes every word in the public
four- and six-word tables and all subsequent memory. -/
theorem beyond_four_outside_le {r : Row} (hr : r.InBank banks) (cells : banks.cells ≤ pre.bound.cells)
    (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start) {a : ℕ} (after : pre.four ≤ a) :
    r.Outside alloc a := by
  have bound := bankEnd hr
  have num := hr.1
  have ⟨ts,tc,cf,_,_⟩ := prefixBounds pre
  simp only [Row.Outside,allocatedLayout]
  omega

/-- Specialization to an allocation of exactly the physical cell count. -/
theorem beyond_four_outside {r : Row} (hr : r.InBank banks) (cells : banks.cells=pre.bound.cells)
    (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start) {a : ℕ} (after : pre.four ≤ a) :
    r.Outside alloc a :=
  beyond_four_outside_le hr cells.le bankBefore after

/-- Each occupied header and its counter and receive-bank addresses fit even
when the physical cells are a strict subset of the reserved public capacity. -/
theorem row_fits_of_allocation {w : ℕ} {r : Row} {i : ℕ} (hr : r.InBank banks)
    (cells : banks.cells ≤ pre.bound.cells) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (fit : pre.limit < 2^w) (rank : i < pre.bound.cells) (width : r.bits.length=scalars*digits) :
    r.Fits alloc w (pre.six+6*i) := by
  have rend := bankEnd hr
  have num := hr.1
  obtain ⟨ts,tc,cf,fs,stop⟩ := prefixBounds pre
  simp only [Row.Fits,allocatedLayout]
  exact ⟨by omega,by omega,by omega,by omega,width⟩

/-- Numeric row room and immutable actual headers suffice for the chronological
native inputs also when additional unused cells are reserved. -/
theorem inputs_allocated_le {w : ℕ} (rows : List Row) (m : ℕ → ℕ)
    (cells : banks.cells ≤ pre.bound.cells) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (fit : pre.limit < 2^w) (count : rows.length ≤ pre.bound.cells)
    (incoming : ∀ i : Fin rows.length, rows[i].InBank banks)
    (width : ∀ i : Fin rows.length, rows[i].bits.length=scalars*digits)
    (stored : ∀ i : Fin rows.length, rows[i].Stored (pre.six+6*i.val) m) :
    Inputs alloc w rows pre.six m := by
  apply inputs_from_stored _ _ _ _ _ stored
  · intro i
    exact row_fits_of_allocation (incoming i) cells bankBefore fit (i.isLt.trans_le count) (width i)
  · intro i j _ k
    apply beyond_four_outside_le (incoming i) cells bankBefore
    have h := (prefixBounds pre).2.2.2.1
    omega

/-- Numeric row room and immutable actual headers suffice for the entire
chronological native report input predicate. No pairwise read/write
separation condition on headers is needed. -/
theorem inputs_allocated {w : ℕ} (rows : List Row) (m : ℕ → ℕ)
    (cells : banks.cells=pre.bound.cells) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (fit : pre.limit < 2^w) (count : rows.length ≤ pre.bound.cells)
    (incoming : ∀ i : Fin rows.length, rows[i].InBank banks)
    (width : ∀ i : Fin rows.length, rows[i].bits.length=scalars*digits)
    (stored : ∀ i : Fin rows.length, rows[i].Stored (pre.six+6*i.val) m) :
    Inputs alloc w rows pre.six m :=
  inputs_allocated_le rows m cells.le bankBefore fit count incoming width stored

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end
