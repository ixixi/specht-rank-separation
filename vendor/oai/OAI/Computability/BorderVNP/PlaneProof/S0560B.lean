module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0551
public import OAI.Computability.BorderVNP.PlaneProof.S0536
public import OAI.Computability.BorderVNP.PlaneProof.S0518
public import OAI.Computability.BorderVNP.PlaneProof.S0551B
public import OAI.Computability.BorderVNP.PlaneProof.S0396
public import OAI.Computability.BorderVNP.PlaneProof.S0380
public import OAI.Computability.BorderVNP.PlaneProof.S0456
public import OAI.Computability.BorderVNP.PlaneProof.S0449B
public import OAI.Computability.BorderVNP.PlaneProof.S0544B
public import OAI.Computability.BorderVNP.PlaneProof.S0549B
public import OAI.Computability.BorderVNP.PlaneProof.S0524B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCanonicalIndividualReturns

/-! # Individual native returns from the supported core's canonical report family -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

/-- A successful chronological batch checks every privately indexed cell at
the same ordinal of its processor's returned report list. -/
theorem BatchReturns.cell {w n : ℕ} {l : ReportLayout} {ss : List (AssignedCell l)}
    {rs : List (ReportCell l)} {ts : List (List Bool × Bool)} (ok : BatchReturns w n ss rs ts)
    (i : ℕ) (hi : i<ss.length) (hj : i<rs.length) :
    ∃ ret,(ss[i]).Returns w n rs[i] ret := by
  induction ss generalizing rs ts i with
  | nil => simp at hi
  | cons s ss ih =>
    cases rs with
    | nil => simp at hj
    | cons r rs =>
      cases ts with
      | nil => exact False.elim ok
      | cons t ts =>
        cases i with
        | zero => exact ⟨t,ok.1⟩
        | succ i => exact ih ok.2 i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)

end DiagonalTallyCellReports

namespace Cube.Physical.NativeAssignments.ReceivedRows

open Crossing CellSparse Packing.CellAddresses Packing.BottomReports Packing.Inherited
open RoutingISA RoutingISA.Evaluator DiagonalTallyCellReports DiagonalResidueRAM

variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P] {bits : P → ℕ}
    {l : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)
local notation3 (prettyPrint := false) "ss" => R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw
local notation3 (prettyPrint := false) "row" => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw
local notation3 (prettyPrint := false) "eqv" => R.physicalReportEquiv N cell siteID edgeID portID state owners slot ports
  owner bottom q raw R.cells (fun _ => rfl)

/-- Each owned cell inherits the passing guard of its processor's array. -/
theorem assignedAt_passing {w₀ input : ℕ} (pass : ∀ t c,c∈ss t → c.Passing w₀ input)
    (j : Σ t,Fin (R.cells t).length) : (row j.1 j.2).Passing w₀ input :=
  pass j.1 _ (List.mem_ofFn.mpr ⟨j.2,rfl⟩)

/-- On the actual positive report proposal obtained by inverting the core's
own report map, every assigned cell has its genuine native private return.
The report stream includes all teams and carries the actual physical data. -/
theorem canonical_individual_returns {w₀ input : ℕ} (pass : ∀ t c,c∈ss t → c.Passing w₀ input) :
    let rr := canonicalReports ss pass
    let proposal := (eqv).symm rr
    ∀ j : (t : Fin T) × Fin (R.cells t).length,∃ ret,(row j.1 j.2).Returns w₀ input
      (R.reportedWithTape (R.sourceReportStream proposal) (fun _ => 0) (R.order j)) ret := by
  intro rr proposal j
  have returned := (nativeReports_iff ss pass rr).2 rfl
  obtain ⟨ts,batch⟩ := returned j.1
  have fixedRows : (proposal j.1).val=(rr j.1).val :=
    R.physicalReportEquiv_symm_rows N cell siteID edgeID portID state owners slot ports owner bottom q raw
      R.cells (fun _ => rfl) rr j.1
  rw [←fixedRows] at batch
  have left : j.2.val<(ss j.1).length := by simpa only [ReceivedRows.assigned,List.length_ofFn] using j.2.isLt
  have right : j.2.val<(proposal j.1).val.length := by rw [(proposal j.1).length]; exact j.2.isLt
  have found := batch.cell j.2.val left right
  rw [R.reportedWithTape_source proposal j.1 j.2]
  simpa only [ReceivedRows.assigned,List.getElem_ofFn,List.get_eq_getElem,Fin.val_cast] using found

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalRetainedBankExtension

/-! # Reading retained report bundles before and after a native return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports Inherited
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open BorderVNP.Cube.Physical.NativeAssignments CellAddresses
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {N leaves : ℕ} (origin : Fin N ≃ Fin leaves × (Fin q → Deck (depth+2)))
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s) (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    {copies : ℕ} (slot base : Fin N → ℕ)

attribute [local instance] reportDeckEq

variable {D' C ns : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (net : Network D' P bits) (cell : net.Site → Fin C) (siteID : net.Site ↪ Fin ns) (programs : Site.Programs net)
    (host : Fin leaves × (Fin q → Deck (depth+2)) ↪ net.Site)
    (width : ∀ z, (programs (host z)).birth.work=copies*(W.seedSlab position code sites edges ports z.2).stride)

local notation3 (prettyPrint := false) "size" => placedSize net programs
local notation3 (prettyPrint := false) "home" j => cell (host (origin j))
include width in
/-- Every selected operand lies inside the retained work slab in its true host's native
private bank. Appending the complete returned report preserves the whole source bundle. -/
theorem retainedBundle_host_bank_append (guessed : ∀ c, Fin (guessedSize net cell c) → Bool)
    (staged : ∀ c, Fin (siteSize net cell c (placedSize net programs)) → Bool)
    (supplied : ∀ c, Fin (suppliedSize net cell c) → Bool)
    (address : ∀ j, base j=siteBase net cell (home j) siteID size ⟨host (origin j),rfl⟩)
    (tail : Fin C → List Bool) (j : Fin N) :
    W.retainedBundle (copies:=copies) position origin code sites edges ports channels groups slot base
      (fun i => lookup ((CellAddresses.bank net cell (home i) (placedSize net programs)
        (guessed (home i)) (staged (home i)) (supplied (home i)))++tail (home i))) j =
    W.retainedBundle (copies:=copies) position origin code sites edges ports channels groups slot base
      (fun i => lookup (CellAddresses.bank net cell (home i) (placedSize net programs)
        (guessed (home i)) (staged (home i)) (supplied (home i)))) j := by
  apply W.seedUseBundle_append
  rw [address j]
  let x := host (origin j)
  have privateLength : copies*(W.seedSlab position code sites edges ports (origin j).2).stride ≤ size x := by
    rw [←width (origin j)]
    exact (programs x).retention.work_le.trans (Nat.le_add_right _ _)
  have room := siteBase_fits net cell (home j) siteID size ⟨x,rfl⟩
  let c₀ := cell x
  have bankLength : guessedSize net cell c₀+siteSize net cell c₀ size ≤
      (CellAddresses.bank net cell c₀ (placedSize net programs) (guessed c₀) (staged c₀) (supplied c₀)).length := by
    simp only [CellAddresses.bank,List.length_append,List.length_ofFn]
    omega
  exact (Nat.add_le_add_left privateLength _).trans (room.trans bankLength)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReceivedCanonicalGuard

/-! # The returning owned cell's full augmented guard on its global row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open DiagonalTallyCellReports Packing.BottomReports CellSparse
open scoped Classical

variable {T C w n : ℕ} {l : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)
    (tape : Fin T → ℕ → Bool) (start : Fin T → ℕ)
    (assigned : ((t : Fin T) × Fin (R.cells t).length) → AssignedCell l)
    (same : ∀ j,(assigned j).report=(R.cells j.1).get j.2)
    (passes : ∀ j,(assigned j).Passing w n)
    (returns : ∀ j, ∃ ret,(assigned j).Returns w n (R.reportedWithTape tape start (R.order j)) ret)

include same passes returns in
/-- The actual returning cell has preserved its private and supplied extents.
Its complete supplemented directory sees its original observations on the full
returned bank, before the lead processor reads the tally. -/
theorem returnedCertificate (c : Fin C) :
    let j := R.order.symm c
    let s := assigned j
    let out := R.reportedWithTape tape start c
    out.privateWires=s.report.privateWires ∧ out.supplied=s.report.supplied ∧
    (appendRows s.initial (supplements (s.pre.length+l.gadgets*l.countWidth) s.bundles)).guardedObservations
      (lookup (s.pre++out.bits))=some s.observations := by
  obtain ⟨j,rfl⟩ := R.order.surjective c
  simp only [Equiv.symm_apply_apply]
  let s := assigned j
  let atBit := start j.1+(((R.cells j.1).take j.2.val).map ReportCell.tailWidth).sum
  have atRow : R.reportedWithTape tape start (R.order j)=s.report.withTape (tape j.1) atBit := by
    rw [same]
    exact R.reportedWithTape_at tape start j.1 j.2
  obtain ⟨ret,run⟩ := returns j
  rw [atRow] at run ⊢
  have actual := (passes j).canonical_augmented (s.report.withTape (tape j.1) atBit)
  obtain ⟨_,classify⟩ := s.native w n (passes j)
  have spelling := ((classify (tape j.1) atBit ret).mp run).1
  refine ⟨rfl,rfl,actual ?_ spelling⟩
  change ((tapeBundles (tape j.1) _ s.report.bundles).map ReportBundle.useCount).sum=(s.bundles.map Bundle.useBits).sum
  rw [tapeBundles_useCount]
  exact (passes j).uses

end Cube.Physical.NativeAssignments.ReceivedRows

namespace Cube.Physical.NativeAssignments.ReceivedRows

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited CellSparse DiagonalTallyCellReports
open scoped Classical
variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {l : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle)
    (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

local notation3 (prettyPrint := false) "key" => (fun v => (cell v).val)
local notation3 (prettyPrint := false) "progs" => (fun v => (state v).program)
local notation3 (prettyPrint := false) "size" => placedSize N state
local notation3 (prettyPrint := false) "guessed" c => privateWires N cell size c (raw c)
local notation3 (prettyPrint := false) "staged" c => privateStaging N cell size c (raw c)
local notation3 (prettyPrint := false) "supplied" c => pathSupply N cell edgeID portID owners slot ports q c
local notation3 (prettyPrint := false) "originalBank" c => bank N cell c size (guessed c) (staged c) (supplied c)


local notation3 (prettyPrint := false) "src" => fun j : (u : Fin T) × Fin (R.cells u).length =>
  R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw j.1 j.2
local notation3 (prettyPrint := false) "initial" c => FinalCell.directory owner N key siteID edgeID portID progs (Fin.val c)
  (R.countReports N cell state c)

/-- The actual physical cell ordinal reads its full accepted augmented guard on
the original staged assignment and the ordered bits returned to that ordinal. -/
theorem returnedCertificate_assignedAt {w order : ℕ} (tape : Fin T → ℕ → Bool) (start : Fin T → ℕ)
    (passes : ∀ j,(src j).Passing w order)
    (returns : ∀ j, ∃ ret,(src j).Returns w order (R.reportedWithTape tape start (R.order j)) ret)
    (c : Fin C) :
    let out := R.reportedWithTape tape start c
    (appendRows (initial c) (supplements ((originalBank c).length+l.gadgets*l.countWidth) (bottom c))).guardedObservations
      (lookup ((originalBank c)++out.bits))=some (src (R.order.symm c)).observations := by
  intro out
  let i := R.order.symm c
  let s := src i
  have atCell : R.order ⟨i.1,i.2⟩=c := R.order.apply_symm_apply c
  have p : s.pre=(originalBank c) :=
    (R.assignedAt_pre N cell siteID edgeID portID state owners slot ports owner bottom q raw i.1 i.2).trans
      (congrArg (fun u => originalBank u) atCell)
  have d : s.initial=(initial c) :=
    (R.assignedAt_directory N cell siteID edgeID portID state owners slot ports owner bottom q raw i.1 i.2).trans
      (congrArg (fun u => initial u) atCell)
  have rows : s.bundles=bottom c := congrArg bottom atCell
  have receipt := (R.returnedCertificate tape start src (fun _ => rfl) passes returns c).2.2
  change (appendRows s.initial (supplements (s.pre.length+l.gadgets*l.countWidth) s.bundles)).guardedObservations
    (lookup (s.pre++out.bits)) = some s.observations at receipt
  rw [d,p,rows] at receipt
  exact receipt

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalEnrichedReturnedReaders

/-! # Signed operand readers for the actual exterior-sewn source history -/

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

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance returnedReportTeams {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j


open Inherited BorderVNP.Cube.Physical DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open GridPlacement CellSparse GridBoxes BottomReports
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

variable (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position)
    {cn cd blocks cb ch ck cs : ℕ} {C : ℕ}
    {cell : (network p fit position free count M bottom installed q).Site → Fin C}
    (slot : LiveBit (network p fit position free count M bottom installed q) cell ↪ Slot cn cd blocks (ch*cb))
    (path : Physical.Path (network p fit position free count M bottom installed q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))


variable {N : ℕ} (origin : Fin N ≃ Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2)))
    (label : Fin C → Label (cn+1) cd) (owners : Fin cd → Fin (R+1))
    {l : ReportLayout} (param : PairedParameters k s ≃ Fin l.parameters) (scalar : Gadget ≃ Fin l.gadgets)

local notation "fan₀" => EnrichedOuter.fan S
local notation "tag₀" => tags p fit W position free count M bottom installed y hy pos hg q z
local notation "batch₀" => SewnTape.teamNumber fan₀ T copies R count

open NativeLedger

set_option quotPrecheck false
attribute [local instance] WiredWitness.reportDeckEq

local notation "ntags" => numberTables param scalar (tag₀).tags
local notation "nwords" => (tag₀).words.number batch₀ param scalar
local notation "powner" => pathCellOwner label owners path
local notation "host" => originalReportCell (cell := cell) p fit position free count M bottom installed q origin
local notation "weightOwner" => fun u => powner (host (W.weightRow position origin u))
local notation "readOwner" => routedPowerOwner ntags nwords label owners path
local notation "code" => param.toEmbedding.trans Fin.valEmbedding
local notation "Weight" => WeightSites (k+1) _ r (Fin.last k)

variable {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : (Fin r × Fin (publicWidth (tapeTemplate p fit pins))) ↪ Fin np)
    (channels : ((Fin axes → Deck (gridDepth+2)) × Direction axes) ↪ Fin qe)
    (groups : Fin (tileCount axes gridDepth) ↪ Fin qa)
    (boxSlot offset : Fin N → ℕ) (physical : Fin N → ℕ → Bool)
local notation "start₀" => W.retainedReportStart position origin
local notation "bundle₀" => W.retainedBundle (copies := copies) position origin code sites edges ports channels groups boxSlot offset physical

open NativeAssignments
variable (rc : ReceivedRows (fun _ : Fin (R+1) => l) C) (tape : Fin (R+1) → ℕ → Bool)
    (start : Fin (R+1) → ℕ) (cursor : Fin (R+1) → ReportCursor)
local notation3 (prettyPrint := false) "reports" => rc.reportedWithTape tape start
local notation3 (prettyPrint := false) "observed" => SeedReportObserved p fit W position free count M bottom installed y hy pos hg q z
  slot path bank origin param sites edges ports channels groups boxSlot offset physical
local notation3 (prettyPrint := false) "readReport" => ReportCellReaders slot ntags bank path reports

/-- Construct all six operand conditions of the native finish from the accepted
cell readouts and the original named verifier's actual chronological source list. -/
noncomputable def numberedReportReaders
    (hosts : ∀ j : (t : Fin (R+1)) × Fin (rc.cells t).length,powner (rc.order j)=j.1)
    (grouped : ∀ c,(reports c).bundles=(BundleDirectory.sourceRows host c.val).map bundle₀)
    (seen : observed) (counts : readReport) (t : Fin (R+1)) :
    let o := rc.ledgerOrder ntags nwords label owners path hosts t
    ReportReaders slot ntags bank nwords label owners path t (Orders.withNativeVertices ntags nwords label owners path t o) reports := by
  let chosen (u : Fin (R+1)) := Orders.withNativeVertices ntags nwords label owners path u
    (rc.ledgerOrder ntags nwords label owners path hosts u)
  let bits := numberedPathUseRead p fit W position free count M bottom installed y hy pos hg q z
    (cell:=cell) path origin label owners param scalar sites edges ports channels groups boxSlot offset physical reports grouped chosen cursor
  let source := numberedSeedReportSource p fit W position free count M bottom installed y hy pos hg q z
    (cell:=cell) path origin label owners param scalar sites edges ports channels groups boxSlot offset physical t (chosen t) reports grouped
  exact ⟨bits,counts.cells,source,numberedPathUseRead_bit p fit W position free count M bottom installed y hy pos hg q z
      slot path bank origin label owners param scalar sites edges ports channels groups boxSlot offset physical reports grouped chosen cursor seen,
    numberedPathUseRead_pair p fit W position free count M bottom installed y hy pos hg q z slot path bank origin
      label owners param scalar sites edges ports channels groups boxSlot offset physical reports grouped chosen cursor seen t,
    counts.siteID,counts.fields,counts.digits⟩

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalActualSourceCellAllocation

/-! # Allocation of the original signed report rows in the installed cell banks -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace RoutingISA.SignedTaskArena

open Packing BundleDirectory DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0549B (sourceLocalOrder)

variable (t : Layout) {frame control bundles : ℕ}
    (home : Fin bundles → Fin t.cube.cells) (source : Fin bundles → ReportBundle)
    (team : Fin t.cube.cells → Fin t.cube.teams) (who : ℕ → ℕ)
    (assigned : ∀ c : Fin t.cube.cells, who c.val=(team c).val) (supply privateWidth : ℕ → ℕ)
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
local notation "chart" => reportLayout t.before t.after frame control t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation "bank" => fun c => t.cube.cellBank+c*t.cube.cellStride

include assigned in
/-- The stable original-bundle grouping fits the physical report allocation on
each selected team, including a team with an empty ownership fiber. -/
theorem Layout.sourceCellsAllocation (u : Fin t.cube.teams) (axis : Fin (t.cube.n+1))
    (frameBefore : frame+96 ≤ t.cube.cellBank) (cells : t.cube.cells ≤ t.p.report.cells)
    (bundlesFit : bundles ≤ t.p.report.bundles)
    (receive : ∀ c : Fin t.cube.cells, supply c.val+
      (t.p.report.gadgets*t.p.report.countWidth+weightedCopies ((sourceRows home c.val).map source)) ≤ t.cube.cellStride)
    (supp : ∀ c : Fin t.cube.cells, supplementWords ((sourceRows home c.val).map source) ≤ t.p.report.supplementStride)
    (marks : ∀ j, (source j).positions.length ≤ t.p.report.marked)
    (expanded : (∑ j, (source j).useCount) ≤ t.p.report.uses) :
    ReportAllocation t.before t.after (t.cube.cellWriter frame control axis) chart
      (sourceCells chart home source u.val who bank supply privateWidth digits) t.after.reportCursor := by
  let cs := sourceCells chart home source u.val who bank supply privateWidth digits
  let charts := fun _ : Fin t.cube.teams => chart
  let ordinal := sourceLocalOrder charts home source team who assigned bank supply privateWidth (fun _ => digits) u
  let rc := receivedSourceRows charts home source team who assigned bank supply privateWidth (fun _ => digits)
  have number (i : Fin cs.length) : cs[i].number=(ordinal i).val.val := rc.number u i
  have grouped (i : Fin cs.length) : cs[i].bundles=(sourceRows home (ordinal i).val.val).map source := by
    rw [←number i]
    have member : cs[i] ∈ cs := List.getElem_mem i.isLt
    obtain ⟨c,_,eq⟩ := List.mem_map.mp member
    exact (congrArg (fun row : ReportCell chart => row.bundles=(sourceRows home row.number).map source) eq).mp rfl
  have after : t.before.limit ≤ t.after.start := by
    change t.before.limit ≤ t.before.limit+3*t.cube.cells+7*t.cube.cells+
      t.p.scratchStride*t.cube.cells+t.p.burstStride*t.cube.cells
    omega
  have past : t.cube.stop ≤ t.before.start := by
    apply LE.le.trans _ t.constants_le_before
    unfold CubeConstants.arenaEnd CubeConstants.idBase
    omega
  apply ReportAllocation.of_sourceRows_le t.before t.after (t.cube.cellWriter frame control axis)
    frame control t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop cs home team u ordinal source
    number grouped le_rfl cells rfl frameBefore past after _ supp bundlesFit marks expanded
  intro c hc
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
  exact ⟨rfl,receive ⟨j,List.mem_range.mp (List.mem_filter.mp hj).1⟩⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end
