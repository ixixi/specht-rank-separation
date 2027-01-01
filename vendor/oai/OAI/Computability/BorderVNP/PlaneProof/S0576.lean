module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0565
public import OAI.Computability.BorderVNP.PlaneProof.S0487B
public import OAI.Computability.BorderVNP.PlaneProof.S0401B
public import OAI.Computability.BorderVNP.PlaneProof.S0377
public import OAI.Computability.BorderVNP.PlaneProof.S0569
public import OAI.Computability.BorderVNP.PlaneProof.S0540B
public import OAI.Computability.BorderVNP.PlaneProof.S0541
public import OAI.Computability.BorderVNP.PlaneProof.S0566
public import OAI.Computability.BorderVNP.PlaneProof.S0521
public import OAI.Computability.BorderVNP.PlaneProof.S0521B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarPlacementExtents

/-! # The private placement extents for the installed calendar and its original rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "n₁" => l+1
local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local notation "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local notation "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description


open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter Diagonal.CellEntries

attribute [local instance] portFintype
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "physical₁" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local notation3 (prettyPrint := false) "wired₁" => wiringWith (prog₁) (program₁) physical₁ (pins₁) (ℓ₁) (l+1) ec₁ (geo₁).fits
local notation3 (prettyPrint := false) "names₁" => (cal.frozenWitness).routedFine position
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "seed₁[" v "]" => (plan₁).frozenLeaf (tape₁) (order₁) position
  cal.frozenWitness tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "free₁" => (physical₁).enrichedFree (prog₁) (program₁) (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "task₁" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "netAt[" v "," h "]" =>
  EnrichedTape.network (pins:=pins₁) (prog₁) (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (seed₁[v]) rfl h
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁[v]) (plan₁).compiled.machine.epoch T₁).term h).val
local notation3 (prettyPrint := false) "cellsAt[" v "," h "]" => fun site : (netAt[v,h]).Site =>
  owners₁ (reduceMove (EnrichedOuter.depth S (d₁+1) T₁) ((stageAt[v,h]).route.origin site))
local notation3 (prettyPrint := false) "hostsAt[" v "," h "]" =>
  originalDescriptionRows (plan₁).compiled.machine (seed₁[v]) h dir₁ rfl (order₁)

set_option maxHeartbeats 3500000 in
/-- Each physical receiving cell pays for its own supplied words, the quadratic gap
and its resident original rows. The full scan of all original rows fits the same
numerical stride. Both statements use the actual installed sewn network. -/
theorem SignedCalendarAt.frozenSites_placement_extents
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (history : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index) :
    (task₁).cube.cellStride = 3*(r₁*(l+1))^2+1 ∧
      ∀ c, (Packing.CellAddresses.suppliedSize (netAt[values,history]) (cellsAt[values,history]) c+
        (task₁).p.privateGap+(∑ j : Fin J₁,
          if (cellsAt[values,history]) ((hostsAt[values,history]) j)=c then description else 0)
          ≤ (task₁).cube.cellStride) ∧
        Packing.CellAddresses.suppliedSize (netAt[values,history]) (cellsAt[values,history]) c+
          (task₁).p.privateGap+J₁*description ≤ 3*(r₁*(l+1))^2+1 := by
  refine ⟨rfl,?_⟩
  have loads : (plan₁).SewnCellLoads grid.count ℓ₁ := by rw [←grid.link_eq]; exact grid.cellLoads _ _
  exact (plan₁).frozen_signed_placement_extents (prog₁) (geo₁).fits cal.frozenWitness position tag₁
    sites₁ edges₁ ports₁ values x₁ free₁ grid.count loads history owners₁ (hostsAt[values,history])
    (fun n small => grid.placementSpan ((l+1)^2) n le_rfl small)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenOwnedReportData

/-! # Private reports on one genuine returned owned tuple -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open CubeHeaderInstall CubeArena TeamContraction TeamContraction.JointHeader LocalRow Transmission
open VPVNP.BurstRAM
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R : ℕ} {P A : Type} [Fintype A] {bits : P → ℕ} (N : Network D P bits)
    (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells) (recv : A → Fin t.cube.cells) (size : A → ℕ)
    {D₀ : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pub : Arg → Word w} {base : ℕ}
    {slotted : Memory w} (f : BroadcastFrame) (old : Fin 81 → Word w)
    (fresh gates outputs width off ell : ℕ) {origin : ℕ} (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (G : List Bool) (claims : List (List Bool)) (pad X : ℕ)
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
local notation3 (prettyPrint := false) "mem" => Packing.Directory.ISA.publish slotted (pub 0).val base (D₀.directory pp lp)
local notation3 (prettyPrint := false) "frame" => (pub 0).val
local notation3 (prettyPrint := false) "dir" => LabelIndex.layout frame (readings mem)
local notation "table" => bases origin t.cube.cables t.cube.cells D₀.entries
local notation "ctl" => controlsBase origin t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)
variable (room : PinnedRawInput (ar := t.cube) (D := D₀) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
    f old fresh gates outputs width off ell
      (controlsBase origin t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)) G claims pad raw R X)
local notation3 (prettyPrint := false) "number" => finCongr room.cells.symm
local notation3 (prettyPrint := false) "labels" =>
  meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d
    ((Nat.succ_pos 1).trans_le room.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s labels recv size


variable {cb lb polyWord o ns np : ℕ} {σ : Type} [Fintype P] [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : σ → Bool}
    (original : Fin D₀.entries → N.Site) (live : Fin (D₀.teams*D₀.sites) → P)
    (team : Fin (R+1)) (host : Fin D₀.entries → Fin t.cube.cells)
    (header : Fin D₀.entries → BundleHeader) (body factors : Fin D₀.entries → List CellSparse.Factor)
    (src : Fin D₀.entries → ℕ → Bool) {bankBits gap : ℕ} {profile : Memory w}
local notation "aux" => (fun v => Site.size (state v))
local notation "key" => (fun v => Fin.val (cell v))
local notation "report" => reportLayout t.before t.after frame ctl t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation "bd" => t.bundleLayout frame ctl D₀.entries
local notation "rows" => t.controlRows team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
local notation3 (prettyPrint := false) "payload" b => fun j => physicalBundle (header j) (body j) (factors j) (b j)

local notation3 (prettyPrint := false) "reported" => fun j : Fin D₀.entries => physicalBundle (header j) (body j) (factors j) (src j)
local notation3 (prettyPrint := false) "bundlesAt" c => (Packing.BundleDirectory.sourceRows host c).map reported

set_option maxHeartbeats 1800000 in
/-- On the same owned memory that supplied the successful control scan, take
the actual frozen report directory and its physical sparse continuations.
The sampling program reads exactly the selected source rows in ordinal order. -/
theorem owned_local_report_source
    (edgeOrd : N.CrossingEdge cell ↪ Fin (dir).cableCount) (dataOrd : A ↪ Fin (dir).deliveryCount)
    (traffic : RowPlacement (networkRows N cell recv size) (fromTables dir (readings mem) room.labels.endpoints)
      number (edgeOrd.sumMap dataOrd))
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg mem)
    (q : NativeAssignments.Routed (b := t.cube.b) (s := t.cube.s) owns)
    (spells : ∀ h : t.cube.header.cap=declarationCap t.cube.n t.cube.header.d t.cube.header.blocks t.cube.b t.cube.h t.cube.s,
      h ▸ raw = broadcast t.cube.b t.cube.s q.1)
    (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
    (written : ℕ → ℕ) {ownedPub : Arg → Word w} {ownedMac : TeamOpcode.Macros w 8}
    {ownedReg : Bank w} {out : Memory w}
    (entry : NativeEntry t.cube frame ctl (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)) R
      (powerHeaderImage t.cube f.dst (readings z.val.2.2)) (readings mem) written)
    (control : FrozenControlEntry t
      (t.openInputs team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
        D₀.entries bankBits host header) frame (ownedPub 0).val ctl (Bases.ends table) w
        (fun c => suppliedSize N cell c) written (readings out))
    (pointers : written (frame+44)=t.after.descriptors ∧ written (frame+81)=t.cube.stop ∧
      written (frame+95)=t.p.parameters)
    (space : t.OpenRoom frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites) D₀.entries (2^bankBits) w)
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings profile))
    (net : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c,(F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^polyWord)
    (privatePlace : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings profile) D₀.entries (readings slotted))
    (low : frame+112 ≤ base) (reserve : base+7*D₀.candidates ≤ origin)
    (rest : Frame σ (Outputs o polyWord)) (wf : polyWord ≤ w)
    (words : ∀ i : Fin ((t.cube.cells+(D₀.entries+t.cube.cells))+o),
      profile (origin+t.cube.cables*3+Packing.RoutingOutputs.count t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)+i.val)=
        word w (ParseBatchSort.value fun j => (withPrivateViews F (siteID ∘ original) rest).eval x (.inl (i,j))))
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool) :
    let ret := OpenSuffix.hostImage frame (readings out)
    let cs := directoryCells bd rows report host reported (grouped bd host reported ret) digits
    SameReportCells cs
      ((routedSourceReports t.cube N cell owns slot labels (fun _ => report) host (payload (fun _ _ => false))
        (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)).cells q team) ∧
    ((∀ c : Fin t.cube.cells, suppliedSize N cell c+gap≤t.cube.cellStride) →
    (∀ c : Fin t.cube.cells, t.p.report.gadgets*t.p.report.countWidth+weightedCopies (bundlesAt c.val)≤gap) →
    (∀ c : Fin t.cube.cells, supplementWords (bundlesAt c.val)≤t.p.report.supplementStride) →
    (∀ j : Fin D₀.entries,(reported j).positions.length≤t.p.report.marked) →
    (∑ j,(reported j).useCount)≤t.p.report.uses →
    (∀ j,(∃ c∈cs,(host j).val=c.number) → (reported j).delivered report D₀.description ret ∧
      (reported j).SiteRoom report w D₀.description) →
    SiteIntervals cs D₀.description t.cube.cellStride →
    (∀ c∈cs,c.privateWires+c.supplied+c.tailWidth<2^w) →
    t.p.siteWidth≤w → t.p.siteWidth+t.p.bodyCap<2^w →
    ∀ {a b c : ℕ}, t.endAddress w a b c<2^w →
    (∀ (advance : Returns SignedPrep.controls ownedPub ownedMac ownedReg out)
      (reportRun : Returns prepareCellReports ownedPub ownedMac advance.val.2.1 advance.val.2.2),
      PreparedReportInput ownedPub advance.val.2.2 cs t.after.reportCursor D₀.description →
      ReportAllocation t.before t.after (t.cube.cellWriter frame ctl (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)))
        report cs t.after.reportCursor →
      Nonempty (ArgumentInput ownedPub ownedMac reportRun.val.2.1 reportRun.val.2.2)) →
    ∃ candidate : LocalReportData ownedPub ownedMac ownedReg out,
      SameReportCells candidate.cells
        ((routedSourceReports t.cube N cell owns slot labels (fun _ => report) host (payload (fun _ _ => false))
          (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)).cells q team)) := by
  intro ret cs
  have keep : CubeAllocation.HostRetention t.cube frame (readings mem) written (readings out) :=
    ⟨control.retained.primary,fun i hi sep₁ sep₂ => (control.retained.lower i hi sep₁ sep₂).trans (entry.low i hi),
      control.retained.tables⟩
  have normalize {a b : ℕ} (eqn : b=a) : (List.finRange a).map (finCongr eqn).symm=List.finRange b := by
    subst b
    simp
  have sourceRows := pinned_signed_report_source (o:=o) (x:=x) (bankBits:=bankBits) (gap:=gap) (profile:=profile) N t cell recv size f old fresh gates outputs width off ell mac reg G
    claims pad X raw room state siteID edgeID portID F original live team host header body factors src edgeOrd dataOrd traffic z
  have roster : (List.finRange (dir).cells).map (number).symm=List.finRange t.cube.cells := normalize room.cells.symm
  rw [roster] at sourceRows
  have cells := sourceRows q spells slot written (readings out) entry keep control.placement space image net codes fit
    privatePlace low reserve rest wf words digits
  refine ⟨cells,?_⟩
  intro allocation charges supplement marked expanded delivered intervals privateFits siteWidth fieldsWidth a b c limit args
  have receive (j : Fin t.cube.cells) :
      readings out ((Bases.ends table)+2*t.cube.cables+j.val)+
        (t.p.report.gadgets*t.p.report.countWidth+weightedCopies (bundlesAt j.val))≤t.cube.cellStride := by
    rw [control.receive]
    exact (Nat.add_le_add_left (charges j) _).trans (allocation j)
  have preparation := t.signedReportPreparation (mac:=ownedMac) (s:=ownedReg) host reported digits
    (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)) D₀.description control.ready control.placement space control.frame
    control.controlWord (control.report_inputs pointers) control.controls control.frameEnd receive supplement marked expanded
    delivered intervals privateFits siteWidth fieldsWidth limit
  let data := t.signedLocalReportData host reported digits
    (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)) D₀.description control.ready control.placement space control.frame
    control.controlWord (control.report_inputs pointers) control.controls control.frameEnd receive supplement marked expanded
    delivered intervals privateFits siteWidth fieldsWidth limit
    (fun ret reportRun => args ret reportRun (preparation.2 ret) preparation.1)
  exact ⟨data,cells⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointReceivedArguments

/-! # Reading the argument scanner directly from the returned joint route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock RoutingISA.Transmission
open RoutingISA.CompactMachine CellMacro.Generator BorderVNP.Cube BorderVNP.Cube.Physical Routing
open scoped Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {receive : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext wire D pp lp receive origin stride H pins}
    {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    {group : Fin ar.header.d → Fin (R+1)} {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    (U : Fin (R+1) → PinStart SparseExterior.driver n w) (a : PinStart.JointPrefix id U)
    (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count (PinStart.ownedVisits (ar:=ar) U a))

include writer symbols handoff

set_option maxHeartbeats 1200000 in
/-- The scanner's words and its complete pair payloads come from the real
common and local route rows, after the actual constant installation on this
tuple. The full bits of each received tape are available before the owned or
report scans impose further checks. -/
theorem SharedWriters.received_on_joint_prefix (u : Fin (R+1)) :
    let V := PinStart.visits id U (a u)
    let frame := readings (U u).pub 0
    let owner := fun x => (group x).val
    ar.ReplayRoom w frame ∧ ar.ScannerWords frame u.val decl.1.val owner
      (readings (U u).pub) (readings V.constants.val.2.2) decl.2 ∧
      LocalReceived ar frame u.val decl owner V.constants.val.2.2 := by
  intro V frame owner
  obtain ⟨_,run⟩ := handoff.install u
  obtain ⟨words,views⟩ := writer.replayInputs_after_install ar decl group symbols u template id count
    handoff.banks handoff.spacing (handoff.room u) (handoff.table u) (handoff.frame u) (handoff.source u)
    (handoff.fits u) (handoff.fields u) run
  have pub : (U u).pub=(H u).pub := handoff.pub u
  have room : ar.ReplayRoom w frame := by rw [show frame=readings (H u).pub 0 from congrFun (congrArg readings pub) 0]; exact handoff.room u
  rw [←pub] at words views
  refine ⟨room,words,?_⟩
  intro p high localOwner
  exact ⟨f.receivedRows g group p,(writer.declaredRows symbols p).2.2.1,views p high localOwner⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPinnedBroadcastReadback

/-! # Recover the exact accepted signed broadcast from its returned writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeArena CubeHeaderInstall
open TeamContraction.JointHeader Transmission DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {slotted : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {widths : I → ℕ}
    (P : SlottedWriter ar D pp lp pins pub slotted base cell id widths)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (raw : Broadcast ar.n ar.header.d ar.header.cap)
    (R X : ℕ)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=slotted) (base:=base)
      f old fresh gates outputs width off ell controls G claims pad raw R X)
local notation3 (prettyPrint := false) "published" => Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0569 (broadcast_of_decoded)

include P room in
set_option maxHeartbeats 1200000 in

/-- The returning public checker first proves the Boolean spelling is in
range. Agreement of its decoded numbers with the routed assignment then
determines all bits of the original broadcast. -/
theorem WriterHistory.broadcast_of_pinned_decode {reg doneReg : Bank w} {es : List (TeamRAM.Event w)} {doneMem : Memory w}
    (W : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg published es doneReg doneMem)
    (own : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) own)
    (same : (Fin.ofNat (ar.n+1) (readCode (ar.n+1) raw.1),fun pair j => readCode (ar.header.cap+1) (raw.2 pair j)) =
      Scatter.Assignment.Routed.trueDeclaration ar.b ar.s q.1) :
    (show ar.header.cap=declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s by rw [room.geometry]; rfl) ▸
      raw=broadcast ar.b ar.s q.1 := by
  obtain ⟨_,_,_,_,_,_,beforeWriter,_⟩ :=
    P.raw_schedule f old fresh gates outputs width off ell controls mac reg G claims pad raw R X room.boot room.geometry
      room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena room.labels room.cells room.teamCount
      room.teamArena room.budget room.million room.scaled room.controlLow room.pointers room.processors room.payload room.fields
      room.rawSpace room.records
  exact broadcast_of_decoded ar own q raw _ (beforeWriter.sound W.prefixRun).1.1 same

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end
