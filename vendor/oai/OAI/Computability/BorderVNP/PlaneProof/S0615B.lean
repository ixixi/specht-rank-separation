module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0598B
public import OAI.Computability.BorderVNP.PlaneProof.S0601
public import OAI.Computability.BorderVNP.PlaneProof.S0583B
public import OAI.Computability.BorderVNP.PlaneProof.S0590B
public import OAI.Computability.BorderVNP.PlaneProof.S0566
public import OAI.Computability.BorderVNP.PlaneProof.S0489B
public import OAI.Computability.BorderVNP.PlaneProof.S0448
public import OAI.Computability.BorderVNP.PlaneProof.S0599B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalVisitedRetainedReportWords

/-! # Reading the selected writer's published words on its original report return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP VPVNP.BurstRAM FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports
open BorderVNP.Cube BorderVNP.Cube.Physical Packing Evaluator.ScheduleClock

variable {R n w : ℕ} (task : SignedTaskArena.Layout)
    (U : Fin (R+1) → PinStart SparseExterior.driver n w) {u : Fin (R+1)}
    (active : (U u).Prefix task.id)
local notation3 (prettyPrint := false) "V" => visits task.id U active
local notation3 (prettyPrint := false) "pub" => (U u).pub
local notation3 (prettyPrint := false) "head" => (pub 0).val

/-- The report following the original return reads the initial directory from the
same placed memory using its actual public frame word. -/
theorem retainedReportWords
    {placed : Memory w} {first base : ℕ} {records : List Directory.Row}
    {written : ℕ → ℕ} (frame : first=head)
    (retained : CubeAllocation.HostRetention task.cube head
      (readings (Directory.ISA.publish placed first base records)) written (readings (V).owned.val.2.2))
    {J bankBits offsets ctl live ports : ℕ} (home : Fin J → Fin task.cube.cells)
    (headers : Fin J → BottomReports.BundleHeader)
    (ready : OpenSuffix.Ready (task.openInputs u.val head offsets ctl live ports J bankBits home headers)
      head (readings (V).owned.val.2.2) w)
    (placement : OpenSuffix.Placement (task.openInputs u.val head offsets ctl live ports J bankBits home headers)
      task.cube task.before head (readings (V).owned.val.2.2))
    {L : ReportLayout} {cells : List (ReportCell L)} {q : ReportCursor} {width : ℕ}
    (seed : PreparedReportInput pub (V).controls.val.2.2 cells q width)
    {banks : CellBanks.Layout} (allocation : ReportAllocation task.before task.after banks L cells q)
    (start : banks.bankStart=task.cube.cellBank) :
    SignedTaskArena.ReportWords task head (readings (Directory.ISA.publish placed head base records)) written
      (readings (V).reports.val.2.2) true := by
  subst first
  exact task.signed_report_words home headers (V).controls (V).reports seed retained ready placement allocation start

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarReportGeometryRep

/-! # Representation of the selected report lookup fields on the original network -/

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
set_option maxHeartbeats 3600000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {schedule₀ : PackedHistoryCircuit.Normalized.SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales schedule₀ (cube.pred+1) extra}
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
local notation "J₁" => (EnrichedOuter.fan (e:=paid) schedule₀)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)
local notation3 (prettyPrint := false) "task₁" => cal.frozenTask grid qpos position chart reader chargeFit

open GeometryAdviceRate TeamContraction.JointHeader Cube.Physical Packing.BottomReports DiagonalTallyCellReports
open CellEntries Shortening Shortening.Adaptive BorderVNP.Epoch.Round Diagonal.ExternalSew.RowTrace
attribute [local instance] portFintype

local notation3 (prettyPrint := false) "blank" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0)
  (fun _ _ => false) (fun _ _ _ => false)
local notation3 (prettyPrint := false) "P₁" => (withStartup (signedBody (cube.cubeID paid))).program
local notation3 (prettyPrint := false) "nameSite" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Site).toEmbedding
local notation3 (prettyPrint := false) "nameEdge" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Edge).toEmbedding
local notation3 (prettyPrint := false) "namePort" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "data₁" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "t₁" => (located₁).raw.reserve ceiling₁
local notation3 (prettyPrint := false) "external₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "wired₁" => wiringWith (prog₁) (P₁) (data₁) (pins₁) (ℓ₁) (l+1) (ec₁) (geo₁).fits

local notation3 (prettyPrint := false) "tag" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "channels" => (groupedGridRows (tape₁) axes d₁ (order₁) position copies₁).edge
local notation3 (prettyPrint := false) "groups" => (Equiv.refl (Fin tiles)).toEmbedding
local notation3 (prettyPrint := false) "orderJ" => finProdFinEquiv.symm.trans
  ((Equiv.refl (Fin ((EnrichedOuter.fan (e:=paid) schedule₀)^T₁))).prodCongr (order₁))
local notation3 (prettyPrint := false) "origin₁" => Allocation.dest
  ((initial₁).next+7*(dir₁).candidates) cap₁ (t₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "control₁" => RoutingOutputs.controlsBase (origin₁)
  (task₁).cube.cables (task₁).cube.cells (dir₁).entries ((dir₁).teams*(dir₁).sites)
local notation3 (prettyPrint := false) "report₁" => DiagonalTallyAllocation.reportLayout (task₁).before (task₁).after
  (initial₁).frame (control₁) (task₁).p.parameters (task₁).p.siteWidth (task₁).p.bodyCap (task₁).cube.stop

local notation3 (prettyPrint := false) "sourceBundle" => cal.frozenWitness.retainedBundle
  (copies:=copies₁) position (orderJ) tag nameSite nameEdge namePort channels groups

local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false
local notation3 (prettyPrint := false) "seed₁[" v "]" => (plan₁).frozenLeaf (tape₁) (order₁) position
  cal.frozenWitness tag nameSite nameEdge namePort v x₁
local notation3 (prettyPrint := false) "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth schedule₀ (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "free₁" => (data₁).enrichedFree (prog₁) (P₁) (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "netAt[" v "," h "]" =>
  EnrichedTape.network (pins:=pins₁) (prog₁) (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (seed₁[v]) rfl h
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁[v]) (plan₁).compiled.machine.epoch T₁).term h).val
local notation3 (prettyPrint := false) "cellsAt[" v "," h "]" => fun site : (netAt[v,h]).Site =>
  owners₁ (reduceMove (EnrichedOuter.depth schedule₀ (d₁+1) T₁) ((stageAt[v,h]).route.origin site))
local notation3 (prettyPrint := false) "hostsAt[" v "," h "]" =>
  originalDescriptionRows (plan₁).compiled.machine (seed₁[v]) h dir₁ rfl (order₁)


open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs


local notation3 (prettyPrint := false) "roundNames" => fun t i v => (RowTrace.seedNumber schedule₀ (d₁+1) t i v).val
local notation3 (prettyPrint := false) "fullIDs" => cube.scalarNumber paid
local notation3 (prettyPrint := false) "paidID" => fun z : paid.Entry => fullIDs (.inl z)
local notation3 (prettyPrint := false) "seedIndex" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d₁))
local notation3 (prettyPrint := false) "roundSites" => (plan₁).compiled.privateSiteRows seedIndex roundNames
local notation3 (prettyPrint := false) "geoInput" => ((plan₁).execute (tape₁) order₁ position Unit).choose.eval x₁
local notation3 (prettyPrint := false) "births[" v "]" => Boundary.wiredSeedStatePrograms schedule₀ cal.frozenWitness
  position tag nameSite nameEdge namePort copies₁ v geoInput
local notation3 (prettyPrint := false) "prior[" v "," h "]" => (plan₁).compiled.machine.terminalPrivatePrograms
  roundSites paidID (seed₁[v]) (births[v]) h
local notation3 (prettyPrint := false) "valid₁" =>
  (⟨grid.block_pos,grid.block_le.trans_eq grid.link_eq,GridHosts.gridRoom (wired₁) Fintype.card_pos⟩ :
    (fieldSewParams (wired₁) axes d₁).Valid)
local notation3 (prettyPrint := false) "stateAt[" v "," h "]" =>
  enrichedSewnPrograms (wired₁) axes d₁ (order₁) position grid.count (plan₁).compiled.machine (seed₁[v]) rfl
    (Packing.Inherited.Flat.portRows T₁ (privatePorts schedule₀ seedIndex T₁)) valid₁ h (prior[v,h])

/-- The issued field represents the original enriched terminal at every native
site, cable, port and receiving cell, and retains the actual numbered cells. -/
theorem SignedCalendarAt.frozenReportGeometry_rep
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (history : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index) :
    let N := netAt[values,history]
    let states := cal.frozenSitesOriginalPrograms grid qpos position chart reader chargeFit values history
    let eid := FieldExport.mergedEdges (fieldSewParams (wired₁) axes d₁) valid₁ (stageAt[values,history]).rows.edge
    let pid := (finProdFinEquiv : FreeBlock (R₁) tiles ≃ Fin ((R₁+1)*tiles)).toEmbedding
    let rep := cal.frozenReportGeometry grid qpos position chart reader chargeFit values history
    Represents N (cellsAt[values,history]) (fun v => (states v).program.size) (stageAt[values,history]).rows.site eid pid
        rep.1 rep.2 ∧ ∀ c, (rep.1.cells c).val=c.val := by
  intro N states eid pid rep
  let plan := plan₁
  let wr := cal.seed.choose_spec.choose
  let fit := cal.seed.choose_spec.choose_spec
  let widths := fun i => Fintype.card (Machine.Guess schedule₀ (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
  let slots := fun i => Fintype.equivFin (Machine.Guess schedule₀ (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
  let input := cal.frozenPacketInputs grid position
  let small := (input grid.sites_pos).2.1
  let sourceBounds := grid.source_bounds
  refine ⟨?_,fun _ => rfl⟩
  exact plan.frozen_issued_enriched_rep (tape₁) (order₁) position cal.frozenWitness tag nameSite nameEdge namePort
    values x₁ wr hm roundNames paidID widths slots (plan.profile_order_fits widths slots) (wired₁) grid.count owners₁
    small.2.2.2.2.2 (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) small.2.2.2.2.1)) grid.block_pos
    (grid.block_le.trans_eq grid.link_eq) sourceBounds.1 small.2.2.2.1 sourceBounds.2 fit.2.2.2.1 history rfl

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCandidateOriginalHostTables

/-! # Host-source arguments on a returned processor's own published directory -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM TeamContraction JointHeader Packing BorderVNP.Cube Physical LocalRow
open PackedHistoryCircuit Crossing

variable {w R X : ℕ} {ar : CubeArena.Layout} {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {word : Broadcast ar.n ar.header.d ar.header.cap} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
    {frame base : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {d : ℕ} {P A : Type*} {bits : P → ℕ} {N : Network d P bits} {cell : N.Site → Fin ar.cells}
    {recv : A → Fin ar.cells} {amount : A → ℕ}

private theorem receipt_at_published {m m' : Memory w} {s : Bank w}
    (receipt : HeaderWriterReceipt ar D pp lp owner decl group pins f pub mac s m)
    (same : m=m') :
    ∃ issued : HeaderWriterReceipt ar D pp lp owner decl group pins f pub mac s m',
      issued.history.sharedInput=receipt.history.sharedInput := by
  subst m'
  exact ⟨receipt,rfl⟩

/-- On an attained site, the processor's source, slotted writer, raw header
input and issued writer all use its own native publication. The receipt at
that memory retains the complete shared input of the original writer. -/
theorem CandidateSite.onReturnHostInputs
    (site : CandidateSite (X:=X) ar D pp lp word owner decl group frame base pins fields f guess
      pub mac reg mem host key sizes N cell recv amount)
    {old : Fin 81 → Word w} {fresh gates outputs width off ell controls : ℕ}
    {profile : List Bool} {claims : List (List Bool)} {padding : ℕ}
    {preRegs : Bank w} {preMem : Memory w} {used charged : ℕ}
    (attained : site.OnReturn old fresh gates outputs width off ell controls profile claims padding
      preRegs preMem used charged) :
    let published := Directory.ISA.publish site.middle (pub 0).val base (D.directory pp lp)
    ProfileRouteInputs fields f pub guess published ∧
      Nonempty (SlottedWriter ar D pp lp pins pub site.middle base host key sizes) ∧
      PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=site.middle) (base:=base)
        f old fresh gates outputs width off ell controls profile claims padding word R X ∧
      site.published.val.2.2=published ∧
      ∃ issued : HeaderWriterReceipt ar D pp lp owner decl group pins f pub mac site.published.val.2.1 published,
        issued.history.sharedInput=site.receipt.history.sharedInput := by
  intro published
  have raw := site.input
  rw [attained.oldWords,attained.first,attained.gateCount,attained.outputCount,attained.fieldWidth,attained.stripeOffset,
    attained.stripeLength,attained.controlBase,attained.copiedProfile,attained.copiedClaims,attained.padding] at raw
  have source := site.sources
  rw [site.actual] at source
  exact ⟨source,⟨site.placement⟩,raw,site.actual,receipt_at_published site.receipt site.actual⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCandidatePublicBank

/-! # The same signed candidate under its observed public registers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM TeamContraction JointHeader Packing BorderVNP.Cube Physical LocalRow
open PackedHistoryCircuit Crossing

variable {w R X : ℕ} {ar : CubeArena.Layout} {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {word : Broadcast ar.n ar.header.d ar.header.cap} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
    {frame base : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {d : ℕ} {P A : Type*} {bits : P → ℕ} {N : Network d P bits} {cell : N.Site → Fin ar.cells}
    {recv : A → Fin ar.cells} {amount : A → ℕ}

/-- Express the returned candidate under the public words and macro table
recorded in the physical team's history. -/
noncomputable def CandidateSite.rebankPublic (s : CandidateSite (X:=X) ar D pp lp word owner decl group frame base pins fields f guess
      pub mac reg mem host key sizes N cell recv amount) {front : Arg → Word w} {routines : TeamOpcode.Macros w 8}
    (hpub : front=pub) (hmac : routines=mac) : CandidateSite (X:=X) ar D pp lp word owner decl group frame base pins fields f guess
      front routines reg mem host key sizes N cell recv amount := by
  cases hpub
  cases hmac
  exact s

variable (s : CandidateSite (X:=X) ar D pp lp word owner decl group frame base pins fields f guess
      pub mac reg mem host key sizes N cell recv amount) {front : Arg → Word w} {routines : TeamOpcode.Macros w 8}
    (hpub : front=pub) (hmac : routines=mac)

/-- Reindexing a processor leaves all original and shared memory observations
available at their attained addresses. -/
theorem CandidateSite.rebankPublic_fields :
    let a := s.rebankPublic hpub hmac
    a.geometry=s.geometry ∧ a.middle=s.middle ∧ a.old=s.old ∧ a.control=s.control ∧
    a.receipt.history.dataInput=s.receipt.history.dataInput ∧
    a.receipt.history.sharedInput=s.receipt.history.sharedInput := by
  cases hpub
  cases hmac
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The original cost, geometry return, and all copied header fields still
belong to this processor after identifying its public registers. -/
theorem CandidateSite.rebankPublic_onReturn {old : Fin 81 → Word w} {fresh gates outputs width off ell controls : ℕ}
    {profile : List Bool} {claims : List (List Bool)} {pad : ℕ} {preRegs : Bank w} {preMem : Memory w}
    {used charged : ℕ} (attained : s.OnReturn old fresh gates outputs width off ell controls profile claims pad
      preRegs preMem used charged) :
    (s.rebankPublic hpub hmac).OnReturn old fresh gates outputs width off ell controls profile claims pad
      preRegs preMem used charged := by
  cases hpub
  cases hmac
  exact attained

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
