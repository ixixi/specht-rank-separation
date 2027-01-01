module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0602
public import OAI.Computability.BorderVNP.PlaneProof.S0526B
public import OAI.Computability.BorderVNP.PlaneProof.S0520B
public import OAI.Computability.BorderVNP.PlaneProof.S0325
public import OAI.Computability.BorderVNP.PlaneProof.S0600B
public import OAI.Computability.BorderVNP.PlaneProof.S0540B
public import OAI.Computability.BorderVNP.PlaneProof.S0563
public import OAI.Computability.BorderVNP.PlaneProof.S0541

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenPinnedArgumentData

/-! # The elected argument window at the actual signed publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing PackedHistoryCircuit
open BorderVNP.Cube Cube.Physical Cube.Scatter Cube.TeamRows Scatter.Assignment DiagonalTallyPacketEmit
open FiniteEvaluator Evaluator SignedPrep Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Packing.Directory CellAddressPhysical Cube.MeanChoice Cube.LabelIndex Cube.NativeIntervals Cube.HostScatter
open TeamContraction.JointHeader CubeHeaderInstall LocalRow Physical.NativeAssignments
open Diagonal.ExternalSew.Fragments
open RoutingISA.Evaluator.ScheduleClock FiniteEvaluator.OpenSuffix DiagonalTallyCellReports CellMacro.Generator CellDispatch
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 5500

variable {R r t pins₀ link inner e₀ w : ℕ} {Edge : Type} {G : Wiring R r t pins₀ link inner e₀ Edge}
variable {pin : Fin pins₀ → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {histDir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {ownedOrigin ownedStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L histDir pp lp owner ownedOrigin ownedStride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable (u : Fin (R+1))
variable {D s n d k b : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    {task : SignedTaskArena.Layout} (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin task.cube.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin n)
    (F : Fields s task.cube.cables n task.cube.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (wordFit : b ≤ w) (positive : 0<task.cube.cells)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block) (bounds : dir.DestinationBounds)
    (base origin gap : ℕ) (before mid : Memory w)

local notation3 (prettyPrint := false) "pub" => (H u).pub
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "pr" => privateLayout head origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tables" => bases origin task.cube.cables task.cube.cells dir.entries
local notation3 (prettyPrint := false) "placedOriginal" => ISA.placement (readings mid) (pr).raw
local notation3 (prettyPrint := false) "placedLive" => ISA.placement (readings mid) (tables).livePairs
local notation3 (prettyPrint := false) "rows" => dir.directory placedOriginal placedLive
local notation3 (prettyPrint := false) "published" => readings (ISA.publish mid head base rows)
local notation3 (prettyPrint := false) "geometry" => LabelIndex.layout head published
local notation3 (prettyPrint := false) "list" => NativeDemands.rows N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds

local notation3 (prettyPrint := false) "width₀" => fun i : Fin (list).length => list[i.val].width

variable {decl : LengthDeclaration task.cube.n task.cube.header.d}
variable {group : Fin task.cube.header.d → Fin (R+1)}

variable {template : DiagonalTallyPacketEmit.Frame} {id : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → ℕ} {count : ℕ}

variable (U : Fin (R+1) → PinStart SparseExterior.driver e₀ w)
    (active : PinStart.JointPrefix id U)
local notation3 (prettyPrint := false) "owned" => PinStart.ownedVisits (ar:=task.cube) U active
local notation3 (prettyPrint := false) "v" => PinStart.visits id U (active u)
local notation3 (prettyPrint := false) "il" => signedChooserLayout task.cube head origin
variable (alphabet : 0<task.cube.header.d)
local notation3 (prettyPrint := false) "lab" => meanPackedLabel N cell recv width₀ (List.finRange task.cube.cells) task.cube.n task.cube.header.d alphabet
local notation3 (prettyPrint := false) "who" => greedyOwner (blocks:=task.cube.header.blocks) (K:=task.cube.K) (h:=task.cube.h) R task.cube.b task.cube.s lab recv width₀
local notation3 (prettyPrint := false) "entryMem" => Packing.Directory.ISA.publish mid head base rows

local notation3 (prettyPrint := false) "nativePub" => (U u).pub
local notation3 (prettyPrint := false) "nativeHead" => (nativePub 0).val
local notation3 (prettyPrint := false) "afterArg" => (v).reports.val.2.2
local notation3 (prettyPrint := false) "lib" => CompactMachine.install SparseExterior.driver e₀ (U u).routines
local notation3 (prettyPrint := false) "parts" => (argumentVisitsEquiv nativePub lib (v).reports.val.2.1 afterArg).symm (v).arguments

include net ids wireFit hk wordFit positive liveWidth in
/-- Materialize a window on the exact memory returned by the sparse emitter,
while retaining the particular profile and assigned owner table used by all
subsequent report and tally phases. Its budget comparison is purely arithmetic. -/
theorem SharedWriters.frozen_pinned_argument_data
    {I : Type} [Fintype I] {sc : I → Fin task.cube.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {sourcePins}
    (write : SlottedWriter task.cube dir placedOriginal placedLive sourcePins pub mid base sc sid sw)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (place : (pr).Image (readings before) dir.entries (readings mid)) (fit : (pr).Fits w (readings before))
    (hdr : Header head origin task.cube.cables task.cube.cells dir.entries (readings before))
    (scratch : base+7*dir.candidates≤origin) (originFits : origin<2^w)
    (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fields : dir.fields≤2^w) (literal : dir.literal<2^w)
    (cells : task.cube.cells≤2^w) (stride : task.cube.cellStride≤2^w) (below : origin+3*task.cube.cables≤task.cube.header.header)
    {bf : BroadcastFrame} {old : Fin 81 → Word w} {fresh gates outputs width off ell controls X : ℕ}
    {inputBits : List Bool} {claims : List (List Bool)} {pad : ℕ} {raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    (room : PinnedRawInput (ar:=task.cube) (D:=dir) (pp:=placedOriginal) (lp:=placedLive) («pub»:=pub) (slotted:=mid) (base:=base)
      bf old fresh gates outputs width off ell controls inputBits claims pad raw R X)
    (writer : SharedWriters f g src) (symbols : SymbolFrame g (src anchor) task.cube.header.blocks task.cube.K task.cube.h decl group)
    (handoff : OwnedHandoff f g src task.cube decl group template id count owned)
    (q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) who)
    (receipt : ObservedOwned task.cube decl group owned who (f.receivedRows g group) q)
    (decoded : (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1),
      fun pair j => readCode (task.cube.header.cap+1) (raw.2 pair j))=decl)
    {reg rt : Bank w} {last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory task.cube.n (Cube.Tally.selectorWidth task.cube.n task.cube.K task.cube.h) pub (H u).macros reg entryMem es rt last)
    (ready : DataReady pub W.dataInput) (records : (DataWriter.layout (readings pub) (readings W.dataInput)).output=task.cube.records)
    (source : src u=readings W.sharedInput)
    (templateFit : LocalRow.templateLimit task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s<2^w)
    (site : bf.team=u.val)
    (cap : ∀ pair, load (cablePair (NativeDemands.cableOrder N cell edgeID) (crossSrc N cell) (crossDst N cell) lab)
      (crossWidth N cell ∘ (NativeDemands.cableOrder N cell edgeID).symm) pair ≤ task.cube.header.blocks*(task.cube.h*task.cube.b)) :
    ∃ z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub (H u).macros reg entryMem,
      ∃ assigned : ℕ → ℕ,
      let prof := powerHeaderImage task.cube bf.dst (readings z.val.2.2)
      let sizes := LabelIndex.layout nativeHead published
      (sizes.cells=task.cube.cells ∧ sizes.cableCount=task.cube.cables ∧ sizes.deliveryCount=(rows).length ∧ sizes.labels=task.cube.alphabet) ∧
      CubeArena.DirectoryImage task.cube nativeHead controls decl.1 R prof assigned (readings W.dataInput) ∧
      ∀ (packetBits depthP depthD originalTeams parameters expBits fixedTicks : ℕ)
          (box : Fin dir.entries → Fin task.cube.cells) (body : Fin dir.entries → BottomReports.BundleHeader),
          let stage := task.openInputs u.val nativeHead (tables).ends controls (tables).livePairs
            (dir.teams*dir.sites) dir.entries packetBits box body
          1≤task.cube.K → 0<w → 1≤dir.description → ((CubeConstants.install id).slots ≤ fixedTicks) →
          Ready stage nativeHead (readings (v).owned.val.2.2) w →
          ∀ fr : FragmentDirectoryInput nativePub afterArg,
            fr.layout.host.count=task.cube.cables → fr.layout.count ≤ sizes.deliveryCount → fr.layout.cells ≤ sizes.cells →
            ∀ (emitted : ℕ → ℕ) (budget : ℕ), emitted=readings (parts).1.val.2.2 →
              let amount := fixedTicks+
                argumentDirectory task.cube.cells dir.entries+
                32*descriptorTicks sizes published (task.cube.alphabet-1) (task.cube.n+1)
                  (weightLayout task.cube nativeHead decl.1.val) (teamLayout task.cube R)+
                (82*sizes.cableCount+cubeCoefficient task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s
                  (Cube.Tally.argumentWidth task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s)*(task.cube.alphabet^2+X+1))+
                cellWork w (2^depthP+2^depthD) (originalTeams*(parameters*expBits)) X
              amount≤budget →
                ∃ window : PinStart.PublishedArgumentWindow task id U (u:=u) (active u) decl lab recv width₀ X dir.description depthP depthD
                  originalTeams parameters expBits (FragmentRows.Layout.fromFrame nativeHead (readings afterArg)) stage.control emitted budget,
                  window.profile=prof ∧ window.assigned=assigned := by
  obtain ⟨z,image,shape,assigned,schedule,dirs,pass,charge⟩ :=
    writer.signed_pinned_argument_bound u dir N cell aux siteID edgeID portID F x net ids wireFit hk wordFit positive
      original live liveWidth bounds base origin gap before mid U active alphabet write img place fit hdr scratch originFits teams
      procs fields literal cells stride below room symbols handoff q receipt decoded W ready records source templateFit site cap
  refine ⟨z,assigned,shape,dirs,?_⟩
  intro packetBits depthP depthD originalTeams parameters expBits fixedTicks box body stage copies hw descPositive idsBound
    openReady fr frCables frRows frCells emitted budget equal amount paid
  refine PinStart.PublishedArgumentWindow.of_emitted (A:=Fin (list).length) task id U u (active u) decl _ _ _
    X dir.description depthP depthD originalTeams parameters expBits stage.control emitted _ budget equal fr
    _ assigned schedule image pass ?_
  intro Site E I P finiteP native S production cursor seed
  have measured := charge packetBits depthP depthD originalTeams parameters expBits fixedTicks box body copies hw descPositive
    idsBound openReady fr frCables frRows frCells Site E I P native S production cursor seed
  exact measured.trans paid

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCandidateArgumentPublication

/-! # The actual directory publication underlying a candidate's argument window -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w)


variable {R X : ℕ} {word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (R+1)} {guess : ℕ → Bool}
local notation3 (prettyPrint := false) "regPP" => NativeDemands.privatePair N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "regLP" => NativeDemands.livePair N cell edgeID portID dir original live gap
variable {I A : Type} [Fintype I] {host : I → Fin task.cube.cells} {keys : I ↪ ℕ} {sizes : I → ℕ}
    {recv : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : SignedPrep.CandidateSite (X:=X) task.cube dir
      (NativeDemands.privatePair N cell edgeID portID dir original live gap)
      (NativeDemands.livePair N cell edgeID portID dir original live gap) word owner decl group a.frame a.next
      (a.operands u slot packet).layout fields f guess pub mac postPin pinMem host keys sizes N cell recv amount)
local notation3 (prettyPrint := false) "pr" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
local notation3 (prettyPrint := false) "actualPP" => ISA.placement (readings site.middle) (pr).raw
local notation3 (prettyPrint := false) "actualLP" => ISA.placement (readings site.middle) (tabs).livePairs
local notation3 (prettyPrint := false) "nativeHost" => Sum.elim
  (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)) (cell ∘ original)
local notation3 (prettyPrint := false) "nativeKey" => numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID))
local notation3 (prettyPrint := false) "nativeSizes" => Sum.elim
  (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description)

private theorem publication_congr {w : ℕ} (middle output : Memory w) (frame base : ℕ)
    {first second : List Directory.Row} (actual : output=ISA.publish middle frame base first)
    (same : first=second) : output=ISA.publish middle frame base second :=
  actual.trans (congrArg (ISA.publish middle frame base) same)

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

/-- On the candidate's actual epoch return, the canonical raw-row guard can be
read on the two physical placement tables. The writer that is about to run
starts at exactly the resulting native directory, with its real input and
output pointer. -/
theorem PublishedPin.candidate_argument_publication {s cuts ownerWidth fieldWidth : ℕ}
    {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (geometry : Fields s task.cube.cables p task.cube.cells cuts ownerWidth fieldWidth σ)
    (x : σ → Bool) (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID geometry x)
    (numbers : ∀ c, (geometry.cells c).val=c.val)
    (room : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^fieldWidth)
    (bounds : dir.DestinationBounds) (width : ∀ i,bits (live i)=dir.block)
    (image : Image geometry (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings site.geometry))
    (sources : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost) :
    let mid := site.middle
    let pp := actualPP
    let lp := actualLP
    (pr).Image (readings site.geometry) dir.entries (readings mid) ∧ (pr).Fits w (readings site.geometry) ∧
      Nonempty (SlottedWriter task.cube dir pp lp (a.operands u slot packet).layout pub mid a.next nativeHost nativeKey nativeSizes) ∧
      SignedPrep.PinnedRawInput (ar:=task.cube) (D:=dir) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=mid) (base:=a.next)
        f site.old site.fresh site.gates site.outputs site.width site.off site.ell site.control site.profile site.claims site.pad word R X ∧
      site.published.val.2.2=ISA.publish mid (pub 0).val a.next (dir.directory pp lp) ∧
      DataReady pub site.receipt.history.dataInput ∧
        (RoutingISA.Transmission.DataWriter.layout (readings pub) (readings site.receipt.history.dataInput)).output=task.cube.records := by
  intro mid pp lp
  obtain ⟨placed,fit,writer⟩ := PublishedPin.candidate_geometry task dir N cell edgeID portID original live
    a u slot packet origin gap f hdr fields pub mac v postPin pinMem site sources
  have stored := NativeDemands.rows_eq_native N cell edgeID portID dir original live gap aux siteID geometry x a.frame
    origin (readings site.geometry) (readings mid) net numbers room bounds width image placed fit
  have equalRows : dir.directory regPP regLP=dir.directory pp lp := stored
  exact ⟨placed,fit,writer,site.input.commonPlacement (pp':=pp) (lp':=lp) equalRows,
    publication_congr mid site.published.val.2.2 (pub 0).val a.next site.actual equalRows,
    site.receipt.done.emission.demand.ready,site.receipt.done.emission.demand.records⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCandidateOpenedMemory

/-! # The original emitted packet on the actual control return -/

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

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {D₀ : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {initialBase receivingBase : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {I : Type*} [Fintype I] {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {representative : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
local notation3 (prettyPrint := false) "dec" => Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))
variable (site : CandidateSite (X:=X) t.cube D₀ pp lp raw representative
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receivingBase pins fields f guess pub mac reg mem resides keyID sizes N cell recv size)
    {origin : ℕ}
local notation3 (prettyPrint := false) "frame" => (pub 0).val
local notation "table" => bases origin t.cube.cables t.cube.cells D₀.entries
local notation "ctl" => controlsBase origin t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)
variable (team : Fin (R+1)) (host : Fin D₀.entries → Fin t.cube.cells) (source : Fin D₀.entries → ReportBundle)
    {b gap : ℕ} {ownedPub : Arg → Word w} {ownedMac : TeamOpcode.Macros w 8} {ownedReg : Bank w} {out : Memory w}
local notation "prog" => t.openInputs team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
  D₀.entries b host (ReportBundle.header ∘ source)
local notation "pre" => t.controlRows team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
local notation "groups" => t.bundleLayout frame ctl D₀.entries

omit [Fintype P] [Fintype A] in
/-- Before any report bits are chosen, the real control return has both the
published report-cell images and unchanged original packet words above its
control table. Those words include the sorted descriptors and their ranks. -/
theorem CandidateSite.opened_original_packet
    {supplied : Fin t.cube.cells → ℕ}
    (control : FrozenControlEntry t prog frame (ownedPub 0).val ctl (Bases.ends table) w supplied
      (readings site.receipt.history.dataInput) (readings out))
    (place : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings site.geometry) D₀.entries (readings site.middle))
    (lo : frame+112≤receivingBase) (storage : receivingBase+7*D₀.candidates≤origin)
    (advance : Returns SignedPrep.controls ownedPub ownedMac ownedReg out) :
    readings advance.val.2.2=(pre).published (grouped groups host source (OpenSuffix.hostImage frame (readings out))) ∧
    ∀ j, ctl+37≤j → j<t.cube.header.header → readings advance.val.2.2 j=readings site.geometry j := by
  have image := (OpenSuffix.control_return_facts prog control.ready advance).2.2.2
  change readings advance.val.2.2=(pre).published (grouped groups host source (OpenSuffix.hostImage (ownedPub 0).val (readings out))) at image
  rw [control.frame] at image
  refine ⟨image,?_⟩
  have stable : CubeAllocation.HostRetention t.cube frame (readings site.published.val.2.2)
      (readings site.receipt.history.dataInput) (readings out) :=
    ⟨control.retained.primary,fun j below ne₁ ne₂ =>
      (control.retained.lower j below ne₁ ne₂).trans (congrArg Fin.val (site.receipt.done.low j below)),
      control.retained.tables⟩
  have start : CubeAllocation.HostRetention t.cube (readings ownedPub 0)
      (readings (Packing.Directory.ISA.publish site.middle (readings ownedPub 0) receivingBase (D₀.directory pp lp)))
      (readings site.receipt.history.dataInput) (readings out) := by
    change CubeAllocation.HostRetention t.cube (ownedPub 0).val
      (readings (Packing.Directory.ISA.publish site.middle (ownedPub 0).val receivingBase (D₀.directory pp lp)))
      (readings site.receipt.history.dataInput) (readings out)
    rw [control.frame,←site.actual]
    exact stable
  have width : receivingBase+7*(D₀.directory pp lp).length≤origin :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left 7 (D₀.directory_length_le pp lp)) _).trans storage
  intro j after below
  have head : readings ownedPub 0=(pub 0).val := control.frame
  exact opened_body_from_geometry (sa:=t) (team:=team.val) (offsets:=(Bases.ends table)) («ctl»:=ctl)
    (live:=(Bases.livePairs table)) (ports:=D₀.teams*D₀.sites) (b:=b) host (ReportBundle.header ∘ source)
    (pub:=ownedPub) (mac:=ownedMac) (s:=ownedReg) (entry:=out) (origin:=origin)
    (cables:=t.cube.cables) (cells:=t.cube.cells) (entries:=D₀.entries) (rect:=D₀.teams*D₀.sites)
    (desc:=D₀.description) (gap:=gap) (next:=receivingBase) (geometry:=site.geometry) (placed:=site.middle)
    (D₀.directory pp lp) (by simpa only [head] using place) (by simpa only [head] using lo)
    width start advance (by simpa only [head,control.frame] using control.ready)
    (by simpa only [head] using control.placement) rfl j after below

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
