module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0542
public import OAI.Computability.BorderVNP.PlaneProof.S0542B
public import OAI.Computability.BorderVNP.PlaneProof.S0513B
public import OAI.Computability.BorderVNP.PlaneProof.S0543B
public import OAI.Computability.BorderVNP.PlaneProof.S0496B
public import OAI.Computability.BorderVNP.PlaneProof.S0489
public import OAI.Computability.BorderVNP.PlaneProof.S0514
public import OAI.Computability.BorderVNP.PlaneProof.S0544

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalBroadcastPreparationRestore

/-! # Recovering the complete preparation at the physical admissible broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge) (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (S : SourceReports ar owners)
    (L : RawBroadcast ar → WireLayout (R+1) r link) (fixed : Block (R+1)) (header : RawBroadcast ar → List Bool)
    (pin : Fin d → Bool)

variable (pub : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Arg → Word w)
    (mac : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Bank w) (mem : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Memory w)

variable (allowed : RawBroadcast ar → Prop)
    (checked : ∀ c : RawBroadcast ar, BroadcastPreparations ar id L header pub mac reg mem c → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners,
      allowed (routeBroadcast ar owners q).val)
    (frames : ∀ c : CheckedBroadcast ar, allowed c.val → PreparationFrame G (L c.val) ar (decodedBroadcast ar c.val)
      (header c.val) pin (pub c.val) (mac c.val) (reg c.val) (mem c.val))
    (builders : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).Builders fixed id owners)
    (source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a))

local notation3 (prettyPrint := false) "joint" => allBroadcastPreparedEquiv G ar owners id S L fixed header pin
  pub mac reg mem allowed checked honest frames builders source

/-- Restoring the cube, routing, and report fields returns the entire actual
per-team preparation from their single admissible broadcast. This preserves
its chronological tuple as well as the original exterior. -/
theorem allBroadcastPreparedEquiv_restored
    (q : {v : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners // S.pins v}) (reports : S.actual q.val) :
    let c := routeBroadcast ar owners q.val
    let f := frames c (honest q.val)
    let restored := (PreparationFrame.sourceEquiv (G := G) (L := L c.val) (ar := ar)
      (decl := decodedBroadcast ar c.val) (header := header c.val) (pin := pin) (pub := pub c.val)
      (mac := mac c.val) (reg := reg c.val) (mem := mem c.val) (id := id) (owners := owners)
      fixed S f (builders c (honest q.val)) (source c (honest q.val))).symm
      ⟨⟨⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩,q.property⟩,reports⟩
    (joint).symm ⟨q,reports⟩ = ⟨c.val,restored⟩  := by
  dsimp only
  unfold allBroadcastPreparedEquiv
  dsimp only [Equiv.trans, Equiv.sigmaCongrRight, Equiv.symm, Equiv.coe_fn_mk]
  dsimp only [Function.comp]

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSourceOwnedVisit

/-! # The owned scanner and actual constant installation at a decoded pinned assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)


set_option maxHeartbeats 1600000 in
/-- The original chronological native returns reconstructed at a pinned
assignment contain the route selected by the exact exterior replay and
the complete owned scan selected by its physical selector. Every
report history above this same underlying scan has these same three stages. -/
theorem PreparationFrame.sourceEquiv_native_visits (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) (u : Fin (R+1)) :
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
    let raw := declaredWords ar owners decl q.val
    let z := F.replay fixed raw
    let physical := (B raw).owned.symm ⟨q.val.val,q.val.property,rfl⟩
    let v := (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    (v.routing.val,v.constants.val,v.owned.val) = ((z.2 u).val,((B raw).constants u).val,(physical u).val) := by
  intro full raw z physical v
  apply visits_rebuilt_observation id (F.schedule z.1 u) (F.empty z.1 u) (z.2 u) ((B raw).constants u) (physical u)

private theorem ownedHistory_eq_by_values
    {p p' : Fin (R+1) → Arg → Word w} {mac₀ mac₁ : Fin (R+1) → TeamOpcode.Macros w 8}
    {b b' : Fin (R+1) → Bank w} {m m' : Fin (R+1) → Memory w}
    (v : OwnedRuns ar p mac₀ b m) (z : OwnedRuns ar p' mac₁ b' m')
    (pubs : p=p') (macros : mac₀=mac₁) (registers : b=b') (memories : m=m')
    (runs : ∀ u, (v u).val=(z u).val) :
    ownedHistory ar p mac₀ b m v = ownedHistory ar p' mac₁ b' m' z := by
  subst p'; subst mac₁; subst b'; subst m'
  exact congrArg (ownedHistory ar p mac₀ b m) (funext fun u => Subtype.ext (runs u))

set_option maxHeartbeats 1250000 in
/-- All public arguments, initial banks, full chronological words and output
banks in the original decoded family equal those on the genuine scanner
receipt for its declared routed assignment. -/
theorem PreparationFrame.sourceEquiv_owned_history (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) :
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
    let raw := declaredWords ar owners decl q.val
    let z := F.replay fixed raw
    let physical := (B raw).owned.symm ⟨q.val.val,q.val.property,rfl⟩
    let v := fun u => (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    ownedHistory ar (pub full.1) (mac full.1) (fun u => (v u).constants.val.2.1) (fun u => (v u).constants.val.2.2)
        (fun u => (v u).owned) =
      ownedHistory ar (pub z.1) (mac z.1) (fun u => ((B raw).constants u).val.2.1) (fun u => ((B raw).constants u).val.2.2)
        physical := by
  intro full raw z physical v
  have ext : full.1=z.1 := Subtype.ext rfl
  have seen := F.sourceEquiv_native_visits fixed S B agree q reports
  have result (u : Fin (R+1)) : (v u).constants.val=((B raw).constants u).val ∧ (v u).owned.val=(physical u).val :=
    Prod.mk.inj (Prod.mk.inj (seen u)).2
  exact ownedHistory_eq_by_values (ar:=ar) (fun u => (v u).owned) physical (congrArg pub ext) (congrArg mac ext)
    (funext fun u => congrArg (fun x => x.2.1) (result u).1)
    (funext fun u => congrArg (fun x => x.2.2) (result u).1) (fun u => (result u).2)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeOwnerBankRoster

/-! # The reached selector's cell owners on the native positive prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CellPacket CellPacket.Supplement.Batch TypedTaskBuilder
open BorderVNP.Cube Physical FiniteEvaluator DiagonalTallyCellReports PositiveTeam

variable {w n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    {Site : Type}

/-- The actual two-word cell writer shares the checked native scheduler's label,
digit, and owner fields. The layout proof uses the length-only cube address order. -/
theorem cell_schedule_layout (ar : CubeArena.Layout) (head ctl R : ℕ) (axis : Fin (ar.n+1)) :
    CellBanks.ScheduleLayout (ar.cellWriter head ctl axis) (LocalRow.weightLayout ar head axis.val) (LocalRow.teamLayout ar R) := by
  obtain ⟨_,labels,owner,_,_,_,_,_⟩ := ar.writer_order
  have totals : ar.groupWeights≤ar.teamTotals := Nat.le_add_right ..
  exact ⟨rfl,rfl,rfl,rfl,rfl,labels,labels.trans totals,labels.trans owner⟩

variable {a : SignedTaskArena.Layout} {ctl u v k R team offsets live ports bundles b description : ℕ}
    {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {input orig written : ℕ → ℕ}
    {l : ReportLayout} {q : ReportCursor} {cs : List (ReportCell l)}
    {A : Type*} [Fintype A] (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (width : A → ℕ)
    (select : Packet a.cube.n a.cube.header.d a.cube.header.blocks → Selector a.cube.n a.cube.K a.cube.h)
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)

set_option quotPrecheck false
local notation "head" => readings pub 0
local notation "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local notation "rows" => a.controlRows team head offsets ctl live ports
local notation "banks" => a.cube.cellWriter head ctl decl.1
local notation "weights" => LocalRow.weightLayout a.cube head decl.1.val
set_option quotPrecheck false in
local notation "actualOwner" => fun c : Fin a.cube.cells =>
  greedyOwner R a.cube.b a.cube.s label recv width select (label c (chosen a.cube.b a.cube.s select))

set_option maxHeartbeats 1200000 in
/-- The actual complete positive preparation returns a directory of all global
cells whose first column contains the selector-dependent greedy owner. Its
source includes the received physical declaration, the original report headers
and the sparse input on this very prefix's native task-builder output. -/
theorem selected_ownerTable_on_visits (V : SignedPrep.Visits id pub mac s m)
    (passing : passesLengths a.cube.b a.cube.s select decl)
    (physical : GroupWeights.PhysicalImage weights input a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv width)
    (entry : NativeEntry a.cube head ctl decl.1 R input orig written)
    (kept : CubeAllocation.HostRetention a.cube head orig written (readings V.owned.val.2.2))
    (openRoom : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after banks l cs q)
    (place : a.SparsePlacement head ctl)
    (fit : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (words : ∀ i : Fin 37, readings V.reports.val.2.2 (ctl+i.val)=a.controls i.val)
    (cables : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).host.count=a.cube.cables)
    (raw : readings V.reports.val.2.2 (head+9) ≤ a.cube.maxRows)
    (cells : readings V.reports.val.2.2 (head+11)=a.cube.cells) (high : a.endAddress w u v k < 2^w)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) :
    let parts := (argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
    let old := readings parts.1.val.2.2
    ∀ src : SparseCallInput pub parts.2.1.val.2.2, ProducedRoster a rows old p geom extra src →
    OwnerTable pub (SignedPrep.visitsEquiv id pub mac s m V).val.2.2 ⟨team,a.before.limit,a.cube.cells⟩
      (ownerWord actualOwner) := by
  intro parts old src data
  obtain ⟨scheduled,sched,held⟩ := owner_bank_on_visits owner header V entry kept openRoom position ready seed alloc
    place fit ptr words cables raw cells high
  have roster := ownerTable_on_arguments V.arguments rows a ctl p geom extra src rfl data.fields data.room data.span
    data.frameLow.1 data.frameLow.2 data.callsHigh.1 data.callsHigh.2 data.merge data.count data.layout
    data.globals data.widths data.early rfl le_rfl
  rw [SignedPrep.visitsEquiv_outState id pub mac V]
  exact OwnerTable.from_selected_bank (pub := pub) (m := V.arguments.val.2.2)
    (g := weights) (teams := LocalRow.teamLayout a.cube R) («banks» := banks)
    (orig := input) (scheduled := scheduled) (decl := decl)
    select passing label recv width (cell_schedule_layout a.cube head ctl R decl.1) sched physical
    (rows).toLayout old team a.before.limit rfl rfl rfl rfl held roster

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalBootedLeadInput

/-! # The pin reader specialized at a returned physical boot -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {e : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField e aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult w psize pc routines a link n ec : ℕ} (reader : ChosenReader chart (R+1) r mult w w psize)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
    (S : SiteData R r 64 32 w a) (fit : fitsWith physical 64 32 r w a R link n ec)
    (L : Routing.WireLayout (R+1) r link)
    (sa : Fin (R+1) → SignedTaskArena.Layout) (cable plan : Fin (R+1) → ℕ)
    (extension : Fin (R+1) → Fin 81 → Word w)
    (dir : Packing.Directory.Layout) (bootStripe geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin dir.entries → Fin dir.description → Bool)
local notation "bits" => (pairedTableParameters (k+1) s+2)*psize
local notation "Q" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) psize w (e.Entry ⊕ ι))
local notation3 (prettyPrint := false) "N" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))

/-- The supported lead reader on one concrete boot, after the physical
startup evidence and all address bounds have been checked. -/
def ChosenReader.ProtectedReader {sites t inner n : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (G : Wiring R sites t bits link inner n Edge)
    {gen : Fragment IO} {pub : Fin (R+1) → Arg → Word w} {regs : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {col : Fin bits → Bool} {ext : Exterior R sites link → Bool}
    (B : BootedPinStart gen G pub regs args col ext 0)
    (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst) : Type :=
  ∀ next : PositiveContinuation l.id gen n (pub 0) B.start.routines B.start.bank B.memory B.pins B.used limit,
    let team := next.team burst cap B.frameFit
    ∀ p : team.Prefix, ReaderKept A (6+3*reader.gates+Q) bits B.memory (B.pins p.1).val.2.2 p.2.val.2.2 →
      reader.LeadPacketAt l A G team p p.1 col

/-- First specialize to the physical startup and its recovered
common header. Its resulting input operation works simultaneously
for every returning continuation and every later pin. -/
noncomputable def ChosenReader.leadPacketAfterBoot {x b h j z : ℕ}
    (id : TableEntry x b h j z → ℕ) (gen : Fragment IO) (col : Fin bits → Bool)
    (ext : Exterior R r link → Bool) (header : List Bool) (positiveHeader : 0 < L.header)
    (copies : reader.packetBitCount ≤ r) (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst) :
    let A := reader.startupArenaWith (n:=n) (reg:=64) physical a link L.header
    let starts := fun u : Fin (R+1) => (sa u).entry w Q N reader.gates
    let values := fun u : Fin (R+1) => (sa u).valuation w
    let totals := fun u : Fin (R+1) => (sa u).tallyBits
    let place := fun u : Fin (R+1) => ReaderPlacement.inArena A (values u) (starts u) (totals u) (extension u)
    let ordinary := withOrdinary S sa A cable plan (fun _ => Q) (fun _ => N) (fun _ => reader.gates)
    let site := reader.startupSitesWith physical P ordinary place fit dir bootStripe geom bootBits geomBits strings L.header
    let W := wiringWith physical P site bits link n ec fit
    let pack := fun u : Fin (R+1) => reader.packetAt (place u)
    let off := adviceOffsetWith physical r 32 64 w n
    let args := fun u : Fin (R+1) => A.unitAddresses off (pack u)
    let star := (args 0).starbase
    let f := W.transferFrame 0 L.header A.broadcastBase
    ∀ B : BootedPinStart gen W site.publicWords site.registers args col ext 0,
      BootHeaderState (W.processorFields 0 col ext A.ibase A.hbase star) f (args 0).advice (pack 0)
        (site.publicWords 0) header B.out B.memory →
      A.next < 2^w → (sa 0).endAddress w Q N reader.gates < 2^w →
      ∀ next : PositiveContinuation id gen n (site.publicWords 0) B.start.routines B.start.bank B.memory B.pins B.used limit,
      let T := next.team burst cap B.frameFit
      ∀ p : T.Prefix, ReaderKept A (6+3*reader.gates+Q) bits B.memory (B.pins p.1).val.2.2 p.2.val.2.2 →
        reader.LeadPacketAt (sa 0) A W T p p.1 col := by
  intro A starts values totals place ordinary site W pack off args star f B stored ceiling endRoom next T p kept
  exact reader.leadPacketOfBootedSource physical P S fit L sa cable plan extension dir bootStripe geom bootBits geomBits
    strings id gen col ext header positiveHeader copies limit burst cap B next p stored ceiling endRoom kept

end Diagonal

end BorderVNP
end Computability
end OAI

end
