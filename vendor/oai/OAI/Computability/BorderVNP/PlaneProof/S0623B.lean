module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0612
public import OAI.Computability.BorderVNP.PlaneProof.S0555
public import OAI.Computability.BorderVNP.PlaneProof.S0527
public import OAI.Computability.BorderVNP.PlaneProof.S0494
public import OAI.Computability.BorderVNP.PlaneProof.S0563B
public import OAI.Computability.BorderVNP.PlaneProof.S0526
public import OAI.Computability.BorderVNP.PlaneProof.S0612B
public import OAI.Computability.BorderVNP.PlaneProof.S0521B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCandidateReportedMarkers

/-! # Original descriptor ranks through an actual signed report return -/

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
/-- Both markers of every descriptor are in the protected original packet
range; the very control return of this candidate retains their values. -/
theorem CandidateSite.opened_marker_bounds
    {supplied : Fin t.cube.cells → ℕ}
    (control : FrozenControlEntry t prog frame (ownedPub 0).val ctl (Bases.ends table) w supplied
      (readings site.receipt.history.dataInput) (readings out))
    (place : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings site.geometry) D₀.entries (readings site.middle))
    (lo : frame+112≤receivingBase) (storage : receivingBase+7*D₀.candidates≤origin)
    (advance : Returns SignedPrep.controls ownedPub ownedMac ownedReg out)
    (dirs : SignedTaskArena.GeometryDirectories) {C : ℕ} (ranks : dirs.MarkerBounds C (readings site.geometry))
    (lower : ctl+37≤dirs.sorted+dirs.padded) (upper : dirs.sorted+2*dirs.padded≤t.cube.header.header) :
    dirs.MarkerBounds C (readings advance.val.2.2) := by
  have kept := site.opened_original_packet N t cell recv size raw team host source control place lo storage advance
  exact ranks.retained le_rfl (fun j h₁ h₂ => kept.2 j (lower.trans h₁) (h₂.trans_le upper))

section Task

open SignedTaskArena FragmentRows GeometryAdvice
variable {fresh fieldHeader gates outputs bitWidth descriptorColumn : ℕ}
local notation3 (prettyPrint := false) "tapeStart" => Allocation.dest fresh fieldHeader gates outputs bitWidth
local notation3 (prettyPrint := false) "report₀" => reportLayout t.before t.after frame ctl t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "dirs" => SignedTaskArena.GeometryDirectories.mk t.p.sorted t.p.padded t.p.stops t.p.bundlePayload t.p.bundleInverse
variable (counts : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
local notation3 (prettyPrint := false) "cs₀" => directoryCells groups pre report₀ host source
  (grouped groups host source (OpenSuffix.hostImage frame (readings out))) counts

set_option maxRecDepth 7000
set_option maxHeartbeats 2200000

omit [Fintype P] [Fintype A] in
/-- On any actual returned report of this candidate, the descriptor markers
are read from the original attained geometry return and the task extent
is needed precisely at the physical rows owned by this team. -/
theorem CandidateSite.report_task_geometry
    {supplied : Fin t.cube.cells → ℕ}
    (control : FrozenControlEntry t prog frame (ownedPub 0).val ctl (Bases.ends table) w supplied
      (readings site.receipt.history.dataInput) (readings out))
    (place : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings site.geometry) D₀.entries (readings site.middle))
    (lo : frame+112≤receivingBase) (storage : receivingBase+7*D₀.candidates≤origin)
    (advance : Returns SignedPrep.controls ownedPub ownedMac ownedReg out)
    {banks : CellBanks.Layout} {q : ReportCursor} {description : ℕ}
    (alloc : ReportAllocation t.before t.after banks report₀ cs₀ q) (seed : PreparedReportInput ownedPub advance.val.2.2 cs₀ q description)
    (report : Returns prepareCellReports ownedPub ownedMac advance.val.2.1 advance.val.2.2)
    (dest : origin=tapeStart) (start : frame+112 ≤ fresh) (cap : t.cube.cells≤t.p.report.cells)
    (total : t.cube.cables*3+(Packing.RoutingOutputs.count t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)+
      ((t.cube.cells+(D₀.entries+t.cube.cells))+(37+(descriptorColumn+2*t.p.padded)))) ≤ outputs)
    (cube : t.cube.header.header=Allocation.stop fresh fieldHeader gates outputs bitWidth w)
    (sorted : t.p.sorted=ctl+37+descriptorColumn) (ranks : (dirs).MarkerBounds t.cube.cells (readings site.geometry))
    (bank : banks.bankStart=t.cube.cellBank) (stride : banks.stride=t.cube.cellStride) :
    t.SparsePlacement frame ctl ∧ TaskSourceGeometry t frame (Bases.ends table) ctl (readings report.val.2.2) (some team.val) := by
  have next : origin+outputs ≤ t.cube.header.header := by
    rw [dest,cube]; dsimp only [Allocation.stop,Allocation.packed,Allocation.dense]; omega
  have afterControl : ctl+37+descriptorColumn+2*t.p.padded≤origin+outputs := by
    dsimp only [controlsBase,bases,Packing.RoutingOutputs.count] at total ⊢
    omega
  have typed := site.opened_marker_bounds N t cell recv size raw team host source control place lo storage advance dirs
    ranks (by dsimp only; omega) (by dsimp only; omega)
  have setup := t.signedReport_owned_inputs host source counts (by simpa only [control.frame] using control.ready)
    control.frame advance
  obtain ⟨tape,rfl⟩ := (reportReturnEquiv seed ownedMac advance.val.2.1).surjective report
  subst origin
  have trueFrame : readings ownedPub 0=frame := control.frame
  have built := reportReturn_task_geometry_owned alloc seed ownedMac advance.val.2.1 tape (trueFrame.symm ▸ start)
    cap total cube sorted typed trueFrame.symm bank stride setup.1 team.val setup.2
  simpa only [trueFrame] using built

end Task
end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCandidateStartupWords

/-! # Sparse-call frame words from the signed startup packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA Evaluator Packing RoutingOutputs GeometryAdvice DiagonalResidueRAM
open TeamContraction ProcessorSlots

variable {w d : ℕ}

/-- The word width and the native call-limit and task pointer are already
present on the genuine returned profile RAM, before private placement. -/
theorem BootResidence.task_header_words (t : SignedTaskArena.Layout) (a : StartupArena) (team : Fin a.teams)
    (slot : ℕ) (p : ReferencePacket w d) (D : Directory.Layout) (other : Arg → Word w) (old : Fin 81 → Word w)
    (origin raw subtotal fresh profile gates outputs width off ell : ℕ)
    (selected : p.extension = signedProfileExtension t old D origin t.cube.cables t.cube.cells raw team.val
      subtotal fresh profile gates outputs width off ell) {f : BroadcastFrame} {A : AdviceLayout}
    {mac : TeamOpcode.Macros w 8} {bits : List Bool} {bank : Bank w} {initial after : Memory w}
    {k : ℕ} {g : Fin k → Bool} :
    let B := a.operands team slot p
    let args := core (withDemandBase (t.routeBank a.frame other) a.next) origin t.cube.cables t.cube.cells
    let pub := B.bank args
    B.Fits w → ∀ {F : Pins.ProcessorFields B.layout},
      BootResidence (F:=F) a team slot p f A pub mac bits initial bank g after →
      t.before.limit<2^w → (t.tasks 0 0 0 0).tasks<2^w →
    readings after (a.frame+30)=w ∧ readings after (a.frame+14)=t.before.limit ∧
      readings after (a.frame+89)=(t.tasks 0 0 0 0).tasks := by
  intro B args pub fit F attained limit taskFit
  obtain ⟨_,_,_,_,boot,resident⟩ := attained
  have base : (pub 0).val=a.frame := B.frameBase_word args fit
  obtain ⟨ordinary,extended⟩ := resident_frames a team slot p (Pins.extendGuess g) base boot resident
  have word := congrArg Fin.val ((ordinary 30).trans (boot.core 30).symm)
  have oldWidth := boot.frame.extension.2.2
  change readings after ((pub 0).val+30)=_ at word
  have savedWidth := word.trans oldWidth
  have calls := congrArg Fin.val (ordinary 14)
  change readings after ((pub 0).val+14)=t.before.limit % 2^w at calls
  have tasks := congrArg Fin.val (extended 58)
  rw [selected] at tasks
  change readings after ((pub 0).val+89)=(t.tasks 0 0 0 0).tasks % 2^w at tasks
  rw [base] at savedWidth calls tasks
  exact ⟨savedWidth,calls.trans (Nat.mod_eq_of_lt limit),tasks.trans (Nat.mod_eq_of_lt taskFit)⟩

end PackedHistoryCircuit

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
omit [Fintype P] [Fintype A] in
/-- The native directory stages preserve every startup word below the
seven-word array except the published row count at offset nine. -/
theorem CandidateSite.dataInput_frame_word {gap : ℕ}
    (place : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings site.geometry) D₀.entries (readings site.middle))
    (lo : frame+112≤receivingBase) (span : receivingBase≤origin)
    (j : ℕ) (small : j<112) (other : j≠9) :
    readings site.receipt.history.dataInput (frame+j)=readings site.geometry (frame+j) := by
  have addr : frame+j<t.cube.header.header := by have full := site.input.frameSpace; omega
  have prior := site.receipt.done.low (frame+j) addr
  exact congrArg Fin.val (prior.trans ((congrFun site.actual _).trans
    (PackedHistoryCircuit.directoryPublished_low (D₀.directory pp lp) place span _ (by omega) (by omega))))

omit [Fintype P] [Fintype A] in
/-- The actual pointer words in a returned startup frame still select the
same control program on the native data writer. -/
theorem CandidateSite.dataInput_open_fields {gap team offsets control live ports bundles : ℕ}
    (place : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings site.geometry) D₀.entries (readings site.middle))
    (lo : frame+112≤receivingBase) (span : receivingBase≤origin)
    (fields : t.OpenFields team frame offsets control live ports bundles (readings site.geometry)) :
    t.OpenFields team frame offsets control live ports bundles (readings site.receipt.history.dataInput) := by
  apply fields.transfer t
  intro j listed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  exact site.dataInput_frame_word N t cell recv size raw place lo span j (by omega) (by omega)

omit [Fintype P] [Fintype A] in
/-- Each scalar operand of the fragment builder is unchanged by the actual
private placement, seven-word publication and returned directory prefix. -/
theorem CandidateSite.task_header_inputs {gap : ℕ}
    (place : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings site.geometry) D₀.entries (readings site.middle))
    (lo : frame+112≤receivingBase) (span : receivingBase≤origin)
    (passed : readings site.geometry (frame+30)=w ∧ readings site.geometry (frame+14)=t.before.limit ∧
      readings site.geometry (frame+89)=(t.tasks 0 0 0 0).tasks) :
    readings site.receipt.history.dataInput (frame+30)=w ∧
    readings site.receipt.history.dataInput (frame+14)=t.before.limit ∧
    readings site.receipt.history.dataInput (frame+89)=(t.tasks 0 0 0 0).tasks := by
  have low := site.dataInput_frame_word N t cell recv size raw place lo span
  exact ⟨(low 30 (by decide) (by decide)).trans passed.1,(low 14 (by decide) (by decide)).trans passed.2.1,
    (low 89 (by decide) (by decide)).trans passed.2.2⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCandidateFragmentRoom

/-! # The fragment directory of one returning candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option quotPrecheck false
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock Routing
open BorderVNP.Cube Physical Tally TeamContraction JointHeader PackedHistoryCircuit
open FiniteEvaluator CellMacro.Generator DiagonalTallyAllocation DiagonalTallyCellReports
open Packing Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs GeometryAdvice
open DiagonalTallyPacketEmit

variable {R w budget s np bits lenBits cellBits dim : ℕ} {P σ : Type*} [Fintype P] [Fintype σ]
    {widths : P → ℕ} (task : SignedTaskArena.Layout) {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration task.cube.n task.cube.header.d} {group : Fin task.cube.header.d → Fin (R+1)}
    {frame receiving : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub ep : Arg → Word w} {mac em : TeamOpcode.Macros w 8} {reg bank : Bank w} {mem before : Memory w}
    {I : Type*} [Fintype I] {host : I → Fin task.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {N : Network dim P widths} {cell : N.Site → Fin task.cube.cells} {A : Type*} {recv : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : CandidateSite (R:=R) (X:=budget) task.cube D pp lp raw owner decl group frame receiving pins fields f guess pub mac reg mem
      host key sizes N cell recv amount)
    {prof gates words width tail gap bankBits : ℕ} {original : Fin D.entries → N.Site} {live : Fin (D.teams*D.sites) → P}
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin np)
    (F : Fields s task.cube.cables np task.cube.cells cellBits lenBits bits σ) {x : σ → Bool}
local notation3 (prettyPrint := false) "first" => receiving+7*D.candidates
local notation3 (prettyPrint := false) "origin" => Allocation.dest first prof gates words width
local notation3 (prettyPrint := false) "tables" => bases origin task.cube.cables task.cube.cells D.entries
local notation3 (prettyPrint := false) "ctl" => controlsBase origin task.cube.cables task.cube.cells D.entries (D.teams*D.sites)
local notation3 (prettyPrint := false) "prior" => readings site.published.val.2.2
local notation3 (prettyPrint := false) "written" => readings site.receipt.history.dataInput

/-- The arbitrary report returned on this candidate's owned memory yields its
complete issued directory, all 37 controls and the sparse receiving geometry. The only
run after the owned return used here is the control opener and report reader. -/
theorem CandidateSite.issuedFragmentRoom (u : Fin (R+1))
    (opened : Returns Evaluator.SignedPrep.controls ep em bank before)
    (reported : Returns prepareCellReports ep em opened.val.2.1 opened.val.2.2)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {banks : CellBanks.Layout}
    {description : ℕ} (hdr : Fin D.entries → BottomReports.BundleHeader)
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fieldFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (allocation : ∀ c, suppliedSize N cell c+gap ≤ task.cube.cellStride)
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings site.geometry))
    (place : (privateLayout frame origin task.cube.cables task.cube.cells D.entries D.description gap).Image
      (readings site.geometry) D.entries (readings site.middle))
    (geomHeader : Header frame origin task.cube.cables task.cube.cells D.entries (readings site.geometry))
    {readerIn readerGuess readerGates : ℕ} (high : task.endAddress w readerIn readerGuess readerGates < 2^w)
    (reserve : task.cube.header.header=Allocation.stop first prof gates words width w)
    (complete : task.cube.cables*3+(RoutingOutputs.count task.cube.cables task.cube.cells D.entries (D.teams*D.sites)+
      ((task.cube.cells+(D.entries+task.cube.cells))+(37+tail))) ≤ words)
    {input : ℕ → ℕ} {home : Fin D.entries → Fin task.cube.cells} (native : NativeEntry task.cube frame ctl decl.1 R input prior written)
    (control : FrozenControlEntry task (task.openInputs u.val frame (tables).ends ctl (tables).livePairs
      (D.teams*D.sites) D.entries bankBits home hdr) frame (ep 0).val ctl (tables).ends w
      (fun c => suppliedSize N cell c) written (readings before))
    (seed : PreparedReportInput ep opened.val.2.2 cs q description)
    (alloc : ReportAllocation task.before task.after banks l cs q) (bankAt : banks.bankStart=task.cube.cellBank) :
    IssuedReportFrame task ep reported.val.2.2 (tables).ends ctl (D.directory pp lp).length := by
  have head : readings ep 0=frame := control.frame
  have low : frame+112≤receiving := site.origin ▸ site.placement.rawStart
  have rawAt : readings site.middle (frame+8)=receiving := site.origin ▸ site.placement.pointers.1
  have actual : readings (Directory.ISA.publish site.middle frame receiving (D.directory pp lp))=prior := by
    rw [site.actual,site.origin]
  have header := published_routing_header pp lp place geomHeader low (by unfold Allocation.dest Allocation.temp; omega)
  have ends := site.rows.choose_spec.choose
  rw [site.origin] at ends
  have keep : CubeAllocation.HostRetention task.cube frame prior written (readings before) :=
    ⟨control.retained.primary,fun j hj h₀ h₁ => (control.retained.lower j hj h₀ h₁).trans (native.low j hj),control.retained.tables⟩
  have one (j : ℕ) (small : j<112) (ne₁ : j≠13) (ne₂ : j≠46) : prior (frame+j)=readings before (frame+j) :=
    (keep.lower _ (by have := keep.primary; omega) (by omega) (by omega)).symm
  have room : ctl+37 ≤ task.cube.header.header := by
    rw [reserve]
    unfold RoutingOutputs.count at complete
    dsimp only [controlsBase,bases,Allocation.stop,Allocation.packed,Allocation.dense]
    omega
  have controlsAt (i : Fin 37) : written (ctl+i.val)=task.controls i.val :=
    (control.retained.lower _ (by have := i.isLt; omega) (by have := control.frameEnd; omega)
      (by have := control.frameEnd; omega)).symm.trans (control.controls i)
  have rest := task.signed_fragment_room ep u opened reported N cell aux siteID edgeID portID F D pp lp
    receiving prof gates words width tail (geom:=site.geometry) (placed:=site.middle) («written»:=written)
    (input:=input) (gap:=gap) (original:=original) (live:=live) (bankBits:=bankBits) (l:=l) (cs:=cs) (q:=q)
    («banks»:=banks) (description:=description) home hdr rep codes fieldFit
    (fun c => (Nat.le_add_right _ _).trans (allocation c)) image (head.symm ▸ place)
    high reserve complete (head.symm ▸ low) (head.symm ▸ rawAt) site.input.records controlsAt decl.1
  dsimp only at rest
  rw [head] at rest
  have ready := control.ready
  change OpenSuffix.Ready _ (readings ep 0) _ _ at ready
  rw [head] at ready
  rw [actual] at header rest
  have clean := rest header
    ((one 92 (by decide) (by decide) (by decide)).trans control.controlWord)
    ((one 72 (by decide) (by decide) (by decide)).trans control.placement.pointer)
    ends native keep ready control.placement seed alloc bankAt
  change ∃ fr : FragmentDirectoryInput ep reported.val.2.2, _
  simpa only [show (ep 0).val=frame from head] using clean

/-- The arbitrary report returned on this candidate's owned memory yields its
actual compact delivery count, sparse offsets and cell directory. The only
run after the owned return used here is the control opener and report reader. -/
theorem CandidateSite.fragmentRoom (u : Fin (R+1))
    (opened : Returns Evaluator.SignedPrep.controls ep em bank before)
    (reported : Returns prepareCellReports ep em opened.val.2.1 opened.val.2.2)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {banks : CellBanks.Layout}
    {description : ℕ} (hdr : Fin D.entries → BottomReports.BundleHeader)
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fieldFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (allocation : ∀ c, suppliedSize N cell c+gap ≤ task.cube.cellStride)
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings site.geometry))
    (place : (privateLayout frame origin task.cube.cables task.cube.cells D.entries D.description gap).Image
      (readings site.geometry) D.entries (readings site.middle))
    (geomHeader : Header frame origin task.cube.cables task.cube.cells D.entries (readings site.geometry))
    {readerIn readerGuess readerGates : ℕ} (high : task.endAddress w readerIn readerGuess readerGates < 2^w)
    (reserve : task.cube.header.header=Allocation.stop first prof gates words width w)
    (complete : task.cube.cables*3+(RoutingOutputs.count task.cube.cables task.cube.cells D.entries (D.teams*D.sites)+
      ((task.cube.cells+(D.entries+task.cube.cells))+(37+tail))) ≤ words)
    {input : ℕ → ℕ} {home : Fin D.entries → Fin task.cube.cells} (native : NativeEntry task.cube frame ctl decl.1 R input prior written)
    (control : FrozenControlEntry task (task.openInputs u.val frame (tables).ends ctl (tables).livePairs
      (D.teams*D.sites) D.entries bankBits home hdr) frame (ep 0).val ctl (tables).ends w
      (fun c => suppliedSize N cell c) written (readings before))
    (seed : PreparedReportInput ep opened.val.2.2 cs q description)
    (alloc : ReportAllocation task.before task.after banks l cs q) (bankAt : banks.bankStart=task.cube.cellBank) :
    ∃ fr : FragmentDirectoryInput ep reported.val.2.2, fr.layout.count=(D.directory pp lp).length ∧
      task.fragments.cells=fr.layout.cells ∧ fr.layout.host.count=task.cube.cables ∧
      FragmentRows.SparseGeometry task fr.layout (tables).ends ctl := by
  obtain ⟨fr,_,count,_,cells,cables,_,_,geo⟩ := site.issuedFragmentRoom task aux siteID edgeID portID F u opened
    reported hdr rep codes fieldFit allocation image place geomHeader high reserve complete native control seed alloc bankAt
  exact ⟨fr,count,cells,cables,geo⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
