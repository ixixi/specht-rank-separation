module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0274
public import OAI.Computability.BorderVNP.PlaneProof.S0515B
public import OAI.Computability.BorderVNP.PlaneProof.S0508B
public import OAI.Computability.BorderVNP.PlaneProof.S0483B
public import OAI.Computability.BorderVNP.PlaneProof.S0512B
public import OAI.Computability.BorderVNP.PlaneProof.S0512
public import OAI.Computability.BorderVNP.PlaneProof.S0232
public import OAI.Computability.BorderVNP.PlaneProof.S0388
public import OAI.Computability.BorderVNP.PlaneProof.S0445B
public import OAI.Computability.BorderVNP.PlaneProof.S0515
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPublishedHostCables

/-! # The host's cable rows after the actual placement, publication, and owned pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open RoutingISA VPVNP.BurstRAM Crossing

variable {dir : Directory.Layout} {frame origin cables cells base gap w : ℕ}
    {profile placed : Memory w} (pp lp : ℕ → ℕ × ℕ)

local notation3 (prettyPrint := false) "pr" => privateLayout frame origin cables cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "pubMem" => readings (Directory.ISA.publish placed frame base (dir.directory pp lp))

/-- The cable triples and endpoint pointers precede every private-placement write,
and follow the actual sparse demand directory. -/
theorem published_cable_words (place : (pr).Image (readings profile) dir.entries (readings placed))
    (first : frame+112 ≤ base) (reserve : base+7*dir.candidates ≤ origin) :
    ∀ a, origin ≤ a → a < origin+5*cables → pubMem a=readings profile a := by
  intro a lo hi
  have plen := Nat.mul_le_mul_left 7 (dir.directory_length_le pp lp)
  have p := place.outside a (fun j hj => by dsimp only [privateLayout,bases]; omega)
    (.inl (by dsimp only [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]; omega))
  exact (congrArg Fin.val (CableTriples.published_outside placed frame base (dir.directory pp lp) a
    (by omega) (.inr (by omega)))).trans p

/-- Publication rewrites one header entry. All six routing header fields of the
actual emitted geometry survive both private placement and directory publication. -/
theorem published_routing_header (place : (pr).Image (readings profile) dir.entries (readings placed))
    (hdr : Header frame origin cables cells dir.entries (readings profile))
    (first : frame+112 ≤ base) (reserve : base+7*dir.candidates ≤ origin) :
    Header frame origin cables cells dir.entries pubMem := by
  have keep (i : ℕ) (lt : i<112) (ne : i≠9) : pubMem (frame+i)=readings profile (frame+i) := by
    have p := place.outside (frame+i) (fun j hj => by dsimp only [privateLayout,bases]; omega)
      (.inl (by dsimp only [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]; omega))
    exact (congrArg Fin.val (CableTriples.published_outside placed frame base (dir.directory pp lp) (frame+i)
      (by omega) (.inl (by omega)))).trans p
  exact ⟨(keep 6 (by decide) (by decide)).trans hdr.cables,
    (keep 7 (by decide) (by decide)).trans hdr.edges,
    (keep 11 (by decide) (by decide)).trans hdr.cells,
    (keep 64 (by decide) (by decide)).trans hdr.privatePairs,
    (keep 65 (by decide) (by decide)).trans hdr.livePairs,
    (keep 87 (by decide) (by decide)).trans hdr.ends⟩

end Packing.RoutingOutputs

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical
open Packing.RoutingOutputs BorderVNP.Cube RoutingISA ParseBatchSort VPVNP.BurstRAM FiniteEvaluator
open scoped Classical

variable {D sz n d k b w frame origin base gap : ℕ} {P σ : Type*} [Fintype P] [Fintype σ]
    {bits : P → ℕ} {ar : CubeArena.Layout} {dir : Directory.Layout}
    (N : Network D P bits) (cell : N.Site → Fin ar.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin sz) (edgeID : N.Edge ↪ Fin ar.cables) (portID : P ↪ Fin n)
    (F : Fields sz ar.cables n ar.cells d k b σ) {x : σ → Bool} {A : ℕ}
    {old : Fin dir.entries → Fin sz} {ports : Fin A → Fin n}
    {profile placed : Memory w} {written out : ℕ → ℕ}
local notation3 (prettyPrint := false) "pr" => privateLayout frame origin ar.cables ar.cells dir.entries dir.description gap

/-- The two cable passes at the owned return see the true cable and endpoint addresses
from the emitted geometry, including vacant ordinals and zero-width edges. -/
theorem CableRows.ofPublished (rep : Represents N cell aux siteID edgeID portID F x)
    (ids : ∀ c,(F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (img : Image F old ports x origin (readings profile))
    (pp lp : ℕ → ℕ × ℕ)
    (place : (pr).Image (readings profile) dir.entries (readings placed))
    (hdr : Header frame origin ar.cables ar.cells dir.entries (readings profile))
    (first : frame+112 ≤ base) (reserve : base+7*dir.candidates ≤ origin)
    (endGeo : origin+5*ar.cables ≤ ar.header.header)
    (retention : CubeAllocation.HostRetention ar frame
      (readings (Directory.ISA.publish placed frame base (dir.directory pp lp))) written out) :
    CableRows N cell edgeID portID (HostScatter.Layout.fromFrame frame out) out := by
  have pointers := retention.header (published_routing_header pp lp place hdr first reserve)
  apply CableRows.ofImage N cell edgeID portID _ _ aux siteID F rep ids fieldRoom img
    pointers.cables pointers.ends pointers.edges
  intro a lo hi
  exact (retention.geometry (by omega) a lo (hi.trans_le endGeo)).trans
    (published_cable_words pp lp place first reserve a lo hi)

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalLocalReportSetup

/-! # Physical per-team report data on every chronological choice

The owned directory supplies the same cell descriptors on each control return.
The serializer reads the memory left by the report run for the chosen private
rows, so its fitting conditions can use the corresponding native return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA

/-- Recover the input of the executable report traversal from the physical
allocation, forgetting only the logical native assignments attached to its cells. -/
theorem ReportSetup.preparedInput {l : ReportLayout} {w : ℕ} {pub : Arg → Word w} {m : Memory w}
    {q : ReportCursor} {description : ℕ} {ss : List (AssignedCell l)} (setup : ReportSetup pub m q description ss) :
    PreparedReportInput pub m (ss.map AssignedCell.report) q description :=
  ⟨setup.framePointer,setup.priorZero,by simpa only [List.length_map] using setup.seeded,setup.frameRoom,setup.controlRoom,
    by simpa only [List.length_map] using setup.headersRoom,setup.rawRoom,setup.arena⟩

end DiagonalTallyCellReports

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyCellReports

/-- Install the actual cell list from the owned directory. Every private row
choice runs on the genuine control return and supplies its own post-report
registers and memory to the sparse serializer. -/
noncomputable def LocalReportData.ofReportSetup {l : ReportLayout} {w : ℕ} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w} (cs : List (ReportCell l))
    (cursor : ReportCursor) (description : ℕ)
    (ss : (d : Returns controls pub mac s m) → List (AssignedCell l))
    (actual : ∀ d, (ss d).map AssignedCell.report=cs)
    (setup : ∀ d, ReportSetup pub d.val.2.2 cursor description (ss d))
    (arguments : ∀ (d : Returns controls pub mac s m) (r : Returns prepareCellReports pub mac d.val.2.1 d.val.2.2),
      ArgumentInput pub mac r.val.2.1 r.val.2.2) : LocalReportData pub mac s m where
  layout := l
  cells := cs
  cursor := cursor
  description := description
  seed d := actual d ▸ (setup d).preparedInput
  argumentsFit d rows := arguments d (assignedReportReturnEquiv (actual d ▸ (setup d).preparedInput) mac d.val.2.1 rows)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalBootedPinLibrary

/-! # The installed library of a returned native pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit BorderVNP.Cube CellMacro.Generator JointHeader Routing

variable {R r t d link inner n w : ℕ} {Edge : Type} {gen : Fragment IO}
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    {ext : Exterior R r link → Bool} {u : Fin (R+1)} (B : BootedPinStart gen G pub reg args pin ext u)

/-- The installed instruction routines are fixed before any guesses are read. -/
theorem BootedPinStart.start_routines :
    B.start.routines = TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n) := rfl

/-- Identify the installed library by its routines without expanding the instructions. -/
theorem BootedPinStart.installed_routines :
    install gen n B.start.routines = install gen n (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)) :=
  B.installed_routines_at.symm

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPinnedScheduledBudget

/-! # The native team budget on the scheduled RAM of a returned signed writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeArena CubeHeaderInstall
open TeamContraction.JointHeader Transmission DiagonalResidueRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0445B (canonicalRead)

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

include P room in
set_option maxHeartbeats 1200000 in
/-- The actual returning writer has passed the native group checks. They
control every realization of its exact greedy assignment on the same
returned label/interval output, including the one stored by NativeEntry. -/
theorem WriterHistory.pinned_budget_on_return {reg doneReg : Bank w} {es : List (TeamRAM.Event w)} {doneMem : Memory w}
    (W : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg published es doneReg doneMem)
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg published)
    (select : Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h)
    (spells : (show ar.header.cap=declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s by
      rw [room.geometry]; rfl) ▸ raw = broadcast ar.b ar.s select) :
    let decl := Scatter.Assignment.Routed.trueDeclaration ar.b ar.s select
    let tl := teamLayout ar R
    let prof := powerHeaderImage ar f.dst (readings z.val.2.2)
    ∀ scheduled : ℕ → ℕ, GroupWeights.ScheduleResult (weightLayout ar (pub 0).val decl.1.val) tl prof scheduled →
      (TeamBudget.Layout.mk (R+1) X tl.totals).Passes scheduled := by
  intro decl tl prof scheduled elected
  obtain ⟨tr,mid,selected,chooser,_,_,_,test⟩ :=
    P.raw_schedule f old fresh gates outputs width off ell controls mac reg G claims pad raw R X room.boot room.geometry
      room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena room.labels room.cells room.teamCount
      room.teamArena room.budget room.million room.scaled room.controlLow room.pointers room.processors room.payload room.fields
      room.rawSpace room.records
  obtain ⟨⟨_,_,cap⟩,_⟩ := test.2 W.runs
  obtain rfl : selected=z.val.2.2 := (chooser.unique_of_deterministic (by decide) z.property).2.2
  have shape : ar.header.cap=declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s := by rw [room.geometry]; rfl
  have axis : decl.1.val=readCode (ar.n+1) raw.1 := (canonicalRead select raw shape spells).1.symm
  apply (elected.passes_iff X).mpr
  rw [axis]
  exact cap

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalBootedNativeReturn

/-! # The full native startup on the input tape used by the public header decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Pins
open RoutingISA.CompactMachine PackedHistoryCircuit DiagonalResidueRAM CellMacro.Generator BorderVNP.Cube.Tally

variable {R r t d link inner n w : ℕ} {Edge : Type} {gen : Fragment IO}
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {live : Fin d → Bool} {wire : Exterior R r link → Bool} {u : Fin (R+1)}
    (B : BootedPinStart gen G pub regs args live wire u)
local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
local notation3 (prettyPrint := false) "installed" => install gen n mac
local notation3 (prettyPrint := false) "L" => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "f" => G.transferFrame u (args u).header (args u).dst
local notation3 (prettyPrint := false) "F" => G.processorFields u live wire (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "initial" => processorMemory F w

private theorem return_on_mac {width : ℕ} {c : Code} {input : Arg → Word width} {s : RoutingISA.Bank width}
    {m : Memory width} {m₀ m₁ : TeamOpcode.Macros width 8} (h : m₀=m₁) (r : Returns c input m₀ s m) :
    ∃ out : Returns c input m₁ s m, out.val=r.val := by
  subst m₁
  exact ⟨r,rfl⟩

/-- Restore the full installed startup on the original public processor tape.
The tape is fixed before any of the three scratch base addresses are used. -/
theorem BootedPinStart.fullNativeGeometryReturnAt (ib hb sb : ℕ) (g : Fin (L).guessWidth → Bool)
    (geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2) :
    ∃ run : Returns (withStartup pinGeometry) (pub u) mac (regs u)
      (processorMemory (G.processorFields u live wire ib hb sb) w), run.val.2=geo.val.2 := by
  obtain ⟨run,same⟩ := B.fullGeometryReturn g geo
  obtain ⟨out,eqn⟩ := return_on_mac (siteLibrary_installed gen n).symm run
  exact ⟨out,(congrArg Prod.snd eqn).trans same⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalHostDataTerm

/-! # Applying the host reader to the returned slotted writer and its actual packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Lean Meta Elab Term

/-- The original writer fixes the slot type, its finite enumeration and the three address maps.
They are common to the teams whose returned writers will use them. -/
private def returnedSlotInventory (writers : Expr) : TermElabM (Array Expr) := do
  forallBoundedTelescope (← inferType writers) (some 1) fun teams writerType => do
    unless teams.size == 1 do throwError "expected one returned writer per team"
    let some writer ← whnfUntil writerType ``SlottedWriter | throwError "expected the returned SlottedWriter"
    let operands := writer.getAppArgs
    let inventory := operands.extract (operands.size - 5) operands.size
    unless inventory.size == 5 do throwError "incomplete slotted writer inventory"
    for operand in inventory do
      if operand.containsFVar teams[0]!.fvarId! then throwError "the slot inventory varies by team"
    return inventory

/-- The raw input records the common volume used when the pinned packet was opened. -/
private def returnedPacketVolume (rawInputs : Expr) : TermElabM Expr := do
  forallBoundedTelescope (← inferType rawInputs) (some 1) fun teams inputType => do
    unless teams.size == 1 do throwError "expected one raw input per team"
    let some input ← whnfUntil inputType ``PinnedRawInput | throwError "expected the returned PinnedRawInput"
    let volume := input.getAppArgs.back!
    if volume.containsFVar teams[0]!.fvarId! then throwError "the packet volume varies by team"
    return volume

/-- Supply the original host reader from the first slot after its capacity bound through the
shared read. The packet fixes the volume and decoded declaration. The actual writer receipt
fixes the register bank. The resulting reader takes the original pin inputs next. -/
elab (name := nativeHostDataTerm) "nativeHostData% " callee:ident
    &"from" "[" frames:term "," processors:term "," guess:term "," inputs:term "," team:term "," writes:term "]"
    &"buffer" "[" old:term "," fresh:term "," gates:term "," outputs:term "," width:term "," off:term "," ell:term ","
      ctl:term "," bits:term "," claims:term "," pad:term "," raw:term "]"
    &"opening" rawInput:term:max &"reports" reg:term:max issued:term:max &"reads" shared:term:max : term => do
  let read (source : Term) : TermElabM Expr := elabTerm source none
  let reader ← elabTerm (← `(@$callee)) none
  let writers ← read writes
  let inventory ← returnedSlotInventory writers
  let rawFields ← read rawInput
  let volume ← returnedPacketVolume rawFields
  let source := inventory ++ #[← read frames, ← read processors, ← read guess, ← read inputs, ← read team, writers]
  let packet := #[← read old, ← read fresh, ← read gates, ← read outputs, ← read width, ← read off, ← read ell,
    ← read ctl, volume, ← read bits, ← read claims, ← read pad, ← read raw, rawFields]
  let atDecode := mkAppN reader (source ++ packet)
  let .forallE name domain _ _ ← whnf (← inferType atDecode) | throwError "missing the decoded declaration"
  unless name.eraseMacroScopes == `decoded do throwError "expected the decoded declaration, got {name}"
  let some equality ← whnfUntil domain ``Eq | throwError "the decoded declaration must be an equality"
  let decoded ← mkEqRefl equality.getAppArgs[1]!
  let afterRead := mkAppN atDecode #[decoded, ← read reg, ← read issued, ← read shared]
  let .forallE next _ _ _ ← whnf (← inferType afterRead) | throwError "missing the native pin continuation"
  unless next.eraseMacroScopes == `input do throwError "expected the native pin input, got {next}"
  return afterRead

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
