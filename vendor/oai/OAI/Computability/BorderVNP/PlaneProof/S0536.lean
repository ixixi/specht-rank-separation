module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0507
public import OAI.Computability.BorderVNP.PlaneProof.S0307
public import OAI.Computability.BorderVNP.PlaneProof.S0528B
public import OAI.Computability.BorderVNP.PlaneProof.S0529
public import OAI.Computability.BorderVNP.PlaneProof.S0487
public import OAI.Computability.BorderVNP.PlaneProof.S0512B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalRoutedConstantInstall

/-! # Installing the signed cube dictionary on the actual returned shared routes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube Physical DiagonalTallyPacketEmit
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0347 (detOfUnsigned)

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} (writer : SharedWriters f g src)
    (ar : CubeArena.Layout) (template : Frame) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)

local notation "pack" => CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
local notation "ids" => CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s

include writer in
/-- The physical route copies all constant pointers through to the real
installer. Each actual installation is unique and preserves the published
four-array image with its own clock charge. The decoded values may be zero. -/
theorem SharedWriters.signedInstallOnRoute
    (physical : ∀ u, f.table=ar.table (readings (H u).pub 0) count)
    (initial : ∀ u, CubeConstants.Fields pack (readings (H u).pub 0) ids (src u))
    (low : ∀ u, readings (H u).pub 0+112 ≤ ar.header.header)
    (privateRegion : ∀ u, readings (H u).pub 0+112 ≤ ar.stop)
    (frame : ∀ u, g.frame=readings (H u).pub 0)
    (total : CubeConstants.arenaEnd ar.stop id < 2^w) (values : CubeConstants.valueBound id < 2^w) :
    ∀ u, let base := readings (H u).pub 0
      let before := (H u).history.val.2.2
      CubeConstants.Fits pack w base ids id ∧ CubeConstants.Fields pack base ids (readings before) ∧
      ∃! z : Returns (CubeConstants.install id) (H u).pub (H u).macros (H u).history.val.2.1 before,
        traceCost z.val.1 ≤ (CubeConstants.install id).slots ∧
          readings z.val.2.2 = CubeConstants.image pack ids id (readings before) := by
  intro u base before
  have fit := CubeConstants.inArena_fits template ar.stop base id (privateRegion u) total values
  have fields := writer.returned_constant_fields ar base count (physical u) (low u) (frame u) pack ids u (initial u)
  obtain ⟨es,s,m,h,cost,image⟩ := CubeConstants.install_run (H u).pub (H u).macros
    (H u).history.val.2.1 before pack ids id fit fields
  refine ⟨fit,fields,⟨(es,s,m),h⟩,⟨cost,image⟩,?_⟩
  intro z _
  obtain ⟨trace,reg,ram⟩ := z.property.unique_of_deterministic
    (detOfUnsigned _ (CubeConstants.install_unsigned id).1) h
  exact Subtype.ext (Prod.ext trace (Prod.ext reg ram))

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorSignedRouteSplit

/-! # The owned-group traversal inside a returned field route

Splitting a returning installer and traversal at the instruction boundary
recovers the actual intermediate registers and memory. The installer makes
no private choices, so the traversal carries the entire private tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Tally RoutingISA VPVNP.BurstRAM

variable {Team F : Type*} [Fintype F] (ar : CubeArena.Layout)
variable (table : TableEntry ar.n ar.b ar.h ar.K ar.s → F)
variable {w : ℕ} {pub : Team → Arg → Word w} {mac : Team → TeamOpcode.Macros w 8}
variable {regs : Team → Bank w} {original : Team → Memory w}
variable (paths : ∀ u, Evaluator.Returns (installGroups table) (pub u) (mac u) (regs u) (original u))

private structure SplitAt (u : Team) where
  middleRegs : Bank w
  mem : Memory w
  first : List (TeamRAM.Event w)
  last : List (TeamRAM.Event w)
  events : (paths u).val.1=first++last
  installed : Runs (pub u) (mac u) (CubeDeck.install table) (regs u) (original u) first middleRegs mem
  traversed : Runs (pub u) (mac u) (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s) middleRegs mem last
    (paths u).val.2.1 (paths u).val.2.2

private noncomputable def splitAt (u : Team) : SplitAt ar table paths u := Classical.choice (by
  obtain ⟨s,m,es,fs,eq,first,last⟩ := Runs.seq_iff.mp (paths u).property
  exact ⟨⟨s,m,es,fs,eq,first,last⟩⟩)

/-- The returning owned traversals reached after the actual field installers.
The final registers and output RAM are the endpoints of the original programs. -/
noncomputable def splitTeams : TeamRows.Returns Team ar w where
  pub := pub
  macros := mac
  initialRegs u := (splitAt ar table paths u).middleRegs
  input u := (splitAt ar table paths u).mem
  events u := (splitAt ar table paths u).last
  finalRegs u := (paths u).val.2.1
  output u := (paths u).val.2.2
  path u := (splitAt ar table paths u).traversed

/-- The intermediate bank and RAM are reached by a real installer run. -/
theorem split_install (u : Team) : ∃ es, Runs (pub u) (mac u) (CubeDeck.install table) (regs u) (original u)
    es ((splitTeams ar table paths).initialRegs u) ((splitTeams ar table paths).input u) :=
  ⟨(splitAt ar table paths u).first,(splitAt ar table paths u).installed⟩

/-- Every private choice of the combined run belongs to the owned traversal. -/
theorem split_tape (u : Team) :
    (splitTeams ar table paths).tape ar u=(paths u).val.1.flatMap TeamRAM.Event.choices := by
  let cut := splitAt ar table paths u
  have empty : cut.first.flatMap TeamRAM.Event.choices=[] := List.flatMap_eq_nil_iff.mpr fun e he =>
    (cut.installed.unsigned_events (CubeConstants.install_unsigned (CubeDeck.entry table)).1 e he).1
  change cut.last.flatMap _=_
  rw [cut.events,List.flatMap_append,empty,List.nil_append]

end FiniteEvaluator.CubeTriple

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter DiagonalTallyPacketEmit FiniteEvaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {delivery : ReturnedDelivery G pin ext wire dir pp lp owner origin stride H pins}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {F : Type*} [Fintype F]

/-- A returned writer and the source's scanner and installer words supply the physical
handoff at any declaration, including declarations with invalid common bit strings. -/
theorem SharedWriters.splitHandoff (writer : SharedWriters delivery g src) (ar : CubeArena.Layout)
    (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (table : TableEntry ar.n ar.b ar.h ar.K ar.s → F) (template : Frame) (count : ℕ)
    {mc : Fin (R+1) → TeamOpcode.Macros w 8}
    (paths : ∀ u, Evaluator.Returns (CubeTriple.installGroups table) (H u).pub (mc u)
      (H u).history.val.2.1 (H u).history.val.2.2) (model : ∀ u, (H u).macros=mc u)
    (banks : g.banks=ar.pairBase) (spacing : g.stride=ar.pairStride)
    (room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0)) (tab : ∀ u, delivery.table=ar.table (readings (H u).pub 0) count)
    (frame : ∀ u, g.frame=readings (H u).pub 0)
    (scanner : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
      (readings (H u).pub) (src u) decl.2)
    (wide : CubeDeck.minimumWidth F ar.n ar.b ar.h ar.K ar.s ≤ w)
    (deck : CubeConstants.arenaEnd ar.stop (CubeDeck.entry table)<2^w)
    (fields : ∀ u, CubeConstants.Fields (CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s)
      (readings (H u).pub 0) (CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s) (src u)) :
    OwnedHandoff delivery g src ar decl group template (CubeDeck.entry table) count (CubeTriple.splitTeams ar table paths) := by
  refine ⟨fun _ => rfl,fun u => (model u).symm,banks,spacing,room,tab,frame,scanner,?_,?_,?_⟩
  · intro u
    have header := LocalRow.header_le_publicBase ar
    have separate := ar.separated
    have primary := (room u).primary
    exact CubeDeck.fits table template ar.stop (readings (H u).pub 0) (by omega) deck wide
  · intro u
    exact writer.returned_constant_fields ar (readings (H u).pub 0) count (tab u) (room u).primary
      (frame u) _ _ u (fields u)
  · intro u
    obtain ⟨es,run⟩ := CubeTriple.split_install ar table paths u
    exact ⟨es,(congrArg (fun macros => Runs (H u).pub macros (CubeDeck.install table)
      (H u).history.val.2.1 (H u).history.val.2.2 es ((CubeTriple.splitTeams ar table paths).initialRegs u)
      ((CubeTriple.splitTeams ar table paths).input u)) (model u)).mpr run⟩

end TeamContraction

namespace FiniteDiagonal.FieldRawLayout.SignedRouteReceipt

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open FiniteEvaluator RoutingISA TeamContraction VPVNP.BurstRAM

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable {V : FieldRawLayout L S} {R : ℕ} {raw : V.Raw R} {codec : Cells.Codec} (a : SignedRouteReceipt V R raw codec)
variable (paths : a.Returns)

local notation "decl" => Assignment.Routed.trueDeclaration L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "group" => V.owners R (Sigma.fst (Prod.fst raw))

/-- Owned-group returns on the signed route's actual register and memory histories. -/
noncomputable abbrev split : TeamRows.Returns (Fin (R+1)) a.arena a.w :=
  CubeTriple.splitTeams a.arena a.table paths

/-- Splitting this signed route preserves each team's exact private choices. -/
theorem split_tape (u : Fin (R+1)) :
    (a.split paths).tape a.arena u=(paths u).val.1.flatMap TeamRAM.Event.choices :=
  CubeTriple.split_tape a.arena a.table paths u

set_option maxHeartbeats 1200000 in
/-- The physical delivery, four surviving installer pointers, and actual installer
returns provide the scanner handoff for the complete family of split team paths. -/
theorem split_handoff : OwnedHandoff a.delivery a.g a.src a.arena decl group
    (a.signedArena.lookupFrame 0) (CubeDeck.entry a.table) a.count (a.split paths) := by
  apply a.writer.splitHandoff a.arena decl group a.table (a.signedArena.lookupFrame 0) a.count paths
    a.model a.banks a.spacing a.room a.tab a.frame a.scanner a.wide _ (a.fields ·)
  let A := V.bankData R raw a.arena.header.packetBase a.arena.singleBank
  obtain ⟨_,ds,_,_,rf,ids,top⟩ := a.signedArena.lookup_rooms (count:=0) A rfl (Nat.zero_le _) (Nat.zero_le _)
    a.digits (a.room 0).primary a.word
  exact ds.trans_lt (by omega)

end FiniteDiagonal.FieldRawLayout.SignedRouteReceipt

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveReportMap

/-! # The native received report rows are independent of the original private choices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

/-- Transport assignments between two received directories that agree after
erasing the proposed digits. The actual list of report rows is kept literally. -/
def sameReportAssignments {l : ReportLayout} {cs ds : List (ReportCell l)}
    (same : eraseReportBits cs=eraseReportBits ds) : ReportAssignments cs ≃ ReportAssignments ds where
  toFun x := ⟨x.val,x.property.trans same⟩
  invFun x := ⟨x.val,x.property.trans same.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

end DiagonalTallyCellReports

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs
open RoutingISA RoutingISA.Evaluator DiagonalTallyCellReports DiagonalResidueRAM

variable {D C ns ne np n d blocks b h K s T w : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    (physical : ∀ u,List (ReportCell (layout u))) (same : ∀ u,eraseReportBits (physical u)=eraseReportBits (R.cells u))

local notation3 "ss" => R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw

/-- The reports indexed by the physical preparation and the reports indexed
by the original core have exactly the same rows, even on a failed original
core and on every malformed report. -/
noncomputable def physicalReportEquiv :
    ((u : Fin T) → ReportAssignments (physical u)) ≃ NativeReports ss :=
  Equiv.piCongrRight fun u => sameReportAssignments ((same u).trans (congrArg eraseReportBits
    (R.assigned_report N cell siteID edgeID portID state owners slot ports owner bottom q raw u)).symm)

local notation3 "E" => R.physicalReportEquiv N cell siteID edgeID portID state owners slot ports owner bottom q raw physical same

/-- Both directions keep every proposed physical byte and its immutable cell
header at the same team and native ordinal. -/
theorem physicalReportEquiv_rows (r : (u : Fin T) → ReportAssignments (physical u)) (u : Fin T) :
    ((E r) u).val=(r u).val := rfl

theorem physicalReportEquiv_symm_rows (r : NativeReports ss) (u : Fin T) :
    (((E).symm r) u).val=(r u).val := rfl

/-- Read the chronological physical report choices and the resulting cell
images on an arbitrary original-core-indexed assignment through the actual
native report-return bijection. -/
theorem physicalReportEquiv_return (u : Fin T) {pub : Arg → Word w} {mem : Memory w} {cursor : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub mem (physical u) cursor description)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (r : NativeReports ss) :
    let z := assignedReportReturnEquiv seed mac reg ((E).symm r u)
    TraceOK z.val.1 (reportBits (r u).val) z.val.1.length ∧
      readings z.val.2.2=Function.update (cellImages (r u).val cursor (readings mem))
        ((layout u).frame+35) (cellOperands (r u).val cursor).length :=
  assignedReportReturnEquiv_spec seed mac reg ((E).symm r u)

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end
