module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0528B
public import OAI.Computability.BorderVNP.PlaneProof.S0470
public import OAI.Computability.BorderVNP.PlaneProof.S0498B
public import OAI.Computability.BorderVNP.PlaneProof.S0514B
public import OAI.Computability.BorderVNP.PlaneProof.S0530B
public import OAI.Computability.BorderVNP.PlaneProof.S0461B
public import OAI.Computability.BorderVNP.PlaneProof.S0519B
public import OAI.Computability.BorderVNP.PlaneProof.S0531
public import OAI.Computability.BorderVNP.PlaneProof.S0439B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPrepWriterFrame

/-! # The signed preparation frame on the actual four published routing stages -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally TeamContraction
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0470 (groups_deterministic)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0460 (schedule_native)

variable {n K h w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s t : Bank w} {m mt : Memory w}
    (epoch : Returns epochPlacement pub mac s m)
    (directory : Returns Packing.Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
    {es : List (TeamRAM.Event w)}
    (W : WriterHistory n (selectorWidth n K h) pub mac directory.val.2.1 directory.val.2.2 es t mt)

/-- The signed pre-route return on the chronological public stages. -/
def returnedSchedule : Returns (schedule n K h) pub mac s m :=
  ⟨(epoch.val.1++(directory.val.1++es),t,mt),epoch.property.seq (directory.property.seq W.runs)⟩

/-- Each deterministic writer introduces zero choices; the entire schedule
shares the actual silent epoch's choice stream. -/
theorem returnedSchedule_empty (empty : epoch.val.1.flatMap TeamRAM.Event.choices=[]) :
    (returnedSchedule epoch directory W).val.1.flatMap TeamRAM.Event.choices=[] := by
  have data := Pins.noChoices directory.property (by decide)
  have groups := Pins.noChoices W.runs (groups_deterministic ..)
  simp only [returnedSchedule,List.flatMap_append,empty,data,groups,List.append_nil]

include W in
/-- Every returning history of the schedule has the exact measured sum of
the genuine epoch, publication and group-writer charges. -/
theorem returnedSchedule_cost (empty : epoch.val.1.flatMap TeamRAM.Event.choices=[])
    (p : Returns (schedule n K h) pub mac s m) :
    traceCost p.val.1=traceCost epoch.val.1+traceCost directory.val.1+traceCost es := by
  have same := return_eq_of_empty pub mac (schedule_native ..) (returnedSchedule epoch directory W) p
    (returnedSchedule_empty epoch directory W empty)
  rw [←same]
  change traceCost (epoch.val.1++(directory.val.1++es))=_
  rw [Transmission.cost_append,Transmission.cost_append,Nat.add_assoc]

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Tally SharedRows PackedHistoryCircuit
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0470 (groups_deterministic)

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (wire : WireLayout (R+1) r link) (ar : CubeArena.Layout) (D : Packing.Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (frame : ℕ) (header : List Bool) (len : header.length=wire.header)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
local notation "X" => HeaderExterior wire header
local notation "entries" => List.length (D.directory pp lp)
local notation "rows" => ar.sharedRows frame (Fin.val (Prod.fst decl)) entries
local notation "tab" => ar.table frame (entries+ar.header.d.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local notation "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "BF" u => G.transferFrame u wire.header (dst u)

variable (pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w) (mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior wire header → Fin (R+1) → Bank w) (mem : HeaderExterior wire header → Fin (R+1) → Memory w)
    (epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u))
    (published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2)
    (endReg : HeaderExterior wire header → Fin (R+1) → Bank w) (out : HeaderExterior wire header → Fin (R+1) → Memory w)
    (events : HeaderExterior wire header → Fin (R+1) → List (TeamRAM.Event w))
    (W : ∀ x u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub x u) (mac x u)
      (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u))

/-- Transport the per-exterior native guard's calibrated wire layout to the
fixed physical one. Equality of the common header length and the two matrix
indices is sufficient because the relay order is fixed by the team count. -/
noncomputable def PreparationFrame.ofPinnedWriters
    (empty : ∀ x u, (epoch x u).val.1.flatMap TeamRAM.Event.choices=[])
    (teams : R+1=ar.teams) (widths : wire.width=tableWidth tab row teams)
    (copied : ∀ x : X, ReturnedHeaders G pin x.val wire w)
    (calibrated : ∀ x : X, ∃ v : WireLayout (R+1) r link, v.header=header.length ∧
      v.width=tableWidth tab row teams ∧
      SharedRoutePrepared G pin x.val v D pp lp owner ar.cellBank ar.cellStride tab row
        (pub x) (out x) dst ib hb sb guess ∧
      ∀ u, (rows).Emitted (readings (W x u).sharedInput) (readings (out x u)) ∧
        (rows).Fits w (readings (W x u).sharedInput) ∧
        SymbolFrame rows (readings (W x u).sharedInput) ar.header.blocks ar.K ar.h decl group) :
    PreparationFrame G wire ar decl header pin pub mac reg mem := by
  let start (x : X) (u : Fin (R+1)) := SignedPrep.returnedSchedule (epoch x u) (published x u) (W x u)
  have actual (x : X) : SharedRoutePrepared G pin x.val wire D pp lp owner ar.cellBank ar.cellStride tab row
      (pub x) (out x) dst ib hb sb guess ∧
      ∀ u, (rows).Emitted (readings (W x u).sharedInput) (readings (out x u)) ∧
        (rows).Fits w (readings (W x u).sharedInput) ∧
        SymbolFrame rows (readings (W x u).sharedInput) ar.header.blocks ar.K ar.h decl group := by
    obtain ⟨v,head,wid,ready,read⟩ := calibrated x
    have same := Routing.WireLayout.eq_of_fields v wire (head.trans len) (wid.trans widths.symm)
    exact ⟨same ▸ ready,read⟩
  let x₀ : X := ⟨JointHeader.exterior wire header len (fun _ _ _ => false),
    observed_exterior wire header len (fun _ _ _ => false)⟩
  exact ⟨len,tab,row,D,pp,lp,owner,ar.cellBank,ar.cellStride,dst,ib,hb,sb,guess,rows,
    fun x u => readings (W x u).sharedInput,group,0,start,
    fun x u => SignedPrep.returnedSchedule_empty (epoch x u) (published x u) (W x u) (empty x u),
    fun x => (actual x).1,copied,fun x u => ((actual x).2 u).1,fun x u => ((actual x).2 u).2.1,
    rfl,rfl,rfl,(((actual x₀).2 0).2.1).viewsFit,fun x => ((actual x).2 0).2.2⟩

set_option maxHeartbeats 1400000 in
/-- The actual epoch, directory publisher, and group scheduler produce every return
of the frame. At each exterior the shared table keeps its own untouched input words.
The logical demand rows and group owners agree across all exteriors. -/
noncomputable def PreparationFrame.ofCompleteWriters
    (empty : ∀ x u, (epoch x u).val.1.flatMap TeamRAM.Event.choices=[])
    (done : ∀ x u, ReturnedWriters ar D pp lp owner decl group (PL u) (W x u))
    (teams : R+1=ar.teams) (enough : 2<ar.teams) (widths : wire.width=tableWidth tab row teams)
    (space : entries+ar.header.d.choose 2 ≤ ar.maxRows) (arena : ar.stop < 2^w) (rowFit : (tab).RowsFit w row)
    (links : ∀ u v z, wire.header+legLoad enough ((tab).widthMatrix row) v z +
      legLoad enough ((tab).widthMatrix row) z v ≤ (BF u).capacity)
    (low : frame+112 ≤ ar.header.header) (base : ∀ x u, (pub x u 0).val=frame)
    (pointers : ∀ x u, TablePointers tab (readings (published x u).val.2.2))
    (sources : ∀ (x : X) u, ProfileRouteInputs (G.processorFields u pin x.val (ib u) (hb u) (sb u))
      (BF u) (pub x u) (guess u) (published x u).val.2.2)
    (inputRoom : ∀ (x : X) u, (G.processorFields u pin x.val (ib u) (hb u) (sb u)).header.length ≤ frame)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+(PL u).count ≤ ar.header.header)
    (frameFit : ∀ x u, (BF u).Fits w (pub x u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (key : I ↪ ℕ) (bits : I → ℕ)
    (placement : Packing.Directory.BankPlacement D pp lp I cell key bits) (bounds : D.DestinationBounds)
    (slabs : ∀ c, Packing.Directory.DataSlabs.size cell bits c ≤ ar.cellStride)
    (processors : D.processors=r) (literal : D.literal=G.program.length+t)
    (copied : ∀ x : X, ReturnedHeaders G pin x.val wire w) :
    PreparationFrame G wire ar decl header pin pub mac reg mem := by
  apply PreparationFrame.ofPinnedWriters G wire ar D pp lp owner decl group frame header len pin guess dst ib hb sb
    pub mac reg mem epoch published endReg out events W empty teams widths copied
  intro x
  have actual := SharedRoutePrepared.of_complete_schedules (wire := wire) (W x) (done x)
    teams enough widths space arena rowFit links low (base x) (pointers x) (sources x) (inputRoom x)
    subRoom (frameFit x) cell key bits placement bounds slabs processors literal
  exact ⟨wire,len.symm,widths,actual.1,fun u => (actual.2 u).2⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedCalibratedWriters

/-! # Calibrating the signed shared wire at the actual published guard inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open BorderVNP.Cube BorderVNP.Cube.Physical Tally LocalRow CubeHeaderInstall JointHeader PackedHistoryCircuit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {header : ℕ}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {frame : ℕ}
variable {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}

local notation "entries" => List.length (D.directory pp lp)
local notation "tab" => ar.table frame (List.length (D.directory pp lp)+ar.header.d.choose 2)
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "PF" => fun u => G.processorFields u pin ext (ib u) (hb u) (sb u)
local notation "BF" => fun u => G.transferFrame u header (dst u)

set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

/-- The genuine signed raw-input certificate and selected route scale yield the
per-exterior layout required by the signed preparation frame. In particular its
link-capacity bounds are computed from the actual returned label memory of team zero. -/
theorem signed_calibrated_writer_layout {α ξ : ℝ} {scale : ℕ} (fit : Diagonal.RouteTableInputs ar D α ξ scale w frame link)
    (H : ∀ u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub u) (mac u) (startReg u) (initial u)
      (log u) (endReg u) (final u))
    (base : ∀ u,(pub u 0).val=frame)
    (pointers : ∀ u,TablePointers tab (readings (initial u)))
    (sources : ∀ u,ProfileRouteInputs ((PF) u) ((BF) u) (pub u) (guess u) (initial u))
    (inputRoom : ∀ u,((PF) u).header.length≤frame)
    (subRoom : ∀ u,frame+13 < ib u ∧ ib u+((PL) u).count ≤ ar.header.header)
    (frameFit : ∀ u, ((BF) u).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (widths : I → ℕ)
    (slotted : Memory w) (dest : ℕ) (P : SlottedWriter ar D pp lp ((PL) 0) (pub 0) slotted dest cell id widths)
    (published : initial 0 = Packing.Directory.ISA.publish slotted (pub 0 0).val dest (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (sourceTeams : D.teams=R+1)
    (literalRoom : D.literal ≤ TeamScales.literal α scale) (headerRoom : (header:ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ) (profile : List Bool)
    (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub 0) (slotted:=slotted)
      (base:=dest) ((BF) 0) old fresh gates outputs bitWidth off ell controls profile claims pad word R (TeamScales.exterior ξ r scale))
    (valid : declarationInRange word) (selected : Memory w) {es reg}
    (label : Runs (pub 0) (mac 0) (.seq LabelIndex.directoryProgram NativeIntervals.prepare) (startReg 0) (initial 0) es reg selected) :
    let axis := Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1)
    let decl : LengthDeclaration ar.n ar.header.d := ⟨axis,fun p j => readCode (ar.header.cap+1) (word.2 p j)⟩
    let input := powerHeaderImage ar ((BF) 0).dst (readings selected)
    let wl := weightLayout ar frame axis.val
    let group := fun j : Fin ar.header.d => TeamNative.owner R (wl.weight input) j.val
    let owner := ar.receivingOwner frame axis R input
    let g := ar.sharedRows frame axis.val entries
    let row := RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
    (∀ u,ReturnedWriters ar D pp lp owner decl group ((PL) u) (H u)) →
    ∃ L : WireLayout (R+1) r link,L.header=header ∧ L.width=tableWidth tab row room.teamArena.symm ∧
      SharedRoutePrepared G pin ext L D pp lp owner ar.cellBank ar.cellStride tab row pub final dst ib hb sb guess ∧
      ∀ u, g.Emitted (readings (H u).sharedInput) (readings (final u)) ∧ g.Fits w (readings (H u).sharedInput) ∧
        SymbolFrame g (readings (H u).sharedInput) ar.header.blocks ar.K ar.h decl group := by
  intro axis decl input wl group owner g row done
  apply pinned_sharedRoutePrepared fit.links H room.teamArena.symm fit.teams (fit.tables pp lp).1 fit.ceiling
    fit.frameBefore base pointers sources inputRoom subRoom frameFit cell id widths slotted dest P published
    processors literal sourceTeams room.processors room.fields room.payload literalRoom fit.teamBound headerRoom
    fit.physicalLink old fresh gates outputs bitWidth off ell profile claims pad word selected label
  · rw [published]; exact room.boot
  · exact room.geometry
  · exact room.copied
  · exact Nat.zero_lt_of_lt room.alphabet
  · exact room.blocks
  · exact room.bank
  · rw [published,←base 0]; exact room.labels
  · rw [published,←base 0]; exact room.cells
  · exact room.budget
  · exact room.million
  · exact room.scaled
  · exact valid
  · exact room.rawSpace
  · exact done

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalDeployedFeasiblePost

/-! # Numerical inputs of the native post on the selected frozen signed task -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP BurstRAM TeamContraction.ProcessorSlots DiagonalTallyAllocation

/-- Static inputs common to all issued arguments on one deployed signed tape.
The bounds refer both to the original startup and to the frozen geometry. -/
structure Layout.DeployedFeasiblePost (task : Layout) (A : StartupArena) (dir : Packing.Directory.Layout)
    (ctl reserve axes groups cap w query guesses gates indices r wp wd digits outside publicCost localCost reader teams parameters scalars : ℕ) : Prop where
  addresses : task.FinishAddresses A ctl reserve axes groups cap w w query guesses gates
  windows : task.FinishWindows r w wp wd digits outside publicCost localCost reader
  teamCount : task.cube.teams=teams
  dimension : task.dim=parameters+scalars
  parametersAt : task.p.parameters=parameters
  scalarsAt : task.p.report.gadgets=scalars
  positive : 0<task.cube.h*task.cube.b
  alphabet : 0<task.cube.header.d
  directories : ∀ pp lp, (dir.directory pp lp).length+task.cube.header.d.choose 2 ≤ task.cube.maxRows
  readerCopied : (6+3*gates+query)*w≤A.copied
  readerIndices : indices≤A.count
  frameRoom : A.frame+30<2^w

namespace Layout.DeployedFeasiblePost

variable {task : Layout} {A : StartupArena} {D : Packing.Directory.Layout}
    {ctl reserve axes groups cap w query guesses gates indices r wp wd digits outside publicCost localCost reader teams parameters scalars : ℕ}
    (fit : task.DeployedFeasiblePost A D ctl reserve axes groups cap w query guesses gates indices r wp wd digits
      outside publicCost localCost reader teams parameters scalars)

include fit in
/-- The true scanner uses this task's two scratch banks, the cube sentinel
and one full physical word for each submitted counter. -/
theorem report (frame : ℕ) :
    let L := reportLayout task.before task.after frame ctl task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop
    L.zeroAddr=task.cube.stop ∧ L.countWidth=w ∧ L.parameters=task.p.parameters ∧ L.gadgets=task.p.report.gadgets :=
  ⟨rfl,fit.addresses.reportWidth,rfl,rfl⟩

include fit in
/-- Reading ordinary operand zero of the deployed packet bank yields the
untruncated frame address of the retained startup. -/
theorem headOfOperands {bits off : ℕ} (u : Fin A.teams) (packet : ReferencePacket w bits)
    (ordinary bank : Arg → Word w) (issued : bank=(A.operands u off packet).bank ordinary) :
    (bank 0).val=A.frame := by
  rw [issued]
  change A.frame % (2^w)=A.frame
  exact Nat.mod_eq_of_lt ((Nat.le_add_right A.frame 30).trans_lt fit.frameRoom)

end Layout.DeployedFeasiblePost
end RoutingISA.SignedTaskArena

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP VPVNP.BurstRAM
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots GeometryAdvice _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

open PackedHistoryCircuit PackedHistoryCircuit.TerminalCells CellPacketGeometry Packing.RoutingOutputs VPVNP.VerifierNetwork

/-- One physical chart and geometry receipt supply all scalar, directory and
startup bounds needed by the issued post, uniformly over the later returned
preparations, routing selectors and report words. -/
theorem JointSchedule.eventually_deployed_feasible_post (φ : K →+* F) (q : ℕ)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k headerFactor U degree lg : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let W := b.physical.word n
      let link := b.physical.link n
      let lit := literal s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let entries := (epochCopies S)^T*V
      let reserve := SeedPlan.profileReserve r n
      let symbols := alphabet s.α n
      let X := (R+1)*exterior ((s.τ:ℝ)/5) r n
      let cap := declarationCap cube.pred symbols (blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1)))
        cube.b cube.h cube.width
      let lim := f (adviceScale b.σ b.ρ n)
      Nonempty (SeedPlan S n r (start-1) T (width n s.α) headerFactor Q) →
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r W W W (lim+6)), reader.charge≤c*(lim+1)^k →
        let par := pairedTableParameters (l+1) size
        let scalars := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
        let len := PositiveFields.width reserve cube.pred symbols cap (R+1) (par+scalars) W
        let initial : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
        let query := Fintype.card (Board.Physical par (lim+6) W (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
        let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
        ∀ (desc field live p d depth chunks : ℕ),
          let ceiling := geometryGateCeiling U degree r n
          let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
          let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
          let cables := (boundary S start T).edges+4*((R+1)*V)
          let ordinary := signedGridOutputCount cables cells entries live 37 (Total p d)
          let outputs := ordinary+(2^depth+2^depth)
          let dest := Allocation.dest (initial.next+7*dir.candidates) reserve ceiling outputs field
          let ctl := controlsBase dest cables cells entries live
          let startWords := Retained.packetBase dest cables cells entries live 37
          let dirs := GeometryDirectories.published startWords p d (cells+1) chunks ctl (Total p d) depth
          let task := b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling outputs field dirs
          ∀ {Input History Port : Type} [Fintype Input] [Fintype History] [Fintype Port] {active : ℕ}
            (hist : Frame (Input ⊕ History) (Port ⊕ Unit)) (order : History ≃ Fin active) (fit : active ≤ reserve)
            (emit : Frame ((Input ⊕ Fin reserve) ⊕ Port) (Fin outputs × Fin field)) (x : Input → Bool),
            1 ≤ field → NativeGeometryReceipt U degree n r W (R+1) V entries hist order fit emit x →
            task.DeployedFeasiblePost initial dir ctl reserve cube.pred symbols cap W query guesses reader.gates
              ((par+2)*(lim+6)) r p d (Nat.clog 2 (r*(2*l+1)+1)) (exterior ((s.τ:ℝ)/5) r n)
              ⌈RoutingISA.Evaluator.publicWork (cube.pred+1) s.α r n (R+1)⌉₊
              ⌈RoutingISA.Evaluator.localWork (cube.pred+1) lg s.α ((s.τ:ℝ)/5) r n (R+1)⌉₊
              reader.charge (R+1) par scalars := by
  filter_upwards [b.eventually_frozen_signed_post_windows cube φ q f hf c k headerFactor U degree lg,
    b.physical.eventually_nativePackets (G:=G) (aux:=φ ∘ cube.table) (q:=q) f hf c k 1,
    eventually_ge_atTop 1] with n selected packets hn
  intro l index r R W link lit start V T entries reserve symbols X cap lim seed size ord common chart _ _
    reader charged par scalars len initial query guesses desc field live p d depth chunks ceiling dir
    cells cables ordinary outputs dest ctl startWords dirs task Input History Port _ _ _ active
    hist order fit emit x fieldPos receipt
  obtain ⟨addr,windows⟩ := selected l index seed chart reader charged desc field live p d depth chunks
    hist order fit emit x fieldPos receipt
  have counted : reader.packetBitCount=W*(6+3*reader.gates+query+81)+(par+2)*(lim+6) := rfl
  let sample := reader.nativePacket 0 0 0 0 0 (fun _ => 0)
  have budget := packets chart reader charged 0 0 0 0 0 (fun _ => 0)
  change 1*(sample.bits.length+_+_+1+_) < r at budget
  let dummy : ReaderPlacement W := ⟨0,0,0,0,0,0,0,0,fun _ => 0⟩
  have bitCount : sample.bits.length=reader.packetBitCount := reader.packetAt_length dummy
  have copied : reader.packetBitCount≤r := by omega
  have litPos : 1 ≤ lit := Nat.le_floor (by
    simpa using Real.one_le_rpow (by exact_mod_cast hn : 1≤(n:ℝ))
      (show 0 ≤ 1-(s.α:ℝ)/3 by linarith [s.alpha_small]))
  have readPins : (par+2)*(lim+6) ≤ initial.count := by
    change _ ≤ r*lit
    exact ((Nat.le_add_left _ _).trans (counted ▸ copied)).trans (Nat.le_mul_of_pos_right _ litPos)
  have readEntries : (6+3*reader.gates+query)*W ≤ initial.copied := by
    change _ ≤ reader.packetBitCount
    rw [counted,Nat.mul_comm (6+3*reader.gates+query)]
    exact (Nat.mul_le_mul_left W (Nat.le_add_right _ 81)).trans (Nat.le_add_right _ _)
  have groupPos : 0 < alphabet s.α n := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hn : 0<(n:ℝ)) _)
  refine ⟨addr,windows,rfl,rfl,rfl,rfl,cube.block_pos,groupPos,?_,readEntries,readPins,?_⟩
  · intro pp lp
    change (dir.directory pp lp).length+symbols.choose 2 ≤ dir.candidates+symbols.choose 2
    exact Nat.add_le_add_right (dir.directory_length_le pp lp) _
  · exact (task.reader_room initial addr.position readPins readEntries addr.endFit).1

end Diagonal

end BorderVNP
end Computability
end OAI

end
