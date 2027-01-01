module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0592B
public import OAI.Computability.BorderVNP.PlaneProof.S0553
public import OAI.Computability.BorderVNP.PlaneProof.S0544B
public import OAI.Computability.BorderVNP.PlaneProof.S0589
public import OAI.Computability.BorderVNP.PlaneProof.S0533B
public import OAI.Computability.BorderVNP.PlaneProof.S0476
public import OAI.Computability.BorderVNP.PlaneProof.S0545
public import OAI.Computability.BorderVNP.PlaneProof.S0481B
public import OAI.Computability.BorderVNP.PlaneProof.S0486B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalOwnedPrefixAssembly

/-! # Preserving the owned header through the selected report and sparse calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.SignedTaskArena RoutingISA.Evaluator FiniteEvaluator NativeAssignments
open scoped BigOperators Classical

open CompactMachine CellMacro.Generator

variable {D w : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) {gen : Fragment IO} {n : ℕ} (S : PositiveTeam sa.id gen n w) (pr : S.Prefix) (control fieldWidth bodyCap : ℕ)
set_option quotPrecheck false
set_option autoImplicit false
local notation "pub" => S.pub
local notation "mac" => install gen n S.routines
local notation "visited" => prefixVisits S pr
local notation "reportL" => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local notation "nteams" => sa.cube.teams
variable {cell : N.Site → Fin sa.cube.cells}
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (team : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (rc : ReceivedRows (fun _ : Fin sa.cube.teams => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (t : Fin sa.cube.teams)

local notation "cursor" => sa.after.reportCursor
local notation "data" => pathBanks a sa.cube.header.packetBase sa.cube.singleBank
local notation "X" => gadgetLookup sa pub (Fin.val ∘ team) t.val D data

variable {reserve axes groups cap width : ℕ} (A : StartupArena)
    (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
local notation "raw" => rawAddress A reserve axes groups cap


set_option synthInstance.maxSize 4000
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

open SignedPrep

/-- Starting at the actual owned cube and header, execute the selected
control, report and sparse argument programs. Their protected-memory bounds
supply the header at the return where the signed tally consumes it. -/
noncomputable def PrefixFinishRun.ofOwnedCut
    (src : ∀ u : Fin nteams, ReportAssignments (rc.cells u)) {description : ℕ}
    (cut : ReportArgumentCut (visited).reports (src t) cursor description)
    (offsets ctl live ports bundles bits₀ : ℕ)
    (owner : Fin bundles → Fin sa.cube.cells) (headers : Fin bundles → Packing.BottomReports.BundleHeader)
    (axis : Fin (sa.cube.n+1))
    (alloc : ReportAllocation sa.before sa.after (sa.cube.cellWriter (pub 0).val ctl axis)
      reportL (rc.cells t) cursor)
    (sameFrame : (pub 0).val=A.frame)
    (header : HeaderSeed sa p pub raw t.val (visited).owned.val.2.2)
    (deck : CubePacket.WordPrepared X sa.id pub (visited).owned.val.2.2)
    (openFields : OpenSuffix.Ready (sa.openInputs t.val (pub 0).val offsets ctl live ports bundles bits₀ owner headers) (pub 0).val (readings (visited).owned.val.2.2) w ∧
      OpenSuffix.Placement (sa.openInputs t.val (pub 0).val offsets ctl live ports bundles bits₀ owner headers) sa.cube sa.before (pub 0).val (readings (visited).owned.val.2.2))
    (markBounds : ∀ c∈rc.cells t, ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ)
    (addresses : sa.FinishAddresses A ctl reserve axes groups cap width w query guesses gates)
    (report : let bank := readings (visited).reports.val.2.2
      (FragmentRows.Layout.fromFrame (pub 0).val bank).Fits w bank ∧ bank ((pub 0).val+92)=ctl ∧
      (∀ i : Fin 37, bank (ctl+i.val)=sa.controls i.val) ∧
      (FragmentRows.Layout.fromFrame (pub 0).val bank).host.count=sa.cube.cables ∧
      bank ((pub 0).val+9) ≤ sa.cube.maxRows ∧ bank ((pub 0).val+11)=sa.cube.cells)
    {Orig : Type} (placed : ℕ → CellPacket.Placed Orig) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac (visited).reports.val.2.1
      (visited).reports.val.2.2).symm (visited).arguments
      ∃ input : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2, ScheduleClock.ProducedRoster sa
        (sa.controlRows t.val (pub 0).val offsets ctl live ports) (readings parts.1.val.2.2) placed geom extra input)
    (codes : ∀ e,sa.id e=(id e).val) :
    PrefixFinishRun sa S pr control fieldWidth bodyCap id team a rc t
      (fun u => (reportAssignmentEquiv (rc.cells u)).symm (src u)) A p := by
  have placement : sa.SparsePlacement (pub 0).val ctl := sameFrame.symm ▸ addresses.place
  let input := production.choose
  have issued := production.choose_spec
  have kept := ScheduleClock.keptToCalls_on_visits owner headers A visited axis openFields.2 openFields.1
    cut.seed alloc placement report.1 report.2.1 report.2.2.1 report.2.2.2.1 report.2.2.2.2.1
    report.2.2.2.2.2 addresses.endFit addresses.position addresses.controlAbove addresses.geometryAbove
    placed geom extra input issued
  rw [SignedPrep.visitsEquiv_outState] at kept
  have copied := kept.headerSeed p sameFrame addresses.headerSize header
  exact ofReportCut sa S pr control fieldWidth bodyCap id team a rc t A p src cut ctl axis alloc sameFrame
    copied deck _ openFields markBounds offsets ctl live ports query guesses gates addresses report
    placed geom extra ⟨input,issued⟩ codes

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalIssuedExtras

/-! # The issued supplemental array is unchanged by the native report assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open DiagonalTallyCellReports DiagonalTallyAllocation
open scoped Classical

/-- A physical source and its selected report assignment have the same
supplemental bindings at every global address, including unowned cells.
Each owned key uses the unique compact index given by the true allocation. -/
theorem SameReportCells.seedExtras_eq {l k : ReportLayout} {cs : List (ReportCell l)} {ds : List (ReportCell k)}
    (same : SameReportCells cs ds) {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {q : ReportCursor}
    (allocated : ReportAllocation pre post banks l cs q) :
    seedExtras cs q=seedExtras ds q := by
  classical
  have saved := same.source_allocation allocated
  obtain ⟨layout,clear⟩ := same
  subst k
  let proposed : ReportAssignments cs := ⟨ds,clear.symm⟩
  let ix (i : Fin cs.length) : Fin ds.length := Fin.cast proposed.length.symm i
  have num (i : Fin cs.length) : ds[ix i].number=cs[i].number := by
    have raw := congrArg ReportCell.number (proposed.row_eq i)
    exact raw
  funext c
  by_cases h : ∃ i : Fin cs.length, cs[i].number=c
  · obtain ⟨i,hi⟩ := h
    rw [←hi,allocated.seedExtras_owned i,←num i,saved.seedExtras_owned (ix i)]
    change _ = bindingRows ds[ix i].bundles (ds[ix i].localStart ((proposed.val.take i.val).foldl (fun cur r => r.after cur) q))
    rw [proposed.take_cursor i.val q]
    exact (assigned_bindingRows proposed i _).symm
  · have missing : ¬∃ j : Fin ds.length, ds[j].number=c := by
      rintro ⟨j,hit⟩
      let i := Fin.cast proposed.length j
      exact h ⟨i,(num i).symm.trans hit⟩
    simp only [seedExtras,dite_eq_right h,dite_eq_right missing]

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSeedExtrasSparseSeen

/-! # The sparse argument with the actual selected report's supplemental rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open Crossing Packing Packing.Inherited Packing.BottomReports Packing.CellAddresses
open RoutingISA RoutingISA.CompactMachine CellMacro.Generator CellSparse DiagonalTallyCellReports DiagonalTallyAllocation

variable {T C D ns ne np : ℕ} {P J Origin : Type} [Fintype P] {bits : P → ℕ} {layouts : Fin T → ReportLayout}
    (R : ReceivedRows layouts C) (N : Network D P bits) (cell : N.Site → Fin C)
    (sites : N.Site ↪ Fin ns) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (owners : Fin ns → ℕ) (state : Site.Programs N) (bundle : J → Bundle) (body : J → List Factor)
    (bank : J → ℕ → Bool) (origins : Fin C → List J)
    (u : Fin T) (i : Fin (R.cells u).length)
local notation3 (prettyPrint := false) "num" => R.order ⟨u,i⟩
local notation3 (prettyPrint := false) "cellKey" => fun v => (cell v).val
local notation3 (prettyPrint := false) "program" => fun v => (state v).program
local notation3 (prettyPrint := false) "base" => FinalCell.countBase N cellKey program (num).val
local notation3 (prettyPrint := false) "counts" => (layouts u).gadgets*(layouts u).countWidth

/-- At the sparse task's true global cell number, append the actual source's
binding rows to the genuine sorted original directory. Every private-use ties
to the appropriate lane after the supplied inputs and count digits. -/
theorem sparse_seen {a : SignedTaskArena.Layout} {banks : CellBanks.Layout} {q : ReportCursor}
    (alloc : ReportAllocation a.before a.after banks (layouts u) (R.cells u) q)
    (template : ((R.cells u).get i).bundles=(origins num).map fun j =>
      physicalBundle (bundle j).header (body j) (bundle j).factors (bank j))
    (stride : ∀ j∈origins num, (bundle j).header.stride=bottomStride (bundle j).header.orig (bundle j).header.cap)
    (extent : ((R.cells u).get i).privateWires+((R.cells u).get i).supplied=base)
    (placed : CellPacket.Placed Origin) (field : SparseExterior.Field)
    (shape : placed.directory=FinalCell.directory owners N cellKey sites edges ports program (num).val
      (countFields base (layouts u).gadgets (layouts u).countWidth) ∧
      placed.privateWires=FinalCell.privateBits N cellKey program (num).val) :
    SparseExterior.logicalCell placed (seedExtras (R.cells u) q (num).val) field =
      FinalCell.withWiring (FinalCell.cellInput N cellKey sites edges ports owners program (num).val
        (layouts u).gadgets (layouts u).countWidth field.values) (supplements (base+counts) ((origins num).map bundle)) := by
  let row := (R.cells u).get i
  let cursor := ((R.cells u).take i.val).foldl (fun z x => x.after z) q
  have extra : seedExtras (R.cells u) q (num).val=supplements (base+counts) ((origins num).map bundle) := by
    have address : seedExtras (R.cells u) q (num).val=seedExtras (R.cells u) q row.number :=
      congrArg (seedExtras (R.cells u) q) (R.number u i).symm
    have actual := alloc.seedExtras_owned i
    change seedExtras (R.cells u) q row.number=bindingRows row.bundles (row.localStart cursor) at actual
    have calculate := bindingRows_physical (origins num) bundle body bank (row.localStart cursor) stride
    have start : (row.localStart cursor).privateUse=base+counts := congrArg (·+counts) extent
    exact (address.trans actual).trans ((congrArg (fun bs => bindingRows bs (row.localStart cursor)) template).trans
      (calculate.trans (congrArg (fun z => supplements z ((origins num).map bundle)) start)))
  change CellInput.mk (appendRows placed.directory _) placed.privateWires _=_
  rw [shape.1,shape.2,extra]
  rfl

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedPreparedPlacements

/-! # The signed placement table before the actual typed-task builder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open CellSparse CellSparse.Packet CellSparse.Packet.Source SiteWords CellPacket CellPacket.Supplement
open FragmentRows SignedTaskArena DiagonalTallyCellReports DiagonalTallyAllocation

variable {w n p d H description frame ctl offsets : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout}
    {O E : Type} (G : SiteWords.Directory (Fin n) O (a.cube.cells+1)) (ptr : O → E)
    (base : ℕ → ℕ) (slot : O → ℕ) (fs : O → List Factor) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
set_option quotPrecheck false
local notation "top" => descriptorBank (ctl+37) p
local notation "pubRoom" => a.cube.cells+1+G.words.length+(a.cube.cells+1)≤2^p
local notation "descRoom" => a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length+(a.cube.cells+1)≤2^d

/-- Use the runtime receiving-bank words and exactly the same scratch and burst
pointers as the native task builder. Every geometric source address comes from
the literal start marker returned by the public emitter. -/
noncomputable def signedPlaces (hf : pubRoom) (hs : descRoom) : Fin (a.cube.cells+1) → Placed O :=
  atRanges (dest:=ctl+37) (H:=H) G ptr hf hs base slot fs
    (fun c => raw (l.banks+2*c.val+1)) (fun c => l.scratch+l.scratchStride*c.val)
    (fun c => l.bursts+l.burstStride*c.val) (fun c => denseReportBits l.toLayout raw c.val)

variable {pub : Arg → Word w} {m : Memory w} {s : RoutingISA.Bank w} {mac : TeamOpcode.Macros w 8}
    {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {q : ReportCursor}

/-- A single returning public packet fixes the task metadata for every real
cell and its spare. The rank, original dense extent, descriptor address,
public count words, and literal post-report RAM are all for the same cell. -/
theorem Published.signed_prepared_placements {args : E → ℕ} (out : Published G p d (ctl+37) H ptr args base)
    (addresses : ∀ i, args (ptr i)=slot i) (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q description) (r : Returns prepareCellReports pub mac s m)
    {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells} (e : SparseEmission a f r.val.2.2 fit cells)
    (place : a.SparsePlacement frame ctl) (gp : SparseGeometry a f offsets ctl)
    (fromControls : ∀ z, ctl+37≤z → z<a.cube.header.header → readings m z=base z)
    (physical : banks.bankStart=a.cube.cellBank) (frameEq : rl.frame=frame)
    (sorted : l.sorted=top) (padded : l.padded=2^d)
    (stops : l.stops=a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length)
    (tableRoom : top+2*(2^d)≤a.cube.header.header)
    (ranks : ∀ i : Fin (2^d), base (top+(2^d+i.val))<2^d) :
    ∃ hf : pubRoom, ∃ hs : descRoom,
    let src := readings e.output
    let places := signedPlaces (ctl:=ctl) (H:=H) G ptr base slot fs l src hf hs
    TypedBatch.SourceShape places G ∧
    ∀ c : Fin a.cube.cells, let row := places c.castSucc
      let geom := row.publicBase+((prefixParts row).flatMap Part.publicBuffer).length
      let stop := top+base (top+(2^d+(Markers.stop hs c.castSucc).val))
      src (l.sorted+l.padded+(l.stops+c.val))-src (l.sorted+l.padded+c.val)-1=3*(row.parts.length+3) ∧
        src (l.offsets+2*l.cables+c.val)+src (l.tails+c.val)=row.external.length ∧
        l.sorted+src (l.sorted+l.padded+c.val)+1=row.descriptorBase ∧
        CellMemory row geom stop (readings r.val.2.2) ∧
        (ctl+37≤row.descriptorBase ∧ stop≤a.cube.header.header) ∧
        (ctl+37≤row.publicBase ∧ geom≤a.cube.header.header) ∧
        (ctl+37≤geom ∧ geom+(fieldList record row.rows++fieldList vector row.reports).length≤a.cube.header.header) := by
  let src := readings e.output
  let ext := fun c : Fin (a.cube.cells+1) => src (l.banks+2*c.val+1)
  let scratch := fun c : Fin (a.cube.cells+1) => l.scratch+l.scratchStride*c.val
  let burst := fun c : Fin (a.cube.cells+1) => l.bursts+l.burstStride*c.val
  let bytes := fun c : Fin (a.cube.cells+1) => denseReportBits l.toLayout src c.val
  obtain ⟨hf,hs,shape,original⟩ := out.places G ptr base slot fs ext scratch burst bytes addresses
  refine ⟨hf,hs,shape,?_⟩
  intro c row geom stop
  have loBank : ctl+37≤top := Nat.le_add_right ..
  have rankKept (i : Fin (2^d)) : src (top+(2^d+i.val))=base (top+(2^d+i.val)) :=
    signed_geometry_on_fragment alloc seed r e place gp base fromControls physical frameEq _ (by omega) (by have := i.isLt; omega)
  have spans := (atRanges_produced_memory (dest:=ctl+37) (hdr:=H) G ptr hf hs base slot fs ext scratch burst bytes
    l src sorted padded stops rankKept original).1 c.castSucc
  have marker : l.sorted+src (l.sorted+l.padded+c.val)+1=row.descriptorBase := by
    have load := rankKept (Markers.start hs c.castSucc)
    change l.sorted+src (l.sorted+l.padded+c.val)+1=top+base (top+(2^d+c.val))+1
    rw [sorted,padded,Nat.add_assoc top (2^d) c.val]
    exact congrArg (fun v => top+v+1) load
  have lower₁ : ctl+37≤row.descriptorBase := by
    change ctl+37≤top+base (top+(2^d+c.val))+1
    omega
  have upper₁ : stop≤a.cube.header.header := by
    have hi := ranks (Markers.stop hs c.castSucc)
    dsimp only [stop]
    omega
  have lower₂ : ctl+37≤row.publicBase := by
    change ctl+37≤(ctl+37)+base ((ctl+37)+(2^p+c.val))+1
    omega
  obtain ⟨_,_,_,ending,_⟩ := out.ordinary_region place.beforeControl c
  have total : row.publicBase+(row.parts.flatMap Part.publicBuffer).length≤top := ending
  have countWord : geom+(fieldList record row.rows++fieldList vector row.reports).length≤top := by
    change row.publicBase+((prefixParts row).flatMap Part.publicBuffer).length+_ ≤ _
    have parts : row.parts = prefixParts row ++ [.publicWords (fieldList record row.rows++fieldList vector row.reports)] := by
      simp [Placed.parts,plan,prefixParts]
    simpa only [parts,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,Part.publicBuffer,
      List.length_append,Nat.add_assoc] using total
  have lower₃ : ctl+37≤geom := lower₂.trans (Nat.le_add_right ..)
  have upper₃ : geom+(fieldList record row.rows++fieldList vector row.reports).length≤a.cube.header.header := by omega
  have wordHi : geom≤a.cube.header.header := by omega
  have startImage := (original c.castSucc).at_checkpoint (lo:=ctl+37) (hi:=a.cube.header.header)
    ⟨lower₁,upper₁⟩ ⟨lower₂,wordHi⟩ ⟨lower₃,upper₃⟩ fromControls
  have safe : rl.frame+35<ctl+37 := by rw [frameEq]; have := place.beforeControl; omega
  have keep := startImage.report_return alloc seed r (lo:=ctl+37) (hi:=a.cube.header.header)
    ⟨safe,physical ▸ a.open_table_order.1⟩ ⟨lower₁,upper₁⟩ ⟨lower₂,wordHi⟩ ⟨lower₃,upper₃⟩
  exact ⟨spans,(denseReportBits_length l.toLayout _ _).symm,marker,keep,⟨lower₁,upper₁⟩,⟨lower₂,wordHi⟩,lower₃,upper₃⟩

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end
