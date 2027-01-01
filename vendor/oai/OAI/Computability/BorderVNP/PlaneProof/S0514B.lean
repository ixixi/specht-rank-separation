module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0509B
public import OAI.Computability.BorderVNP.PlaneProof.S0498B
public import OAI.Computability.BorderVNP.PlaneProof.S0462B
public import OAI.Computability.BorderVNP.PlaneProof.S0506
public import OAI.Computability.BorderVNP.PlaneProof.S0507B
public import OAI.Computability.BorderVNP.PlaneProof.S0510
public import OAI.Computability.BorderVNP.PlaneProof.S0458B
public import OAI.Computability.BorderVNP.PlaneProof.S0502
public import OAI.Computability.BorderVNP.PlaneProof.S0456

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeRouteExteriorTables

/-! # Equality of the actual ordered tables and physical wire layouts across exteriors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical Packing.Directory RoutingISA

/-- Equality of the native routing columns only requires equal receivers at cells present in the compact data list. -/
theorem combinedRow_congr {R a q : ℕ} {xs ys : List Row} {left right : ℕ → Fin (R+1)}
    (blocks K h : ℕ) (D : LengthDeclaration a q) {g g' : Fin q → Fin (R+1)}
    (data : xs=ys) (hosts : ∀ i : Fin xs.length, left xs[i.val].cell=right xs[i.val].cell) (groups : g=g') :
    combinedRow xs left blocks K h D g = combinedRow ys right blocks K h D g' := by
  subst ys
  subst g'
  funext k
  unfold combinedRow
  split
  · rename_i hk
    cases e : (ordinal xs.length q).symm ⟨k,hk⟩ with
    | inl i => simp only [Sum.elim_inl,dataRow,hosts i]
    | inr p => rfl
  · rfl

end Cube.RouteRecords

namespace Routing.WireLayout

/-- Header and width uniquely determine the full typed four-region wire layout. -/
theorem eq_of_fields {N r link : ℕ} (L M : WireLayout N r link) (head : L.header=M.header) (wid : L.width=M.width) :
    L=M := by
  cases L
  cases M
  cases head
  cases wid
  rfl

end Routing.WireLayout

namespace TeamContraction

open VPVNP BurstRAM Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube BorderVNP.Cube.Physical Packing.Directory

/-- The computed table on each exterior, at exactly the frame and count read by the native route. -/
def exteriorTable (a : CubeArena.Layout) (frame : ℕ) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) :=
  a.table frame ((D.directory pp lp).length+a.header.d.choose 2)

/-- The common four columns, indexed by their genuine populated ordinal. -/
noncomputable def exteriorRows {R : ℕ} (a : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration a.n a.header.d) (group : Fin a.header.d → Fin (R+1)) :=
  RouteRecords.combinedRow (D.directory pp lp) owner a.header.blocks a.K a.h decl group

/-- If the same network and source placements produced the native owners, the entire routing table and
typed wire allocation agree across the two exterior inputs. Slots outside the populated data list may
have arbitrary values in either placement memory. -/
theorem exterior_tables_of_placement {R r link : ℕ} {T : Type*} (ref : T)
    (a : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : T → ℕ → ℕ × ℕ) (frame : ℕ)
    {I : Type*} [Fintype I] (cell : I → Fin a.cells) (id : I ↪ ℕ) (width : I → ℕ)
    (place : ∀ t, BankPlacement D (pp t) (lp t) I cell id width) (keys : ∀ t k, (place t).key k=(place ref).key k)
    (bound : D.DestinationBounds) (owner : T → ℕ → Fin (R+1)) (decl : LengthDeclaration a.n a.header.d)
    (group : T → Fin a.header.d → Fin (R+1))
    (owners : ∀ t, group t=group ref ∧ ∀ c < a.cells, owner t c=owner ref c)
    (L : T → WireLayout (R+1) r link) (header : ℕ) (teams : R+1=a.teams)
    (calibrated : ∀ t, (L t).header=header ∧ (L t).width=tableWidth (exteriorTable a frame D (pp t) (lp t))
      (exteriorRows a D (pp t) (lp t) (owner t) decl (group t)) teams) :
    ∀ t, D.directory (pp t) (lp t)=D.directory (pp ref) (lp ref) ∧
      exteriorTable a frame D (pp t) (lp t)=exteriorTable a frame D (pp ref) (lp ref) ∧
      exteriorRows a D (pp t) (lp t) (owner t) decl (group t) =
        exteriorRows a D (pp ref) (lp ref) (owner ref) decl (group ref) ∧ (L t).width=(L ref).width ∧ L t=L ref := by
  intro t
  have data := (place t).directory_eq (place ref) (keys t) bound
  have tab : exteriorTable a frame D (pp t) (lp t) = exteriorTable a frame D (pp ref) (lp ref) := by
    simp only [exteriorTable,data]
  have row : exteriorRows a D (pp t) (lp t) (owner t) decl (group t) =
      exteriorRows a D (pp ref) (lp ref) (owner ref) decl (group ref) :=
    RouteRecords.combinedRow_congr _ _ _ _ data (fun i => (owners t).2 _ (BankPlacement.populated_cell_lt (place t) bound i)) (owners t).1
  have sameWidth : (L t).width=(L ref).width := by
    rw [(calibrated t).2,(calibrated ref).2,row]
    exact congrArg (fun count : ℕ => tableWidth (a.table frame (count+a.header.d.choose 2))
      (exteriorRows a D (pp ref) (lp ref) (owner ref) decl (group ref)) teams) (congrArg List.length data)
  exact ⟨data,tab,row,sameWidth,WireLayout.eq_of_fields _ _ ((calibrated t).1.trans (calibrated ref).1.symm) sameWidth⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallySignedHeaderReplay

/-! # Retaining the parsed subtotal array through real cell argument preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Cube
open DiagonalTallyCellReports DiagonalTallyAllocation FiniteEvaluator CellPacket.Supplement.Batch

variable {w reserve axes groups cap width : ℕ} (l : Layout) (A : StartupArena)
variable (p : PositiveFields reserve axes groups cap l.cube.teams l.dim width)
variable (pub : Arg → Word w) (team : ℕ) (frame : (pub 0).val=A.frame)
variable (size : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width)
local notation "raw" => rawAddress A reserve axes groups cap
local notation "seed" => HeaderSeed l p pub raw team

include frame size

/-- The four physical open stages retain the parsed tally from the output of the
owned vertex scan. Their only earlier write is the count of the compact cell list. -/
theorem HeaderSeed.afterControls (H : OpenSuffix.Inputs) {mac : TeamOpcode.Macros w 8} {r m es t mt}
    (old : seed m) (ready : OpenSuffix.Ready H (pub 0).val (readings m) w)
    (run : Runs pub mac OpenSuffix.code r m es t mt)
    (host : let h := HostScatter.Layout.fromFrame (pub 0).val (readings m)
      ∀ i < h.count,∀ side,h.Owned (readings m) i side → A.next ≤ h.dest (readings m) i side)
    (tables : OpenSuffix.AfterDeck H A.next) : seed mt := by
  apply old.transfer
  intro x hx
  obtain ⟨lower,_,next⟩ := rawAddress_room l A size
  rw [frame] at hx
  exact ReaderKept.afterControls_word H ready run A.next x ((seedRead_before_pins l A size hx).trans_le next)
    (frame ▸ headerSeedRead_other hx lower (j:=90) (by decide) (by decide)) host tables

/-- Realized dynamic cell reports retain the common subtotal words and boot
addresses while they publish the new sparse descriptor count. -/
theorem HeaderSeed.afterReports {banks : CellBanks.Layout} {layout : ReportLayout} {cs : List (ReportCell layout)}
    {q : ReportCursor} {m mt : Memory w} (old : seed m) (alloc : ReportAllocation l.before l.after banks layout cs q)
    (image : readings mt=applyWrites (readings m) (prepareWrites cs q)) (head : layout.frame=A.frame)
    (placed : A.next ≤ banks.bankStart) : seed mt := by
  apply old.transfer
  intro x hx
  obtain ⟨lower,_,next⟩ := rawAddress_room l A size
  rw [frame] at hx
  exact ReaderKept.afterReports_word alloc image x ((seedRead_before_pins l A size hx).trans_le (next.trans placed))
    (head ▸ headerSeedRead_other hx lower (j:=35) (by decide) (by decide))

/-- The complete executed argument preparation and private calls retain the
signed boot words and the originally transmitted claim. No report address is
inferred from the sparse exterior subsequently passed to the private cell. -/
theorem HeaderSeed.afterArguments {before emitted bucketed tasksAt encoded : Memory w} (old : seed before)
    (frags : FragmentRows.Layout) (b : FragmentBucket.Layout) {tag : Fin b.rows → Fin b.cells}
    {payload : Fin b.rows → Fin 3 → ℕ} {afterEmit afterBucket : Bank w}
    (emit : readings emitted=frags.image (readings before))
    (bucket : FragmentBucket.Result b tag payload (.ofWords afterEmit emitted) (.ofWords afterBucket bucketed))
    (fragments : A.next ≤ frags.control ∧ A.next ≤ frags.quads ∧ A.next ≤ b.pairs ∧ A.next ≤ b.triples ∧ A.next ≤ b.cursors)
    {Site : Type} (rows : CellControlRows.Layout) (packet : ℕ → CellPacket.Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (room : rows.toLayout.Room (readings bucketed) w)
    (taskImage : readings tasksAt=rows.toLayout.published (readings bucketed))
    (span : ∀ c < rows.cells, readings bucketed (rows.sorted+rows.padded+(rows.stops+c))-
      readings bucketed (rows.sorted+rows.padded+c)-1=3*((packet c).parts.length+3))
    (head : rows.frame=A.frame)
    (tasks : A.next ≤ rows.calls ∧ A.next ≤ rows.tasks ∧ A.next ≤ rows.sorted ∧ A.next ≤ rows.merged)
    (ext : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned)
    (exterior : A.next ≤ ext.compact ∧ A.next ≤ ext.tasks ∧ A.next ≤ ext.counts)
    (typed : ℕ → TypedBatch.Task) (ar : rows.toLayout.Arenas (readings bucketed) w typed)
    {mac : TeamOpcode.Macros w 8} :
    let expanded := produced rows (readings bucketed) packet geom extra
    let count := rows.before (readings bucketed) rows.cells
    let patched := written tasksAt (fun i => (expanded i).cell) count
    readings encoded=SparseExterior.written ext owned (readings patched) ext.count →
      ∀ {s es t final}, Runs pub mac callOwnedCells s (TypedBatch.written encoded typed count) es t final →
        seed final := by
  intro expanded count patched compact s es t final calls
  apply old.transfer
  intro x hx
  rw [frame] at hx
  obtain ⟨lower,_,next⟩ := rawAddress_room l A size
  have low := (seedRead_before_pins l A size hx).trans_le next
  have apart := headerSeedRead_other hx lower (j:=90) (by decide) (by decide)
  exact (ReaderKept.afterTypedCalls_word rows.toLayout (readings bucketed) ar calls x (low.trans_le tasks.1)).trans
    ((ReaderKept.afterSparse_word ext owned compact A.next x low exterior).trans
      ((ReaderKept.afterSupplement_word rows bucketed tasksAt packet geom extra room taskImage span A.next x low
        (head ▸ apart) tasks).trans (ReaderKept.afterFragments_word frags b emit bucket A.next x low fragments)))

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalLocalPacketFinish

/-! # A returning team's signed finish from its own received packet and reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks RoutingISA.Evaluator FiniteEvaluator
open TeamContraction TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields TeamContraction.ProcessorSlots
open Evaluator.ScheduleClock
open DiagonalTallyAllocation DiagonalTallyCellReports DiagonalTallyMaterialize DiagonalTallyRAM

variable {w reserve axes groups cap width : ℕ} (l : Layout) (A : StartupArena)
    (p : PositiveFields reserve axes groups cap l.cube.teams l.dim width)
    (pub : Arg → Word w) (owner : Fin l.cube.header.d → ℕ) (team : Fin l.cube.teams) (demand : ℕ)
    (data : Data l.cube.n l.cube.header.d l.cube.header.blocks l.cube.b l.cube.h l.cube.K l.cube.s)
    {banks : CellBanks.Layout} {rf : ReportLayout} (cs : List (ReportCell rf)) (q : ReportCursor)
    (allocation : ReportAllocation l.before l.after banks rf cs q)
    (mac : TeamOpcode.Macros w 8) (state : Bank w) (mem : Memory w)
local notation3 (prettyPrint := false) "X" => gadgetLookup l pub owner team.val demand data
local notation3 (prettyPrint := false) "raw" => rawAddress A reserve axes groups cap
local notation3 (prettyPrint := false) "suffix" => l.after.suffixFrame (cellOperands cs q).length (X).frame.count rf.zeroAddr rf.parameters
local notation3 (prettyPrint := false) "os" => cellOperands cs q++(suffix).packetOperands rf.frame (l.cube.stop+1)
  (fun i => l.id (((X).visits i).entry demand))
local notation3 (prettyPrint := false) "ar" => l.after.arenaFor (os).length raw l.dim l.cube.teams team.val width
local notation3 (prettyPrint := false) "claims" => fun (i : Fin l.cube.teams) (c : Fin l.dim) =>
  (claimWord (w:=w) (ar).frame p.tallyWords i.val c.val).val

include allocation

/-- On every locally accepting finish, the actual cube table and owned report
arrays first write their complete operand list. These operands and the checked
public header produce a local receipt, fixed output location and measured
write cost before the truth of any other team's private checks is known. -/
theorem localPacketFinish
    (bankStart : banks.bankStart=l.cube.cellBank) (bankCount : banks.cells=l.cube.cells)
    (bankStride : banks.stride=l.cube.cellStride) (zeroAddr : rf.zeroAddr=l.cube.stop)
    (frame : rf.frame=(pub 0).val) (parameter : rf.parameters=l.p.parameters)
    (frameAddr : (pub 0).val=A.frame) (gadget : rf.gadgets=l.p.report.gadgets)
    (header : HeaderSeed l p pub raw team.val mem) (packet : CubePacket.WordPrepared X l.id pub mem)
    (report : supplied mem (cellEnd cs q) q.descriptors (cellOperands cs q))
    (prior : (mem (rf.frame+35)).val=(cellOperands cs q).length)
    (vertices : (X).frame.count≤l.p.report.vertices)
    (digits : argumentWidth l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s≤l.p.report.cubeWidth)
    (idCap : ∀ i, l.id (((X).visits i).entry demand)<rf.gadgets)
    (headerWidth : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width)
    (placed : A.next≤l.cube.header.header) {u v k : ℕ} (endFit : l.endAddress w u v k<2^w)
    (teamsFit : l.cube.teams<2^w) (widthFit : width≤w) (wpos : 0<w)
    (z : Returns (finishExpansion signedOccurrences) pub mac state mem) :
    ∃ receipt : FinishInput team claims width pub mac state mem p.tallyWords,
      receipt.post=l.after ∧ receipt.raw=raw ∧ receipt.operands=os ∧
      (∀ k < l.after.start, k≠(pub 0).val+35 → receipt.selected k=mem k) ∧
      traceCost receipt.earlier ≤ selectedOperandsTicks (X).frame.count (X).frame.width ∧
      ∀ pubWords powers units, cs.length*(rf.gadgets+rf.gadgets*rf.countWidth) ≤ pubWords →
        teamWeighted cs ≤ powers → 1 ≤ units →
        (X).frame.count ≤ TeamRowClock.physicalCoefficient l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s * units →
        traceCost z.val.1 ≤ cubeCoefficient l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s (X).frame.width*units +
          64*(pubWords+powers+TeamRowClock.physicalCoefficient l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s*units)+
          512*(l.cube.teams+1)*(l.dim+1)*(w+1) := by
  obtain ⟨frameFit,rawLo,rawHi,room,dimFit,localFit,_⟩ := finishSeedRoom l A headerWidth placed endFit
  rw [←frameAddr] at frameFit rawLo
  have fresh : l.after.fresh<2^w := (Nat.le_add_right l.after.fresh (2*l.after.bound.operands)).trans_lt localFit
  obtain ⟨es,s,mt,prepare,cost,_,source,count,fit,sep,kept⟩ :=
    gadgetOperands l pub owner team.val demand data allocation bankStart bankCount bankStride zeroAddr frame.symm
      mac state mem packet report prior (frame ▸ header.seed.words.1) (by rw [frame,parameter]; exact header.parameters)
      vertices digits (frame ▸ frameFit) fresh idCap (by rw [parameter,gadget]; exact dimFit.le)
  obtain ⟨r,post,base,ops,trace,stored⟩ := localFinishOfReturn team l.after pub mac state s mem mt es os p.tallyWords
    prepare header.seed (frame ▸ kept) frameFit rawLo rawHi room teamsFit widthFit wpos source (frame ▸ count)
    fit (frame ▸ sep) header.subtotal p.tallyWords_length p.tallyWords_width z
  refine ⟨r,post,base,ops,?_,trace ▸ cost,?_⟩
  · simpa only [stored,frame] using kept
  · intro pubWords powers units countFields weighted nonempty visited
    exact r.returned_phase cs q _ ops (fun _ => rfl) (trace ▸ cost) countFields weighted widthFit nonempty visited z

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedLookupRegions

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Address regions of the genuine signed lookup after the owned schedule -/

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator DiagonalTallyPacketEmit BorderVNP.Cube BorderVNP.Cube.Tally
open BorderVNP.Cube.Padding.Banks

variable {w : ℕ} (a : Layout) (pub : Arg → Word w) (owner : Fin a.cube.header.d → ℕ)
    (team demand : ℕ) (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)

/-- Every read of the raw gadget ID computation, including its selected
packet-bank references, lies in one of the three actual signed-arena regions. -/
theorem gadgetLookup_readAt {addr : ℕ} (packet : A.packetBase=a.cube.header.packetBase)
    (read : CubePacket.ReadAt (gadgetLookup a pub owner team demand A) pub addr) :
    (∃ j ∈ CubePacket.frameWords, addr=(pub 0).val+j) ∨
    (a.cube.header.packetBase ≤ addr ∧ addr<a.cube.cellBank) ∨
    (a.cube.stop ≤ addr ∧ addr<CubeConstants.arenaEnd a.cube.stop a.id) := by
  let f := a.lookupFrame ((CubeVisits.teamList A.axis a.cube.header.blocks owner team).length)
  let scan := a.cube.scanner (pub 0).val team A.axis.val a.cube.rowSelectorBits
  have cap := CubeAllocation.team_count a.cube A.axis owner team
  exact CubeAllocation.read_location_numbered a.cube a.id a.id f a.after.ids rfl A packet cap
    (CubeTriple.visits (l:=scan) A owner) (fun i => ⟨((CubeVisits.teamList A.axis a.cube.header.blocks owner team).get i).1,rfl⟩)
    demand pub read

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalPreparedFinish

/-! # The actual selected cube and checked cell arrays construct the signed finish -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.SignedTaskArena FiniteEvaluator
open scoped BigOperators Classical

variable {D B w : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (sa : SignedTaskArena.Layout) (pub : Arg → Word w) (control fieldWidth bodyCap : ℕ)
local notation "layout" => reportLayout sa.before sa.after (Fin.val (pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local notation "params" => sa.p.parameters
local notation "gadgets" => sa.p.report.gadgets
local notation "teams" => sa.cube.teams
local notation "PacketIndex" => Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks
local notation "Position" => TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s

variable (slot : LiveBit N cell ↪ Slot sa.cube.n sa.cube.header.d sa.cube.header.blocks (sa.cube.h*sa.cube.b))
    (tags : N.Tables (Entry (Fin sa.p.parameters) (Fin sa.p.report.gadgets))) (x : Ports bits)
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (words : PowerWords (Fin sa.cube.teams) (Fin sa.p.parameters) (Fin sa.p.report.gadgets) B N tags)
    (label : Cell → Label (sa.cube.n+1) sa.cube.header.d) (team : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (t : Fin sa.cube.teams) (o : Orders tags words label team a t)
    (uses : PowerSlot (Fin sa.cube.teams) (Fin sa.p.parameters) B → UseRead)
    (cells : ∀ c : Cell,CellRead {v : N.Site // cell v=c} sa.p.report.gadgets)
    (packets : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks × Vertex (sa.cube.n+1) → PacketRead)
    (reports : Cell → ReportCell (reportLayout sa.before sa.after (pub 0).val control sa.p.parameters fieldWidth bodyCap sa.cube.stop))

local notation "ordering" => Orders.withNativeVertices tags words label team a t o
local notation "tablePosition" => fun (_ : PacketIndex) => id
local notation "rows" => physicalRow slot tags x tablePosition words label team a
local notation "cs" => teamReports tags words label team a t ordering reports
local notation "cursor" => sa.after.reportCursor
local notation "data" => pathBanks a sa.cube.header.packetBase sa.cube.singleBank
local notation "X" => gadgetLookup sa pub (Fin.val ∘ team) t.val D data

variable {reserve axes groups cap width : ℕ} (A : StartupArena)
    (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
local notation "raw" => rawAddress A reserve axes groups cap

include packets

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
/-- The owned cube scan and cell scanner produce the exact chronological operands
for this physical term. Reading the authentic parsed header then gives the
positive finish receipt on every proposed common subtotal word. -/
theorem preparedFinish {banks : CellBanks.Layout} (mac : TeamOpcode.Macros w 8) (state : Bank w) (mem : Memory w)
    (alloc : ReportAllocation sa.before sa.after banks layout cs cursor)
    (bankStart : banks.bankStart=sa.cube.cellBank) (bankCount : banks.cells=sa.cube.cells)
    (bankStride : banks.stride=sa.cube.cellStride) (frame : (pub 0).val=A.frame)
    (parsed : HeaderSeed sa p pub raw t.val mem)
    (selected : CubePacket.WordPrepared X sa.id pub mem)
    (report : supplied mem (cellEnd cs cursor) (cursor).descriptors (cellOperands cs cursor))
    (count : (mem ((pub 0).val+35)).val=(cellOperands cs cursor).length)
    (codes : ∀ e,sa.id e=(id e).val)
    (vertexCap : (X).frame.count ≤ sa.p.report.vertices)
    (digitsFit : Tally.argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s ≤ sa.p.report.cubeWidth)
    (headerSize : A.header=PositiveFields.width reserve axes groups cap teams sa.dim width)
    (placed : A.next ≤ sa.cube.header.header) {u v k : ℕ} (endFit : sa.endAddress w u v k<2^w)
    (teamFit : teams<2^w) (widthFit : width ≤ w) (wpos : 0<w)
    (useBit : ∀ i,(uses i).bit=words.localUse (pathEdges slot a) (fun _ port => x port.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v=c}) g,(((cells c).observed v).filterMap Prod.snd).count g.val=
      (counters (tags v.val (pathEdges slot a v.val) (fun port => x port.val))).2 g)
    (source : UseOccurrence cs ≃ {i // routedPowerOwner tags words label team a i=t})
    (align : ∀ a', let i := (source a').val
      occurrencePair cs a'=(i.2.1.val,if (uses i).bit then 2^i.2.2.val else 0))
    (fields : ∀ c,(cells c).directory.reportedCounts=countFields ((reports c).privateWires+(reports c).supplied)
      gadgets (layout).countWidth)
    (digits : ∀ c g j,(reports c).counts g j=(cells c).bank
      ((reports c).privateWires+(reports c).supplied+g.val*(layout).countWidth+j.val))
    (bounded : ∀ c,rows t c<2^w) :
    ∃ receipt : FinishInput t rows width pub mac state mem p.tallyWords,
      receipt.post=sa.after ∧ receipt.raw=raw ∧
      receipt.operands=receiptOperands tags tablePosition words label team a t ordering reports sa.after cursor
        (pub 0).val (sa.cube.stop+1) ∧
      (∀ k < sa.after.start, k ≠ (pub 0).val+35 → receipt.selected k = mem k) ∧
      traceCost receipt.earlier ≤ selectedOperandsTicks (X).frame.count (X).frame.width := by
  obtain ⟨frameFit,rawLow,rawHigh,room,dimFit,localFit,_⟩ := finishSeedRoom sa A headerSize placed endFit
  rw [←frame] at frameFit rawLow
  have fresh : sa.after.fresh<2^w := (Nat.le_add_right sa.after.fresh (2*sa.after.bound.operands)).trans_lt localFit
  have actual (j : Fin (ordering).nVertex) :
      sa.id (((X).visits j).entry D)=(pathPacketID tablePosition a ((ordering).vertices j).val).val := by
    rw [codes]
    exact congrArg Fin.val (nativeVisit_id (d':=sa.cube.scanner (pub 0).val t.val (data).axis.val sa.cube.rowSelectorBits)
      sa.cube.header.packetBase sa.cube.singleBank team a label t rfl id j)
  have equalIDs : (fun j => sa.id (((X).visits j).entry D))=
      (fun j : Fin (ordering).nVertex => (pathPacketID tablePosition a ((ordering).vertices j).val).val) := funext actual
  obtain ⟨es,s,mt,prepare,clock,_,suppliedRows,total,cap,sep,kept⟩ :=
    gadgetOperands sa pub (Fin.val ∘ team) t.val D data alloc bankStart bankCount bankStride rfl rfl
      mac state mem selected report count parsed.seed.words.1 parsed.parameters vertexCap digitsFit frameFit fresh
      (fun i => (codes _).symm ▸ (id (((X).visits i).entry D)).isLt) dimFit.le
  erw [equalIDs] at suppliedRows total cap sep
  let receipt := finishReceipt slot tags x tablePosition words label team a t ordering uses cells packets reports p
    sa.after pub mac state s mem mt es cursor raw (sa.cube.stop+1) prepare parsed.seed kept frameFit rawLow rawHigh room
    teamFit widthFit wpos useBit siteID source align fields digits parsed.subtotal bounded suppliedRows total cap sep
  exact ⟨receipt,rfl,rfl,rfl,kept,clock⟩

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end
