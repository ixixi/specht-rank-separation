module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0462B
public import OAI.Computability.BorderVNP.PlaneProof.S0503B
public import OAI.Computability.BorderVNP.PlaneProof.S0503
public import OAI.Computability.BorderVNP.PlaneProof.S0466B
public import OAI.Computability.BorderVNP.PlaneProof.S0472B
public import OAI.Computability.BorderVNP.PlaneProof.S0484B
public import OAI.Computability.BorderVNP.PlaneProof.S0463
public import OAI.Computability.BorderVNP.PlaneProof.S0498
public import OAI.Computability.BorderVNP.PlaneProof.S0502

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPhysicalClaimFinish

/-! # The genuine local finish receipt on an arbitrary returning team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation DiagonalTallyRAM
open DiagonalTallyMaterialize DiagonalResidueRAM

/-- Build the signed native finish receipt without a passing path on any
other team. The rows here are the actual words in the proposed header.
The native guards force this team's raw operands to have valid coordinates
and unwrapped local sums. Its own row comparison then proves that its
decoded header words are exactly those local sums. -/
theorem localFinishOfReturn {w dim teams width raw : ℕ} (team : Fin teams) (post : AfterTasks)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (state start : Bank w) (mem selected : Memory w)
    (events : List (TeamRAM.Event w)) (os : List Operand) (xs : List (List Bool))
    (prepare : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      state mem events start selected)
    (seed : SelectedSeed post pub mem raw dim teams team.val width)
    (keep : ∀ k,k<post.start → k≠(pub 0).val+35 → selected k=mem k)
    (frame : (pub 0).val+101<post.start) (rawLo : (pub 0).val+45 ≤ raw)
    (rawHi : raw+(teams*dim)*width ≤ post.start)
    (room : post.localBase+dim+teams*dim+dim+dim+1+dim*w<2^w)
    (teamsFit : teams<2^w) (widthFit : width ≤ w) (wpos : 0<w)
    (operands : supplied selected post.fresh post.descriptors os)
    (count : (selected ((pub 0).val+35)).val=os.length) (capacity : os.length ≤ post.bound.operands)
    (apart : ∀ k, operandReads post.descriptors os k → outsidePointers (pub 0).val k ∧ k≠(pub 0).val+34)
    (data : DiagonalTallyBits.WordsAt mem raw xs) (length : xs.length=teams*dim) (sizes : ∀ b∈xs,b.length=width)
    (z : Returns (finishExpansion signedOccurrences) pub mac state mem) :
    let a := post.arenaFor os.length raw dim teams team.val width
    let rows := fun (i : Fin teams) (c : Fin dim) => (claimWord (w := w) a.frame xs i.val c.val).val
    ∃ h : FinishInput team rows width pub mac state mem xs,
      h.post=post ∧ h.raw=raw ∧ h.operands=os ∧ h.earlier=events ∧ h.selected=selected := by
  intro a rows
  obtain ⟨u,mu,_,_,_,first,aligned⟩ := Runs.seq_iff.mp (signedFinish_split.mp z.property)
  obtain ⟨_,us,mus⟩ := first.unique_of_deterministic (by decide) prepare
  subst u
  subst mu
  have read (i : ℕ) (hi : i ≤ 101) (hne : i≠35) :
      selected ((pub 0).val+i)=mem ((pub 0).val+i) := keep _ (by omega) (by omega)
  have before : post.start ≤ post.fresh := by rw [post.footprint]; omega
  have low : post.fresh ≤ post.localBase := Nat.le_add_right ..
  have fit : a.Fits w (pub 0).val :=
    post.arena_fits capacity (by omega) (by omega) room team.isLt teamsFit widthFit wpos
  have initial : a.alignedSeed pub selected post.descriptors := by
    refine post.aligned_seed pub selected raw dim teams team.val width os.length capacity ?_ ?_ count ?_ ?_ ?_ ?_ ?_ ?_
    · rw [read 33 (by decide) (by decide)]; exact seed.dimensions.1
    · rw [read 34 (by decide) (by decide)]; exact seed.dimensions.2
    · rw [read 36 (by decide) (by decide)]; exact seed.common.1
    · rw [read 38 (by decide) (by decide)]; exact seed.common.2.1
    · rw [read 39 (by decide) (by decide)]; exact seed.common.2.2.1
    · rw [read 40 (by decide) (by decide)]; exact seed.common.2.2.2
    · rw [read 44 (by decide) (by decide)]; exact seed.words.1
    · rw [read 101 (by decide) (by decide)]; exact seed.words.2
  obtain ⟨coords,sums⟩ := a.guards_of_aligned pub mac start selected os post.descriptors initial fit
    (by omega) (supplied_mono _ (post.arena_lower capacity raw dim teams team.val width) _ _ operands) apart rfl aligned
  have input := seed.alignedInput post pub mem selected raw dim teams team.val width os xs keep frame rawLo rawHi room
    team.isLt teamsFit widthFit wpos operands count capacity apart coords sums data length sizes
  have matching := alignedAllocateAndEvaluate_sound a pub mac start selected os xs post.descriptors input aligned
  have total (c : Fin dim) : a.localRow os c.val=rows team c := by
    exact (word_val w _ (sums c.val c.isLt)).symm.trans (congrArg Fin.val (matching c.val c.isLt))
  exact ⟨⟨post,raw,os,events,start,selected,prepare,input,total,capacity⟩,rfl,rfl,rfl,rfl,rfl⟩

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyGadgetOperands

/-! # The actual signed lookup deck produces the complete native tally operand list -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks DiagonalTallyPacketEmit
open VPVNP.BurstRAM FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports DiagonalTallyRAM

variable {w : ℕ} (a : Layout) (pub : Arg → Word w) (owner : Fin a.cube.header.d → ℕ) (team demand : ℕ)
variable (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)

local notation "lookup" => gadgetLookup a pub owner team demand A

/-- Compose the actual post-private-call raw gadget deck with the verified cell
operand scan. Only the additional cell count, descriptor base and parameter width
are read from the suffix controls. All packet triples, bits and IDs are already
certified by the owned-group receipt. -/
theorem gadgetOperands {banks : CellBanks.Layout} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    (alloc : ReportAllocation a.before a.after banks l cs q)
    (bankStart : banks.bankStart=a.cube.cellBank) (bankCount : banks.cells=a.cube.cells)
    (bankStride : banks.stride=a.cube.cellStride) (zeroAddr : l.zeroAddr=a.cube.stop)
    (frame : (pub 0).val=l.frame) (mac : TeamOpcode.Macros w 8) (s : Bank w) (mem : Memory w)
    (prepared : CubePacket.WordPrepared lookup a.id pub mem)
    (report : DiagonalTallyMaterialize.supplied mem (cellEnd cs q) q.descriptors (cellOperands cs q))
    (count : (mem (l.frame+35)).val=(cellOperands cs q).length)
    (table : (mem (l.frame+44)).val=a.after.descriptors) (params : (mem (l.frame+95)).val=l.parameters)
    (vertices : (lookup).frame.count ≤ a.p.report.vertices)
    (digits : argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s ≤ a.p.report.cubeWidth)
    (frameRoom : l.frame+101<a.after.start) (room : a.after.fresh<2^w)
    (idCap : ∀ i, a.id (((lookup).visits i).entry demand)<l.gadgets)
    (dim : l.parameters+l.gadgets ≤ 2^w) :
    let X := lookup
    let cells := cellOperands cs q
    let suffix := a.after.suffixFrame cells.length X.frame.count l.zeroAddr l.parameters
    let os := cells++suffix.packetOperands l.frame (a.cube.stop+1) (fun i => a.id ((X.visits i).entry demand))
    ∃ es t mt, Runs pub mac (.seq producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands) s mem es t mt ∧
      traceCost es ≤ selectedOperandsTicks X.frame.count X.frame.width ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      DiagonalTallyMaterialize.supplied mt a.after.fresh a.after.descriptors os ∧
      (mt (l.frame+35)).val=os.length ∧ os.length ≤ a.after.bound.operands ∧
      (∀ k,operandReads a.after.descriptors os k → outsidePointers l.frame k ∧ k≠l.frame+34) ∧
      ∀ k,k<a.after.start → k≠l.frame+35 → mt k=mem k := by
  intro X cells suffix os
  have lits := a.literal_bounds
  have lower : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr := by
    rw [bankStart,bankCount,bankStride,zeroAddr,lits.1]
  have oneLo : banks.bankStart ≤ a.cube.stop+1 := by rw [bankStart]; have := lits.1; omega
  have frameFields := prepared.frame
  change X.frame.resident (readings pub) (readings mem) at frameFields
  obtain ⟨ct,_,_,_,_,z,_,_,_⟩ := frameFields
  simp only [readings,frame] at ct z
  have addr : (mem (l.frame+47)).val=X.table := frame ▸ prepared.tableWord
  have dest : (mem (l.frame+71)).val=a.after.ids := frame ▸ prepared.dstWord
  have before (i : Fin X.frame.count) (r : Reference) (hr : r∈recipe (X.visits i).selector (X.visits i).vertex a.cube.b a.cube.s) :
      r.address (X.visits i).base l.zeroAddr (a.cube.stop+1)<a.after.start := by
    rw [zeroAddr]
    exact prepared.below i r hr
  have capacity (i : Fin X.frame.count) : l.parameters+a.id ((X.visits i).entry demand)<2^w :=
    (Nat.add_lt_add_left (idCap i) _).trans_le dim
  let frame' := {(a.after.packetFrame X.frame.count X.frame.triples X.frame.recipes l.zeroAddr (a.cube.stop+1)
    (Fintype.card (Vertex (a.cube.n+1)))) with width:=argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s}
  have correct : frame'=X.frame := by unfold frame'; rw [zeroAddr]; rfl
  have args := alloc.selectedOperands pub mac s mem X.visits a.id demand X.frame.triples X.frame.recipes (a.cube.stop+1)
    X.table frame vertices digits lower (by rw [zeroAddr]; omega) oneLo lits.2 report frameRoom room addr
    prepared.tableFit prepared.deck (zeroAddr ▸ prepared.zero) prepared.one prepared.banks before capacity
  exact args (by change frame'.resident _ _; rw [correct]; exact prepared.frame)
    (by change frame'.Fits _ _ _; rw [correct,←frame]; exact prepared.fits)
    (by change frame'.recipeAt _ _ _ _ _ _; rw [correct]; exact prepared.recipe)
    prepared.triples ⟨count,ct,table,dest,zeroAddr ▸ z,params⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyGadgetHandoff

/-! # Raw gadget IDs on the actual returned route and owned-row history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)} (sa : SignedTaskArena.Layout)
variable {decl : LengthDeclaration sa.cube.n sa.cube.header.d} {group : Fin sa.cube.header.d → Fin (R+1)}
variable {F : TeamRows.Returns (Fin (R+1)) sa.cube w}
variable {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) →
  Fin sa.cube.header.d → Fin (R+1)} {template : Frame} {count : ℕ}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9000 in
/-- From the original transmission and an actual owned return, recover the complete
raw gadget lookup precondition on the original team's output memory. The installed
words are the fixed position IDs chosen for this shortening identity. -/
theorem SharedWriters.returned_gadget_lookup (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) sa.cube.header.blocks sa.cube.K sa.cube.h decl group)
    (handoff : OwnedHandoff f g src sa.cube decl group template sa.id count F)
    {q : NativeAssignments.Routed (b := sa.cube.b) (s := sa.cube.s) owners}
    (receipt : ObservedOwned sa.cube decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (demand : ℕ) :
    let data := bankData q.2 sa.cube.header.packetBase sa.cube.singleBank
    let numbering := Fin.valEmbedding ∘ owners q.1
    let amount := (CubeVisits.teamList data.axis sa.cube.header.blocks numbering u.val).length
    let lookup := SignedTaskArena.gadgetLookup sa (F.pub u) numbering u.val demand data
    LookupPointers (sa.lookupFrame amount) sa.after.ids (readings (F.pub u) 0) (src u) →
    sa.after.packed ≤ 2^w → amount ≤ sa.p.report.vertices →
    Tally.argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s ≤ sa.p.report.cubeWidth →
      CubePacket.WordPrepared lookup sa.id (F.pub u) (F.output u) := by
  intro data numbering amount lookup pointers fit capacity width
  let fr := sa.lookupFrame amount
  obtain ⟨deck,initial,tablePtr,idPtr⟩ := writer.owned_word_boot handoff u fr sa.after.ids rfl rfl rfl rfl pointers
  have read := writer.owned_readback symbols handoff receipt u
  have shape : decl=Assignment.Routed.trueDeclaration sa.cube.b sa.cube.s q.1 := receipt.observed.1.symm
  rw [shape] at read
  have cap := CubeAllocation.team_count sa.cube data.axis numbering u.val
  have primary : (F.pub u 0).val+112 ≤ sa.cube.header.header := handoff.pub u ▸ (handoff.room u).primary
  exact SignedTaskArena.wordPrepared_after_owned sa (F.pub u) numbering u.val demand data
    (F.input u) (F.output u) read deck initial tablePtr idPtr rfl cap capacity width primary fit

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedProfilePublication

/-! # The real signed profile reaches the labelled routing directory on the same pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

variable {D s p depth k b w d g : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (N : Network D P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c, (F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^b)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d)
    (other : Arg → Word w) (old : Fin 81 → Word w) (origin gap extent : ℕ)
    (raw team subtotalWidth fresh reserve gates outputs width off ell : ℕ)
    {f : BroadcastFrame} {A : AdviceLayout} {hdr : List Bool}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w} {initial : Memory w}
    {trace out saved} (boot : Runs pub mac JointHeader.bootHeader bank initial trace out saved)
    (stable : f.Stable (readings out)) (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin g → Bool) ≃ Pins.Return pub mac (Function.update out 10 (saved f.dst)) saved)
    (pinChoices : ∀ v, (pins v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
    (profile : (Fin g → Bool) ≃ Returns (withStartup pinGeometry) pub mac bank initial)
    (profileChoices : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
    (v : Fin g → Bool)

local notation "B" => a.operands u slot packet
local notation "loc" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
local notation "control" => controlsBase origin task.cube.cables task.cube.cells dir.entries (dir.teams*dir.sites)
local notation3 (prettyPrint := false) "sc" => Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)
local notation "sw" => Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
local notation "si" => reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)

set_option maxRecDepth 6000
set_option maxHeartbeats 2500000

include net ids wireFit liveWidth boot stable positive pinChoices profileChoices in
/-- Start at the chosen pin of an accepted full signed geometry profile. Its very
next two returns publish the original private slots, exact seven-word demand
rows, source pins, and the chooser's actual endpoint and receiver tables.
The clock includes startup, substitution, geometry, placement and publication. -/
theorem signed_profile_publication
    (pubEq : pub=(B).bank (core (withDemandBase (task.routeBank a.frame other) a.next) origin task.cube.cables task.cube.cells))
    (installed : packet.extension=signedProfileExtension task old dir origin task.cube.cables task.cube.cells
      raw team subtotalWidth fresh reserve gates outputs width off ell)
    (fits : (B).Fits w) (room : task.cube.stop<2^w) (widthOne : 1<2^w) (hk : k≤b) (hw : b≤w)
    (cells : 0<task.cube.cells) (cellsFit : task.cube.cells≤2^w)
    (span : a.next+7*dir.candidates≤origin) (rawRoom : a.next+7*dir.candidates≤task.cube.header.header)
    (dt : dir.teams=a.teams) (dp : dir.processors=a.processors) (dl : dir.literal=a.literal) (ll : dir.link=a.link)
    (fieldsPos : 0<dir.fields) (two : dir.fields≤2) (teamsPos : 0<dir.teams)
    (procs : dir.processors≤dir.sites) (entries : dir.entries≤dir.teams*dir.sites)
    (payload : dir.entries*dir.description≤dir.teams*dir.processors*(dir.literal/2))
    (bounded : dir.DestinationBounds)
    (localRoom : ∀ c, suppliedSize N cell c+gap+(∑ j,if cell (original j)=c then dir.description else 0) ≤ task.cube.cellStride)
    (globalRoom : ∀ c, suppliedSize N cell c+gap+dir.entries*dir.description≤extent)
    (ctrl : control+8<2^w) (wordRoom : Directory.ISA.wordBound (Directory.ISA.placementBound dir (loc).raw (tabs).livePairs extent)<2^w)
    (dst : f.dst=a.broadcastBase) (length : hdr.length=a.header) (fields : Pins.ProcessorFields (B).layout)
    (res : BootResidence (F:=fields) a u slot packet f A pub mac hdr initial bank v (profile v).val.2.2)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings (profile v).val.2.2))
    (gapRead : readings (profile v).val.2.2 (control+8)=gap) :
    ∃ (epoch : Returns epochPlacement pub mac (pins v).val.2.1 (pins v).val.2.2)
      (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
      (mid lastMem : Memory w),
      let pp := Directory.ISA.placement (readings mid) (loc).raw
      let lp := Directory.ISA.placement (readings mid) (tabs).livePairs
      let rows := dir.directory pp lp
      let lab := LabelIndex.layout a.frame (readings lastMem)
      epoch.val.2.2=mid ∧ published.val.2.2=lastMem ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧ published.val.1.flatMap TeamRAM.Event.choices=[] ∧
      traceCost trace+2+traceCost (pins v).val.1+traceCost epoch.val.1+traceCost published.val.1 ≤
        traceCost (profile v).val.1+deliveryScanTicks dir.entries dir.teams dir.sites ∧
      lastMem=Directory.ISA.publish mid a.frame a.next rows ∧ (loc).Fits w (readings (profile v).val.2.2) ∧
      (loc).Image (readings (profile v).val.2.2) dir.entries (readings mid) ∧
      ProfileRouteInputs fields f pub (Pins.extendGuess v) lastMem ∧ BootPins pub f packet.extension hdr lastMem ∧
      fields.header.length=(pub 0).val ∧ (∀ count,TablePointers (task.cube.table a.frame count) (readings lastMem)) ∧
      (∃ writer : SlottedWriter task.cube dir pp lp (B).layout pub mid a.next (Sum.elim sc (cell ∘ original))
        (numbered si) (Sum.elim sw (fun _ => dir.description)), ∀ key,
        writer.placement.key key = key.elim Sum.inr (fun j => Sum.inl (Sum.inl (suppliedPort N cell (live j))))) ∧
      (∃ (count : lab.cells=task.cube.cells) (ep : Endpoints lab (readings lastMem))
        (edges : N.CrossingEdge cell ↪ Fin lab.cableCount) (del : Fin rows.length ≃ Fin lab.deliveryCount)
        (recv : Fin rows.length → Fin task.cube.cells), (∀ i,(recv i).val=rows[i.val].cell) ∧
        RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables lab (readings lastMem) ep)
          (finCongr count.symm) (edges.sumMap del.toEmbedding)) ∧
      ∃ scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac (profile v).val.2.1 (profile v).val.2.2,
        scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks dir.entries dir.teams dir.sites := by
  subst pub
  let params := core (withDemandBase (task.routeBank a.frame other) a.next) origin task.cube.cables task.cube.cells
  let publ := (B).bank params
  let before := (profile v).val.2.2
  have frame : (publ 0).val=a.frame := (B).frameBase_word _ fits
  have residence := res
  obtain ⟨_,_,_,_,state,retained⟩ := residence
  obtain ⟨header,pointed,shape,host⟩ := signed_publication_fields task dir a u slot packet other old
    origin raw team subtotalWidth fresh reserve gates outputs width off ell extent (Pins.extendGuess v) installed
    ctrl widthOne two room wordRoom fits state retained
  have recordFit : task.cube.records<2^w := by
    have order := task.cube.writer_order
    omega
  obtain ⟨es,fs,r₁,r₂,mid,place,privateFit,privateImage,publish,_,paid,_,writer,keyEq⟩ :=
    signed_publication task dir N cell aux siteID edgeID portID F x net ids wireFit original live liveWidth
      a u slot packet other origin gap (Pins.extendGuess v) extent mac (profile v).val.2.1 fits span recordFit host rawRoom
      dt dp dl ll fieldsPos payload bounded localRoom state retained img header shape pointed gapRead ctrl teamsPos procs entries
      globalRoom wordRoom
  obtain ⟨epoch,lastRun,epochState,lastState,epSilent,dirSilent,clock⟩ :=
    chosenPin_publication f boot stable positive pins pinChoices profile profileChoices v place publish
  have tables := BootResidence.signedPublishedInputs task a u slot packet other origin task.cube.cables task.cube.cells gap dir
    dst length room span fits fields res privateImage
  have tRoom : dir.teams≤2^w := dt ▸ (fits (B).layout.teams (by simp [PacketOperands.values])).le
  have pRoom : dir.processors≤2^w := dp ▸ (fits (B).layout.processors (by simp [PacketOperands.values])).le
  have lRoom : dir.literal<2^w := dl ▸ fits (B).layout.literal (by simp [PacketOperands.values])
  have strideRoom : task.cube.cellStride≤2^w :=
    ((Nat.le_mul_of_pos_left _ cells).trans (Nat.le_add_left _ task.cube.cellBank)).trans room.le
  have startRoom : origin<2^w := by dsimp only [controlsBase,bases] at ctrl; omega
  have labels := FiniteDiagonal.slotted_label_placement task.cube dir N cell aux siteID edgeID portID F x net ids wireFit
    hk hw cells original live liveWidth publ a.next origin gap before mid writer img
    (frame ▸ privateImage) (frame ▸ privateFit) (frame ▸ header) span startRoom tRoom pRoom (two.trans widthOne)
    lRoom cellsFit strideRoom
  let physicalLabels (head : ℕ) : Prop :=
    let placed := privateLayout head origin task.cube.cables task.cube.cells dir.entries dir.description gap
    let rows := dir.directory (Directory.ISA.placement (readings mid) placed.raw)
      (Directory.ISA.placement (readings mid) (tabs).livePairs)
    let data := readings (Directory.ISA.publish mid head a.next rows)
    let lab := LabelIndex.layout head data
    ∃ (count : lab.cells=task.cube.cells) (ep : Endpoints lab data) (edges : N.CrossingEdge cell ↪ Fin lab.cableCount)
      (del : Fin rows.length ≃ Fin lab.deliveryCount) (recv : Fin rows.length → Fin task.cube.cells),
      (∀ i,(recv i).val=rows[i.val].cell) ∧ RowPlacement (networkRows N cell recv (fun i => rows[i.val].width))
        (fromTables lab data ep) (finCongr count.symm) (edges.sumMap del.toEmbedding)
  have actual : physicalLabels (publ 0).val := labels
  have labelled : physicalLabels a.frame := (congrArg physicalLabels frame).mp actual
  have midEq : epoch.val.2.2=mid := congrArg Prod.snd epochState
  have finalEq := congrArg (fun p => p.2.2) lastState
  refine ⟨epoch,lastRun,mid,_,midEq,finalEq,epSilent,dirSilent,?_,?_⟩
  · rw [clock]
    rw [Transmission.cost_append] at paid
    omega
  · exact ⟨rfl,privateFit,privateImage,tables.1,tables.2.1,tables.2.2.1,tables.2.2.2,⟨writer,keyEq⟩,labelled,
      ⟨⟨(es++fs,r₂,_),place.seq publish⟩,(congrArg Prod.snd lastState).symm,paid⟩⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
