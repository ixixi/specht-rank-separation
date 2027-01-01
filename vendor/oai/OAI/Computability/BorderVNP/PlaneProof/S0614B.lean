module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0603
public import OAI.Computability.BorderVNP.PlaneProof.S0467B
public import OAI.Computability.BorderVNP.PlaneProof.S0411B
public import OAI.Computability.BorderVNP.PlaneProof.S0515
public import OAI.Computability.BorderVNP.PlaneProof.S0602B
public import OAI.Computability.BorderVNP.PlaneProof.S0509
public import OAI.Computability.BorderVNP.PlaneProof.S0602

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedPhysicalMergeTable

/-! # The physical row fields on the published signed task table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open CellSparse CellSparse.Packet CellSparse.Packet.Source SiteWords CellPacket CellPacket.Supplement
open CellPacket.Supplement.Batch TypedTaskBuilder FragmentRows SignedTaskArena DiagonalTallyCellReports DiagonalTallyAllocation

variable {w n p d H description frame ctl offsets : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout}
    {O E : Type} (G : SiteWords.Directory (Fin n) O (a.cube.cells+1)) (ptr : O → E)
    (base : ℕ → ℕ) (slot : O → ℕ) (fs : O → List Factor)
set_option quotPrecheck false
local notation "top" => descriptorBank (ctl+37) p
local notation "pubRoom" => a.cube.cells+1+G.words.length+(a.cube.cells+1)≤2^p
local notation "descRoom" => a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length+(a.cube.cells+1)≤2^d

variable {team live ports : ℕ} {source : ℕ → ℕ}
local notation "R" => a.controlRows team frame offsets ctl live ports

variable {pub : Arg → Word w} {m : Memory w} {s : RoutingISA.Bank w} {mac : TeamOpcode.Macros w 8}
    {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {q : ReportCursor}

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0467B (prefix_original)

/-- On the single published geometry, choose every before-patch placement
and actual supplemental row. Any native task return for this table obtains
the actual row fields, original private bytes, report counters, and installed
metadata required by the sparse call launcher. -/
theorem Published.signed_merge_table {args : E → ℕ} (out : Published G p d (ctl+37) H ptr args base)
    (addresses : ∀ i, args (ptr i)=slot i) (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q description) (r : Returns prepareCellReports pub mac s m)
    {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells} (e : SparseEmission a f r.val.2.2 fit cells)
    (place : a.SparsePlacement frame ctl) (gp : SparseGeometry a f offsets ctl)
    (fromControls : ∀ z, ctl+37≤z → z<a.cube.header.header → readings m z=base z)
    (physical : banks.bankStart=a.cube.cellBank) (frameEq : rl.frame=frame)
    (sorted : (R).sorted=top) (padded : (R).padded=2^d)
    (stops : (R).stops=a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length)
    (tableRoom : top+2*(2^d)≤a.cube.header.header)
    (ranks : ∀ i : Fin (2^d), base (top+(2^d+i.val))<2^d)
    (controls : (R).Room w) (image : readings m=(R).published source) (fitBefore : a.before.limit<2^w)
    (order : (R).before (readings e.output) (R).cells=reports.length)
    (ordinal : ∀ j : Fin reports.length, reports[j].number=globalCell (R).toLayout (readings e.output) j.val)
    (numeric : ∀ u, a.cube.cellBank≤ slot u ∧ slot u+description≤a.cube.stop)
    (body : ∀ u, H+(boxBody (fs u)).length≤description) (widths : ∀ u, (boxBody (fs u)).length<2^H)
    (reportsAt : ∀ c : Fin a.cube.cells, ∃ b, G.reports c.castSucc=countFields b a.before.bound.gadgets a.before.bound.countWidth)
    (bodiesAt : ∀ c : Fin a.cube.cells, (R).owner (readings e.output) c.val=(R).team →
      ∀ u, Sum.inr u∈G.cellBoxes c.castSucc →
      Delivered (description:=description) (readings r.val.2.2) (slot u) H (fs u)) :
    ∃ hf : pubRoom, ∃ hs : descRoom,
    let raw := readings e.output
    let pl := signedPlaces (ctl:=ctl) (H:=H) G ptr base slot fs (R) raw hf hs
    let p := Terminal.placeAt pl
    let geometry := fun c => (p c).publicBase+((prefixParts (p c)).flatMap Part.publicBuffer).length
    let extra := seedExtras reports q
    TypedBatch.SourceShape pl G ∧
    (∀ c < (R).cells, raw ((R).sorted+(R).padded+((R).stops+c))-raw ((R).sorted+(R).padded+c)-1=3*((p c).parts.length+3)) ∧
    (∀ c < (R).cells, (p c).publicBase+((p c).parts.flatMap Part.publicBuffer).length≤(R).sorted) ∧
    (∀ c < (R).cells, ∀ u, Sum.inr u∈(p c).boxes → (R).sorted+(R).padded≤(p c).slot u ∧
      (p c).slot u+description≤a.fragments.external ∧ (p c).headerWidth+(boxBody ((p c).factors u)).length≤description) ∧
    (∀ c < (R).cells, ((extra c).flatMap record).length≤(R).stride) ∧
    ∀ patch : SparsePatch (w:=w) O (R) raw, patch.placed=p → patch.geometry=geometry → patch.extra=extra →
      ∀ i < (R).before raw (R).cells,
        MergeFields (produced (R) raw patch.placed patch.geometry patch.extra i) (R).tasks (R).four i patch.built := by
  obtain ⟨hf,hs,shape,all⟩ := out.signed_prepared_placements G ptr base slot fs (R) addresses alloc seed r e place gp
    fromControls physical frameEq sorted padded stops tableRoom ranks
  refine ⟨hf,hs,?_⟩
  intro raw pl p geometry extra
  have same (c : Fin a.cube.cells) : p c.val=pl c.castSucc :=
    congrArg pl (Fin.ext (Nat.min_eq_left c.isLt.le))
  have bound := a.sparse_order place.cells
  have fragmentEnd : a.fragments.start≤a.fragments.external := by
    unfold FragmentArena.Layout.external FragmentArena.Layout.cursors
      FragmentArena.Layout.triples FragmentArena.Layout.pairs FragmentArena.Layout.quads
    omega
  refine ⟨shape,?_,?_,?_,?_,?_⟩
  · intro c hc
    let pos : Fin a.cube.cells := ⟨c,hc⟩
    rw [show p c=pl pos.castSucc from same pos]
    exact (all pos).1
  · intro c hc
    let pos : Fin a.cube.cells := ⟨c,hc⟩
    obtain ⟨_,_,_,hi,_⟩ := out.ordinary_region place.beforeControl pos
    rw [show p c=pl pos.castSucc from same pos,sorted]
    exact hi
  · intro c hc u _
    let pos : Fin a.cube.cells := ⟨c,hc⟩
    rw [show p c=pl pos.castSucc from same pos]
    change _≤ slot u ∧ slot u+description≤a.fragments.external ∧ H+(boxBody (fs u)).length≤description
    exact ⟨place.sortedBank.trans (numeric u).1,(numeric u).2.trans (bound.2.1.trans fragmentEnd),body u⟩
  · intro c _
    change ((seedExtras reports q c).flatMap record).length≤a.before.bound.supplementStride
    by_cases h : ∃ j : Fin reports.length, reports[j].number=c
    · obtain ⟨j,atCell⟩ := h
      rw [←atCell,alloc.seedExtras_owned,binding_words]
      exact alloc.supplements reports[j] (List.getElem_mem j.isLt)
    · rw [seedExtras,dite_eq_right h]
      simp
  · intro patch placed geom extras i hi
    let j : Fin reports.length := ⟨i,hi.trans_eq order⟩
    let c := globalCell (R).toLayout raw i
    let pos : Fin a.cube.cells := ⟨c,(global_spec (R).toLayout raw hi).1⟩
    have eqj : reports[j].number=c := ordinal j
    obtain ⟨_,extent,marker,cell,descriptorBounds,wordBounds,geometryBounds⟩ := all pos
    have chosen : patch.placed c=pl pos.castSucc := (congrFun placed c).trans (same pos)
    have rowG : patch.geometry c=(pl pos.castSucc).publicBase+((prefixParts (pl pos.castSucc)).flatMap Part.publicBuffer).length := by
      rw [geom]
      change (p c).publicBase+((prefixParts (p c)).flatMap Part.publicBuffer).length=_
      rw [same pos]
    have launch := signed_participant_merge alloc seed r e patch controls image physical frameEq place gp fitBefore j hi
      (top+base (top+(2^d+(Markers.stop hs pos.castSucc).val))) eqj
    change _ = (patch.placed c).external.length → _ at launch
    apply launch
    · rw [chosen]; exact extent
    · rw [chosen]; exact marker
    · change CellMemory (patch.placed c) (patch.geometry c) _ _
      rw [chosen,rowG]; exact cell
    · rw [chosen]; exact descriptorBounds
    · rw [chosen]; exact wordBounds
    · change ctl+37≤patch.geometry c ∧ patch.geometry c+(fieldList record (patch.placed c).rows++fieldList vector (patch.placed c).reports).length≤_
      rw [chosen,rowG]; exact geometryBounds
    · intro u present
      change Part.original u∈prefixParts (patch.placed c) at present
      rw [chosen] at present
      obtain ⟨box,inBox,pick⟩ := List.mem_filterMap.mp ((prefix_original _ _).mp present)
      have rightBox : Sum.inr u∈(pl pos.castSucc).boxes := by
        cases box with
        | inl v => contradiction
        | inr v => exact (Option.some.inj pick) ▸ inBox
      change Delivered (description:=description) _ ((patch.placed c).slot u) (patch.placed c).headerWidth ((patch.placed c).factors u)
      rw [chosen]
      exact bodiesAt pos (global_spec (R).toLayout raw hi).2.1 u rightBox
    · intro u _
      change a.cube.cellBank≤(patch.placed c).slot u ∧ (patch.placed c).slot u+description≤_
      rw [chosen]
      exact ⟨(numeric u).1,(numeric u).2.trans bound.2.1⟩
    · intro u
      change (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors u)).length≤description
      rw [chosen]
      exact body u
    · intro u
      change (boxBody ((patch.placed c).factors u)).length<2^(patch.placed c).headerWidth
      rw [chosen]
      exact widths u
    · change patch.extra c=_
      rw [extras,←eqj]
      exact alloc.seedExtras_owned j
    · change ∃ b, (patch.placed c).reports=_
      rw [chosen]
      exact reportsAt pos

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedSourceGeometry

/-! # The actual history geometry fields of the issued signed argument -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open VPVNP.BurstRAM RoutingISA CellPacket SignedTaskArena CellSparse Packet Source
open Packing.Inherited FrozenTape SiteWords LiveWords DiagonalTallyCellReports

variable {aSlots cap d t wp wd hdr ctrl : ℕ} {R B U V E Z : Type}
    {a : SignedTaskArena.Layout} (dir : Packing.Directory.Layout)
    (S : FrozenTape.Schema R B) (L : FrozenTape.Schema U V) (entry : Fin dir.entries ↪ Fin aSlots)
    (known : Fin aSlots → List (List Factor)) (sh : ∀ i, (S.tags i).length≤cap) (lh : ∀ i, (L.tags i).length≤cap)
    (priv : Fin (a.cube.cells+1) → E) (rep : Fin (a.cube.cells+1) → List (List E)) (arg : E → ℕ)
    (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin aSlots → Fin a.cube.cells)
    (off box : Fin aSlots → ℕ) (ptr : Fin dir.entries → Z) (base : ℕ → ℕ) (slot : Fin dir.entries → ℕ)
    (body : Fin dir.entries → List Factor) (rows : CellControlRows.Layout) (raw : ℕ → ℕ)
set_option quotPrecheck false
local notation3 (prettyPrint := false) "G" => directory S L (originalBoxes entry known) sh lh priv rep arg x y cells off box
local notation3 (prettyPrint := false) "template₀" => template S L (originalBoxes entry known) sh lh priv rep
local notation3 (prettyPrint := false) "site" => cellOf S L x y cells
local notation3 (prettyPrint := false) "fields" => fun i => scalarArgs (cap:=cap) S L x y off box ((roster aSlots S L).get i)
local notation3 (prettyPrint := false) "pubRoom" => (a.cube.cells+1)+(G).words.length+(a.cube.cells+1)≤2^wp
local notation3 (prettyPrint := false) "descRoom" => (a.cube.cells+1)+(Schema.coords ((G).referenceRows ptr).length).length+(a.cube.cells+1)≤2^wd

set_option maxHeartbeats 950000 in
/-- The frozen history's physically placed outputs supply all public template
and hidden ordinal fields of the pre-call. The spare cell participates in the
sort, while the finite gadget count and each private box pointer are read on
the genuine submitted real cell. -/
theorem issuedSourceGeometry (hf : pubRoom) (hs : descRoom) (physical : ℕ → Placed (Fin dir.entries))
    (moved : physical=Terminal.placeAt (signedPlaces (a:=a) (ctl:=ctrl) (H:=hdr) G ptr base slot body rows raw hf hs))
    (pp : ℕ → ℕ × ℕ) (sent : ∀ j, (pp j.val).1=(cells (entry j)).val)
    (chart : ReportLayout) (count : ∀ c : Fin a.cube.cells, ∃ b, (G).reports c.castSucc=countFields b chart.gadgets chart.countWidth)
    (fits : ∀ j, hdr+(boxBody (body j)).length≤dir.description) :
    Nonempty (dir.OriginalBoxRows pp (fun c : Fin a.cube.cells => physical c.val)) ∧
    TypedBatch.SourceFootprint (fun c : Fin (a.cube.cells+1) => physical c.val) ((template₀).directory site arg fields) ∧
    (a.cube.cells+1)+(template₀).atoms.length+(a.cube.cells+1)≤2^wp ∧
    (a.cube.cells+1)+(Schema.coords (template₀).chunkLabels.length).length+(a.cube.cells+1)≤2^wd ∧
    (∀ c : Fin a.cube.cells, (physical c.val).reports.length=chart.gadgets) ∧
    (∀ c : Fin a.cube.cells, ∀ v ∈ (physical c.val).reports, v.length=chart.countWidth) ∧
    (∀ c : ℕ, ∀ j, (physical c).headerWidth+(boxBody ((physical c).factors j)).length≤dir.description) := by
  let pl := signedPlaces (a:=a) (ctl:=ctrl) (H:=hdr) G ptr base slot body rows raw hf hs
  have atSlot (c : Fin (a.cube.cells+1)) : physical c.val=pl c := by
    rw [moved]
    exact congrArg pl (Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ c.isLt)))
  have shape : TypedBatch.SourceShape (fun c : Fin (a.cube.cells+1) => physical c.val) G := by
    rw [show (fun c : Fin (a.cube.cells+1) => physical c.val)=pl from funext atSlot]
    exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  let ungrouped := (template₀).directory site arg fields
  have same : (G).words.length=ungrouped.words.length :=
    ungrouped.regroup_wordCapacity (anchor S L x y) rfl (anchored S L x y cells)
  have volume : TypedBatch.SourceFootprint (fun c : Fin (a.cube.cells+1) => physical c.val) ungrouped :=
    ⟨shape.footprint.publicWords.trans same,fun c => congrArg List.length (shape.boxes c)⟩
  have pub : (G).words.length=(template₀).atoms.length := same.trans ((template₀).wordCapacity site arg fields)
  have chunks := directory_chunk_count S L (originalBoxes entry known) sh lh priv rep arg x y cells off box ptr
  have reports (c : Fin a.cube.cells) : (physical c.val).reports=(G).reports c.castSucc := shape.reports c.castSucc
  refine ⟨⟨originalPlacedRows dir pp S L entry known sh lh priv rep arg x y cells off box _
    (fun c => shape.boxes c.castSucc) sent⟩,volume,?_,?_,?_,?_,?_⟩
  · rwa [←pub]
  · rwa [chunks]
  · intro c
    obtain ⟨b,hb⟩ := count c
    rw [reports c,hb,countFields_length]
  · intro c v hv
    obtain ⟨b,hb⟩ := count c
    rw [reports c,hb] at hv
    change v ∈ List.ofFn _ at hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact List.length_ofFn
  · intro c j
    rw [moved]
    exact fits j

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeSavedPlacement

/-! # Retaining the same sparse source's public placement on a booted calendar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {teams n w axes b h K symbols : ℕ} (id : TableEntry axes b h K symbols → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix id)
local notation3 (prettyPrint := false) "pub" => (U agent).pub
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local notation3 (prettyPrint := false) "visit" => PinStart.visits id U p
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (visit).reports.val.2.1 (visit).reports.val.2.2).symm (visit).arguments
local notation3 (prettyPrint := false) "bank" => (stages).2.1.val.2.1

variable {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    {Site : Type}

set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before raw (R).cells
local notation "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a f orig data i.val)
local notation "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local notation "field" => SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local notation "os" => fun i => field (idx i)
local notation "sl" => batchLayout a frame ctl num
local notation "task" => fun i => ((os) i).typed sl (src i).typed
local notation "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in

open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History.Native

/-- Reveal the original returned geometric shape, added records, and field of
the exact launched native source. These are held for the original cell-bank
readback, on the same emitter used to certify each owned private call. -/
theorem SparseEmission.NativeInputAt.savedPlacement {description tags cellsN : ℕ}
    {directory : BorderVNP.CellPacketGeometry.SiteWords.Directory (Fin tags) Site (cellsN+1)} (launch : SparseEmission.NativeInputAt id U p e patch row description)
    (shape : ∃ pl : Fin (cellsN+1) → Placed Site, TypedBatch.SourceShape pl directory ∧ patch.placed=BorderVNP.CellPacketGeometry.History.Native.Terminal.placeAt pl) :
    ∃ (pl : Fin (cellsN+1) → Placed Site) (extra : ℕ → List Record) (view : ℕ → SparseExterior.Field),
      TypedBatch.SourceShape pl directory ∧ launch.native.logicalAt =
        fun c => SparseExterior.logicalCell (BorderVNP.CellPacketGeometry.History.Native.Terminal.placeAt pl c) (extra c) (view c) := by
  obtain ⟨pl,emitted,atOrdinal⟩ := shape
  refine ⟨pl,patch.extra,fun c => (field c).field,emitted,?_⟩
  rw [←atOrdinal]
  exact launch.logicalAt

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCandidateSlottedEntry

/-! # The entered publication and native writer at a registered candidate -/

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
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w)

variable {R X baseFrame : ℕ} {pp lp : ℕ → ℕ × ℕ} {word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (R+1)} {guesses : ℕ → Bool}
    {I A : Type} [Fintype I] {host : I → Fin task.cube.cells} {ids : I ↪ ℕ} {size : I → ℕ}
    {recv : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : SignedPrep.CandidateSite (X:=X) task.cube dir pp lp word owner decl group baseFrame a.next
      (a.operands u slot packet).layout fields f guesses pub mac postPin pinMem host ids size N cell recv amount)

local notation3 (prettyPrint := false) "pr" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tabs" => bases origin task.cube.cables task.cube.cells dir.entries

variable {task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields pub mac v postPin pinMem}

/-- On a registered site's actual middle RAM the published state uses both
physical placement tables, and the native writer has those very same inputs. -/
theorem PublishedPin.candidate_writer_entry
    (sources : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost) :
    let pp := Directory.ISA.placement (readings site.middle) (pr).raw
    let lp := Directory.ISA.placement (readings site.middle) (tabs).livePairs
    site.published.val.2.2 = Directory.ISA.publish site.middle a.frame a.next (dir.directory pp lp) ∧
    (pr).Fits w (readings site.geometry) ∧ (pr).Image (readings site.geometry) dir.entries (readings site.middle) ∧
    Nonempty (SlottedWriter task.cube dir pp lp (a.operands u slot packet).layout pub site.middle a.next
      (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
        (cell ∘ original)) (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
      (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) := by
  have raw := PublishedPin.actual_slotted task dir N cell edgeID portID original live a u slot packet origin gap f hdr
    fields pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost sources site.epoch site.published
  simpa only [site.epochMemory] using raw

end PackedHistoryCircuit

namespace Packing.RoutingOutputs

/-- The edge endpoints and cable words precede the geometry controls. -/
theorem cableEnd_of_controls {origin cables cells entries ports bound : ℕ}
    (fits : controlsBase origin cables cells entries ports + 37 ≤ bound) :
    origin + 5 * cables ≤ bound := by
  dsimp only [controlsBase, bases] at fits
  omega

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end
