module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0334
public import OAI.Computability.BorderVNP.PlaneProof.S0323
public import OAI.Computability.BorderVNP.PlaneProof.S0261
public import OAI.Computability.BorderVNP.PlaneProof.S0293
public import OAI.Computability.BorderVNP.PlaneProof.S0333
public import OAI.Computability.BorderVNP.PlaneProof.S0310
public import OAI.Computability.BorderVNP.PlaneProof.S0282
public import OAI.Computability.BorderVNP.PlaneProof.S0335
public import OAI.Computability.BorderVNP.PlaneProof.S0324
public import OAI.Computability.BorderVNP.PlaneProof.S0292
public import OAI.Computability.BorderVNP.PlaneProof.S0004
public import OAI.Computability.BorderVNP.PlaneProof.S0315
public import OAI.Computability.BorderVNP.PlaneProof.S0305
public import OAI.Computability.BorderVNP.PlaneProof.S0283

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TransmissionNativeDelivery

/-! # Assembling the placed delivery from actual complete four-stage native routes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}

/-- Actual full native route returns on every team reconstruct a single delivery
context for all private and live lanes. The complete final register/memory pair
and chronological choices are those of the given physical runs. The written
layout is constructed from the two descriptor writers by `WrittenPlacement.of_writers`. -/
theorem exists_delivery_of_routes (tab : TableLayout) (row : ℕ → TableRow)
    (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
    (s : Fin (R+1) → Bank w) (before : Fin (R+1) → Memory w) (pins : Fin (R+1) → Pins.Layout)
    (z : ∀ u, Returns route (pub u) (mac u) (s u) (before u))
    (al : tab.Allocated w) (ordered : tab.Ordered) (rowsFit : tab.RowsFit w row)
    (teams : R+1 = tab.teams) (widths : wire.width = tableWidth tab row teams)
    (base : ∀ u, (pub u 0).val = tab.frame)
    (fields : ∀ u, tab.frameFields (readings (before u))) (records : ∀ u, tab.recordsMatch row (readings (before u)))
    (dst ib hb sb : Fin (R+1) → ℕ)
    (frame : ∀ u, (G.transferFrame u wire.header (dst u)).At (readings (pub u)) (readings (before u)))
    (fit : ∀ u, (G.transferFrame u wire.header (dst u)).Fits w (pub u 0).val)
    (capacity : ∀ u x y, wire.header+legLoad al.teamCount (tab.widthMatrix row) x y+
      legLoad al.teamCount (tab.widthMatrix row) y x ≤ (G.transferFrame u wire.header (dst u)).capacity)
    (physical : ∀ u, (G.processorFields u pin ext (ib u) (hb u) (sb u)).ContainsInput (before u))
    (inputBefore : ∀ u, (G.processorFields u pin ext (ib u) (hb u) (sb u)).header.length ≤ tab.records)
    (written : ∀ u, WrittenPlacement tab row (before u) (pub u) D pp lp (fun c => (owner c).val) origin stride (pins u)) :
    ∃ (H : Fin (R+1) → TeamHistory w) (f : ReturnedDelivery G pin ext wire D pp lp owner origin stride H pins),
      f.table = tab ∧ f.row = row ∧ f.before = (fun u => readings (before u)) ∧
      ∀ u, (H u).history.val.2 = (z u).val.2 ∧
        (H u).history.val.1.flatMap TeamRAM.Event.choices = (z u).val.1.flatMap TeamRAM.Event.choices ∧
        tab.Image row (readings (before u)) (readings (H u).initial) ∧ (H u).rows = tableRange tab (H u).initial ∧
        (H u).pub = pub u ∧ (H u).macros = mac u ∧
        (∃ log t, Runs (pub u) (mac u) scheduleTable (s u) (before u) log t (H u).initial) ∧
        routingChecks tab row (G.transferFrame u wire.header (dst u)) (pub u) (fit u) teams (H u).initial := by
  choose H hpub hmac hr hc image checked final choices log bank installed using fun u =>
    route_history_of_return tab row (pub u) (mac u) (s u) (before u) al ordered rowsFit (base u)
      (fields u) (records u) _ (frame u) (fit u) teams (capacity u) (written u).route (z u)
  have transferred u := (written u).placed (H u) (hr u) (hc u) (image u)
  have B (u : Fin (R+1)) : HistoryBank G pin ext wire.width wire.header u (H u) (tab.readExtent (pins u)) :=
    HistoryBank.ofScheduled u (ib u) (hb u) (sb u) (dst u) (tab.readExtent (pins u)) teams widths (image u) al ordered
      ((hpub u).symm ▸ base u) (fields u) ((hpub u).symm ▸ frame u) ((hpub u).symm ▸ fit u)
      (capacity u) (physical u) (inputBefore u) (tab.readExtent_bounds _).1
  have relays u v (p : Hop wire.three wire.width u v) := (B v).checked_of_route teams widths
    ((hpub v).symm ▸ fit v) (by simpa only [hpub v] using checked v) u p
  refine ⟨H,⟨(written 0).word,tab,B,transferred,fun v => (B v).initial,relays,row,fun u => readings (before u),
    teams,widths,al,rowsFit,records,image,hr,hc,(written 0).count,(written 0).positive,
    fun u => (written u).dimensions,fun u => (written u).sourceRoom⟩,rfl,rfl,rfl,
    fun u => ⟨final u,choices u,image u,hr u,hpub u,hmac u,⟨log u,bank u,installed u⟩,checked u⟩⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionSenderHop

/-! # The genuine exterior coordinate compared by a native data sender -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- The native sender's team word is the team at its populated scheduling bank. -/
theorem TransferBank.teamWord {u : Fin (R+1)} (A : TransferBank G pin ext L.width w L.header u) :
    (directoryFrame A.pub A.mem 0).val = u.val := by
  simpa [directoryFrame,frameField,Wiring.transferFrame,readings] using A.schedule.frame.1

/-- A source leg lies inside the original physical input tape on the sending
team, with no assumption about local choices or sender equality. -/
theorem TransferBank.source_address_lt {u v : Fin (R+1)} (A : TransferBank G pin ext L.width w L.header u)
    (p : Hop L.three L.width u v) :
    routedAddress (readings A.pub) (readings A.mem) u v p.1 (p.2.val/(R+1-2)) <
      (G.processorFields u pin ext A.ibase A.hbase A.starbase).header.length := by
  have ne := hop_ne_relay p
  have neq : v.val ≠ u.val := fun h => ne (Fin.ext h.symm)
  obtain ⟨f0,f1,_,f3,f4,f5,_⟩ := A.schedule.frame
  let pos := (legEquiv L.three L.width u v p).val + L.header + (if v < u then legLoad L.three L.width v u else 0)
  have addr : legPosition (readings A.pub) (readings A.mem) u v p.1 (p.2.val/(R+1-2)) = pos :=
    (A.schedule.table.legPosition_eq p).trans (show
    (legEquiv L.three L.width u v p).val + frameField (readings A.pub) (readings A.mem) 5 +
      (if v < u then legLoad L.three L.width v u else 0) = pos from by rw [f5]; rfl)
  have cap := A.schedule.capacity v neq
  change L.header+legLoad L.three L.width u v+legLoad L.three L.width v u ≤ link*r at cap
  have room : pos < r*link := by
    have lim := (legEquiv L.three L.width u v p).isLt
    dsimp only [pos]
    rw [Nat.mul_comm r link]
    split <;> omega
  simp only [routedAddress,f0,f1,f3,f4,addr,Wiring.transferFrame,ite_true]
  exact (G.processorFields u pin ext A.ibase A.hbase A.starbase).exterior_address_lt_header
    v.val pos u.isLt v.isLt neq room

/-- The source comparison's addressed word is precisely the exterior value on the
scheduled hop of this row. Its physical address precedes the end of the processor
input segment. Both the remote endpoint and relay ordinal are fixed by the row. -/
theorem TransferBank.sender_hop (hw : 0 < w) {u : Fin (R+1)}
    (A : TransferBank G pin ext L.width w L.header u) (row : Range w)
    (span : ScheduledRange (G.transferFrame u L.header A.dst) L.width row)
    (sel : row.selected (directoryFrame A.pub A.mem 0) = some (some .sendData))
    {j : ℕ} (hj : j < row.width.val) :
    ∃ z : Fin (R+1), ∃ different : u ≠ z,
      let k := row.ordinal.val+j
      let v := Routing.relay L.three different k
      ∃ p : Hop L.three L.width u v, row.teamB.val = z.val ∧ p.1=z ∧ p.2.val=k ∧
        row.senderAddress A.pub A.mem j < (G.processorFields u pin ext A.ibase A.hbase A.starbase).header.length ∧
        (A.mem (row.senderAddress A.pub A.mem j)).val = ((L.exteriorEquiv ext).hop u v p).toNat := by
  obtain ⟨own,remote⟩ := row.sender_endpoints sel
  let z : Fin (R+1) := ⟨row.teamB.val,span.second⟩
  have first : row.teamA.val = u.val := (congrArg Fin.val own.symm).trans A.teamWord
  have diff : u ≠ z := fun e => remote (Fin.ext (first.trans (congrArg Fin.val e)))
  let k := row.ordinal.val+j
  let v := Routing.relay L.three diff k
  have bounds := span.demand remote
  have sa : (⟨row.teamA.val,span.first⟩ : Fin (R+1)) = u := Fin.ext first
  change row.ordinal.val+row.width.val ≤ demand L.width ⟨row.teamA.val,_⟩ z at bounds
  rw [sa] at bounds
  have valid : k < demand L.width u z := (Nat.add_lt_add_left hj _).trans_le bounds
  let p : Hop L.three L.width u v := ⟨z,⟨k,by simp [v,pairBits,diff,valid]⟩⟩
  have own0 : frameField (readings A.pub) (readings A.mem) 0 = u.val := A.schedule.frame.1
  have teams1 : frameField (readings A.pub) (readings A.mem) 1 = R+1 := A.schedule.frame.2.1
  have addr : row.senderAddress A.pub A.mem j =
      routedAddress (readings A.pub) (readings A.mem) u v z (k/(R+1-2)) := by
    change routedAddress _ _ _ (endpointRelay _ _ z.val k) z.val (k/(_-2)) = _
    rw [own0,teams1,endpointRelay_eq L.three diff]
  refine ⟨z,diff,p,rfl,rfl,rfl,?_,?_⟩
  · rw [addr]; exact A.source_address_lt p
  · rw [addr]; exact A.read_source_hop hw p

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAFiniteScalarMemory

/-! # Live scalar suffixes after signed packet construction

All task headers, exterior words and tail widths precede the reusable scratch
arena. The signed validators publish only to their own argument fields.
The subsequent finite-field suffix packs therefore recover the actual claims
of each checked cell from the same shared memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FiniteScalarBatch

open VPVNP.BurstRAM Packing.Directory.ISA TypedTaskBuilder

variable {w : ℕ}

/-- A scalar pack does not touch an address below every task's scratch interval. -/
theorem written_below (m : Memory w) (rows : ℕ → Row) (i a : ℕ)
    (below : ∀ k < i, a < (rows k).task.cell.scratchBase) : written m rows i a = m a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [written,Row.image,putWords_outside _ _ _ _ (.inl (below i (Nat.lt_succ_self _)))]
    exact ih (fun j h => below j (Nat.lt_succ_of_lt h))

/-- Reusing a signed task's scratch arena leaves enough words to pack its checked
tail. This also holds for a cell with zero report bits. -/
theorem Row.pack_le (r : Row) (hw : 2 ≤ w) (bank : r.task.cell.external=r.supplied++r.claims) :
    (r.words w).length ≤ r.task.cell.payload.length := by
  rw [Row.words,CompactFrame.length_pack,←CompactFrame.wordCount,CompactFrame.wordCount_terminator (by omega)]
  have div : (2*r.claims.length)/w ≤ r.claims.length := by
    calc _ ≤ (w*r.claims.length)/w := Nat.div_le_div_right (Nat.mul_le_mul_right _ hw)
         _ = _ := Nat.mul_div_cancel_left _ (by omega)
  simp only [CellPacket.Task.payload,CellPacket.envelope,RationalHitting.StackLanguage.codeWord_length,bank,List.length_append]
  omega

variable (l : Layout) (publicMem : ℕ → ℕ) (rows : ℕ → Row)

/-- The exterior inputs, actual counts, and native task rows survive the complete
signed preparation and all earlier scalar scratch stores. -/
theorem live {original : Memory w} (room : l.Room publicMem w) (ar : l.Arenas publicMem w (fun j => (rows j).task))
    (tailRange : l.SourceRange l.tails l.cells)
    (ids : ∀ i < l.before publicMem l.cells, (rows i).cell=globalCell l publicMem i)
    (stored : ∀ i < l.before publicMem l.cells, (rows i).task.Stored original l.tasks i)
    (data : ∀ i < l.before publicMem l.cells, (rows i).task.cell.Stored original)
    (bank : ∀ i < l.before publicMem l.cells, (rows i).task.cell.external=(rows i).supplied++(rows i).claims)
    (tail : ∀ i < l.before publicMem l.cells, (original (l.tails+(rows i).cell)).val=(rows i).claims.length) :
    let count := l.before publicMem l.cells
    let after := TypedBatch.written original (fun j => (rows j).task) count
    ∀ i < count, Stored (rows i) (written after rows i) l.tasks l.calls l.tails i ∧ Fits (rows i) w l.tails := by
  intro count after i hi
  let r := rows i
  have global : r.cell < l.cells := by rw [show r.cell = _ from ids i hi]; exact (global_spec l publicMem hi).1
  have count_le : count ≤ l.cells := l.before_le publicMem l.cells
  have keep (a : ℕ) (below : a < l.scratch) (apart : a < l.calls ∨ l.calls+3*l.cells ≤ a) :
      written after rows i a = original a := by
    rw [written_below after rows i a (fun j hj => by
      have sr := (ar.starts j (hj.trans hi)).2.1
      change (rows j).task.cell.scratchBase = _ at sr
      omega)]
    exact TypedBatch.preserve original (fun j => (rows j).task) (i:=0) (Nat.zero_le _) a
      (fun j _ hj => TypedTaskBuilder.below l publicMem ar hj below apart)
  have header (k : ℕ) (hk : k < 7) : written after rows i (l.tasks+7*i+k)=original (l.tasks+7*i+k) := by
    apply keep
    · have h := ar.table; omega
    · rcases room.ownerTasks with z|z <;> omega
  have ext := ar.external i hi
  change l.SourceRange r.task.cell.externalBase r.task.cell.external.length at ext
  have len := congrArg List.length (bank i hi)
  change r.task.cell.external.length = (r.supplied++r.claims).length at len
  rw [List.length_append] at len
  have cellRoom := task_room l publicMem room ar hi
  change r.task.cell.Room w at cellRoom
  have st := stored i hi
  change r.task.Stored original l.tasks i at st
  have tbase := (ar.starts i hi).2.1
  change r.task.cell.scratchBase = _ at tbase
  have hw : 2 ≤ w := by
    by_contra! h
    have hf := room.frame
    have p := Nat.pow_le_pow_right (show 0 < 2 by decide) (show w ≤ 1 by omega)
    norm_num at p
    omega
  have q := r.pack_le hw (bank i hi)
  change Stored r (written after rows i) l.tasks l.calls l.tails i ∧ Fits r w l.tails
  constructor
  · constructor
    · unfold TypedBatch.Task.Stored at st ⊢
      simp only [show written after rows i (l.tasks+7*i) = original (l.tasks+7*i) from header 0 (by decide),
        header 1 (by decide),header 2 (by decide),header 3 (by decide),header 4 (by decide),
        header 5 (by decide),header 6 (by decide)]
      exact st
    · exact (ar.starts i hi).1.trans (congrArg (l.call ·) (ids i hi).symm)
    · rw [keep _ (by have := tailRange.end_le; omega) (by rcases tailRange.calls with h|h <;> omega)]
      exact tail i hi
    · exact bank i hi
    · have bits := r.source original (bank i hi) (data i hi).external
      intro k hk
      have small := ext.end_le
      change (written after rows i (r.task.cell.externalBase+r.supplied.length+k)).val = _
      rw [keep _ (by omega) (by rcases ext.calls with h|h <;> omega)]
      exact bits _ hk
  · have sFit := cellRoom.sourceFit
    have dst := cellRoom.scratchFit
    have extEnd := ext.end_le
    refine ⟨by have := room.tails; omega,?_,?_,?_,?_,?_⟩
    · change r.task.cell.externalBase+r.supplied.length < 2^w; omega
    · change r.task.cell.externalBase+r.supplied.length+r.claims.length ≤ 2^w; omega
    · exact (Nat.add_le_add_left q _).trans dst.le
    · omega
    · left; change r.task.cell.externalBase+r.supplied.length+r.claims.length ≤ r.task.cell.scratchBase; omega

end RoutingISA.FiniteScalarBatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBundleGeometryHeaders

/-! # Identifying the sorted header source with the actual native placement

The public circuit reads final owner and staging columns, computes private displacements,
and sorts the six fields. Its values coincide with the private-placement RAM image even
when the two operations are different blocks of the common reconstruction program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Diagonal.ExternalSew
open VPVNP.VerifierNetwork ParseBatchSort PackedHistogram CellPacketGeometry
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0334 (retained)

variable {D s m n C d k w J : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Original-row public header program, prior to marker insertion and stable sorting. -/
noncomputable def geometryHeaders (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w))
    (shape : Fin J → Shape) : Frame σ (Pins J k w) :=
  headerFrame F.cells shape (geometryOperands F old desc cfg)

variable {N M : Network D P bits} (retain : Retains N M)
variable (cell : M.Site → Fin C) (aux : M.Site → ℕ) (siteID : M.Site ↪ Fin s)
variable (edgeID : M.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {x : σ → Bool} (net : Represents M cell aux siteID edgeID portID F x)
variable (code : ∀ c, (F.cells c).val = c.val)
variable (fit : ∀ c, guessedSize M cell c+siteSize M cell c aux+suppliedSize M cell c < 2^w)

include net code fit

/-- The scalar fields and owner of the actual circuit agree with the header read
from the real placement and retained-site view. Its relative address was constructed
from the original owner scan, so there is no read dependency on the prefix pass. -/
theorem geometryHeaders_values (l : PrivatePlacement.Layout) (before placed after : ℕ → ℕ)
    (run : l.Image before l.entries placed) (layoutFit : l.Fits w before)
    (keep : ∀ i : Fin l.entries, after (l.raw+2*i.val) = placed (l.raw+2*i.val) ∧
      after (l.raw+2*i.val+1) = placed (l.raw+2*i.val+1))
    (receive : ℕ) (origin : Fin l.entries → N.Site) (cfg : Frame σ (Config C w))
    (shape : Fin l.entries → Shape)
    (owners : ∀ i, l.owner before i.val = (cell (retain.site (origin i))).val)
    (supplied : ∀ c : Fin C, before (l.supplied+c.val) = suppliedSize M cell c)
    (config : ∀ c : Fin C, value (fun j => cfg.eval x (.inl (c,j))) = after (receive+2*c.val+1)+l.gap)
    (desc : l.desc < 2^w) (scanRoom : 2^Nat.clog 2 l.entries*l.desc < 2^w)
    (copies : ∀ i, (shape i).copies < 2^w)
    (stride : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^w) :
    let host := fun i => retain.site (origin i)
    let old := siteID ∘ host
    let headers := fun i => geometryHeader retain siteID F (x:=x) l after receive origin i
      (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
    (∀ i, (headers i).siteSlot < 2^w) →
    (∀ i, value (fun j => (geometryHeaders F old l.desc cfg shape).eval x (.inl (i,.inl j))) = (cell (host i)).val) ∧
    ∀ i f, value (fun j => (geometryHeaders F old l.desc cfg shape).eval x (.inl (i,.inr (f,j)))) =
      scalar (headers i) f := by
  intro host old headers room
  let up := geometryOperands F old l.desc cfg
  have pin (i : Fin l.entries) :
      value (fun j => up.eval x (.inl (i,.inl j))) = (F.cells (cell (host i))).val := by
    simpa only [up,geometryOperands_owner,Function.comp_def,old] using net.owner (host i)
  refine ⟨fun i => ?_, fun i f => ?_⟩
  · simpa only [geometryHeaders,headerFrame_key] using (pin i).trans (code _)
  · let c := cell (host i)
    let ptr := after (receive+2*c.val+1)
    let amount := suppliedSize M cell c
    let off := PrivatePlacement.prefixCounts (l.owner before) l.desc i.val (l.owner before i.val)
    let base := value (fun j => (CellAddressViews.frame F).eval x (.inr (.inl (old i)),j))
    have relative : value (fun j => up.eval x (.inl (i,.inr (false,j)))) = off :=
      geometryOperands_prefix F old l.desc cfg x (l.owner before)
        (fun a => (net.owner _).trans ((code _).trans (owners a).symm)) desc scanRoom i
    have address : (headers i).siteSlot = ptr+l.gap+amount+off := by
      change (rawHeader after l.raw receive i.val (shape i).copies base (shape i).fine (shape i).incoming
        (shape i).cap).siteSlot = _
      simp only [rawHeader,(keep i).1,(keep i).2,run.owner_eq layoutFit i.isLt,run.slots i.val i.isLt,owners i,supplied]
      dsimp [ptr,amount,off,c,host]
      rw [owners i]; omega
    have absRoom : ptr+l.gap+amount+off < 2^w := address ▸ room i
    have fetch := geometryOperands_receive F old l.desc cfg x c (ptr+l.gap) amount (config c)
      (SuppliedOffsets.cell_size M cell aux siteID edgeID portID F net fit c) (by omega)
    have stage : value (fun j => up.eval x (.inl (i,.inr (true,j)))) = base := by simp only [up,retained,base]
    have out := headerFrame_value F.cells shape up x i c (pin i) off base (ptr+l.gap+amount)
      relative stage fetch absRoom (copies i) (stride i) f
    have headerEq : (shape i).header (ptr+l.gap+amount+off) base = headers i := by
      rw [←address]; rfl
    exact out.trans (congrArg (fun h => scalar h f) headerEq)

variable {A b : ℕ}

/-- The private prefix and routing image of the same run identify the entire sorted
section with the six true geometry headers per retained site. The stable-sort output
may occur inside a larger shared geometry advice block. -/
theorem SectionSpec.of_geometryHeaders (head origin receive desc gap : ℕ)
    (original : Fin J → N.Site) (live : Fin A → P) (cfg : Frame σ (Config C w)) (shape : Fin J → Shape)
    (before placed after mem : ℕ → ℕ) (dest : ℕ) (rect : C+6*J+C ≤ 2^b)
    (keysFit : C < 2^k) (positionsFit : 2^b ≤ 2^w)
    (config : ∀ c : Fin C, value (fun j => cfg.eval x (.inl (c,j))) = after (receive+2*c.val+1)+gap)
    (width : desc < 2^w) (scanRoom : 2^Nat.clog 2 J*desc < 2^w) (copies : ∀ i, (shape i).copies < 2^w)
    (stride : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^w) :
    let host := fun i => retain.site (original i)
    let old := siteID ∘ host
    let l := RoutingOutputs.privateLayout head origin m C J desc gap
    let hs := fun i => geometryHeader retain siteID F (x:=x) l after receive original i
      (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
    let up := geometryHeaders F old desc cfg shape
    RoutingOutputs.Image F old (portID ∘ live) x origin before → l.Image before J placed → l.Fits w before →
    (∀ i : Fin J, after (l.raw+2*i.val) = placed (l.raw+2*i.val) ∧
      after (l.raw+2*i.val+1) = placed (l.raw+2*i.val+1)) →
    (∀ i, (hs i).siteSlot < 2^w) →
    (∀ i : Fin (2^b+2^b), mem (dest+i.val) =
      value (fun j => (geometry (source C b up)).eval x (.inl (i,j)))) →
    SectionSpec rect (cell ∘ host) hs mem dest := by
  intro host old l hs up geom run layoutFit keep room result
  have facts := geom.placed M cell aux siteID edgeID portID F net code fit host live origin before
  have owner (i : Fin J) : l.owner before i.val = (cell (host i)).val := by
    simpa only [l,RoutingOutputs.privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm i.val 2]
      using congrArg Prod.fst (facts.1 i)
  have supplied (c : Fin C) : before (l.supplied+c.val) = suppliedSize M cell c := by
    simpa only [l,RoutingOutputs.privateLayout,PrivatePlacement.Layout.supplied,RoutingOutputs.bases,Nat.mul_comm 2 m]
      using facts.2.1 c
  obtain ⟨keys,values⟩ := geometryHeaders_values F retain cell aux siteID edgeID portID net code fit
    l before placed after run layoutFit keep receive original cfg shape owner supplied config width scanRoom copies stride room
  exact SectionSpec.of_words up x (cell ∘ host) hs rect keysFit positionsFit keys values mem dest result

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnTileItemFits

/-! # Address and width bounds of positive frozen tile operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t
local notation "lane" => groupedLane G V hV groups copies count
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0335 (tile_room)
local notation "room" => tile_room G hV
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) (BlockHosts.groupOwner (N := FineView.layout N lane) (V := V) h)
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {σ : Type*} {W : ℕ} (f : Inputs σ (groups*V) (old+4*(R+1)*V) ((R+1)*V) W)
    (x : σ → Bool) (owner : N.Site → ℕ)

variable (v : N.Site) (a : Attached N v) (i : Fin copies)
local notation "u" => (tm).symm (a.val.1,i)
local notation "runspec" => TileRuns.Run R r w₀ link g u a.val.2.val
local notation "readAt" => copyRead G hV count N h hg oldEdge oldPort edge port v a i
local notation "fr" => fragment G hV count N h hg oldEdge oldPort edge port v a i
local notation "itemAt" => item count u a.val.2 old hg small room


/-- The enabled public operands fit the word width whenever the two true site inputs fit. -/
theorem tileItem_fits (cols : TileColumns G hV count N h hg small oldEdge oldPort f x owner)
    (q : runspec) (pos : 0 < q.width) (oldFit : incoming N v < 2^W) (newFit : incoming out v < 2^W) :
    f.Fits x (itemAt q) := by
  have team := (tm).apply_symm_apply (a.val.1,i)
  have oldSlot := cols.original v a
  have endOld := portEnd_le N oldEdge oldPort v a
  change portStart N oldEdge oldPort v a+copies*g ≤ incoming N v at endOld
  have nextCopy := Nat.mul_le_mul_right g (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at nextCopy
  have fit := q.fit
  have low : q.first < g := by omega
  have target := tile_source G hV count N h hg small oldEdge oldPort f x owner v a i cols q pos
  refine ⟨?_,?_,?_⟩
  · simp only [item,team,Prod.mk.eta,oldSlot]
    omega
  · change q.width < 2^W
    omega
  · intro e he
    rw [he,Option.map_some] at target
    change some _ = (if h : q.first<g then (readAt ⟨q.first,h⟩).map Fin.val else none) at target
    rw [dite_eq_left low] at target
    cases re : readAt ⟨q.first,low⟩ with
    | none => rw [re] at target; contradiction
    | some j =>
      rw [re,Option.map_some,Option.some.injEq] at target
      exact target ▸ j.isLt.trans newFit

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnTileViews

/-! # Real singleton incidence columns for the six tile fragment slots

The two public site-local address scans run on the shared previous and
sewn endpoint columns. The owner is read through the old port pointer,
including zero extension to the common scalar width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.Tile

open CellAddressCircuit CellAddressViews Inherited Crossing ParseBatchSort VPVNP.VerifierNetwork

variable {γ σ τ : Type*} [Fintype γ] [Fintype σ] [Fintype τ]
variable {s old p m n C C' d d' k k' w : ℕ}

/-- Shared upstream pins followed by the two virtual singleton-cell view tables. -/
abbrev Banks (γ : Type*) (s old p m n w : ℕ) :=
  γ ⊕ ((View s old p s × Fin w) ⊕ (View s m n s × Fin w))

variable (F : Fields s old p C d k w σ) (B : Fields s m n C' d' k' w τ)
variable (oldPin : σ → γ) (newPin : τ → γ)

/-- Gather both virtual singleton-cell passes on the same shared upstream pins. -/
noncomputable def physicalBase : Frame γ (Banks γ s old p m n w) :=
  (parallelFrame ((Views.frame F).subst (Frame.initial oldPin)) ((Views.frame B).subst (Frame.initial newPin))).withInput

/-- Actual physical sources of the four frozen fragment words. -/
def physicalFields (hd : d≤w) (zero : γ) : Inputs (Banks γ s old p m n w) p m n w where
  owner a j := .inl (widthPins hd zero (oldPin ∘ F.ptr (.inr a)) j)
  oldStart a j := .inr (.inl (.inl (.inr a),j))
  newStart e j := .inr (.inr (.inl e,j))

/-- The old owner word on the actual joined input. -/
theorem physical_owner (hd : d≤w) (zero : γ) (x : γ → Bool) (hz : x zero=false) (a : Fin p) :
    value ((physicalBase F B oldPin newPin).eval x ∘ (physicalFields (m:=m) (n:=n) F oldPin hd zero).owner a) =
      value (x ∘ oldPin ∘ F.ptr (.inr a)) := by
  have e : ((physicalBase F B oldPin newPin).eval x ∘ (physicalFields (m:=m) (n:=n) F oldPin hd zero).owner a) =
      x ∘ widthPins hd zero (oldPin ∘ F.ptr (.inr a)) := by funext j; simp [physicalFields,physicalBase]
  rw [e,widthPins_value hd zero _ x hz]

/-- The old slot is an address in the original site's one-copy slab. -/
theorem physical_oldStart (hd : d≤w) (zero : γ) (x : γ → Bool) (a : Fin p) :
    value ((physicalBase F B oldPin newPin).eval x ∘ (physicalFields (m:=m) (n:=n) F oldPin hd zero).oldStart a) =
      value (fun j => (Views.frame F).eval (x ∘ oldPin) (.inl (.inr a),j)) := by
  apply congrArg value
  funext j
  simp [physicalBase,physicalFields,Frame.subst_eval]
  rw [show (Frame.initial oldPin).eval x = x ∘ oldPin from funext (Frame.initial_eval oldPin x)]

/-- Every chosen new source uses its true singleton-cell incidence column. -/
theorem physical_newStart (hd : d≤w) (zero : γ) (x : γ → Bool) (e : End m n) :
    value ((physicalBase F B oldPin newPin).eval x ∘ (physicalFields (m:=m) (n:=n) F oldPin hd zero).newStart e) =
      value (fun j => (Views.frame B).eval (x ∘ newPin) (.inl e,j)) := by
  apply congrArg value
  funext j
  simp [physicalBase,physicalFields,Frame.subst_eval]
  rw [show (Frame.initial newPin).eval x = x ∘ newPin from funext (Frame.initial_eval newPin x)]

/-- The complete source of frozen tile fragments after the common geometry
state. Old and new coordinate fields may be wired to different subbanks. -/
noncomputable def physicalFrame {slots : ℕ} (hd : d≤w) (zero : γ) (rows : Fin slots → Option (Item p m n)) :
    Frame γ (Pin slots w) :=
  (frame (physicalFields F oldPin hd zero) rows).subst (physicalBase F B oldPin newPin)

theorem physicalFrame_eval {slots : ℕ} (hd : d≤w) (zero : γ) (rows : Fin slots → Option (Item p m n))
    (x : γ → Bool) :
    (physicalFrame F B oldPin newPin hd zero rows).eval x =
      (frame (physicalFields F oldPin hd zero) rows).eval ((physicalBase F B oldPin newPin).eval x) :=
  funext (Frame.subst_eval _ _ x)

/-- Both public singleton scans are shared across all tile slots. -/
theorem physicalFrame_size {slots : ℕ} (hd : d≤w) (zero : γ) (rows : Fin slots → Option (Item p m n)) :
    (physicalFrame F B oldPin newPin hd zero rows).size ≤
      (Views.frame F).size+(Views.frame B).size+slots*(2+4*w)*(16*w+22) := by
  simp only [physicalFrame,Frame.subst_size,physicalBase,Frame.withInput_size,parallelFrame_size,Frame.initial_size,zero_add]
  have bound := frame_size (physicalFields F oldPin hd zero) rows
  omega

/-- Exactly the genuine positive intervals survive the fixed rectangle. -/
theorem physicalFrame_active {slots : ℕ} (hd : d≤w) (zero : γ) (rows : Fin slots → Option (Item p m n))
    (x : γ → Bool) (i : Fin slots) :
    active ((physicalFrame F B oldPin newPin hd zero rows).eval x) i = true ↔ ∃ a, rows i=some a ∧ 0<a.span := by
  rw [physicalFrame_eval,active_iff]

/-- A populated physical row reads the parsed data of its actual input banks. -/
theorem physicalFrame_parse {slots : ℕ} (hd : d≤w) (zero : γ) (rows : Fin slots → Option (Item p m n))
    (x : γ → Bool) {i : Fin slots} {a : Item p m n} (row : rows i=some a)
    (fits : (physicalFields F oldPin hd zero).Fits ((physicalBase F B oldPin newPin).eval x) a) :
    parse ((physicalFrame F B oldPin newPin hd zero rows).eval x) i =
      (physicalFields F oldPin hd zero).parsed ((physicalBase F B oldPin newPin).eval x) a := by
  rw [physicalFrame_eval]
  exact parse_eq _ _ _ row fits

end Packing.SewnField.Fragment.Tile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnFragmentOwners

/-! # Real owners of the joined exterior fragment passes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork (Frame)

/-- Every enabled descriptor in the published array is the parse of an occupied slot. -/
theorem exists_slot_of_mem {n w : ℕ} {x : Pin n w → Bool} {p : Parsed} (hp : p ∈ list x) :
    ∃ i, active x i = true ∧ parse x i = p := by
  obtain ⟨i,_,eq⟩ := List.mem_filterMap.mp hp
  cases live : active x i <;> simp [live] at eq
  exact ⟨i,live,eq⟩

/-- The two physical operand arrays share the same named site keys. -/
theorem joinFrame_owners {σ V : Type} [Fintype σ] {n m w : ℕ} (left : Frame σ (Pin n w))
    (right : Frame σ (Pin m w)) (x : σ → Bool) (key : V → ℕ)
    (h₁ : ∀ p ∈ list (left.eval x), ∃ v, p.site=key v) (h₂ : ∀ p ∈ list (right.eval x), ∃ v, p.site=key v) :
    ∀ p ∈ list ((joinFrame left right).eval x), ∃ v, p.site=key v := by
  rw [joinFrame_list]
  intro p hp
  exact (List.mem_append.mp hp).elim (h₁ p) (h₂ p)

end Packing.SewnField.Fragment

namespace Packing.SewnField.WireFragments

open Crossing CellAddressCircuit CellAddressPhysical ParseBatchSort Inherited
open scoped Classical

variable {D s m n M N C k w : ℕ} {A σ τ : Type} [Fintype A] [Fintype σ] [Fintype τ]
    {bits : A → ℕ} (L : Network D A bits) (siteID : L.Site ↪ Fin s) (edgeID : L.Edge ↪ Fin m) (portID : A ↪ Fin n)
variable (F : Fields s m n C w k w σ) (B : Fields s M N C w k w τ) (old : σ → τ)
    (present : Fin m → σ) (retained : Fin m → Fin M) (x : τ → Bool)

omit [Fintype A] in
/-- An enabled wire fragment's owner is the true old source or destination site; a
self-loop supplies just its source-end occurrence. This uses only the old incidence scan. -/
theorem owners (beforeOK : Views.EndpointData L F siteID edgeID portID (x ∘ old))
    (occupied : ∀ i, x (old (present i)) = true ↔ i ∈ Set.range edgeID) :
    ∀ a ∈ Fragment.list ((frame F B old present retained).eval x), ∃ v, a.site = (F.sites (siteID v)).val := by
  intro a ha
  obtain ⟨i,live,rfl⟩ := Fragment.exists_slot_of_mem ha
  obtain ⟨⟨v,⟨e,_⟩⟩,rfl⟩ := (active_range L edgeID F B old present retained siteID portID x beforeOK occupied i).mp live
  refine ⟨v,?_⟩
  rw [index,frame_parse]
  by_cases src : L.src e.val=v
  · simpa only [src,decide_true,Layer.edgeEnd,ite_true,Function.comp_def] using
      (beforeOK.src e.val).trans (congrArg (fun u => (F.sites (siteID u)).val) src)
  · simpa only [decide_eq_false src,Layer.edgeEnd,Bool.false_eq_true,ite_false,Function.comp_def] using
      (beforeOK.dst e.val).trans (congrArg (fun u => (F.sites (siteID u)).val) (e.property.resolve_left src))

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnWireImage

/-! # Exact physical cable intervals in the actual exterior-sewn directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open Crossing Inherited CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open scoped Classical

variable {D s m n C k w : ℕ} {A : Type} [Fintype A] {bits : A → ℕ} (L : Network D A bits)
variable (siteID : L.Site ↪ Fin s) (edgeID : L.Edge ↪ Fin m) (portID : A ↪ Fin n)
variable {σ : Type} [Fintype σ] (F : Fields s m n C w k w σ) (p : Params) (name : ℕ → ℕ → ℕ)
variable (present : Fin m → σ)

/-- The stable appended cable rectangle begins after all retained cable slots. -/
def retainedRow (m extra : ℕ) (i : Fin m) : Fin (m+extra) := finSumFinEquiv (.inl i : Fin m ⊕ Fin extra)

/-- The public four-word fragment rows on the concrete pre-sew and appended post-sew fields. -/
noncomputable def sewnFrame : Frame (σ ⊕ Bool) (Fragment.Pin (2*m) w) :=
  frame F (FieldExport.fields F p name) Sum.inl present (retainedRow m p.slots)

variable (hp : p.Valid) {P : Type} (lane : P ↪ Σ a, Fin (bits a))
variable {physical : PublicPort p.R p.processors p.literal p.link ≃ P}
variable (hosts : BlockHosts (FineView.layout L lane) physical p.g)
variable (x : σ ⊕ Bool → Bool)
variable (pre : Views.EndpointData L F siteID edgeID portID (x ∘ Sum.inl))
variable (post : Views.EndpointData (finalLayout p hosts) (FieldExport.fields F p name)
    siteID (mergedEdges p hp edgeID) finProdFinEquiv.toEmbedding x)
variable (oldFit : ∀ v, incoming L v < 2^w) (newFit : ∀ v, incoming (finalLayout p hosts) v < 2^w)

local notation3 (prettyPrint := false) "interval" => wireInterval L lane hosts.bundle (fun _ : FreeBlock p.R p.sites => p.g)
  hosts.groupOwner edgeID portID (mergedEdges p hp edgeID) finProdFinEquiv.toEmbedding

include pre post oldFit newFit in
/-- At its genuine row the decoded fragment is exactly the old cable's affine interval,
with the source ordinal taken at the same site's new sparse cable slot. -/
theorem sewn_parse (v : L.Site) (z : Incident L v) :
    Fragment.parse ((sewnFrame F p name present).eval x) (ordinal (edgeID z.val,decide (L.src z.val=v))) =
      ⟨(F.sites (siteID v)).val,interval v z⟩ := by
  let src := decide (L.src z.val=v)
  let output := finalLayout p hosts
  let rows := mergedEdges p hp edgeID
  let newWire : Incident output v := ⟨.inl z.val,z.property⟩
  have oldStart := Views.incident_value L F siteID edgeID portID pre oldFit v z
  have newStart := Views.incident_value output (FieldExport.fields F p name) siteID rows finProdFinEquiv.toEmbedding
    post newFit v newWire
  have owner : value ((x ∘ Sum.inl) ∘ F.ptr (Layer.edgeEnd (edgeID z.val) src)) = (F.sites (siteID v)).val := by
    by_cases h : L.src z.val=v
    · simpa only [src,h,decide_true,Layer.edgeEnd,ite_true] using (pre.src z.val).trans (congrArg (fun u => (F.sites (siteID u)).val) h)
    · simpa only [src,h,decide_false,Layer.edgeEnd,Bool.false_eq_true,ite_false] using (pre.dst z.val).trans
        (congrArg (fun u => (F.sites (siteID u)).val) (z.property.resolve_left h))
  have moved : rows newWire.val = retainedRow m p.slots (edgeID z.val) := rfl
  change value (fun j => (Views.frame (FieldExport.fields F p name)).eval x
    (.inl (Layer.edgeEnd (rows newWire.val) src),j)) = wireStart output rows finProdFinEquiv.toEmbedding v newWire at newStart
  rw [moved] at newStart
  rw [sewnFrame,frame_parse]
  change Fragment.Parsed.mk (value ((x ∘ Sum.inl) ∘ F.ptr (Layer.edgeEnd (edgeID z.val) src)))
    ⟨value (fun j => (Views.frame F).eval (x ∘ Sum.inl) (.inl (Layer.edgeEnd (edgeID z.val) src),j)),
     value ((x ∘ Sum.inl) ∘ F.edgeWidth (edgeID z.val)),some (value (fun j => (Views.frame (FieldExport.fields F p name)).eval x
      (.inl (Layer.edgeEnd (retainedRow m p.slots (edgeID z.val)) src),j)))⟩ = _
  rw [owner,oldStart,pre.edge,newStart]
  rfl

private theorem projected {n w : ℕ} (y : Fragment.Pin n w → Bool) (v : ℕ) :
    Fragment.siteRuns v (Fragment.list y) =
      ((List.finRange n).filter (fun i => Fragment.active y i && decide ((Fragment.parse y i).site=v))).map
        (fun i => (Fragment.parse y i).run) := by
  unfold Fragment.siteRuns Fragment.list
  induction List.finRange n with
  | nil => rfl
  | cons i l ih =>
    cases h : Fragment.active y i <;> by_cases hs : (Fragment.parse y i).site=v <;> simp [h,hs,ih]

variable (live : ∀ i, x (.inl (present i)) = true ↔ i ∈ Set.range edgeID)

include pre post oldFit newFit live in
/-- Filtering the actual enabled rows at one named site gives precisely its positive-width
old cable intervals in any duplicate-free enumeration of that site's true incident cables. -/
theorem sewn_siteRuns (v : L.Site) (wires : List (Incident L v)) (nodup : wires.Nodup)
    (all : ∀ z, z ∈ wires) :
    (Fragment.siteRuns (F.sites (siteID v)).val (Fragment.list ((sewnFrame F p name present).eval x))).Perm
      ((wires.filter (fun z => decide (0<L.width z.val))).map (interval v)) := by
  let y := (sewnFrame F p name present).eval x
  let owner := (F.sites (siteID v)).val
  let key (z : Incident L v) := ordinal (edgeID z.val,decide (L.src z.val=v))
  let on := (List.finRange (2*m)).filter (fun i => Fragment.active y i && decide ((Fragment.parse y i).site=owner))
  let pos := wires.filter fun z => decide (0<L.width z.val)
  have unique : Function.Injective key := fun a b h => Subtype.ext (edgeID.injective (congrArg Prod.fst (ordinal.injective h)))
  have enabled := active_range L edgeID F (FieldExport.fields F p name) Sum.inl present (retainedRow m p.slots)
    siteID portID x pre live
  have parse := sewn_parse L siteID edgeID portID F p name present hp lane hosts x pre post oldFit newFit
  have mem (i) : i ∈ on ↔ i ∈ pos.map key := by
    simp only [on,List.mem_filter,List.mem_finRange,true_and,Bool.and_eq_true,decide_eq_true_eq,List.mem_map,pos]
    constructor
    · rintro ⟨h,here⟩
      obtain ⟨⟨u,⟨z,hz⟩⟩,rfl⟩ := (enabled i).mp h
      have pz := parse u z
      have he : (F.sites (siteID u)).val = owner := (congrArg Fragment.Parsed.site pz).symm.trans here
      have eq : u=v := siteID.injective (F.sites.injective (Fin.ext he))
      subst u
      exact ⟨z,⟨all z,hz⟩,rfl⟩
    · rintro ⟨z,⟨_,hz⟩,rfl⟩
      exact ⟨(enabled (key z)).mpr ⟨⟨v,⟨z,hz⟩⟩,rfl⟩,congrArg Fragment.Parsed.site (parse v z)⟩
  have eq := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) ((nodup.filter _).map unique)).mpr mem
  rw [projected]
  change (on.map (fun i => (Fragment.parse y i).run)).Perm (pos.map (interval v))
  have out := eq.map fun i => (Fragment.parse y i).run
  rw [List.map_map] at out
  exact out.trans (List.Perm.of_eq (List.map_congr_left fun z _ => congrArg Fragment.Parsed.run (parse v z)))

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnFragmentOwnerBounds

/-! # Attained owners and exclusive address bounds of the sparse sewing stream

Every enabled raw fragment is read from its site's partial map. Sorting drops empty
fragments. A merge carries the left owner and the exclusive endpoints of its continuing
right fragment, so every emitted interval has a real site and both ends fit the word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0305 (coalesce_sites)

variable {V : Type*} {w n : ℕ}

/-- The enable flag identifies an actual member of the decoded chronological list. -/
theorem active_mem {x : Pin n w → Bool} {i : Fin n} (live : active x i = true) : parse x i ∈ list x := by
  apply List.mem_filterMap.mpr
  exact ⟨i,List.mem_finRange i,by simp [live]⟩

/-- A fragment in the global array occurs at its owner without changing any interval fields. -/
theorem mem_at_owner {L : List Parsed} {a : Parsed} (ha : a ∈ L) {v : ℕ} (owner : a.site=v) :
    a.run ∈ siteRuns v L := by
  apply List.mem_filterMap.mpr
  exact ⟨a,ha,by simp [owner]⟩

/-- Each merged owner was already present in the original stream. The selected witness is
an actual input occurrence; the merged interval itself may be wider than that occurrence. -/
theorem coalesce_owner {L : List Parsed} {r : Parsed} (hr : r ∈ coalesce L) :
    ∃ a ∈ L, a.site = r.site := by
  have mem := (coalesce_sites L).subset (List.mem_map.mpr ⟨r,hr,rfl⟩)
  exact List.mem_map.mp mem

/-- The two exclusive addresses used by the comparison circuit fit whenever this true
owner's old and new incidence extents fit the word. This also applies to zero-width rows. -/
theorem fits_at_owner {L : List Parsed} {a : Parsed} (ha : a ∈ L) {key old next : ℕ}
    (owner : a.site = key) {read : Fin old → Option (Fin next)}
    (cover : Covers (siteRuns key L) read) (oldRoom : old < 2^w) (newRoom : next < 2^w) : a.Fits w := by
  have mem := mem_at_owner ha owner
  exact ⟨(cover.oldFit _ mem).trans_lt oldRoom,fun j hj => (cover.newFit _ mem j hj).trans_lt newRoom⟩

variable (key : V → ℕ) (old next : V → ℕ) (read : ∀ v, Fin (old v) → Option (Fin (next v)))

/-- Pointwise fit for all enabled raw occurrences, extracted from the true per-site covers. -/
theorem raw_fits {L : List Parsed} (owned : ∀ a ∈ L, ∃ v, a.site=key v)
    (cover : ∀ v, Covers (siteRuns (key v) L) (read v))
    (oldRoom : ∀ v, old v < 2^w) (newRoom : ∀ v, next v < 2^w) :
    ∀ a ∈ L, a.Fits w := by
  intro a ha
  obtain ⟨v,hv⟩ := owned a ha
  exact fits_at_owner ha hv (cover v) (oldRoom v) (newRoom v)

/-- The actual sorter exposes a positive input witness for every coalesced owner's word,
and the exclusive ends of its merged interval fit the public word width. Only the retained
positive raw fragments need valid owner keys and bounds. -/
theorem Sorted.coalesced_owner_fits {x y : Pin n w → Bool} (h : Sorted x y)
    (owned : ∀ a ∈ list x, 0 < a.run.width → ∃ v, a.site=key v)
    (fit : ∀ a ∈ list x, 0 < a.run.width → a.Fits w) {r : Parsed} (hr : r ∈ coalesce (list y)) :
    (∃ a ∈ list x, 0<a.run.width ∧ a.site=r.site) ∧ (∃ v, r.site=key v) ∧ r.Fits w := by
  have real {a : Parsed} (ha : a ∈ list y) : a ∈ list x ∧ 0 < a.run.width := by
    obtain ⟨mem,on⟩ := List.mem_filter.mp (h.perm.subset ha)
    exact ⟨mem,of_decide_eq_true on⟩
  obtain ⟨a,ha,site⟩ := coalesce_owner hr
  have src := real ha
  obtain ⟨v,hv⟩ := owned a src.1 src.2
  exact ⟨⟨a,src.1,src.2,site⟩,⟨v,site.symm.trans hv⟩,coalesce_fits (fun p hp => fit p (real hp).1 (real hp).2) r hr⟩

/-- A sorted stream produced from complete physical covers needs no separate arithmetic
or owner assumptions on its coalesced output. -/
theorem Sorted.covered_owner_fits {x y : Pin n w → Bool} (h : Sorted x y)
    (owned : ∀ a ∈ list x, ∃ v, a.site=key v)
    (cover : ∀ v, Covers (siteRuns (key v) (list x)) (read v))
    (oldRoom : ∀ v, old v < 2^w) (newRoom : ∀ v, next v < 2^w) {r : Parsed}
    (hr : r ∈ coalesce (list y)) : (∃ v, r.site=key v) ∧ r.Fits w :=
  (h.coalesced_owner_fits key (fun a ha _ => owned a ha)
    (fun a ha _ => raw_fits key old next read owned cover oldRoom newRoom a ha) hr).2

/-- Every enabled row of the actual sort/merge frame is owned by a genuine site and
contains two valid exclusive addresses. This is the owner condition consumed by the
frozen-tape image at the sewn state. -/
theorem maximal_active_owner_fits (x : Pin n w → Bool)
    (owned : ∀ a ∈ list x, ∃ v, a.site=key v)
    (cover : ∀ v, Covers (siteRuns (key v) (list x)) (read v))
    (oldRoom : ∀ v, old v < 2^w) (newRoom : ∀ v, next v < 2^w) (i : Fin n)
    (live : active ((maximal n w).eval x) i = true) :
    let r := parse ((maximal n w).eval x) i
    (∃ v, r.site=key v) ∧ r.Fits w := by
  intro r
  have fit := raw_fits key old next read owned cover oldRoom newRoom
  have member : r ∈ list ((maximal n w).eval x) := active_mem live
  rw [maximal_list x (fun a ha _ => fit a ha)] at member
  exact (sortedFrame_values x).covered_owner_fits key old next read owned cover oldRoom newRoom member

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomReportAcceptance

/-! # Exact acceptance of an original weighted box and its report supplement

The local native reader and the sparse use links accept precisely the original
fine guards on the completed work assignment and the public channel zero tests.
This statement treats every false use and every unused lane explicitly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "ord" => sourceOrder G channelID groupID v
local notation "fs" => GridBoxes.factors N cell v siteID edgeID portID rules
local notation "rows₀" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
local notation "s₀" => slab (H := H) (src := src) (dst := dst) N cell position width owner siteID edgeID portID v rules
local notation "birth" => born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "slice₀" => copyInput (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
local notation "padAddr" => channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
local notation "Pad" => publicPad N cell position pack width owner channelID groupID v

omit [Fintype C] in
private theorem namedPass (bank : ℕ → Bool) (boxes : List (List Factor)) (use : Port → Bool)
    (copies stride next cursor : ℕ) (i : Fin copies)
    (linksPass : ∀ r ∈ links 0 stride copies cursor (sidecar next fs), r.Valid boxes bank)
    (names : NamedAt bank use copies i.val cursor (sidecar next fs)) :
    (∀ f ∈ stage next fs, (f.observe bank (i.val*stride) i.val).isSome = true) ↔
      ∀ w : {u : N.Site // cell u = v}, (rules w).passes
        (fun l => bank (i.val*stride+(GridBoxes.lane N cell v edgeID portID w l).val)) use = true := by
  have hh := staged_grid_reads N cell v siteID edgeID portID rules bank boxes use 0 stride copies
    i.val next cursor i.isLt linksPass names
  simp only [Nat.zero_add] at hh
  let pred := fun (a : Option (Bool × Option ℕ)) => a.isSome = true
  have hp := congrArg (fun xs => ∀ x ∈ xs, pred x) hh
  simp only [List.forall_mem_map,pred,mem_siteList,forall_true_left] at hp
  rw [hp]
  apply forall_congr'
  intro w
  cases he : (rules w).passes (fun l => bank (i.val*stride+(GridBoxes.lane N cell v edgeID portID w l).val)) use <;>
    simp

/-- Reading the immutable staged factors at each physical offset is equivalent to
the intended original fine checks, provided the native use reports resolve the
actual names. All three classes of private wiring/padding factors are also tested. -/
theorem complete_acceptance (copies capFine capReport cursor : ℕ)
    (hf : GridBoxes.stride N cell v ≤ capFine) (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)
    (bank : ℕ → Bool) (boxes : List (List Factor)) (use : Fin copies → Port → Bool) :
    let s := s₀ capFine capReport hf hc
    let input := slice₀ copies s.stride bank
    let supp := ∀ r ∈ reportRows 0 s.orig capReport copies cursor fs, r.Valid boxes bank
    (∀ i : Fin copies, NamedAt bank (use i) copies i.val cursor (sidecar s.orig fs)) →
    (( ((birth copies capFine capReport).observe bank).isSome = true ∧ supp) ↔
      ((∀ i : Fin copies, s.Checks (fun k => bank (i.val*s.stride+k))
        (fun k => input i (fineIndex k)) (input i) (fun k => bank (cursor+k.val*copies+i.val))) ∧
       (∀ i : Fin copies, Pad (input i)) ∧
       ∀ (i : Fin copies) (w : {u : N.Site // cell u = v}), (rules w).passes
         (fun l => bank (i.val*s.stride+(GridBoxes.lane N cell v edgeID portID w l).val)) (use i) = true)) := by
  intro s input supp names
  let box := rows₀ capFine capReport
  have hs : s.stride = bottomStride s.orig capReport := rfl
  have su : s.used = count fs := rfl
  have sc : s.capFine = capFine := rfl
  have hbase := BottomRepeat.bornWith_accepts G channelID groupID v copies capFine s.stride box bank
  have ht := public_ties_iff (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID
    v copies capFine s.stride [box] bank
  have hl (h : supp) : ∀ r ∈ links 0 s.stride copies cursor (sidecar s.orig fs), r.Valid boxes bank := by
    rw [hs]
    exact fun r hr => h r (List.mem_append_left _ hr)
  have hn (h : supp) (i : Fin copies) := namedPass N cell siteID edgeID portID v rules bank boxes (use i)
    copies s.stride s.orig cursor i (hl h) (names i)
  have pd (i : Fin copies)
      (hpub : ∀ j : Fin (incoming G v), bank (i.val*s.stride+capFine+j.val) = input i j) :
      (∀ f ∈ GridPadding.factors pack v (padAddr capFine), (f.observe bank (i.val*s.stride) i.val).isSome = true) ↔
        Pad (input i) := by
    rw [← List.all_eq_true]
    apply GridPadding.factors_pass
    intro l
    simpa only [channelAddress,Nat.add_assoc] using hpub (ord (.inl ⟨l.1,l.2⟩))
  constructor
  · rintro ⟨ok,h⟩
    have hb := hbase.mp ok
    have hp := ht.mp hb.1
    refine ⟨fun i => accepted_checks N cell position pack width owner lane aligned siteID edgeID portID
      channelID groupID v rules copies capFine capReport cursor hf hc bank boxes i ok h,?_,?_⟩
    · intro i
      apply (pd i (hp i)).mp
      intro f hm
      exact hb.2 i i.isLt f (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hm)))
    · intro i
      apply (hn h i).mp
      intro f hm
      exact hb.2 i i.isLt f (List.mem_append_left _ (List.mem_append_left _ hm))
  · rintro ⟨checks,hpad,hfine⟩
    have hp (i : Fin copies) (j : Fin (incoming G v)) : bank (i.val*s.stride+capFine+j.val) = input i j := by
      simpa only [sc,Nat.add_assoc] using (checks i).2.2.1 j
    have h : supp := by
      apply (reportRows_valid bank boxes 0 s.orig capReport copies cursor fs s.reportFits).mpr
      intro i hi t htc
      by_cases hw : t < count fs
      · have hh := (checks ⟨i,hi⟩).2.2.2.1 ⟨t,hw⟩
        simpa only [stageValue,ite_eq_left hw,Nat.zero_add,hs,Nat.add_assoc] using hh
      · have htc' : t-count fs < capReport-count fs := by omega
        have hh := (checks ⟨i,hi⟩).2.2.2.2 (t-count fs) htc'
        have add : count fs+(t-count fs) = t := Nat.add_sub_of_le (Nat.le_of_not_lt hw)
        simpa only [stageValue,ite_eq_right hw,Nat.zero_add,hs,su,Nat.add_assoc,add] using hh
    refine ⟨hbase.mpr ⟨ht.mpr hp,?_⟩,h⟩
    intro i hi
    let c : Fin copies := ⟨i,hi⟩
    change ∀ f ∈ rows₀ capFine capReport, (f.observe bank (i*s.stride) i).isSome = true
    simp only [stored,wiring,List.forall_mem_append]
    refine ⟨⟨(hn h c).mpr (hfine c),⟨⟨?_,?_⟩,(pd c (hp c)).mpr (hpad c)⟩⟩,?_⟩
    · rw [← List.all_eq_true,fineTies_pass]
      intro j
      exact ((checks c).1 j).trans (by simpa only [Nat.add_assoc] using (hp c (fineIndex j)).symm)
    · rw [← List.all_eq_true,fineZeros_pass]
      exact (checks c).2.1
    · rw [← List.all_eq_true,reportZeros_pass]
      exact (checks c).2.2.2.2

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end
