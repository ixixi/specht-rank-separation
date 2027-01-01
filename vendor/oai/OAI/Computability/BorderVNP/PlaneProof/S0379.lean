module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0370
public import OAI.Computability.BorderVNP.PlaneProof.S0239
public import OAI.Computability.BorderVNP.PlaneProof.S0290
public import OAI.Computability.BorderVNP.PlaneProof.S0362
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0366
public import OAI.Computability.BorderVNP.PlaneProof.S0349
public import OAI.Computability.BorderVNP.PlaneProof.S0363
public import OAI.Computability.BorderVNP.PlaneProof.S0345
public import OAI.Computability.BorderVNP.PlaneProof.S0371
public import OAI.Computability.BorderVNP.PlaneProof.S0352
public import OAI.Computability.BorderVNP.PlaneProof.S0208
public import OAI.Computability.BorderVNP.PlaneProof.S0354
public import OAI.Computability.BorderVNP.PlaneProof.S0187
public import OAI.Computability.BorderVNP.PlaneProof.S0372

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeRouteWrittenRecords

/-! # The common routing table produced by the data and shared-row writers

The prefix consists of the populated delivery demands in directory order. The
suffix consists of the strictly increasing pairs of grouping symbols, in the
same triangular order as the native writer. The four scheduling columns are
independent of a team's local source and destination addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical RoutingISA RoutingISA.Transmission TeamContraction VPVNP.BurstRAM
open Packing.Directory (Row)

variable {q a R : ℕ}

/-- Rank by increasing upper endpoint and then lower endpoint, as in the physical suffix. -/
private def rank (p : Symbols q) : Fin (q.choose 2) :=
  ⟨p.val.2.val.choose 2+p.val.1.val,by
    have next := Nat.choose_le_choose 2 p.val.2.isLt
    rw [SharedRows.choose_succ_two] at next
    have lt : p.val.1.val < p.val.2.val := p.property
    omega⟩

private theorem rank_injective : Function.Injective (rank (q := q)) := by
  intro p r h
  have eqn : p.val.2.val.choose 2+p.val.1.val = r.val.2.val.choose 2+r.val.1.val := congrArg Fin.val h
  have hp : p.val.1.val < p.val.2.val := p.property
  have hr : r.val.1.val < r.val.2.val := r.property
  have right : p.val.2.val = r.val.2.val := by
    rcases lt_trichotomy p.val.2.val r.val.2.val with hl|he|hg
    · have next := Nat.choose_le_choose 2 hl
      rw [SharedRows.choose_succ_two] at next
      omega
    · exact he
    · have next := Nat.choose_le_choose 2 hg
      rw [SharedRows.choose_succ_two] at next
      omega
  rw [right] at eqn
  exact Subtype.ext (Prod.ext (Fin.ext (Nat.add_left_cancel eqn)) (Fin.ext right))

/-- Public ordinals of the two consecutive types of records. -/
noncomputable def ordinal (dataCount q : ℕ) :
    Fin dataCount ⊕ Symbols q ≃ Fin (dataCount+q.choose 2) :=
  let pairs := Equiv.ofBijective (rank (q := q)) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨rank_injective,(Owned.card_symbols q).trans (Fintype.card_fin _).symm⟩)
  ((Equiv.refl _).sumCongr pairs).trans finSumFinEquiv

/-- Genuine data records retain the compact directory order. -/
theorem ordinal_data (count : ℕ) (i : Fin count) : (ordinal count q (.inl i)).val = i.val := rfl

/-- The shared ordinal is exactly the addressable triangular rank after the data prefix. -/
theorem ordinal_shared (count : ℕ) (p : Symbols q) :
    (ordinal count q (.inr p)).val = count+p.val.2.val.choose 2+p.val.1.val := by
  change count+(p.val.2.val.choose 2+p.val.1.val) = _
  omega

/-- The four common scheduling columns of one populated data row. -/
def dataRow (owner : ℕ → Fin (R+1)) (r : Row) : TableRow := ⟨1,r.team,(owner r.cell).val,r.width⟩

/-- A real shared row has the two greedy group owners and the full reserved length. -/
def sharedRow (blocks K h : ℕ) (D : LengthDeclaration a q) (group : Fin q → Fin (R+1)) (p : Symbols q) :
    TableRow := ⟨0,(group p.val.1).val,(group p.val.2).val,SharedRows.reserved blocks K h D p⟩

/-- Common semantic table at every physical team; ordinals beyond the published count are unused. -/
noncomputable def combinedRow (data : List Row) (owner : ℕ → Fin (R+1)) (blocks K h : ℕ)
    (D : LengthDeclaration a q) (group : Fin q → Fin (R+1)) (i : ℕ) : TableRow :=
  if hi : i < data.length+q.choose 2 then
    ((ordinal data.length q).symm ⟨i,hi⟩).elim (fun k => dataRow owner data[k.val]) (sharedRow blocks K h D group)
  else ⟨0,0,0,0⟩

variable (data : List Row) (owner : ℕ → Fin (R+1)) (blocks K h : ℕ)
variable (D : LengthDeclaration a q) (group : Fin q → Fin (R+1))

private theorem atOrdinal (e : Fin data.length ⊕ Symbols q) :
    combinedRow data owner blocks K h D group (ordinal data.length q e).val =
      e.elim (fun i => dataRow owner data[i.val]) (sharedRow blocks K h D group) := by
  simp only [combinedRow,dite_eq_left (ordinal data.length q e).isLt,Fin.eta,Equiv.symm_apply_apply]

/-- At a populated prefix position the semantic table reads its actual data row. -/
theorem data_at (i : Fin data.length) :
    combinedRow data owner blocks K h D group i.val = dataRow owner data[i.val] :=
  atOrdinal data owner blocks K h D group (.inl i)

/-- At a native shared suffix position the semantic table reads exactly that symbol pair. -/
theorem shared_at (g : SharedRows.Layout) (count : g.dataCount = data.length) (p : Symbols q) :
    combinedRow data owner blocks K h D group (g.rowIndex p.val.1 p.val.2) = sharedRow blocks K h D group p := by
  rw [SharedRows.Layout.rowIndex,count,← ordinal_shared data.length p]
  exact atOrdinal data owner blocks K h D group (.inr p)

/-- The native scheduler's total width consists exactly of the populated data
widths and one reserved list per strict symbol pair, including co-owned rows. -/
theorem sum_width :
    (∑ i ∈ Finset.range (data.length+q.choose 2), (combinedRow data owner blocks K h D group i).width) =
      (∑ i : Fin data.length, data[i.val].width) + ∑ p : Symbols q, SharedRows.reserved blocks K h D p := by
  let f (e : Fin data.length ⊕ Symbols q) :=
    (e.elim (fun i => dataRow owner data[i.val]) (sharedRow blocks K h D group)).width
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ e, f e := ((ordinal data.length q).sum_comp _).symm.trans
      (Finset.sum_congr rfl fun e _ => congrArg TableRow.width (atOrdinal data owner blocks K h D group e))
    _ = _ := Fintype.sum_sum_type f

/-- The complete post-state of the data writer and appended shared writer has all
four common scheduler columns, including their exact physical widths. -/
theorem recordsMatch_of_writers {w : ℕ} (tab : TableLayout) (g : SharedRows.Layout) (emit : DataWriter.Layout)
    (pub : Arg → Word w) (m : Memory w) (before : ℕ → ℕ)
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) before)
    (frame : SymbolFrame g (readings (DataWriter.publish emit pub m)) blocks K h D group)
    (frameBase : g.frame = (pub 0).val) (output : g.records = emit.output) (sched : tab.records = emit.output)
    (count : g.dataCount = emit.count) (dataCount : data.length = emit.count)
    (total : tab.count = g.dataCount+g.groups.choose 2)
    (sep : (pub 0).val+13 < emit.output ∨ emit.output+emit.count*7 ≤ (pub 0).val+13)
    (raw : ∀ i : Fin data.length, DataWriter.demandAt (readings m) (emit.input+i.val*7) = data[i.val])
    (fitted : ∀ i : Fin data.length, ∀ x ∈ DataWriter.record emit (readings m) data[i.val], x < 2^w)
    (owners : ∀ i : Fin data.length, readings m (emit.owners+data[i.val].cell*2) = (owner data[i.val].cell).val) :
    tab.recordsMatch (combinedRow data owner blocks K h D group) before := by
  have gCount := count.trans dataCount.symm
  have size : tab.count = data.length+q.choose 2 := by rw [total,gCount,frame.groups]
  intro k hk
  let ord : Fin (data.length+q.choose 2) := ⟨k,size ▸ hk⟩
  obtain ⟨key,keyEq⟩ := (ordinal data.length q).surjective ord
  have ind : (ordinal data.length q key).val = k := congrArg Fin.val keyEq
  cases key with
  | inl i =>
    change i.val = k at ind
    subst k
    rw [data_at]
    have field (j : Fin 7) := DataWriter.retained_record emit pub m shared frameBase output count sep
      (dataCount ▸ i.isLt) (raw i) (fitted i) j
    simp only [sched,Nat.mul_comm 7 i.val,Nat.add_comm (i.val*7) emit.output]
    refine ⟨?_,?_,?_,?_⟩
    · simpa [DataWriter.record,dataRow] using field 0
    · exact field 1
    · exact (field 2).trans (owners i)
    · exact field 3
  | inr p =>
    have ki : g.rowIndex p.val.1 p.val.2 = k := by rw [SharedRows.Layout.rowIndex,gCount,← ordinal_shared]; exact ind
    rw [← ki]
    rw [shared_at data owner blocks K h D group g gCount p]
    have field (j : Fin 7) := shared.rows p.val.2.val (frame.groups ▸ p.val.2.isLt) p.val.1.val p.property j
    have addr : 7*g.rowIndex p.val.1 p.val.2+tab.records = g.address (g.rowIndex p.val.1 p.val.2) := by
      rw [SharedRows.Layout.address,sched,output,Nat.add_comm]
    simp only [addr]
    refine ⟨?_,?_,?_,?_⟩
    · simpa [SharedRows.Layout.row,sharedRow] using field 0
    · exact (field 1).trans (frame.owners p.val.1)
    · exact (field 2).trans (frame.owners p.val.2)
    · exact (field 3).trans (frame.toDeclarationFields.width p)

/-- Valid source teams and the bound on the two physical volume sums furnish the
native scheduler's full `RowsFit` property. -/
theorem rowsFit {w : ℕ} (tab : TableLayout) (total : tab.count = data.length+q.choose 2)
    (teams : R+1 = tab.teams) (senders : ∀ i : Fin data.length, data[i.val].team < R+1)
    (room : (∑ i : Fin data.length, data[i.val].width) + (∑ p : Symbols q, SharedRows.reserved blocks K h D p) < 2^w) :
    tab.RowsFit w (combinedRow data owner blocks K h D group) := by
  constructor
  · intro k hk
    obtain ⟨key,keyEq⟩ := (ordinal data.length q).surjective (⟨k,total ▸ hk⟩ : Fin (data.length+q.choose 2))
    have hv : (ordinal data.length q key).val = k := congrArg Fin.val keyEq
    rw [← hv,atOrdinal]
    cases key with
    | inl i => exact ⟨by change 1 < 2; decide,teams ▸ senders i,teams ▸ (owner data[i.val].cell).isLt⟩
    | inr p => exact ⟨by change 0 < 2; decide,teams ▸ (group p.val.1).isLt,teams ▸ (group p.val.2).isLt⟩
  · rwa [total,sum_width]

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorTyped

/-! # Binding the actual sparse preparation postimage to the typed task initializer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellPacket CellPacketEncode

/-- The original descriptor stream, scratch arena, burst and call row are used by
the same initializer. Its two external operands now refer to the actual encoded buffer. -/
def Owned.typed (o : Owned) (l : Layout) (original : TypedBatch.Task) : TypedBatch.Task :=
  { original with cell := { original.cell with externalBase := o.dest l, external := o.field.bytes } }

/-- Every source of the true typed initializer except the separately produced
RLE external array. Includes the actual opaque original-site data. -/
def TypedSources (t : TypedBatch.Task) (a : ℕ) :=
  (t.cell.descriptorBase ≤ a ∧ a<t.cell.descriptorBase+3*t.cell.chunks.length) ∨
  ∃ c ∈ t.cell.chunks, c.base ≤ a ∧ a<c.endSource

/-- Numerically distinct result rows and compact intervals preserve every already
published field and every future initializer read. -/
structure Protected (l : Layout) (owned : ℕ → Owned) (original : ℕ → TypedBatch.Task) : Prop where
  scalar : ∀ i < l.count, ∀ j < l.count, ∀ k ∈ [0,1,4,5,6], (owned j).Outside l j (l.tasks+7*i+k)
  bytes : ∀ i < l.count, ∀ k < (owned i).field.bytes.length, ∀ j < l.count, j ≠ i → (owned j).Outside l j ((owned i).dest l+k)
  self : ∀ i < l.count, ∀ k < (owned i).field.bytes.length, let a := (owned i).dest l+k
    a ≠ l.tasks+7*i+2 ∧ a ≠ l.tasks+7*i+3 ∧ a ≠ l.counts+(owned i).global
  counter : ∀ i < l.count, l.counts+(owned i).global ≠ l.tasks+7*i+2 ∧ l.counts+(owned i).global ≠ l.tasks+7*i+3
  row : ∀ i < l.count, ∀ j < l.count, j ≠ i → ∀ k ∈ [2,3], (owned j).Outside l j (l.tasks+7*i+k)
  original : ∀ i < l.count, ∀ a, TypedSources (original i) a → ∀ j < l.count, (owned j).Outside l j a

variable {w : ℕ}

/-- Every initializer reads exactly its patched row and the physically staged
compact external data. The original geometrical descriptors and their opaque
body sources stay valid through the complete owning-team scan. -/
theorem stored_after (l : Layout) (owned : ℕ → Owned) (original : ℕ → TypedBatch.Task)
    (m mt : Memory w) (post : readings mt=written l owned (readings m) l.count) (safe : Protected l owned original)
    (i : ℕ) (hi : i<l.count) (row : (original i).Stored m l.tasks i)
    (desc : WordsAt (readings m) (original i).cell.descriptorBase (descriptors (original i).cell.chunks))
    (chunks : ∀ c ∈ (original i).cell.chunks, c.Stored (readings m)) :
    ((owned i).typed l (original i)).Stored mt l.tasks i ∧ ((owned i).typed l (original i)).cell.Stored mt := by
  let o := owned i
  let t := original i
  have keep (a : ℕ) (h : ∀ j < l.count, (owned j).Outside l j a) : readings mt a = readings m a := by
    rw [post]; exact written_preserve l owned (readings m) (i:=0) (Nat.zero_le _) _ (fun j _ hj => h j hj)
  have scalar (k : ℕ) (hk : k ∈ [0,1,4,5,6]) : readings mt (l.tasks+7*i+k) = readings m (l.tasks+7*i+k) :=
    keep _ (fun j hj => safe.scalar i hi j hj k hk)
  have later (a : ℕ) (h : ∀ j, i<j → j<l.count → (owned j).Outside l j a) :
      readings mt a = o.image l i (written l owned (readings m) i) a := by
    rw [post]; exact written_preserve l owned (readings m) (i:=i+1) hi a (fun j hj hlt => h j hj hlt)
  have newRow (k : ℕ) (hk : k ∈ [2,3]) := later (l.tasks+7*i+k) (fun j hj hlt => safe.row i hi j hlt hj.ne' k hk)
  have off := safe.counter i hi
  have ptr : readings mt (l.tasks+7*i+2) = o.dest l := by
    rw [newRow 2 (by decide),Owned.image,Function.update_of_ne off.1.symm,Function.update_of_ne (by omega),Function.update_self]
  have num : readings mt (l.tasks+7*i+3) = o.field.bytes.length := by
    rw [newRow 3 (by decide),Owned.image,Function.update_of_ne off.2.symm,Function.update_self]
  have source (a : ℕ) (h : TypedSources t a) := keep a (safe.original i hi a h)
  obtain ⟨a,b,_,_,d,e,f⟩ := row
  refine ⟨⟨(scalar 0 (by decide)).trans a,(scalar 1 (by decide)).trans b,ptr,num,
    (scalar 4 (by decide)).trans d,(scalar 5 (by decide)).trans e,(scalar 6 (by decide)).trans f⟩,
    ⟨?_,?_,?_⟩⟩
  · intro j
    change readings mt (t.cell.descriptorBase+j.val)=_
    have lt := j.isLt.trans_eq (descriptors_length t.cell.chunks)
    rw [source _ (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left lt _⟩)]
    exact desc j
  · intro c hc
    exact (chunks c hc).congr (fun a h₁ h₂ => source a (.inr ⟨c,hc,h₁,h₂⟩))
  · intro k hk
    have last := later (o.dest l+k) (fun j hj hlt => safe.bytes i hi k hk j hlt hj.ne')
    obtain ⟨d₁,d₂,d₃⟩ := safe.self i hi k hk
    change readings mt (o.dest l+k) = o.field.bytes[k].toNat
    rw [last,Owned.image,Function.update_of_ne d₃,Function.update_of_ne d₂,Function.update_of_ne d₁]
    exact putDigits_read _ _ _ ⟨k,hk⟩

/-- Replacing the two exterior operands supplies the same original private
directory and exactly the encoded suffix specified by the physical driver. -/
theorem Owned.typed_payload (o : Owned) (l : Layout) (t : TypedBatch.Task) (D : CellSparse.Directory) (p : ℕ)
    (packet : t.cell.packet=CellSparse.Packet.bits D p) :
    (o.typed l t).cell.payload = CellSparse.Packet.input D p o.field.bytes := by
  change envelope t.cell.packet o.field.bytes = _
  rw [packet]; rfl

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsRun

/-! # Native register and memory transitions of finite scalar report preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyCellReports
open TeamRAM

/-- Public pointers and uniform field alphabet/word width for this team. -/
structure Layout where
  /-- Address of the team frame. -/
  frame : ℕ
  /-- Pointer stored in frame word 92. -/
  control : ℕ
  /-- Beginning of the compact six-word owned-cell directory. -/
  headers : ℕ
  /-- Beginning of the two-word supplemental counters per global cell. -/
  counters : ℕ
  /-- Table of appended bit lengths by global cell ordinal. -/
  tails : ℕ
  /-- Number of scalar labels in the fixed finite field alphabet. -/
  scalars : ℕ
  /-- Number of little-endian bits reported per scalar. -/
  digits : ℕ

/-- The setup reads these actual frame words, including the true owned count
published before report preparation. -/
def Layout.Seed (l : Layout) (owned : ℕ) (m : ℕ → ℕ) : Prop :=
  m (l.frame+92)=l.control ∧ m (l.frame+90)=owned ∧ m (l.control+17)=l.headers ∧
  m (l.control+27)=l.scalars ∧ m (l.control+22)=l.digits ∧ m (l.control+14)=l.counters ∧
  m (l.control+7)=l.tails

/-- Registers retained across all subsequent cells and report guesses. -/
def Layout.Loaded (l : Layout) (r : Reg → ℕ) : Prop :=
  r 10=l.scalars ∧ r 11=l.digits ∧ r 13=l.counters ∧ r 14=l.tails

/-- Physical setup of the row loop. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (owned : ℕ) (ptr : (pub 0).val=l.frame) (seed : l.Seed owned (readings m))
    (frame : l.frame+92 < 2^w) (control : l.control+27 < 2^w) (room : l.headers+6*owned < 2^w) :
    ∃ es t, Runs pub mac setup s m es t m ∧ TraceOK es [] es.length ∧ traceCost es ≤ setup.slots ∧
      l.Loaded (readings t) ∧ (t 0).val=l.headers ∧ (t 1).val=l.headers+6*owned := by
  obtain ⟨hc,ho,hh,hs,hd,hct,ht⟩ := seed
  simp only [readings] at hc ho hh hs hd hct ht
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [setup,readControl,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,addressOp,readings,ptr,hc,ho,hh]
    omega
  obtain ⟨es,t,run,cost,st⟩ := setup.runReadOnly pub mac m s safe
  have quiet := run.unsigned_events (by decide : setup.unsigned=true)
  have trace : TraceOK es [] es.length :=
    ⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (quiet e he).1,fun e he => (quiet e he).2⟩
  refine ⟨es,t,run,trace,cost,?_⟩
  change l.Loaded (readings t) ∧ readings t 0=_ ∧ readings t 1=_
  rw [st]
  simp (config := {decide := true}) [setup,readControl,readFrame,Code.block,Code.evalNat,Function.update,
    addressOp,readings,ptr,hc,ho,hh,hs,hd,hct,ht,Layout.Loaded,Nat.mul_comm 6]

/-- The three header fields read by this stage and the bits chosen at this row. -/
structure Row where
  /-- Global cell ordinal in the current compact header. -/
  number : ℕ
  /-- Physical beginning of this cell’s supplied bit array. -/
  base : ℕ
  /-- Length of the already delivered boundary before the reports. -/
  canonical : ℕ
  /-- Actual fresh report bits in chronological order. -/
  bits : List Bool

/-- Start of the actual reported-bit interval in the supplied bank. -/
def Row.start (r : Row) := r.base+r.canonical

/-- Only the first three words of the six-word public header are read. -/
def Row.Stored (r : Row) (p : ℕ) (m : ℕ → ℕ) : Prop := m p=r.number ∧ m (p+1)=r.base ∧ m (p+2)=r.canonical

/-- All scratch arithmetic and addressed words of a single row are in the machine range. -/
def Row.Fits (r : Row) (l : Layout) (w p : ℕ) : Prop :=
  p+6 < 2^w ∧ r.start+r.bits.length < 2^w ∧ l.counters+2*r.number+1 < 2^w ∧
  l.tails+r.number < 2^w ∧ r.bits.length=l.scalars*l.digits

/-- Exact values stored before the fresh scalar bits. -/
def Row.counters (r : Row) (l : Layout) (m : ℕ → ℕ) :=
  Function.update (Function.update (Function.update m (l.tails+r.number) r.bits.length)
    (l.counters+2*r.number) 0) (l.counters+2*r.number+1) 0

/-- Full output image for one owned cell. -/
def Row.image (r : Row) (l : Layout) (m : ℕ → ℕ) :=
  Packing.BottomReports.Writer.write (r.counters l m) r.start (r.bits.map Bool.toNat)

/-- Native evaluation of the whole deterministic header and counter fragment. -/
private theorem prefix_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (r : Row) (p : ℕ) (ptr : (s 0).val=p) (loaded : l.Loaded (readings s))
    (stored : r.Stored p (readings m)) (fit : r.Fits l w p) :
    let headCode := Code.seq beginCell publish
    ∃ es t mt, Runs pub mac headCode s m es t mt ∧ TraceOK es [] headCode.slots ∧ traceCost es=headCode.slots ∧
      readings mt=r.counters l (readings m) ∧ (t 0).val=p+6 ∧ (t 18).val=r.bits.length ∧ (t 22).val=r.start := by
  intro headCode
  let z := NatState.ofWords s m
  obtain ⟨hf,hd,hc,ht⟩ := loaded
  obtain ⟨hn,hb,hs⟩ := stored
  obtain ⟨ph,space,counter,tail,length⟩ := fit
  change z.reg 0=p at ptr
  change z.reg 10=l.scalars at hf
  change z.reg 11=l.digits at hd
  change z.reg 13=l.counters at hc
  change z.reg 14=l.tails at ht
  change z.mem p=r.number at hn
  change z.mem (p+1)=r.base at hb
  change z.mem (p+2)=r.canonical at hs
  dsimp only [Row.start] at space
  have wpos : w ≠ 0 := by rintro rfl; simp at ph
  have safe : headCode.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [headCode,beginCell,publish,consume,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,Function.update,ptr,hf,hd,hc,ht,hn,hb,hs,
      Nat.add_assoc,Nat.mul_comm r.number 2]
    omega
  obtain ⟨es,t,mt,run,_,state⟩ := headCode.runFixed pub mac s m safe
  change NatState.ofWords t mt=headCode.fixedEval (readings pub) z at state
  have trace : TraceOK es [] headCode.slots := by
    obtain ⟨rfl,_,_⟩ := run.unique_of_deterministic (by decide) (effect_runs pub mac false s m headCode (by decide))
    simp [headCode,beginCell,publish,consume,Code.block,effect,TraceOK,tick,Code.slots]
  refine ⟨es,t,mt,run,trace,(plain_return headCode (by decide) run).1.trans trace.1,?_⟩
  change (NatState.ofWords t mt).mem=_ ∧ (NatState.ofWords t mt).reg 0=_ ∧ (NatState.ofWords t mt).reg 18=_ ∧
    (NatState.ofWords t mt).reg 22=_
  rw [state]
  simp (config := {decide := true}) [headCode,beginCell,publish,consume,Code.block,Code.fixedEval,Code.evalNat,addressOp,
    Function.update,ptr,hf,hd,hc,ht,hn,hb,hs,Nat.add_assoc,Nat.mul_comm r.number 2,Row.start,Row.counters,length]
  rfl

/-- Every prescribed chronological report stream is an actual native run at
its physical tail address; the only nondeterministic events are those bits. -/
theorem cell_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (r : Row) (p : ℕ) (ptr : (s 0).val=p) (loaded : l.Loaded (readings s))
    (stored : r.Stored p (readings m)) (fit : r.Fits l w p) :
    ∃ es t mt, Runs pub mac cell s m es t mt ∧ TraceOK es r.bits (beginCell.slots+publish.slots+6*r.bits.length+6) ∧
      traceCost es=beginCell.slots+publish.slots+6*r.bits.length+6 ∧ readings mt=r.image l (readings m) ∧
      (t 0).val=p+6 ∧ (t 1).val=(s 1).val ∧ l.Loaded (readings t) := by
  obtain ⟨es,u,mu,rp,tp,cp,mem,pos,num,start⟩ := prefix_run pub mac s m l r p ptr loaded stored fit
  obtain ⟨ts,t,rg,tg,kept⟩ := guessReports_runs pub mac u mu r.start r.bits start num fit.2.1
  have rc : Runs pub mac cell s m (es++ts) t (putBits mu r.start r.bits) := by
    change Runs pub mac (.seq beginCell (.seq publish guessReports)) _ _ _ _ _
    cases rp with
    | seq first second => simpa only [List.append_assoc] using Runs.seq first (Runs.seq second rg)
    | atom h => cases h
  have trace := tp.append tg
  have hk (j : Reg) (h : cell.keeps j=true) : readings t j=readings s j := congrArg Fin.val (rc.keepsReg h)
  refine ⟨_,_,_,rc,?_,?_,?_,(congrArg Fin.val (kept 0 (by decide))).trans pos,hk 1 (by decide),?_⟩
  · simpa only [Code.slots,Nat.add_assoc,List.nil_append] using trace
  · have plain := (plain_return cell (by decide) rc).1
    rw [plain,trace.1]
    simp [Code.slots,Nat.add_assoc]
  · rw [guessed_readings mu r.start r.bits (by have := fit.1; omega)]
    rw [mem]
    rfl
  · exact ⟨(hk 10 (by decide)).trans loaded.1,(hk 11 (by decide)).trans loaded.2.1,
      (hk 13 (by decide)).trans loaded.2.2.1,(hk 14 (by decide)).trans loaded.2.2.2⟩

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteProfileContinuation

/-! # Field-valued continuations after the accepted physical profile

The finite positive branch first prepares pins and reconstructs geometry, then executes
private placement and the rest of the actual program. Every charged native path has one
such chronological decomposition. Its field weight is the continuation's field product.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction PackedHistoryCircuit GeometryAdvice
open FiniteEvaluator (weight weight_seq positive_weightedBodyEquiv)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0079 (seq_assoc)

/-- The first two commands of the finite positive body in the order actually assembled. -/
def placedBody (placement rest : Code) : Code := .seq preparePins (.seq (.seq reconstruct placement) rest)

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

theorem placedBody_split (placement rest : Code) {s m es z mz} :
    Runs pub mac (placedBody placement rest) s m es z mz ↔
      Runs pub mac (.seq pinGeometry (.seq placement rest)) s m es z mz := by
  have shift {t mt fs} : Runs pub mac (.seq (.seq reconstruct placement) rest) t mt fs z mz ↔
      Runs pub mac (.seq reconstruct (.seq placement rest)) t mt fs z mz := seq_assoc.symm
  change Runs _ _ (.seq preparePins (.seq (.seq reconstruct placement) rest)) _ _ _ _ _ ↔
    Runs _ _ (.seq (.seq preparePins reconstruct) (.seq placement rest)) _ _ _ _ _
  rw [← seq_assoc]
  simp only [Runs.seq_iff (a := preparePins),shift]

variable {Q Γ : Type} {F : Type*} [Field F] {m g : ℕ}
variable (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)
local notation "macros" => TeamSiteEvents.macros lib fuel

/-- The physical fresh guess and all gates have field weight one. Reassociation of the
opcode fragments preserves every private return identifier of the remaining computation. -/
theorem placedBody_weight (placement rest : Code) {s mem gs t mt fs z mz}
    (front : Runs pub macros pinGeometry s mem gs t mt) (tail : Runs pub macros (.seq placement rest) t mt fs z mz) :
    weight pub lib ret fuel (placedBody placement rest) s (gs++fs) = weight pub lib ret fuel (.seq placement rest) t fs := by
  obtain ⟨a,ma,p,h,hg,pins,geometry⟩ := Runs.seq_iff.mp front
  obtain ⟨b,mb,c,r,hf,place,remaining⟩ := Runs.seq_iff.mp tail
  have neutral := pinGeometry_pathProduct lib ret fuel front
  change weight pub lib ret fuel (.seq preparePins reconstruct) s gs = 1 at neutral
  rw [hg,weight_seq pub lib ret fuel pins geometry] at neutral
  rw [hg,hf,show (p++h)++(c++r) = p++((h++c)++r) by simp [List.append_assoc],placedBody,
    weight_seq pub lib ret fuel pins ((geometry.seq place).seq remaining),weight_seq pub lib ret fuel (geometry.seq place) remaining,
    weight_seq pub lib ret fuel geometry place,weight_seq pub lib ret fuel place remaining]
  rw [mul_assoc,← mul_assoc,neutral,one_mul]

variable {k o : ℕ} {bank : Bank w} {orig : Memory w}

/-- Dependent local histories after one actual substituted pin choice. -/
abbrev TailChoices (body tail : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (mem : Memory w)
    (E : (Fin k → Bool) ≃ Returns body pub mac bank mem) :=
  Σ q : Fin k → Bool, Returns tail pub mac (E q).val.2.1 (E q).val.2.2

/-- After the true wide boot and positive broadcast copy, accepted physical paths are
indexed by the checked profile's exact fresh choices and by genuine remaining field
histories on its returned memory. A malformed profile has no such path. All cutoffs
refer to the chronological events, including every private callback's actual tape. -/
theorem positive_profile_fibers {L : RoutingISA.Pins.Layout} (fields : RoutingISA.Pins.ProcessorFields L)
    (f : BroadcastFrame) (placement rest : Code) {start post after hs ready saved} (bank : Bank w)
    (boot : Runs pub macros wideStartup bank (processorMemory fields w) start post after)
    (copy : Runs pub macros readBroadcast post after hs ready saved) (stable : f.Stable (readings ready))
    (mode : (saved f.dst).val ≠ 0) (falls : (placedBody placement rest).withoutAccept = true)
    (ticks burst clock : ℕ) (fits : start.length+hs.length+2 ≤ ticks)
    (ok : Prop) (pinTicks dest : ℕ) (words : Fin o → ℕ) {resident : (Fin k → Bool) → Memory w → Prop}
    (checked : ProfilePaths pinGeometry k pub macros (Function.update ready 10 (saved f.dst)) saved ok pinTicks dest words resident) :
    let whole := placedBody placement rest
    let tail := Code.seq placement rest
    let inBank := Function.update ready 10 (saved f.dst)
    let M := processorMachine (dispatchTable wideStartup whole) pub macros bank fields
    let remaining := ticks-(start.length+hs.length+2)
    (Nonempty (NativePath M ticks burst clock) → ok) ∧
    (ok → ∃ E : (Fin k → Bool) ≃ Returns pinGeometry pub macros inBank saved,
      (∀ q, (E q).val.1.flatMap TeamRAM.Event.choices = List.ofFn q ∧ Within pinTicks 0 1 (E q).val.1 ∧
        resident q (E q).val.2.2 ∧ ∀ i, readings (E q).val.2.2 (dest+i.val) = words i) ∧
      ∃ R : {z : TailChoices pinGeometry tail pub macros inBank saved E //
          Within remaining burst clock ((E z.1).val.1++z.2.val.1)} ≃ NativePath M ticks burst clock,
      ∀ z, (R z).val = dispatchPrefix f saved start hs ++ ((E z.val.1).val.1++z.val.2.val.1) ∧
        weight pub lib ret fuel (dispatchTable wideStartup whole) bank (R z).val =
          weight pub lib ret fuel tail (E z.val.1).val.2.1 z.val.2.val.1) := by
  intro whole tail inBank M remaining
  obtain ⟨wrap,wrapped⟩ := positive_weightedBodyEquiv pub lib ret fuel whole fields f bank boot copy stable mode falls ticks burst clock fits
  let asBody : Returns (.seq pinGeometry tail) pub macros inBank saved ≃ Returns whole pub macros inBank saved :=
    Equiv.subtypeEquivRight (fun _ => (placedBody_split placement rest).symm)
  let join := seqReturnEquiv pinGeometry tail pub macros inBank saved
  constructor
  · rintro ⟨y⟩
    exact checked.passes.mp ⟨(join.symm (asBody.symm (wrap.symm y).val)).1⟩
  · intro valid
    obtain ⟨E,effects⟩ := checked.outputs valid
    let choice := Equiv.sigmaCongrLeft (β := fun v : Returns pinGeometry pub macros inBank saved =>
      Returns tail pub macros v.val.2.1 v.val.2.2) E
    let run := (choice.trans join).trans asBody
    let limited := run.subtypeEquiv (p := fun z => Within remaining burst clock ((E z.1).val.1++z.2.val.1))
      (q := fun z => Within remaining burst clock z.val.1) (fun _ => Iff.rfl)
    refine ⟨E,fun q => ⟨(effects q).1,pinGeometry_within (E q).property (effects q).2.1,
      checked.memory (E q) q (effects q).1,(effects q).2.2.2⟩,limited.trans wrap,fun z => ?_⟩
    have hw := wrapped (limited z)
    exact ⟨hw.1,hw.2.trans (placedBody_weight lib ret fuel placement rest (E z.val.1).property z.val.2.property)⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorBoundedSequence

/-! # Chronological field sums across a charged evaluator sequence

A returning prefix can spend different amounts of time on different private
choices. Each continuation uses the exact remaining tick budget and the bank
and shared memory returned by that particular prefix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamContraction
open scoped BigOperators Classical

variable {w m g : ℕ} {Q Γ : Type} {F : Type*} [Field F]

private theorem within_seq {es fs : List (TeamRAM.Event w)} {ticks burst clock : ℕ} :
    Within ticks burst clock (es++fs) ↔ Within ticks burst clock es ∧
      Within (ticks-traceCost es) burst clock fs := by
  have eq : traceCost (es++fs) = traceCost es+traceCost fs := VPVNP.RAMBuckets.cost_append ..
  constructor
  · intro h
    have ct : traceCost (es++fs) ≤ ticks := h.cost
    rw [eq] at ct
    exact ⟨⟨(Nat.le_add_right ..).trans ct,fun e he => h.length e (List.mem_append_left _ he),
      fun e he => h.choices e (List.mem_append_left _ he)⟩,
      ⟨by change traceCost fs ≤ _; omega,fun e he => h.length e (List.mem_append_right _ he),
        fun e he => h.choices e (List.mem_append_right _ he)⟩⟩
  · rintro ⟨a,b⟩
    have ac : traceCost es ≤ ticks := a.cost
    have bc : traceCost fs ≤ ticks-traceCost es := b.cost
    exact ⟨eq.trans_le (by omega),fun e he => (List.mem_append.mp he).elim (a.length e) (b.length e),
      fun e he => (List.mem_append.mp he).elim (a.choices e) (b.choices e)⟩

variable (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
variable (a b : Code) (s : Bank w) (mem : Memory w) (ticks burst clock : ℕ)

/-- Split a genuine bounded execution exactly at its native sequence boundary.
Both stages retain their true event choices and the same word and private caps. -/
noncomputable def chargedSeqEquiv (mac : TeamOpcode.Macros w 8) :
    (Σ x : Evaluator.BoundedReturns a pub mac s mem ticks burst clock,
      Evaluator.BoundedReturns b pub mac x.val.val.2.1 x.val.val.2.2 (ticks-traceCost x.val.val.1) burst clock) ≃
      Evaluator.BoundedReturns (.seq a b) pub mac s mem ticks burst clock := by
  let Raw := Σ x : Evaluator.Returns a pub mac s mem, Evaluator.Returns b pub mac x.val.2.1 x.val.2.2
  let both (z : Raw) := Within ticks burst clock z.1.val.1 ∧ Within (ticks-traceCost z.1.val.1) burst clock z.2.val.1
  let combine := Evaluator.seqReturnEquiv a b pub mac s mem
  let check := combine.subtypeEquiv (p := both) (q := fun z => Within ticks burst clock z.val.1) fun z =>
    (within_seq (es := z.1.val.1) (fs := z.2.val.1)).symm
  refine Equiv.trans ?_ check
  exact ⟨fun ⟨x,y⟩ => ⟨⟨x.val,y.val⟩,x.property,y.property⟩,
    fun z => ⟨⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩⟩,fun _ => rfl,fun _ => rfl⟩

/-- Native events of the full charged sequence are exactly those of the prefix
followed by the events from its true post-state. -/
theorem chargedSeqEquiv_events (mac : TeamOpcode.Macros w 8)
    (x : Evaluator.BoundedReturns a pub mac s mem ticks burst clock)
    (y : Evaluator.BoundedReturns b pub mac x.val.val.2.1 x.val.val.2.2 (ticks-traceCost x.val.val.1) burst clock) :
    (chargedSeqEquiv pub a b s mem ticks burst clock mac ⟨x,y⟩).val.val.1 = x.val.val.1++y.val.val.1 := rfl

/-- The exact bounded field sum for consecutive linked stages, including
arbitrary guessed prefixes and any resource cutoff that truncates a continuation. -/
theorem boundedWeight_seq (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ) :
    let mac := TeamSiteEvents.macros (w := w) lib fuel
    letI := Fintype.ofFinite (Evaluator.BoundedReturns a pub mac s mem ticks burst clock)
    boundedWeight pub lib ret fuel (.seq a b) s mem ticks burst clock =
      ∑ x : Evaluator.BoundedReturns a pub mac s mem ticks burst clock,
        weight pub lib ret fuel a s x.val.val.1 *
          boundedWeight pub lib ret fuel b x.val.val.2.1 x.val.val.2.2 (ticks-traceCost x.val.val.1) burst clock := by
  intro mac
  let A := Evaluator.BoundedReturns a pub mac s mem ticks burst clock
  let B (x : A) := Evaluator.BoundedReturns b pub mac x.val.val.2.1 x.val.val.2.2 (ticks-traceCost x.val.val.1) burst clock
  let := Fintype.ofFinite A
  let (x : A) := Fintype.ofFinite (B x)
  let := Fintype.ofFinite (Evaluator.BoundedReturns (.seq a b) pub mac s mem ticks burst clock)
  let E := chargedSeqEquiv pub a b s mem ticks burst clock mac
  unfold boundedWeight
  rw [← E.sum_comp (fun z => weight pub lib ret fuel (.seq a b) s z.val.val.1),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  exact weight_seq pub lib ret fuel x.val.property y.val.property

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCellsCube

/-! # The complete local field multiplier of the positive diagonal branch

The actual finite sparse validator, its scalar readback, and the cube vertex
lookup share one native program and one chronological memory. The packet
lookup consumes the independently supplied cube vertex inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CellsCube

open VPVNP.BurstRAM RoutingISA FieldProcessor TeamContraction TeamRAM
open scoped BigOperators Classical

variable {w dim b h K s : ℕ} {F : Type*} [Field F] [Fintype F]

/-- Actual local positive-branch multiplication after routing and field report preparation. -/
def code : Code := .seq Cells.code CubePacket.code

/-- The additional single-word scalar input and its private clock fit uniformly
at large lengths, also at one processor. The field deck is fixed before the length. -/
theorem eventually_cube_width (F : Type*) [Fintype F] :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ r w : ℕ, 1≤r → TeamScales.logWidth r n ≤ w →
      2*Fintype.card F < w ∧ 2*Fintype.card F < CompactMachine.nativeClock n ∧ 1 ≤ TeamScales.width n (1/2) := by
  filter_upwards [Filter.eventually_ge_atTop (2^(2*Fintype.card F):ℕ),Filter.eventually_ge_atTop (2*Fintype.card F+1:ℕ),Filter.eventually_ge_atTop (1:ℕ)] with n hp hn npos
  intro r w hr hw
  have log : Nat.clog 2 (n+1) ≤ TeamScales.logWidth r n := (GeometryAdviceRate.indexWidths hr npos).2.1
  have enough : 2*Fintype.card F < Nat.clog 2 (n+1) := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
  have pow : n ≤ n^25 := Nat.le_self_pow (by decide : 25≠0) n
  have rn : 1 ≤ (n:ℝ) := by exact_mod_cast npos
  refine ⟨enough.trans_le (log.trans hw),?_,?_⟩
  · unfold CompactMachine.nativeClock; omega
  · exact (Nat.le_floor_iff (by positivity : 0 ≤ (n:ℝ)^(1/2:ℝ))).mpr (by simpa using Real.one_le_rpow rn (by norm_num : (0:ℝ) ≤ 1/2))

variable (X : Cells.Inputs F) (Y : CubePacket.Inputs dim b h K s F)

/-- All native path weights of the linked field team, summed on their real
incoming memory and within the measured local time and burst bounds. The cube
reads its actual visit arrays from the memory left by the signed validators and
field report packs. -/
theorem prepared_value_for (codec : Cells.Codec) (pub : Arg → Word w) (bank : Bank w) (mem : Memory w) (n : ℕ)
    (cells : Cells.Prepared X pub mem n codec) (cube : CubePacket.Prepared Y pub (X.post mem))
    (wide : 2*Fintype.card F<w) (clock : 2*Fintype.card F<CompactMachine.nativeClock n)
    (oneWord : 1≤TeamScales.width n (1/2)) :
    let fuel := CompactMachine.nativeClock n
    let lib := Cells.library F codec
    let mac := TeamSiteEvents.macros lib fuel
    let f := CellDispatch.Frame.ofMemory pub mem
    ∃ paths : Finset (List (TeamRAM.Event w)),
      (∀ bs es, execute (code.program.fetch pub mac) ⟨0,bank⟩ mem bs = some es ↔ es∈paths ∧ es.map TeamRAM.Event.choices=bs) ∧
      (∀ es ∈ paths, Within (X.validatorCost pub mem+X.scalarCost+Y.cost) (TeamScales.width n (1/2)) (n^25) es) ∧
      (∑ es ∈ paths, weight pub lib (Cells.terminals F codec) fuel code bank es) =
        ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod * ∏ i, Y.scalar i := by
  intro fuel lib mac f
  obtain ⟨initial,accept,cost,val⟩ := Cells.prepared_value_for X codec pub bank mem n cells
  have admit (es) : es∈initial ↔ ∃ z mz, Runs pub mac Cells.code bank mem es z mz := by
    constructor
    · intro hi
      exact ((Code.execute_iff_runs (by decide : Cells.code.withoutAccept=true)).mp
        ((accept (es.map TeamRAM.Event.choices) es).mpr ⟨hi,rfl⟩)).1
    · rintro ⟨_,_,r⟩; exact ((accept _ es).mp r.execute).1
  have later {es z mz} (r : Runs pub mac Cells.code bank mem es z mz) :
      ∃ gs t mt, Runs pub mac CubePacket.code z mz gs t mt ∧ Within Y.cost (TeamScales.width n (1/2)) (n^25) gs ∧
        weight pub lib (Cells.terminals F codec) fuel CubePacket.code z gs = ∏ i, Y.scalar i ∧
        ∀ fs v mv, Runs pub mac CubePacket.code z mz fs v mv → fs=gs := by
    obtain rfl := Cells.post_memory_for X codec cells r
    obtain ⟨gs,t,mt,path,limit,v,_,only⟩ := CubePacket.run Y pub (CompactMachine.siteLibrary codec.driver)
      (fun _ => signedReturn) fuel z (X.post mem) cube wide clock
    exact ⟨gs,t,mt,path,⟨limit.cost,fun e he => (limit.length e he).trans oneWord,
      fun e he => (limit.choices e he).trans (Nat.zero_le _)⟩,v,fun fs u mu rr => (only fs u mu rr).1⟩
  obtain ⟨paths,steps,limits,weighted⟩ := continue_histories pub lib (Cells.terminals F codec) fuel Cells.code CubePacket.code bank mem initial
    (X.validatorCost pub mem+X.scalarCost) Y.cost (TeamScales.width n (1/2)) (n^25) (∏ i, Y.scalar i)
    admit cost (fun a b => Cells.same_post a b) later
  refine ⟨paths,?_,limits,?_⟩
  · intro bs es
    exact (Code.execute_iff_runs (by decide : code.withoutAccept=true)).trans (and_congr_left fun _ => (steps es).symm)
  · exact weighted.trans (congrArg (· * ∏ i, Y.scalar i) val)

/-- Dense cell packets followed by the cube vertex lookups give the local product
of the validator weights, field reports, and cube entries. -/
theorem prepared_value (pub : Arg → Word w) (bank : Bank w) (mem : Memory w) (n : ℕ)
    (cells : Cells.Prepared X pub mem n) (cube : CubePacket.Prepared Y pub (X.post mem))
    (wide : 2*Fintype.card F<w) (clock : 2*Fintype.card F<CompactMachine.nativeClock n)
    (oneWord : 1≤TeamScales.width n (1/2)) :
    let fuel := CompactMachine.nativeClock n
    let lib := Cells.library F
    let mac := TeamSiteEvents.macros lib fuel
    let f := CellDispatch.Frame.ofMemory pub mem
    ∃ paths : Finset (List (TeamRAM.Event w)),
      (∀ bs es, execute (code.program.fetch pub mac) ⟨0,bank⟩ mem bs = some es ↔ es∈paths ∧ es.map TeamRAM.Event.choices=bs) ∧
      (∀ es ∈ paths, Within (X.validatorCost pub mem+X.scalarCost+Y.cost) (TeamScales.width n (1/2)) (n^25) es) ∧
      (∑ es ∈ paths, weight pub lib (Cells.terminals F) fuel code bank es) =
        ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod * ∏ i, Y.scalar i :=
  prepared_value_for X Y .dense pub bank mem n cells cube wide clock oneWord

end FiniteEvaluator.CellsCube

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorMergedSite

/-! # The actual merged finite cell packet and its bit-major field reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged

open VPVNP Crossing Packing Packing.CellAddresses Packing.Inherited CellSparse
open FiniteDiagonal.CellTrace RoutingISA RoutingISA.CompactMachine
open scoped BigOperators Classical

variable {D M np ns : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
  (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)

/-- The actual physical owned-cell table treated as one inherited site. Its
private extent contains the real within-cell wires and all fully staged
work slabs, and its external extent contains just the delivered endpoints. -/
noncomputable def site : Site :=
  let D := Placement.packet N cell c siteID edgeID portID state []
  ⟨externalBase N cell c (fun v => (state v).size),suppliedSize N cell c,D.boxes,[D.records]⟩

/-- The synthetic site's directory is exactly the real rebased and merged
geometry packet before supplying its finite scalar-report addresses. -/
theorem directory_eq :
    (site N cell c siteID edgeID portID state).directory =
      Placement.packet N cell c siteID edgeID portID state [] := by
  simp [site,Site.directory,Site.rows,Placement.packet,Directory.mergeSites]

/-- Attaching the chronological bit-major report metadata does not change
any inherited box byte or private wire interval. -/
theorem report_directory (scalars digits : ℕ) :
    PackedSite.directory (site N cell c siteID edgeID portID state) scalars digits =
      Placement.packet N cell c siteID edgeID portID state
        (Reports.fields (site N cell c siteID edgeID portID state).size scalars digits) := by
  unfold PackedSite.directory
  rw [directory_eq]
  rfl

section
variable {F : Type*} [Field F] [Fintype F] (s : Site) (digits : ℕ)

/-- The actual compact native validator inputs, including the chronological
bit-major scalar report after the original delivered fields. -/
noncomputable def validator (x : Fin s.incoming → Bool) (report : Fin (Fintype.card F) → Fin digits → Bool) : CellInput :=
  ⟨PackedSite.directory s (Fintype.card F) digits,s.work,PackedSite.external s x report⟩

/-- The actual field product read by the fixed scalar routine from this
particular matrix of count bits. -/
noncomputable def reportScalar (report : Fin (Fintype.card F) → Fin digits → Bool) : F :=
  ∏ v, (Fintype.equivFin F).symm v ^ FieldPowers.digits (List.ofFn (report v))

/-- Summing the signed validator times the real scalar-return value over
all physical reports restores exactly the original site's full value. -/
theorem sum_validator (locality : s.Local) (x : Fin s.incoming → Bool)
    (range : ∀ (g : Fin s.work → Bool) obs, s.observe (Inherited.bits g x) = some obs → ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F)
    (fit : ∀ (g : Fin s.work → Bool) obs, s.observe (Inherited.bits g x) = some obs → (obs.filterMap Prod.snd).length < 2^digits) :
    (∑ report : Fin (Fintype.card F) → Fin digits → Bool,
      ((validator s digits x report).weight : F) * reportScalar digits report) =
      s.value (fieldWeight (FieldPowers.entry (Fintype.equivFin F).symm)) x := by
  change (∑ report : Fin (Fintype.card F) → Fin digits → Bool,
    ((∑ g : Fin s.work → Bool, (PackedSite.directory s (Fintype.card F) digits).weight
      (lookup (List.ofFn g ++ PackedSite.external s x report)) : ℤ) : F) * reportScalar digits report) = _
  simp only [Int.cast_sum,Finset.sum_mul,reportScalar]
  rw [Finset.sum_comm]
  have eq := PackedSite.site_field (F := F) s (digits := digits) locality x range fit
  simpa only [Compact.assignmentTails_sum] using eq

end
end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomWeightedTagRead

/-! # The pointwise tagged read of an original weighted sparse box

Fixing the original guesses leaves exactly one compatible passing work vector
when the corresponding term is live. Every reported scalar observation in this
box has positive sign and carries no gadget identifier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Inherited.Site.Programs

/-- Equality of the extracted original guess tuple is exactly agreement at
the numerical copy-stride offsets of the offset-zero birth region. -/
theorem Slab.decodeWork_eq_iff (s : Slab) (copies : ℕ) (work : Fin (copies*s.stride) → Bool)
    (guess : Fin copies → Fin s.guessed → Bool) :
    s.decodeWork copies work = guess ↔
      ∀ (i : Fin copies) (k : Fin s.guessed), extendWork work (i.val*s.stride+k.val) = guess i k := by
  have atGuess (i : Fin copies) (k : Fin s.guessed) :
      s.decodeWork copies work i k = extendWork work (i.val*s.stride+k.val) := by
    have kfit : k.val < s.stride := by
      have h := s.fineFits
      have h' := k.isLt
      simp only [Slab.stride, Slab.orig, bottomStride]
      omega
    let p := finProdFinEquiv (i,(⟨k.val,kfit⟩ : Fin s.stride))
    have ix : p.val = i.val*s.stride+k.val := by dsimp [p, finProdFinEquiv]; ac_rfl
    rw [←ix, extendWork, dite_eq_left p.isLt]
    rfl
  constructor
  · intro h i k
    exact (atGuess i k).symm.trans (congrFun (congrFun h i) k)
  · intro h
    exact funext fun i => funext fun k => (atGuess i k).trans (h i k)

end Packing.BottomReports

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited Diagonal.CellEntries
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ w : {u : N.Site // cell u = v}, Rule N w.val)
variable (copies capFine capReport : ℕ) (hf : GridBoxes.stride N cell v ≤ capFine)
    (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "s" => slab (H := H) (src := src) (dst := dst) N cell position width owner siteID edgeID portID v rules capFine capReport hf hc
local notation "state" => born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules copies capFine capReport
local notation "box" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport
local notation "slice₀" => scalarSlice (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v copies
local notation "fine₀" => scalarFine N cell position pack width owner lane aligned edgeID portID channelID groupID v copies
local notation "select₀" => selectedUses N cell siteID edgeID portID v rules
local notation "pass₀" => finePass N cell edgeID portID v rules
local notation "pad" => publicPad N cell position pack width owner channelID groupID v

variable (input : Fin (incoming (BottomRepeat.wide
  (grouped (src := src) (dst := dst) (H := H) N cell position width owner) copies) v) → Bool)

/-- All compatible physical observations of the weighted box, including a
canonical work vector when the designated term fails. The compatibility
predicate refers only to the original independent digits. -/
noncomputable def weightedTagRead {Param Gadget : Type*} (tag : Entry Param Gadget) (number : Gadget ↪ ℕ)
    (guess : Fin copies → Fin (guessedSize N cell v) → Bool)
    (live : tag ≠ 0 ↔ (∀ i, pad (slice₀ input i)) ∧ ∀ i, pass₀ (guess i) (fine₀ input i))
    (empty : (counters tag).2 = 0) :
    Site.TagRead state input (fun work => ∀ (i : Fin copies) (k : Fin (s).guessed),
      Site.Programs.extendWork work (i.val*(s).stride+k.val) = guess i k) tag number := by
  let uses := fun (g : Fin copies → Fin (s).guessed → Bool) i => select₀ (g i) (fine₀ input i)
  let E := (s).dynamicGuessEquiv copies (fine₀ input) (slice₀ input) uses
  have decode : (s).decodeWork copies (E guess).val = guess := E.symm_apply_apply guess
  let obs := List.replicate (copies*(box).length) ((false,none) : Bool × Option ℕ)
  refine ⟨(E guess).val, obs, ((s).decodeWork_eq_iff copies _ _).mp decode, ?_, ?_⟩
  · intro work os agree
    have gEq := ((s).decodeWork_eq_iff copies _ _).mpr agree
    have accepted := weighted_acceptance N cell position pack width owner lane aligned siteID edgeID portID
      channelID groupID v rules copies capFine capReport hf hc input work
    constructor
    · intro seen
      have pass := congrArg Option.isSome seen
      obtain ⟨checked,padding,guards⟩ := accepted.mp pass
      let w : {w // (s).DynamicChecks copies (fine₀ input) (slice₀ input) uses w} := ⟨work, checked⟩
      have orig : E.symm w = guess := gEq
      have eqWork : work = (E guess).val :=
        congrArg Subtype.val ((E.apply_symm_apply w).symm.trans (congrArg E orig))
      rw [gEq] at guards
      have value := weighted_observations N cell position pack width owner lane aligned siteID edgeID portID
        channelID groupID v rules copies capFine capReport (bits work input) pass
      exact ⟨live.mpr ⟨padding,guards⟩, eqWork, Option.some.inj (seen.symm.trans value)⟩
    · rintro ⟨alive,rfl,rfl⟩
      obtain ⟨padding,guards⟩ := live.mp alive
      apply weighted_observations N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      apply accepted.mpr
      rw [decode]
      exact ⟨(E guess).property,padding,guards⟩
  · intro _ g
    simp only [obs, List.filterMap_replicate_of_none (show Prod.snd ((false,none) : Bool × Option ℕ) = none from rfl),
      List.count_nil, empty, Finsupp.zero_apply]

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end
