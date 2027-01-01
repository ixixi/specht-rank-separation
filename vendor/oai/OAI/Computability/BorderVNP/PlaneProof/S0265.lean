module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0253
public import OAI.Computability.BorderVNP.PlaneProof.S0254
public import OAI.Computability.BorderVNP.PlaneProof.S0224

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeISAHeaderSpellingCard

/-! # Completeness of the compact cube broadcast representation

Sorting an unordered symbol pair supplies one upper-triangle row. Thus
the compact stream has exactly one bit position per broadcast bit, and
all raw streams of its fixed length correspond bijectively to raw broadcasts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open RoutingISA RoutingISA.CubeLengths Physical Finset VPVNP.BurstRAM

variable {n d cap : ℕ}

/-- Dense indices in the upper triangle index exactly the unordered pairs
and all of their coordinate entries. -/
def upperEntries (d a : ℕ) : {k : Fin (d*d*a) // upper d a k.val} ≃ Sym2 (Fin d) × Fin a :=
  let group : {p : (Fin d × Fin d) × Fin a // p.1.1 ≤ p.1.2} ≃
      {st : Fin d × Fin d // st.1 ≤ st.2} × Fin a :=
    ⟨fun x => (⟨x.val.1,x.property⟩,x.val.2), fun x => ⟨(x.1.val,x.2),x.1.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  ((Equiv.subtypeEquiv (entryOrder d a).symm (fun k => upper_iff k)).trans group).trans
    (Sym2.sortEquiv.symm.prodCongr (Equiv.refl _))

private theorem fieldsBefore_sum (d a k : ℕ) :
    fieldsBefore d a k = ∑ j ∈ range k, if upper d a j then 1 else 0 := by
  induction k with
  | zero => simp [fieldsBefore]
  | succ k ih =>
    rw [fieldsBefore, sum_range_succ, ih]
    by_cases h : upper d a k <;> simp [h]

/-- There is one emitted field per cut for every unordered symbol pair, including diagonal pairs. -/
theorem fieldsBefore_last (d a : ℕ) :
    fieldsBefore d a (d*d*a) = Fintype.card (Sym2 (Fin d))*a := by
  rw [fieldsBefore_sum,← Fin.sum_univ_eq_sum_range]
  calc
    _ = (univ.filter fun k : Fin (d*d*a) => upper d a k.val).card := by simp
    _ = Fintype.card {k : Fin (d*d*a) // upper d a k.val} := (Fintype.card_subtype _).symm
    _ = _ := by simpa using Fintype.card_congr (upperEntries d a)

/-- Exact physical length, omitting unused square-table entries. -/
def length (n d cap : ℕ) : ℕ :=
  Nat.clog 2 (n+1) + Fintype.card (Sym2 (Fin d))*(n+1)*Nat.clog 2 (cap+1)

/-- Every raw broadcast uses the same physical length. -/
theorem spelling_length (f : Broadcast n d cap) : (spelling f).length = length n d cap := by
  simp [spelling,length,length_rowBits f _ le_rfl,fieldsBefore_last]

private theorem pack_flat (xs : List Bool) :
    TeamContraction.JointHeader.FlatAt (w := 1)
      (fun j => DiagonalResidueRAM.word 1 (xs[j]?.getD false).toNat) 0 xs := by
  intro i
  simp

/-- Equality of the compact input words recovers every raw bit of the original
broadcast, regardless of whether its encoded integers are in range. -/
theorem spelling_injective : Function.Injective (spelling (n := n) (d := d) (cap := cap)) := by
  intro f g eqn
  let m : Memory 1 := fun j => DiagonalResidueRAM.word 1 ((spelling f)[j]?.getD false).toNat
  have hf : TeamContraction.JointHeader.FlatAt m 0 (spelling f) := pack_flat _
  have hg : TeamContraction.JointHeader.FlatAt m 0 (spelling g) := eqn ▸ hf
  have bi : Function.Injective Bool.toNat := by decide
  apply Prod.ext
  · funext j
    exact bi (((coordinate_bits (by decide) hf j).symm).trans (coordinate_bits (by decide) hg j))
  · funext pair j bit
    let st := Sym2.sortEquiv pair
    let k := entryOrder d (n+1) (st.val,j)
    have hu : upper d (n+1) k.val := (upper_iff _).mpr (by simpa only [k,Equiv.symm_apply_apply] using st.property)
    have ef : field f k = f.2 pair j := by
      simp only [field,k,Equiv.symm_apply_apply]
      rw [show Sym2.mk st.val.1 st.val.2 = pair from Sym2.sortEquiv.symm_apply_apply pair]
    have eg : field g k = g.2 pair j := by
      simp only [field,k,Equiv.symm_apply_apply]
      rw [show Sym2.mk st.val.1 st.val.2 = pair from Sym2.sortEquiv.symm_apply_apply pair]
    have h := ((row_bits (by decide) hf k hu bit).symm).trans (row_bits (by decide) hg k hu bit)
    rw [ef,eg] at h
    exact bi h

/-- The compact spelling as a fixed-width physical Boolean bank. -/
def spellingWord (f : Broadcast n d cap) (j : Fin (length n d cap)) : Bool :=
  (spelling f)[j.val]'(by simpa only [spelling_length] using j.isLt)

/-- Raw broadcasts and fixed-length header segments correspond in both directions.
Consequently the compact encoding introduces no additional guessed bits. -/
noncomputable def wordEquiv (n d cap : ℕ) : Broadcast n d cap ≃ (Fin (length n d cap) → Bool) := by
  let e := spellingWord (n := n) (d := d) (cap := cap)
  apply Equiv.ofBijective e
  apply (Fintype.bijective_iff_injective_and_card e).mpr
  constructor
  · intro f g he
    apply spelling_injective
    apply List.ext_getElem (by simp [spelling_length])
    intro i hi _
    exact congrFun he ⟨i, by simpa only [spelling_length] using hi⟩
  · classical
    have dom : Fintype.card (Broadcast n d cap) =
        2^(Nat.clog 2 (n+1)) * (2^(Nat.clog 2 (cap+1)*(n+1)*Fintype.card (Sym2 (Fin d)))) := by
      simp only [Broadcast,Physical.Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
        Fintype.card_bool,← pow_mul]
    have cod : Fintype.card (Fin (length n d cap) → Bool) = 2^(length n d cap) := by simp
    rw [dom,cod,length,pow_add]
    congr 2
    ac_rfl

end Cube.DeclarationBits

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionPlacedImage

/-! # Actual destination and source columns at one team's return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Exclusive upper bound on the initialized processor tapes, substituted input
words and the live scheduling arrays needed during every data transfer. -/
def TableLayout.readExtent (tab : TableLayout) (pins : Pins.Layout) : ℕ :=
  max (tab.ordinals+tab.count) (max (pins.processors*pins.stride) (pins.ibase+pins.count))

/-- The three read regions fit below their common exclusive end. -/
theorem TableLayout.readExtent_bounds (tab : TableLayout) (p : Pins.Layout) :
    tab.ordinals+tab.count ≤ tab.readExtent p ∧ p.processors*p.stride ≤ tab.readExtent p ∧
    p.ibase+p.count ≤ tab.readExtent p := by unfold readExtent; omega

end RoutingISA

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory Function

variable {w : ℕ}

/-- Source team and physical source origin in each scheduled seven-column record. -/
structure SourceColumns (rows : ℕ → Range w) (d : Layout) (pp lp : ℕ → ℕ × ℕ) (pins : Pins.Layout) : Prop where
  /-- The source team is read from the packed demand. -/
  team : ∀ i : Fin (d.directory pp lp).length, (rows i).teamA.val = (d.directory pp lp)[i.val].team
  /-- Literal or substituted data at the actual processor-relative address. -/
  source : ∀ i : Fin (d.directory pp lp).length, (rows i).source.val = (d.directory pp lp)[i.val].sourceBase pins

/-- Source columns from the scheduled image of the true seven-word data compiler. -/
theorem SourceColumns.of_writers {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ} {after : Memory w}
    (image : l.Image row before (readings after)) (al : l.Allocated w)
    (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (emit : DataWriter.Layout) (pub : Arg → Word w) (m : Memory w) (g : Cube.SharedRows.Layout)
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) before)
    (frame : g.frame = (pub 0).val) (output : g.records = emit.output)
    (sched : l.records = emit.output) (count : g.dataCount = emit.count)
    (data : (d.directory pp lp).length = emit.count) (full : emit.count ≤ l.count)
    (sep : (pub 0).val+13 < emit.output ∨ emit.output+emit.count*7 ≤ (pub 0).val+13)
    (raw : ∀ i : Fin (d.directory pp lp).length,
      DataWriter.demandAt (readings m) (emit.input+i.val*7) = (d.directory pp lp)[i.val])
    (fitted : ∀ i : Fin (d.directory pp lp).length,
      ∀ x ∈ DataWriter.record emit (readings m) (d.directory pp lp)[i.val], x < 2^w) :
    SourceColumns (tableRange l after) d pp lp emit.pins := by
  have fields (i : Fin (d.directory pp lp).length) := DataWriter.range_fields image al
    (i.isLt.trans_le (data.trans_le full)) emit m (d.directory pp lp)[i.val] (fun j => by
      rw [sched]; exact DataWriter.retained_record emit pub m shared frame output count sep (data ▸ i.isLt) (raw i) (fitted i) j)
  exact ⟨fun i => (fields i).2.1,fun i => (fields i).2.2.2.2.1⟩

/-- Field and writer facts at a real return of the complete data-plus-shared table. -/
structure PlacedImage (h : TeamHistory w) (d : Layout) (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → ℕ)
    (origin stride : ℕ) (pins : Pins.Layout) (cutoff : ℕ := origin) : Prop where
  /-- Actual consumer and tag columns. -/
  columns : DataColumns h.rows d pp lp owner origin stride
  /-- Actual sending team and source address. -/
  sources : SourceColumns h.rows d pp lp pins
  /-- The data prefix lies within the native loop count. -/
  count : (d.directory pp lp).length ≤ h.count
  /-- The start of the destination arena is a fitted address boundary. -/
  fits : cutoff ≤ 2^w
  /-- The consumer's absolute slot has its last writer at this data row. -/
  write : ∀ (i : Fin (d.directory pp lp).length) (j : Fin (d.directory pp lp)[i.val].width),
    LastWrite h.rows (h.rows i).teamB h.count i.val
      (if (h.rows i).teamA = (h.rows i).teamB then .dataHere else .receiveB) j.val
      (d.deliveredAt pp lp origin stride ⟨i,j⟩)
  /-- All processor and substituted inputs below the receiver arena survive. -/
  low : ∀ k < h.count, ∀ a < cutoff, (h.rows k).protectsCell h.team a

/-- The verified cell placement and actual native pair-row fields provide the
writer and preservation facts simultaneously for all consumers. -/
theorem PlacedImage.of_disjoint_layout {cutoff : ℕ} {h : TeamHistory w} {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns h.rows d pp lp owner origin stride)
    {pins : Pins.Layout} (sources : SourceColumns h.rows d pp lp pins)
    {g : Cube.SharedRows.Layout} (shared : g.LastWriteFields h.rows)
    (count : (d.directory pp lp).length = g.dataCount)
    (returned : h.count = g.dataCount+g.groups.choose 2)
    (disjoint : origin+cells*stride ≤ g.banks ∨ g.banks+g.stride*g.groups^2 ≤ origin)
    (dataRoom : origin+cells*stride ≤ 2^w) (cut : cutoff ≤ min origin g.banks) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w) :
    PlacedImage h d pp lp owner origin stride pins cutoff := by
  refine ⟨cols,sources,by omega,by have := cut.trans (min_le_left ..); omega,?_,?_⟩
  · intro i j
    rw [returned]
    exact placed_data_lastWrite_disjoint placement bound origin stride room hw cols shared count disjoint dataRoom capacity i j
  · intro k hk a ha
    exact placed_protects_below_banks placement bound origin stride room hw cols shared count dataRoom capacity
      (returned ▸ hk) h.team (ha.trans_le cut)

/-- Data-first specialization with protection up to the first receiving cell. -/
theorem PlacedImage.of_layout {h : TeamHistory w} {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns h.rows d pp lp owner origin stride)
    {pins : Pins.Layout} (sources : SourceColumns h.rows d pp lp pins)
    {g : Cube.SharedRows.Layout} (shared : g.LastWriteFields h.rows)
    (count : (d.directory pp lp).length = g.dataCount)
    (returned : h.count = g.dataCount+g.groups.choose 2)
    (disjoint : origin+cells*stride ≤ g.banks) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w) :
    PlacedImage h d pp lp owner origin stride pins :=
  of_disjoint_layout placement bound origin stride room hw cols sources shared count returned (Or.inl disjoint)
    (by omega) (le_min le_rfl (by omega)) capacity

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPaddingFit

/-! # Word bounds for the true physical padding scan

The used-width cap and the two actual reserved bank extents bound every
executed address calculation. Packet divisors are needed only inside a
nonempty suffix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open Physical Physical.Owned HostAddress HostScatter Tally VPVNP.MotifBase
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0253 (key_lt key_surj)

variable {Team : Type*} {n d blocks b h K s w : ℕ} {i : Fin (n+1)} {group : Fin d → Team}
  {number : Team ↪ ℕ} {t : Team} {l : Layout} {mem used : ℕ → ℕ}

/-- Extents of the actual allocated arrays at word width w. -/
structure PhysicalRoom (l : Layout) (w n d blocks b h K s : ℕ) : Prop where
  /-- Unsigned terminal pair counter. -/
  pairs : l.count < 2^w
  /-- The entire common stride fits as one computed word. -/
  stride : blocks*(h*b) < 2^w
  /-- One owner word per alphabet symbol. -/
  owners : l.owners+d ≤ 2^w
  /-- One occupied width per product pair. -/
  widths : l.widths+l.count ≤ 2^w
  /-- Three packet-address fields per product pair. -/
  triples : l.triples+3*l.count ≤ 2^w
  /-- Full uniform singleton reservation. -/
  singles : l.singles+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ 2^w
  /-- Full globally indexed packet reservation. -/
  packets : l.packets+(d*d)^(n+1)*2*blocks*bankWidth n b h K s ≤ 2^w

private theorem physical_address_lt (room : PhysicalRoom l w n d blocks b h K s)
    (u v : Label (n+1) d) (j : Fin (blocks*(h*b))) (side : Bool) :
    address d (n+1) blocks (h*b) l.packets (bankWidth n b h K s) (selectorWidth n K h)
      l.singles (code u) (code v) j.val side < 2^w := by
  rw [address_eq_split]
  cases e : splitSlot n d blocks (h*b) ((u,v),j) with
  | inr z =>
    have lim := Nat.mul_le_mul_right (blocks*(h*b)) (key_lt z.1.val.1 z.1.val.2)
    rw [Nat.succ_mul] at lim
    have jj := z.2.isLt
    have fit := room.singles
    simp only
    omega
  | inl z =>
    obtain ⟨p,x,k⟩ := z
    let sym := p.1.1 (0 : Fin (n+1))
    let trial := (packetRowEquiv 0 sym).symm ⟨p,rfl⟩
    have he : (packetRowEquiv 0 sym trial).val = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
    have hi := trialPacketIndex_lt 0 sym trial.val
    rw [trialPacketIndex_eq 0 sym trial,he] at hi
    have lim := Nat.mul_le_mul_right (bankWidth n b h K s) hi
    rw [Nat.succ_mul] at lim
    have slot := (demandOffset_range (K := K) (x,side) k).2
    have bound : demandOffset n b h K (x,side) k < bankWidth n b h K s := by unfold bankWidth; omega
    have fit := room.packets
    simp only
    omega

/-- Every actual native word and bit-source address fits, derived from the true
pair-directory readout, the occupied-width cap and the physical bank allocation. -/
theorem TailHeader.fits_of_room (header : TailHeader i group number t l mem used blocks b h K s)
    (hd : 0 < d) (room : PhysicalRoom l w n d blocks b h K s)
    (occupied : ∀ k < l.count, used k ≤ blocks*(h*b)) : l.Fits w mem := by
  have stride : l.stride = blocks*(h*b) := by simp [Layout.stride,header.banks.1,header.banks.2.1]
  have widths (k : ℕ) (hk : k < l.count) : mem (l.widths+k) ≤ l.stride := by
    rw [header.widths k hk,stride]
    exact occupied k hk
  refine ⟨header.alphabet.2.1 ▸ hd,header.alphabet.2.2 ▸ pow_pos hd _,header.alphabet.1 ▸ pow_pos hd _,
    room.pairs,stride ▸ room.stride,?_,?_,?_,widths,?_⟩
  · intro k _ side
    have modlt := Nat.mod_lt (l.label k side / l.place) (header.alphabet.2.1 ▸ hd : 0 < l.groups)
    exact (Nat.add_lt_add_left modlt _).trans_le (header.alphabet.2.1 ▸ room.owners)
  · intro k hk; exact (Nat.add_lt_add_left hk _).trans_le room.widths
  · intro k hk; have := room.triples; omega
  · intro k hk side _
    obtain ⟨u,v,rfl⟩ := key_surj (show k < d^(n+1)*d^(n+1) by simpa [Layout.count,header.alphabet.1] using hk)
    let key := code u*d^(n+1)+code v
    let f := l.fields mem key side
    have start : f.start = used key := header.widths key hk
    have width : f.width = blocks*(h*b)-used key := by
      simp [f,Layout.fields,header.widths key hk,stride]
    have cap := occupied key hk
    have src (j : ℕ) (hj : j < f.width) : f.source j < 2^w := by
      rw [width] at hj
      let ord : Fin (blocks*(h*b)) := ⟨used key+j,by omega⟩
      exact (header.source_eq u v side j).trans_lt (physical_address_lt room u v ord side)
    have bc : f.bc = h*b := header.banks.2.1
    have positive (hw : 0 < f.width) : 0 < f.bc := by
      rw [width] at hw; rw [bc]; by_contra! zero; simp [Nat.eq_zero_of_le_zero zero] at hw
    change f.Fits w
    refine ⟨?_,?_,fun _ => ?_,fun _ hw => positive hw,?_,?_,src⟩
    · rw [start,width]; have := room.stride; omega
    · change 0+f.width ≤ 2^w; rw [width]; have := room.stride; omega
    · change l.stride < 2^w; rw [stride]; exact room.stride
    · intro j hj packet
      have bound := src j hj
      rw [BitFields.source,ite_eq_right packet] at bound
      have pos : 0 < bankWidth n b h K s := by
        have q := (demandOffset_range (K := K) ((0 : Vertex n),false) (⟨0,bc ▸ positive (Nat.zero_lt_of_lt hj)⟩ : Fin (h*b))).2
        unfold bankWidth; omega
      have bw : f.bankWidth = bankWidth n b h K s := header.banks.2.2.1
      have le := Nat.le_mul_of_pos_right (f.first+(f.start+j)/f.bc) (bw ▸ pos : 0 < f.bankWidth)
      omega
    · intro packet hw
      have bound := src 0 hw
      rw [BitFields.source,ite_eq_right packet] at bound
      have le := Nat.le_mul_of_pos_right (2*f.vertex+f.side) (positive hw)
      omega

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalNumberedRows

/-! # Physical subtotal arrays in the native batch, grammar and scalar coordinates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.Tally

variable {Team Param Gadget Gadget' : Type*} {B : ℕ}

/-- Scalar positions occupy the dense table directory in their fixed order. -/
def numberScalars (t : Tally Team Param Gadget B) (scalar : Gadget ≃ Gadget') : Tally Team Param Gadget' B :=
  ⟨t.powers,fun j g => t.counts j (scalar.symm g)⟩

private theorem ext_arrays (a b : Tally Team Param Gadget B) (p : a.powers=b.powers) (c : a.counts=b.counts) : a=b := by
  cases a; cases b; simp_all

end Diagonal.Tally

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1600

variable {n d blocks b h K s D B T H U : ℕ} {P : Type*} {bits : P → ℕ}
    {Cell : Type} {Team Param Gadget : Type*} [Fintype Cell] [DecidableEq Cell]
    [Fintype Team] [Fintype Param]
    {N : Network D P bits} {cell : N.Site → Cell}
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (words : PowerWords Team Param Gadget B N tags)
    (label : Cell → Label (n+1) d) (owner : Fin d → Team)
    (a : Path N cell n d blocks b h K s) (team : Team ≃ Fin T) (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U)

omit [Fintype Cell] in
/-- The numbered path tally reads identical local power bits and identical
scalar entries. Each lookup is recorded at its actual routed owner. -/
theorem pathTally_number :
    pathTally slot (numberTables param scalar tags) x (fun p => scalar ∘ pos p) (words.number team param scalar)
      label (team ∘ owner) a =
    ((pathTally slot tags x pos words label owner a).renumber team param).numberScalars scalar := by
  apply Tally.ext_arrays
  · rfl
  · funext t g
    let e := Equiv.subtypeEquivRight (fun v : N.Site ⊕ (Packet n d blocks × Vertex (n+1)) =>
      show pathOwner label (team ∘ owner) a v = t ↔ pathOwner label owner a v = team.symm t from by
        cases v <;> exact team.eq_symm_apply.symm)
    simp only [pathTally,PowerWords.localTally,Tally.renumber,Tally.numberScalars]
    refine @Fintype.sum_equiv _ _ ℕ ?_ ?_ _ e _ _ ?_
    intro v
    have vals (w : N.Site ⊕ (Packet n d blocks × Vertex (n+1))) :
        w.elim (fun z => numberTables param scalar tags z (pathEdges slot a z) (fun p => x p.val))
          (pathExtra (fun p => scalar ∘ pos p) a) =
        numberEntry param scalar (w.elim (fun z => tags z (pathEdges slot a z) (fun p => x p.val)) (pathExtra pos a)) := by
      cases w with
      | inl v => rfl
      | inr pv => exact (numberEntry_gadget param scalar _).symm
    change (counters _).2 g = (counters ((e v).val.elim _ _)).2 (scalar.symm g)
    rw [vals,counters_numberEntry,Finsupp.mapDomain_equiv_apply]
    rfl

omit [Fintype Cell] in
/-- The original slot numbering and the present team assignment can differ
inside a row. Summation over all current processors recovers each numbered
exponent and each scalar multiplicity of this very same passing path. -/
theorem sum_numbered_physicalRow (j : Fin (H+U)) :
    (∑ t, physicalRow slot (numberTables param scalar tags) x (fun p => scalar ∘ pos p)
      (words.number team param scalar) label (team ∘ owner) a t j) =
    ∑ t, DiagonalTallyRAM.tallyRow
      (((pathTally slot tags x pos words label owner a).renumber team param).numberScalars scalar) t j := by
  rw [sum_physicalRow,pathTally_number]

end Cube.Physical

end BorderVNP
end Computability
end OAI

end
