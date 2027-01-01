module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0129
public import OAI.Computability.BorderVNP.PlaneProof.S0130
public import OAI.Computability.BorderVNP.PlaneProof.S0092
public import OAI.Computability.BorderVNP.PlaneProof.S0131

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedRelabel

/-! # Incidence addresses in an injectively named singleton cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellAddresses
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0040 (endRow)
open scoped Classical

variable {D s m n : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (v : N.Site)

private def loops : N.InsideEdge siteID (siteID v) ≃ N.InsideEdge id v :=
  Equiv.subtypeEquivRight fun e => by simp

private def boundary : Boundary N siteID (siteID v) ≃ Boundary N id v where
  toFun e := ⟨⟨e.val.val,by simpa using e.val.property⟩,by simpa using e.property⟩
  invFun e := ⟨⟨e.val.val,by simpa using e.val.property⟩,by simpa using e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def supplied : Supplied N siteID (siteID v) ≃ Supplied N id v :=
  Equiv.sumCongr (boundary N siteID v) (Equiv.subtypeEquivRight fun p => by simp)

private theorem supplied_width (u : Supplied N siteID (siteID v)) :
    suppliedWidth N id v (supplied N siteID v u) = suppliedWidth N siteID (siteID v) u := by
  cases u <;> rfl

private theorem supplied_row (u : Supplied N siteID (siteID v)) :
    suppliedRow N id v edgeID portID (supplied N siteID v u) =
    suppliedRow N siteID (siteID v) edgeID portID u := by
  rcases u with e | p
  · by_cases hs : N.src e.val.val = v <;> simp [supplied,suppliedRow,endRow,boundary,hs]
  · rfl

private theorem sum_equiv {A B : Type*} {a : Fintype A} {b : Fintype B}
    (π : A ≃ B) (f : A → ℕ) (g : B → ℕ) (h : ∀ x, f x = g (π x)) :
    ∑ x ∈ @Finset.univ A a, f x = ∑ y ∈ @Finset.univ B b, g y :=
  @Fintype.sum_equiv _ _ ℕ a b _ π f g h

/-- Relabeling a singleton cell by its public site slot preserves its total loop width. -/
theorem guessed_relabel : guessedSize N siteID (siteID v) = guessedSize N id v := by
  unfold guessedSize
  exact sum_equiv (loops N siteID v) (fun e => N.width e.val) (fun e => N.width e.val) (fun _ => rfl)

/-- Relabeling the site preserves the total of all nonloop incident and attached words. -/
theorem supplied_relabel [Fintype P] : suppliedSize N siteID (siteID v) = suppliedSize N id v := by
  unfold suppliedSize
  exact sum_equiv (supplied N siteID v) (suppliedWidth N siteID (siteID v)) (suppliedWidth N id v)
    fun u => (supplied_width N siteID v u).symm

private theorem start_equiv {A B : Type*} {a : Fintype A} {b : Fintype B}
    (π : A ≃ B) (r : A ↪ ℕ) (t : B ↪ ℕ) (f : A → ℕ) (g : B → ℕ)
    (hr : ∀ x, t (π x) = r x) (hw : ∀ x, g (π x) = f x) (x : A) :
    @CellSlabs.start _ a r f x = @CellSlabs.start _ b t g (π x) := by
  apply @Fintype.sum_equiv _ _ ℕ a b _ π
  intro y
  simp only [hr,hw]

/-- Cable bases computed with static site-row names agree with the intrinsic site's address. -/
theorem wire_relabel [Fintype P] (z : Incident N v) :
    wireBase N siteID (siteID v) edgeID portID (fun _ => 0) ⟨v,rfl⟩ z =
    wireStart N edgeID portID v z := by
  by_cases h : N.src z.val = N.dst z.val
  · simp only [wireBase,wireStart,h,id_eq,dite_true]
    exact start_equiv (loops N siteID v) (guessedRow N siteID (siteID v) edgeID) (guessedRow N id v edgeID)
      (fun e => N.width e.val) (fun e => N.width e.val) (fun _ => rfl) (fun _ => rfl) _
  · simp only [wireBase,wireStart,Function.Embedding.apply_eq_iff_eq,h,id_eq,dite_false,externalBase,
      siteSize,Finset.sum_const_zero,Nat.add_zero,guessed_relabel]
    congr 1
    apply start_equiv (supplied N siteID v) _ _ _ _ (supplied_row N siteID edgeID portID v) (supplied_width N siteID v)

/-- Exterior port bases computed using static site rows agree with the intrinsic addresses. -/
theorem port_relabel [Fintype P] (p : Attached N v) :
    portBase N siteID (siteID v) edgeID portID (fun _ => 0) ⟨v,rfl⟩ p =
    portStart N edgeID portID v p := by
  simp only [portStart,portBase,externalBase,siteSize,Finset.sum_const_zero,Nat.add_zero,guessed_relabel]
  congr 1
  apply start_equiv (supplied N siteID v) _ _ _ _ (supplied_row N siteID edgeID portID v) (supplied_width N siteID v)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCellAddressScatter

/-! # Supplied input buffer addresses of crossing and argument bits

The local macro prepends its guessed words to the supplied input buffer.
Subtracting the private end from a compiled absolute address gives the live
slot in the external buffer, including at width-one and zero-width boundaries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing
open scoped Classical

variable {D m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Every bit of the supplied buffer belongs to exactly one crossing incidence or argument port. -/
theorem supplied_unique (i : Fin (suppliedSize N cell c)) :
    ∃! q : Σ u : Supplied N cell c, Fin (suppliedWidth N cell c u),
      suppliedOrdinal N cell c edgeID portID q.1 q.2 = i := by
  let f := CellSlabs.ordinal (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
  exact ⟨f.symm i, f.apply_symm_apply i, fun q h => f.injective (h.trans (f.apply_symm_apply i).symm)⟩

end Packing.CellAddresses

namespace Packing.CellAddressViews

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical ParseBatchSort
open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

/-- Compiled external input address after stripping the private prefix of its cell. -/
noncomputable def suppliedSlot (x : σ → Bool) (c : Fin C) (view : View s m n C) (lane : ℕ) : ℕ :=
  value (fun j => (frame F).eval x (view,j)) + lane -
    value (fun j => (frame F).eval x (.inr (.inr (1,c)),j))

include h fit

/-- Scattering a crossing word to its source cell fills exactly that incidence's external bits. -/
theorem source_slot (e : N.CrossingEdge cell) (i : Fin (N.width e.val)) :
    let c := cell (N.src e.val)
    suppliedSlot F x c (.inl (.inl (.inl (edgeID e.val)))) i.val =
      (suppliedOrdinal N cell c edgeID portID (.inl ⟨e,.inl rfl⟩) i).val := by
  intro c
  rw [suppliedSlot,source_value N cell aux siteID edgeID portID F h fit,
    marker_value N cell aux siteID edgeID portID F h fit]
  simp only [wireBase,e.property,dite_false,externalBase,show (1 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide,ite_false,add_zero,c]
  rw [Nat.add_assoc,Nat.add_sub_cancel_left]
  rfl

/-- The destination has its own supplied slot, even when a source and a destination number coincide across cells. -/
theorem dest_slot (e : N.CrossingEdge cell) (i : Fin (N.width e.val)) :
    let c := cell (N.dst e.val)
    suppliedSlot F x c (.inl (.inl (.inr (edgeID e.val)))) i.val =
      (suppliedOrdinal N cell c edgeID portID (.inl ⟨e,.inr rfl⟩) i).val := by
  intro c
  rw [suppliedSlot,dest_value N cell aux siteID edgeID portID F h fit,
    marker_value N cell aux siteID edgeID portID F h fit]
  simp only [wireBase,e.property,dite_false,externalBase,show (1 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide,ite_false,add_zero,c]
  rw [Nat.add_assoc,Nat.add_sub_cancel_left]
  rfl

/-- Every bit delivered to an external port lands at its exact typed position in the supplied buffer. -/
theorem port_slot (p : P) (i : Fin (bits p)) :
    let c := cell (N.attach p)
    suppliedSlot F x c (.inl (.inr (portID p))) i.val =
      (suppliedOrdinal N cell c edgeID portID (.inr ⟨p,rfl⟩) i).val := by
  intro c
  rw [suppliedSlot,port_value N cell aux siteID edgeID portID F h fit,
    marker_value N cell aux siteID edgeID portID F h fit]
  simp only [portBase,externalBase,show (1 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide,ite_false,add_zero,c]
  rw [Nat.add_assoc,Nat.add_sub_cancel_left]
  rfl

end Packing.CellAddressViews

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PrivatePlacementBank

/-! # Separation of supplied inputs and staged private metadata in each cell

The original description records follow the complete supplied region. Their order inside
a cell is the order of the public original-site indices. No metadata bit has to be
interpreted as a live algebraic input to obtain its physical address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.PrivateBank

open Function
open scoped Classical

variable {A : Type*} [Fintype A] {entries cells M : ℕ}

/-- Concatenated public numbering, with the bounded IDs of genuine supplied words
before every original private metadata row. -/
def numbered (id : A ↪ Fin M) : (A ⊕ Fin entries) ↪ ℕ where
  toFun := Sum.elim (fun a => (id a).val) (fun j => M+j.val)
  inj' := by
    rintro (a|i) (b|j) h
    · exact congrArg Sum.inl (id.injective (Fin.ext h))
    · change (id a).val = M+j.val at h; have := (id a).isLt; omega
    · change M+i.val = (id b).val at h; have := (id b).isLt; omega
    · exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel h))

omit [Fintype A] in
private theorem numbered_left (id : A ↪ Fin M) (a : A) :
    numbered (entries := entries) id (.inl a) = (id a).val := rfl

omit [Fintype A] in
private theorem numbered_right (id : A ↪ Fin M) (j : Fin entries) :
    numbered id (.inr j) = M+j.val := rfl

variable (supplyCell : A → Fin cells) (originalCell : Fin entries → Fin cells)
    (id : A ↪ Fin M) (width : A → ℕ) (desc : ℕ)

/-- Supplied bit displacements are identical after appending the metadata suffix. -/
theorem base_supplied (a : A) :
    DataSlabs.base (Sum.elim supplyCell originalCell) (numbered id) (Sum.elim width (fun _ => desc)) (.inl a) =
      DataSlabs.base supplyCell (id.trans Fin.valEmbedding) width a := by
  simp only [DataSlabs.base,CellSlabs.start,Fintype.sum_sum_type,numbered_left,numbered_right,
    Sum.elim_inl,Sum.elim_inr,Embedding.trans_apply,Fin.valEmbedding_apply]
  have no (j : Fin entries) : ¬M+j.val < (id a).val := by have := (id a).isLt; omega
  simp only [no,ite_false,Finset.sum_const_zero,Nat.add_zero]
  apply Finset.sum_congr rfl
  intro x _; by_cases h : supplyCell x = supplyCell a <;> split_ifs <;> simp_all

/-- The starting offset of a private metadata row is the complete supplied width
plus exactly the increments written by the native per-cell counter. -/
theorem base_private (old : ℕ → ℕ) (owners : ∀ i : Fin entries, old i.val = (originalCell i).val)
    (i : Fin entries) :
    DataSlabs.base (Sum.elim supplyCell originalCell) (numbered id) (Sum.elim width (fun _ => desc)) (.inr i) =
      DataSlabs.size supplyCell width (originalCell i) +
        RoutingISA.PrivatePlacement.prefixCounts old desc i.val (originalCell i).val := by
  simp only [DataSlabs.base,CellSlabs.start,Fintype.sum_sum_type,numbered_left,numbered_right,
    Sum.elim_inl,Sum.elim_inr, Nat.add_lt_add_iff_left,DataSlabs.size]
  have first (a : A) : (id a).val < M+i.val := by have := (id a).isLt; omega
  simp only [first,ite_true]
  apply congrArg (_ + ·)
  have owner (j : Fin entries) : originalCell j = originalCell i ↔ old j.val = (originalCell i).val :=
    (Fin.ext_iff).trans (by rw [owners])
  simp only [owner,RoutingISA.PrivatePlacement.prefixCounts]
  let f := fun j : ℕ => if j < i.val then (if old j = (originalCell i).val then desc else 0) else 0
  change (∑ j : Fin entries, f j.val) = _
  rw [Fin.sum_univ_eq_sum_range f]
  calc
    _ = ∑ j ∈ Finset.range i.val, f j := (Finset.sum_subset (Finset.range_mono i.isLt.le) (by
      intro j _ hj
      simp only [Finset.mem_range] at hj
      simp [f,hj])).symm
    _ = _ := Finset.sum_congr rfl fun j hj => by simp [f, Finset.mem_range.mp hj]

/-- The metadata table produced by the native prefix pass and the live supplied-slot
table together realize an injective compact placement in the combined physical cell bank. -/
def placement {d : Layout} (pp lp : ℕ → ℕ × ℕ)
    (oldCell : Fin d.entries → Fin cells) (old : ℕ → ℕ)
    (owners : ∀ j : Fin d.entries, old j.val = (oldCell j).val)
    (live : (Fin d.teams × Fin d.sites) ↪ A) (liveWidth : ∀ k, width (live k) = d.block)
    (privateRows : ∀ j : Fin d.entries, pp j.val = ((oldCell j).val,
      DataSlabs.size supplyCell width (oldCell j) +
        RoutingISA.PrivatePlacement.prefixCounts old d.description j.val (oldCell j).val))
    (liveRows : ∀ k : Fin d.teams × Fin d.sites, lp (k.1.val*d.sites+k.2.val) =
      ((supplyCell (live k)).val,DataSlabs.base supplyCell (id.trans Fin.valEmbedding) width (live k))) :
    BankPlacement d pp lp (A ⊕ Fin d.entries) (Sum.elim supplyCell oldCell) (numbered id)
      (Sum.elim width fun _ => d.description) where
  key := { toFun := Sum.elim Sum.inr (Sum.inl ∘ live)
           inj' := by
             rintro (a|b) (c|e) h
             · exact congrArg Sum.inl (Sum.inr.inj h)
             · cases h
             · cases h
             · exact congrArg Sum.inr (live.injective (Sum.inl.inj h)) }
  width_eq k := by cases k with | inl j => rfl | inr t => exact liveWidth t
  entry k := by
    cases k with
    | inl j => exact (privateRows j).trans (congrArg (Prod.mk (oldCell j).val)
        (base_private supplyCell oldCell id width d.description old owners j).symm)
    | inr t => exact (liveRows t).trans (congrArg (Prod.mk (supplyCell (live t)).val)
        (base_supplied supplyCell oldCell id width d.description (live t)).symm)

end Packing.Directory.PrivateBank

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteLocalCellFactors

/-! # The actual finite-field sparse entries of a local cell component -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteLocalCell

open Crossing FieldDirectory
open scoped BigOperators Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {Cell : Type} [Fintype Cell] [DecidableEq Cell] (cell : N.Site → Cell) (c : Cell)

omit [Fintype P] [Fintype Cell] [DecidableEq Cell] in
private theorem wire_injective (v : N.Site) : Function.Injective (FieldDirectory.wire N v) := by
  rintro (⟨⟨e,he⟩,i⟩ | ⟨⟨e,he⟩,i⟩) (⟨⟨e',he'⟩,j⟩ | ⟨⟨e',he'⟩,j⟩) h
  all_goals simp only [FieldDirectory.wire,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at h
  all_goals cases h
  all_goals rfl

/-- The unique original wire or external port corresponding to a local bank bit. -/
def originalWire : Wire (network N cell c) → Wire N
  | .inl ⟨e,i⟩ => .inl ⟨e.val,i⟩
  | .inr ⟨.inl e,i⟩ => .inl ⟨e.val.val,i⟩
  | .inr ⟨.inr p,i⟩ => .inr ⟨p.val,i⟩

omit [Fintype P] [Fintype Cell] in
/-- A local private bit, crossing bit and external bit can never alias at this component. -/
theorem originalWire_injective : Function.Injective (originalWire N cell c) := by
  rintro (⟨⟨e,he⟩,i⟩ | ⟨(⟨⟨e,he⟩,hc⟩ | ⟨e,he⟩),i⟩)
    (⟨⟨e',he'⟩,j⟩ | ⟨(⟨⟨e',he'⟩,hc'⟩ | ⟨e',he'⟩),j⟩) h
  all_goals simp only [originalWire,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at h
  all_goals cases h
  all_goals first | rfl | exact False.elim (he' (he.1.trans he.2.symm))
                  | exact False.elim (he (he'.1.trans he'.2.symm))

omit [Fintype P] [Fintype Cell] in
private theorem crossing_end (e : Boundary N cell c) :
    N.src e.val.val = (endpoint N cell c e).val ∨ N.dst e.val.val = (endpoint N cell c e).val := by
  unfold endpoint
  split <;> simp

/-- Each incident lane at a fine site in the cell comes from the exact
corresponding internal or external lane at that original site. -/
def originalLane (v : (network N cell c).Site) : Lane (network N cell c) v → Lane N v.val
  | .inl ⟨e,i⟩ => .inl ⟨⟨e.val.val, e.property.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩,i⟩
  | .inr ⟨⟨.inl e,h⟩,i⟩ => .inl ⟨⟨e.val.val, (crossing_end N cell c e).imp
      (fun he => he.trans (congrArg Subtype.val h)) (fun he => he.trans (congrArg Subtype.val h))⟩,i⟩
  | .inr ⟨⟨.inr p,h⟩,i⟩ => .inr ⟨⟨p.val,congrArg Subtype.val h⟩,i⟩

omit [Fintype P] [Fintype Cell] in
private theorem originalLane_wire (v : (network N cell c).Site) (l : Lane (network N cell c) v) :
    wire N v.val (originalLane N cell c v l) = originalWire N cell c (wire (network N cell c) v l) := by
  rcases l with ⟨e,i⟩ | ⟨⟨e | p,h⟩,i⟩ <;> rfl

omit [Fintype P] [Fintype Cell] in
private theorem originalLane_inj (v : (network N cell c).Site) :
    Function.Injective (originalLane N cell c v) := by
  intro a b h
  apply wire_injective
  apply originalWire_injective N cell c
  simp only [← originalLane_wire, h]

omit [Fintype Cell] in
/-- Restricting to the local bank keeps every physical site at its original
degree bound, including loops and a boundary word that crosses a cell edge. -/
theorem lane_card_le (v : (network N cell c).Site) :
    Fintype.card (Lane (network N cell c) v) ≤ Fintype.card (Lane N v.val) := by
  exact Fintype.card_le_of_injective _ (originalLane_inj N cell c v)

variable {F : Type*} [Fintype F]

omit [Fintype Cell] in
/-- A literal trivalent site needs at most three locally numbered lane addresses
and eight scalar positions, even though many such sites share a public box. -/
theorem site_factor_size (table : N.Tables F) (v : (network N cell c).Site)
    (bound : Fintype.card (Lane N v.val) ≤ 3) :
    (addresses (network N cell c) v).length ≤ 3 ∧
    (rowIds (network N cell c) (tables N cell c table) v).length ≤ 8 := by
  apply literal_size (network N cell c) (tables N cell c table) v
  apply le_trans _ bound
  simp only [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (originalLane N cell c v) (originalLane_inj N cell c v)

omit [Fintype Cell] in
/-- The sparse factor at one genuine site returns its fine-table field value
on the actual local hidden assignment and supplied public boundary. -/
theorem observe_site (table : N.Tables F) (v : (network N cell c).Site)
    (z : N.InsideAssignment cell c) (a x) (tail : ℕ → Bool) (copy : ℕ) :
    (factor (network N cell c) (tables N cell c table) v).observe
      (bank (network N cell c) z (ports N cell c a x) tail) 0 copy =
      some (false,some (Fintype.equivFin F (Diagonal.CellEntries.fineFactor cell table c z v a x)).val) := by
  rw [observe_factor]
  congr 4

end FiniteLocalCell

end BorderVNP
end Computability
end OAI

end
