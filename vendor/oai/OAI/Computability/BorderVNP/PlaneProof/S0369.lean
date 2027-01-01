module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0358
public import OAI.Computability.BorderVNP.PlaneProof.S0332
public import OAI.Computability.BorderVNP.PlaneProof.S0322
public import OAI.Computability.BorderVNP.PlaneProof.S0342
public import OAI.Computability.BorderVNP.PlaneProof.S0359
public import OAI.Computability.BorderVNP.PlaneProof.S0076
public import OAI.Computability.BorderVNP.PlaneProof.S0351
public import OAI.Computability.BorderVNP.PlaneProof.S0357
public import OAI.Computability.BorderVNP.PlaneProof.S0249
public import OAI.Computability.BorderVNP.PlaneProof.S0360
public import OAI.Computability.BorderVNP.PlaneProof.S0310
public import OAI.Computability.BorderVNP.PlaneProof.S0314
public import OAI.Computability.BorderVNP.PlaneProof.S0250

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenBottomSeed

/-! # The actual public frozen directory at the routed seed

The repeated box and its public incidence ties have the same static integers
for every hidden route choice and one-copy factor list. Their site and wire
names come solely from the finite directed deck grid. A loop contributes a
single incident cable row, and each tile has one attached grouped port.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Seed

open Crossing Cover DeckGrid CellSparse BottomRepeat BottomReports InheritedBank Diagonal.ExternalSew
open scoped Classical
variable {D q depth : ℕ} (n r : ℕ)
local notation "V₀" => Fin q → Deck (depth+2)
local notation "T₀" => GridHosts.tileCount q depth
/-- The same equality used to enumerate the deck-grid incidence subtypes. -/
noncomputable local instance publicDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
variable (order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2)))
variable (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The public padded Cayley grid with its unique grouped port on each tile.
Its definition does not take a verifier witness or a stored private table. -/
noncomputable abbrev layout : Network D (Fin T₀) (fun _ => GridHosts.inputBlockWidth r n q depth) where
  Site := V₀
  Edge := V₀ × Direction q
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Prod.fst
  dst e := e.1 * step q (depth+2) e.2
  width _ := seedChannelWidth n r q depth
  attach := order
  position v := (position v).val
  in_ball v := (position v).property

variable {qe qa : ℕ} (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe) (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (copies : ℕ)
local notation "G₀" => layout n r order position
local notation "S₀" => seedSiteCapacity n r q depth
local notation "K₀" => seedBoxCapacity n r q depth (Fintype.card (Direction q))

/-- True one-copy work stride of the public tile, including both padding areas. -/
noncomputable def stride (c : V₀) := bottomStride (3*S₀+incoming G₀ c) S₀

/-- The actual public birth directory, containing one five-field reference
and all nine-field ties in the evaluator's order. -/
noncomputable def rows (c : V₀) : List Record :=
  .box 0 0 copies (stride n r order position c) :: ties G₀ channels groups c copies (3*S₀) (stride n r order position c)

private theorem attached_card (c : V₀) : Fintype.card (Attached G₀ c) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨⟨order.symm c,order.apply_symm_apply _⟩,fun j => Subtype.ext
    (order.injective (j.property.trans (order.apply_symm_apply c).symm))⟩

/-- Exactly one record for the box, one for the grouped port, and one per
distinct incident directed channel. -/
theorem rows_length (c : V₀) :
    (rows n r order position channels groups copies c).length = 2+Fintype.card (Incident G₀ c) := by
  have ha := attached_card n r order position c
  simp only [rows,List.length_cons,ties_length,Row,Fintype.card_sum,ha]
  omega

/-- At most two incident records per direction; coincident endpoints share
one row of the real grid. -/
theorem rows_length_le (c : V₀) :
    (rows n r order position channels groups copies c).length ≤ 2+2*Fintype.card (Direction q) := by
  rw [rows_length]
  exact Nat.add_le_add_left (GridPadding.cayley_ends (step q (depth+2)) c) 2

/-- Exact scalar field count of an arbitrary stored birth row, including its opcode. -/
theorem row_fields (c : V₀) (u : Record) (hu : u ∈ rows n r order position channels groups copies c) :
    (marked u).length = 5 ∨ (marked u).length = 9 := by
  rcases List.mem_cons.mp hu with rfl | h
  · exact Or.inl rfl
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact Or.inr rfl

/-- Repetition scales the entire canonical incoming slab by the number of
copies, including local loops and zero-width inputs. -/
theorem incoming_wide (c : V₀) : incoming (wide G₀ copies) c = copies*incoming G₀ c := by
  rw [incoming_eq_widths,incoming_eq_widths,Nat.mul_add]
  unfold incidentWidth portWidth
  rw [Finset.mul_sum,Finset.mul_sum]

/-- The public stride fits the same cap paid by the real private site. -/
theorem stride_le (c : V₀) : stride n r order position c ≤ K₀ := by
  have ha := attached_card n r order position c
  have hi : Fintype.card (Incident G₀ c) ≤ 2*Fintype.card (Direction q) := GridPadding.cayley_ends _ c
  have inc : incoming G₀ c = Fintype.card (Incident G₀ c)*seedChannelWidth n r q depth+
      GridHosts.inputBlockWidth r n q depth := by
    rw [incoming_eq_widths]
    change (∑ _ : Incident G₀ c, seedChannelWidth n r q depth) +
      (∑ _ : Attached G₀ c,GridHosts.inputBlockWidth r n q depth) = _
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,ha,one_mul]
  have he := Nat.mul_le_mul_right (seedChannelWidth n r q depth) hi
  unfold stride bottomStride seedBoxCapacity
  rw [inc]
  omega

/-- Uniform largest stored scalar. It covers the single-copy stride and copy
multiplicity even when the expanded area of an empty bundle is zero. -/
noncomputable def scalarCap (n r q depth copies : ℕ) :=
  let K := seedBoxCapacity n r q depth (Fintype.card (Direction q))
  max 2 (max copies (max K (2*copies*K)))

/-- Every scalar actually present in this site's public frozen tape fits the
published uniform bound, including all bases of empty incidence rows. -/
theorem scalar_le (c : V₀) (u : Record) (hu : u ∈ rows n r order position channels groups copies c)
    (z : Kind × ℕ) (hz : z ∈ marked u) : z.2 ≤ scalarCap n r q depth copies := by
  let d := stride n r order position c
  let s := bornWith G₀ channels groups c copies (3*S₀) d []
  have h := bornWith_scalarBound G₀ channels groups c copies (3*S₀) d [] (Nat.le_add_right _ _)
  have hm : z ∈ s.markedWords := List.mem_flatMap.mpr ⟨u,by simpa [s,bornWith,Site.rows,rows,d] using hu,hz⟩
  have bound := h z hm
  change z.2 ≤ max 2 (max copies (max d (copies*d+incoming (wide G₀ copies) c))) at bound
  have hd := stride_le n r order position c
  have hinc : incoming G₀ c ≤ d := by unfold d stride bottomStride; omega
  rw [incoming_wide] at bound
  have h1 := Nat.mul_le_mul_left copies hd
  have h2 := Nat.mul_le_mul_left copies (hinc.trans hd)
  change z.2 ≤ max 2 (max copies (max K₀ (2*copies*K₀)))
  rw [Nat.mul_assoc]
  change d ≤ K₀ at hd
  change copies*d ≤ copies*K₀ at h1
  omega

local notation "rs₀" => rows n r order position channels groups copies
local notation "C₀" => scalarCap n r q depth copies

/-- A wider common production word can be used by the complete history frame. -/
theorem fits_of_width {width : ℕ} (room : C₀ < 2^width) : Bottom.Fits rs₀ width :=
  fun c u hu z hz => (scalar_le n r order position channels groups copies c u hu z hz).trans_lt room

/-- The binary size of the uniform scalar cap is a sufficient actual producer width. -/
theorem fits : Bottom.Fits rs₀ (C₀).size :=
  fits_of_width n r order position channels groups copies (Nat.lt_size_self _)

/-- Total number of real frozen birth records across the grid, including any
explicit disabled reservations supplied by the caller. -/
theorem row_slots (holes : ℕ) : Fintype.card (Bottom.Row rs₀ holes) ≤
    T₀*(2+2*Fintype.card (Direction q))+holes := by
  rw [Bottom.card_rows]
  apply Nat.add_le_add_right
  apply (Finset.sum_le_sum (fun c _ => rows_length_le n r order position channels groups copies c)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]

/-- The frozen scalar-bit directory stores at most nine words per real row.
Disabled reservations contribute no payload bits, for any width. -/
theorem payload_slots (holes width : ℕ) : Fintype.card (Bottom.Payload rs₀ holes width) ≤
    T₀*(2+2*Fintype.card (Direction q))*9*width := by
  rw [Bottom.card_payload]
  apply Nat.mul_le_mul_right
  rw [Fintype.sum_sum_type]
  simp only [Bottom.fields, List.length_nil,Finset.sum_const_zero,Nat.add_zero]
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun (a : Σ c, Fin (rs₀ c).length) _ => show (marked (rs₀ a.1)[a.2.val]).length ≤ 9 from by
      have h := row_fields n r order position channels groups copies a.1 _ (List.getElem_mem a.2.isLt)
      omega)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at hh
  apply hh.trans
  apply Nat.mul_le_mul_right
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simpa only [Bottom.card_rows,Nat.add_zero] using row_slots n r order position channels groups copies 0

/-- All emitted output pins of the real leaf frame, counting every live bit,
owner field, disabled slot, and immutable scalar bit. -/
theorem pin_count (holes width ownerWidth : ℕ) :
    Fintype.card (Pins (Bottom.Row rs₀ holes) (Bottom.Payload rs₀ holes width) ownerWidth) ≤
      (T₀*(2+2*Fintype.card (Direction q))+holes)*(1+ownerWidth)+
        T₀*(2+2*Fintype.card (Direction q))*9*width := by
  have eq : Fintype.card (Pins (Bottom.Row rs₀ holes) (Bottom.Payload rs₀ holes width) ownerWidth) =
      Fintype.card (Bottom.Row rs₀ holes)*(1+ownerWidth)+Fintype.card (Bottom.Payload rs₀ holes width) := by
    simp only [Pins,Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,Fintype.card_fin]
  rw [eq]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (row_slots n r order position channels groups copies holes))
    (payload_slots n r order position channels groups copies holes width)

/-- Two shared constant gates suffice to produce all owners, active bits and
frozen scalar bits for the published bottom grid. -/
theorem frame_size {σ : Type*} [Fintype σ] (holes width : ℕ) {d : ℕ} (id : V₀ ↪ Fin (2^d)) :
    (Bottom.frame (σ := σ) rs₀ holes width id).size ≤ 2 := Bottom.frame_size ..

end Packing.Inherited.FrozenTape.Seed

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse Cover GridPlacement BottomReports BottomGridBank Inherited Inherited.FrozenTape
open Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire TeamContraction VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s) (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (copies : ℕ)

local notation "site₀" => fun c => W.seedBorn position code sites edges ports channels groups c copies
local notation "rs₀" => Seed.rows n r order position channels groups copies
local notation "w₀" => Nat.size (Seed.scalarCap n r q depth copies)

/-- The native site's public history consists exactly of the static deck-grid
rows, with no dependence on its opaque one-copy description. -/
theorem seedBorn_frozen_rows (c : Fin q → Deck (depth+2)) :
    ((site₀) c).rows = rs₀ c := by
  simp only [seedBorn,born,Site.rows,List.reverse_singleton,List.flatten_cons,List.flatten_nil,
    List.append_nil,List.singleton_append]
  rfl

/-- The bottom leaf frame fits directly into a caller's wider common word
format and satisfies the complete frozen-directory image on that format. -/
theorem seedBorn_frozen_image_at_width {σ : Type*} [Fintype σ] {ownerWidth width : ℕ}
    (id : (Fin q → Deck (depth+2)) ↪ Fin (2^ownerWidth)) (holes : ℕ) (x : σ → Bool)
    (room : Seed.scalarCap n r q depth copies < 2^width) :
    (Bottom.schema rs₀ holes width).Image ((Bottom.frame rs₀ holes width id).eval x)
      (id.trans Fin.valEmbedding) (site₀) :=
  Bottom.image rs₀ holes width id (Seed.fits_of_width n r order position channels groups copies room)
    x (site₀) (W.seedBorn_frozen_rows position code sites edges ports channels groups copies)

/-- The shared Boolean constant frame emits the actual marked field words
and site owners of every physical bottom birth. -/
theorem seedBorn_frozen_image {σ : Type*} [Fintype σ] {ownerWidth : ℕ}
    (id : (Fin q → Deck (depth+2)) ↪ Fin (2^ownerWidth)) (holes : ℕ) (x : σ → Bool) :
    (Bottom.schema rs₀ holes w₀).Image ((Bottom.frame rs₀ holes w₀ id).eval x)
      (id.trans Fin.valEmbedding) (site₀) :=
  W.seedBorn_frozen_image_at_width position code sites edges ports channels groups copies id holes x
    (Nat.lt_size_self _)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryHistoryTemplate

/-! # Fixed geometry slots for the complete frozen history and final binding rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse CellSparse.Packet Packing.Inherited Packing.BankPacket Packing.Word
open FrozenTape LiveWords

variable {a C cap d t : ℕ} {R B U V E Orig : Type}

/-- One anchor for every physical site ID, one spare anchor for all inactive
source slots, then the complete frozen history and the final incidence bindings. -/
abbrev Slot (a : ℕ) (R U : Type) := Fin a ⊕ Option (R ⊕ U)

/-- Public scalar field roles at a physical row piece: final bit and box
offsets followed by the immutable numerically encoded record columns. -/
abbrev Field (cap : ℕ) := Bool ⊕ Fin cap

/-- The global chronological order of public rows, with a separate anchor
slot for every physical private/public box table. -/
def roster (a : ℕ) (S : Schema R B) (L : Schema U V) : List (Slot a R U) :=
  (List.finRange a).map Sum.inl ++ [.inr none] ++ S.rows.map (fun r => .inr (some (.inl r))) ++
    L.rows.map (fun r => .inr (some (.inr r)))

/-- Global ordinal of the real site anchor. -/
def anchorSlot (S : Schema R B) (L : Schema U V) (j : Fin a) : Fin (roster a S L).length :=
  ⟨j.val,by simp [roster]; omega⟩

/-- Real records are grouped ahead of the inactive anchor, which is distinct
from every old or newly introduced network site. -/
def holeSlot (a : ℕ) (S : Schema R B) (L : Schema U V) : Fin (roster a S L).length :=
  ⟨a,by simp [roster]⟩

theorem anchorSlot_get (S : Schema R B) (L : Schema U V) (j : Fin a) :
    (roster a S L).get (anchorSlot S L j) = Sum.inl j := by
  simp [anchorSlot,roster,List.get_eq_getElem,List.append_assoc,List.getElem_append_left]

theorem holeSlot_get (a : ℕ) (S : Schema R B) (L : Schema U V) :
    (roster a S L).get (holeSlot a S L) = Sum.inr none := by
  simp [holeSlot,roster,List.get_eq_getElem,List.append_assoc,List.getElem_append_right]

/-- Active-owner interpretation of the native enable and sparse public owner words. -/
def name (a : ℕ) (x : Pins R B d → Bool) (r : R) : Option (Fin a) :=
  if h : x (.inl (r,.inl ())) ∧ owner x r < a then some ⟨owner x r,h.2⟩ else none

/-- A real index is selected exactly when both native source columns select it. -/
theorem name_eq (x : Pins R B d → Bool) (r : R) (j : Fin a) :
    name a x r = some j ↔ x (.inl (r,.inl ())) = true ∧ owner x r=j.val := by
  unfold name
  split <;> rename_i h
  · simp [h.1,Fin.ext_iff]
  · simp only [reduceCtorEq,false_iff]
    rintro ⟨yes,key⟩
    exact h ⟨yes,key ▸ j.isLt⟩

/-- Destination site of every real history piece; the spare slot carries padding. -/
def siteOf (x : Pins R B d → Bool) (y : Pins U V t → Bool) : Slot a R U → Option (Fin a)
  | .inl i => some i
  | .inr none => none
  | .inr (some (.inl r)) => name a x r
  | .inr (some (.inr u)) => name a y u

/-- Actual final site anchor of a complete public source piece. -/
def anchor (S : Schema R B) (L : Schema U V) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (i : Fin (roster a S L).length) : Fin (roster a S L).length :=
  (siteOf x y ((roster a S L).get i)).elim (holeSlot a S L) (anchorSlot S L)

/-- Final cell of a public piece, with the one extra skipped cell for holes. -/
def cellOf (S : Schema R B) (L : Schema U V) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (cells : Fin a → Fin C) (i : Fin (roster a S L).length) : Fin (C+1) :=
  (siteOf x y ((roster a S L).get i)).elim (Fin.last C) (fun j => (cells j).castSucc)

/-- The actual global cell key agrees with that of its regrouping anchor for
both live and inactive rows. -/
theorem anchored (S : Schema R B) (L : Schema U V) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (cells : Fin a → Fin C) (i : Fin (roster a S L).length) :
    cellOf S L x y cells (anchor S L x y i) = cellOf S L x y cells i := by
  unfold anchor cellOf
  cases h : siteOf x y ((roster a S L).get i) with
  | none => simp only [Option.elim_none,holeSlot_get,siteOf]
  | some j => simp only [Option.elim_some,anchorSlot_get,siteOf]

/-- Positional scalar operands of an immutable physical row, inside the
fixed common scalar alphabet of the private initializer. -/
def pin (ts : List Kind) (room : ts.length≤cap) (i : Fin ts.length) : Field cap := .inr (i.castLE room)

/-- Frozen historical records receive both final prefixes. Absolute final wire
bindings read the same finite tagged ABI with their original absolute operands. -/
def format (S : Schema R B) (L : Schema U V) (sh : ∀ r, (S.tags r).length≤cap)
    (lh : ∀ r, (L.tags r).length≤cap) : Slot a R U → List (RecordCode (Field cap))
  | .inl _ | .inr none => []
  | .inr (some (.inl r)) => [(Stored.fromTags (S.tags r) (pin _ (sh r))).placed
      (.field (.inl false)) (.field (.inl true))]
  | .inr (some (.inr u)) => [Stored.fromTags (L.tags u) (pin _ (lh u))]

/-- Actual static template for the joined public geometry stage. Each original
opaque table is placed once, at its site anchor, independently of all row copies. -/
def template (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
    (privateWires : Fin (C+1) → E) (reports : Fin (C+1) → List (List E)) :
    Template E (Field cap) Orig (roster a S L).length (C+1) where
  boxes i := ((roster a S L).get i).elim boxes (fun _ => [])
  format i := format S L sh lh ((roster a S L).get i)
  privateWires := privateWires
  reports := reports

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBoxRosterSupport

/-! # Which rows of the fixed physical roster depend on the original factors

Only a copy of a true original site can change when an original factor
array changes. The copy is at its actual cumulative physical offset. This
allows the public one-copy table directory to be built with empty original
bodies and the opaque entries filled separately at the true original rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.BoxRoster

open Crossing Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicCapacity CellSparse
open Diagonal.ExternalSew.RowTrace
open scoped Classical

/-- Distinct results of the extended subdivision array come from a changed
original entry at exactly the same numeric address. -/
theorem subdivided_difference {s : Shape} {α : Type*} (extra : ℕ) (a b : Fin s.sites → List α)
    (i : Fin (s.subdivide extra).sites) (h : subdivided extra a i ≠ subdivided extra b i) :
    ∃ v, i.val = v.val ∧ a v ≠ b v := by
  by_cases hi : i.val < s.sites
  · exact ⟨⟨i.val,hi⟩,rfl,by simpa [subdivided,hi] using h⟩
  · simp [subdivided,hi] at h

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (number : e.Entry → ℕ)
variable {k rounds : ℕ} {V : ℕ → ℕ} (seeds : Fin rounds → ℕ)
    (rect : ∀ j : Fin rounds, V (j.val+1) = siteCapacity e (k*V j.val) (seeds j))
    (a b : Fin (V 0) → List (List Factor))

/-- Distinct bodies in the two complete inner rosters identify a genuine
changed input slot and its actual public row-major bundle address. -/
theorem steps_difference (j : ℕ) (hj : j ≤ rounds) (r : Fin (V j))
    (h : steps e number seeds rect a j r ≠ steps e number seeds rect b j r) :
    ∃ (u : Fin (k^j)) (v : Fin (V 0)),
      r.val = flatOffset (fun l (z : Fin k) => z.val*V l) j u + v.val ∧ a v ≠ b v := by
  induction j with
  | zero => exact ⟨0,r,by simp [flatOffset],h⟩
  | succ j ih =>
    have lt : j < rounds := Nat.lt_of_succ_le hj
    let idx : Fin rounds := ⟨j,lt⟩
    let cast := finCongr (rect idx)
    obtain ⟨r',rr⟩ := cast.symm.surjective r
    obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective r'
    subst r
    rcases z with z | z
    · obtain ⟨⟨child,row⟩,rfl⟩ := finProdFinEquiv.surjective z
      have diff : steps e number seeds rect a j row ≠ steps e number seeds rect b j row := by
        simpa only [steps,dite_eq_left lt,cast,finCongr_symm,finCongr_apply,Fin.cast_cast,Fin.cast_refl,id_eq,sewn,parallel,Equiv.symm_apply_apply]
          using h
      obtain ⟨u,v,hr,hv⟩ := ih (Nat.le_of_succ_le hj) row diff
      refine ⟨copyIndex k j (child,u),v,?_,hv⟩
      rw [flatOffset_succ]
      change row.val+V j*child.val = child.val*V j + flatOffset _ j u + v.val
      rw [hr,Nat.mul_comm (V j) child.val]
      omega
    · have same : steps e number seeds rect a (j+1) (cast.symm (finSumFinEquiv (.inr z))) =
          steps e number seeds rect b (j+1) (cast.symm (finSumFinEquiv (.inr z))) := by
        simp only [steps,dite_eq_left lt,cast,finCongr_symm,finCongr_apply,Fin.cast_cast,Fin.cast_refl,id_eq,sewn,Equiv.symm_apply_apply]
      exact (h same).elim

end Packing.Inherited.BoxRoster

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedEnrichedOriginalPayload

/-! # The original box payload at its terminal named site

The actual gate-selected outer history sends each original bundle and tile
to an injectively retained vertex. Its exact metadata survives there. This
connects per-site record caps to the private deliveries for the original
box descriptions, even with adaptive intermediate row directories.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity PhysicalEpochs
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
    {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{_,u} deep good V w)

omit [∀ t, Fintype (W t)] in
private theorem transportEnriched {t : ℕ} (child : Fin (fan S) → Admissible good t)
    (data : ∀ i, RecordData (child i).val.pack.layout) {Z Y : ProfileSum (Admissible good (t+1))} (eq : Z = Y)
    (step : ReturnedFields child data Y)
    (sites : ∀ j : Y.Index, Retains (parallelPacks fun i => (child i).val.pack).layout (Y.term j).val.pack.layout)
    (h : ∀ j i v, boxFields (step.field j) ((sites j).site ⟨i,v⟩) = boxFields (data i) v) :
    ∀ j : Z.Index, ∀ i v, boxFields (((congrArg (fun z => ReturnedFields child data z) eq).mpr step).field j)
      (((congrArg (fun (z : ProfileSum (Admissible good (t+1))) =>
        ∀ j : z.Index, Retains (parallelPacks fun i => (child i).val.pack).layout (z.term j).val.pack.layout) eq).mpr sites j).site ⟨i,v⟩) =
      boxFields (data i) v := by cases eq; exact h

/-- The enriched machine preserves the fields at each input vertex in the
chosen child tuple, including its actual before/after public row sorts. -/
theorem enrichedStep_fields (t : ℕ) (ht : t<T) (child : Fin (fan S) → Admissible good t)
    (data : ∀ i, RecordData (child i).val.pack.layout) :
    ∀ q : (M.epoch t child).Index, ∀ i v, boxFields ((M.nodeRecords t child data).field q)
      ((enrichedStepHosts M ht child q).site ⟨i,v⟩) = boxFields (data i) v := by
  simp only [EnrichedOuter.Machine.nodeRecords,enrichedStepHosts,EnrichedOuter.Machine.epoch,dite_eq_left ht]
  apply transportEnriched child data (dite_eq_left ht)
  intro q i v
  let E := M t ht
  let run := E.run child
  exact originalFields E.F E.saveNames run.flat run.initialSites run.originalPack data q i v

variable (bottom : Admissible good 0) (base : RecordData bottom.val.pack.layout)

set_option maxHeartbeats 1200000 in
/-- Both inherited record counts at the true terminal image of a nested
bottom vertex. -/
theorem enrichedNested_fields (t : ℕ) (ht : t ≤ T) (q : (packHistory bottom M.epoch t).Index)
    (v : (parallelLeaves (fun _ : Unit => bottom.val.pack) t
      (leavesEquiv (fan S) Unit t fun _ => ())).layout.Site) :
    let z := originalNames (fun _ : Unit => bottom.val.pack) t (fun _ => ()) v
    boxFields (M.historyFields bottom base t q) ((enrichedNestedHosts M bottom t ht q).site v) = boxFields base z.2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rcases v with ⟨i,v⟩
    let H := packHistory bottom M.epoch t
    let c := fun i : Fin (fan S) => H.term (q.1 i)
    let r := fun i => M.historyFields bottom base t (q.1 i)
    let h := enrichedNestedHosts M bottom t (by omega) (q.1 i)
    exact (enrichedStep_fields M t (by omega) c r q.2 i (h.site v)).trans (ih (by omega) (q.1 i) v)

/-- Each physical description attached to an original bundle/site arrives
at a final site carrying the same private payload and prior descriptor count. -/
theorem enrichedOriginal_fields (q : (packHistory bottom M.epoch T).Index)
    (i : Fin ((fan S)^T)) (v : bottom.val.pack.layout.Site) :
    boxFields (M.historyFields bottom base T q) ((enrichedOuterHosts M bottom q).site ⟨i,v⟩) = boxFields base v := by
  let order := originalNames (fun _ : Unit => bottom.val.pack) T (fun _ : Fin ((fan S)^T) => ())
  let z : (parallelPacks (fun _ : Fin ((fan S)^T) => bottom.val.pack)).layout.Site := ⟨i,v⟩
  have he := enrichedNested_fields M bottom base T le_rfl q (order.symm z)
  change _ = boxFields base (order (order.symm z)).2 at he
  rw [order.apply_symm_apply] at he
  exact he

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryFinalDirectory

/-! # Identifying a sorted sparse cell with its actual network directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open Crossing Shortening CellSparse CellSparse.Packet Packing Packing.Inherited RoutingISA.CellPacket

variable {s C : ℕ} {Orig A : Type}

/-- The actual per-cell task constructed from its numeric source ranges,
externals, one-copy tables, and the site-major geometry output. -/
def Directory.placed (G : Directory (Fin s) Orig C) (c : Fin C) (H : ℕ) (slot : Orig → ℕ)
    (fs : Orig → List Factor) (pub desc ext scratch burst : ℕ) (external : List Bool) : Placed Orig :=
  ⟨G.privateWires c,G.cellBoxes c,G.cellRecords c,G.reports c,slot,H,fs,pub,desc,ext,scratch,burst,external⟩

private theorem actual_table (owner : Fin s → Fin C) (c : Fin C) (xs ys : Fin s → List A)
    (cells : ∀ i, owner i = c → xs i = ys i) :
    (owned c owner (List.finRange s)).flatMap xs = BankBoxOrdinal.table (fun i => (owner i).val) ys c.val := by
  rw [BankBoxOrdinal.table_eq_filtered]
  simp only [Fin.val_inj]
  apply List.flatMap_congr
  intro i hi
  exact cells i (of_decide_eq_true (List.mem_filter.mp hi).2)

variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n) (portID : P ↪ Fin p)
variable (state : N.Site → Site)

/-- Per-slot identification of the actually emitted tables and anchored record blocks
identifies the entire public/opaque cell directory. Empty geometry slots outside
this cell (in particular the inactive sentinel) impose no constraint. -/
theorem Directory.placed_final (G : Directory (Fin s) Orig C) (c : Fin C) (H : ℕ) (slot : Orig → ℕ)
    (fs : Orig → List Factor) (pub desc ext scratch burst : ℕ) (external : List Bool)
    (ordered : G.sites=List.finRange s)
    (tables : ∀ i, G.owner i=c → (G.boxes i).map (Source.factors fs) =
      FinalCell.slots siteID (fun v => (state v).boxes) i)
    (records : ∀ i, G.owner i=c → G.rows i = FinalCell.slots siteID
      (fun v => (state v).placedRows (CellAddresses.siteBase N cell (cell v) siteID (fun z => (state z).size) ⟨v,rfl⟩)
        (FinalCell.firstBox siteID (fun z => (G.owner z).val) state v) ++
        FinalCell.binding N cell siteID edgeID portID state v) i) :
    (G.placed c H slot fs pub desc ext scratch burst external).directory =
      FinalCell.directory (fun z => (G.owner z).val) N cell siteID edgeID portID state c.val (G.reports c) := by
  let target := FinalCell.directory (fun z => (G.owner z).val) N cell siteID edgeID portID state c.val (G.reports c)
  have bx : (G.cellBoxes c).map (Source.factors fs) = target.boxes := by
    rw [FinalCell.directory_boxes]
    simp only [Directory.cellBoxes,ordered,List.map_flatMap]
    exact actual_table G.owner c _ _ tables
  have rr : G.cellRecords c = target.records := by
    rw [FinalCell.directory_rows]
    simp only [Directory.cellRecords,ordered]
    exact actual_table G.owner c _ _ records
  change CellSparse.Directory.mk ((G.cellBoxes c).map (Source.factors fs)) (G.cellRecords c) (G.reports c) = target
  rw [bx,rr]
  rfl

end CellPacketGeometry.SiteWords

namespace RoutingISA.CellPacket.Supplement

open CellSparse
variable {Orig : Type}

/-- The actual supplemental call transports directly to the identified physical
network directory, preserving its private bank, external bits, and tail order. -/
theorem final_payload (p : Placed Orig) (D : Directory) (base : ℕ) (l : Layout) (extra : List Record)
    (physical : p.directory=D) :
    (task l p base extra).payload = Packet.input {D with records := D.records++extra} p.privateWires p.external := by
  have rr : p.rows = D.records := congrArg Directory.records physical
  rw [payload_eq,physical,rr]

end RoutingISA.CellPacket.Supplement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFinalCellSupplement

/-! # The true supplemented private call on the owner-sorted final cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Filter Crossing Shortening CellSparse CellAddresses InheritedBank TeamScales BottomReports
open RoutingISA RoutingISA.CompactMachine RoutingISA.TypedBatch VPVNP.BurstRAM
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0343 (load)

set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

/-- The real supplemental source cursor stays in the cubic compact-field range.
The number and format of the added rows come directly from the original factors. -/
theorem supplement_resources {D M E c gadgets digits : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (state : N.Site → Site) (cell : N.Site → ℕ)
    (hin : ∀ v, (state v).incoming = incoming N v) (hexp : load N cell state c true ≤ M)
    (bundles : List Bundle) (hsum : (bundles.map (fun x => count x.factors)).sum+bundles.length ≤ 2*(M+1))
    (htail : suppliedSize N cell c+gadgets*digits+(bundles.map Bundle.useBits).sum ≤ E)
    (hboxes : ∀ x ∈ bundles, count x.factors ≤ x.header.cap ∧ x.header.copies ≤ 4*(M+E+1)^3 ∧
      x.header.boxBase+x.header.orig+x.header.cap ≤ 4*(M+E+1)^3) :
    let extra := supplements (countBase N cell state c+gadgets*digits) bundles
    extra.length ≤ 2*(M+1) ∧ (∀ rec ∈ extra, Wiring rec) ∧ (∀ rec ∈ extra, Packet.RecordFields rec (4*(M+E+1)^3)) := by
  intro extra
  let start := countBase N cell state c + gadgets*digits
  let V := 4*(M+E+1)^3
  have hbank := (merged_bank_capacity N state cell c hin).trans (Nat.mul_le_mul_left 3 hexp)
  have hp : privateBits N cell state c ≤ 3*M := (Nat.le_add_right _ _).trans hbank
  have hc : M+E+1 ≤ (M+E+1)^3 := Nat.le_self_pow (by decide) _
  have hend : nextCursor start bundles ≤ V := by
    change privateBits N cell state c + suppliedSize N cell c + gadgets*digits + (bundles.map Bundle.useBits).sum ≤
      4*(M+E+1)^3
    omega
  exact ⟨(supplements_length start bundles).trans_le hsum,supplements_wiring start bundles,
    supplements_recordFields start bundles V (by dsimp only [V]; omega) hend hboxes⟩

/-- The actual copied original factors determine the number of supplemental
records, the cursor increments, and the final typed packet. Its fixed native
clock and signed value follow from the genuine bundle bounds. -/
theorem eventually_supplemented_cell (T H B j R k : ℕ) (hH : 9 ≤ H) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ order : ℕ in atTop, ∀ r M E w Z high : ℕ,
      1 ≤ r → (r:ℝ) ≤ 2^((order:ℝ)^ω) → M ≤ TeamScales.width order (1/5) → E ≤ TeamScales.width order (1/4) →
      0 < w → w ≤ order → high.size+1 ≤ B*(logWidth r order+1)^j → 3*M+Z ≤ 4*(M+E+1)^3 →
      ∀ {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
        (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
        (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ) (external : List Bool),
      (∀ v, owner (siteID v) = cell v) → (∀ v, (state v).incoming = incoming N v) →
      (∀ v, (state v).Schema) → load N cell state c false ≤ M → load N cell state c true ≤ M →
      gadgets ≤ M+1 → digits ≤ M+1 → digits ≤ R*(logWidth r order+1)^k → external.length ≤ E →
      (∀ v ∈ sites siteID owner c, (state v).ScalarBound Z) →
      (∀ v ∈ sites siteID owner c, (state v).RowBound H) →
      (∀ v, (state v).TableBound T) → (∀ v, (state v).SplitFields (4*(M+E+1)^3) high) →
      ∀ bundles : List Bundle, (bundles.map (fun x => count x.factors)).sum + bundles.length ≤ 2*(M+1) →
      suppliedSize N cell c + gadgets*digits + (bundles.map Bundle.useBits).sum ≤ E →
      (∀ x ∈ bundles, count x.factors ≤ x.header.cap ∧ x.header.copies ≤ 4*(M+E+1)^3 ∧
        x.header.boxBase+x.header.orig+x.header.cap ≤ 4*(M+E+1)^3) →
      let start := countBase N cell state c + gadgets*digits
      let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits external)
        (supplements start bundles)
      let words := CompactFrame.pack w (Packet.input input.directory input.privateWires input.external)
      words.length ≤ TeamScales.width order (1/2) ∧ cellClock w input ≤ order^25 ∧
        ∑ o ∈ choices cellDriver order words, o.2.value = input.weight := by
  obtain ⟨ω,hω,hw⟩ := eventually_cell_with_wiring T H B j R k hH
  refine ⟨ω,hω,?_⟩
  filter_upwards [hw] with order bound
  intro r M E w Z high hr hrω hM hE hw hwn hhigh hz D s m p P inst bits N cell siteID edgeID portID owner state
    c gadgets digits external howner hin hschema hpub hexp hg hd hdigits hext hscalar hrows htables hfactors
    bundles hsum htail hboxes
  let start := countBase N cell state c + gadgets*digits
  have checks := supplement_resources N state cell hin hexp bundles hsum htail hboxes
  apply bound r M E w Z high hr hrω hM hE hw hwn hhigh hz N cell siteID edgeID portID owner state
    c gadgets digits external howner hin hschema hpub hexp hg hd hdigits hext hscalar hrows htables hfactors
    (supplements start bundles)
  · exact checks.1
  · exact checks.2.1
  · exact checks.2.2

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteProfileInputs

/-! # Physical routing sources on the chosen profile return

The signed startup initializes the processor words, substitution bank and
broadcast operands. These three source regions lie below the true geometry
scratch and delivery directory. The private placement and publication stages
preserve them while writing the compact delivery count in field nine.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots Packing
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0290 (PinClear.read)

variable {w d : ℕ} {P : Pins.Layout}

/-- Physical inputs for one team at the routing scheduler entry. -/
structure ProfileRouteInputs (F : Pins.ProcessorFields P) (f : BroadcastFrame)
    (pub : Arg → Word w) (guess : ℕ → Bool) (m : Memory w) : Prop where
  physical : F.ContainsInput m
  substituted : Pins.SubstitutionAt P guess m
  broadcast : f.At (readings pub) (readings m)

variable {f : BroadcastFrame} {pub : Arg → Word w} {guess : ℕ → Bool} {m after : Memory w}

/-- Agreement on the original input, frozen index and seven broadcast words suffices
to transfer the actual routing sources, independently of the other frame fields. -/
theorem ProfileRouteInputs.congr {F : Pins.ProcessorFields P} (src : ProfileRouteInputs F f pub guess m)
    (input : ∀ a < F.header.length, after a = m a)
    (pins : ∀ j < P.count, after (P.ibase+j) = m (P.ibase+j))
    (frame : ∀ k ∈ [0,1,2,3,4,5,25], after ((pub 0).val+k) = m ((pub 0).val+k)) :
    ProfileRouteInputs F f pub guess after := by
  refine ⟨fun a ha => (input a ha).trans (src.physical a ha),fun j hj => (pins j hj).trans (src.substituted j hj),?_⟩
  have eq (k : ℕ) (hk : k ∈ [0,1,2,3,4,5,25]) :
      frameField (readings pub) (readings after) k = frameField (readings pub) (readings m) k :=
    congrArg Fin.val (frame k hk)
  simpa only [BroadcastFrame.At,eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),
    eq 3 (by decide),eq 4 (by decide),eq 5 (by decide),eq 25 (by decide)] using src.broadcast

/-- A prepared native memory retains the original input and seven broadcast operands
and has exactly the selected pin array. This form applies also to a finite profile
startup that reads the broadcast without installing a reference packet. -/
theorem profileRouteInputs_of_prepared {F : Pins.ProcessorFields P} {fresh : ℕ}
    (input : F.ContainsInput m) (frame : f.At (readings pub) (readings m)) (sep : Pins.Separated P)
    (inputClear : PinClear P 0 F.header.length) (frameClear : PinClear P (pub 0).val 112)
    (tapeRoom : F.header.length ≤ fresh) (frameRoom : (pub 0).val+112 ≤ fresh)
    (pinRoom : P.ibase+P.count ≤ fresh)
    (resident : ∀ j < fresh, after j = Pins.preparedMemory P guess m P.count j) :
    ProfileRouteInputs F f pub guess after := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have keep := PinClear.read inputClear guess m x hx
    rw [Nat.zero_add] at keep
    exact (resident x (hx.trans_le tapeRoom)).trans (keep.trans (input x hx))
  · intro j hj
    exact (resident _ (by omega)).trans (Pins.preparedMemory_substitute P guess m sep le_rfl hj)
  · have keep (k : ℕ) (hk : k < 112) :
        frameField (readings pub) (readings after) k = frameField (readings pub) (readings m) k :=
      congrArg Fin.val ((resident ((pub 0).val+k) (by omega)).trans (PinClear.read frameClear guess m k hk))
    simpa only [BroadcastFrame.At,keep 0 (by decide),keep 1 (by decide),keep 2 (by decide),
      keep 3 (by decide),keep 4 (by decide),keep 5 (by decide),keep 25 (by decide)] using frame

variable (a : StartupArena) (team : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d)
local notation "L" => PacketOperands.layout (a.operands team slot packet)

/-- The original processor tapes end exactly at the boot frame, and the entire
substitution bank and 112-word frame precede the first available scratch word. -/
theorem routeInput_room (F : Pins.ProcessorFields L) :
    F.header.length = a.frame ∧ a.frame+112 ≤ a.next ∧
      a.frame+112 ≤ (L).ibase ∧ (L).ibase+(L).count ≤ a.next := by
  have stride : (L).stride = a.stride := by
    change a.literal+(a.teams-1)*a.link+a.literal = 2*a.literal+(a.teams-1)*a.link
    omega
  refine ⟨by rw [F.header_length,stride]; rfl,?_⟩
  change a.frame+112 ≤ a.frame+112+a.copied+a.header+a.count+a.count ∧
    a.frame+112 ≤ a.frame+112+a.copied+a.header ∧
    a.ibase+a.count ≤ a.ibase+a.count+a.count
  omega

private theorem pinSeparated : Pins.Separated L := by
  have stride : (L).stride = a.stride := by
    change a.literal+(a.teams-1)*a.link+a.literal = 2*a.literal+(a.teams-1)*a.link
    omega
  apply Pins.Separated.of_intervals
  · rw [stride]
    change a.frame ≤ a.frame+112+a.copied+a.header
    omega
  · rw [stride]
    change a.frame ≤ a.frame+112+a.copied+a.header+a.count
    omega
  · exact .inl le_rfl

variable {F : Pins.ProcessorFields (a.operands team slot packet).layout}
variable {A : AdviceLayout} {bits : List Bool} {z : Bank w} {saved : Memory w}

/-- At any true geometry return, the signed boot and concrete prepared-memory
residence recover all three routing inputs for exactly that path's pin choices. -/
theorem profileRouteInputs_of_boot (base : (pub 0).val = a.frame)
    (boot : JointHeader.BootHeaderState F f A packet pub bits z saved)
    (resident : ∀ j < a.next, after j = Pins.preparedMemory L guess saved (L).count j) :
    ProfileRouteInputs F f pub guess after := by
  obtain ⟨input,fr,_,last⟩ := routeInput_room a team slot packet F
  have clear := arena_pin_clear a team slot packet
  exact profileRouteInputs_of_prepared boot.input boot.frame.broadcast (pinSeparated a team slot packet)
    (F.header_length ▸ clear.1) (base ▸ clear.2.1) (by omega) (base ▸ fr) last resident

/-- The low-memory part of the actual chosen-profile path certificate contains its
boot return and its own native substitution choices. -/
theorem BootResidence.routeInputs {k : ℕ} {mac : TeamOpcode.Macros w 8} {bank : Bank w}
    {initial : Memory w} {g : Fin k → Bool} (base : (pub 0).val = a.frame)
    (path : BootResidence (F := F) a team slot packet f A pub mac bits initial bank g after) :
    ProfileRouteInputs F f pub (Pins.extendGuess g) after := by
  obtain ⟨_,_,_,_,boot,resident⟩ := path
  exact profileRouteInputs_of_boot a team slot packet base boot resident

/-- The actual geometry interpreter supplies residence directly from its protected
prefix when run on the memory returned by native pin preparation. -/
theorem GeometryReturn.routeInputs {o fresh dest clock : ℕ} {output : Fin o → ℕ}
    {mac : TeamOpcode.Macros w 8} {s t : Bank w} {trace : List (TeamRAM.Event w)}
    (base : (pub 0).val = a.frame) (boot : JointHeader.BootHeaderState F f A packet pub bits z saved)
    (geo : GeometryReturn pub mac s (Pins.preparedMemory L guess saved (L).count) fresh dest clock output trace t after)
    (lower : a.next ≤ fresh) : ProfileRouteInputs F f pub guess after :=
  profileRouteInputs_of_boot a team slot packet base boot fun j hj => geo.preserved j (hj.trans_le lower)

/-- After the real private placement and directory publication, every word below
the first delivery record survives except the field where publication stores the count. -/
theorem directoryPublished_low {frame origin edges cells entries desc gap next : ℕ}
    {before placed : Memory w} (rows : List Directory.Row)
    (place : (RoutingOutputs.privateLayout frame origin edges cells entries desc gap).Image
      (readings before) entries (readings placed)) (room : next ≤ origin)
    (x : ℕ) (hx : x < next) (other : x ≠ frame+9) :
    Directory.ISA.publish placed frame next rows x = before x := by
  rw [CableTriples.published_outside placed frame next rows x other (Or.inl hx)]
  apply Fin.ext
  exact RoutingOutputs.private_before_ends place x (by dsimp [RoutingOutputs.bases]; omega)

/-- All physical source predicates hold on the memory from which the native
public group schedule starts. The delivery rows may have arbitrary contents. -/
theorem ProfileRouteInputs.atPublishedDirectory {origin edges cells entries desc gap : ℕ}
    {placed : Memory w} (src : ProfileRouteInputs F f pub guess m) (base : (pub 0).val = a.frame)
    (rows : List Directory.Row) (place : (RoutingOutputs.privateLayout a.frame origin edges cells entries desc gap).Image
      (readings m) entries (readings placed)) (room : a.next ≤ origin) :
    ProfileRouteInputs F f pub guess (Directory.ISA.publish placed a.frame a.next rows) := by
  obtain ⟨input,fr,ib,last⟩ := routeInput_room a team slot packet F
  apply src.congr
  · intro x hx
    rw [input] at hx
    exact directoryPublished_low rows place room x (by omega) (by omega)
  · intro j hj
    exact directoryPublished_low rows place room _ (by omega) (by omega)
  · intro k hk
    rw [base]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    exact directoryPublished_low rows place room _ (by omega) (by omega)

/-- The compact demand stream is compiled from the real placements at the end of the
private pass. This specializes the low-source proof to the exact pre-schedule state
published by the physical profile path. -/
theorem BootResidence.demandInputs {k origin edges cells gap : ℕ} {mac : TeamOpcode.Macros w 8}
    {bank : Bank w} {initial placed : Memory w} {g : Fin k → Bool}
    (base : (pub 0).val = a.frame) (D : Directory.Layout)
    (path : BootResidence (F := F) a team slot packet f A pub mac bits initial bank g after)
    (place : (RoutingOutputs.privateLayout a.frame origin edges cells D.entries D.description gap).Image
      (readings after) D.entries (readings placed)) (reserve : a.next+7*D.candidates ≤ origin) :
    let tables := RoutingOutputs.bases origin edges cells D.entries
    let rows := D.directory (Directory.ISA.placement (readings placed) tables.privatePairs)
      (Directory.ISA.placement (readings placed) tables.livePairs)
    ProfileRouteInputs F f pub (Pins.extendGuess g) (Directory.ISA.publish placed a.frame a.next rows) := by
  intro tables rows
  exact (path.routeInputs a team slot packet base).atPublishedDirectory a team slot packet base rows place (by omega)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRoutingDemandHeader

/-! # The raw demand bank and its actual scalar layout in the startup header

Ordinary operand nine supplies frame word eight. The four processor dimensions come
from the existing packet operands, while the five private/site dimensions come from
the installed extension. These words are enough to decode the actual directory reader.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction.ProcessorSlots Packing Packing.RoutingOutputs DiagonalResidueRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0259 (read_claim)

/-- Install the first free workspace address as the demand-table base in ordinary operand nine. -/
def withDemandBase {W : ℕ} (other : Arg → Word W) (base : ℕ) : Arg → Word W :=
  Function.update other 9 (word W base)

/-- The actual ordinary and extended startup frame decodes the intended directory layout.
The native program writes its seven-word rows at the beginning of the reserved workspace. -/
theorem decoded_demand_header {W : ℕ} (D : Directory.Layout) (B : PacketOperands)
    (other : Arg → Word W) (base origin edges cells : ℕ) (mem : Memory W)
    (dims : D.teams = B.layout.teams ∧ D.processors = B.layout.processors ∧
      D.literal = B.layout.literal ∧ D.link = B.layout.link)
    (fit : B.Fits W) (baseFit : base < 2^W) (fields : 0 < D.fields) :
    let args := core (withDemandBase other base) origin edges cells
    let pub := B.bank args
    (∀ i : Fin 31, mem ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) →
    DirectoryHeader D (pub 0).val mem →
    Directory.ISA.frameLayout (readings pub) (readings mem) = D ∧
      frameField (readings pub) (readings mem) 8 = base := by
  intro args pub stored ext
  have first (i : Fin 31) : frameField (readings pub) (readings mem) i.val =
      readings pub (Fin.ofNat 32 (i.val+1)) := congrArg Fin.val (stored i)
  have r1 : frameField (readings pub) (readings mem) 1 = D.teams :=
    (first 1).trans ((read_claim B args 2 rfl (fit _ (by simp [PacketOperands.values]))).trans dims.1.symm)
  have r2 : frameField (readings pub) (readings mem) 2 = D.processors :=
    (first 2).trans ((read_claim B args 3 rfl (fit _ (by simp [PacketOperands.values]))).trans dims.2.1.symm)
  have r3 : frameField (readings pub) (readings mem) 3 = D.literal :=
    (first 3).trans ((read_claim B args 4 rfl (fit _ (by simp [PacketOperands.values]))).trans dims.2.2.1.symm)
  have r4 : frameField (readings pub) (readings mem) 4 = D.link :=
    (first 4).trans ((read_claim B args 5 rfl (fit _ (by simp [PacketOperands.values]))).trans dims.2.2.2.symm)
  refine ⟨?_,?_⟩
  · dsimp only [Directory.ISA.frameLayout]
    rw [r1,r2,r3,r4]
    have high : frameField (readings pub) (readings mem) 70+1 = D.fields :=
      (congrArg (·+1) ext.fields).trans (Nat.sub_add_cancel fields)
    change ⟨D.teams,D.processors,D.literal,D.link,_,_,_,_,_⟩ = D
    rw [high]
    change ⟨D.teams,D.processors,D.literal,D.link,readings mem ((pub 0).val+67),
      readings mem ((pub 0).val+68),readings mem ((pub 0).val+69),readings mem ((pub 0).val+66),D.fields⟩ = D
    rw [ext.sites,ext.block,ext.description,ext.entries]
  · refine (first 8).trans ?_
    change (B.bank args 9).val = base
    rw [B.bank_passthrough args 9 (by decide) (by decide)]
    change (withDemandBase other base 9).val = base
    rw [withDemandBase, Function.update_self,word_val _ _ baseFit]

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
