module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0218
public import OAI.Computability.BorderVNP.PlaneProof.S0058
public import OAI.Computability.BorderVNP.PlaneProof.S0259
public import OAI.Computability.BorderVNP.PlaneProof.S0260
public import OAI.Computability.BorderVNP.PlaneProof.S0118
public import OAI.Computability.BorderVNP.PlaneProof.S0257
public import OAI.Computability.BorderVNP.PlaneProof.S0129
public import OAI.Computability.BorderVNP.PlaneProof.S0186
public import Mathlib.Data.List.FinRange
public import OAI.Computability.BorderVNP.PlaneProof.S0261
public import OAI.Computability.BorderVNP.PlaneProof.S0256
public import OAI.Computability.BorderVNP.PlaneProof.S0227
public import OAI.Computability.BorderVNP.PlaneProof.S0170
public import OAI.Computability.BorderVNP.PlaneProof.S0242
public import OAI.Computability.BorderVNP.PlaneProof.S0003

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedGridWidthBudget

/-! # Total width of the public neighbor grid

The paper routes one fixed width along every directed channel. Multiplying
the two rounded endpoint capacities by the number of sites recovers the
total leaf and vertex budgets, up to one additional site count each. The
cubic diameter of the deck contributes three binary address logarithms.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open CoverScale TeamScales
open scoped Classical

private theorem block_product_le (n V : ℕ) :
    V * blockWidth n V ≤ n + V := by
  unfold blockWidth
  rw [Nat.ceilDiv_eq_add_pred_div]
  exact (Nat.mul_div_le _ _).trans (by omega)

/-- The depth of a stable product deck with at most the physical slot
budget is bounded by the actual machine address width. -/
theorem depth_le_logWidth (I : Type) [Fintype I] [Nonempty I] {d r n : ℕ}
    (hv : sites I (d+1) ≤ r*n) : d ≤ logWidth r n := by
  have hpow : 2^d ≤ sites I (d+1) := by
    rw [sites_stable]
    have hv1 : 0 < sites I 1 := Fintype.card_pos
    exact (Nat.pow_le_pow_left (one_lt_factor I) _).trans (Nat.le_mul_of_pos_right _ hv1)
  rw [Shortening.PublicCapacity.public_logWidth]
  exact (Nat.le_log_of_pow_le (by decide) hpow).trans ((Nat.log_le_clog 2 _).trans
    (Nat.clog_mono_right _ (hv.trans (by nlinarith))))

/-- Every site and uniform Cayley channel, with the rounded block widths and
the actual integral congestion bound used by the public routing. The bound
is independent of the private routing choices and of the team size. -/
theorem grid_width_budget_with_factor (I : Type) [Fintype I] [Nonempty I] {q d r n s : ℕ} {τ C : ℝ} (hC : 1 ≤ C)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hτ : 0 ≤ τ)
    (hsite : (sites I (d+1) : ℝ) ≤ r * (n : ℝ) ^ (9/10 : ℝ)) (hs : (s : ℝ) ≤ C * volume τ r n) :
    let V := sites I (d+1)
    let H := cableWidth (I → Cover.Deck (d+2)) (endpointBudget (r*n) s V) (q*(1+3*d^3))
    (V : ℝ) * H ≤ (96 * (4*q+1) + 1 : ℝ) * (C * volume τ r n) * (logWidth r n : ℝ)^3 := by
  let V := sites I (d+1)
  let L := logWidth r n
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hL : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    have h := Nat.clog_mono_right 2 (show 2 ≤ 2*n*r by nlinarith)
    exact (show 1 = Nat.clog 2 2 by decide).le.trans h
  have hV : V ≤ r*n := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    apply hsite.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa using (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (9/10:ℝ) ≤ 1))
  have hslots : ((r*n : ℕ) : ℝ) ≤ volume τ r n := by
    rw [Nat.cast_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa using (Real.rpow_le_rpow_of_exponent_le hn' (by linarith : 1 ≤ 1+τ/20))
  have hbudget : volume τ r n ≤ C * volume τ r n :=
    le_mul_of_one_le_left ((Nat.cast_nonneg (r*n)).trans hslots) hC
  have hd : d ≤ L := depth_le_logWidth I hV
  have hc : Nat.clog 2 V ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    exact Nat.clog_mono_right 2 (hV.trans (by nlinarith))
  have hh : q*(1+3*d^3)+1 ≤ (4*q+1)*L^3 := by
    have hp := Nat.pow_le_pow_left hd 3
    have hp' : 1 ≤ L^3 := Nat.one_le_pow _ _ hL
    nlinarith [Nat.mul_le_mul_left q hp,Nat.mul_le_mul_left q hp']
  have endp : V * endpointBudget (r*n) s V ≤ 3*(r*n+s+2*V) := by
    unfold endpointBudget
    have h1 := block_product_le (r*n) V
    have h2 := block_product_le s V
    nlinarith
  have hlog : L ≤ L^3 := by nlinarith [Nat.one_le_pow 2 L hL,Nat.mul_le_mul_left L (Nat.one_le_pow 2 L hL)]
  have hcount : Fintype.card (I → Cover.Deck (d+2)) = V := by
    unfold V sites
    simp only [← Nat.card_eq_fintype_card]
  let H := cableWidth (I → Cover.Deck (d+2)) (endpointBudget (r*n) s V) (q*(1+3*d^3))
  have hraw : V*H ≤ (24*(r*n+s+2*V)*(4*q+1)+V)*L^3 := by
    unfold H cableWidth
    rw [hcount]
    calc
      _ = 8*(V*endpointBudget (r*n) s V)*(q*(1+3*d^3)+1) + V*Nat.clog 2 V := by ring
      _ ≤ 8*(3*(r*n+s+2*V))*((4*q+1)*L^3) + V*L^3 := by
        gcongr; exact hc.trans hlog
      _ = _ := by ring
  have hv' : (V : ℝ) ≤ volume τ r n := (Nat.cast_le.mpr hV).trans hslots
  have hraw' : (V : ℝ)*H ≤ (24*((r*n : ℕ)+s+2*(V : ℝ))*(4*q+1)+V)*(L : ℝ)^3 := by
    exact_mod_cast hraw
  let B := C * volume τ r n
  have hvB : (V : ℝ) ≤ B := hv'.trans hbudget
  apply hraw'.trans
  calc
    _ ≤ (24*(B+B+2*B)*(4*q+1)+B)*(L : ℝ)^3 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply add_le_add _ hvB
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (add_le_add (hslots.trans hbudget) hs) (mul_le_mul_of_nonneg_left hvB (by norm_num))
    _ = _ := by dsimp only [B]; ring

/-- The unit-volume specialization of the uniform grid bound. -/
theorem grid_width_budget (I : Type) [Fintype I] [Nonempty I] {q d r n s : ℕ} {τ : ℝ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hτ : 0 ≤ τ)
    (hsite : (sites I (d+1) : ℝ) ≤ r * (n : ℝ) ^ (9/10 : ℝ)) (hs : (s : ℝ) ≤ volume τ r n) :
    let V := sites I (d+1)
    let H := cableWidth (I → Cover.Deck (d+2)) (endpointBudget (r*n) s V) (q*(1+3*d^3))
    (V : ℝ) * H ≤ (96 * (4*q+1) + 1 : ℝ) * volume τ r n * (logWidth r n : ℝ)^3 := by
  simpa only [one_mul] using
    (grid_width_budget_with_factor I (q := q) (s := s) (C := 1) le_rfl hn hr hτ hsite (by simpa only [one_mul] using hs))

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridPadding

/-! # Private zero factors for unused directed cable lanes

Padding is stored in the one-copy private site box. Each unused incident lane gets one
Boolean factor, at both endpoints of the public cable. This realizes the actual
`ChannelPacking.ZeroPad` constraint without exposing any private used-width field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPadding

open Crossing CellSparse
open scoped Classical
variable {D H : ℕ} {P Q : Type} {bits : P → ℕ} [Fintype Q] {N : Network D P bits}
variable {src dst : Q → N.Site} (packing : N.ChannelPacking src dst H) (v : N.Site)

/-- All local public cable bits, prior to dropping the privately used addresses. -/
abbrev LocalLane := {q : Q // src q = v ∨ dst q = v} × Fin H

/-- A padding test is needed precisely for a lane that carries no fine wire bit. -/
def unused (l : LocalLane (H := H) (src := src) (dst := dst) v) : Prop :=
  (l.1.val,l.2) ∉ Set.range packing.address

/-- Store a unary truth-table guard for the bit zero. -/
def zeroFactor (addr : ℕ) : Factor := .truth [addr] [true,false]

/-- The unary truth-table guard accepts exactly a false bit at its actual address. -/
theorem observe_zero (addr : ℕ) (bank : ℕ → Bool) (off copy : ℕ) :
    (zeroFactor addr).observe bank off copy = if bank (off+addr) then none else some (false,none) := by
  cases h : bank (off+addr) <;> simp [zeroFactor,Factor.observe,word,h]

/-- The privately stored padding portion of a single site's box. Only the bit
addresses, not the original fine wire directory, need to be read by the checker. -/
noncomputable def factors (addr : LocalLane (H := H) (src := src) (dst := dst) v → ℕ) : List Factor :=
  ((Finset.univ.filter (unused packing v)).toList).map (fun l => zeroFactor (addr l))

/-- The concrete list of initial padding factors succeeds exactly when all unused bits
on all incident public cable words are zero. -/
theorem factors_pass (addr : LocalLane (H := H) (src := src) (dst := dst) v → ℕ)
    (a : {q : Q // src q = v ∨ dst q = v} → Fin H → Bool)
    (bank : ℕ → Bool) (off copy : ℕ)
    (reads : ∀ l, bank (off+addr l) = a l.1 l.2) :
    ((factors packing v addr).all (fun f => (f.observe bank off copy).isSome)) = true ↔
      ∀ q, packing.ZeroPad q.val (a q) := by
  simp only [List.all_eq_true, factors,List.mem_map,forall_exists_index,and_imp,Finset.mem_toList,
    Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h q i hi
    have hh := h _ (q,i) hi rfl
    rw [observe_zero,reads] at hh
    cases hz : a q i <;> simp_all
  · rintro h _ l hu rfl
    rw [observe_zero,reads,h l.1 l.2 hu]
    rfl

/-- A sparse padding list requires at most one factor per local bit; every copy reuses
this list. A loop's two endpoint occurrences may share the same zero condition. -/
theorem factors_length_le (addr : LocalLane (H := H) (src := src) (dst := dst) v → ℕ) :
    (factors packing v addr).length ≤ Fintype.card {q : Q // src q = v ∨ dst q = v} * H := by
  unfold factors
  rw [List.length_map,Finset.length_toList]
  exact Finset.card_filter_le .. |>.trans_eq (by simp [LocalLane])

/-- The packed grid's local tensor is exactly the result of checking the private
zero factors before reading the original table on its fine subwords. -/
theorem tables_eq {R : Type*} [CommSemiring R] (t : N.Tables R)
    (addr : LocalLane (H := H) (src := src) (dst := dst) v → ℕ)
    (a : {q : Q // src q = v ∨ dst q = v} → Fin H → Bool)
    (x : ∀ p : {p : P // N.attach p = v}, Fin (bits p.val) → Bool)
    (bank : ℕ → Bool) (off copy : ℕ) (reads : ∀ l, bank (off+addr l) = a l.1 l.2) :
    packing.tables t v a x =
      if (factors packing v addr).all (fun f => (f.observe bank off copy).isSome) then
        Diagonal.CellEntries.unpackFactor packing t v a x else 0 := by
  have h := factors_pass packing v addr a bank off copy reads
  by_cases hp : ∀ q, packing.ZeroPad q.val (a q) <;>
    simp [Network.ChannelPacking.tables,Diagonal.CellEntries.unpackFactor,h,hp]

end Packing.GridPadding

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomGridRepeat

/-! # Public strided incidence ties at an original bottom box

Each public cable or grouped external port contributes a single record. That
record routes every copy's complete subword into the copy's padded private box.
The work area can therefore use copy-major order while the public incident
words use cable-major order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing Inherited CellSparse BottomReports
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)

/-- The public bottom network with all internal and grouped external widths repeated. -/
abbrev wide (copies : ℕ) : Network D A (fun p => copies*width p) where
  Site := N.Site
  Edge := N.Edge
  finiteSite := N.finiteSite
  finiteEdge := N.finiteEdge
  src := N.src
  dst := N.dst
  width e := copies*N.width e
  attach := N.attach
  position := N.position
  in_ball := N.in_ball

/-- A public cable end or a grouped port attached to this site. -/
abbrev Row := Incident N v ⊕ Attached N v

/-- The one-copy width of the physical incidence word. -/
def rowWidth : Row N v → ℕ := Sum.elim (fun e => N.width e.val) (fun a => width a.val)

/-- Base of the word in a one-copy canonical virtual site. -/
noncomputable def oneStart : Row N v → ℕ :=
  Sum.elim (wireStart N edges ports v) (portStart N edges ports v)

/-- Base in the repeated incidence area immediately following the private work slab. -/
noncomputable def wideStart (copies : ℕ) : Row N v → ℕ :=
  Sum.elim (wireStart (wide N copies) edges ports v) (portStart (wide N copies) edges ports v)

/-- The single public record for all copies and lanes of one physical word. -/
noncomputable def tie (copies capFine stride : ℕ) (r : Row N v) : Record :=
  .equal copies (rowWidth N v r)
    ⟨capFine+oneStart N edges ports v r,stride,1⟩
    ⟨copies*stride+wideStart N edges ports v copies r,rowWidth N v r,1⟩

/-- The public row directory contains exactly one record per physical incidence word. -/
noncomputable def ties (copies capFine stride : ℕ) : List Record :=
  Finset.univ.toList.map (tie N edges ports v copies capFine stride)

/-- The sparse public description is independent of the number of copies and widths. -/
@[simp] theorem ties_length (copies capFine stride : ℕ) :
    (ties N edges ports v copies capFine stride).length = Fintype.card (Row N v) := by
  simp [ties]

/-- The public equality reader fixes each staged word to its copy slice of the
current input, counting loop wires only once. -/
theorem ties_valid (copies capFine stride : ℕ) (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (∀ r ∈ ties N edges ports v copies capFine stride, r.Valid boxes bank) ↔
    ∀ r : Row N v, ∀ i : Fin copies, ∀ k : Fin (rowWidth N v r),
      bank (i.val*stride+capFine+oneStart N edges ports v r+k.val) =
        bank (copies*stride+wideStart N edges ports v copies r+i.val*rowWidth N v r+k.val) := by
  simp only [ties,List.forall_mem_map,Finset.mem_toList,Finset.mem_univ,forall_true_left,
    tie,Record.Valid,equalValid,Port.atBit,Nat.mul_one]
  constructor
  · intro h r i k
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h r i.val i.isLt k.val k.isLt
  · intro h r i hi k hk
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h r ⟨i,hi⟩ ⟨k,hk⟩

/-- The exact repeated input lane from which the staged one-copy bit is read. -/
def repeatInput (copies : ℕ) (i : Fin copies) : InputLane N v → InputLane (wide N copies) v
  | .inl ⟨e,k⟩ => .inl ⟨e,finProdFinEquiv (i,k)⟩
  | .inr ⟨p,k⟩ => .inr ⟨p,finProdFinEquiv (i,k)⟩

/-- Every one-copy incidence lane, in the virtual-site ordering of the true
allocator, reads the slice for the same physical endpoint and copy. -/
theorem tie_reads (copies capFine stride : ℕ) (boxes : List (List Factor)) (bank : ℕ → Bool)
    (h : ∀ r ∈ ties N edges ports v copies capFine stride, r.Valid boxes bank)
    (i : Fin copies) (k : InputLane N v) :
    bank (i.val*stride+capFine+(sourceOrder N edges ports v k).val) =
      bank (copies*stride+
        (sourceOrder (wide N copies) edges ports v (repeatInput N v copies i k)).val) := by
  have pair {a b : ℕ} (i : Fin a) (j : Fin b) : (finProdFinEquiv (i,j)).val = i.val*b+j.val := by
    change j.val+b*i.val = _
    ac_rfl
  have ht := (ties_valid N edges ports v copies capFine stride boxes bank).mp h
  rcases k with ⟨e,k⟩ | ⟨p,k⟩
  · simpa only [repeatInput,wireOrdinal,oneStart,wideStart,rowWidth,Sum.elim_inl,
      pair,Nat.add_assoc,Nat.mul_comm] using ht (.inl e) i k
  · simpa only [repeatInput,portOrdinal,oneStart,wideStart,rowWidth,Sum.elim_inr,
      pair,Nat.add_assoc,Nat.mul_comm] using ht (.inr p) i k

omit [Fintype A] in
/-- Specializing to the grouped physical deck gives exactly the bottom network's
actual copy layout. -/
theorem wide_grouped {P : Type} (G : Network D P (fun _ => 1))
    (owner : A → G.Site) (copies : ℕ) :
    wide (G.packExternal width owner) copies = G.groupedRepeat width owner copies := rfl

end Packing.BottomRepeat

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedRowNames

/-! # Stable public names of inherited incidence rows

Each old cable reserves two endpoint rows per band. A loop uses only its source
row. Ports use their unique attached site. A site's ordered history block is
obtained by restricting this single rectangular public order to that site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.CombiningStep
open scoped Classical

/-- Sparse slots reserved for the clipped endpoint rows and the attached port rows. -/
abbrev Row (old D np : ℕ) := ((Fin old × Band D) × Bool) ⊕ Fin np

variable {D m old np : ℕ} {K : Type*} {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (edgeID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (v : p.layout.Site)

/-- Name one site's intervals in the public rectangle; loops select the source column. -/
noncomputable def name : LayerRow p v ↪ Row old D np where
  toFun
    | .inl (z,b) => .inl ((edgeID z.val,b),decide (p.layout.src z.val = v))
    | .inr u => .inr (portID u.val)
  inj' := by
    rintro (⟨z,b⟩|u) (⟨z',b'⟩|u') h
    · simp only [Sum.inl.injEq,Prod.mk.injEq] at h
      obtain ⟨⟨h₁,rfl⟩,_⟩ := h
      obtain rfl := Subtype.ext (edgeID.injective h₁)
      rfl
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (Subtype.ext (portID.injective (Sum.inr.inj h)))

/-- Integer indexing of the entire fixed rectangle, independent of all labels and widths. -/
noncomputable def order : Row old D np ≃ Fin (Fintype.card (Row old D np)) := Fintype.equivFin _

variable [Fintype P]

/-- Increasing order of this site's actual sparse source names. -/
noncomputable def index : Fin (Fintype.card (LayerRow p v)) ≃ LayerRow p v :=
  let r := (name p edgeID portID v).trans order.toEmbedding
  letI := LinearOrder.lift' r r.injective
  (Fintype.orderIsoFinOfCardEq _ rfl).toEquiv

/-- Comparing local indices is precisely comparing their public rectangle names. -/
theorem index_lt (i j : Fin (Fintype.card (LayerRow p v))) :
    order (name p edgeID portID v (index p edgeID portID v i)) <
      order (name p edgeID portID v (index p edgeID portID v j)) ↔ i < j := by
  let r := (name p edgeID portID v).trans order.toEmbedding
  let _ := LinearOrder.lift' r r.injective
  exact (Fintype.orderIsoFinOfCardEq (LayerRow p v) rfl).lt_iff_lt

variable [NeZero D] [Field K] (e : PaidIdentity K D m) {S : Type} [Fintype S]
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (binName : S → ℕ)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {next : ℕ} (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next)

local notation3 "sl" => layerSlice e p bin perm binName positive first q v edgeID nextID portID

/-- Actual emitted list of clipped rows for a retained site's history block. -/
noncomputable def orderedCuts : List Slice := List.ofFn (sl ∘ index p edgeID portID v)

/-- Sorting the rows of a site by public names preserves their exact multiplicities. -/
theorem ordered_perm : (orderedCuts p edgeID portID v e bin perm binName positive first q nextID).Perm
    (layerCuts e p bin perm binName positive first q v edgeID nextID portID) := by
  let a := Fintype.equivFin (LayerRow p v)
  let σ := (index p edgeID portID v).trans a
  have h := Equiv.Perm.ofFn_comp_perm σ (sl ∘ a.symm)
  simpa [orderedCuts,layerCuts,σ,a,Function.comp_def] using h

/-- Coverage of the old incidence words is independent of the order of the sparse ties. -/
theorem covers_perm {n m : ℕ} {read : Fin n → Fin m} {a b : List Slice}
    (p : a.Perm b) (h : Covers n m b read) : Covers n m a read where
  oldFit r hr := h.oldFit r (p.mem_iff.mp hr)
  newFit r hr := h.newFit r (p.mem_iff.mp hr)
  agrees r hr i := h.agrees r (p.mem_iff.mp hr) i
  covers k := by
    obtain ⟨r,hr,i,hi⟩ := h.covers k
    exact ⟨r,p.mem_iff.mpr hr,i,hi⟩

/-- Stable public execution realizes the same physical lane reconstruction as the geometric cut. -/
theorem ordered_covers : Covers (incoming p.layout v) (incoming (output e p bin perm positive first q).layout (.inl v))
    (orderedCuts p edgeID portID v e bin perm binName positive first q nextID)
    (layerRead e p bin perm positive first q v edgeID nextID portID) :=
  covers_perm (ordered_perm p edgeID portID v e bin perm binName positive first q nextID)
    (layer_covers e p bin perm binName positive first q v edgeID nextID portID)

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteSewnFieldStaging

/-! # Staging a terminal program's original input across exterior sewing

The predecessor's incidence word becomes part of its private bank. Maximal
live runs are tied to their actual source intervals and maximal vacant
runs are zero-pinned. These records force a unique filling at every
public input and retain every successful original observation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open CellSparse Inherited
open scoped BigOperators Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0248 (bits_left bits_right)

/-- Absolute sparse equality or zero descriptor for this interval of the old input. -/
def Interval.record (s : Site) (p : Interval) : Record :=
  match p.source with
  | none => .zero 1 p.width ⟨s.work+p.oldStart,0,1⟩
  | some j => .equal 1 p.width ⟨s.work+p.oldStart,0,1⟩ ⟨s.size+j,0,1⟩

/-- The prior program is retained and its prior input is now uniquely
staged by the physical sewn interval rows. -/
def stage (s : Site) (n : ℕ) (runs : List Interval) : Site :=
  ⟨s.size,n,s.boxes,(runs.map (Interval.record s)) :: s.layers⟩

/-- The actual records appear in old-to-new order and each interval has one descriptor. -/
theorem stage_rows (s : Site) (n : ℕ) (runs : List Interval) :
    (stage s n runs).rows = s.rows ++ runs.map (Interval.record s) := by
  simp [stage,Site.rows,List.flatten_append]

/-- Adding the staging descriptors preserves the complete ordered factor visit list. -/
theorem stage_occurrences (s : Site) (n : ℕ) (runs : List Interval) :
    (stage s n runs).directory.occurrences = s.directory.occurrences := by
  let visit (r : Record) := match r with
    | .box id base copies stride => (List.range copies).flatMap fun i =>
      (s.boxes.getD id []).map (fun f => (⟨f,base+i*stride,i⟩ : Occurrence))
    | _ => []
  have noVisits (p : Interval) : visit (Interval.record s p) = [] := by
    cases h : p.source <;> simp [visit,Interval.record,h]
  have empty : (runs.flatMap (fun _ => ([] : List Occurrence))) = [] := by induction runs <;> simp_all
  change (stage s n runs).rows.flatMap visit = s.rows.flatMap visit
  simp only [stage_rows,List.flatMap_append,List.flatMap_map,noVisits,empty,List.append_nil]

private theorem stage_observe (s : Site) (n : ℕ) (runs : List Interval) (bank : ℕ → Bool) :
    (stage s n runs).observe bank = if ∀ p ∈ runs, (p.record s).Valid s.boxes bank then s.observe bank else none := by
  have obs : (stage s n runs).directory.observations bank = s.directory.observations bank := by
    unfold Directory.observations
    rw [stage_occurrences]
  simp only [Site.observe,stage_rows,List.forall_mem_append,List.forall_mem_map,obs]
  change (if (∀ r ∈ s.rows, r.Valid s.boxes bank) ∧ (∀ p ∈ runs, (p.record s).Valid s.boxes bank) then
    s.directory.observations bank else none) = _
  split_ifs <;> simp_all

private theorem interval_valid (s : Site) (p : Interval) (bank : ℕ → Bool) :
    (p.record s).Valid s.boxes bank ↔ ∀ i < p.width, bank (s.work+(p.oldStart+i)) =
      (p.source.map (·+i)).elim false (fun j => bank (s.size+j)) := by
  cases h : p.source <;>
    simp only [Interval.record,h,Record.Valid,zeroValid,equalValid,Port.atBit,Nat.mul_zero,Nat.add_zero,
      Nat.mul_one,Nat.add_assoc,Option.map_none,Option.map_some,Option.elim_none,Option.elim_some]
  all_goals exact ⟨fun hh => hh 0 (by decide),fun hh _ _ => hh⟩

private theorem stages_iff (s : Site) {n : ℕ} (runs : List Interval) (read : Fin s.incoming → Option (Fin n))
    (cover : Covers runs read) (bank : ℕ → Bool) :
    (∀ p ∈ runs, (p.record s).Valid s.boxes bank) ↔ ∀ k : Fin s.incoming,
      bank (s.work+k.val) = (read k).elim false (fun j => bank (s.size+j.val)) := by
  have entry (k : Fin s.incoming) : ((read k).map Fin.val).elim false (fun j => bank (s.size+j)) =
      (read k).elim false (fun j => bank (s.size+j.val)) := by cases read k <;> rfl
  constructor
  · intro h k
    obtain ⟨p,hp,i,hi,hk⟩ := cover.covers k
    rw [← entry k,cover.agrees p hp i hi k hk,hk]
    exact (interval_valid s p bank).mp (h p hp) i hi
  · intro h p hp
    apply (interval_valid s p bank).mpr
    intro i hi
    let k : Fin s.incoming := ⟨p.oldStart+i,(Nat.add_lt_add_left hi _).trans_le (cover.oldFit p hp)⟩
    have eqn := (h k).trans (entry k).symm
    rw [cover.agrees p hp i hi k rfl] at eqn
    exact eqn

/-- For every raw bit assignment the new stage is local, including its
zero clamps, shared destination lanes and all older observations. -/
theorem stage_local (s : Site) (loc : s.Local) {n : ℕ} (runs : List Interval)
    (read : Fin s.incoming → Option (Fin n)) (cover : Covers runs read) : (stage s n runs).Local := by
  intro a b h
  have old := loc a b (fun j hj => h j (hj.trans_le (Nat.le_add_right _ _)))
  have test : (∀ p ∈ runs, (p.record s).Valid s.boxes a) ↔ ∀ p ∈ runs, (p.record s).Valid s.boxes b := by
    rw [stages_iff s runs read cover,stages_iff s runs read cover]
    apply forall_congr'
    intro k
    have l := h (s.work+k.val) ((Nat.add_lt_add_left k.isLt _).trans_le (Nat.le_add_right _ _))
    rw [l]
    cases hk : read k with
    | none => rfl
    | some j =>
      simp only [Option.elim_some]
      rw [h (s.size+j.val) (Nat.add_lt_add_left j.isLt _)]
  simp only [stage_observe,propext test,old]

/-- Exactly one predecessor incidence assignment retains the original observation. -/
theorem stage_observe_bits (s : Site) (loc : s.Local) {n : ℕ} (runs : List Interval)
    (read : Fin s.incoming → Option (Fin n)) (cover : Covers runs read)
    (g : Fin s.work → Bool) (old : Fin s.incoming → Bool) (new : Fin n → Bool) :
    (stage s n runs).observe (bits (Fin.append g old) new) =
      if old = fun k => (read k).elim false new then s.observe (bits g old) else none := by
  let b := bits (Fin.append g old) new
  have l (k : Fin s.incoming) : b (s.work+k.val) = old k :=
    (bits_left (Fin.append g old) new (k.natAdd s.work)).trans (Fin.append_right g old k)
  have r (j : Fin n) : b (s.size+j.val) = new j := bits_right (Fin.append g old) new j
  have test : (∀ p ∈ runs, (p.record s).Valid s.boxes b) ↔ old = fun k => (read k).elim false new := by
    rw [stages_iff s runs read cover,funext_iff]
    apply forall_congr'
    intro k
    rw [l]
    cases read k <;> simp [r]
  have same : s.observe b = s.observe (bits g old) := loc _ _ fun i hi => by
    change i < s.work+s.incoming at hi
    rw [show b i = Fin.append g old ⟨i,hi⟩ from bits_left _ _ ⟨i,hi⟩,bits,dite_eq_left hi]
  rw [stage_observe]
  change (if ∀ p ∈ runs, (p.record s).Valid s.boxes b then s.observe b else none) = _
  by_cases h : old = fun k => (read k).elim false new
  · rw [ite_eq_left (test.mpr h),ite_eq_left h,same]
  · rw [ite_eq_right (fun hv => h (test.mp hv)),ite_eq_right h]

/-- Summing the new private tapes gives the old site's exact field value at
the selected sources, with zero for every missing old input lane. -/
theorem stage_value {K : Type*} [AddCommMonoid K] (s : Site) (loc : s.Local) {n : ℕ} (runs : List Interval)
    (read : Fin s.incoming → Option (Fin n)) (cover : Covers runs read)
    (weight : List (Bool × Option ℕ) → K) (new : Fin n → Bool) :
    (stage s n runs).value weight new = s.value weight (fun k => (read k).elim false new) := by
  let term (w : Fin (s.work+s.incoming) → Bool) :=
    ((stage s n runs).observe (bits w new)).elim 0 weight
  change (∑ w, term w) = _
  rw [← (Fin.appendEquiv (α := Bool) s.work s.incoming).sum_comp term,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  change (∑ old, ((stage s n runs).observe (bits (Fin.append g old) new)).elim 0 weight) = _
  simp_rw [stage_observe_bits s loc runs read cover]
  rw [Finset.sum_eq_single (fun k => (read k).elim false new)]
  · simp
  · intro old _ h
    simp [h]
  · simp

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedPlacementTies

/-! # Final compressed incidence ties in the owning cell

Each persistent site receives one staging slab for its complete finite state.
One contiguous equality per live cable or port binds its incidence region to
the cell's canonical assignment. A loop has one equality, and empty-width
rows are harmless. The ties fix exactly the incidence bits, for arbitrary
choices of all remaining site work bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open Crossing CellAddresses CellSparse
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)

/-- One final binding row per cable or attached argument at a virtual site. -/
abbrev Row (v : N.Site) := Incident N v ⊕ Attached N v

/-- Number of lanes tied by this single final binding row. -/
def width (v : N.Site) : Row N v → ℕ := Sum.elim (fun e => N.width e.val) (fun p => bits p.val)

/-- Persistent site's intrinsic start for the incident word. -/
noncomputable def localStart (v : N.Site) : Row N v → ℕ :=
  Sum.elim (wireStart N edgeID portID v) (portStart N edgeID portID v)

/-- Start of the same physical word in its owning cell's guessed or supplied regions. -/
noncomputable def physicalStart (v : {v : N.Site // cell v = c}) : Row N v.val → ℕ :=
  Sum.elim (wireBase N cell c edgeID portID (fun u => (state u).size) v)
    (portBase N cell c edgeID portID (fun u => (state u).size) v)

private noncomputable abbrev offset (v : {v : N.Site // cell v = c}) :=
  siteBase N cell c siteID (fun u => (state u).size) v

/-- One contiguous equality tying a site's staged word to the real shared cable or port. -/
noncomputable def tie (v : {v : N.Site // cell v = c}) (r : Row N v.val) : Record :=
  .equal 1 (width N v.val r) ⟨offset N cell c siteID state v+(state v.val).work+localStart N edgeID portID v.val r,0,1⟩
    ⟨physicalStart N cell c edgeID portID state v r,0,1⟩

/-- Directory order uses the stable sparse IDs of the cables followed by the stable port IDs. -/
def rowID (v : N.Site) : Row N v ↪ Fin (M+np) :=
  ((((Function.Embedding.subtype _).trans edgeID).sumMap ((Function.Embedding.subtype _).trans portID))).trans finSumFinEquiv.toEmbedding

/-- Live rows at one site, in public ID order. -/
noncomputable def ordered (v : N.Site) : List (Row N v) :=
  let _ := LinearOrder.lift' (rowID N edgeID portID v) (rowID N edgeID portID v).injective
  Finset.univ.sort

/-- Final binding rows for the complete persistent input region. -/
noncomputable def ties (v : {v : N.Site // cell v = c}) : List Record :=
  (ordered N edgeID portID v.val).map (tie N cell c siteID edgeID portID state v)

/-- Each live wire and port has one record, including any empty word. -/
theorem length_ties (v : {v : N.Site // cell v = c}) :
    (ties N cell c siteID edgeID portID state v).length =
    Fintype.card (Incident N v.val) + Fintype.card (Attached N v.val) := by
  simp only [ties,List.length_map,ordered,Finset.length_sort,Finset.card_univ,Fintype.card_sum]

/-- The full width of the binding rows equals the site's complete incoming array. -/
theorem sum_width (v : N.Site) : (∑ r : Row N v, width N v r) = incoming N v := by
  have h := Fintype.card_congr (sourceOrder N (Fintype.equivFin N.Edge).toEmbedding (Fintype.equivFin P).toEmbedding v)
  simp only [InputLane,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin] at h
  simpa only [Row,Fintype.sum_sum_type,width,Sum.elim_inl,Sum.elim_inr] using h

private noncomputable def ord (v : N.Site) (r : Row N v) (j : Fin (width N v r)) : Fin (incoming N v) :=
  match r with
  | .inl e => sourceOrder N edgeID portID v (.inl ⟨e,j⟩)
  | .inr p => sourceOrder N edgeID portID v (.inr ⟨p,j⟩)

private theorem ord_val (v : N.Site) (r : Row N v) (j : Fin (width N v r)) :
    (ord N edgeID portID v r j).val = localStart N edgeID portID v r+j.val := by
  rcases r with e|p
  · exact wireOrdinal N edgeID portID v e j
  · exact portOrdinal N edgeID portID v p j

variable (v : {v : N.Site // cell v = c}) (hs : (state v.val).incoming = incoming N v.val)
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c (fun u => (state u).size)) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool)

private abbrev aux := fun u => (state u).size
private noncomputable abbrev bankBits := lookup (bank N cell c (aux N state) g a x)

/-- Incoming vector that the physical assignment presents to the private site. -/
noncomputable def canonical : Fin (incoming N v.val) → Bool :=
  inputWords N edgeID portID v.val (fun e j => (wire N cell c edgeID portID v e j).elim g x)
    (fun p j => x (port N cell c edgeID portID v p j))

/-- Incoming portion of the guessed site slab, in its exact local order. -/
noncomputable def staged (j : Fin (incoming N v.val)) : Bool :=
  siteWords N cell c siteID (aux N state) a v (Fin.natAdd (state v.val).work (Fin.cast hs.symm j))

private theorem physical_at (r : Row N v.val) (j : Fin (width N v.val r)) :
    bankBits N cell c state g a x (physicalStart N cell c edgeID portID state v r+j.val) =
      canonical N cell c edgeID portID v g x (ord N edgeID portID v.val r j) := by
  rcases r with e|p
  · exact (wire_at N cell c edgeID portID (aux N state) g a x v e j).trans
      (inputWords_wire N edgeID portID v.val (fun t k => (wire N cell c edgeID portID v t k).elim g x)
        (fun t k => x (port N cell c edgeID portID v t k)) e j).symm
  · exact (port_at N cell c edgeID portID (aux N state) g a x v p j).trans
      (inputWords_port N edgeID portID v.val (fun t k => (wire N cell c edgeID portID v t k).elim g x)
        (fun t k => x (port N cell c edgeID portID v t k)) p j).symm

private theorem staged_at (r : Row N v.val) (j : Fin (width N v.val r)) :
    bankBits N cell c state g a x (offset N cell c siteID state v+(state v.val).work+localStart N edgeID portID v.val r+j.val) =
    staged N cell c siteID state v hs a (ord N edgeID portID v.val r j) := by
  let z := Fin.natAdd (state v.val).work (Fin.cast hs.symm (ord N edgeID portID v.val r j))
  have loc : z.val = (state v.val).work + (localStart N edgeID portID v.val r+j.val) := by
    change _ + (ord N edgeID portID v.val r j).val = _
    rw [ord_val]
  have atBit := site_at N cell c (aux N state) siteID g a x v z
  rw [loc] at atBit
  change lookup (bank N cell c (aux N state) g a x)
      (siteBase N cell c siteID (aux N state) v+(state v.val).work+localStart N edgeID portID v.val r+j.val) =
      siteWords N cell c siteID (aux N state) a v z
  simpa only [Nat.add_assoc] using atBit

private theorem tie_iff (boxes : List (List Factor)) (r : Row N v.val) :
    (tie N cell c siteID edgeID portID state v r).Valid boxes (bankBits N cell c state g a x) ↔
    ∀ j : Fin (width N v.val r),
      staged N cell c siteID state v hs a (ord N edgeID portID v.val r j) =
      canonical N cell c edgeID portID v g x (ord N edgeID portID v.val r j) := by
  change (∀ i < 1, ∀ j < _, _ = _) ↔ _
  constructor
  · intro valid j
    have eq := valid 0 Nat.zero_lt_one j.val j.isLt
    simp only [Port.atBit,Nat.mul_zero,Nat.add_zero,Nat.mul_one] at eq
    exact (staged_at N cell c siteID edgeID portID state v hs g a x r j).symm.trans
      (eq.trans (physical_at N cell c edgeID portID state v g a x r j))
  · intro valid i _ j hj
    have eq := (staged_at N cell c siteID edgeID portID state v hs g a x r ⟨j,hj⟩).trans
      ((valid ⟨j,hj⟩).trans (physical_at N cell c edgeID portID state v g a x r ⟨j,hj⟩).symm)
    simpa only [Port.atBit,Nat.mul_zero,Nat.add_zero,Nat.mul_one] using eq

/-- Satisfying all final sparse ties is exactly equality of the staged and physical incoming vectors. -/
theorem ties_valid (boxes : List (List Factor)) :
    (∀ r ∈ ties N cell c siteID edgeID portID state v, r.Valid boxes (bankBits N cell c state g a x)) ↔
      staged N cell c siteID state v hs a = canonical N cell c edgeID portID v g x := by
  simp only [ties,List.forall_mem_map,ordered,Finset.mem_sort,Finset.mem_univ,true_implies,tie_iff N cell c siteID edgeID portID state v hs g a x]
  constructor
  · intro h
    funext j
    obtain ⟨t,rfl⟩ := (sourceOrder N edgeID portID v.val).surjective j
    rcases t with ⟨e,k⟩|⟨p,k⟩
    · exact h (.inl e) k
    · exact h (.inr p) k
  · intro h r j
    exact congrFun h _

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankInheritedPlacedMass

/-! # Final placement of a retained sparse history

Absolute bit addresses translate together, and the stable box prefix selects
the same one-copy private factor list. This preserves the serialized record
length, public guard nodes, resolved sweep nodes and individual visit counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical

private theorem recordWordLength (r : Record) (off base : ℕ) :
    (Packet.record ((r.shift off).rebaseBox base)).length = (Packet.record r).length := by
  cases r <;> simp [Record.shift,Record.rebaseBox,Packet.record,Packet.port,Packet.fieldList,Packet.route,Function.comp_def]

private theorem guardShift (r : Record) (off : ℕ) : (r.shift off).guardMassBound = r.guardMassBound := by
  cases r <;> simp [Record.shift,Record.guardMassBound]

private theorem blocksShift (boxes : List (List Factor)) (rows : List Record) (off : ℕ) :
    Directory.resolvedRows boxes (rows.map (fun r => r.shift off)) =
      (Directory.resolvedRows boxes rows).map (fun b => {b with base := off+b.base}) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases r <;> simp [Directory.resolvedRows,Directory.blocks,Record.shift] at ih ⊢ <;> exact ih

/-- Word counts and all three costs of the actual final relocated records.
Each table lookup uses its true slot in the complete merged table. -/
theorem Site.placed_metrics (s : Site) (off base : ℕ) (boxes : List (List Factor))
    (valid : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length)
    (slot : ∀ i < s.boxes.length, boxes.getD (base+i) [] = s.boxes.getD i []) :
    let rows := s.placedRows off base
    let bs := Directory.resolvedRows boxes rows
    (Packet.fieldList Packet.record rows).length = (Packet.fieldList Packet.record s.rows).length ∧
      Directory.recordNodes rows = Directory.recordNodes s.rows ∧
      Directory.blockNodes bs = Directory.blockNodes s.directory.blocks ∧
      (bs.map fun b => b.copies*b.factors.length).sum = s.directory.visitCount := by
  intro rows bs
  let translated : Directory := ⟨s.boxes,s.rows.map (fun r => r.shift off),[]⟩
  have href : ∀ r ∈ translated.records, r.BoxRefFits s.boxes.length := by
    intro r hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    have ok := valid t ht
    cases t <;> exact ok
  have relocated := translated.blocks_rebaseBoxes_of_getD boxes base href slot
  have hb : bs = s.directory.blocks.map (fun b => {b with base := off+b.base}) := by
    have he : bs = (translated.rebaseBoxes boxes base).blocks := by
      change Directory.resolvedRows boxes (s.rows.map _) = Directory.resolvedRows boxes ((s.rows.map _).map _)
      rw [List.map_map]
      rfl
    rw [he,relocated]
    exact blocksShift s.boxes s.rows off
  refine ⟨?_,?_,?_,?_⟩
  · simp [rows,Site.placedRows,Packet.fieldList,List.length_flatMap,Function.comp_def,recordWordLength]
  · simp only [rows,Site.placedRows,Directory.recordNodes,List.length_map,List.map_map,Function.comp_def,
      Record.rebaseBox_guardMassBound,guardShift]
  · rw [hb]
    simp only [Directory.blockNodes,List.map_map,Function.comp_def]
  · rw [hb]
    simp only [Directory.visitCount,List.map_map,Function.comp_def]

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryBankPlaced

/-! # Compiling the final placement of a frozen heterogeneous bank row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open Word Inherited CellSparse
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0163 (portWords routeWords)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0250 (rawCode portCode routeCode)

variable {I : Type*}

/-- The final offsets move the first bit of the port and preserve its internal layout. -/
def PortCode.placed (off : WidthExpr I) (p : PortCode I) : PortCode I :=
  {p with base := .binary .add off p.base}

/-- Both ends of each compact route live in the site's final bit bank. -/
def RouteCode.placed (off : WidthExpr I) (r : RouteCode I) : RouteCode I :=
  {r with original := r.original.placed off,compact := r.compact.placed off}

/-- Shift the cell-local bit addresses and the merged box ID of a frozen record. -/
def RecordCode.placed (off idx : WidthExpr I) : RecordCode I → RecordCode I
  | .zero n w p => .zero n w (p.placed off)
  | .equal n w p q => .equal n w (p.placed off) (q.placed off)
  | .box i b n d => .box (.binary .add idx i) (.binary .add off b) n d
  | .profile n p w h rs => .profile n (p.placed off) w h (rs.map (RouteCode.placed off))

private theorem port_placed (x : I → ℕ) (off : WidthExpr I) (p : PortCode I) :
    (p.placed off).read x = (p.read x).shift (off.eval x) := rfl

private theorem route_placed (x : I → ℕ) (off : WidthExpr I) (r : RouteCode I) :
    (r.placed off).read x = (r.read x).shift (off.eval x) := rfl

/-- Compiling the final placement is exactly the semantic relocation of the frozen row. -/
theorem RecordCode.placed_read (x : I → ℕ) (off idx : WidthExpr I) (r : RecordCode I) :
    (r.placed off idx).read x = ((r.read x).shift (off.eval x)).rebaseBox (idx.eval x) := by
  cases r with
  | zero | equal | box => rfl
  | profile n p w h rs => simp [placed,read,Record.shift,Record.rebaseBox,List.map_map,Function.comp_def,port_placed,route_placed]

/-- Each scalar of the marked public history incurs at most one addition at final placement. -/
def moved (off idx : WidthExpr I) : Kind × WidthExpr I → WidthExpr I
  | (.plain,a) => a
  | (.bitAddress,a) => .binary .add off a
  | (.boxID,a) => .binary .add idx a

/-- The scalar address tags are precisely those used by the true physical relocation pass. -/
theorem RecordCode.placed_words (off idx : WidthExpr I) (r : RecordCode I) :
    (r.placed off idx).words = (markedCode r).map (moved off idx) := by
  cases r with
  | zero | equal | box => rfl
  | profile n p w h rs =>
    have raw (xs : List (WidthExpr I)) : (rawCode xs).map (moved off idx) = xs := by
      simp [rawCode,List.map_map,Function.comp_def,moved]
    have port (z : PortCode I) : (portCode z).map (moved off idx) = portWords (z.placed off) := rfl
    have route (z : RouteCode I) : (routeCode z).map (moved off idx) = routeWords (z.placed off) := rfl
    simp [placed,words,markedCode,List.map_flatMap,List.flatMap_map,raw,port,route,moved]

/-- Only the checked bit and directory prefix words and their resulting sum must fit. -/
theorem moved_fits (x : I → ℕ) (w : ℕ) (off idx : WidthExpr I) (k : Kind) (v : WidthExpr I)
    (a : off.Fits w x) (b : idx.Fits w x) (c : v.Fits w x)
    (total : k.move (off.eval x) (idx.eval x) (v.eval x) < 2^w) :
    (moved off idx (k,v)).Fits w x := by
  cases k with
  | plain => exact c
  | bitAddress => exact ⟨a,c,total⟩
  | boxID => exact ⟨b,c,total⟩

/-- The output gate charge grows by at most two nodes per serialized word
when both final offsets come directly from shared source fields. -/
theorem moved_nodes (off idx : I) (k : Kind) (v : WidthExpr I) :
    (moved (.field off) (.field idx) (k,v)).nodes ≤ v.nodes+2 := by
  cases k <;> simp [moved,WidthExpr.nodes] <;> omega

end Packing.BankPacket

namespace Packing.BankJoint

open BankPacket Crossing Shortening.StaticRows CellSparse Word

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- Operand names for frozen paid sites, together with their two final offsets. -/
abbrev PlacedFields := Bool ⊕ Prepared e

/-- Final sparse record template for a newly born or later retained seed site. -/
noncomputable def placedRowsCode (v : TemplateSite e) : List (RecordCode (PlacedFields e)) :=
  (commonRows e first v).map fun r => (r.rewire Sum.inr).placed (.field (.inl false)) (.field (.inl true))

/-- The only extra operands at final placement are the site's bit and box prefix.
Every origin, terminal and paid record uses its stored one-copy birth fields. -/
theorem placedRowsCode_read (birth : Raw e → ℕ) (off idx : ℕ) (v : TemplateSite e) :
    let x := Sum.elim (fun b => if b then idx else off) (word e birth)
    (placedRowsCode e first v).map (RecordCode.read x) =
      (emitted e first birth v).map fun r => (r.shift off).rebaseBox idx := by
  intro x
  rw [← commonRows_read e first birth v]
  simp [placedRowsCode,List.map_map,Function.comp_def,RecordCode.placed_read,RecordCode.rewire_read,
    WidthExpr.eval,x]

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankInheritedScalarCapacity

/-! # Scalar capacities of retained site banks

The private payload and the current incoming words at a site occupy separate
parts of its expanded record count. After sewing, that payload includes the
previous incoming words as well as the previous private bank. The resulting
regional bound covers the full address range of a retained interval tie.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Epoch
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0170 (localRecords_mono)

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)

/-- A region containing a site counts at least its mandatory box descriptor. -/
theorem one_le_region (ex : Bool) (prior payload : N.Site → ℕ) (v : N.Site)
    (test : N.Site → Prop) (hv : test v) : 1 ≤ localRecords N ex prior payload test :=
  (one_le_siteRecords N ex prior payload v).trans
    (localRecords_mono N ex prior payload (fun _ h => h ▸ hv))

/-- Expanded regional records pay for the private payload and the distinct incoming words together. -/
theorem payload_incoming_le (prior payload : N.Site → ℕ) (v : N.Site)
    (test : N.Site → Prop) (hv : test v) :
    payload v + Inherited.incoming N v ≤ localRecords N true prior payload test := by
  let zero := fun _ : N.Site => 0
  have wires : Inherited.incoming N v ≤ localRecords N true zero zero (fun u => u = v) :=
    CellAddresses.wireCapacity_le N id v zero zero
  have boxes := exchange_site_records N true zero zero prior payload v
  change localRecords N true prior payload (fun u => u = v) + 1 =
    localRecords N true zero zero (fun u => u = v) + (prior v + (1 + payload v)) at boxes
  apply le_trans _ (localRecords_mono N true prior payload (s := fun u => u = v) (fun _ h => h ▸ hv))
  omega

end Packing.InheritedBank

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep InheritedBank

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type*} [Fintype P] {bits : P → ℕ}
    (e : PaidIdentity K D m) (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev G := (output e p bin perm positive first q).layout

/-- The scalar extent used by a retained tie fits in any tested region containing its old site. -/
theorem retained_extent_le (old : p.layout.Site) (s : Site) (prior payload : p.layout.Site → ℕ)
    (hin : s.incoming = incoming p.layout old) (hwork : s.work ≤ payload old)
    (test : (G e p bin perm positive first q).Site → Prop) (hmem : test (.inl old)) :
    max 1 (s.size + incoming (G e p bin perm positive first q) (.inl old)) ≤
      localRecords (G e p bin perm positive first q) true (nextPrior e p bin perm positive first q prior)
        (nextPayload e p bin perm positive first q payload) test := by
  let L := G e p bin perm positive first q
  let hist := nextPrior e p bin perm positive first q prior
  let pay := nextPayload e p bin perm positive first q payload
  apply max_le (one_le_region L true hist pay (.inl old) test hmem)
  apply le_trans _ (payload_incoming_le L hist pay (.inl old) test hmem)
  apply Nat.add_le_add_right
  rw [Site.size, hin, incoming_eq_widths p.layout old]
  exact Nat.add_le_add_right hwork _

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRoutingExport

/-! # Native execution exporting the routing and placement arrays

A single return of the geometry decoder supplies all addressed cable, endpoint,
supplied-count, private counter, and placement arrays, in their native word ABI.
The public frame and other inputs preceding the geometry allocation survive.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open RoutingISA GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM ParseBatchSort CellAddressCircuit

variable {s m n C d k w J A o u W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- The actual geometry ISA reconstructs all routing outputs and leaves the base/count
frame words below its allocation unchanged. No arrays are supplied by an oracle. -/
theorem export_runs (hk : k ≤ w) (width : w ≤ W) (old : Fin J → Fin s) (ports : Fin A → Fin n)
    (rest : VerifierNetwork.Frame σ (Outputs o w)) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (s0 : Bank W) (m0 : Memory W)
    (f : BroadcastFrame) (st : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (fit : f.Fits W (pub 0).val) (space : st.Fits f W (pub 0).val) :
    let t := compile (full F hk old ports rest) pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    GeometryOutput.Placement pub l base start st.dense src t → PhysicalInput pub m0 f st L P l base start src t x →
    rest.eval input (.inr ()) = true →
    ∃ es z mz, Runs pub mac reconstruct s0 m0 es z mz ∧
      traceCost es ≤ GeometryAdvice.cost W u t.size (m*3+(count m C J A+o)) w ∧
      Image F old ports input l.dest (readings mz) ∧
      (∀ i : Fin o, mz (l.dest+m*3+count m C J A+i.val) = word W (value fun j => rest.eval input (.inl (i,j)))) ∧
      ∀ addr, addr < base → addr < start → addr < l.temp → addr < l.dest → addr < st.dense → mz addr = m0 addr := by
  intro t input place physical valid
  let p := CableTriples.frame F hk (le_refl w)
  let e := tail F hk old ports
  let q := GeometryOutput.prepend e rest
  obtain ⟨es,z,mz,run,ct,first,next,preserve⟩ := GeometryOutput.prefix_runs pub mac s0 m0 f st L P l
    base start src p q pins x fit space place physical ((GeometryOutput.prepend_valid e rest input).trans valid)
  have convert (v : Fin w → Bool) : (word W (value v)).val = value v :=
    word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) width))
  refine ⟨es,z,mz,run,ct,⟨?_,?_⟩,?_,preserve⟩
  · intro i c
    have a := first (CableTriples.index i c)
    have hc := (congrArg Fin.val a).trans (convert _)
    rw [CableTriples.index_val] at hc
    exact (by simpa only [readings,Nat.add_assoc] using hc.trans (CableTriples.frame_value F hk le_rfl input i c))
  · intro col
    have a := next ((order col).castAdd o)
    simp only [q,GeometryOutput.prepend_first,Fin.val_castAdd] at a
    exact ((congrArg Fin.val a).trans (convert _)).trans (tail_value F hk old ports input col)
  · intro i
    have a := next (Fin.natAdd (count m C J A) i)
    simpa only [q,GeometryOutput.prepend_rest,Fin.val_natAdd,Nat.add_assoc] using a

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnFragmentSource

/-! # Public interval fragments in the exterior sewing frame

The four words store the site, old start, positive width, and optional source
start. Two flags mark a live fragment and an occupied new source. Ordered
fragments are coalesced whenever the two partial translations continue.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open ParseBatchSort

/-- The enable and source-presence flags, followed by the four physical words. -/
abbrev Column (w : ℕ) := Bool ⊕ (Fin 4 × Fin w)

/-- The sparse physical rectangle with one slot for each possible fragment. -/
abbrev Pin (n w : ℕ) := Fin n × Column w

/-- A genuine fragment carries its site owner and its partial interval map. -/
structure Parsed where
  /-- Public ordinal of the site owning the predecessor interval. -/
  site : ℕ
  /-- Predecessor range and its partial translation into the new incidence word. -/
  run : Interval

/-- The scalar represented by one physical field. -/
def word {w : ℕ} (x : Column w → Bool) (k : Fin 4) : ℕ := value (fun j => x (.inr (k,j)))

/-- Decode one slot, interpreting its source word only on a sourced row. -/
def parseRow {w : ℕ} (x : Column w → Bool) : Parsed :=
  ⟨word x 0,⟨word x 1,word x 2,if x (.inl true) then some (word x 3) else none⟩⟩

/-- Enable bit of one slot of the fixed physical rectangle. -/
def active {n w : ℕ} (x : Pin n w → Bool) (i : Fin n) := x (i,.inl false)

/-- The site, old interval and optional new source stored at one physical slot. -/
def parse {n w : ℕ} (x : Pin n w → Bool) (i : Fin n) := parseRow (fun j => x (i,j))

/-- The true input list in physical order. -/
def list {n w : ℕ} (x : Pin n w → Bool) : List Parsed :=
  (List.finRange n).filterMap fun i => if active x i then some (parse x i) else none

/-- Consecutive fragments of the same site continue either a clamp or a translation. -/
def Parsed.compatible (a b : Parsed) : Prop :=
  a.site = b.site ∧ a.run.oldStart+a.run.width = b.run.oldStart ∧ a.run.source.map (·+a.run.width) = b.run.source

instance (a b : Parsed) : Decidable (a.compatible b) := by unfold Parsed.compatible; infer_instance

/-- Merge two continuing partial translations into the left-hand descriptor. -/
def Parsed.join (a b : Parsed) : Parsed := ⟨a.site,⟨a.run.oldStart,a.run.width+b.run.width,a.run.source⟩⟩

/-- Prepend a physical fragment to an already coalesced chronological list. -/
def prepend (a : Parsed) : List Parsed → List Parsed
  | [] => [a]
  | b::bs => if a.compatible b then a.join b::bs else a::b::bs

/-- The chronological list of maximal partial translations. -/
def coalesce (xs : List Parsed) : List Parsed := xs.foldr prepend []

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end
