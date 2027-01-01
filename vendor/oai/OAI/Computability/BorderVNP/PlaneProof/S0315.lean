module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0300
public import OAI.Computability.BorderVNP.PlaneProof.S0293
public import OAI.Computability.BorderVNP.PlaneProof.S0304
public import OAI.Computability.BorderVNP.PlaneProof.S0305
public import OAI.Computability.BorderVNP.PlaneProof.S0237
public import OAI.Computability.BorderVNP.PlaneProof.S0004
public import OAI.Computability.BorderVNP.PlaneProof.S0283
public import OAI.Computability.BorderVNP.PlaneProof.S0277
public import OAI.Computability.BorderVNP.PlaneProof.S0302
public import OAI.Computability.BorderVNP.PlaneProof.S0299
public import OAI.Computability.BorderVNP.PlaneProof.S0259
public import OAI.Computability.BorderVNP.PlaneProof.S0303
public import OAI.Computability.BorderVNP.PlaneProof.S0090

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedBundleSortSource

/-! # Constructing the scalar header fields from public placement and geometry words

One sparse lookup reads the receive pointer for each original site's actual final cell.
The address of its private description adds that pointer to its relative placement slot.
The work pointer remains the local base of the retained original box.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork Crossing RoutingISA
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0050 (formula eval_formula formula_size)

/-- Per-site owner, private relative slot and staging address, per-cell receive pointer, and validity. -/
abbrev Operands (N C k w : ℕ) :=
  (Fin N × (Fin k ⊕ Bool × Fin w)) ⊕ ((Fin C × Fin w) ⊕ Unit)

/-- Public copy and bank sizes used by the private bundle scanner. -/
structure Shape where
  /-- Number of packed copies at this original site. -/
  copies : ℕ
  /-- One-copy internal bank and incoming port dimensions. -/
  fine : ℕ
  /-- Width of the incoming port bank. -/
  incoming : ℕ
  /-- Reserved report lanes per copy. -/
  cap : ℕ

/-- Construct the six fields after resolving the two independent pointer origins. -/
def Shape.header (h : Shape) (slot base : ℕ) : BundleHeader :=
  ⟨slot,h.copies,base,bottomStride (h.fine+h.incoming) h.cap,h.cap,h.fine+h.incoming⟩

variable {σ : Type*} [Fintype σ] {N C k w : ℕ}

private def recv (c : Fin C) (j : Fin w) : Expr (Operands N C k w) := .input (.inr (.inl (c,j)))
private def request (i : Fin N) (j : Fin k) : Expr (Operands N C k w) := .input (.inl (i,.inl j))

private noncomputable def pointers (codes : Fin C ↪ Fin (2^k)) :
    Frame (Operands N C k w) (Fin N × Fin w) :=
  PackedLookup.lookup (layout (Fin C) (Fin N)) codes recv request

private abbrev Prepared (N C k w : ℕ) := Operands N C k w ⊕ (Fin N × Fin w)

private def addPin (i : Fin N) : Fin w ⊕ Fin w → Expr (Prepared N C k w)
  | .inl j => .input (.inr (i,j))
  | .inr j => .input (.inl (.inl (i,.inr (false,j))))

private noncomputable def fixedField (w n : ℕ) : Fin w → Expr (Prepared N C k w) := fixed (Fin.ofNat (2^w) n)

private noncomputable def emit (shape : Fin N → Shape) : Pins N k w → Expr (Prepared N C k w)
  | .inl (i,.inl j) => .input (.inl (.inl (i,.inl j)))
  | .inl (i,.inr (f,j)) =>
    let h := shape i
    match f.val with
    | 0 => plugExpr (addPin i) (formula w Word.Op.add j)
    | 1 => fixedField w h.copies j
    | 2 => .input (.inl (.inl (i,.inr (true,j))))
    | 3 => fixedField w (bottomStride (h.fine+h.incoming) h.cap) j
    | 4 => fixedField w h.cap j
    | _ => fixedField w (h.fine+h.incoming) j
  | .inr _ => .input (.inl (.inr (.inr ())))

/-- Shared sparse pointer lookup followed by the six-word arithmetic and pin map. -/
noncomputable def headerFrame (codes : Fin C ↪ Fin (2^k)) (shape : Fin N → Shape)
    (up : Frame σ (Operands N C k w)) : Frame σ (Pins N k w) :=
  (((pointers codes).withInput.step (emit shape)).subst up)

/-- The final owner pin remains the original live geometry key. -/
theorem headerFrame_key (codes : Fin C ↪ Fin (2^k)) (shape : Fin N → Shape) (up : Frame σ (Operands N C k w))
    (x : σ → Bool) (i : Fin N) (j : Fin k) :
    (headerFrame codes shape up).eval x (.inl (i,.inl j)) = up.eval x (.inl (i,.inl j)) := by
  simp [headerFrame,emit,StatementCircuit.Expr.eval]

/-- Preserve the validity bit of the original geometry frame. -/
theorem headerFrame_valid (codes : Fin C ↪ Fin (2^k)) (shape : Fin N → Shape) (up : Frame σ (Operands N C k w))
    (x : σ → Bool) :
    (headerFrame codes shape up).eval x (.inr ()) = up.eval x (.inr (.inr ())) := by
  simp [headerFrame,emit,StatementCircuit.Expr.eval]

private theorem fixedField_value (v : Prepared N C k w → Bool) (n : ℕ) (fit : n < 2^w) :
    value (fun j => (fixedField w n j).eval v) = n :=
  (fixed_value v (Fin.ofNat (2^w) n)).trans (Nat.mod_eq_of_lt fit)

/-- A genuine addressed RAM input determines every header field. No completed header
table or sorted sections enter the source frame. -/
theorem headerFrame_value (codes : Fin C ↪ Fin (2^k)) (shape : Fin N → Shape) (up : Frame σ (Operands N C k w))
    (x : σ → Bool) (i : Fin N) (owner : Fin C)
    (key : value (fun j => up.eval x (.inl (i,.inl j))) = (codes owner).val)
    (slot base ptr : ℕ)
    (offset : value (fun j => up.eval x (.inl (i,.inr (false,j)))) = slot)
    (staging : value (fun j => up.eval x (.inl (i,.inr (true,j)))) = base)
    (receive : value (fun j => up.eval x (.inr (.inl (owner,j)))) = ptr)
    (room : ptr+slot < 2^w) (copies : (shape i).copies < 2^w)
    (bank : bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^w)
    (f : Fin 6) :
    value (fun j => (headerFrame codes shape up).eval x (.inl (i,.inr (f,j)))) =
      scalar ((shape i).header (ptr+slot) base) f := by
  let y := up.eval x
  let z := (pointers codes).withInput.eval y
  have address : wordValue y (request i) = (codes owner).val := key
  have read : value (fun j => (pointers codes).eval y (i,j)) = ptr :=
    (PackedLookup.lookup_value (layout (Fin C) (Fin N)) codes recv request y i owner address).trans receive
  have a : value (fun j => (addPin i (.inl j)).eval z) = ptr := by
    simpa only [addPin,z,StatementCircuit.Expr.eval,Frame.withInput_eval_inr] using read
  have b : value (fun j => (addPin i (.inr j)).eval z) = slot := by
    simpa only [addPin,z,y,StatementCircuit.Expr.eval,Frame.withInput_eval_inl] using offset
  have add : value (fun j => (plugExpr (addPin i) (formula w Word.Op.add j)).eval z) = ptr+slot := by
    simp only [plugExpr_eval]
    let v := fun s => (addPin i s).eval z
    change value (fun j => (formula w Word.Op.add j).eval v) = _
    have av : value (v ∘ Sum.inl) = ptr := a
    have bv : value (v ∘ Sum.inr) = slot := b
    rw [eval_formula _ _ v (by simpa only [Word.Op.apply,av,bv] using room),Word.Op.apply,av,bv]
  have cap : (shape i).cap < 2^w := by unfold bottomStride at bank; omega
  have orig : (shape i).fine+(shape i).incoming < 2^w := by unfold bottomStride at bank; omega
  simp only [headerFrame,Frame.subst_eval,Frame.step_eval]
  change value (fun j => (emit shape (.inl (i,.inr (f,j)))).eval z) = _
  fin_cases f
  · exact add
  · exact fixedField_value z _ copies
  · change value (fun j => z (.inl (.inl (i,.inr (true,j))))) = base
    simpa only [z,y,Frame.withInput_eval_inl] using staging
  · exact fixedField_value z _ bank
  · exact fixedField_value z _ cap
  · exact fixedField_value z _ orig

/-- The word encoder is linear in the number of scalar bits up to the sparse sort and
the fixed-width addition circuit. -/
theorem headerFrame_size (codes : Fin C ↪ Fin (2^k)) (shape : Fin N → Shape) (up : Frame σ (Operands N C k w)) :
    (headerFrame codes shape up).size ≤ up.size +
      CellPacketGeometry.LiveWords.histogramBudget C N k w + (N*(k+6*w)+1)*(100*(w+1)) := by
  have hs := queries_size (layout (Fin C) (Fin N)) (fun c => fixed (codes c)) (recv (N := N) (w := w)) request
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  have hp : (pointers (N:=N) (w:=w) codes).size ≤ CellPacketGeometry.LiveWords.histogramBudget C N k w := by
    simpa only [pointers,PackedLookup.lookup,CellPacketGeometry.LiveWords.histogramBudget,Fintype.card_fin,mul_one]
      using hs
  have bound (q : Pins N k w) : (emit (C:=C) shape q).size ≤ 100*(w+1) := by
    rcases q with ⟨i,j|⟨f,j⟩⟩ | u
    · change 1 ≤ _; omega
    · fin_cases f
      · have he := plugExpr_size (addPin (C:=C) (k:=k) i) (formula w Word.Op.add j) (D:=1) le_rfl
          (fun a => by cases a <;> rfl)
        exact he.trans (by simpa only [mul_one] using formula_size w Word.Op.add j)
      all_goals change 1 ≤ _; omega
    · change 1 ≤ _; omega
  have h := Frame.step_size_le (pointers (N:=N) (w:=w) codes).withInput (emit shape) (100*(w+1)) bound
  simp only [Pins,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,Frame.withInput_size] at h
  rw [headerFrame,Frame.subst_size]
  exact (Nat.add_le_add_left (h.trans (Nat.add_le_add_right hp _)) _).trans_eq (by omega)

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteSewnTileCovers

/-! # At most six exterior staging intervals per original tile and copy

The true physical pieces, contiguous free region, and clamped tail of one
tile give a complete interval cover of the sparse executable site's old
input. Their source ordinals use the new physical wire and port rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {D R r t pins link inner n V groups copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V)

local notation "g" => blockWidth (r*n) V
local notation "literalWidth" => G.program.length+t
local notation "groupLane" => groupedLane G V hV groups copies count
local notation "room" => gridRoom G hV
local notation "free" => freeLane hg room
local notation "owner" => BlockHosts.groupOwner (N := FineView.layout N groupLane) (V := V) h
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) owner
local notation "tm" => teamBlocks groups copies count

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : (Fin groups × Fin V) ↪ Fin ap)
    (edge : (N.Edge ⊕ Cables R r (G.program.length+t) link (blockWidth (r*n) V)) ↪ Fin be)
    (port : FreeBlock R V ↪ Fin bp) (v : N.Site) (a : Attached N v) (i : Fin copies)

local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N groupLane (BlockHosts.bundle h) (fun _ : FreeBlock R V => g) free
  owner (BlockHosts.groupAligned h hg room) oldEdge oldPort edge port v
local notation "u" => Equiv.symm tm (Prod.fst (Subtype.val a),i)
local notation "slots" => TileRuns.Slot R r literalWidth link g

local notation "readAt" => copyRead G hV count N h hg oldEdge oldPort edge port v a i
local notation "tileRun" => TileRuns.Run R r literalWidth link g u (Fin.val (Prod.snd (Subtype.val a)))

/-- Convert a genuine tile fragment into its physical source interval. Empty
fragments at the upper endpoint have no source, and do not access the bank. -/
noncomputable def fragment (q : tileRun) : Interval :=
  ⟨q.first,q.width,if h : q.first<g then (readAt ⟨q.first,h⟩).map Fin.val else none⟩

local notation "fr" => fragment G hV count N h hg oldEdge oldPort edge port v a i

private theorem fragment_agrees (q : tileRun) (j : ℕ) (hj : j<q.width) (k : Fin g) (hk : k.val=q.first+j) :
    (readAt k).map Fin.val = (fr q).source.map (·+j) := by
  have fit := q.fit
  let first : Fin g := ⟨q.first,by omega⟩
  have hfirst : q.first<g := first.isLt
  rw [fragment]
  simp only [dite_eq_left hfirst]
  change (readAt k).map Fin.val = ((readAt first).map Fin.val).map (·+j)
  have r₀ := q.read 0 (by omega) first (Nat.add_zero _).symm
  have r₁ := q.read j hj k hk
  cases kind : q.kind with
  | zero =>
    rw [kind] at r₀ r₁
    rw [copyRead_zero G hV count N h hg oldEdge oldPort edge port v a i first r₀,
      copyRead_zero G hV count N h hg oldEdge oldPort edge port v a i k r₁]
    rfl
  | «free» =>
    rw [kind] at r₀ r₁
    obtain ⟨f₀,h₀⟩ := r₀
    obtain ⟨f₁,h₁⟩ := r₁
    obtain ⟨p₀,v₀,b₀⟩ := copyRead_free G hV count N h hg oldEdge oldPort edge port v a i first f₀ h₀
    obtain ⟨p₁,v₁,b₁⟩ := copyRead_free G hV count N h hg oldEdge oldPort edge port v a i k f₁ h₁
    have same : p₁ = p₀ := Subtype.ext (v₁.trans v₀.symm)
    rw [b₀,b₁,same,hk]
    simp [first,Nat.add_assoc]
  | cable side c =>
    rw [kind] at r₀ r₁
    obtain ⟨j₀,v₀,h₀⟩ := r₀
    obtain ⟨j₁,v₁,h₁⟩ := r₁
    obtain ⟨e₀,ve₀,b₀⟩ := copyRead_cable G hV count N h hg oldEdge oldPort edge port v a i first side c j₀ h₀
    obtain ⟨e₁,ve₁,b₁⟩ := copyRead_cable G hV count N h hg oldEdge oldPort edge port v a i k side c j₁ h₁
    have same : e₁=e₀ := Subtype.ext (ve₁.trans ve₀.symm)
    simp [b₀,b₁,same,v₀,v₁]

/-- The physical field, pin and cable pieces cover every live or clamped
old lane in this copy of the retained tile word. -/
theorem tile_cover (small : g ≤ link) :
    Covers ((TileRuns.runs (r:=r) (w:=literalWidth) u a.val.2.val hg small).map fr) readAt := by
  constructor
  · intro p hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact q.fit
  · intro p hp z hz
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    by_cases positive : 0<q.width
    · have fit := q.fit
      let last : Fin g := ⟨q.first+(q.width-1),by omega⟩
      have eqn := fragment_agrees G hV count N h hg oldEdge oldPort edge port v a i q (q.width-1) (by omega) last rfl
      rw [hz] at eqn
      cases he : readAt last with
      | none => simp [he] at eqn
      | some s =>
        simp [he] at eqn
        have hs := s.isLt
        change z+q.width ≤ _
        omega
    · have zero : q.width=0 := by omega
      change (if h : q.first<g then (readAt ⟨q.first,h⟩).map Fin.val else none) = some z at hz
      change z+q.width ≤ _
      rw [zero,Nat.add_zero]
      split at hz
      next hl =>
        cases hs : readAt ⟨q.first,hl⟩ with
        | none => simp [hs] at hz
        | some s =>
          simp [hs] at hz
          exact hz ▸ Nat.le_of_lt s.isLt
      next => cases hz
  · intro p hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact fragment_agrees G hV count N h hg oldEdge oldPort edge port v a i q
  · intro k
    obtain ⟨q,hq,j,hj,hk⟩ := TileRuns.runs_cover (r:=r) (w:=literalWidth) u a.val.2.val hg small k
    exact ⟨fr q,List.mem_map.mpr ⟨q,hq,rfl⟩,j,hj,hk⟩

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteSewnFieldUnique

/-! # Uniqueness of source lanes under concatenation of sparse staging descriptors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open scoped Classical

/-- A source ordinal belongs to this row's half-open old interval. -/
def Interval.Hits (p : Interval) (k : ℕ) : Prop := p.oldStart ≤ k ∧ k < p.oldStart+p.width

/-- Two descriptor occurrences share no original lane. This includes empty rows at any offset. -/
def Interval.Separate (p q : Interval) : Prop := ∀ k, p.Hits k → q.Hits k → False

/-- A separated cover selects exactly one physical list index, even when some descriptors
are empty or have equal source fields. -/
theorem Covers.unique_index {old next : ℕ} {xs : List Interval} {read : Fin old → Option (Fin next)}
    (covered : Covers xs read) (disjoint : xs.Pairwise Interval.Separate) (k : Fin old) :
    ∃! i : Fin xs.length, (xs.get i).Hits k.val := by
  obtain ⟨p,hp,j,hj,hk⟩ := covered.covers k
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp hp
  have hit : (xs.get i).Hits k.val := by rw [eq]; unfold Interval.Hits; omega
  refine ⟨i,hit,?_⟩
  intro a ha
  rcases lt_trichotomy a i with h|h|h
  · exact False.elim ((List.pairwise_iff_get.mp disjoint a i h) _ ha hit)
  · exact h
  · exact False.elim ((List.pairwise_iff_get.mp disjoint i a h) _ hit ha)

/-- Filtering the reservations with zero physical width preserves the source map. -/
theorem Covers.keep_positive {old next : ℕ} {xs : List Interval} {read : Fin old → Option (Fin next)}
    (covered : Covers xs read) : Covers (xs.filter (fun p => decide (0 < p.width))) read := by
  refine ⟨fun p hp => covered.oldFit p (List.mem_filter.mp hp).1,
    fun p hp => covered.newFit p (List.mem_filter.mp hp).1,
    fun p hp => covered.agrees p (List.mem_filter.mp hp).1,?_⟩
  intro k
  obtain ⟨p,hp,j,hj,eq⟩ := covered.covers k
  exact ⟨p,List.mem_filter.mpr ⟨hp,decide_eq_true (Nat.zero_lt_of_lt hj)⟩,j,hj,eq⟩

/-- Relocating all rows by the same base preserves disjointness. -/
theorem Interval.Separate.atOffset {p q : Interval} (h : p.Separate q) (base : ℕ) :
    (SewnField.atOffset base p).Separate (SewnField.atOffset base q) := by
  intro k ha hb
  change base+p.oldStart ≤ k ∧ k < base+p.oldStart+p.width at ha
  change base+q.oldStart ≤ k ∧ k < base+q.oldStart+q.width at hb
  exact h (k-base) (by unfold Interval.Hits; omega) (by unfold Interval.Hits; omega)

/-- Assemble independently ordered source words. Their physical bases must identify a unique
word for every shared ordinal. Each word's internal row order is unrestricted. -/
theorem offsetBlocks_separate {ι : Type*} [Fintype ι] (width start : ι → ℕ) (chunks : ι → List Interval)
    (within : ∀ a p, p ∈ chunks a → p.oldStart+p.width ≤ width a)
    (unique : ∀ a b (i : Fin (width a)) (j : Fin (width b)), start a+i.val = start b+j.val → a=b)
    (each : ∀ a, (chunks a).Pairwise Interval.Separate) :
    (Finset.univ.toList.flatMap fun a => (chunks a).map (atOffset (start a))).Pairwise Interval.Separate := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun a _ => List.pairwise_map.mpr ((each a).imp fun h => h.atOffset _),?_⟩
  apply (Finset.univ.nodup_toList : (Finset.univ : Finset ι).toList.Pairwise (·≠·)).imp
  intro a b ne p hp q hq k hk hl
  obtain ⟨p,pm,rfl⟩ := List.mem_map.mp hp
  obtain ⟨q,qm,rfl⟩ := List.mem_map.mp hq
  have pc := within a p pm
  have qc := within b q qm
  change start a+p.oldStart ≤ k ∧ k < start a+p.oldStart+p.width at hk
  change start b+q.oldStart ≤ k ∧ k < start b+q.oldStart+q.width at hl
  exact ne (unique a b ⟨k-start a,by omega⟩ ⟨k-start b,by omega⟩ (by simp only; omega))

/-- The copy-major grouping of physical rows is disjoint on the whole old port word. -/
theorem copyIntervals_separate {copies width : ℕ} (chunks : Fin copies → List Interval)
    (within : ∀ a p, p ∈ chunks a → p.oldStart+p.width ≤ width) (each : ∀ a, (chunks a).Pairwise Interval.Separate) :
    (copyIntervals copies width chunks).Pairwise Interval.Separate := by
  apply offsetBlocks_separate (fun _ => width) (fun a => a.val*width) chunks within _ each
  intro a b i j h
  have eq : finProdFinEquiv (a,i) = finProdFinEquiv (b,j) := Fin.ext (by
    change i.val+width*a.val = j.val+width*b.val
    simpa only [Nat.add_comm,Nat.mul_comm] using h)
  exact congrArg Prod.fst (finProdFinEquiv.injective eq)

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalTileRows

/-! # Length-dependent frozen operands for reconstructing one grouped input tile

A previous group packs `copies` old teams into each of its ports. A retained free
interval uses the ordinary new team/tile port. A physical exterior interval uses
the actual appended cable ID and its genuine low or high endpoint.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.TileRuns

variable {R r w link g V : ℕ}

/-- The sparse directory coordinate needed by a site's interval record. -/
inductive Target
  /-- Pin the old range to zero. -/
  | zero
  /-- Copy an interval in an actual free port of the new network. -/
  | port (ordinal : ℕ)
  /-- Copy a range at the specified end of the appended cable. -/
  | wire (side : Bool) (ordinal : ℕ)
  deriving DecidableEq

/-- Numeric metadata for a single tile-copy range. All positions are relative to their respective port or edge. -/
structure CopyRow where
  /-- ID of the old grouped port in copy-group then tile order. -/
  oldPort : ℕ
  /-- Which original team within the grouped port. -/
  copy : ℕ
  /-- First original lane in the complete grouped port. -/
  oldOffset : ℕ
  /-- Number of consecutive original lanes reconstructed by this row. -/
  width : ℕ
  /-- Sparse port or wire coordinate in the sewn layout. -/
  target : Target
  /-- First lane within that new port or wire. -/
  newOffset : ℕ
  deriving DecidableEq

variable (u : Fin (R+1)) (tile : Fin V) (copies old : ℕ) (hg : 0 < g) (small : g ≤ link)
    (room : r*(2*w+R*link) ≤ V*g)

/-- Encode the physically named new cable or port in the frozen range descriptor. -/
def copyRow (q : Run R r w link g u tile.val) : CopyRow :=
  let tgt := match q.kind with
    | .zero => Target.zero
    | .free => Target.port (u.val*V+tile.val)
    | .cable s c => Target.wire s (FourSlot.pieceOrdinal old V hg small (by omega) room c).val
  let dst := match q.kind with
    | .free => q.first
    | _ => 0
  ⟨u.val/copies*V+tile.val,u.val%copies,u.val%copies*g+q.first,q.width,tgt,dst⟩

/-- The bounded frozen row list for one actual old group-port copy. -/
noncomputable def copyRows : List CopyRow :=
  (runs u tile.val hg small).map (copyRow u tile copies old hg small room)

/-- Six rows suffice even for a tile that straddles a processor boundary. -/
theorem copyRows_length : (copyRows u tile copies old hg small room).length ≤ 6 := by
  rw [copyRows,List.length_map]
  exact runs_length u tile.val hg small

/-- All encoded offsets fit the full port of the previous copy group. -/
theorem copyRow_oldFit (positive : 0 < copies) (q : Run R r w link g u tile.val) :
    let row := copyRow u tile copies old hg small room q
    row.oldOffset+row.width ≤ copies*g := by
  have fit := q.fit
  have bound := Nat.mul_le_mul_right g (Nat.succ_le_of_lt (Nat.mod_lt u.val positive))
  rw [Nat.succ_mul] at bound
  change u.val%copies*g+q.first+q.width ≤ copies*g
  omega

/-- The frozen free-port ordinal is the real port name and each offset is the authentic delivered lane. -/
theorem copyRow_free (q : Run R r w link g u tile.val) (h : q.kind = .free)
    (i : ℕ) (hi : i < q.width) (k : Fin g) (hk : k.val = q.first+i) :
    let row := copyRow u tile copies old hg small room q
    ∃ f : FreePort R r w, lookup (link := link) u tile.val k = some (.inl f) ∧
      freeLane hg room f = ⟨(u,tile),k⟩ ∧
      row.target = .port (finProdFinEquiv (u,tile)).val ∧ row.newOffset+i = k.val := by
  have read := q.read i hi k hk
  rw [h] at read
  obtain ⟨f,hf⟩ := read
  refine ⟨f,hf,lookup_free_lane hg room u tile k f hf,?_,?_⟩
  · simp only [copyRow,h,finProdFinEquiv_apply_val]
    congr 1
    ac_rfl
  · simpa only [copyRow,h] using hk.symm

/-- The appended sparse cable and its side identify the actual bit copied into the old grouped port. -/
theorem copyRow_cable (q : Run R r w link g u tile.val) (s : Bool) (c : Cables R r w link g)
    (h : q.kind = .cable s c) (i : ℕ) (hi : i < q.width) (k : Fin g) (hk : k.val = q.first+i) :
    let row := copyRow u tile copies old hg small room q
    ∃ j : Fin (cableWidth c), lookup u tile.val k = some (.inr (s,⟨c,j⟩)) ∧
      row.target = .wire s (FourSlot.pieceOrdinal old V hg small (by omega) room c).val ∧ row.newOffset+i=j.val := by
  have read := q.read i hi k hk
  rw [h] at read
  obtain ⟨j,hj,hj'⟩ := read
  exact ⟨j,hj',by simp [copyRow,h],by simp [copyRow,h,hj]⟩

/-- A zero-clamp descriptor only covers positions outside the genuine processor array. -/
theorem copyRow_zero (q : Run R r w link g u tile.val) (h : q.kind = .zero)
    (i : ℕ) (hi : i < q.width) (k : Fin g) (hk : k.val = q.first+i) :
    lookup (r := r) (w := w) (link := link) u tile.val k = none ∧ (copyRow u tile copies old hg small room q).target = .zero := by
  have read := q.read i hi k hk
  rw [h] at read
  exact ⟨read,by simp [copyRow,h]⟩

/-- The old copy-index and within-copy offset account for every original grouped input lane. -/
theorem copyRows_cover (k : Fin g) :
    ∃ q ∈ runs (r := r) (w := w) u tile.val hg small, ∃ row ∈ copyRows u tile copies old hg small room,
      row = copyRow u tile copies old hg small room q ∧ ∃ i < row.width,
        u.val%copies*g+k.val = row.oldOffset+i ∧ Reads u tile.val q.kind i k := by
  obtain ⟨q,mem,i,hi,eq⟩ := runs_cover (r := r) (w := w) u tile.val hg small k
  exact ⟨q,mem,_,List.mem_map.mpr ⟨q,mem,rfl⟩,rfl,i,hi,by change _ = _+q.first+i; omega,q.read i hi k eq⟩

end Diagonal.ExternalSew.TileRuns

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnFragmentJoin

/-! # Joining the physical retained-wire and exterior-port fragment lists -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open Crossing VPVNP.VerifierNetwork

variable {σ : Type} [Fintype σ] {n m w : ℕ}
variable (left : Frame σ (Pin n w)) (right : Frame σ (Pin m w))

private def selectJoined (p : Pin (n+m) w) : Pin n w ⊕ Pin m w :=
  Fin.addCases (fun i => Sum.inl (i,p.2)) (fun j => Sum.inr (j,p.2)) p.1

/-- The complete physical operand list has the wire rectangle followed by the retained
port rectangle, with a common input valuation and exactly the sum of their gate counts. -/
noncomputable def joinFrame : Frame σ (Pin (n+m) w) := (parallelFrame left right).select selectJoined

theorem joinFrame_size : (joinFrame left right).size = left.size + right.size := by simp [joinFrame]

private def row {a : ℕ} (x : Pin a w → Bool) (i : Fin a) := if active x i then some (parse x i) else none

/-- The raw parser visits both real arrays without adding or dropping any enabled rows. -/
theorem joinFrame_list (x : σ → Bool) :
    list ((joinFrame left right).eval x) = list (left.eval x) ++ list (right.eval x) := by
  let z := (joinFrame left right).eval x
  have l (i : Fin n) (c : Column w) : z (Fin.castAdd m i,c) = left.eval x (i,c) := by
    simp [z,joinFrame,selectJoined]
  have r (i : Fin m) (c : Column w) : z (Fin.natAdd n i,c) = right.eval x (i,c) := by
    simp [z,joinFrame,selectJoined]
  have leftRow (i : Fin n) : row z (Fin.castAdd m i) = row (left.eval x) i := by
    unfold row active parse
    simp only [l]
  have rightRow (i : Fin m) : row z (Fin.natAdd n i) = row (right.eval x) i := by
    unfold row active parse
    simp only [r]
  change (List.finRange (n+m)).filterMap (row z) = (List.finRange n).filterMap (row (left.eval x)) ++
    (List.finRange m).filterMap (row (right.eval x))
  have indices : List.finRange (n+m) = (List.finRange n).map (Fin.castAdd m) ++ (List.finRange m).map (Fin.natAdd n) := by
    rw [← List.ofFn_id,List.ofFn_add,List.ofFn_eq_map,List.ofFn_eq_map]
    rfl
  rw [indices,List.filterMap_append,List.filterMap_map,List.filterMap_map]
  exact congrArg₂ (·++·) (congrArg (List.filterMap · (List.finRange n)) (funext leftRow))
    (congrArg (List.filterMap · (List.finRange m)) (funext rightRow))

/-- Filtering the common gate list to a real host commutes with the two physical passes. -/
theorem joinFrame_siteRuns (x : σ → Bool) (v : ℕ) :
    siteRuns v (list ((joinFrame left right).eval x)) =
      siteRuns v (list (left.eval x)) ++ siteRuns v (list (right.eval x)) := by
  simp only [joinFrame_list,siteRuns,List.filterMap_append]

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnFragmentPair

/-! # Observable correctness of the two-fragment coalescing circuit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open PairGate

variable {w : ℕ}

private theorem saved (x : Raw w → Bool) (p : Raw w) : (loaded w).eval x (.inl p) = x p := by
  simp [loaded,loadBit,StatementCircuit.Expr.eval]

private theorem identity_of_false (x : Raw w → Bool) (hm : merge.eval ((loaded w).eval x) = false) :
    (pair w).eval x = x := by
  funext ⟨b,c⟩
  cases b <;> rcases c with f | ⟨k,j⟩
  · cases f <;> simp [pair,outputBit,StatementCircuit.Expr.eval,saved]
  · by_cases h : k = 2 <;> simp [pair,outputBit,h,mux_eval,hm,rawWord,StatementCircuit.Expr.eval,saved]
  · cases f <;> simp [pair,outputBit,flag,hm,StatementCircuit.Expr.eval,saved]
  · simp [pair,outputBit,StatementCircuit.Expr.eval,saved]

private theorem joined_width (x : Raw w → Bool) (hm : merge.eval ((loaded w).eval x) = true)
    (fits : word (fun j => x (false,j)) 2 + word (fun j => x (true,j)) 2 < 2^w) :
    word (fun j => (pair w).eval x (false,j)) 2 =
      word (fun j => x (false,j)) 2 + word (fun j => x (true,j)) 2 := by
  have hs := sum_value x (1 : Fin 3) (by simpa using fits)
  simp only [decide_true] at hs
  simp only [word,pair,Frame.step_eval,outputBit,ite_true,mux_eval,hm]
  exact hs

private theorem identity_absorb {l r : Column w → Bool}
    (h : ¬ (l (.inl false) = true ∧ r (.inl false) = true ∧ (parseRow l).compatible (parseRow r))) :
    absorb (read l) (read r) = (read l,read r) := by
  cases hl : l (.inl false) <;> cases hr : r (.inl false) <;> simp_all [absorb,read]

/-- For every pair of in-bounds enabled descriptors, the circuit returns the exact
joined interval in its left slot and clears its right slot precisely when the two
partial translations continue. -/
theorem pair_spec (w : ℕ) : PairSpec (pair w) := by
  intro x fits
  let l : Column w → Bool := fun j => x (false,j)
  let r : Column w → Bool := fun j => x (true,j)
  let z := (pair w).eval x
  change (read (fun j => z (false,j)),read (fun j => z (true,j))) = absorb (read l) (read r)
  have test := merge_iff x fits
  change _ ↔ l (.inl false) = true ∧ r (.inl false) = true ∧ (parseRow l).compatible (parseRow r) at test
  cases hm : merge.eval ((loaded w).eval x) with
  | false =>
    have neg := mt test.mpr (by simp [hm])
    have h := identity_of_false x hm
    change z = x at h
    rw [h]
    exact (identity_absorb neg).symm
  | true =>
    obtain ⟨hl,hr,hc⟩ := test.mp hm
    have hb := fits true (parseRow r) (by change parseRow r ∈ read r; simp [read,hr])
    have hw := (Parsed.join_fits hc hb).1
    change word l 1 + (word l 2 + word r 2) < 2^w at hw
    have width := joined_width x hm (by change word l 2 + word r 2 < _; omega)
    have field (k : Fin 4) (h : k ≠ 2) : word (fun j => z (false,j)) k = word l k := by
      simp [z,pair,word,outputBit,h,rawWord,StatementCircuit.Expr.eval,saved,l]
    have enabled (t : Bool) : z (false,.inl t) = l (.inl t) := by
      cases t <;> simp [z,pair,outputBit,StatementCircuit.Expr.eval,saved,l]
    have disabled : z (true,.inl false) = false := by
      simp [z,pair,outputBit,hm,StatementCircuit.Expr.eval]
    change word (fun j => z (false,j)) 2 = word l 2 + word r 2 at width
    simp only [read,enabled,disabled,hl,hr,ite_true,Bool.false_eq_true,ite_false,absorb,hc]
    simp only [parseRow,Parsed.join,enabled,field 0 (by decide),field 1 (by decide),field 3 (by decide),width]

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnFragmentSortPartition

/-! # Recovering each site's chronological interval partition after the sparse sort

Input slots may be interleaved arbitrarily across or within sites, and may include
zero-width reservations. If their descriptors form the site's genuine partition up to a
permutation, the ordered positive output is exactly that partition with empty rows removed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

variable {n w old next k : ℕ}

private theorem starts_from (runs : List Interval) (tiles : Partition old k runs) :
    ∀ p ∈ runs, k ≤ p.oldStart := by
  induction runs generalizing k with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨atStart,_,tail⟩ := tiles
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact atStart.ge
    · exact atStart.ge.trans ((Nat.le_add_right ..).trans (ih tail _ hp))

private theorem partition_order (runs : List Interval) (tiles : Partition old k runs)
    (positive : ∀ p ∈ runs, 0 < p.width) : runs.Pairwise (fun a b => a.oldStart < b.oldStart) := by
  induction runs generalizing k with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    have tail := tiles.2.2
    apply List.pairwise_cons.mpr
    refine ⟨fun b hb => ?_, ih tail (fun p hp => positive p (List.mem_cons_of_mem a hp))⟩
    exact (Nat.lt_add_of_pos_right (positive a List.mem_cons_self)).trans_le (starts_from rest tail b hb)

private theorem positive_projection (v : ℕ) (xs : List Parsed) :
    siteRuns v (xs.filter (fun p => decide (0 < p.run.width))) =
      (siteRuns v xs).filter (fun r => decide (0 < r.width)) := by
  unfold siteRuns
  rw [List.filterMap_filter,List.filter_filterMap]
  apply congrArg (fun f => xs.filterMap f)
  funext p
  by_cases hs : p.site = v <;> by_cases hp : 0 < p.run.width <;> simp [hs,hp,Option.filter]

/-- Sorted input fragments are ordered by owner and by predecessor offset within each owner. -/
theorem Sorted.siteOrder {x y : Pin n w → Bool} (h : Sorted x y) :
    (list y).Pairwise (fun a b => a.site ≤ b.site) :=
  h.ordered.imp (by intro a b hab; unfold Parsed.before at hab; omega)

private theorem projected_order {xs : List Parsed} (h : xs.Pairwise Parsed.before) (v : ℕ) :
    (siteRuns v xs).Pairwise (fun a b => a.oldStart ≤ b.oldStart) := by
  apply List.pairwise_filterMap.mpr
  apply h.imp
  intro a b hab r hr s hs
  by_cases ha : a.site = v
  · by_cases hb : b.site = v
    · simp only [ha,hb,ite_true,Option.some.injEq] at hr hs
      subst r; subst s
      unfold Parsed.before at hab
      omega
    · simp [hb] at hs
  · simp [ha] at hr

/-- The site's sorted records reproduce its exact ordered, positive-width partition.
The supplied physical roster can contain empty descriptors anywhere. -/
theorem Sorted.siteRuns_eq {x y : Pin n w → Bool} (h : Sorted x y) (v : ℕ) (roster : List Interval)
    (rows : (siteRuns v (list x)).Perm roster) (tiles : Partition old k roster) :
    siteRuns v (list y) = roster.filter (fun r => decide (0 < r.width)) := by
  let keep := fun r : Interval => decide (0 < r.width)
  let out := roster.filter keep
  have perm : (siteRuns v (list y)).Perm out := by
    have mapped := h.perm.filterMap (fun p => if p.site = v then some p.run else none)
    change (siteRuns v (list y)).Perm (siteRuns v _) at mapped
    rw [positive_projection] at mapped
    exact mapped.trans (rows.filter keep)
  have strict : out.Pairwise (fun a b => a.oldStart < b.oldStart) :=
    partition_order out (Partition.filter_positive roster k tiles)
      (fun r hr => of_decide_eq_true (List.mem_filter.mp hr).2)
  have inject := List.inj_on_of_nodup_map (f := Interval.oldStart)
    (List.pairwise_map.mpr (strict.imp (fun a => a.ne)))
  apply perm.eq_of_pairwise _ (projected_order h.ordered v) (strict.imp (fun a => a.le))
  intro a b ha hb hab hba
  exact inject (perm.subset ha) hb (le_antisymm hab hba)

/-- The coalesced physical sort returns precisely the canonical exterior intervals of
the actual lane map. It suffices to specify each owner's sparse raw roster up to permutation. -/
theorem Sorted.coalesced_siteRuns {x y : Pin n w → Bool} (h : Sorted x y)
    (v : ℕ) (read : Fin old → Option (Fin next)) (roster : List Interval)
    (rows : (siteRuns v (list x)).Perm roster) (tiles : Partition old 0 roster)
    (good : ∀ p ∈ roster, Good read p) : siteRuns v (coalesce (list y)) = intervals read := by
  rw [project_coalesce _ _ h.siteOrder,h.siteRuns_eq v roster rows tiles]
  exact filter_localRuns_eq read roster tiles good

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalGroupedHosts

/-! # Recovering a sewn block host from the actual grouped terminal port

In the flattened network the original bundle and tile still label a grouped
external port. Its attachment supplies the vertex for every real processor
lane in that block and for every exterior interval endpoint.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Crossing Packing TeamContraction FieldExport
open scoped Classical

variable {R r t pins link inner n D groups tiles copies : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge) (pos : 0<tiles) (count : groups*copies = R+1)
    (L : Network D (Fin groups × Fin tiles) (fun _ => copies*blockWidth (r*n) tiles))

/-- Use the actual grouped argument's attachment. An index outside the initial
rectangle reads the first tile, the same convention as the bottom deck grid. -/
def attachedHosts : BlockHosts (FineView.layout L (groupedLane G tiles pos groups copies count))
    (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) tiles) := by
  refine ⟨fun z => L.attach ((teamBlocks groups copies count z.1).1,if hi : z.2 < tiles then ⟨z.2,hi⟩ else ⟨0,pos⟩),?_⟩
  intro p
  let a := groupedLane G tiles pos groups copies count p
  let g := blockWidth (r*n) tiles
  have coords := groupedLane_coordinates G pos groups copies count p
  have index : (teamOrdinal p).val/g < tiles := coords.2.1 ▸ a.1.2.isLt
  change L.attach a.1 = _
  apply congrArg L.attach
  apply Prod.ext
  · rfl
  · apply Fin.ext
    have raw : (rawBlock g p).2 = (teamOrdinal p).val/g := by rw [teamOrdinal_val]; rfl
    rw [raw,dite_eq_left index]
    exact coords.2.1

/-- The static pointer name used for each original team and block. -/
def attachedName (offset : Fin groups → ℕ) (copies team block : ℕ) : ℕ :=
  if h : team/copies < groups then offset ⟨team/copies,h⟩+block else 0

/-- All exported block pointers name exactly the physical attachment, including
tiles with no live processor lane. -/
theorem attached_name {s : ℕ} (site : L.Site ↪ Fin s) (offset : Fin groups → ℕ)
    (origin : ∀ z : Fin groups × Fin tiles, (site (L.attach z)).val = offset z.1+z.2.val)
    (u : Fin (R+1)) (i : ℕ) (hi : i < tiles) :
    attachedName offset copies u.val i = (site ((attachedHosts G pos count L).host (u,i))).val := by
  let group := (teamBlocks groups copies count u).1
  have fit : u.val/copies < groups := group.isLt
  rw [attachedName,dite_eq_left fit]
  change _ = (site (L.attach (group,if h : i<tiles then ⟨i,h⟩ else ⟨0,pos⟩))).val
  rw [dite_eq_left hi]
  exact (origin (group,⟨i,hi⟩)).symm

/-- The attachment-defined table agrees with the physical grid constructor's
retained vertex map at each original block. -/
theorem attached_eq_retained {q d : ℕ}
    (order : Fin (tileCount q d) ≃ (Fin q → Cover.Deck (d+2)))
    (position : (Fin q → Cover.Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (N : Network D (Fin groups × Fin (tileCount q d)) (fun _ => copies*inputBlockWidth r n q d))
    (keep : Retains (groupedBottom G q d order position groups copies) N) (u : Fin (R+1)) (i : ℕ) :
    (attachedHosts G Fintype.card_pos count N).host (u,i) =
      (blockHosts G q d order position groups copies count N keep).host (u,i) := by
  let grp := (teamBlocks groups copies count u).1
  let v : Fin (tileCount q d) := if h : i < tileCount q d then ⟨i,h⟩ else ⟨0,Fintype.card_pos⟩
  have owner : order v = baseHost order i := by
    dsimp only [v,baseHost,tileCount]
    split <;> rfl
  exact (keep.attach (grp,v)).trans (congrArg (fun z => keep.site ⟨grp,z⟩) owner)

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorSupplementalSources

/-! # Original chunk sources on the memory between the supplemental and exterior passes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement.Batch

open VPVNP.BurstRAM CellSparse CellSparse.Packet

variable {w count tasks controls : ℕ} {Site : Type}

/-- The source placement restricted to the packet metadata read by the supplemental pass. -/
def Owned.metadata (o : Owned Site) : Placed Site := { o.placed with external := [] }

/-- The original descriptor prefix, original-site bodies, geometry and supplemental
records supply all the metadata reads before an exterior buffer is encoded. -/
theorem metadataOriginal (o : Owned Site) (m : Memory w)
    (rows : WordsAt (readings m) o.placed.descriptorBase (CellPacket.descriptors (prefixChunks o.placed)))
    (boxes : ∀ c ∈ prefixChunks o.placed, c.Stored (readings m))
    (geom : WordsAt (readings m) o.geometry (fieldList record o.placed.rows++fieldList vector o.placed.reports))
    (supp : WordsAt (readings m) o.layout.supplement (o.extra.flatMap record)) :
    Original o.metadata o.layout o.geometry o.extra m := by
  refine ⟨rows,boxes,geom,supp,?_⟩
  intro j hj
  exact False.elim (Nat.not_lt_zero j hj)

/-- The real seven-word row survives the supplemental stores. Its full patched
descriptor stream and original-site sources are readable before the sparse pass
publishes the encoded exterior and its two replacement operands. -/
theorem patchedMetadata (m : Memory w) (owned : ℕ → Owned Site) (i : ℕ) (hi : i<count) :
    let o := owned i
    let cells := fun j => (owned j).cell
    let patched := written m cells count
    o.typed.Stored m tasks i →
    Stored o.cell tasks controls i m → Room o.cell w →
    o.layout.reportWords=(fieldList vector o.placed.reports).length →
    o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length=o.layout.tail →
    Original o.metadata o.layout o.geometry o.extra m →
    (o.layout.merged < o.layout.tail ∨ o.layout.tail+12 ≤ o.layout.merged) →
    (∀ k ≤ i, ∀ a, originalSource o.metadata o.layout o.geometry o.extra a → (cells k).Outside a) →
    (∀ k, i < k → k < count → ∀ a,
      (⟨Supplement.task o.layout o.metadata o.geometry o.extra,o.callRow⟩ : TypedBatch.Task).SourceAt tasks i a →
      (cells k).Outside a) →
    (∀ k < count, ∀ j < 7, (cells k).Outside (tasks+7*i+j)) →
    o.typed.Stored patched tasks i ∧
      WordsAt (readings patched) o.typed.cell.descriptorBase (CellPacket.descriptors o.typed.cell.chunks) ∧
      ∀ c ∈ o.typed.cell.chunks, c.Stored (readings patched) := by
  intro o cells patched row scalars room report prefixEnd original self early later taskRows
  have source := typed_stored m cells hi o.metadata o.geometry o.callRow o.extra rfl report prefixEnd
    scalars room original self early later
  exact ⟨task_row m cells o.typed row taskRows,source.descriptors,source.chunks⟩

end RoutingISA.CellPacket.Supplement.Batch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomNamedReads

/-! # Physical compact report bits and the original verifier's named uses

The sparse scanner orders reports by the private weighted list. Resolving that
list at a copy recovers the named use of the corresponding fine rule. A passing
rewired unary vertex therefore supplies exactly its original power-word bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing GridBoxes CellSparse
open scoped Classical

/-- A fine factor reads relative wires from its box. Unary source names are
resolved through the use-bit stream at this copy. -/
def namedRead (bank : ℕ → Bool) (off copy : ℕ) (use : Port → Bool) : Factor → Option (Bool × Option ℕ)
  | .unary wire tag => if bank (off+wire) = use tag then some (false,none) else none
  | f => f.observe bank off copy

/-- The kth source of the sidecar resolves to its own use bit in this copy. -/
def NamedAt (bank : ℕ → Bool) (use : Port → Bool) (copies copy : ℕ) :
    ℕ → List (Port × ℕ) → Prop
  | _, [] => True
  | cursor, (tag,_) :: ps => bank (cursor+copy) = use tag ∧ NamedAt bank use copies copy (cursor+copies) ps

/-- The list of expanded private reads at this copy is the genuine named source
calculation whenever the scanner's per-row use bits are the indicated values. -/
theorem compactReads_named (bank : ℕ → Bool) (use : Port → Bool) (off copies copy next cursor : ℕ)
    (fs : List Factor) (h : NamedAt bank use copies copy cursor (sidecar next fs)) :
    compactReads bank off copy copies cursor fs = fs.map (namedRead bank off copy use) := by
  induction fs generalizing next cursor with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | truth | sign | gadget => simp [compactReads,namedRead,ih next cursor (by simpa [sidecar] using h)]
    | unary wire tag =>
      simp only [sidecar,NamedAt] at h
      simp [compactReads,namedRead,h.1,ih _ _ h.2]

/-- At an actual original vertex this comparison is exactly the verifier's specified
local rule on its named incidence lanes. -/
theorem rule_read {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → C) (c : C) {m n : ℕ} (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (v : {v : N.Site // cell v = c}) (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val)))
    (r : Rule N v.val) (bank : ℕ → Bool) (off copy : ℕ) (use : Port → Bool) :
    namedRead bank off copy use (ruleFactor N cell c edgeID portID v order r) =
      if r.passes (fun l => bank (off+(lane N cell c edgeID portID v l).val)) use
      then some (false,none) else none := by
  cases r with
  | truth f =>
    change (ruleFactor N cell c edgeID portID v order (.truth f)).observe bank off copy = _
    rw [observe_rule,accepts_passes]
    rfl
  | unary l t => simp [namedRead,ruleFactor,Rule.passes]

/-- On the physical staged directory all fine vertices of the named cell read
exactly their original guard, including the chosen unary input. -/
theorem staged_grid_reads {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → C) (c : C) {m n s : ℕ} (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (rules : ∀ v : {v : N.Site // cell v = c}, Rule N v.val)
    (bank : ℕ → Bool) (boxes : List (List Factor)) (use : Port → Bool) (base stride copies copy next cursor : ℕ)
    (hi : copy < copies) :
    let fs := factors N cell c siteID edgeID portID rules
    (∀ r ∈ links base stride copies cursor (sidecar next fs), r.Valid boxes bank) →
    NamedAt bank use copies copy cursor (sidecar next fs) →
    (stage next fs).map (fun f => f.observe bank (base+copy*stride) copy) =
      (siteList N cell c siteID).map (fun v =>
        if (rules v).passes (fun l => bank ((base+copy*stride)+(lane N cell c edgeID portID v l).val)) use
        then some (false,none) else none) := by
  intro fs hl hn
  rw [stage_observe bank boxes base stride copies copy hi next cursor fs hl,
    compactReads_named bank use (base+copy*stride) copies copy next cursor fs hn]
  simp only [fs,factors,List.map_map,Function.comp_def,rule_read]

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRoutingIncidence

/-! # Incidence at the physical cells of the routed batch

Both inputs to the public label selector count individual lanes. Their sparse directory
pointers and widths come from the same packed network and prefix pass. The incidence
bound follows from the local expanded record count of that network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing Shortening CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Finset
open Cube.Physical Cube.Balancing
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0303 (sum_lanes embedded_sum_le)

variable {D C : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}

/-- The live cable incidence count used by the balancing scan is bounded by the
expanded weights at the same physical cell. -/
theorem cable_incidence_le_records (N : Network D P bits) (cell : N.Site → Fin C)
    (prior payload : N.Site → ℕ) (c : Fin C) :
    (univ.filter (fun b : LiveBit N cell =>
      c ∈ ({crossSrc N cell b.1, crossDst N cell b.1} : Finset (Fin C)))).card ≤
      localRecords N true prior payload (fun v => cell v = c) := by
  let hit (e : N.Edge) := c ∈ ({cell (N.src e), cell (N.dst e)} : Finset (Fin C))
  rw [card_filter, sum_lanes (crossWidth N cell) (fun e => hit e.val),testedWidth]
  let inc (e : N.Edge) :=
    (if cell (N.src e) = c then recordCost true (N.width e) else 0) +
      if cell (N.dst e) = c then recordCost true (N.width e) else 0
  have first : (∑ e : N.CrossingEdge cell, if hit e.val then N.width e.val else 0) ≤
      ∑ e : N.CrossingEdge cell, inc e.val := by
    apply sum_le_sum
    intro e _
    by_cases hs : c = cell (N.src e.val) <;> by_cases hd : c = cell (N.dst e.val) <;>
      simp [hit,inc,hs,hd,eq_comm,recordCost] <;> omega
  have second := embedded_sum_le (Function.Embedding.subtype (fun e : N.Edge => cell (N.src e) ≠ cell (N.dst e))) inc
  have ends : (∑ e, inc e) =
      testedWidth (fun e => recordCost true (N.width e)) (fun e => cell (N.src e) = c) +
      testedWidth (fun e => recordCost true (N.width e)) (fun e => cell (N.dst e) = c) := by
    unfold inc testedWidth
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases hs : cell (N.src e) = c <;> by_cases hd : cell (N.dst e) = c <;> simp [hs,hd]
  have f := first.trans (second.trans_eq ends)
  have hb : testedWidth (fun e => recordCost true (N.width e)) (fun e => cell (N.src e) = c) +
      testedWidth (fun e => recordCost true (N.width e)) (fun e => cell (N.dst e) = c) ≤
      localRecords N true prior payload (fun v => cell v = c) := by
    unfold localRecords
    dsimp only
    omega
  refine le_trans ?_ (f.trans hb)
  apply le_of_eq
  apply sum_congr rfl
  intro e _
  by_cases he : hit e.val <;> simp [he,crossWidth]

/-- The positive seven-word delivery rows in the actual private-prefix image give the
per-cell incoming-bit incidence used by the balancing scan, including any pinned field. -/
theorem Image.private_incoming {s m n d k w W : ℕ} {σ : Type*} [Fintype σ]
    (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (F : Fields s m n C d k w σ) {x : σ → Bool}
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (width : ∀ p, bits (live p) = dir.block) (bound : dir.DestinationBounds)
    (head origin gap : ℕ) (before after : ℕ → ℕ)
    (img : Image F (siteID ∘ old) (portID ∘ live ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout head origin m C dir.entries dir.description gap).Image before dir.entries after)
    (room : (privateLayout head origin m C dir.entries dir.description gap).Fits W before)
    (prior payload : N.Site → ℕ) (desc : ∀ j, dir.description ≤ payload (old j)) :
    let pp := Directory.ISA.placement after (bases origin m C dir.entries).privatePairs
    let lp := Directory.ISA.placement after (bases origin m C dir.entries).livePairs
    let rows := dir.directory pp lp
    ∀ (recv : Fin rows.length → Fin C), (∀ i, (recv i).val = rows[i.val].cell) → ∀ c,
      (univ.filter (fun b : Bits (fun i : Fin rows.length => rows[i.val].width) => c = recv b.1)).card ≤
        localRecords N true prior payload (fun v => cell v = c) := by
  intro pp lp rows recv atCell c
  let p := img.networkPlacement N cell aux siteID edgeID portID F net code fit dir old live width
    head origin gap before after run room
  have oldCell (j : Fin dir.entries) : (pp j.val).1 = (cell (old j)).val :=
    congrArg Prod.fst (p.entry (.inl j))
  have liveCell (a : Fin dir.teams × Fin dir.sites) :
      (lp (a.1.val*dir.sites+a.2.val)).1 = (cell (N.attach (live a))).val :=
    congrArg Prod.fst (p.entry (.inr a))
  have h := dir.incoming_le_records N cell pp lp bound old live prior payload desc width oldCell liveCell c
  rw [card_filter, sum_lanes (fun i : Fin rows.length => rows[i.val].width) (fun i => c = recv i)]
  convert h using 2
  funext i
  exact propext (Fin.ext_iff.trans ((eq_comm).trans (by rw [atCell])))

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end
