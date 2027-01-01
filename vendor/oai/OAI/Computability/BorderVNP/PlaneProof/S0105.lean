module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0098
public import OAI.Computability.BorderVNP.PlaneProof.S0083
public import Mathlib.Data.Sym.Sym2.Order
public import OAI.Computability.BorderVNP.PlaneProof.S0091
public import OAI.Computability.BorderVNP.PlaneProof.S0068
public import OAI.Computability.BorderVNP.PlaneProof.S0097
public import OAI.Computability.BorderVNP.PlaneProof.S0094
public import OAI.Computability.BorderVNP.PlaneProof.S0084
public import OAI.Computability.BorderVNP.PlaneProof.S0052

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedCellAddressPhysical

/-! # The batched address scan on the actual adaptive network

A positive-width row in the scan is either a real internal cable, one real site
staging slab, one crossing incidence, or one external port. Zero-width holes
and markers contribute no slots. Site ownership is read through the actual
sparse pointers of the public input, including pointers that change between epochs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressPhysical

open Crossing CellAddressCircuit CellAddresses ParseBatchSort Function
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0040 (endRow)
open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Sparse raw input fields for the given branch, with zero widths in all unused rows. -/
structure Represents (x : σ → Bool) : Prop where
  /-- A placed site stores its current cell. -/
  owner : ∀ v, value (x ∘ F.owner (siteID v)) = (F.cells (cell v)).val
  /-- Each live source pointer names the actual source. -/
  src : ∀ e, value (x ∘ F.ptr (.inl (.inl (edgeID e)))) = (F.sites (siteID (N.src e))).val
  /-- Each live destination pointer names the actual destination. -/
  dst : ∀ e, value (x ∘ F.ptr (.inl (.inr (edgeID e)))) = (F.sites (siteID (N.dst e))).val
  /-- A live port names the site to which it is attached. -/
  attach : ∀ p, value (x ∘ F.ptr (.inr (portID p))) = (F.sites (siteID (N.attach p))).val
  /-- The physical cable width register. -/
  edge : ∀ e, value (x ∘ F.edgeWidth (edgeID e)) = N.width e
  /-- The per-site staging width. -/
  stage : ∀ v, value (x ∘ F.auxWidth (siteID v)) = aux v
  /-- The port width register. -/
  port : ∀ p, value (x ∘ F.portWidth (portID p)) = bits p
  /-- Reserved cable holes have no live lanes. -/
  edgeHole : ∀ i, i ∉ Set.range edgeID → value (x ∘ F.edgeWidth i) = 0
  /-- Reserved site holes have no staging words. -/
  stageHole : ∀ i, i ∉ Set.range siteID → value (x ∘ F.auxWidth i) = 0
  /-- Reserved port holes have no supplied bits. -/
  portHole : ∀ i, i ∉ Set.range portID → value (x ∘ F.portWidth i) = 0

variable {x : σ → Bool}

private theorem srcKey (h : Represents N cell aux siteID edgeID portID F x) (e : N.Edge) :
    (data F x).loc (.inl (.inl (edgeID e))) = (F.cells (cell (N.src e))).val :=
  (labels_value F x _ _ (h.src e)).trans (h.owner _)

private theorem dstKey (h : Represents N cell aux siteID edgeID portID F x) (e : N.Edge) :
    (data F x).loc (.inl (.inr (edgeID e))) = (F.cells (cell (N.dst e))).val :=
  (labels_value F x _ _ (h.dst e)).trans (h.owner _)

private theorem portKey (h : Represents N cell aux siteID edgeID portID F x) (p : P) :
    (data F x).loc (.inr (portID p)) = (F.cells (cell (N.attach p))).val :=
  (labels_value F x _ _ (h.attach p)).trans (h.owner _)

variable (c : Fin C)

/-- The three kinds of live local word, ordered by their region in the bank. -/
abbrev Local := (N.InsideEdge cell c ⊕ {v : N.Site // cell v = c}) ⊕ Supplied N cell c

/-- The physical bit width of a local row. -/
def localWidth : Local N cell c → ℕ :=
  Sum.elim (Sum.elim (fun e => N.width e.val) (fun v => aux v.val)) (suppliedWidth N cell c)

/-- Every local row occurs once in the static sparse address circuit. -/
noncomputable def localRow : Local N cell c ↪ Row s m n C :=
  (((((Embedding.subtype _).trans edgeID).trans Embedding.inl).sumMap
    (((Embedding.subtype _).trans siteID).trans Embedding.inl)).sumMap
    (((endRow N cell c edgeID).sumMap ((Embedding.subtype _).trans portID)).trans Embedding.inl))

omit [Fintype σ] in
private theorem code_ne {u v : Fin C} (hn : u ≠ v) : (F.cells u).val ≠ (F.cells v).val :=
  fun h => hn (F.cells.injective (Fin.ext h))

private theorem sourceRow (e : Boundary N cell c) (hs : cell (N.src e.val.val) = c) :
    localRow N cell siteID edgeID portID c (.inr (.inl e)) = .inr (.inl (.inl (.inl (edgeID e.val.val)))) := by
  simp [localRow,endRow,hs]

private theorem destRow (e : Boundary N cell c) (hs : cell (N.src e.val.val) ≠ c) :
    localRow N cell siteID edgeID portID c (.inr (.inl e)) = .inr (.inl (.inl (.inr (edgeID e.val.val)))) := by
  simp [localRow,endRow,hs]

private theorem row_key_width (h : Represents N cell aux siteID edgeID portID F x) (u : Local N cell c) :
    (data F x).address (fun v => (F.cells v).val) (localRow N cell siteID edgeID portID c u) = (F.cells c).val ∧
    (data F x).weight (localRow N cell siteID edgeID portID c u) = localWidth N cell aux c u := by
  rcases u with (e|v) | (e|p)
  · change (data F x).loc (.inl (.inl (edgeID e.val))) = _ ∧
      (if (data F x).loc (.inl (.inl (edgeID e.val))) = (data F x).loc (.inl (.inr (edgeID e.val)))
        then (data F x).edge (edgeID e.val) else 0) = _
    rw [srcKey N cell aux siteID edgeID portID F h, dstKey N cell aux siteID edgeID portID F h,
      e.property.1,e.property.2,ite_eq_left rfl]
    exact ⟨rfl,h.edge _⟩
  · exact ⟨(h.owner _).trans (congrArg (fun t => (F.cells t).val) v.property),h.stage _⟩
  · rcases e.property with hs | hd
    · rw [sourceRow N cell siteID edgeID portID c e hs]
      simp only [Data.address,Data.weight,srcKey N cell aux siteID edgeID portID F h,
        dstKey N cell aux siteID edgeID portID F h,code_ne F e.val.property,ite_false]
      exact ⟨congrArg (fun t => (F.cells t).val) hs,h.edge _⟩
    · have hs : cell (N.src e.val.val) ≠ c := fun eqn => e.val.property (eqn.trans hd.symm)
      rw [destRow N cell siteID edgeID portID c e hs]
      simp only [Data.address,Data.weight,srcKey N cell aux siteID edgeID portID F h,
        dstKey N cell aux siteID edgeID portID F h,code_ne F e.val.property,ite_false]
      exact ⟨congrArg (fun t => (F.cells t).val) hd,h.edge _⟩
  · exact ⟨(portKey N cell aux siteID edgeID portID F h _).trans (congrArg (fun t => (F.cells t).val) p.property), h.port _⟩

private theorem covered (h : Represents N cell aux siteID edgeID portID F x) (t : Row s m n C)
    (ht : (data F x).weight t ≠ 0) : ∃ c, t ∈ Set.range (localRow N cell siteID edgeID portID c) := by
  rcases t with ((i|v)|(u|v)) | (((i|i)|p)|v)
  all_goals try (exact (ht rfl).elim)
  · have hr : i ∈ Set.range edgeID := by
      by_contra hn
      exact ht (by simp [Data.weight,show (data F x).edge i = 0 from h.edgeHole i hn])
    obtain ⟨e,rfl⟩ := hr
    by_cases eqn : cell (N.src e) = cell (N.dst e)
    · exact ⟨cell (N.src e),.inl (.inl ⟨e,rfl,eqn.symm⟩),rfl⟩
    · have hn := code_ne F eqn
      exact (ht (by simp [Data.weight,srcKey N cell aux siteID edgeID portID F h,
        dstKey N cell aux siteID edgeID portID F h,hn])).elim
  · have hr : u ∈ Set.range siteID := by
      by_contra hn
      exact ht (h.stageHole u hn)
    obtain ⟨v,rfl⟩ := hr
    exact ⟨cell v,.inl (.inr ⟨v,rfl⟩),rfl⟩
  · have hr : i ∈ Set.range edgeID := by
      by_contra hn
      exact ht (by simp [Data.weight,show (data F x).edge i = 0 from h.edgeHole i hn])
    obtain ⟨e,rfl⟩ := hr
    by_cases eqn : cell (N.src e) = cell (N.dst e)
    · exact (ht (by simp [Data.weight,srcKey N cell aux siteID edgeID portID F h,
        dstKey N cell aux siteID edgeID portID F h,eqn])).elim
    · refine ⟨cell (N.src e),.inr (.inl ⟨⟨e,eqn⟩,.inl rfl⟩),?_⟩
      simp [localRow,endRow]
  · have hr : i ∈ Set.range edgeID := by
      by_contra hn
      exact ht (by simp [Data.weight,show (data F x).edge i = 0 from h.edgeHole i hn])
    obtain ⟨e,rfl⟩ := hr
    by_cases eqn : cell (N.src e) = cell (N.dst e)
    · exact (ht (by simp [Data.weight,srcKey N cell aux siteID edgeID portID F h,
        dstKey N cell aux siteID edgeID portID F h,eqn])).elim
    · refine ⟨cell (N.dst e),.inr (.inl ⟨⟨e,eqn⟩,.inr rfl⟩),?_⟩
      simp [localRow,endRow,eqn]
  · have hr : p ∈ Set.range portID := by
      by_contra hn
      exact ht (h.portHole p hn)
    obtain ⟨p,rfl⟩ := hr
    exact ⟨cell (N.attach p),.inr (.inr ⟨p,rfl⟩),rfl⟩

variable [Fintype P]

/-- Reindex the circuit's positive-width rows in one cell by the actual network words there. -/
theorem physical_sum (h : Represents N cell aux siteID edgeID portID F x) (pick : Row s m n C → Prop)
    [DecidablePred pick] :
    (∑ r : Row s m n C, if (data F x).address (fun v => (F.cells v).val) r = (F.cells c).val ∧ pick r
      then (data F x).weight r else 0) =
    ∑ u : Local N cell c, if pick (localRow N cell siteID edgeID portID c u) then localWidth N cell aux c u else 0 := by
  symm
  let row := localRow N cell siteID edgeID portID c
  apply Fintype.sum_of_injective row row.injective
  · intro t hnot
    by_cases hz : (data F x).weight t = 0
    · simp [hz]
    obtain ⟨c',u,rfl⟩ := covered N cell aux siteID edgeID portID F h t hz
    have hne : c' ≠ c := fun he => by subst c'; exact hnot ⟨u,rfl⟩
    have hk := (row_key_width N cell aux siteID edgeID portID F c' h u).1
    simp [hk, code_ne F hne]
  · intro u
    obtain ⟨hk,hw⟩ := row_key_width N cell aux siteID edgeID portID F c h u
    simp [row,hk,hw]

/-- Total bit count in the compact cell stack, before any padding. -/
theorem sum_width : (∑ u : Local N cell c, localWidth N cell aux c u) =
    guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c := by
  simp only [guessedSize,siteSize,suppliedSize,Fintype.sum_sum_type,localWidth,Sum.elim_inl,Sum.elim_inr]
  congr 3 <;> exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- The actual scan computes the prefix of the compact physical bits in this cell.
Only the capacity of the actual live cell banks has to fit the machine word. -/
theorem physical_prefix (h : Represents N cell aux siteID edgeID portID F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)
    (r : Row s m n C) (hr : (data F x).address (fun v => (F.cells v).val) r = (F.cells c).val) :
    value (fun j => (frame F).eval x (r,j)) =
      ∑ u : Local N cell c, if order s m n C (localRow N cell siteID edgeID portID c u) < order s m n C r
        then localWidth N cell aux c u else 0 := by
  have hf (t : ℕ) : (∑ r : Row s m n C, if (data F x).address (fun v => (F.cells v).val) r = t
      then (data F x).weight r else 0) < 2^w := by
    by_cases hn : ∃ c, (F.cells c).val = t
    · obtain ⟨v,rfl⟩ := hn
      have heq := physical_sum N cell aux siteID edgeID portID F v h (fun _ => True)
      simp only [and_true,ite_true,sum_width] at heq
      rw [heq]
      exact fit v
    · have zero (r : Row s m n C) :
          (if (data F x).address (fun v => (F.cells v).val) r = t then (data F x).weight r else 0) = 0 := by
        by_cases hz : (data F x).weight r = 0
        · simp [hz]
        obtain ⟨v,u,rfl⟩ := covered N cell aux siteID edgeID portID F h r hz
        simp [(row_key_width N cell aux siteID edgeID portID F v h u).1,show (F.cells v).val ≠ t from fun hh => hn ⟨v,hh⟩]
      simp [zero]
  rw [frame_value F x hf,hr]
  exact physical_sum N cell aux siteID edgeID portID F c h (fun t => order s m n C t < order s m n C r)

end Packing.CellAddressPhysical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCellAddressCost

/-! # Gate bounds for batched physical cell address allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressCircuit

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0098 (raw wt key loc same source)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0056 (eqWord_size)

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Gate count for the site-ID lookup in the cell-placement directory. -/
def labelBound (s m n d k : ℕ) :=
  let h := Nat.clog 2 (s+((m+m)+n))
  2^h * ((d+1+k) + ((k+h)+1+d) +
    h^2*(24*((k+h)+1+d)+1) + k*(60*d+16*k+33) + h^2*(24*(k+h)+1))

/-- Including the final address sort, scan, and permutation restoring row order. -/
def gateBound (s m n C d k w : ℕ) :=
  let b := Nat.clog 2 (count s m n C)
  labelBound s m n d k + 1 + 2^b * ((k+w)*(30*k+8) + ((w+b)+1+k) +
    b^2*(24*((w+b)+1+k)+1) + w*(60*k+40*w+63) + b^2*(24*(w+b)+1))

/-- Site lookup is linear in padded row count times a polynomial in the address widths. -/
theorem labels_size : (labels F).size ≤ labelBound s m n d k := by
  have h := queries_size (layout (Fin s) (End m n)) (fun u => fixed (F.sites u))
    (fun u j => .input (F.owner u j)) (fun e j => .input (F.ptr e j)) 1 (by decide)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [labels,PackedLookup.lookup,labelBound,End,Fintype.card_sum,Fintype.card_fin,Nat.mul_one] using h

/-- The compiled circuit computes all offsets together within its linear-times-polylog budget. -/
theorem frame_size : (frame F).size ≤ gateBound s m n C d k w := by
  let b := Nat.clog 2 (count s m n C)
  have ke (r : Row s m n C) (j : Fin k) : (key F r j).size ≤ 1 := by
    rcases r with ((e|c)|(v|c))|(e|c) <;> exact le_rfl
  have se (e : Fin m) : (same (σ := σ) (n := n) (k := k) e).size ≤ 30*k+3 :=
    eqWord_size _ _ (fun _ => le_rfl) (fun _ => le_rfl)
  have we (r : Row s m n C) (j : Fin w) : (wt F r j).size ≤ 30*k+8 := by
    rcases r with ((e|c)|(v|c))|(((e|e)|p)|c) <;> simp only [wt,StatementCircuit.Expr.size]
    all_goals first | omega | exact (by have := se e; omega)
  have raw_size (ij : Stable.Input b k w) : (raw F ij).size ≤ 30*k+8 := by
    unfold raw
    split
    · rcases ij with ⟨u,j|j⟩
      · exact (ke _ j).trans (by omega)
      · exact we _ j
    · change 1 ≤ 30*k+8
      omega
  have h := Frame.step_size_le (labels F).withInput (raw F) _ raw_size
  simp only [Stable.Input,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Frame.withInput_size] at h
  change (source F).size ≤ (labels F).size + 2^b*(k+w)*(30*k+8) at h
  rw [frame,Frame.select_size,Frame.subst_size]
  exact (Nat.add_le_add (h.trans (Nat.add_le_add_right (labels_size F) _)) (Stable.frame_size b k w)).trans
    (by dsimp only [gateBound,b]; ring_nf; rfl)

end Packing.CellAddressCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeGroupChargeBounds

/-! # Total and per-group communication costs of the physical schedule

The two groups incident to a shared list each pay its full length. The incoming
data use the balanced-label counts. The original padded wires can contribute
to at most two groups.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Finset VPVNP VPVNP.MotifBase

variable {n d blocks K h : ℕ}

private theorem sum_sorted (v : Sym2 (Fin d) → ℕ) :
    (∑ s : Fin d, ∑ t : Fin d, if s ≤ t then v (Sym2.mk s t) else 0) = ∑ r, v r := by
  let sorted := fun p : Fin d × Fin d => p.1 ≤ p.2
  let value := fun p : Fin d × Fin d => v (Sym2.mk p.1 p.2)
  rw [← Fintype.sum_prod_type (fun p : Fin d × Fin d => if sorted p then value p else 0)]
  rw [← sum_filter, sum_subtype (p := sorted) (univ.filter sorted) (fun _ => by simp) value]
  exact Fintype.sum_equiv Sym2.sortEquiv.symm _ v fun _ => rfl

/-- Each reserved shared list is charged to its two distinct endpoint groups. -/
theorem sum_incidentWidth (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (hp : passesLengths b s select D) :
    (∑ u, incidentWidth blocks K h D u) =
      2*(cutWidth b s select (chosen b s select) +
        Fintype.card (Packet n d blocks)*MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h) := by
  let v (r : Sym2 (Fin d)) := D.2 r D.1 + rowSelectorBits n d blocks K h D.1 r
  let part (u t : Fin d) := if u ≤ t then v (Sym2.mk u t) else 0
  have split (u t : Fin d) : (if u = t then 0 else v (Sym2.mk u t)) = part u t + part t u := by
    rcases lt_trichotomy u t with hlt | rfl | hgt
    · simp [part,hlt.le,hlt.not_ge,hlt.ne]
    · have diag : (Sym2.mk u u).IsDiag := Sym2.mk_isDiag_iff.mpr rfl
      have hv : v (Sym2.mk u u) = 0 := by
        dsimp only [v]
        rw [hp.1,diagonal_row_width b s select D.1 _ diag,
          diagonal_row_selectors n d blocks K h D.1 _ diag,Nat.zero_add]
      simp [part,hv]
    · simp [part,hgt.le,hgt.not_ge,hgt.ne',show Sym2.mk t u = Sym2.mk u t from Sym2.eq_swap]
  have eq : (∑ u, ∑ t, part u t) = ∑ r, v r := sum_sorted v
  change (∑ u : Fin d, ∑ t, if u = t then 0 else v (Sym2.mk u t)) = _
  simp_rw [split, sum_add_distrib]
  rw [sum_comm (f := fun u t => part t u),eq,← two_mul]
  exact congrArg (2*·) (reserved_sum b s select D hp)

private theorem row_fiber_le {T : Type*} [Fintype T] (s : Fin d)
    (row : T → Sym2 (Fin d)) (w : T → ℕ) :
    (∑ t, ∑ a, if row a = Sym2.mk s t then w a else 0) ≤
      ∑ a, if s ∈ row a then w a else 0 := by
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  by_cases found : ∃ t, row a = Sym2.mk s t
  · obtain ⟨u,hu⟩ := found
    have eq (t : Fin d) : Sym2.mk s u = Sym2.mk s t ↔ u = t :=
      (Sym2.mkEmbedding s).injective.eq_iff
    simp [hu,eq]
  · have miss (t : Fin d) : row a ≠ Sym2.mk s t := fun h => found ⟨t,h⟩
    simp [miss]

/-- The fixed packet format bounds the incident lists of each group by its raw
load times the largest local expansion factor. Singletons require one bit. -/
theorem incidentWidth_le_raw (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (pass : passesLengths b s select D) (u : Fin d)
    (M : ℕ) (hM : 1 ≤ M)
    (packet : h*s + MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h ≤ M*(2^n*(h*b))) :
    incidentWidth blocks K h D u ≤ M * groupRaw (blocks*(h*b)) D.1 u := by
  let sel := MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h
  let pr := fun p : Packet n d blocks => itemRow D.1 (.inl p : Item n d blocks (h*b))
  let sr := fun z : SingleSlot n d blocks (h*b) => itemRow D.1 (.inr z)
  let pw := fun p : Packet n d blocks => crossCount b s select (.inl p) D.1 + sel
  let sw := fun z : SingleSlot n d blocks (h*b) => crossCount b s select (.inr z) D.1
  have row (r : Sym2 (Fin d)) : D.2 r D.1 + rowSelectorBits n d blocks K h D.1 r =
      (∑ p, if pr p = r then pw p else 0) + (∑ z, if sr z = r then sw z else 0) := by
    rw [pass.1,subtotals,Fintype.sum_sum_type,rowSelectorBits,add_right_comm]
    apply congrArg (· + ∑ z, if sr z = r then sw z else 0)
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    by_cases hrow : pr p = r
    · change (if pr p = r then _ else 0) + (if pr p = r then _ else 0) = _
      simp [hrow,pw,sel]
    · change (if pr p = r then _ else 0) + (if pr p = r then _ else 0) = _
      simp [hrow]
  have packetBound (p : Packet n d blocks) : pw p ≤ M*(2^n*(h*b)) := by
    have bound : crossCount b s select (.inl p) D.1 ≤ h*s := by
      rw [packet_crossCount]
      calc
        _ ≤ ∑ e, payload (onEdge s) (select p).2 e :=
          sum_le_sum fun _ _ => by split <;> omega
        _ = h*s := by unfold payload; rw [sum_comm]; simp [onEdge]
    exact (Nat.add_le_add_right bound sel).trans packet
  have singleBound (z : SingleSlot n d blocks (h*b)) : sw z ≤ M := (Bool.toNat_le _).trans hM
  calc
    incidentWidth blocks K h D u ≤ ∑ t, ((∑ p, if pr p = Sym2.mk u t then pw p else 0) +
        ∑ z, if sr z = Sym2.mk u t then sw z else 0) := by
      apply sum_le_sum
      intro t _
      by_cases hut : u = t
      · rw [ite_eq_left hut]; exact Nat.zero_le _
      · rw [ite_eq_right hut,row]
    _ ≤ (∑ p, if u ∈ pr p then pw p else 0) + (∑ z, if u ∈ sr z then sw z else 0) := by
      rw [sum_add_distrib]
      exact Nat.add_le_add (row_fiber_le u pr pw) (row_fiber_le u sr sw)
    _ ≤ M*((∑ p, if u ∈ pr p then 2^n*(h*b) else 0) + (∑ z, if u ∈ sr z then 1 else 0)) := by
      rw [Nat.mul_add,Finset.mul_sum,Finset.mul_sum]
      apply Nat.add_le_add
      · apply sum_le_sum
        intro p _
        by_cases hu : u ∈ pr p <;> simp [hu,packetBound]
      · apply sum_le_sum
        intro z _
        by_cases hu : u ∈ sr z <;> simp [hu,singleBound]
    _ = _ := congrArg (M*·) (item_raw_eq_groupRaw D.1 u)

variable {Cell A : Type*} [Fintype A]

/-- Each incoming datum is charged once, to its own receiving group. -/
theorem sum_incomingWidth (label : Cell → Label (n+1) d) (recv : A → Cell)
    (w : A → ℕ) (i : Fin (n+1)) : (∑ s, incomingWidth label recv w i s) = ∑ a, w a := by
  unfold incomingWidth
  rw [sum_comm]
  simp

/-- Balancing each complete label bounds all data in a symbol group by `4W/d`. -/
theorem incomingWidth_le [Fintype Cell] [DecidableEq Cell] (label : Cell → Label (n+1) d) (recv : A → Cell)
    (w : A → ℕ) (i : Fin (n+1)) (s : Fin d) (W : ℝ)
    (balanced : ∀ u, Balancing.load (Balancing.datum (fun b : Balancing.Bits w => recv b.1) u) label ≤
      4*W/(d^(n+1) : ℕ)) : (incomingWidth label recv w i s : ℝ) ≤ 4*W/d := by
  let labels := univ.filter fun u : Label (n+1) d => u i = s
  let bits := fun u : Label (n+1) d =>
    Balancing.load (Balancing.datum (fun b : Balancing.Bits w => recv b.1) u) label
  have bits_eq u : bits u = ∑ a, if label (recv a) = u then (w a : ℝ) else 0 :=
    datum_load_eq_widths label recv w u
  have eq : (incomingWidth label recv w i s : ℝ) = ∑ u ∈ labels, bits u := by
    simp only [bits_eq,incomingWidth,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    by_cases h : label (recv a) i = s <;> simp [labels,h]
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt s.isLt
  calc
    _ = ∑ u ∈ labels, bits u := eq
    _ ≤ ∑ _u ∈ labels, 4*W/(d^(n+1) : ℕ) := sum_le_sum fun u _ => balanced u
    _ = 4*W/d := by
      have card : labels.card = d^n := card_fixed_symbol i s
      simp only [sum_const,nsmul_eq_mul,card,Nat.cast_pow,pow_succ]
      field_simp
      push_cast
      ring

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedScanBudget

/-! # Charging the owned-row scanner to its physical packets and singleton bits

Every counter position costs its address preparation and branch overhead. The
callback is charged only at accepted positions. For packets the padded scan is
within a dimension-dependent factor of the physical row. For singletons the
outer scan has at most the squared label count of candidates and the inner bit
loop costs a constant per actual bit in the oriented row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

open Finset

variable {n d blocks : ℕ}

private theorem pairSquare (k : ℕ) : (k+2)*(k+2) ≤ 4*((k+2).choose 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change (k+2+1)*(k+2+1) ≤ 4*((k+2+1).choose 2)
    rw [Nat.choose_succ_succ' (k+2) 1, Nat.choose_one_right]
    nlinarith

/-- At most four padded trials per strict symbol choice are needed in each
free coordinate. The orientation and block fields are already exact. -/
theorem packetTrials_le_four_pow_card (i : Fin (n+1)) (pair : Symbols d) :
    packetTrials n d blocks ≤ 4^n * Fintype.card {p : Packet n d blocks // p.1.1 i = pair} := by
  have hd : 2 ≤ d := by
    have h := pair.property
    have hb := pair.val.2.isLt
    change pair.val.1.val < pair.val.2.val at h
    omega
  have hpair := pairSquare (d-2)
  rw [Nat.sub_add_cancel hd] at hpair
  rw [packetTrials, card_packets_row]
  calc
    _ ≤ (4*d.choose 2)^n * 2 * blocks :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hpair _))
    _ = _ := by rw [mul_pow]; ring

/-- Two independent tail labels range over at most the square of the full
product-label count. -/
theorem singlePairTrials_le_labels_sq (n d : ℕ) (hd : 0 < d) :
    singlePairTrials n d ≤ (d^(n+1))^2 := by
  have h : d^n ≤ d^(n+1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ hd
  simpa only [singlePairTrials, pow_two] using Nat.mul_le_mul h h

/-- Split the variable-cost sum in the native `rowLoop_run` allowance into
one charge per counter and the callback sum over exactly the emitted counters. -/
theorem rowLoop_sum_le (N prep : ℕ) (emit : ℕ → Bool) (cost : ℕ → ℕ)
    (valid : Fin N → Prop) [DecidablePred valid] (he : ∀ t : Fin N, emit t.val = true ↔ valid t) :
    (∑ t ∈ range N, (prep+3 + if emit t then cost t else 1)) ≤
      N*(prep+4) + ∑ t : {t : Fin N // valid t}, cost t.val.val := by
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ ∑ t : Fin N, (prep+4 + if valid t then cost t.val else 0) := by
      apply sum_le_sum
      intro t _
      by_cases h : valid t
      · simp only [(he t).mpr h, ite_true, h]
        omega
      · have hf : emit t.val = false := Bool.eq_false_iff.mpr ((he t).not.mpr h)
        simp [h,hf]
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, ← sum_subtype_eq_sum_filter]
      simp

/-- The complete packet row loop, including its final guard, pays for the
actual callback at each uniquely represented packet. -/
theorem packet_rowLoop_budget (i : Fin (n+1)) (pair : Symbols d) (prep : ℕ)
    (emit : ℕ → Bool) (cost : ℕ → ℕ)
    (he : ∀ t : Fin (packetTrials n d blocks), emit t.val = true ↔ packetTrialValid t) :
    (∑ t ∈ range (packetTrials n d blocks), (prep+3 + if emit t then cost t else 1)) + 1 ≤
      4^n * Fintype.card {p : Packet n d blocks // p.1.1 i = pair} * (prep+4) +
        (∑ p : {p : Packet n d blocks // p.1.1 i = pair}, cost ((packetRowEquiv i pair).symm p).val.val) + 1 := by
  apply Nat.add_le_add_right
  refine (rowLoop_sum_le _ prep emit cost packetTrialValid he).trans ?_
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_right _ (packetTrials_le_four_pow_card i pair)
  · exact ((packetRowEquiv i pair).symm.sum_comp (fun t => cost t.val.val)).symm.le

/-- The inner bit loops at accepted pairs contribute exactly one copy of the
per-bit allowance for each singleton slot in the oriented physical row. -/
theorem singleScan_bit_sum (blocks width perBit : ℕ) (i : Fin (n+1)) (a b : Fin d) :
    (∑ _t : {t : Fin (singlePairTrials n d) // singleTrialValid i a b t}, blocks*width*perBit) =
      Fintype.card {z : SingleSlot n d blocks width // z.1.val.1 i = a ∧ z.1.val.2 i = b} * perBit := by
  rw [← Fintype.card_congr (singleOrderedEquiv blocks width i a b), Fintype.card_prod, Fintype.card_fin]
  simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, Nat.mul_assoc]

/-- For a singleton pair the bit loop uses two initial/final ticks and at
most `callback+2` per bit. Failed pairs incur only the outer scan overhead.
The last tick is the final row guard. -/
theorem single_rowLoop_budget (blocks width prep callback : ℕ) (i : Fin (n+1)) (a b : Fin d)
    (emit : ℕ → Bool) (cost : ℕ → ℕ)
    (he : ∀ t : Fin (singlePairTrials n d), emit t.val = true ↔ singleTrialValid i a b t)
    (hc : ∀ t : Fin (singlePairTrials n d), singleTrialValid i a b t →
      cost t.val ≤ 2 + blocks*width*(callback+2)) :
    (∑ t ∈ range (singlePairTrials n d), (prep+3 + if emit t then cost t else 1)) + 1 ≤
      (d^(n+1))^2 * (prep+6) +
        Fintype.card {z : SingleSlot n d blocks width // z.1.val.1 i = a ∧ z.1.val.2 i = b} *
          (callback+2) + 1 := by
  let T := {t : Fin (singlePairTrials n d) // singleTrialValid i a b t}
  have hT : Fintype.card T ≤ singlePairTrials n d := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (singleTrialValid i a b)
  have charge : (∑ t : T, cost t.val.val) ≤
      singlePairTrials n d * 2 +
      Fintype.card {z : SingleSlot n d blocks width // z.1.val.1 i = a ∧ z.1.val.2 i = b} * (callback+2) := by
    calc
      _ ≤ ∑ _t : T, (2 + blocks*width*(callback+2)) := sum_le_sum fun t _ => hc _ t.property
      _ = _ + _ := sum_add_distrib
      _ ≤ _ := Nat.add_le_add (by simpa using Nat.mul_le_mul_right 2 hT)
        (singleScan_bit_sum blocks width (callback+2) i a b).le
  apply Nat.add_le_add_right
  refine (rowLoop_sum_le _ prep emit cost (singleTrialValid i a b) he).trans ?_
  calc
    _ ≤ singlePairTrials n d * (prep+4) + _ := Nat.add_le_add_left charge _
    _ = singlePairTrials n d * (prep+6) + _ := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _
      (singlePairTrials_le_labels_sq n d (Nat.zero_lt_of_lt a.isLt))) _

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellProfileWeaken

/-! # Moving the selector test under a fresh candidate-count loop -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Every bit address, including those compared to a zero bit, shifts uniformly
when a word test is nested under one fresh lexical counter. -/
theorem weaken_wordIs («as» : List NatExpr) (t : ℕ) :
    (wordIs «as» t).weaken = wordIs («as».map NatExpr.weaken) t := by
  induction «as» generalizing t with
  | nil => rfl
  | cons a «as» ih =>
    simp only [List.map_cons,wordIs,Term.equal,Term.weaken,ih]

/-- The prefix-candidate loop uses the same physical bit addresses with the
enclosing copy variable shifted outward by one. -/
theorem Profile.weaken_selectTerm (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) :
    (selectTerm off p w t i).weaken = selectTerm off p w t i.weaken := by
  unfold selectTerm
  rw [weaken_wordIs,List.map_map]
  rfl

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelISAEdge

/-!
# Native per-cable mean update in a label trial

The two outputs are the contributions before and after pinning the current cell,
in units of the common denominator `Z²`. Each cable has two distinct endpoints.
Register 5 is zero when the current cell is its source. Registers 3 and 4 hold
the source and destination bins. The other endpoint has been pinned precisely
when its index in register 6 is below the current index in register 1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Scaled cable mean before choosing the current label. -/
def edgeBefore (z c other otherLabel otherBin width : ℕ) : ℕ :=
  if other < c then if otherLabel = otherBin then width*z else 0 else width

/-- Pinning the current endpoint multiplies a matching contribution by the label count. -/
def edgeAfter (z v ownBin before : ℕ) : ℕ := if v = ownBin then before*z else 0

private def bins : Code :=
  .ifEq 5 11 (.seq (.copy 12 3) (.copy 13 4)) (.seq (.copy 12 4) (.copy 13 3))

private def before : Code :=
  .ifLt 6 1 (.ifEq 7 13 (.binary .mul 9 8 0) (.copy 9 11)) (.seq (.copy 9 8) .nop)

private def after : Code :=
  .ifEq 2 12 (.binary .mul 10 9 0) (.copy 10 11)

/-- Fixed table for one incident descriptor. Registers 9 and 10 receive the two
scaled means, register 11 holds zero, and registers 12 and 13 hold the oriented bins. -/
def edgeContrib : Code := .block [.constant 11 0, bins, before, after]

/-- No choice, sign change, or call occurs in the edge contribution. -/
theorem edgeContrib_deterministic : edgeContrib.deterministic = true := rfl

/-- All registers outside the two outputs and three scratch words are preserved. -/
theorem edgeContrib_keeps (k : Reg) (h : k.val < 9 ∨ 13 < k.val) :
    edgeContrib.keeps k = true := by
  have ne (d : Reg) (lo : 9 ≤ d.val) (hi : d.val ≤ 13) : k ≠ d := by
    rintro rfl
    omega
  simp [edgeContrib, Code.block, bins, before, after, Code.keeps, ne 9 (by decide) (by decide),
    ne 10 (by decide) (by decide), ne 11 (by decide) (by decide), ne 12 (by decide) (by decide),
    ne 13 (by decide) (by decide)]

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}

private theorem bins_run (s : Bank w) :
    ∃ t, Runs pub macros bins s m (List.replicate 3 (tick w)) t m ∧
      t 12 = (if s 5 = s 11 then s 3 else s 4) ∧
      t 13 = (if s 5 = s 11 then s 4 else s 3) ∧
      ∀ k, k ≠ 12 → k ≠ 13 → t k = s k := by
  have branch (i j : Reg) (hj : j ≠ 12) :
      ∃ t, Runs pub macros (.seq (.copy 12 i) (.copy 13 j)) s m [tick w, tick w] t m ∧
        t 12 = s i ∧ t 13 = s j ∧ ∀ k, k ≠ 12 → k ≠ 13 → t k = s k := by
    let s' := Function.update s 12 (s i)
    have a : Runs pub macros (.copy 12 i) s m [tick w] s' m := Runs.localStep m rfl rfl
    have b : Runs pub macros (.copy 13 j) s' m [tick w] (Function.update s' 13 (s' j)) m :=
      Runs.localStep m rfl rfl
    exact ⟨_, a.seq b, by simp (config := {decide := true}) [s'], by simp [s',hj],
      fun k h₁ h₂ => by simp [s',h₁,h₂]⟩
  by_cases h : s 5 = s 11
  · obtain ⟨t,run,h₁,h₂,rest⟩ := branch 3 4 (by decide)
    exact ⟨t, Runs.ifEq (by simpa [h] using run), by simpa [h] using h₁,
      by simpa [h] using h₂, rest⟩
  · obtain ⟨t,run,h₁,h₂,rest⟩ := branch 4 3 (by decide)
    exact ⟨t, Runs.ifEq (by simpa [h] using run), by simpa [h] using h₁,
      by simpa [h] using h₂, rest⟩

private theorem before_run (s : Bank w) :
    let b := if s 6 < s 1 then (if s 7 = s 13 then s 8 * s 0 else s 11) else s 8
    Runs pub macros before s m (List.replicate 3 (tick w)) (Function.update s 9 b) m := by
  dsimp only
  apply Runs.ifLt
  by_cases h : s 6 < s 1
  · simp only [h, ite_true]
    apply Runs.ifEq
    by_cases he : s 7 = s 13 <;> simp only [he, ite_true, ite_false] <;> exact Runs.localStep m rfl rfl
  · simp only [h, ite_false]
    have a : Runs pub macros (.copy 9 8) s m [tick w] (Function.update s 9 (s 8)) m :=
      Runs.localStep m rfl rfl
    have b : Runs pub macros .nop _ m [tick w] (Function.update s 9 (s 8)) m :=
      Runs.localStep m rfl rfl
    exact a.seq b

private theorem after_run (s : Bank w) :
    let b := if s 2 = s 12 then s 9 * s 0 else s 11
    Runs pub macros after s m (List.replicate 2 (tick w)) (Function.update s 10 b) m := by
  dsimp only
  apply Runs.ifEq
  by_cases h : s 2 = s 12 <;> simp only [h, ite_true, ite_false] <;> exact Runs.localStep m rfl rfl

/-- Execute the oriented edge calculation on actual words. The scale bound ensures
that both multiplications agree with natural arithmetic. Every path takes nine
ordinary plus ticks and leaves shared memory untouched. -/
theorem edgeContrib_run (s : Bank w) (hz : 0 < (s 0).val)
    (fit : (s 8).val * (s 0).val^2 < 2^w) :
    let own := if (s 5).val = 0 then (s 3).val else (s 4).val
    let other := if (s 5).val = 0 then (s 4).val else (s 3).val
    let b := edgeBefore (s 0).val (s 1).val (s 6).val (s 7).val other (s 8).val
    ∃ t, Runs pub macros edgeContrib s m (List.replicate 9 (tick w)) t m ∧
      (t 9).val = b ∧ (t 10).val = edgeAfter (s 0).val (s 2).val own b ∧
      ∀ k : Reg, k.val < 9 ∨ 13 < k.val → t k = s k := by
  let s₀ := Function.update s 11 (0 : Word w)
  have r₀ : Runs pub macros (.constant 11 0) s m [tick w] s₀ m := Runs.localStep m rfl rfl
  obtain ⟨s₁,r₁,h₁₂,h₁₃,hrest⟩ := bins_run (pub := pub) (macros := macros) (m := m) s₀
  let b := if s₁ 6 < s₁ 1 then (if s₁ 7 = s₁ 13 then s₁ 8 * s₁ 0 else s₁ 11) else s₁ 8
  let s₂ := Function.update s₁ 9 b
  let a := if s₂ 2 = s₂ 12 then s₂ 9 * s₂ 0 else s₂ 11
  let s₃ := Function.update s₂ 10 a
  have run : Runs pub macros edgeContrib s m (List.replicate 9 (tick w)) s₃ m :=
    r₀.seq (r₁.seq ((before_run s₁).seq (after_run s₂)))
  have hr (k : Reg) (hk : k.val < 11) : s₁ k = s k := by
    have h₁ : k ≠ 11 := by rintro rfl; norm_num at hk
    have h₂ : k ≠ 12 := by rintro rfl; norm_num at hk
    have h₃ : k ≠ 13 := by rintro rfl; norm_num at hk
    simpa [s₀, h₁] using hrest k h₂ h₃
  have hzero : s₁ 11 = 0 := by simpa [s₀] using hrest 11 (by decide) (by decide)
  simp (config := {decide := true}) [s₀] at h₁₂ h₁₃
  have hmul : (s 8).val * (s 0).val < 2^w := by
    rw [pow_two, ← Nat.mul_assoc] at fit
    exact (Nat.le_mul_of_pos_right _ hz).trans_lt fit
  let own := if (s 5).val = 0 then (s 3).val else (s 4).val
  let other := if (s 5).val = 0 then (s 4).val else (s 3).val
  have orient : s 5 = 0 ↔ (s 5).val = 0 := Fin.ext_iff
  have hown : (s₁ 12).val = own := by simp only [h₁₂,apply_ite Fin.val, orient,own]
  have hother : (s₁ 13).val = other := by simp only [h₁₃,apply_ite Fin.val, orient,other]
  have hb : b.val = edgeBefore (s 0).val (s 1).val (s 6).val (s 7).val other (s 8).val := by
    simp only [b,hr 6 (by decide),hr 1 (by decide),hr 7 (by decide),hr 8 (by decide),
      hr 0 (by decide),hzero,apply_ite Fin.val,Fin.lt_def,Fin.ext_iff,Fin.val_mul,
      Nat.mod_eq_of_lt hmul,hother,edgeBefore,Fin.val_zero]
  have hb_le : b.val ≤ (s 8).val * (s 0).val := by
    rw [hb,edgeBefore]; split
    · split <;> omega
    · exact Nat.le_mul_of_pos_right _ hz
  have ha_fit : b.val * (s 0).val < 2^w := by
    rw [pow_two, ← Nat.mul_assoc] at fit
    exact (Nat.mul_le_mul_right _ hb_le).trans_lt fit
  rw [hb] at ha_fit
  refine ⟨s₃,run,?_,?_,fun k hk => run.keepsReg (edgeContrib_keeps k hk)⟩
  · change (s₃ 9).val = edgeBefore _ _ _ _ other _
    simpa (config := {decide := true}) [s₃,s₂] using hb
  · change (s₃ 10).val = edgeAfter _ _ own (edgeBefore _ _ _ _ other _)
    simp (disch := decide) only [s₃,s₂,a,Function.update_self,Function.update_of_ne,
      hr 2 (by decide),hr 0 (by decide),hzero,apply_ite Fin.val,Fin.ext_iff,Fin.val_mul,
      hown,Nat.mod_eq_of_lt ha_fit,hb,edgeAfter,Fin.val_zero]
end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelISASelect

/-! # Native least-minimizer scan of the label trials

The first candidate initializes the incumbent. Subsequent candidates replace it
only on strict score improvement, so ties are resolved by the public label order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private def saveBest : Code := .seq (.copy 17 2) (.copy 18 16)

private def compareBest : Code := .ifLt 16 18 saveBest .nop

private def selectBody (candidate : Code) : Code :=
  .seq candidate (.seq compareBest (.binary .add 2 2 20))

/-- Fixed label scan. Register 0 holds the positive alphabet size, 20 holds one,
and 23 holds zero. A candidate fragment receives its label in 2 and returns its
score in 16. The final least minimizing label and score are left in 17 and 18. -/
def select (candidate : Code) : Code :=
  .block [.copy 2 23, candidate, saveBest, .copy 2 20, .whileLt 2 0 (selectBody candidate)]

/-- The selection instructions introduce writes only to the label cursor and
the two incumbent registers. -/
theorem select_keeps {candidate : Code} {r : Reg} (h : candidate.keeps r = true)
    (h₂ : r ≠ 2) (h₁₇ : r ≠ 17) (h₁₈ : r ≠ 18) : (select candidate).keeps r = true := by
  simp [select,Code.block,selectBody,compareBest,saveBest,Code.keeps,h,h₂,h₁₇,h₁₈]

/-- Selection introduces no nondeterminism. -/
theorem select_deterministic {candidate : Code} (h : candidate.deterministic = true) :
    (select candidate).deterministic = true := by
  simp [select,Code.block,selectBody,compareBest,saveBest,Code.deterministic,h]

variable {w z : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}
  {candidate : Code} {cost : ℕ} {f : Fin (z+1) → ℕ} {Ready : Bank w → Prop}

/-- The candidate fragment's required register and cost interface. Persistent
input registers, the label cursor, and the two incumbents survive each trial. -/
structure SelectionTrial (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (candidate : Code) (cost : ℕ) (f : Fin (z+1) → ℕ)
    (Ready : Bank w → Prop) : Prop where
  /-- The alphabet size and the constants used by the scan are present. -/
  values : ∀ s, Ready s → (s 0).val = z+1 ∧ (s 20).val = 1 ∧ (s 23).val = 0
  /-- Cursor and incumbent assignments preserve the candidate input invariant. -/
  write : ∀ s, Ready s → ∀ r : Reg, r = 2 ∨ r = 17 ∨ r = 18 →
    ∀ v, Ready (Function.update s r v)
  /-- Candidate evaluation preserves the registers owned by the minimizer. -/
  keeps : ∀ r : Reg, r = 2 ∨ r = 17 ∨ r = 18 → candidate.keeps r = true
  /-- A fitted trial returns the actual natural score in register 16. -/
  run : ∀ (i : Fin (z+1)) s, Ready s → (s 2).val = i.val →
    ∃ es t, Runs pub macros candidate s m es t m ∧ traceCost es ≤ cost ∧ Ready t ∧ (t 16).val = f i

private def Best (f : Fin (z+1) → ℕ) (k : ℕ) (b : Fin (z+1)) : Prop :=
  b.val < k ∧ ∀ j : Fin (z+1), j.val < k → f b ≤ f j ∧ (f j ≤ f b → b ≤ j)

private theorem best_next {i b : Fin (z+1)} (h : Best f i.val b) :
    Best f (i.val+1) (if f i < f b then i else b) := by
  obtain ⟨hb,hmin⟩ := h
  by_cases hlt : f i < f b
  · simp only [hlt,ite_true,Best]
    refine ⟨by omega,fun j hj => ?_⟩
    by_cases he : j = i
    · subst j; exact ⟨le_rfl,fun _ => le_rfl⟩
    · have hne : j.val ≠ i.val := fun e => he (Fin.ext e)
      have h' := (hmin j (by omega)).1
      exact ⟨by omega,fun hj' => by omega⟩
  · simp only [hlt,ite_false,Best]
    refine ⟨by omega,fun j hj => ?_⟩
    by_cases he : j = i
    · subst j; exact ⟨by omega,fun _ => Fin.le_def.mpr (by omega)⟩
    · have hne : j.val ≠ i.val := fun e => he (Fin.ext e)
      exact hmin j (by omega)

private def saved (s : Bank w) : Bank w :=
  Function.update (Function.update s 17 (s 2)) 18 (s 16)

private theorem save_run (s : Bank w) :
    Runs pub macros saveBest s m [tick w,tick w] (saved s) m := by
  let u := Function.update s 17 (s 2)
  have a : Runs pub macros (.copy 17 2) s m [tick w] u m := Runs.localStep m rfl rfl
  have b : Runs pub macros (.copy 18 16) u m [tick w] (Function.update u 18 (u 16)) m :=
    Runs.localStep m rfl rfl
  simpa (config := {decide := true}) [u,saved,saveBest] using a.seq b

private theorem saved_ready (ctx : SelectionTrial pub macros m candidate cost f Ready)
    {s : Bank w} (hr : Ready s) : Ready (saved s) :=
  ctx.write _ (ctx.write _ hr 17 (by simp) _) 18 (by simp) _

private theorem compare_run (ctx : SelectionTrial pub macros m candidate cost f Ready)
    (s : Bank w) (hr : Ready s) {b i : Fin (z+1)}
    (hb : (s 17).val = b.val) (hs : (s 18).val = f b)
    (hi : (s 2).val = i.val) (hf : (s 16).val = f i) :
    let b' := if f i < f b then i else b
    ∃ es t, Runs pub macros compareBest s m es t m ∧ traceCost es ≤ 3 ∧ Ready t ∧
      (t 17).val = b'.val ∧ (t 18).val = f b' ∧ t 2 = s 2 := by
  dsimp only
  by_cases h : f i < f b
  · have guard : s 16 < s 18 := Fin.lt_def.mpr (by simpa [hf,hs] using h)
    simp only [h,ite_true]
    refine ⟨_,saved s,Runs.ifLt (by simpa [guard] using save_run s),by rfl, saved_ready ctx hr,?_,?_,?_⟩
    all_goals simp (config := {decide := true}) [saved,hi,hf]
  · have guard : ¬ s 16 < s 18 := fun he => h (by simpa [hf,hs] using Fin.lt_def.mp he)
    have no : Runs pub macros .nop s m [tick w] s m := Runs.localStep m rfl rfl
    simp only [h,ite_false]
    exact ⟨_,s,Runs.ifLt (by simpa [guard] using no), by change 2 ≤ 3; decide, hr,hb,hs,rfl⟩

private theorem select_loop (ctx : SelectionTrial pub macros m candidate cost f Ready)
    (s : Bank w) (hr : Ready s) (hle : (s 2).val ≤ z+1) (b : Fin (z+1))
    (hb : (s 17).val = b.val) (hs : (s 18).val = f b) (best : Best f (s 2).val b) :
    ∃ es t, Runs pub macros (.whileLt 2 0 (selectBody candidate)) s m es t m ∧
      traceCost es ≤ (z+1-(s 2).val)*(cost+5)+1 ∧ Ready t ∧
      (t 17).val = (Cube.firstMinimum f).val ∧ (t 18).val = f (Cube.firstMinimum f) := by
  by_cases hlt : (s 2).val < z+1
  · let i : Fin (z+1) := ⟨_,hlt⟩
    have guard : s 2 < s 0 := Fin.lt_def.mpr ((ctx.values s hr).1.symm ▸ hlt)
    obtain ⟨es,u,ru,eu,hu,fu⟩ := ctx.run i s hr rfl
    have keep (r : Reg) (h : r = 2 ∨ r = 17 ∨ r = 18) : u r = s r :=
      ru.keepsReg (ctx.keeps r h)
    have hu₂ : (u 2).val = i.val := congrArg Fin.val (keep 2 (by simp))
    obtain ⟨fs,v,rv,ev,hv,bv,sv,hv₂⟩ := compare_run ctx u hu
      ((congrArg Fin.val (keep 17 (by simp))).trans hb)
      ((congrArg Fin.val (keep 18 (by simp))).trans hs) hu₂ fu
    let t := Function.update v 2 (v 2 + v 20)
    have rt : Runs pub macros (.binary .add 2 2 20) v m [tick w] t m := Runs.localStep m rfl rfl
    have ht : Ready t := ctx.write _ hv 2 (by simp) _
    have hfit : z+1 < 2^w := (ctx.values v hv).1 ▸ (v 0).isLt
    have hvval := (congrArg Fin.val hv₂).trans hu₂
    have ht₂ : (t 2).val = i.val+1 := by
      simp only [t,Function.update_self,Fin.val_add,(ctx.values v hv).2.1,hvval]
      exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
    let b' := if f i < f b then i else b
    have ht₁₇ : (t 17).val = b'.val := by simpa (config := {decide := true}) [t,b'] using bv
    have ht₁₈ : (t 18).val = f b' := by simpa (config := {decide := true}) [t,b'] using sv
    obtain ⟨rest,out,rr,er,ho,bo,so⟩ := select_loop ctx t ht (by rw [ht₂]; exact i.isLt) b'
      ht₁₇ ht₁₈ (ht₂.symm ▸ best_next (i := i) best)
    refine ⟨_,out,Runs.whileStep guard (ru.seq (rv.seq rt)) rr,?_,ho,bo,so⟩
    change 1 + traceCost ((es ++ (fs ++ [tick w])) ++ rest) ≤ _
    simp only [traceCost,VPVNP.RAMBuckets.cost_append]
    have hdec : z+1-(s 2).val = (z+1-(t 2).val)+1 := by dsimp [i] at ht₂; omega
    rw [hdec,Nat.add_mul,one_mul]
    change 1+(traceCost es + (traceCost fs + 1) + traceCost rest) ≤ _
    omega
  · have he : (s 2).val = z+1 := by omega
    have guard : ¬ s 2 < s 0 := fun h => hlt ((ctx.values s hr).1 ▸ Fin.lt_def.mp h)
    have hfirst : Cube.firstMinimum f = b := (Cube.firstMinimum_eq_iff f b).mpr
      ⟨fun j => (best.2 j (he.symm ▸ j.isLt)).1,fun j => (best.2 j (he.symm ▸ j.isLt)).2⟩
    exact ⟨_,s,Runs.whileDone guard,by change 1 ≤ _; omega, hr,hfirst.symm ▸ hb,hfirst.symm ▸ hs⟩
termination_by z+1-(s 2).val
decreasing_by
  change z+1-(t 2).val < z+1-(s 2).val
  dsimp only [i] at ht₂
  rw [ht₂]
  omega

/-- A genuine native traversal of all candidates returns the mathematical least
minimizer, using one call to the scoring fragment per label. -/
theorem select_run (ctx : SelectionTrial pub macros m candidate cost f Ready)
    (s : Bank w) (hr : Ready s) :
    ∃ es t, Runs pub macros (select candidate) s m es t m ∧
      traceCost es ≤ (z+1)*(cost+5)+4 ∧ Ready t ∧
      (t 17).val = (Cube.firstMinimum f).val ∧ (t 18).val = f (Cube.firstMinimum f) := by
  let u := Function.update s 2 (s 23)
  have ru : Runs pub macros (.copy 2 23) s m [tick w] u m := Runs.localStep m rfl rfl
  have hu := ctx.write s hr 2 (by simp) (s 23)
  have hu₂ : (u 2).val = (0 : Fin (z+1)).val := by simpa [u] using (ctx.values s hr).2.2
  obtain ⟨es,v,rv,ev,hv,hf⟩ := ctx.run 0 u hu hu₂
  have hv₂ : (v 2).val = (0 : Fin (z+1)).val := (congrArg Fin.val (rv.keepsReg (ctx.keeps 2 (by simp)))).trans hu₂
  let a := saved v
  have ra := save_run (pub := pub) (macros := macros) (m := m) v
  have ha : Ready a := saved_ready ctx hv
  let t := Function.update a 2 (a 20)
  have rt : Runs pub macros (.copy 2 20) a m [tick w] t m := Runs.localStep m rfl rfl
  have ht : Ready t := ctx.write a ha 2 (by simp) _
  have ht₂ : (t 2).val = 1 := by simpa [t] using (ctx.values a ha).2.1
  have best : Best f (t 2).val 0 := by
    rw [ht₂]
    refine ⟨by simp,fun j hj => ?_⟩
    have hj₀ : j = 0 := Fin.ext (by simpa using (show j.val = 0 by omega))
    subst j
    exact ⟨le_rfl,fun _ => le_rfl⟩
  obtain ⟨rest,out,ro,er,ho,bo,so⟩ := select_loop ctx t ht (by omega) 0
    (by simpa (config := {decide := true}) [t,a,saved] using hv₂)
    (by simpa (config := {decide := true}) [t,a,saved] using hf) best
  refine ⟨_,out,ru.seq (rv.seq (ra.seq (rt.seq ro))),?_,ho,bo,so⟩
  simp only [traceCost,VPVNP.RAMBuckets.cost_append]
  change 1 + (traceCost es + (2 + (1 + traceCost rest))) ≤ _
  rw [ht₂, Nat.add_sub_cancel] at er
  rw [Nat.add_mul,one_mul]
  omega

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelStages

/-! # Forward stages of the public sparse-label minimizer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube Cube.MeanChoice Finset

/-- The cells already visited by the native ascending loop. -/
def cellsBefore (n k : ℕ) : Finset (Fin n) := univ.filter fun c => c.val < k

/-- The numeric labels after the first `k` cells have been pinned. -/
def stage {n : ℕ} {I : Type*} [Fintype I] (rows : I → Traffic (Fin n)) (z : ℕ) : ℕ → Fin n → Fin (z+1)
  | 0 => fun _ => 0
  | k+1 => let x := stage rows z k
           if h : k < n then Function.update x ⟨k,h⟩ (firstMinimum (scoreNat rows (cellsBefore n k) x ⟨k,h⟩))
           else x

/-- Extending the assigned prefix inserts exactly its next cell. -/
theorem cellsBefore_succ {n k : ℕ} (h : k < n) : cellsBefore n (k+1) = insert ⟨k,h⟩ (cellsBefore n k) := by
  ext c
  simp [cellsBefore,Fin.ext_iff]; omega

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeMeanReindex

/-! # Reindexing live traffic into sparse public row slots

The cell names may be arbitrary public ordinals. Unoccupied rows and absorbed same-cell
cables contribute zero width. The integer scan still returns the same labels when zero-width
rows use dummy endpoint names, including actual crossing cables of width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Finset
open scoped BigOperators

variable {C D I K : Type*} [DecidableEq C] [DecidableEq D] [Fintype I] [Fintype K] {z : ℕ}

/-- Transport both endpoint names into the public numbering. -/
def Traffic.mapCells (e : C → D) : Traffic C → Traffic D
  | .cable a b w => .cable (e a) (e b) w
  | .delivery a w => .delivery (e a) w

/-- A zero-width descriptor may carry different dummy endpoint names. -/
def rowEquivalent (a b : Traffic C) : Prop := a = b ∨ a.width = 0 ∧ b.width = 0

/-- Indexed live rows and zero padding characterize the public input needed by the chooser. -/
structure RowPlacement (rows : I → Traffic C) (raw : K → Traffic D) (cells : C ≃ D) (slots : I ↪ K) : Prop where
  /-- The slot carries this row's width and named endpoints whenever its width is positive. -/
  live : ∀ i, rowEquivalent (raw (slots i)) ((rows i).mapCells cells)
  /-- Every other slot has zero width, regardless of its endpoint names. -/
  unused : ∀ k ∉ Set.range slots, (raw k).width = 0

private theorem update_map (cells : C ≃ D) (x : C → Fin (z+1)) (c : C) (u : Fin (z+1)) :
    (Function.update x c u) ∘ cells.symm = Function.update (x ∘ cells.symm) (cells c) u := by
  funext k
  obtain ⟨a,rfl⟩ := cells.surjective k
  by_cases h : a = c
  · subst a; simp
  · simp [Function.update_of_ne h,show cells a ≠ cells c from cells.injective.ne h]

private theorem factor_map (cells : C ≃ D) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    factor (s.map cells.toEmbedding) (x ∘ cells.symm) (cells c) v = factor s x c v := by
  simp [factor]

private theorem rowNat_map (cells : C ≃ D) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) (r : Traffic C) :
    rowNat (s.map cells.toEmbedding) (x ∘ cells.symm) j (r.mapCells cells) = rowNat s x j r := by
  rcases j with ⟨u,v⟩|u <;> cases r <;> simp [rowNat,Traffic.mapCells,factor_map]

private theorem rowNat_zero (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) {r : Traffic C} (h : r.width = 0) :
    rowNat s x j r = 0 := Nat.eq_zero_of_le_zero (by simpa [h] using rowNat_le s x j r)

private theorem sum_slots (slots : I ↪ K) (f : K → ℕ) (g : I → ℕ) (live : ∀ i, f (slots i) = g i)
    (unused : ∀ k ∉ Set.range slots, f k = 0) : ∑ k, f k = ∑ i, g i := by
  classical
  rw [← sum_subset (subset_univ (univ.map slots)) (fun k _ h => unused k (by
    rintro ⟨i,rfl⟩; exact h (mem_map.mpr ⟨i,mem_univ _,rfl⟩))),sum_map]
  exact sum_congr rfl fun i _ => live i

/-- Sparse row packing and public cell renaming preserve every scaled conditional mean. -/
theorem RowPlacement.cache_eq {rows : I → Traffic C} {raw : K → Traffic D} {cells : C ≃ D} {slots : I ↪ K}
    (p : RowPlacement rows raw cells slots) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) :
    cache raw (s.map cells.toEmbedding) (x ∘ cells.symm) j = cache rows s x j := by
  apply sum_slots slots
  · intro i
    rcases p.live i with same|⟨hraw,htyped⟩
    · rw [same,rowNat_map]
    · rw [rowNat_zero _ _ _ hraw,← rowNat_map cells s x j (rows i),rowNat_zero _ _ _ htyped]
  · intro k hk
    exact rowNat_zero _ _ _ (p.unused k hk)

private theorem RowPlacement.choose {rows : I → Traffic C} {raw : K → Traffic D} {cells : C ≃ D} {slots : I ↪ K}
    (p : RowPlacement rows raw cells slots) (s : Finset C) (x : C → Fin (z+1)) (c : C) :
    firstMinimum (scoreNat raw (s.map cells.toEmbedding) (x ∘ cells.symm) (cells c)) =
      firstMinimum (scoreNat rows s x c) := by
  obtain ⟨off,h⟩ := exists_offset rows s x c
  obtain ⟨off',h'⟩ := exists_offset raw (s.map cells.toEmbedding) (x ∘ cells.symm) (cells c)
  have eq (v : Fin (z+1)) : scoreNat raw (s.map cells.toEmbedding) (x ∘ cells.symm) (cells c) v + off' =
      scoreNat rows s x c v + off := by
    have next (j : Bins z) := p.cache_eq (insert c s) (Function.update x c v) j
    simp only [map_insert,Equiv.coe_toEmbedding,update_map] at next
    rw [h' v,h v]
    simp only [p.cache_eq,next]
  apply firstMinimum_of_compare
  intro u v
  have := eq u
  have := eq v
  omega

/-- Visiting the corresponding public cells in the same order produces identical
labels under the given renaming. -/
theorem RowPlacement.scan {rows : I → Traffic C} {raw : K → Traffic D} {cells : C ≃ D} {slots : I ↪ K}
    (p : RowPlacement rows raw cells slots) (cs : List C) (s : Finset C) (x : C → Fin (z+1)) :
    scanNat raw (cs.map cells) (s.map cells.toEmbedding) (x ∘ cells.symm) (cache raw (s.map cells.toEmbedding) (x ∘ cells.symm)) =
      (scanNat rows cs s x (cache rows s x)) ∘ cells.symm := by
  induction cs generalizing s x with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : c ∈ s
    · simpa only [List.map_cons,scanNat,mem_map_equiv,Equiv.symm_apply_apply,ite_eq_left hc] using ih s x
    · have sel := p.choose s x c
      unfold scoreNat at sel
      simp only [List.map_cons,scanNat,mem_map_equiv,Equiv.symm_apply_apply,ite_eq_right hc,sel,commit_cache]
      simpa only [map_insert,Equiv.coe_toEmbedding,update_map] using
        ih (insert c s) (Function.update x c (firstMinimum (candidate rows s x c (cache rows s x))))

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI

end
