module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0050
public import OAI.Computability.BorderVNP.PlaneProof.S0058
public import OAI.Computability.BorderVNP.PlaneProof.S0075
public import Mathlib.Data.Sym.Card
public import OAI.Computability.BorderVNP.PlaneProof.S0068
public import OAI.Computability.BorderVNP.PlaneProof.S0040
public import OAI.Computability.BorderVNP.PlaneProof.S0073
public import OAI.Computability.BorderVNP.PlaneProof.S0018
public import OAI.Computability.BorderVNP.PlaneProof.S0069
public import OAI.Computability.BorderVNP.PlaneProof.S0076
public import OAI.Computability.BorderVNP.PlaneProof.S0051

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalDeclaration

/-! # Declaring the pair rows for the selected physical cube packets

A packet contributes to the row indexed by the two symbols of its subcube
at the proposed grouping coordinate. A singleton contributes to the row of
its own two endpoint symbols, which can coincide. For each candidate cut
the count uses the actual selected edge widths, independently of the
proposed grouping. Consequently the declared least minimizer and every row
entry are uniquely forced on each passing computation path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP.MotifBase
open scoped Classical

variable {n d blocks K h : ℕ}

/-- Each entity to which one public declaration row is assigned. -/
abbrev Item (n d blocks width : ℕ) := Packet n d blocks ⊕ SingleSlot n d blocks width

/-- The unordered pair of groups for a packet or singleton. The diagonal
rows retain the singleton wires with co-located endpoint groups. -/
def itemRow {width : ℕ} (i : Fin (n+1)) : Item n d blocks width → Sym2 (Fin d)
  | .inl p => Sym2.mk (p.1.1 i).val.1 (p.1.1 i).val.2
  | .inr z => Sym2.mk (z.1.val.1 i) (z.1.val.2 i)

/-- The actual label of each cube vertex belongs to the packet's symbol row. -/
theorem vertex_mem_row {width : ℕ} (i : Fin (n+1)) (p : Packet n d blocks) (v : Vertex (n+1)) :
    vertexLabel p v i ∈ itemRow i (.inl p : Item n d blocks width) := by
  simp only [itemRow, Sym2.mem_iff, vertexLabel]
  split <;> simp

/-- Both original endpoint symbols of a singleton belong to its single assigned row. -/
theorem singleton_mem_row {width : ℕ} (i : Fin (n+1)) (z : SingleSlot n d blocks width) :
    z.1.val.1 i ∈ itemRow i (.inr z : Item n d blocks width) ∧
      z.1.val.2 i ∈ itemRow i (.inr z : Item n d blocks width) :=
  ⟨Sym2.mem_mk_left .., Sym2.mem_mk_right ..⟩

/-- A selected packet contributes precisely its internal edges in the cut
direction. A retained singleton contributes its one bit if its symbols differ. -/
def crossCount (b s : ℕ) (select : Packet n d blocks → Selector n K h) :
    Item n d blocks (h*b) → Fin (n+1) → ℕ
  | .inl p, j => ∑ v : Vertex (n+1), payload (onEdge s) (select p).2 (v,j)
  | .inr z, j => (decide (z.1.val.1 j ≠ z.1.val.2 j)).toNat

/-- Counting all internal cube edges whose placed labels differ gives the
packet's declared directional contribution. -/
theorem packet_crossCount (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (p : Packet n d blocks) (j : Fin (n+1)) :
    crossCount b s select (.inl p) j = ∑ e : Edge (n+1),
      if vertexLabel p (head e) j ≠ vertexLabel p e.1 j then payload (onEdge s) (select p).2 e else 0 := by
  simp [crossCount, vertexLabel_head_eq_iff, Fintype.sum_prod_type]

/-- Total actual width crossing a candidate coordinate. -/
def cutWidth (b s : ℕ) (select : Packet n d blocks → Selector n K h) (j : Fin (n+1)) : ℕ :=
  ∑ a : Item n d blocks (h*b), crossCount b s select a j

/-- The public tie-breaking choice of the first minimum directional width. -/
def chosen (b s : ℕ) (select : Packet n d blocks → Selector n K h) : Fin (n+1) :=
  firstMinimum (cutWidth b s select)

/-- Coordinate and all unordered symbol-pair row lengths advertised on the broadcast. -/
abbrev LengthDeclaration (n d : ℕ) :=
  Fin (n+1) × (Sym2 (Fin d) → Fin (n+1) → ℕ)

/-- The actual public checks for a profile's selected packet summands. -/
def passesLengths (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) : Prop :=
  passes itemRow (crossCount b s select) D

/-- The column totals of any proposed coordinate are independent of that
proposal and equal the actual number of crossing bits. -/
theorem sum_pair_lengths (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) :
    (∑ r : Sym2 (Fin d), subtotals itemRow (crossCount b s select) i r j) =
      cutWidth b s select j :=
  sum_subtotals _ _ _ _

/-- The passing declaration has exactly the first minimum and the local rows
computed from the selected summands, including all same-symbol rows. -/
theorem passesLengths_iff (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) :
    passesLengths b s select D ↔
      D = (chosen b s select, subtotals itemRow (crossCount b s select) (chosen b s select)) := by
  constructor
  · rintro ⟨hrows,hmin⟩
    have hi : D.1 = chosen b s select := by
      simpa only [hrows,sum_pair_lengths,chosen] using hmin
    exact Prod.ext hi (by ext r j; rw [hrows,hi])
  · rintro rfl
    refine ⟨fun _ _ => rfl, ?_⟩
    simp only [sum_pair_lengths, chosen]

/-- For every tuple of packet selectors there is precisely one passing row
array and grouping coordinate. This does not change the number of paths. -/
theorem existsUnique_lengths (b s : ℕ) (select : Packet n d blocks → Selector n K h) :
    ∃! D : LengthDeclaration n d, passesLengths b s select D :=
  existsUnique_declaration _ _

/-- Every packet meets two different symbols in the proposed grouping, even
when its orientation is reversed or its selected internal width is zero. -/
theorem packet_row_not_diag {width : ℕ} (i : Fin (n+1)) (p : Packet n d blocks) :
    ¬(itemRow i (.inl p : Item n d blocks width)).IsDiag := by
  rw [itemRow, Sym2.mk_isDiag_iff]
  exact (p.1.1 i).property.ne

/-- A same-symbol declaration row has no bits crossing that grouping cut.
It can still contain local singleton slots or data. -/
theorem diagonal_row_width (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (r : Sym2 (Fin d)) (hr : r.IsDiag) :
    subtotals itemRow (crossCount b s select) i r i = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  by_cases he : itemRow i a = r
  · rw [ite_eq_left he]
    rw [← he] at hr
    cases a with
    | inl p => exact (packet_row_not_diag i p hr).elim
    | inr z =>
      rw [itemRow, Sym2.mk_isDiag_iff] at hr
      simp [crossCount,hr]
  · exact ite_eq_right he

/-- The length of the selector prefix in a pair's shared list. This depends on
the grouping coordinate and packet family but not on the actual selector words. -/
def rowSelectorBits (n d blocks K h : ℕ) (i : Fin (n+1)) (r : Sym2 (Fin d)) : ℕ :=
  ∑ p : Packet n d blocks, if itemRow i (.inl p : Item n d blocks 0) = r
    then VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h else 0

/-- Selector broadcasts occur only in off-diagonal symbol rows. -/
theorem diagonal_row_selectors (n d blocks K h : ℕ) (i : Fin (n+1)) (r : Sym2 (Fin d))
    (hr : r.IsDiag) : rowSelectorBits n d blocks K h i r = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  exact ite_eq_right fun e => packet_row_not_diag i p (e ▸ hr)

/-- Summing the row selector lengths counts precisely one fixed-width selector
word per packet. -/
theorem sum_rowSelectorBits (n d blocks K h : ℕ) (i : Fin (n+1)) :
    (∑ r, rowSelectorBits n d blocks K h i r) =
      Fintype.card (Packet n d blocks) * VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h := by
  unfold rowSelectorBits
  rw [Finset.sum_comm]
  simp

/-- All local checks force every advertised row entry to fit inside its
physical column width. -/
theorem declared_entry_le (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (hp : passesLengths b s select D) (r : Sym2 (Fin d)) (j : Fin (n+1)) :
    D.2 r j ≤ cutWidth b s select j := by
  rw [hp.1 r j, ← sum_pair_lengths b s select D.1 j]
  exact Finset.single_le_sum (f := fun row => subtotals itemRow (crossCount b s select) D.1 row j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)

/-- Attach the unique passing declaration to each original path. The path's
selector tuple determines all rows and the coordinate. Forgetting the
declaration is the exact inverse, even when several paths choose equal selectors. -/
def declareEquiv {A : Type*} (b s : ℕ) (selectors : A → Packet n d blocks → Selector n K h) :
    A ≃ ((a : A) × {D : LengthDeclaration n d // passesLengths b s (selectors a) D}) where
  toFun a := ⟨a, ⟨_, (passesLengths_iff b s (selectors a) _).mpr rfl⟩⟩
  invFun := Sigma.fst
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨a,D⟩
    exact congrArg (Sigma.mk a) (Subtype.ext ((passesLengths_iff _ _ _ _).mp D.property).symm)

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeGlobalExpansion

/-! # Simultaneous replacement of antipodal packets

Each packet receives its own selector and internal cube cable words. Summing
over these choices enforces equality of its two original endpoint words.
All singleton bits and the tagged host factors are retained throughout.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Crossing Diagonal.CellEntries MvPolynomial
open scoped BigOperators Classical

variable {I Sing Param Gadget E : Type*} {n b h K s : ℕ}

private abbrev EndpointWords (I : Type*) (n w : ℕ) := I → Ports (fun _ : Ends n => w)

private def commonEnds (y : I → Vertex n → Fin (h*b) → Bool) : EndpointWords I n (h*b) :=
  fun i p => y i p.1

/-- The tagged global product records the host and the multiplicities of every
gadget position selected by every packet. A failed host check propagates zero. -/
noncomputable def globalEntry [Fintype I] (pos : I → TableEntry n b h K s → Gadget) (D : ℕ)
    (host : (Sing → Bool) → (I → Ports (fun _ : Ends n => h*b)) → Entry Param Gadget)
    (w : Sing → Bool) (x : I → Ports (fun _ : Ends n => h*b)) (u : I → Selector n K h)
    (z : ∀ i, (packetNetwork D b s (u i)).Assignment) : Entry Param Gadget :=
  host w x * ∏ i, assignmentEntry (packetNetwork D b s (u i))
    (packetTables (fun p => gadget (Param := Param) (pos i p)) D (u i)) (z i) (x i)

variable [Fintype I] [CommRing E]

private theorem sum_internal (pos : I → TableEntry n b h K s → Gadget) (values : Gadget → E)
    (ht : ∀ i, ValidTables (values ∘ pos i)) (D : ℕ)
    (host : (Sing → Bool) → EndpointWords I n (h*b) → Entry Param Gadget)
    (w : Sing → Bool) (x : EndpointWords I n (h*b)) :
    (∑ u : I → Selector n K h, ∑ z : ∀ i, (packetNetwork D b s (u i)).Assignment,
      interpret values (globalEntry pos D host w x u z)) =
      interpret values (host w x) * ∏ i, ∏ e : Vertex n, if x i (e,false) = x i (e,true) then 1 else 0 := by
  let f (i : I) (u : Selector n K h) (z : (packetNetwork D b s u).Assignment) :=
    interpret values (assignmentEntry (packetNetwork D b s u)
      (packetTables (fun p => gadget (Param := Param) (pos i p)) D u) z (x i))
  simp only [globalEntry, map_mul, map_prod]
  change (∑ u : I → Selector n K h, ∑ z : ∀ i, (packetNetwork D b s (u i)).Assignment,
    interpret values (host w x) * ∏ i, f i (u i) (z i)) = _
  simp_rw [← Finset.mul_sum]
  congr 1
  calc
    _ = ∑ u : I → Selector n K h, ∏ i, ∑ z, f i (u i) z :=
      Finset.sum_congr rfl fun u _ => (Fintype.prod_sum (fun i z => f i (u i) z)).symm
    _ = ∏ i, ∑ u, ∑ z, f i u z := (Fintype.prod_sum (fun i u => ∑ z, f i u z)).symm
    _ = _ := Finset.prod_congr rfl fun i _ => packet_sum_tagged (pos i) values (ht i) D (x i)

private theorem sum_ends (host : EndpointWords I n (h*b) → MvPolynomial Param E) :
    (∑ x, host x * ∏ i, ∏ e : Vertex n, if x i (e,false) = x i (e,true) then 1 else 0) =
    ∑ y : I → Vertex n → Fin (h*b) → Bool, host (commonEnds y) := by
  symm
  apply Fintype.sum_of_injective commonEnds
  · intro a b hab
    funext i e
    exact congrFun (congrFun hab i) (e, false)
  · intro x hx
    have hd : ¬∀ i e, x i (e,false) = x i (e,true) := by
      intro hh
      apply hx
      refine ⟨fun i e => x i (e,false), ?_⟩
      funext i ⟨e,j⟩
      cases j with
      | false => rfl
      | true => exact hh i e
    push Not at hd
    obtain ⟨i,e,he⟩ := hd
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    simp [he]
  · intro y
    simp [commonEnds]

variable [Fintype Sing]

/-- The full sum over all packet selectors, internal cube assignments and
independent endpoint words equals the old sum with a single word per wire. -/
theorem packet_global_expansion (pos : I → TableEntry n b h K s → Gadget) (values : Gadget → E)
    (ht : ∀ i, ValidTables (values ∘ pos i)) (D : ℕ)
    (host : (Sing → Bool) → (I → Ports (fun _ : Ends n => h*b)) → Entry Param Gadget) :
    (∑ w, ∑ x, ∑ u : I → Selector n K h, ∑ z : ∀ i, (packetNetwork D b s (u i)).Assignment,
      interpret values (globalEntry pos D host w x u z)) =
    ∑ w, ∑ y : I → Vertex n → Fin (h*b) → Bool, interpret values (host w (fun i p => y i p.1)) := by
  apply Finset.sum_congr rfl
  intro w _
  simp_rw [sum_internal pos values ht D host w]
  exact sum_ends (fun x => interpret values (host w x))

/-- Reject failing global records before interpretation. Passing records whose
scalar values happen to vanish remain in the sum with their gadget counts. -/
theorem packet_global_expansion_passing (pos : I → TableEntry n b h K s → Gadget) (values : Gadget → E)
    (ht : ∀ i, ValidTables (values ∘ pos i)) (D : ℕ)
    (host : (Sing → Bool) → (I → Ports (fun _ : Ends n => h*b)) → Entry Param Gadget) :
    (∑ w, ∑ x, ∑ u : I → Selector n K h,
      ∑ z ∈ Finset.univ.filter (fun z => globalEntry pos D host w x u z ≠ 0),
        interpret values (globalEntry pos D host w x u z)) =
    ∑ w, ∑ y : I → Vertex n → Fin (h*b) → Bool, interpret values (host w (fun i p => y i p.1)) := by
  rw [← packet_global_expansion pos values ht D host]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro z _ hz
  have h : globalEntry pos D host w x u z = 0 := by simpa using hz
  rw [h, map_zero]

end Cube

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchAffineTarget

/-! # A good constant target for the cleared affine equations

Clear the affine displacement determinant in graph coordinates using
`xⱼ = z_(some j) / z_none`. Multiplying by `z_none` excludes the parameter boundary as
well. A single short constant target therefore gives the nonsingular Jacobian of the
actual affine rows on each generic deformation component through a retained point.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {I K T L : Type*} [Field K] [Field T] [Field L] [Algebra K T] [Algebra K L]
  [Algebra T L] [IsScalarTower K T L] {m d D : ℕ}

/-- Polynomial on the graph obtained by clearing the affine determinant to degree `s`
and multiplying by the boundary coordinate. -/
noncomputable def affineChartException (k : Option (Fin m)) (t : T) (A : Fin m → MvPolynomial (Fin m) T)
    (s : ℕ) : MvPolynomial (Option (Fin m) ⊕ I) T :=
  X (.inl none) * clearedSubstitution (X (.inl none)) (fun i => X (.inl (some i))) s
    (affineDisplacementJacobian k t A)

/-- On any finite-parameter point of the graph the affine determinant is recovered
from the exceptional polynomial by a nonzero power of the boundary coordinate. -/
theorem aeval_affineChartException (k : Option (Fin m)) (t : T) (A : Fin m → MvPolynomial (Fin m) T)
    (s : ℕ) (hD : (affineDisplacementJacobian k t A).totalDegree ≤ s)
    (z : Option (Fin m) ⊕ I → L) (x : Fin m → L) (hx : ∀ i, x i * z (.inl none) = z (.inl (some i))) :
    aeval z (affineChartException k t A s) =
      z (.inl none) * (aeval x (affineDisplacementJacobian k t A) * z (.inl none)^s) := by
  rw [affineChartException, map_mul, aeval_X, eval_clearedSubstitution z x _ _
    (fun i => by simpa only [aeval_X] using hx i) _ hD, aeval_X]

private theorem graph_affine_exception (Y : I → MvPolynomial (Fin m) T) (k : Option (Fin m))
    (t : T) (A : Fin m → MvPolynomial (Fin m) T) (s : ℕ)
    (hD : (affineDisplacementJacobian k t A).totalDegree ≤ s) (hne : affineDisplacementJacobian k t A ≠ 0) :
    graphChartMap Y k (affineChartException k t A s) ≠ 0 := by
  let z := graphValues Y k
  let x := affineParameter m T
  let u := homogeneousParameters (Fin m) T
  have hu : u k ≠ 0 := by
    cases k with
    | none => exact one_ne_zero
    | some i => exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_ne_zero i)
  have hfront : z (.inl none) ≠ 0 := div_ne_zero one_ne_zero hu
  have hx (i) : x i * z (.inl none) = z (.inl (some i)) := by
    change x i * (1 / u k) = x i / u k
    rw [one_div, div_eq_mul_inv]
  rw [← graphChartAlgHom_toRingHom]
  change aeval z _ ≠ 0
  rw [aeval_affineChartException _ _ _ _ hD z x hx]
  change _ * (aeval (affineParameter m T) _ * _) ≠ 0
  rw [eval_affineParameter]
  exact mul_ne_zero hfront (mul_ne_zero
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hne) (pow_ne_zero _ hfront))

/-- A single bounded finite constant extension and target avoiding the boundary and
the singular locus of the original affine rows. The underlying row polynomial family
is obtained by clearing degree-one slices on the chart. -/
theorem exists_good_affine_target (E₀ : Type*) [Field E₀] [Fintype E₀] [Algebra E₀ K] [IsAlgClosed K]
    [Infinite T] [Algebra (Polynomial K) T] [IsScalarTower K (Polynomial K) T]
    [IsFractionRing (Polynomial K) T] (Y : I → MvPolynomial (Fin m) T) (k : Option (Fin m))
    (hY : ∀ i, (Y i).totalDegree ≤ d) (A : Fin m → MvPolynomial (Fin m) K)
    (hD : 1 ≤ D) (hA : ∀ i, (A i).totalDegree ≤ D)
    (ψ : Fin m → MvPolynomial (Option (Fin m) ⊕ I) T) (hψ : ∀ i, (ψ i).totalDegree ≤ 1) :
    let t := algebraMap (Polynomial K) T Polynomial.X
    let exc : MvPolynomial (Option (Fin m) ⊕ I) T :=
      affineChartException k t (fun i => map (algebraMap K T) (A i)) (m*(2*D))
    ∃ E : IntermediateField E₀ K, Finite E ∧ Nat.card E ≤ Fintype.card E₀ * max (displacementDegree m d D) 1 ∧
      ∃ (v : Fin m → E) (f : MvPolynomial (Fin m) T), eval (fun i => algebraMap K T (v i : K)) f ≠ 0 ∧
        ∃ q, graphChartMap Y k (aeval ψ f - exc*q) = 0 := by
  classical
  let t := algebraMap (Polynomial K) T Polynomial.X
  let A' (i) := map (algebraMap K T) (A i)
  let s := m*(2*D)
  let exc : MvPolynomial (Option (Fin m) ⊕ I) T := affineChartException k t A' s
  have hD' : (affineDisplacementJacobian k t A').totalDegree ≤ s :=
    affineDisplacementJacobian_degree k t A' hD (fun i => by
      simpa only [A', totalDegree, support_map_of_injective _ (algebraMap K T).injective] using hA i)
  have hn : graphChartMap Y k exc ≠ 0 :=
    graph_affine_exception Y k t A' s hD' (affineDisplacementJacobian_generic k A)
  have hdeg : exc.totalDegree ≤ s+1 := by
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X, Nat.add_comm]
    apply Nat.add_le_add_right
    simpa only [Nat.mul_one] using clearedSubstitution_degree (K := T) (σ := Option (Fin m) ⊕ I) (X (.inl none)) (fun i => X (.inl (some i)))
      (d := 1) (e := s) (by simp) (fun _ => by simp) (affineDisplacementJacobian k t A') hD'
  obtain ⟨f, hf, hfd, q, hq⟩ := graphChart_bad_locus Y k hY exc ψ hn hdeg
    (fun i => (hψ i).trans (by omega))
  obtain ⟨E, hE, hlo, hhi⟩ := exists_gridExtension E₀ K (displacementDegree m d D)
  let := Fintype.ofFinite E
  let inc := (algebraMap K T).comp E.subtype
  have hfdeg : f.totalDegree ≤ displacementDegree m d D := hfd
  obtain ⟨v, hv⟩ := exists_constants_avoiding inc (fun _ : Fin 1 => f) (fun _ => hf)
    (by simpa [← Nat.card_eq_fintype_card] using hfdeg.trans_lt hlo)
  exact ⟨E, hE, hhi, v, f, hv 0, q, hq⟩

/-- At a root on the good constant fiber the square system in the original affine
parameters has nonzero Jacobian. The chart point only needs the original field equations. -/
theorem good_affine_target_nonsingular [Infinite K] (Y : I → MvPolynomial (Fin m) K)
    (k : Option (Fin m)) (t : T) (A : Fin m → MvPolynomial (Fin m) T) (s : ℕ)
    (hD : (affineDisplacementJacobian k t A).totalDegree ≤ s)
    (ψ : Fin m → MvPolynomial (Option (Fin m) ⊕ I) T)
    (f : MvPolynomial (Fin m) T) (q : MvPolynomial (Option (Fin m) ⊕ I) T)
    (he : graphChartMap (fun i => map (algebraMap K T) (Y i)) k
      (aeval ψ f - affineChartException k t A s * q) = 0)
    (z : Option (Fin m) ⊕ I → L)
    (hz : RingHom.ker (graphChartMap Y k) ≤ RingHom.ker (aeval (R := K) z).toRingHom)
    (v : Fin m → T) (hv : eval v f ≠ 0) (hψ : ∀ i, aeval z (ψ i) = algebraMap T L (v i)) :
    z (.inl none) ≠ 0 ∧
      let x := fun i => z (.inl (some i)) / z (.inl none)
      (∀ i, aeval x (affineRow k t A v i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv j (affineRow k t A v i))).det ≠ 0 := by
  have he' : aeval z (aeval ψ f - affineChartException k t A s * q) = 0 :=
    graphChart_kernel_baseChange Y k z hz he
  rw [map_sub, sub_eq_zero, map_mul, ← AlgHom.comp_apply (aeval z) (aeval ψ), comp_aeval, funext hψ] at he'
  have hf : aeval (fun i => algebraMap T L (v i)) f ≠ 0 := by
    change eval₂ (algebraMap T L) ((algebraMap T L) ∘ v) f ≠ 0
    rw [← eval_map, ← map_eval]
    exact (map_ne_zero_iff _ (algebraMap T L).injective).mpr hv
  rw [he', mul_ne_zero_iff] at hf
  have hn := hf.1
  rw [affineChartException, map_mul, aeval_X, mul_ne_zero_iff] at hn
  let x (i) := z (.inl (some i)) / z (.inl none)
  have hx (i) : x i * z (.inl none) = z (.inl (some i)) := div_mul_cancel₀ _ hn.1
  have h := hf.1
  rw [aeval_affineChartException k t A s hD z x hx, mul_ne_zero_iff, mul_ne_zero_iff] at h
  exact ⟨hn.1, fun hroot => nonsingular_affineRow k t A v x hroot h.2.1⟩

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCellAddressRead

/-! # Absolute addresses on the actual assignment stack

The private stack begins with canonical internal wires, followed by the site
staging slabs. Supplied bits follow these guesses. Equality and profile rows
can reference any wire using a single base plus its lane number.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing CellSparse
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0040 (ends incidence)
open scoped Classical

variable {D m n s : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (aux : N.Site → ℕ)

/-- The supplied external block starts directly after all guessed words. -/
noncomputable def externalBase : ℕ := guessedSize N cell c + siteSize N cell c aux

/-- Absolute address of the first lane of a cable read by a fine site. -/
noncomputable def wireBase (v : {v : N.Site // cell v = c})
    (e : {e : N.Edge // N.src e = v.val ∨ N.dst e = v.val}) : ℕ :=
  if h : cell (N.src e.val) = cell (N.dst e.val) then
    CellSlabs.start (guessedRow N cell c edgeID) (fun u => N.width u.val)
      ⟨e.val, ends N cell c v.property e.property h⟩
  else externalBase N cell c aux + CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
    (.inl ⟨⟨e.val,h⟩, incidence N cell c v.property e.property⟩)

/-- Absolute start address of an attached argument port. -/
noncomputable def portBase (v : {v : N.Site // cell v = c}) (p : {p : P // N.attach p = v.val}) : ℕ :=
  externalBase N cell c aux + CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
    (.inr ⟨p.val, (congrArg cell p.property).trans v.property⟩)

/-- Physical bit order at the start of the local checker. -/
noncomputable def bank (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c aux) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) : List Bool :=
  List.ofFn g ++ (List.ofFn a ++ List.ofFn x)

private theorem read_external (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c aux) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (i : Fin (suppliedSize N cell c)) :
    lookup (bank N cell c aux g a x) (externalBase N cell c aux + i.val) = x i := by
  simp only [bank,externalBase,Nat.add_assoc,lookup_after_prefix]
  simpa only [List.append_nil] using lookup_prefix x [] i

/-- Cable reads by the private machine use the shared guessed word or the appropriate crossing endpoint. -/
theorem wire_at (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c aux) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) (v : {v : N.Site // cell v = c})
    (e : {e : N.Edge // N.src e = v.val ∨ N.dst e = v.val}) (i : Fin (N.width e.val)) :
    lookup (bank N cell c aux g a x) (wireBase N cell c edgeID portID aux v e + i.val) =
      (wire N cell c edgeID portID v e i).elim g x := by
  by_cases h : cell (N.src e.val) = cell (N.dst e.val)
  · simp only [wireBase,wire,h,dite_true]
    exact lookup_prefix g (List.ofFn a ++ List.ofFn x) (CellSlabs.ordinal (guessedRow N cell c edgeID)
      (fun u => N.width u.val) ⟨⟨e.val,ends N cell c v.property e.property h⟩,i⟩)
  · simp only [wireBase,wire,h,dite_false,Sum.elim_inr,Nat.add_assoc]
    exact read_external N cell c aux g a x (suppliedOrdinal N cell c edgeID portID
      (.inl ⟨⟨e.val,h⟩,incidence N cell c v.property e.property⟩) i)

/-- An attached argument port reads the supplied value on every lane. -/
theorem port_at (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c aux) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) (v : {v : N.Site // cell v = c})
    (p : {p : P // N.attach p = v.val}) (i : Fin (bits p.val)) :
    lookup (bank N cell c aux g a x) (portBase N cell c edgeID portID aux v p + i.val) =
      x (port N cell c edgeID portID v p i) := by
  rw [portBase, Nat.add_assoc]
  exact read_external N cell c aux g a x (port N cell c edgeID portID v p i)

/-- Absolute address of a site staging bit in the macro's lookup language. -/
theorem site_at (siteID : N.Site ↪ Fin s) (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c aux) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (v : {v : N.Site // cell v = c}) (i : Fin (aux v.val)) :
    lookup (bank N cell c aux g a x) (siteBase N cell c siteID aux v + i.val) =
      siteWords N cell c siteID aux a v i := by
  rw [bank,siteBase,Nat.add_assoc,lookup_after_prefix]
  exact lookup_prefix a (List.ofFn x) (CellSlabs.ordinal
    (((Function.Embedding.subtype _).trans siteID).trans Fin.valEmbedding) (fun v => aux v.val) ⟨v,i⟩)

end Packing.CellAddresses

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankPadding

/-! # Canonical zero padding of sparse profile banks

The fixed-stride profile layout reserves one row for each bundle. A single
zero record constrains the whole unused suffix of each row. Consequently
padding cannot increase the number of admissible private assignments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open Crossing.Profile.Cell CellSparse
open scoped Classical

variable {R : Type*} [Fintype R] (L : BankLayout R)

/-- Occupied prefix of a row of the profile layout. -/
def active (r : R) : ℕ := L.copies r * L.lanes r

/-- Linear bit position in a reserved row. -/
noncomputable def address (r : R) (k : ℕ) : ℕ := (Fintype.equivFin R r).val * L.stride + k

/-- The one suffix descriptor required for this row, including empty suffixes. -/
noncomputable def padding (r : R) : Record :=
  .zero 1 (L.stride - active L r) ⟨address L r (active L r),0,1⟩

/-- Checking the suffix descriptor forces precisely the reserved but unused slots. -/
theorem padding_valid (r : R) (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (padding L r).Valid boxes bank ↔
      ∀ k, active L r ≤ k → k < L.stride → bank (address L r k) = false := by
  constructor
  · intro h k hlo hhi
    have hz := h 0 (by decide) (k-active L r) (by omega)
    simpa only [Port.atBit,zero_mul,add_zero,mul_one,address,Nat.add_assoc,Nat.add_sub_of_le hlo] using hz
  · intro h i hi k hk
    have hzero : i = 0 := by omega
    subst i
    have hv := h (active L r+k) (Nat.le_add_right _ _) (by omega)
    simpa [Port.atBit,address,Nat.add_assoc] using hv

private theorem active_le (r : R) : active L r ≤ L.stride :=
  Finset.single_le_sum (fun i _ => Nat.zero_le (L.copies i * L.lanes i)) (Finset.mem_univ r)

private noncomputable def rowSlot (r : R) (k : Fin L.stride) : Fin (Fintype.card R * L.stride) :=
  finProdFinEquiv (Fintype.equivFin R r,k)

private theorem rowSlot_val (r : R) (k : Fin L.stride) : (rowSlot L r k).val = address L r k.val := by
  simp [rowSlot,address,Nat.mul_comm,Nat.add_comm]

private noncomputable def slotData (y : L.Data) (r : R) (k : Fin L.stride) : Bool :=
  if h : k.val < active L r then
    let b := finProdFinEquiv.symm (⟨k.val,h⟩ : Fin (L.copies r * L.lanes r))
    y r b.1 b.2
  else false

private noncomputable def packed (y : L.Data) (z : Fin (Fintype.card R * L.stride)) : Bool :=
  let a := finProdFinEquiv.symm z
  slotData L y ((Fintype.equivFin R).symm a.1) a.2

/-- Store the actual finite physical data and zero all unused bits. -/
noncomputable def paddedBank (y : L.Data) (t : ℕ) : Bool :=
  if h : t < Fintype.card R * L.stride then packed L y ⟨t,h⟩ else false

private theorem padded_address (y : L.Data) (r : R) (k : Fin L.stride) :
    paddedBank L y (address L r k.val) =
      if h : k.val < active L r then
        let b := finProdFinEquiv.symm (⟨k.val,h⟩ : Fin (L.copies r * L.lanes r))
        y r b.1 b.2 else false := by
  rw [← rowSlot_val L r k]
  rw [paddedBank,dite_eq_left (rowSlot L r k).isLt]
  change packed L y (rowSlot L r k) = _
  simp only [packed,rowSlot,Equiv.symm_apply_apply]
  rfl

/-- The exact finite assignment satisfies each of the padding records. -/
theorem padded_valid (y : L.Data) (boxes : List (List Factor)) (r : R) :
    (padding L r).Valid boxes (paddedBank L y) := by
  rw [padding_valid]
  intro k hlo hhi
  rw [padded_address L y r ⟨k,hhi⟩, dite_eq_right (Nat.not_lt.mpr hlo)]

private theorem lane_address (r : R) (i : Fin (L.copies r)) (k : Fin (L.lanes r)) :
    (L.port r).atBit i k = address L r (finProdFinEquiv (i,k)).val := by
  simp [BankLayout.port,Port.atBit,address,Nat.add_assoc,Nat.mul_comm,Nat.add_comm]

/-- Every occupied bit reads exactly the old physical bundle bit. -/
theorem padded_read (y : L.Data) (r : R) (i : Fin (L.copies r)) (k : Fin (L.lanes r)) :
    paddedBank L y ((L.port r).atBit i k) = y r i k := by
  let u := finProdFinEquiv (i,k)
  let k' : Fin L.stride := ⟨u.val,u.isLt.trans_le (active_le L r)⟩
  have hu : k'.val < active L r := u.isLt
  rw [lane_address]
  change paddedBank L y (address L r k'.val) = _
  rw [padded_address L y r k', dite_eq_left hu]
  change y r (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 = _
  simp [u]

/-- The physical data and the suffix checks uniquely determine the entire allocated bank. -/
theorem padded_unique (y : L.Data) (boxes : List (List Factor)) (bank : ℕ → Bool)
    (hpad : ∀ r, (padding L r).Valid boxes bank)
    (hread : ∀ r (i : Fin (L.copies r)) (k : Fin (L.lanes r)), bank ((L.port r).atBit i k) = y r i k)
    {t : ℕ} (ht : t < Fintype.card R * L.stride) : bank t = paddedBank L y t := by
  obtain ⟨⟨a,k⟩,ha⟩ := finProdFinEquiv.surjective (⟨t,ht⟩ : Fin (Fintype.card R * L.stride))
  let r := (Fintype.equivFin R).symm a
  have hr : address L r k.val = t := by
    rw [← rowSlot_val]
    simpa [rowSlot,r] using congrArg Fin.val ha
  rw [← hr]
  by_cases h : k.val < active L r
  · obtain ⟨⟨i,v⟩,hv⟩ := finProdFinEquiv.surjective (⟨k.val,h⟩ : Fin (L.copies r * L.lanes r))
    have hpos : (L.port r).atBit i v = address L r k.val := by rw [lane_address,hv]
    rw [← hpos, hread, padded_read]
  · have hlow := Nat.le_of_not_gt h
    exact ((padding_valid L r boxes bank).mp (hpad r) k hlow k.isLt).trans
      (((padding_valid L r boxes _).mp (padded_valid L y boxes r) k hlow k.isLt).symm)

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteCellPower

/-! # Field powers from checked cell multiplicities

The weighted field validator reads the little-endian binary count at each
table position. A control state remembers the current base and squares it at
the next bit. The program scans each reported bit once and has no guesses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldPowers

open VPVNP.RAMTape

/-- Natural value of little-endian count bits. -/
def digits : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2*digits bs

/-- Reading designated addresses from the assignment bank supplies exactly the
integer that the sparse cell checker compares with the actual multiplicity. -/
theorem digits_map (bank : ℕ → Bool) (indices : List ℕ) :
    digits (indices.map bank) = CellSparse.word bank indices := by
  induction indices with
  | nil => rfl
  | cons j js ih => cases h : bank j <;> simp [digits, CellSparse.word, h, ih]

/-- Descending table-position loop, bit reader, and weighted transition. -/
inductive State (k f : ℕ) where
  | visit (left : Fin (k+1))
  | read (idx : Fin k) (base : Fin f)
  | useBit (idx : Fin k) (base : Fin f) (bit : Bool)
  deriving DecidableEq, Fintype

variable {F : Type*} [Field F] [Fintype F] {k : ℕ}

/-- A fixed field position has one input stack carrying the bits of its reported count. -/
noncomputable def program (v : Fin k → F) : StackCode (Fin k) (State k (Fintype.card F))
  | .visit l => if h : l.val = 0 then .halt true else
      let i : Fin k := ⟨l.val-1, by have := l.isLt; omega⟩
      .goto (.read i (Fintype.equivFin F (v i)))
  | .read i base => .pop i (fun z => z.elim (.visit i.castSucc) (.useBit i base))
  | .useBit i base _ => .goto (.read i (Fintype.equivFin F ((Fintype.equivFin F).symm base ^ 2)))

/-- Only a set count bit contributes the current power of the field scalar. -/
noncomputable def factor : State k (Fintype.card F) → F
  | .useBit _ base true => (Fintype.equivFin F).symm base
  | _ => 1

private theorem read_loop (v : Fin k → F) (i : Fin k) (bits : List Bool) (fuel : ℕ)
    (base : F) (s : Stacks (Fin k)) (hs : s i = bits) :
    FieldStack.productPaths (program v) factor (fun _ => 1) (2*bits.length+1+fuel)
      (.read i (Fintype.equivFin F base)) s =
    base ^ digits bits * FieldStack.productPaths (program v) factor (fun _ => 1) fuel
      (.visit i.castSucc) (Function.update s i []) := by
  induction bits generalizing base s with
  | nil =>
    rw [show 2*List.length ([] : List Bool)+1+fuel = fuel+1 by simp; omega]
    simp [FieldStack.productPaths, program, factor, hs, digits]
  | cons b bs ih =>
    rw [show 2*(b::bs).length+1+fuel = (2*bs.length+1+fuel)+1+1 by simp; omega]
    simp only [FieldStack.productPaths, program, factor, hs, List.head?_cons, List.tail_cons,
      Option.elim_some, Equiv.symm_apply_apply, one_mul]
    rw [ih (base^2) (Function.update s i bs) (Function.update_self ..)]
    simp only [Function.update_idem, digits, pow_add, pow_mul, mul_assoc]
    cases b <;> simp

private theorem visit_step (v : Fin k → F) (i : Fin k) (s : Stacks (Fin k)) (fuel : ℕ) :
    FieldStack.productPaths (program v) factor (fun _ => 1) (2*(s i).length+2+fuel) (.visit i.succ) s =
    v i ^ digits (s i) * FieldStack.productPaths (program v) factor (fun _ => 1) fuel
      (.visit i.castSucc) (Function.update s i []) := by
  rw [show 2*(s i).length+2+fuel = (2*(s i).length+1+fuel)+1 by omega]
  simpa [FieldStack.productPaths, program, factor] using read_loop v i (s i) fuel (v i) s rfl

/-- With `j` remaining positions, the deterministic program takes two transitions per
bit and two per visited position, then one terminal instruction. -/
theorem visit_value (v : Fin k → F) (j : ℕ) (hj : j ≤ k) (s : Stacks (Fin k)) :
    let read : Fin j → Fin k := Fin.castLE hj
    FieldStack.productPaths (program v) factor (fun _ => 1)
      (1 + ∑ i : Fin j, (2*(s (read i)).length+2)) (.visit ⟨j,by omega⟩) s =
    ∏ i : Fin j, v (read i) ^ digits (s (read i)) := by
  induction j generalizing s with
  | zero => simp [FieldStack.productPaths, program, factor]
  | succ j ih =>
    dsimp only
    let p : Fin k := ⟨j,by omega⟩
    let hle : j ≤ k := by omega
    let r : Fin j → Fin k := Fin.castLE hle
    have cast₁ (i : Fin j) : Fin.castLE hj i.castSucc = r i := rfl
    have cast₂ : Fin.castLE hj (Fin.last j) = p := rfl
    have neq (i : Fin j) : r i ≠ p := by intro he; have hv := congrArg Fin.val he; exact i.isLt.ne hv
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [cast₁, cast₂]
    have he : (⟨j+1,by omega⟩ : Fin (k+1)) = p.succ := rfl
    rw [he, show 1 + ((∑ i : Fin j, (2*(s (r i)).length+2)) + (2*(s p).length+2)) =
      (2*(s p).length+2) + (1 + ∑ i : Fin j, (2*(s (r i)).length+2)) by omega, visit_step]
    have h := ih hle (Function.update s p [])
    change FieldStack.productPaths (program v) factor (fun _ => 1)
      (1 + ∑ i : Fin j, (2*((Function.update s p []) (r i)).length+2)) (.visit p.castSucc)
      (Function.update s p []) = ∏ i : Fin j, v (r i) ^ digits (Function.update s p [] (r i)) at h
    simp only [Function.update_of_ne (neq _)] at h
    rw [h,mul_comm]

/-- The full finite control computes the exact product of powers of all reported entries. -/
theorem evaluate (v : Fin k → F) (s : Stacks (Fin k)) :
    FieldStack.productPaths (program v) factor (fun _ => 1)
      (1 + ∑ i, (2*(s i).length+2)) (.visit (Fin.last k)) s =
      ∏ i, v i ^ digits (s i) := visit_value v k le_rfl s

end FieldPowers

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchCurveBoxOrder

/-!
# The pole cutoff for the completed arithmetic branch

Every concrete finite test of Lemma 10.1 satisfies one pole bound, computed
from the equation degrees and the box radius. The cutoff applies to a simple
root on a possibly reducible fiber. Its binary length grows polynomially in
the coordinate count and the binary lengths of the input degree bounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Residue ResidueBox ResiduePins Residue.JetRing Module

/-- Uniform pole cutoff in terms of the number of coordinates, the radius,
and the sum of the equation degrees. -/
def chartBoxPoleBudget (h H S : ℕ) : ℕ :=
  let d := boxEliminantInputDegree h H S
  let C := eliminantWidth (h+1) (d+1)
  C * d * C ^ h

/-- At a nonsingular root of the given chart system, all box tests times `dt/J`
have order bounded below by the explicit budget. The estimate applies in the
DVR completion used for the residue and permits poles of the individual coordinates. -/
theorem nonsingular_box_test_order {E L β : Type*} [Field E] [Finite E] [Field L]
    [Algebra E L] [Algebra (Polynomial E) L] [IsScalarTower E (Polynomial E) L]
    [Algebra (FractionRing (Polynomial E)) L] [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) L]
    (V : ValuationSubring L) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime] [CharP V p]
    [CharP (IsLocalRing.ResidueField V) p] [Finite (IsLocalRing.ResidueField V)] [Algebra (ZMod p) E]
    (s : V) (hs : Irreducible s) (t : Lˣ) (ht : (t : L) = algebraMap (Polynomial E) L Polynomial.X)
    (h0 : (t : L) ∈ V.nonunits) {h : ℕ} (x : Fin h → L)
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (g : Fin h → MvPolynomial (Option (Fin h)) E) (H : ℕ) (B : Basis β (ZMod p) E)
    (hx : ∀ i, MvPolynomial.eval₂Hom (algebraMap E L) (fun j => j.elim (t : L) x) (g i) = 0)
    (hJ : (chartJacobian (algebraMap E L) (fun j => j.elim (t : L) x) g).det ≠ 0) :
    let ρ := branchLaurentExpansion p s hs L
    let φ := ρ.comp (algebraMap E L)
    let τ := Units.map ρ.toMonoidHom t
    let J := (chartJacobian φ (fun j => j.elim (τ : LaurentSeries _) (ρ ∘ x)) g).det
    ∀ i : Index β (Fin h) H, -((chartBoxPoleBudget h H (∑ j, (g j).totalDegree) : ℕ) : ℤ) ≤
      (evaluate φ (ρ ∘ x) τ (test B i) *
        (LaurentSeries.derivative (IsLocalRing.ResidueField V) (τ : LaurentSeries _) / J)).order := by
  let φ₀ := algebraMap (Polynomial E) L
  let d := boxEliminantInputDegree h H (∑ j, (g j).totalDegree)
  let C := eliminantWidth (h+1) (d+1)
  have hφ : φ₀.comp Polynomial.C = algebraMap E L := (IsScalarTower.algebraMap_eq E (Polynomial E) L).symm
  obtain ⟨hRs, hQ⟩ := chart_box_eliminants φ₀ t ht.symm x g H (hφ ▸ hx) (hφ ▸ hJ)
  choose R hne hC hr using hRs
  have root (i) : Polynomial.aeval (x i)
      ((R i).map (algebraMap (Polynomial E) (FractionRing (Polynomial E)))) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map,
      ← IsScalarTower.algebraMap_eq (Polynomial E) (FractionRing (Polynomial E)) L]
    exact hr i
  have hp := box_test_pole_bound V p s hs t ht h0 x R hgen hne root C hC g H (C*d) B (hφ ▸ hQ)
  simpa only [Fintype.card_fin, chartBoxPoleBudget, d, C] using hp

/-- The first admissible cardinality power has a polynomial binary-length bound
in the field-cardinality bits, input-degree bits, and number of coordinates. -/
theorem chart_box_pin_power_bits {q k h H S a b : ℕ} (hk : k ≤ 2 ^ a)
    (hd : boxEliminantInputDegree h H S ≤ 2 ^ b)
    (hq : q ≤ k * max (chartBoxPoleBudget h H S) 1) :
    let c := ((b+2) * (4*(h+3)) + 2) * (h+1)
    Nat.clog 2 q ≤ a + (c+b) + c*h := by
  let d := boxEliminantInputDegree h H S
  exact pin_power_bit_bound hk (ratioEliminant_parameterDegree_le (h := h) (d := d) hd hd)
    (ratioEliminant_width_le (h := h) hd) hq

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResiduePinsBranch

/-! # Residue pins on the nonsingular parameter branch

The complete-intersection Cartier calculation and the trace-one approximation now
supply the analytic inputs to Lemma 10.1 on the actual completed discrete valuation ring.
The size of the Frobenius power is controlled by the pole budget of the finite tests.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox Residue.JetRing Module Matrix IsLocalRing
open scoped Matrix BigOperators Classical

variable {σ β O E K : Type*} [Fintype σ] [DecidableEq σ] [Fintype β]
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field E] [Fintype E] [Field K] [Algebra O K] [IsFractionRing O K] [Algebra E K]
  (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p] [Finite (ResidueField O)]
  [CharP E p] [Algebra (ZMod p) E]

/-- The residue field of the completed branch carries the prime-field scalar action. -/
noncomputable local instance branchPrimeAlgebra : Algebra (ZMod p) (ResidueField O) :=
  ZMod.algebra _ _

/-- Lemma 10.1's nonzero pin and matrix action on the branch of §9. The branch generates
the function field, the parameter has positive order, the chart equations vanish, and the
Jacobian is nonsingular. The uniformizer proves that the parameter differential is nonzero. A single choice of power works for all
degree-bounded regular input polynomials with prime-field special value. -/
theorem branch_residue_pins (π : O) (hπ : Irreducible π) (x : σ → K) (t : Kˣ)
    (hgen : IntermediateField.adjoin E (insert (t : K) (Set.range x)) = ⊤)
    (B : Basis β (ZMod p) E) (L D : ℕ) (g : σ → MvPolynomial (Option σ) E) :
    let ρ := branchLaurentExpansion p π hπ K
    let φ := ρ.comp (algebraMap E K)
    let v := ρ ∘ x
    let τ := Units.map ρ.toMonoidHom t
    let y := fun i : Option σ => i.elim (τ : LaurentSeries (ResidueField O)) v
    let J := (chartJacobian φ y g).det
    let dt := LaurentSeries.derivative (ResidueField O) (τ : LaurentSeries (ResidueField O))
    let η₀ := dt / J
    let H := radius L (∑ j, (g j).totalDegree)
    let Ω := pin B H (testFunctional p φ v τ η₀)
    0 < (ρ (t : K)).order →
    (∀ i, MvPolynomial.eval₂Hom φ y (g i) = 0) →
    J ≠ 0 →
    (∀ i : Index β σ H, -(D : ℤ) ≤ (evaluate φ v τ (test B i) * η₀).order) →
    ∃ u > 0, D < p ^ u ∧ p ^ u ≤ Fintype.card E * max D 1 ∧ (∀ a : E, a ^ (p^u) = a) ∧ (∃ i, Ω i ≠ 0) ∧
      ∀ A : MvPolynomial σ E, A.totalDegree ≤ L → ∀ z : ZMod p,
        0 ≤ (MvPolynomial.eval₂ φ v A).order →
        (MvPolynomial.eval₂ φ v A).coeff 0 = algebraMap (ZMod p) (ResidueField O) z →
        (∑ μ ∈ A.support, weights B H (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) g
          (RingHom.id E) (mixedIndex (polynomialIndex μ)) (A.coeff μ)) *ᵥ Ω = z • Ω := by
  intro ρ φ v τ y J dt η₀ H Ω ht hg hJ hpole
  have hparam : parameter (ResidueField O) ∈ Set.range ρ :=
    ⟨algebraMap O K π, branchLaurentExpansion_uniformizer p π hπ K⟩
  have hdt : dt ≠ 0 := branch_parameter_derivative_ne_zero p ρ x (t : K) hgen hparam g hg hJ
  apply residue_pins_of_branch p φ v τ η₀ B L D g _ _ hpole
  · intro u _
    exact pin_compatibility_iterate p g φ v τ η₀ (branch_formula_prime p g φ v τ hg hJ hdt) u
  · exact exists_trace_one_mixed p π hπ x t hgen ht η₀ (div_ne_zero hdt hJ)

end ResiduePins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingFusionAssembly

/-!
# Assembling the complete signed side verifier

A terminal or bridge output lights exactly one flag in its group. Each signed
stage supplies a negative flag. The acceptance output combines all the energy
and mode tests with the requirement that each local path has a nonzero sign.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

open VPVNP VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit (Expr.eval Expr.size Expr.disjoin
  Expr.eval_disjoin_true Expr.size_disjoin_le Expr.not Expr.input)

variable {m d p : ℕ} {w : WireStates (leastEnergy m) (2^m)} {left : Bool} {b : Fin d → Bool}

/-- Output monomial labels, together with the single sign flag for each stage. -/
abbrev Labels (d p m : ℕ) := ((Fin d ⊕ Fin p) × Fin (2^m)) ⊕ Fin d

private abbrev Bus (d p m : ℕ) := FusionFlags.Output d p m ⊕ (Fin d × Bool) ⊕ Fin (d+1)

private def flagSource (f : Checkers w left b) :
    FusionFlags.EncodedInput d m (Nat.clog 2 (2*leastEnergy m)) (d*leastEnergy m) → Raw f
  | .inl pair => .inl pair
  | .inr (.inl pair) => .inr (.inl pair)
  | .inr (.inr k) => .inr (.inr (.inl ⟨Fin.last d,k⟩))

private noncomputable def externalFrame (f : Checkers w left b)
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m) :
    Frame (Raw f) (FusionFlags.Output d p m) := (FusionFlags.frame addr).subst (Frame.initial (flagSource f))

private theorem external_encode (f : Checkers w left b) (g : Data f) :
    (Frame.initial (flagSource f)).eval (encode f g) =
      FusionFlags.encoded g.1 g.2.1 (g.2.2.1 (Fin.last d)) := by
  funext k
  rw [Frame.initial_eval]
  rcases k with ⟨i,j⟩ | ⟨i,j⟩ | j
  · exact (LiveHeader.testBit_wordBits (g.1 i) j).symm
  · exact (LiveHeader.testBit_wordBits ((g.2.1 i).castLE (Nat.le_pow_clog Nat.one_lt_two _)) j).symm
  · rfl

private def allExpr {n : ℕ} {X : Type*} (e : Fin n → Expr X) : Expr X :=
  .not (.disjoin (List.ofFn fun i => .not (e i)))

private theorem allExpr_eval {n : ℕ} {X : Type*} (e : Fin n → Expr X) (x : X → Bool) :
    (allExpr e).eval x = true ↔ ∀ i, (e i).eval x = true := by
  rw [allExpr, Expr.eval, Bool.not_eq_true', Bool.eq_false_iff]
  change (¬ _ = true) ↔ _
  rw [Expr.eval_disjoin_true]
  simp only [List.mem_ofFn, exists_exists_eq_and, not_exists, Expr.eval, Bool.not_eq_true']
  simp

private theorem allExpr_size {n : ℕ} {X : Type*} (e : Fin n → Expr X) (N : ℕ)
    (h : ∀ i, (e i).size ≤ N) : (allExpr e).size ≤ n*(N+2)+2 := by
  have h₁ := Expr.size_disjoin_le (List.ofFn fun i => Expr.not (e i)) (N+1) (by
    rintro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact Nat.add_le_add_right (h i) 1)
  simp only [List.length_ofFn, show N+1+1 = N+2 by omega] at h₁
  change _ + 1 ≤ _
  omega

private def distinctFlags {X : Type*} (a c : X) : Expr X :=
  .or (.and (.input a) (.not (.input c))) (.and (.not (.input a)) (.input c))

private theorem distinct_eval {X : Type*} (a c : X) (x : X → Bool) :
    (distinctFlags a c).eval x = true ↔ x a ≠ x c := by
  cases ha : x a <;> cases hc : x c <;> simp [distinctFlags, Expr.eval, ha, hc]

private def outputExpr : Option (Labels d p m) → Expr (Bus d p m)
  | none => .and (.input (.inl (.inr ()))) (.and
      (allExpr (fun i => .input (.inr (.inr i))))
      (allExpr (fun i => distinctFlags (.inr (.inl (i,false))) (.inr (.inl (i,true))))))
  | some (.inl label) => .input (.inl (.inl label))
  | some (.inr i) => .input (.inr (.inl (i,true)))

private theorem outputExpr_size (t : Option (Labels d p m)) : (outputExpr t).size ≤ 30*(d+2) := by
  rcases t with _ | (label | i)
  · have h₁ := allExpr_size (fun i : Fin (d+1) => Expr.input (.inr (.inr i) : Bus d p m)) 1 (fun _ => le_rfl)
    have h₂ := allExpr_size (fun i : Fin d => distinctFlags (.inr (.inl (i,false)) : Bus d p m)
      (.inr (.inl (i,true)))) 9 (fun _ => le_rfl)
    simp only [outputExpr, Expr.size]
    omega
  · change 1 ≤ _
    omega
  · change 1 ≤ _
    omega

/-- Semantic and size guarantees for the complete Boolean verifier of a side. -/
structure CompleteFrame (f : Checkers w left b)
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m) where
  /-- The sole shared Boolean frame, with acceptance at `none`. -/
  circuit : Frame (Raw f) (Option (Labels d p m))
  /-- Gate count before the standard weighted-CNF compilation. -/
  size_le : circuit.size ≤ (FusionFlags.frame addr).size +
    (1 + ∑ i, (stageFrame f i).size) + (1 + ∑ i, (stateFrame f i).size) +
    (1 + d + (d+p)*2^m)*(30*(d+2))
  /-- Acceptance excludes invalid state or mode encodings and all zero-valued paths. -/
  accepted : ∀ r, circuit.eval r none = true ↔ legal f r ∧
    ∀ i, (stageFrame f i).eval r false ≠ (stageFrame f i).eval r true
  /-- On canonical paths the variable flags report exactly their external word values. -/
  flag : ∀ (g : Data f) i z, circuit.eval (encode f g) (some (.inl (i,z))) =
    decide (Sum.elim g.1 (binaryBridge addr (g.2.1,maskIndex _ (g.2.2.1 (Fin.last d)))) i = z)
  /-- The negative local flags are individually available for the product of signs. -/
  negative : ∀ (g : Data f) i, circuit.eval (encode f g) (some (.inr i)) =
    stageFlags f g.1 g.2.1 g.2.2.1 g.2.2.2 i true

/-- A single finite circuit produces all the weighted flags, including the common
acceptance predicate, with additive cost for the shared stage programs. -/
theorem exists_fullFrame (f : Checkers w left b)
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m) :
    Nonempty (CompleteFrame f addr) := by
  obtain ⟨st, stSize, stEval⟩ := exists_parallelFrames (stageFrame f)
  obtain ⟨vs, vsSize, vsEval⟩ := exists_parallelFrames (stateFrame f)
  let bus := parallelFrame (externalFrame f addr) (parallelFrame
    (st.select (fun k : Fin d × Bool => ⟨k.1,k.2⟩)) (vs.select (fun i => ⟨i,()⟩)))
  let F := bus.step (outputExpr (d := d) (p := p) (m := m))
  have hext r (j : FusionFlags.Output d p m) : bus.eval r (.inl j) =
      (FusionFlags.frame addr).eval ((Frame.initial (flagSource f)).eval r) j := by
    simp [bus, externalFrame]
  have hst r i sign : bus.eval r (.inr (.inl (i,sign))) = (stageFrame f i).eval r sign := by
    simp [bus, stEval]
  have hv r i : bus.eval r (.inr (.inr i)) = (stateFrame f i).eval r () := by
    simp only [bus, parallelFrame_eval_inr, Frame.select_eval, vsEval]
  have hmode r : (FusionFlags.frame addr).eval ((Frame.initial (flagSource f)).eval r) (.inr ()) = true ↔
      ∀ i, (readMode f r i).val < 2*leastEnergy m := by
    rw [FusionFlags.frame_modeValid]
    apply forall_congr'
    intro i
    have eq : (fun k => (Frame.initial (flagSource f)).eval r (.inr (.inl (i,k)))) =
        (fun k => r (.inr (.inl (i,k)))) := funext (fun _ => Frame.initial_eval _ _ _)
    rw [eq]
    rfl
  refine ⟨⟨F, ?_, ?_, ?_, ?_⟩⟩
  · have h := Frame.step_size_le bus outputExpr (30*(d+2)) outputExpr_size
    have hc : Fintype.card (Option (Labels d p m)) = 1+d+(d+p)*2^m := by simp [Labels]; omega
    simp only [bus, externalFrame, parallelFrame_size, Frame.select_size, Frame.subst_size,
      Frame.initial_size, zero_add, hc] at h
    apply h.trans
    omega
  · intro r
    simp only [F, Frame.step_eval, outputExpr, Expr.eval, Bool.and_eq_true, allExpr_eval, distinct_eval,
      hext, hst, hv, stateFrame_eval, hmode, legal]
    exact and_assoc.symm
  · intro g i z
    simp only [F, Frame.step_eval, outputExpr, Expr.eval, hext, external_encode, FusionFlags.frame_flag]
  · intro g i
    simp only [F, Frame.step_eval, outputExpr, Expr.eval, hst, stageFrame_encode]

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI

end
