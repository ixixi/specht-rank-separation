module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0090
public import OAI.Computability.BorderVNP.PlaneProof.S0097
public import OAI.Computability.BorderVNP.PlaneProof.S0095
public import OAI.Computability.BorderVNP.PlaneProof.S0051
public import Mathlib.FieldTheory.Finite.Valuation
public import OAI.Computability.BorderVNP.PlaneProof.S0081
public import OAI.Computability.BorderVNP.PlaneProof.S0040
public import OAI.Computability.BorderVNP.PlaneProof.S0013
public import OAI.Computability.BorderVNP.PlaneProof.S0094
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0096
public import OAI.Computability.BorderVNP.PlaneProof.S0098
public import OAI.Computability.BorderVNP.CrossingNormalization
public import OAI.Computability.BorderVNP.PlaneProof.S0043

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalPublicContraction

/-! # Publicly selected layouts and physical path tallies

The layout uses the actual conditional-moment cell-label scan and cable-order
offsets, at the rounded common capacity. A single fixed table is used in every
packet and every profile; the resulting path sum preserves formal parameters.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries MvPolynomial
open scoped Classical

set_option synthInstance.maxSize 768

variable {n d m b h K s D B : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] {A : Type} [Fintype A] [DecidableEq A]
variable {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param] [Fintype Gadget] [Field E]

/-- For a real packed network satisfying Lemma 8.2's numerical hypotheses,
the public wire intervals, cell labels and selected coordinate give the
team-owned path expansion with no free choice of an embedding or a label.
The tag addresses may identify equal table entries, while the counts preserve
every selected position with its prescribed address. -/
theorem public_value_eq_tallied_paths (N : Network D P bits) (cell : N.Site → Cell) [DecidableEq N.Edge]
    (recv : A → Cell) (dataWidth : A → ℕ) (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (hcs : cs.toFinset = Finset.univ) (hd : 0 < d) (hb : 0 < h*b)
    {W : ℝ} {M : ℕ} (budget : PackedLabelBudget N cell recv dataWidth W M (d^(n+1)))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : TableEntry n b h K s → Gadget) (values : Gadget → E) (valid : ValidTables (values ∘ pos))
    (words : PowerWords Team Param Gadget B N tags) (team : Fin d → Team) :
    let slot := publicPackedEmbedding N cell recv dataWidth ord cs hcs n d hd hb budget
    let label := publicPackedLabel N cell recv dataWidth cs n d hd
    let record := pathTag N cell slot tags x (fun _ => pos)
    let tally := pathTally slot tags x (fun _ => pos) words label team
    N.value (fun v r p => interpret values (tags v r p)) x =
      ∑ a ∈ Finset.univ.filter (fun a => record a ≠ 0), monomial (tally a).exponents ((tally a).coefficient values) := by
  intro slot label record tally
  exact value_eq_enumerated_tallies slot tags x (fun _ => pos) words label team values (fun _ => valid)
    inferInstance inferInstance

/-- All fields admit fixed physical cube tables at arbitrarily large block
widths, with the actual least-minimizing declaration satisfying (8.1) for
every selector path and every positive product alphabet. -/
theorem exists_physical_tables (E : Type*) [Field E] (n B : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ b h K s : ℕ, B ≤ h*b ∧ 0 < h*b ∧ 1 ≤ K ∧
      ∃ table : TableEntry n b h K s → E, ValidTables table ∧
        ∀ d blocks : ℕ, 0 < d → ∀ select : Packet n d blocks → Selector n K h,
          (cutWidth b s select (chosen b s select) : ℝ) +
            ∑ _p : Packet n d blocks,
              (VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤
            padded n d blocks (h*b) * (2/Real.sqrt (n+1) + (n+1)/d + η) := by
  obtain ⟨b, h, K, s, hB, hb, hK, hid, hbudget⟩ := exists_identity_with_chosen_budget E n B η hη
  obtain ⟨table, htable⟩ := exists_validTables_iff.mpr hid
  exact ⟨b, h, K, s, hB, hb, hK, table, htable, hbudget⟩

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueNumberedClosure

/-!
# Variable numbering before the border construction

Bijective renaming reorders the coefficient space, including all nonsquarefree
monomials, and reuses precisely the original shared arithmetic gates. It
therefore commutes with degree-component closure at the same gate budget.
This gives the §9.2 input directly from the border hypothesis for the signed
polynomial in paired variables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {V W K : Type*} [Field K]

private noncomputable def pullIndex (e : V ≃ W) (d : ℕ) (i : DegreeMonomial W d) : DegreeMonomial V d :=
  ⟨i.val.mapDomain e.symm, (Finsupp.degree_mapDomain _ _).trans i.property⟩

private theorem pull_coeff (e : V ≃ W) (d : ℕ) (P : MvPolynomial V K) (i : DegreeMonomial W d) :
    coeffVector d (rename e P) i = coeffVector d P (pullIndex e d i) := by
  have he : (i.val.mapDomain e.symm).mapDomain e = i.val := by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  change (rename e P).coeff i.val = P.coeff (i.val.mapDomain e.symm)
  simpa only [he] using coeff_rename_mapDomain e e.injective P (i.val.mapDomain e.symm)

/-- Reordering variables transports the affine image closure at the same gate count. -/
theorem geometricApprox_rename_equiv (e : V ≃ W) {d s : ℕ} {P : MvPolynomial V K}
    (h : geometricApprox d s P) : geometricApprox d s (rename e P) := by
  let f (i : DegreeMonomial W d) : MvPolynomial (DegreeMonomial V d) K := X (pullIndex e d i)
  have hc := imageClosure_polynomial h f
  unfold geometricApprox
  rw [show coeffVector d (rename e P) = (fun i => eval (coeffVector d P) (f i)) from
    funext fun i => (pull_coeff e d P i).trans (eval_X _).symm]
  refine imageClosure_mono ?_ hc
  rintro _ ⟨_, ⟨m, hm, c, rfl⟩, rfl⟩
  let proj : VPVNP.Projection K V W := fun i => .inl (e i)
  have hp : proj.hom = (rename (R := K) e).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [VPVNP.Projection.hom]
    · intro i
      simp [VPVNP.Projection.hom, proj]
  exact ⟨m, hm, c.subst proj id, by
    rw [VPVNP.Circuit.project_polynomial, hp]
    exact funext fun i => (pull_coeff e d c.polynomial i).trans (eval_X _).symm⟩

/-- Bijective numbering gives equivalent degree-component border approximations. -/
theorem borderApprox_rename_equiv_iff (e : V ≃ W) (d s : ℕ) (P : MvPolynomial V K) :
    BorderApprox d s (rename e P) ↔ BorderApprox d s P := by
  unfold BorderApprox
  rw [map_rename]
  constructor
  · intro h
    have h' := geometricApprox_rename_equiv e.symm h
    simpa only [rename_rename, Equiv.symm_comp_self, rename_id, AlgHom.id_apply] using h'
  · exact geometricApprox_rename_equiv e

/-- The full numbered-table closure needed to specialize the signed family. -/
theorem numbered_signed_tableClosure {F : Type*} [Field F] (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (h : BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1)))) :
    Int.castRingHom (AlgebraicClosure F) ∘ coeffVector (k+1) (rename e (Pstar (k+1))) ∈
      imageClosure (BranchSpecialization.polynomialImage
        (Branch.numberedTable (AlgebraicClosure F) (2*(k+1)) k s)) := by
  apply Branch.numbered_table_closure_of_borderApprox
  rw [map_rename, borderApprox_rename_equiv_iff]
  exact h

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchFieldEmbedding

/-!
# Embedding the advice-field parameter and its equations

The rational parameter field over a finite advice field embeds in the rational
parameter field over its algebraic closure by sending `t` to `t`. Substitution
of the generic parameter in the branch equations commutes with this embedding.
All polynomial expressions in the finite constants and a regular parameter
are regular for any valuation centered on the geometric component.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- Rational functions in the deformation parameter over the indicated coefficient field. -/
abbrev DeformationField (E : Type*) [Field E] := FractionRing (Polynomial E)

/-- Scalar extension of rational functions, fixing the deformation parameter. -/
noncomputable def deformationMap {E K : Type*} [Field E] [Field K] (f : E →+* K) :
    DeformationField E →+* DeformationField K :=
  IsFractionRing.lift (g := (algebraMap (Polynomial K) (DeformationField K)).comp
    (Polynomial.mapRingHom f)) ((IsFractionRing.injective (Polynomial K) (DeformationField K)).comp
    (Polynomial.map_injective f f.injective))

/-- The rational-function embedding acts on polynomials by ordinary coefficient extension. -/
theorem deformationMap_polynomial {E K : Type*} [Field E] [Field K] (f : E →+* K) (p : Polynomial E) :
    deformationMap f (algebraMap (Polynomial E) _ p) =
      algebraMap (Polynomial K) (DeformationField K) (p.map f) := by
  unfold deformationMap
  rw [IsFractionRing.lift_algebraMap]
  rfl

/-- The rational-function embedding agrees with the chosen embedding of constant fields. -/
theorem deformationMap_constant {E K : Type*} [Field E] [Field K] (f : E →+* K) (c : E) :
    deformationMap f (algebraMap E (DeformationField E) c) =
      algebraMap K (DeformationField K) (f c) := by
  rw [IsScalarTower.algebraMap_apply E (Polynomial E) (DeformationField E),
    deformationMap_polynomial, IsScalarTower.algebraMap_apply K (Polynomial K) (DeformationField K)]
  simp

/-- A row in variables `(X,t)` considered as a polynomial in `X` over `E(t)`. -/
noncomputable def genericRow {σ E : Type*} [Field E] :
    MvPolynomial (Option σ) E →+* MvPolynomial σ (DeformationField E) :=
  eval₂Hom (C.comp (algebraMap E (DeformationField E)))
    (fun o => o.elim (C (algebraMap (Polynomial E) (DeformationField E) Polynomial.X)) X)

/-- Mapping a generic row from `E(t)` to `K(t)` gives the identical row formed over `K`. -/
theorem genericRow_map {σ E K : Type*} [Field E] [Field K] (f : E →+* K)
    (p : MvPolynomial (Option σ) E) :
    map (deformationMap f) (genericRow p) = genericRow (map f p) := by
  have e : (map (σ := σ) (deformationMap f)).comp genericRow =
      genericRow.comp (map (σ := Option σ) f) := by
    apply ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, genericRow, eval₂Hom_C, map_C, deformationMap_constant]
    · intro i
      cases i <;> simp [genericRow, deformationMap_polynomial]
  exact RingHom.congr_fun e p

/-- A valuation ring contains the image of every element of a finite constant field. -/
theorem finite_constants_regular {E L : Type*} [Field E] [Finite E] [Field L]
    (f : E →+* L) (V : ValuationSubring L) (a : E) : f a ∈ V := by
  let := f.toAlgebra
  exact (V.valuation_le_one_iff _).mp (FiniteField.valuation_algebraMap_le_one V.valuation a)

/-- Over finite constants it suffices for the parameter to be regular in order to
obtain the inclusion of the entire polynomial parameter ring. -/
theorem polynomial_parameters_regular {E L : Type*} [Field E] [Finite E] [Field L]
    (i : Polynomial E →+* L) (V : ValuationSubring L) (ht : i Polynomial.X ∈ V) :
    ∀ a : Polynomial E, i a ∈ V := by
  intro a
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact V.toSubring.add_mem hp hq
  | monomial n e =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact V.toSubring.mul_mem (finite_constants_regular (i.comp Polynomial.C) V e) (V.toSubring.pow_mem ht _)

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchWeightedAffineEquation

/-! # Reading the actual weighted affine equations

The affine equations produced from the finite graph cut can be evaluated using one
weighted table evaluation, a stored offset, and at most `h + 1` chart coordinates.
The formula is a polynomial identity and remains valid at a zero chart denominator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I E R : Type*} [Field E] [Field R] [Fintype I] {m : ℕ}

/-- Weighted offset from all prescribed coefficients and pinned parameter coordinates. -/
noncomputable def weightedOffset (c : I → E) (s : Finset (Fin (m+1))) (p : Fin (m+1) → E)
    (e : I → ℕ) (B : ℕ) (a : E) : E :=
  ∑ i, c i * a^e i + ∑ j : s, p j.val * a^(residualExponent e B s (.inr j))

omit [Fintype I] in
private theorem affineSlice_generic (Y : I → MvPolynomial (Fin m) E) (k : Option (Fin m))
    (r : MvPolynomial (Option (Fin m) ⊕ I) E) (hd : r.totalDegree ≤ 1) :
    algebraMap _ (ParameterField (Fin m) E) (affineSlice Y k r) =
      aeval (graphValues Y k) r * algebraMap _ _ (affineChartDen (K := E) k) := by
  let inc := algebraMap (MvPolynomial (Fin m) E) (ParameterField (Fin m) E)
  have hu (j : Option (Fin m)) : inc (affineChartDen j) = homogeneousParameters (Fin m) E j := by
    cases j <;> simp [inc, affineChartDen, homogeneousParameters]
  have hn : inc (affineChartDen k) ≠ 0 := by
    apply (map_ne_zero_iff inc (IsFractionRing.injective _ _)).mpr
    cases k <;> simp [affineChartDen]
  have he (j) : graphValues Y k j * inc (affineChartDen k) = inc (affineGraphNums Y k j) := by
    cases j with
    | inl l =>
      change _ / _ * inc (affineChartDen k) = inc (affineChartDen l)
      rw [← hu, ← hu, div_mul_cancel₀ _ hn]
    | inr i =>
      change inc (eval₂Hom C Y (X i)) * _ = inc (Y i * _)
      rw [eval₂Hom_X', map_mul]
  rw [← eval_affineParameter, affineSlice, eval_clearedSubstitution _ (graphValues Y k) _ _
    (fun i => by simpa only [eval_affineParameter] using he i) _ hd, pow_one, eval_affineParameter]

/-- An equality of formal polynomials gives the compact affine numerator of the actual
weighted graph slice. In particular it holds at all points off and on the chart boundary. -/
theorem affineSlice_weighted (Y : I → MvPolynomial (Fin m) E) (k : Option (Fin m))
    (c : I → E) (s : Finset (Fin (m+1))) (p : Fin (m+1) → E)
    (e : I → ℕ) (B : ℕ) (a : E) :
    affineSlice Y k (graphSliceRow c s p e B a) =
      affineChartDen k * ((∑ i, Y i * C (a^e i)) - C (weightedOffset c s p e B a)) +
      ∑ j : s, affineChartDen ((_root_.finSuccEquiv m) j.val) * C (a^(residualExponent e B s (.inr j))) := by
  classical
  let inc := algebraMap (MvPolynomial (Fin m) E) (ParameterField (Fin m) E)
  let emb := algebraMap E (ParameterField (Fin m) E)
  let den := affineChartDen (K := E) k
  have hconst (u) : inc (C u) = emb u := (IsScalarTower.algebraMap_apply E (MvPolynomial (Fin m) E) _ u).symm
  have ho (i : I) : graphValues Y k (.inr i) = inc (Y i) := by
    change inc (eval₂Hom C Y (X i)) = _
    rw [eval₂Hom_X']
  have hu (j : Option (Fin m)) : inc (affineChartDen j) = homogeneousParameters (Fin m) E j := by
    cases j <;> simp [inc, affineChartDen, homogeneousParameters]
  have hn : inc den ≠ 0 := by
    apply (map_ne_zero_iff inc (IsFractionRing.injective _ _)).mpr
    cases k <;> simp [den, affineChartDen]
  have hp (l : Option (Fin m)) : graphValues Y k (.inl l) * inc den = inc (affineChartDen l) := by
    change _ / _ * inc den = _
    rw [← hu, ← hu, div_mul_cancel₀ _ hn]
  apply IsFractionRing.injective (MvPolynomial (Fin m) E) (ParameterField (Fin m) E)
  change inc _ = inc _
  rw [show inc (affineSlice Y k (graphSliceRow c s p e B a)) =
    aeval (graphValues Y k) (graphSliceRow c s p e B a) * inc den from
      affineSlice_generic Y k _ (graphSliceRow_degree ..)]
  simp only [graphSliceRow, map_sum, map_mul, aeval_C, Fintype.sum_sum_type, fiberResiduals, Sum.elim_inl,
    Sum.elim_inr, map_sub, aeval_X, ho, weightedOffset, hconst, map_add, add_mul, Finset.sum_mul,
    mul_sub, Finset.mul_sum, residualExponent, mul_add]
  have hrow (j : s) (u : ParameterField (Fin m) E) :
      graphValues Y k (.inl ((_root_.finSuccEquiv m) j.val)) * u * inc den =
        inc (affineChartDen ((_root_.finSuccEquiv m) j.val)) * u := by
    rw [mul_right_comm, hp]
  simp only [sub_mul, Finset.sum_sub_distrib, hrow]
  dsimp only [den, emb]
  ring_nf
  have ht (i : I) : inc (Y i) * algebraMap E (ParameterField (Fin m) E) (a^e i) * inc (affineChartDen k) =
      inc (affineChartDen k) * inc (Y i) * algebraMap E (ParameterField (Fin m) E) (a^e i) := by ring
  simp_rw [ht]
  ring

/-- Division-free reader for the exact advice-field equation, including every input
where the chart denominator vanishes. The first sum is the single weighted table
evaluation and the offset is an advice scalar. -/
theorem eval_weighted_affineEquation (f : E →+* R) (Y : I → MvPolynomial (Fin m) E) (k : Option (Fin m))
    (c : I → E) (s : Finset (Fin (m+1))) (p : Fin (m+1) → E)
    (e : I → ℕ) (B : ℕ) (a v : Fin m → E) (i : Fin m) (t : R) (x : Fin m → R) :
    let value := eval₂Hom f x
    let den := value (affineChartDen (K := E) k)
    eval₂Hom f (fun o : Option (Fin m) => o.elim t x)
      (affineEquation Y k (fun j => graphSliceRow c s p e B (a j)) v i) =
      den * ((∑ j, value (Y j) * (f (a i))^(e j)) - f (weightedOffset c s p e B (a i))) +
      (∑ j : s, value (affineChartDen ((_root_.finSuccEquiv m) j.val)) * (f (a i))^(residualExponent e B s (.inr j))) +
      t * (value (affineChartNum k i) - f (v i) * den) := by
  intro value den
  have ev (r : MvPolynomial (Fin m) E) : eval₂Hom f (fun o : Option (Fin m) => o.elim t x)
      (rename some r) = value r := by rw [coe_eval₂Hom, eval₂_rename]; rfl
  simp only [affineEquation, map_add, map_mul, ev, eval₂Hom_X', Option.elim_none, affineSlice_weighted,
    map_sub, map_sum, eval₂Hom_C, map_pow, den, value]

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCellCapacity

/-! # Compact bank size is charged to the actual incident records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)

private theorem filter_sum {A : Type*} [Fintype A] (p : A → Prop) (f : A → ℕ) :
    (∑ t : {t // p t}, f t.val) = ∑ t, if p t then f t else 0 := by
  rw [← sum_filter, sum_subtype (p := p) _ (fun _ => by simp) f]

/-- Summing both endpoint widths counts every internal wire twice and every crossing
endpoint once. All attached port widths occur once. -/
theorem incidence_width :
    guessedSize N cell c + suppliedSize N cell c + guessedSize N cell c =
    testedWidth N.width (fun e => cell (N.src e) = c) +
    testedWidth N.width (fun e => cell (N.dst e) = c) +
    testedWidth bits (fun p => cell (N.attach p) = c) := by
  have inside : guessedSize N cell c = ∑ e : N.Edge,
      if cell (N.src e) = c ∧ cell (N.dst e) = c then N.width e else 0 := by
    unfold guessedSize
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro e he
      simp only [Set.mem_range,Subtype.exists,exists_prop,exists_eq_right] at he
      simp [he]
    · intro e
      simp [e.property]
  have crossing : (∑ e : Boundary N cell c, N.width e.val.val) = ∑ e : N.Edge,
      if cell (N.src e) ≠ cell (N.dst e) ∧ (cell (N.src e) = c ∨ cell (N.dst e) = c) then N.width e else 0 := by
    apply Fintype.sum_of_injective (fun e : Boundary N cell c => e.val.val) (Subtype.val_injective.comp Subtype.val_injective)
    · intro e he
      have hn : ¬(cell (N.src e) ≠ cell (N.dst e) ∧ (cell (N.src e) = c ∨ cell (N.dst e) = c)) :=
        fun h => he ⟨⟨⟨e,h.1⟩,h.2⟩,rfl⟩
      simp [hn]
    · intro e
      simp [e.val.property,e.property]
  unfold suppliedSize testedWidth
  simp only [inside,Fintype.sum_sum_type,suppliedWidth,Sum.elim_inl,Sum.elim_inr]
  have portEq := filter_sum (fun p => cell (N.attach p) = c) bits
  rw [crossing,portEq]
  have point (e : N.Edge) :
      (if cell (N.src e) = c ∧ cell (N.dst e) = c then N.width e else 0) +
      (if cell (N.src e) ≠ cell (N.dst e) ∧ (cell (N.src e) = c ∨ cell (N.dst e) = c) then N.width e else 0) +
      (if cell (N.src e) = c ∧ cell (N.dst e) = c then N.width e else 0) =
      (if cell (N.src e) = c then N.width e else 0) + (if cell (N.dst e) = c then N.width e else 0) := by
    by_cases hs : cell (N.src e) = c <;> by_cases hd : cell (N.dst e) = c <;>
      by_cases he : cell (N.src e) = cell (N.dst e) <;> simp_all
  have heq := congrArg (fun f : N.Edge → ℕ => ∑ e, f e) (funext point)
  simp only [sum_add_distrib] at heq
  omega

private theorem mono {A : Type*} [Fintype A] (f : A → ℕ) (p : A → Prop) :
    testedWidth f p ≤ testedWidth (fun x => recordCost true (f x)) p := by
  unfold testedWidth
  apply sum_le_sum
  intro x _
  by_cases h : p x <;> simp [h,recordCost]


/-- All canonical wire and supplied bits fit in the paper's local expanded record count. -/
theorem wireCapacity_le (prior payload : N.Site → ℕ) :
    guessedSize N cell c + suppliedSize N cell c ≤
      localRecords N true prior payload (fun v => cell v = c) := by
  have hs := mono N.width (fun e => cell (N.src e) = c)
  have hd := mono N.width (fun e => cell (N.dst e) = c)
  have hp := mono bits (fun p => cell (N.attach p) = c)
  have he := incidence_width N cell c
  unfold localRecords
  dsimp only
  omega

omit [Fintype P] in
/-- Site staging uses exactly the sum of the required widths on the owning cell. -/
theorem siteSize_eq (aux : N.Site → ℕ) : siteSize N cell c aux = testedWidth aux (fun v => cell v = c) :=
  filter_sum _ _

end Packing.CellAddresses

namespace Packing.CellAddresses

open Crossing Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)

/-- The sum of per-site staging costs in a cell is controlled by the sum of
the original physical charges in that cell. -/
theorem stagedCapacity_le (aux prior payload : N.Site → ℕ) (K : ℕ)
    (stage : ∀ v, aux v ≤ K*localRecords N true prior payload (fun u => u = v)) :
    guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c ≤
      (K+1)*localRecords N true prior payload (fun v => cell v = c) := by
  let sites := univ.filter (fun v : N.Site => cell v = c)
  have cost := localRecords_near N true prior payload id sites
  have same : (fun u : N.Site => id u ∈ sites) = (fun u => cell u = c) := by
    funext u; apply propext; simp [sites]
  rw [same] at cost
  simp only [id_eq] at cost
  have ha : siteSize N cell c aux = ∑ v ∈ sites, aux v := by
    rw [siteSize_eq,testedWidth,←sum_filter]
  have hb := sum_le_sum (s := sites) (fun v _ => stage v)
  rw [← mul_sum,← cost,← ha] at hb
  have hw := wireCapacity_le N cell c prior payload
  rw [Nat.add_mul,one_mul]
  omega

end Packing.CellAddresses

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDirectoryISA

/-! # Fixed team instruction table for the Section 7.3 delivery directory

The output pointer comes from frame word 8. The frame's words 64–70 hold the private and
live placement-table bases, bottom bundle/site count, site count, site block width, padded
description width and presence of the additional pin field. The preceding placement stage
writes two words per table entry, the final cell and the start of the slot range within its bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA

/-- Load public layout words and compute the row-major loop dimensions. Register 19
counts candidates, 20 is the next output word, and 21 retains the start of the output. -/
def setup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 2,
  readFrame 3 62 63 1, readFrame 4 62 63 2, readFrame 5 62 63 3, readFrame 6 62 63 4,
  readFrame 7 62 63 67, readFrame 8 62 63 68, readFrame 9 62 63 69,
  readFrame 10 62 63 70, .binary .add 10 10 1,
  readFrame 11 62 63 64, readFrame 12 62 63 65, readFrame 13 62 63 66,
  .binary .mul 13 13 2, .binary .div 14 5 8, .binary .add 14 14 2,
  .binary .div 15 5 2, .binary .sub 17 3 1, .binary .mul 17 17 6,
  .binary .mul 16 10 5, .binary .add 16 16 17, .binary .add 17 5 17,
  .binary .mul 18 3 4, .binary .mul 18 18 10, .binary .mul 18 18 14, .binary .add 18 13 18,
  .copy 19 0, readFrame 21 62 63 8, .copy 20 21]

/-- Compute the overlap of one source field and one uniform block. The inputs 22–25
are the source start, source width, block width and candidate block step. The outputs
26, 27, 28 and 38 hold the absolute block number, block start, overlap start and width. -/
def intersection : Code := .block [
  .binary .div 26 22 24, .binary .add 26 26 25, .binary .mul 27 26 24,
  .ifLt 22 27 (.copy 28 27) (.copy 28 22),
  .binary .add 29 22 23, .binary .add 30 27 24,
  .ifLt 30 29 (.copy 29 30) .nop,
  .ifLt 29 28 (.copy 38 0) (.binary .sub 38 29 28)]

/-- Fetch a two-word placement. Register 31 holds the placement index and the
two results are delivered to the cell and destination-start registers 36 and 37. -/
def getPlacement (base : Reg) : Code := .block [
  .binary .mul 39 31 2, .binary .add 39 base 39, .load 36 39,
  .binary .add 39 39 1, .load 37 39]

/-- One private candidate addresses a suffix of a live literal. The first bit delivered
is the overlap start relative to the physical processor tail. -/
def privateCandidate : Code := .block [
  .binary .div 31 19 2, .binary .mod 25 19 2, .binary .mul 22 31 9,
  .copy 23 9, .copy 24 15, intersection,
  .binary .div 32 26 4, .binary .mod 33 26 4, .copy 34 0,
  .binary .sub 35 5 15, .binary .sub 40 28 27, .binary .add 35 35 40,
  getPlacement 11, .binary .sub 40 28 22, .binary .add 37 37 40]

/-- One live-field candidate transports a consecutive range from the actual literal
or pinned-field source to the correct occurrence of the initial site block. -/
def liveCandidate : Code := .block [
  .binary .sub 41 19 13, .binary .div 42 41 14, .binary .mod 25 41 14,
  .binary .div 43 42 10, .binary .div 32 43 4, .binary .mod 33 43 4,
  .binary .mod 34 42 10, .binary .mul 22 33 16, .binary .mul 41 34 17,
  .binary .add 22 22 41, .copy 23 5, .copy 24 8, intersection,
  .binary .sub 35 28 22, .binary .mul 31 32 7, .binary .add 31 31 26,
  getPlacement 12, .binary .sub 40 28 27, .binary .add 37 37 40]

/-- Seven consecutive output words are calculated in registers 32–38. -/
def candidate : Code := .ifLt 19 13 privateCandidate liveCandidate

/-- Store a list of source registers at consecutive word addresses, advancing the cursor
once after every store. The emitted instruction sequence has fixed length. -/
def pushWords : List Reg → Code
  | [] => .nop
  | r :: rs => .seq (.store 20 r) (.seq (.binary .add 20 20 1) (pushWords rs))

/-- Emit a candidate if and only if it contains at least one bit, then advance to the
next candidate. -/
def rowStep : Code := .block [
  candidate, .ifLt 0 38 (pushWords [32,33,34,35,36,37,38]) .nop,
  .binary .add 19 19 1]

/-- Compute the output row count and the address of frame word nine. -/
def finishCalc : Code := .block [.binary .sub 40 20 21,.constant 41 7,.binary .div 40 40 41,
  .publicWord 62 0,.constant 63 9,.binary .add 62 62 63]

/-- Store the populated row count in frame word 9 using the displacement of the
seven-word-aligned output cursor. -/
def finish : Code := .seq finishCalc (.store 62 40)

/-- The complete length-independent assembly fragment generating private, literal and
extra pinned-field demands from the reconstructed placements. -/
def program : Code := .block [setup, .whileLt 19 18 rowStep, finish]

/-- The delivery directory makes no guesses and calls no private subroutine. -/
theorem deterministic : program.deterministic = true := by decide

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyRAMCompare

/-! # Native check of the team's claimed subtotal row

Each check reads the claimed broadcast word and the independently accumulated local
counter. It advances both pointers exactly once on equality and rejects on disagreement.
Neither the instruction table nor the number of registers depends on the array length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- The current local word and the corresponding proposed broadcast word. -/
def readPair : Code := .block [.load 54 48, .load 55 50]

/-- Advance the local and broadcast cursors. Register 63 holds one. -/
def advancePair : Code := .block [.binary .add 48 48 63, .binary .add 50 50 63]

/-- One pair of word probes, followed by the equality guard. -/
def checkPair : Code := .seq readPair (.ifEq 54 55 advancePair .reject)

/-- Compare a contiguous local counter array to the team's row in the shared broadcast.
Registers 48,49 are the start and end of the local array, and 50 is the broadcast cursor. -/
def verifyRow : Code := .whileLt 48 49 checkPair

private theorem readPair_effect (s : Bank w) (m : Memory w) :
    let e := effect false s m readPair
    e.bank 54 = m (s 48).val ∧ e.bank 55 = m (s 50).val ∧
    e.bank 48 = s 48 ∧ e.bank 49 = s 49 ∧ e.bank 50 = s 50 ∧ e.bank 63 = s 63 ∧
    e.mem = m ∧ TraceOK e.trace [] 2 := by
  simp [readPair, effect, Code.block, TraceOK, Function.update]

private theorem advancePair_effect (s : Bank w) (m : Memory w) :
    let e := effect false s m advancePair
    e.bank 48 = s 48 + s 63 ∧ e.bank 49 = s 49 ∧ e.bank 50 = s 50 + s 63 ∧
    e.bank 63 = s 63 ∧ e.mem = m ∧ TraceOK e.trace [] 2 := by
  simp [advancePair, effect, Code.block, BinaryOp.eval, TraceOK, tick, Function.update]

private theorem checkPair_runs (s : Bank w) (m : Memory w) (hc : m (s 48).val = m (s 50).val) :
    ∃ es t, Runs pub macros checkPair s m es t m ∧ TraceOK es [] 5 ∧
      t 48 = s 48+s 63 ∧ t 49 = s 49 ∧ t 50 = s 50+s 63 ∧ t 63 = s 63 := by
  let e := effect false s m readPair
  let a := effect false e.bank m advancePair
  obtain ⟨h54,h55,h48,h49,h50,h63,hem,hTrace⟩ := readPair_effect s m
  obtain ⟨ha48,ha49,ha50,ha63,ham,haTrace⟩ := advancePair_effect e.bank m
  change e.mem = m at hem
  change a.mem = m at ham
  have read := effect_runs pub macros false s m readPair (by decide)
  change Runs pub macros readPair s m e.trace e.bank e.mem at read
  rw [hem] at read
  have inc := effect_runs pub macros false e.bank m advancePair (by decide)
  change Runs pub macros advancePair e.bank m a.trace a.bank a.mem at inc
  rw [ham] at inc
  have heq : e.bank 54 = e.bank 55 := h54.trans (hc.trans h55.symm)
  refine ⟨_,_, .seq read (.ifEq (by simpa only [heq, ite_true] using inc)), ?_, ?_⟩
  · simpa using hTrace.append haTrace.cons_tick
  · exact ⟨ha48.trans (congrArg₂ (·+·) h48 h63), ha49.trans h49,
      ha50.trans (congrArg₂ (·+·) h50 h63), ha63.trans h63⟩

/-- Equal arrays give an actual native returning path. Six ticks per coordinate suffice,
plus the final loop test. The check performs no guesses or stores. -/
theorem verifyRow_runs (len localAddr claimAddr : ℕ) (s : Bank w) (m : Memory w)
    (hlocal : localAddr+len < 2^w) (hclaim : claimAddr+len < 2^w)
    (hs : s 48 = word w localAddr) (he : s 49 = word w (localAddr+len))
    (hclaimreg : s 50 = word w claimAddr) (hone : s 63 = 1)
    (hmatch : ∀ i < len, m (localAddr+i) = m (claimAddr+i)) :
    ∃ es t, Runs pub macros verifyRow s m es t m ∧ TraceOK es [] (6*len+1) ∧
      t 48 = word w (localAddr+len) ∧ t 49 = s 49 ∧ t 50 = word w (claimAddr+len) ∧ t 63 = 1 := by
  induction len generalizing s localAddr claimAddr with
  | zero =>
    refine ⟨_,_, .whileDone (by rw [hs,he]; simp), ?_, ?_⟩
    · simp [TraceOK, tick]
    · exact ⟨hs, rfl, hclaimreg, hone⟩
  | succ len ih =>
    have hguard : s 48 < s 49 := by
      change (s 48).val < (s 49).val
      rw [hs,he,word_val _ _ (by omega),word_val _ _ hlocal]; omega
    have hm : m (s 48).val = m (s 50).val := by
      rw [hs,hclaimreg,word_val _ _ (by omega),word_val _ _ (by omega)]
      simpa using hmatch 0 (by omega)
    obtain ⟨es,t,hr,ht,h48,h49,h50,h63⟩ := checkPair_runs (pub := pub) (macros := macros) s m hm
    have h48' : t 48 = word w (localAddr+1) := by rw [h48,hs,hone,word_add,word_one]
    have h50' : t 50 = word w (claimAddr+1) := by rw [h50,hclaimreg,hone,word_add,word_one]
    obtain ⟨tail,z,hr',ht',hz48,hz49,hz50,hz63⟩ :=
      ih (localAddr+1) (claimAddr+1) t (by omega) (by omega) h48'
        (by rw [h49,he]; congr 1; omega) h50' (h63.trans hone)
        (fun i hi => by simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hmatch (i+1) (by omega))
    refine ⟨_,_,.whileStep hguard hr hr', ?_, ?_⟩
    · rw [show 6*(len+1)+1 = (5+(6*len+1))+1 by omega]
      exact (ht.append ht').cons_tick
    · refine ⟨?_, hz49.trans h49, ?_, hz63⟩
      · rw [hz48]; congr 1; omega
      · rw [hz50]; congr 1; omega

private theorem checkPair_necessary {s t : Bank w} {m mt : Memory w} {es}
    (hr : Runs pub macros checkPair s m es t mt) : m (s 48).val = m (s 50).val := by
  unfold checkPair at hr
  cases hr with
  | atom ha _ _ => cases ha
  | seq pre post =>
    let e := effect false s m readPair
    have he := effect_runs pub macros false s m readPair (by decide)
    obtain ⟨_, hbank, _⟩ := he.unique_of_deterministic (by decide) pre
    rw [← hbank] at post
    cases post with
    | atom ha _ _ => cases ha
    | ifEq run =>
      obtain ⟨h54,h55,_⟩ := readPair_effect s m
      by_contra hbad
      have hne : e.bank 54 ≠ e.bank 55 := fun eq => hbad (h54.symm.trans (eq.trans h55))
      rw [ite_eq_right hne] at run
      cases run with | atom ha _ _ => cases ha

/-- A normally returning check forces equality at every physical word.
The assertion holds for arbitrary claimed words and every genuine trace. -/
theorem verifyRow_sound (len localAddr claimAddr : ℕ) (s : Bank w) (m : Memory w)
    (hlocal : localAddr+len < 2^w) (hclaim : claimAddr+len < 2^w)
    (hs : s 48 = word w localAddr) (he : s 49 = word w (localAddr+len))
    (hclaimreg : s 50 = word w claimAddr) (hone : s 63 = 1)
    {t mt es} (hr : Runs pub macros verifyRow s m es t mt) :
    ∀ i < len, m (localAddr+i) = m (claimAddr+i) := by
  induction len generalizing s localAddr claimAddr es with
  | zero => exact fun i hi => (Nat.not_lt_zero i hi).elim
  | succ len ih =>
    have hguard : s 48 < s 49 := by
      change (s 48).val < (s 49).val
      rw [hs,he,word_val _ _ (by omega),word_val _ _ hlocal]; omega
    unfold verifyRow at hr
    cases hr with
    | atom ha _ _ => cases ha
    | whileDone hg => contradiction
    | whileStep _ step loop =>
      have hm := checkPair_necessary step
      obtain ⟨fs,v,run,_,h48,h49,h50,h63⟩ := checkPair_runs (pub := pub) (macros := macros) s m hm
      obtain ⟨_, rfl, rfl⟩ := run.unique_of_deterministic (by decide) step
      intro i hi
      cases i with
      | zero => simpa [hs, hclaimreg, word_val _ _ (show localAddr < 2^w by omega),
          word_val _ _ (show claimAddr < 2^w by omega)] using hm
      | succ i =>
        have hx := ih (localAddr+1) (claimAddr+1) v (by omega) (by omega)
          (by rw [h48,hs,hone,word_add,word_one]) (by rw [h49,he]; congr 1; omega)
          (by rw [h50,hclaimreg,hone,word_add,word_one]) (h63.trans hone) loop i (by omega)
        simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hx

/-- Every row check has at most one execution, including the old words at all probes. -/
theorem verifyRow_unique {s t u : Bank w} {m mt mu : Memory w} {es fs}
    (a : Runs pub macros verifyRow s m es t mt) (b : Runs pub macros verifyRow s m fs u mu) :
    es = fs ∧ t = u ∧ mt = mu := a.unique_of_deterministic (by decide) b

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenSeedDescriptorBank

/-!
# Capacity of local bank slices for repeated interval records

A cable name identifies the record. Bit lookups use the bank addresses of
the owning cell. Restricting an existing rectangular port to any selected
interval preserves the cell's address bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing CellSparse

/-- Every copy and lane of a rectangular port lies in the given cell's local bit bank. -/
def FitsBank (capacity copies width : ℕ) (p : Port) : Prop :=
  ∀ copy < copies, ∀ lane < width, p.atBit copy lane < capacity

/-- A single upper-endpoint test suffices for a nonempty repeated, strided port. -/
theorem fitsBank_iff (capacity copies width : ℕ) (p : Port) :
    FitsBank capacity copies width p ↔ copies = 0 ∨ width = 0 ∨
      p.atBit (copies-1) (width-1) < capacity := by
  constructor
  · intro h
    by_cases hc : copies = 0
    · exact Or.inl hc
    by_cases hw : width = 0
    · exact Or.inr (Or.inl hw)
    exact Or.inr (Or.inr (h _ (by omega) _ (by omega)))
  · rintro (rfl | rfl | hend) copy hc lane hl
    · omega
    · omega
    · apply lt_of_le_of_lt _ hend
      unfold Port.atBit
      gcongr <;> omega

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- Both sides of the sparse concatenation row stay in their owning cell's bank whenever the
original full cable port and the common terminal-word port fit there. -/
theorem concatRow_fits (binName : A → ℕ) (positive : N.Edge → Bool) (a : A) (d : Fin D)
    (e : {e : N.Edge // bin e = some (perm d a)}) (capacity copies : ℕ) (old terminal : Port)
    (ho : FitsBank capacity copies (N.width e.val) old)
    (ht : FitsBank capacity copies (blocks N bin perm m a * m) terminal) :
    let desc := descriptor N bin perm m binName e (some (d,true))
    FitsBank capacity copies desc.span (desc.oldPort old) ∧
      FitsBank capacity copies desc.span (desc.terminalPort terminal) := by
  dsimp only
  have hw := descriptor_width N bin perm m binName e (some (d,true))
  constructor <;> intro copy hc lane hl
  · let k : Fin ((layout N bin perm m).width (e.val,some (d,true))) := ⟨lane,hl.trans_eq hw.symm⟩
    exact (oldPort_atBit N bin perm m binName e (some (d,true)) old copy k).trans_lt
      (ho copy hc _ (N.bandOrder (label N bin perm m) e.val (some (d,true)) k).val.isLt)
  · let k : Fin ((layout N bin perm m).width (e.val,some (d,true))) := ⟨lane,hl.trans_eq hw.symm⟩
    exact (terminalPort_atBit N bin perm m binName positive a d e terminal copy k).trans_lt
      (ht copy hc _ ((bundle N bin perm m positive a).order d ⟨prefixEdge N bin perm m a d e,k⟩).isLt)

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISALoops

/-!
# Counted loops in the finite word evaluator

The converse invariant applies even when the loop body has rejecting branches.
Every successful loop history satisfies the checked exit condition.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Any returned history of a loop preserves every invariant preserved by
successful body executions and leaves its actual guard false. -/
theorem Runs.while_invariant {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt)
    (cursor bound : Reg) (body : Code) (Inv : Bank w → Memory w → Prop)
    (step : ∀ {s m es t mt}, Inv s m → s cursor < s bound →
      Runs pub macros body s m es t mt → Inv t mt)
    (same : c = .whileLt cursor bound body) (init : Inv s m) :
    Inv t mt ∧ ¬ t cursor < t bound := by
  induction run with
  | atom ha _ _ => subst same; cases ha
  | seq | ifEq | ifLt | choose => contradiction
  | whileDone guard => cases same; exact ⟨init,guard⟩
  | whileStep guard first loop ih₁ ih₂ =>
    cases same
    exact ih₂ rfl (step init guard first)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAChecked

/-! # Reflection of read-only arithmetic and rejecting guards -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Erase only rejecting checks in the arithmetic-fit test. The original
fragment still executes its rejection instructions. -/
def Code.relaxReject : Code → Code
  | .reject => .nop
  | .seq a b => .seq a.relaxReject b.relaxReject
  | .ifEq x y a b => .ifEq x y a.relaxReject b.relaxReject
  | .ifLt x y a b => .ifLt x y a.relaxReject b.relaxReject
  | c => c

/-- Erasing a guard leaves the register updates of the natural evaluator unchanged. -/
theorem Code.evalNat_relaxReject (c : Code) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    c.relaxReject.evalNat pub mem s = c.evalNat pub mem s := by
  induction c generalizing s <;> simp_all [Code.relaxReject, Code.evalNat]

/-- Successful executions of a fitted read-only fragment pass its actual
rejecting guards. The registers at every later guard are the registers reached
by the earlier physical instructions. -/
theorem Runs.checked {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt) (det : c.deterministic = true)
    (fit : c.relaxReject.safeReadOnly w (readings pub) (readings m) (readings s)) :
    c.safeReadOnly w (readings pub) (readings m) (readings s) := by
  induction run with
  | @atom c s m a t sg bs atomic _ _ =>
    cases c <;> try contradiction
    all_goals exact fit
  | @seq a b s m es u mu fs t mt first second ih₁ ih₂ =>
    obtain ⟨da,db⟩ := Bool.and_eq_true_iff.mp det
    have h₁ := ih₁ da fit.1
    obtain ⟨gs,z,rz,_,hz⟩ := a.runReadOnly pub macros m s h₁
    obtain ⟨_,rfl,rfl⟩ := first.unique_of_deterministic da rz
    have h₂ := fit.2
    rw [Code.evalNat_relaxReject, ← hz] at h₂
    exact ⟨h₁,hz ▸ ih₂ db h₂⟩
  | @ifEq x y a b s m es t mt branch ih =>
    obtain ⟨da,db⟩ := Bool.and_eq_true_iff.mp det
    by_cases h : s x = s y
    · have hn : readings s x = readings s y := congrArg Fin.val h
      simp only [h, ite_true] at ih
      simp only [Code.safeReadOnly, hn, ite_true]
      apply ih da
      simpa only [Code.relaxReject, Code.safeReadOnly, hn, ite_true] using fit
    · have hn : readings s x ≠ readings s y := fun e => h (Fin.ext e)
      simp only [h, ite_false] at ih
      simp only [Code.safeReadOnly, hn, ite_false]
      apply ih db
      simpa only [Code.relaxReject, Code.safeReadOnly, hn, ite_false] using fit
  | @ifLt x y a b s m es t mt branch ih =>
    obtain ⟨da,db⟩ := Bool.and_eq_true_iff.mp det
    by_cases h : s x < s y
    · have hn : readings s x < readings s y := h
      simp only [h, ite_true] at ih
      simp only [Code.safeReadOnly, hn, ite_true]
      apply ih da
      simpa only [Code.relaxReject, Code.safeReadOnly, hn, ite_true] using fit
    · have hn : ¬ readings s x < readings s y := h
      simp only [h, ite_false] at ih
      simp only [Code.safeReadOnly, hn, ite_false]
      apply ih db
      simpa only [Code.relaxReject, Code.safeReadOnly, hn, ite_false] using fit
  | choose | whileDone | whileStep => exact fit.elim

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RateCrossing

/-! # The actual shortening argument at the quantitative rate

The signed coefficient queries and the paid crossing come from the gate and
projection constructions in §4. For each ground characteristic only the
stretch implication of Theorem 3.2 is needed in the deduction below. Its
exponent is allowed to depend on the individual identity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Rate

open Filter BorderVNP.Crossing MvPolynomial
universe u

/-- The border stretch assertion of §3 for the algebraic closure of a prime field.
The wire configuration, widths and tables are all part of the paid identity. -/
def PrimeFieldStretch (K : Type) [Field K] : Prop :=
  ∀ D ≥ 2, ∀ m > 0, Nonempty (PaidIdentity (AlgebraicClosure K) D m) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^ε) ≤
      borderSize n (map (Int.castRingHom (AlgebraicClosure K)) (Pstar n))

/-- A single absolute rate constant works for all characteristics satisfying §3.2.
Every exceptional length is tested using the actual degree-projected image closure
and yields the concrete signed-table shortening of §4. -/
theorem absolute_ground_rate :
    ∃ c : ℝ, 0 < c ∧ ∀ (K : Type) [Field K], PrimeFieldStretch K →
      ∀ᶠ n : ℕ in atTop, rate c n ≤ borderSize n (map (Int.castRingHom K) (Pstar n)) := by
  obtain ⟨c₁, hc₁, _, hcross⟩ := exists_width_paidIdentity_of_small_approximation.{0}
  let c₀ : ℝ := 1/100
  let c₂ : ℝ := 1/100
  let c := crossingConstant c₀ c₁ c₂
  have h₀ : 0 < c₀ := by norm_num [c₀]
  have h₂ : 0 < c₂ := by norm_num [c₂]
  have hall := hcross c₀ h₀ (by norm_num [c₀])
  have perField (K : Type) [Field K] (hK : PrimeFieldStretch K) :
      ∀ᶠ n : ℕ in atTop, rate c n ≤ borderSize n (map (Int.castRingHom K) (Pstar n)) := by
    let s (n : ℕ) := borderSize n (map (Int.castRingHom K) (Pstar n))
    apply eventual_rate_of_single_shortening h₀ hc₁ h₂ s (HasProfileShortening (AlgebraicClosure K))
    · filter_upwards [hall] with n hsmall
      intro hn
      have ha := borderSize_spec n (map (Int.castRingHom K) (Pstar n))
      have he : (algebraMap K (AlgebraicClosure K)).comp (Int.castRingHom K) =
        Int.castRingHom (AlgebraicClosure K) := Subsingleton.elim ..
      simp only [BorderApprox, MvPolynomial.map_map, he] at ha
      obtain ⟨hd,t,ht,hpaid⟩ := hsmall (AlgebraicClosure K) (s n) hn ha
      exact (hasProfileShortening_iff_paid _).mpr ⟨_,hd,_,ht,hpaid⟩
    · intro hs
      obtain ⟨D,hD,m,hm,hi⟩ := (hasProfileShortening_iff_paid _).mp hs
      obtain ⟨ε,hε,hbound⟩ := hK D hD m hm hi
      refine ⟨ε,hε,?_⟩
      filter_upwards [hbound] with n hn
      have he : (algebraMap K (AlgebraicClosure K)).comp (Int.castRingHom K) =
        Int.castRingHom (AlgebraicClosure K) := Subsingleton.elim ..
      have eq := borderSize_map (E := AlgebraicClosure K) n (map (Int.castRingHom K) (Pstar n))
      rw [MvPolynomial.map_map, he] at eq
      exact hn.trans_eq (congrArg Nat.cast eq)
  exact ⟨c,crossingConstant_pos h₀ hc₁ h₂,perField⟩

/-- The uniform field conclusion specializes the same absolute coefficient to the
rational prime field and to each positive-characteristic prime field. -/
theorem uniform_rate_of_border_stretch
    (hzero : PrimeFieldStretch ℚ)
    (hpos : ∀ q : ℕ, ∀ hq : q.Prime, letI : Fact q.Prime := ⟨hq⟩; PrimeFieldStretch (ZMod q)) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ (F : Type u) [Field F] [CharP F q],
      rate c n ≤ borderSize n (map (Int.castRingHom F) (Pstar n)) := by
  obtain ⟨c,hc,perField⟩ := absolute_ground_rate
  refine ⟨c,hc,uniform_of_prime_fields Pstar id c (perField ℚ hzero) ?_⟩
  intro q hq
  let : Fact q.Prime := ⟨hq⟩
  exact perField (ZMod q) (hpos q hq)

end Rate

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryMarkers

/-! # Public marker and data rows in a power-of-two geometry rectangle

The start and end markers have fixed addresses, independently of the owners of
the intervening sparse rows. Padding receives a distinct key. The exact source
filter between a cell's markers contains precisely its live payload words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Markers

open PackedHistogram ParseBatchSort
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0098 (key_stable)

/-- Source rows before the key/ordinal Batcher sort. -/
inductive Row (C N : ℕ) where
  | start (cell : Fin C)
  | data (word : Fin N)
  | stop (cell : Fin C)
  | pad

/-- The order is all left markers, all public payload words in ordinal order,
all right markers, and the remaining holes of the power-of-two rectangle. -/
def row (C N i : ℕ) : Row C N :=
  if h₁ : i < C then .start ⟨i,h₁⟩
  else if h₂ : i-C < N then .data ⟨i-C,h₂⟩
  else if h₃ : i-(C+N) < C then .stop ⟨i-(C+N),h₃⟩ else .pad

/-- Marker keys are fixed, data keys come from the current public site locations,
and padding belongs to the spare bucket just above the real cells. -/
def key {C N : ℕ} (owner : Fin N → Fin C) : Row C N → ℕ
  | .start c | .stop c => c.val
  | .data j => (owner j).val
  | .pad => C

/-- Only data rows contribute public payload. The marker values themselves are
skipped by the native section-address calculation. -/
def word {C N : ℕ} (data : Fin N → ℕ) : Row C N → ℕ
  | .data j => data j
  | _ => 0

variable {C N b : ℕ} (fit : C+N+C ≤ 2^b)

/-- Hardwired source ordinal of the cell's left marker. -/
def start (c : Fin C) : Fin (2^b) := ⟨c.val,by have := c.isLt; omega⟩

/-- Hardwired source ordinal of the cell's right marker. -/
def stop (c : Fin C) : Fin (2^b) := ⟨C+N+c.val,by have := c.isLt; omega⟩

/-- Source ordinal of a physical payload word, independent of its cell. -/
def dataRow (j : Fin N) : Fin (2^b) := ⟨C+j.val,by have := j.isLt; omega⟩

@[simp] theorem row_start (c : Fin C) : row C N (start fit c).val = .start c := by simp [start,row,c.isLt]

@[simp] theorem row_stop (c : Fin C) : row C N (stop fit c).val = .stop c := by
  simp [stop,row,Nat.not_lt.mpr (by omega : C ≤ C+N+c.val),
    Nat.not_lt.mpr (by omega : N ≤ C+N+c.val-C),c.isLt]

@[simp] theorem row_data (j : Fin N) : row C N (dataRow fit j).val = .data j := by
  simp [dataRow,row,Nat.not_lt.mpr (Nat.le_add_right _ _),j.isLt]

/-- The compact source list for a cell, before translating any payload values. -/
theorem inside_rows (owner : Fin N → Fin C) (c : Fin C) :
    inside (fun i => key owner (row C N i.val)) (start fit c) (stop fit c) =
      ((List.finRange N).filter fun j => decide (owner j = c)).map (dataRow fit) := by
  let src := inside (fun i : Fin (2^b) => key owner (row C N i.val)) (start fit c) (stop fit c)
  let inCell := (List.finRange N).filter fun j => decide (owner j = c)
  have inj : Function.Injective (dataRow fit) := fun a z hz => Fin.ext (by
    have h := congrArg Fin.val hz; simp only [dataRow,Nat.add_right_inj] at h; exact h)
  have sortedFin (n : ℕ) : (List.finRange n).Pairwise (· ≤ ·) :=
    List.ofFn_id n ▸ (monotone_id : Monotone (id : Fin n → Fin n)).sortedLE_ofFn.pairwise
  have hpair : (inCell.map (dataRow fit)).Pairwise (· ≤ ·) := by
    apply List.Pairwise.map
    · intro i j hij
      exact Nat.add_le_add_left hij _
    · exact (sortedFin N).filter _
  have mem (i : Fin (2^b)) : i ∈ src ↔ i ∈ inCell.map (dataRow fit) := by
    simp only [src,inside,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,row_start,key,
      inCell,List.mem_map]
    constructor
    · rintro ⟨hkey,hl,hr⟩
      change c.val < i.val at hl
      change i.val < C+N+c.val at hr
      by_cases a : i.val < C
      · simp [row,a] at hkey; omega
      · by_cases z : i.val-C < N
        · let j : Fin N := ⟨i.val-C,z⟩
          have eqn : owner j = c := Fin.ext (by simpa [row,a,z,j] using hkey)
          exact ⟨j,eqn,Fin.ext (by change C+(i.val-C) = i.val; omega)⟩
        · have stopBound : i.val-(C+N) < C := by have := c.isLt; omega
          simp [row,a,z,stopBound] at hkey
          omega
    · rintro ⟨j,hj,rfl⟩
      simp only [row_data,Fin.val_inj]
      exact ⟨hj,by change c.val < C+j.val; have := c.isLt; omega,
        by change C+j.val < C+N+c.val; have := j.isLt; omega⟩
  have hp := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
    (((List.nodup_finRange _).filter _).map inj)).mpr mem
  exact hp.eq_of_pairwise' ((sortedFin _).filter _) hpair

/-- Payloads inside the physical cell markers have exactly the filtered order of
the original sparse words. No reserved word of an unrelated cell is included. -/
theorem inside_words (owner : Fin N → Fin C) (data : Fin N → ℕ) (c : Fin C) :
    (inside (fun i => key owner (row C N i.val)) (start fit c) (stop fit c)).map
      (fun i => word data (row C N i.val)) =
    ((List.finRange N).filter fun j => decide (owner j = c)).map data := by
  rw [inside_rows, List.map_map]
  simp only [Function.comp_def,row_data,word]

/-- The real returned rank of a payload word is the start marker's rank plus one
and the word's ordinal among the cell's source rows. -/
theorem rank_payload (owner : Fin N → Fin C) (c : Fin C) (π : Equiv.Perm (Fin (2^b)))
    (ordered : Monotone fun i => 2*key owner (row C N (π i).val)*2^b+(π i).val)
    (j : Fin ((List.finRange N).filter (fun t => decide (owner t = c))).length) :
    (π.symm (dataRow fit (((List.finRange N).filter fun t => decide (owner t = c))[j.val]))).val =
      (π.symm (start fit c)).val+1+j.val := by
  let lo := start fit c
  let hi := stop fit c
  let keys := fun i : Fin (2^b) => key owner (row C N i.val)
  have equal : keys lo = keys hi := by simp [keys,lo,hi,key]
  have hs := (inside_sorted keys π ordered lo hi equal).trans (inside_rows fit owner c)
  have hcount := congrArg List.length hs
  simp only [List.length_ofFn,List.length_map] at hcount
  let pos : Fin ((π.symm hi).val-(π.symm lo).val-1) := ⟨j.val,hcount.symm ▸ j.isLt⟩
  have h := congrArg (fun xs : List (Fin (2^b)) => xs[j.val]?) hs
  simp only [List.getElem?_ofFn,List.getElem?_map,List.getElem?_eq_getElem j.isLt, Option.map_some] at h
  rw [dite_eq_left pos.isLt] at h
  have he := Option.some.inj h
  have hp := congrArg (fun v => (π.symm v).val) he.symm
  simpa [innerIndex,lo] using hp

/-- The returned position of a specified source word is the cell base plus the
number of preceding source words with the same cell key. -/
theorem rank_prefix (owner : Fin N → Fin C) (c : Fin C) (π : Equiv.Perm (Fin (2^b)))
    (ordered : Monotone fun i => 2*key owner (row C N (π i).val)*2^b+(π i).val)
    (i : Fin N) (belongs : owner i = c) :
    (π.symm (dataRow fit i)).val = (π.symm (start fit c)).val+1+
      (((List.finRange N).take i.val).filter fun t => decide (owner t = c)).length := by
  let xs := List.finRange N
  let f := fun t => decide (owner t = c)
  have h : xs.take i.val ++ i :: xs.drop (i.val+1) = xs := by
    have fit' : i.val < xs.length := by simp [xs]
    have eqn : xs[i.val] = i := by simp [xs]
    have split := List.drop_eq_getElem_cons fit'
    rw [eqn] at split
    rw [← split, List.take_append_drop]
  have split : (xs.take i.val).filter f ++ i :: (xs.drop (i.val+1)).filter f = xs.filter f := by
    simpa only [List.filter_append,List.filter_cons,show f i = true by simp [f,belongs],ite_true] using
      congrArg (List.filter f) h
  let n := ((xs.take i.val).filter f).length
  have bound : n < (xs.filter f).length := by rw [←split]; simp [n]
  have value : (xs.filter f)[n] = i := by
    have atN := congrArg (fun ls : List (Fin N) => ls[n]?) split
    rw [List.getElem?_eq_getElem bound] at atN
    simpa [n,List.getElem?_append_right] using atN.symm
  have pos := rank_payload fit owner c π ordered ⟨n,bound⟩
  change (π.symm (dataRow fit (xs.filter f)[n])).val = (π.symm (start fit c)).val+1+n at pos
  rwa [value] at pos

/-- The end marker follows the start marker even when a cell has no payload.
Consequently the exclusive end address is exactly the returned stop address. -/
theorem start_lt_stop (owner : Fin N → Fin C) (c : Fin C) (π : Equiv.Perm (Fin (2^b)))
    (ordered : Monotone fun i => 2*key owner (row C N (π i).val)*2^b+(π i).val) :
    π.symm (start fit c) < π.symm (stop fit c) := by
  apply (key_stable (fun i => key owner (row C N i.val)) π ordered (by simp [key])).mpr
  simp only [Equiv.apply_symm_apply]
  change c.val < C+N+c.val
  have := c.isLt
  omega

end CellPacketGeometry.Markers

end BorderVNP
end Computability
end OAI

end
