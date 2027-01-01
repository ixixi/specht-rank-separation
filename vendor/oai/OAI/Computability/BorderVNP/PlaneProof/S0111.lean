module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0057
public import OAI.Computability.BorderVNP.PlaneProof.S0059
public import OAI.Computability.BorderVNP.PlaneProof.S0104
public import OAI.Computability.BorderVNP.PlaneProof.S0030
public import OAI.Computability.BorderVNP.PlaneProof.S0041
public import OAI.Computability.BorderVNP.PlaneProof.S0088
public import OAI.Computability.BorderVNP.PlaneProof.S0020
public import OAI.Computability.BorderVNP.PlaneProof.S0100
public import OAI.Computability.BorderVNP.PlaneProof.S0094
public import OAI.Computability.BorderVNP.PlaneProof.S0103
public import OAI.Computability.BorderVNP.PlaneProof.S0018
public import OAI.Computability.BorderVNP.PlaneProof.S0058

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalReduction

/-! # One finite characteristic for all inputs to the border diagonal

The fixed tables are chosen before the length. The prime, their joint reduction
and the closure of the full signed coefficient vector are then chosen together.
In characteristic zero the prime may depend on the length. In positive
characteristic the field of fixed constants can be chosen once for all lengths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial Crossing BranchSpecialization

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

/-- The common tuple of shortening and auxiliary table entries preserves every
integral relation. In particular it can specialize each cube identity at fixed widths. -/
def PreservesTables (G : PaidIdentity K D m) (aux : ι → K)
    {E : Type*} [Field E] (y : G.Entry ⊕ ι → E) : Prop :=
  ∀ f : MvPolynomial (G.Entry ⊕ ι) ℤ,
    eval₂Hom (Int.castRingHom K) (Sum.elim G.entry aux) f = 0 →
      eval₂Hom (Int.castRingHom E) y f = 0

/-- All degree coefficients of the signed family lie in the same numbered image closure.
The degree here is the positive length `k+1`. -/
def NumberedClosure (E : Type*) [Field E] (k s : ℕ)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) : Prop :=
  Int.castRingHom (AlgebraicClosure E) ∘ coeffVector (k+1) (rename ord (Pstar (k+1))) ∈
    imageClosure (polynomialImage (Branch.numberedTable (AlgebraicClosure E) (2*(k+1)) k s))

/-- At a fixed positive characteristic the finite reduction and its table values
are chosen before the length, the circuit, and its ground field. -/
theorem fixed_prime_tables (p : ℕ) [Fact p.Prime] [CharP K p] (G : PaidIdentity K D m)
    (aux : ι → K) :
    ∃ (E : Type) (_ : Field E) (_ : CharP E p) (_ : Finite E) (y : G.Entry ⊕ ι → E),
      PreservesTables G aux y ∧
      ∀ (k s : ℕ) (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (F : Type u) [Field F] [CharP F p],
        BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) → NumberedClosure E k s ord := by
  obtain ⟨E, fE, cE, finiteE, y, _, preserve⟩ := G.finiteFieldWith aux p
  refine ⟨E, fE, cE, finiteE, y, preserve, ?_⟩
  intro k s ord F _ _ hp
  apply numbered_signed_tableClosure
  apply borderSize_le_iff.mp
  rw [borderSize_intCast_eq (K := E) (F := F) p]
  exact borderSize_le_iff.mpr hp

/-- In characteristic zero one prime works for the fixed layouts and every
coordinate in the coefficient vector, with bounded residue degree and polynomial
prime bit length. The exclusion size and residue-degree bound precede the length. -/
theorem varying_prime_tables [CharZero K] (G : PaidIdentity K D m) (aux : ι → K) :
    ∃ e B : ℕ, ∀ (k s : ℕ) (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
      (F : Type u) [Field F] [CharZero F],
      BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
        ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ ParseTable.tablePrimeExponent (Fin (2*(k+1))) k s e ∧
          ∃ (E : Type) (_ : Field E) (_ : CharP E p) (_ : Finite E) (y : G.Entry ⊕ ι → E),
            Nat.card E ≤ p^B ∧ PreservesTables G aux y ∧ NumberedClosure E k s ord := by
  obtain ⟨z,B,hz,reduce⟩ := G.goodReductionWith aux
  let e := Nat.clog 2 z.natAbs
  refine ⟨e,B,?_⟩
  intro k s ord F _ _ hp
  have numbered : BorderApprox (k+1) s (map (Int.castRingHom F) (rename ord (Pstar (k+1)))) := by
    rw [map_rename, borderApprox_rename_equiv_iff]
    exact hp
  obtain ⟨p,prime,bitBound,avoid,closure⟩ := ParseTable.exists_prime_preserving_tableClosure
    (rename ord (Pstar (k+1))) k s e z hz (Nat.le_pow_clog (by decide) _) numbered
  obtain ⟨E,fE,cE,finiteE,y,cardE,_,preserve⟩ := reduce p prime avoid
  refine ⟨p,prime,bitBound,E,fE,cE,finiteE,y,cardE,preserve,?_⟩
  unfold NumberedClosure
  rw [Branch.numberedTable_image]
  exact closure (AlgebraicClosure E)

/-- The reduced shortening has the original number of terms, the very same
placed networks, and the same strict saving. -/
noncomputable def reducedIdentity (G : PaidIdentity K D m) (aux : ι → K) {E : Type*} [Field E]
    (y : G.Entry ⊕ ι → E) (h : PreservesTables G aux y) : PaidIdentity E D m :=
  G.specializeWith aux y h

omit [Fintype ι] in
/-- Integral relations in just the auxiliary table block survive in the common reduction. -/
theorem preserves_aux (G : PaidIdentity K D m) (aux : ι → K) {E : Type*} [Field E]
    (y : G.Entry ⊕ ι → E) (h : PreservesTables G aux y) (f : MvPolynomial ι ℤ)
    (hf : eval₂Hom (Int.castRingHom K) aux f = 0) :
    eval₂Hom (Int.castRingHom E) (y ∘ Sum.inr) f = 0 := by
  have hr := h (rename (Sum.inr : ι → G.Entry ⊕ ι) f)
  simpa [eval₂Hom_rename, Function.comp_def, hf] using hr

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchArithmetic

/-!
# The arithmetic function field of the constructed branch

Over a finite advice field, restrict the geometric place to the field generated by the
affine parameters and the deformation parameter. Nonsingularity ensures a finite
separable extension. Its normalized place has finite residue field and preserves the
prescribed residues of all coefficient outputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

universe u

namespace Branch

open MvPolynomial

/-- Descend the actual simultaneous branch from the ambient constants to its finite
field of equations. The resulting valuation is discrete, has finite residue field,
and specializes all the same outputs. -/
theorem advice_field_branch {E K : Type u} [Field E] [Finite E] [Field K] {I : Type*} {h : ℕ}
    (i : E →+* K) (Y : I → MvPolynomial (Fin h) E) (c : I → E)
    (g : Fin h → MvPolynomial (Fin h) (DeformationField E))
    (M : GeometricBranch (fun j => map i (Y j)) (i ∘ c)
      (fun j => map (deformationMap i) (g j))) :
    ∃ B : GeometricBranch Y c g, Finite (IsLocalRing.ResidueField B.place) := by
  let F := DeformationField E
  let T := DeformationField K
  let emb := (algebraMap T M.L).comp (deformationMap i)
  let : Algebra F M.L := emb.toAlgebra
  have embedPoly (p : Polynomial E) : algebraMap F M.L (algebraMap _ _ p) =
      algebraMap T M.L (algebraMap _ _ (p.map i)) := by
    change emb _ = _
    exact congrArg (algebraMap T M.L) (deformationMap_polynomial i p)
  have coeffs : (algebraMap F M.L).comp (algebraMap E F) = (algebraMap K M.L).comp i := by
    ext e
    change algebraMap T M.L (deformationMap i (algebraMap E F e)) = algebraMap K M.L (i e)
    rw [deformationMap_constant, ← IsScalarTower.algebraMap_apply K T M.L]
  have ev (p : MvPolynomial (Fin h) F) :
      aeval M.x (map (deformationMap i) p) = aeval M.x p := by
    rw [aeval_def, eval₂_map]; rfl
  have hroot (j) : aeval M.x (g j) = 0 := (ev _).symm.trans (M.root j)
  have hJ : (Matrix.of fun j l => aeval M.x (pderiv l (g j))).det ≠ 0 := by
    have eq (j l) : aeval M.x (pderiv l (map (deformationMap i) (g j))) =
        aeval M.x (pderiv l (g j)) := by rw [pderiv_map, ev]
    simpa only [eq] using M.jacobian
  have hv (p : MvPolynomial (Fin h) E) :
      aeval M.x (map (algebraMap E F) p) = aeval M.x (map i p) := by
    rw [aeval_def, aeval_def, eval₂_map, eval₂_map, coeffs]
  obtain ⟨xs, hx, gen, hd, hs, hdisc, hfin, ho⟩ := restricted_branch_over_finite_field
    g M.x hroot hJ M.place (fun p => (embedPoly p) ▸ M.regular (p.map i))
    (by rw [embedPoly]; simpa using M.parameter_zero)
    (fun j => map (algebraMap E F) (Y j)) (algebraMap E F ∘ c) (fun j => by
      rw [hv]
      have e := RingHom.congr_fun coeffs (c j)
      change aeval M.x (map i (Y j)) ∈ M.place ∧
        aeval M.x (map i (Y j)) - (algebraMap F M.L).comp (algebraMap E F) (c j) ∈ M.place.nonunits
      rw [e]
      exact M.outputs j)
  let S := IntermediateField.adjoin F (Set.range M.x)
  let V := M.place.comap S.val.toRingHom
  let : Algebra E S := ((algebraMap F S).comp (algebraMap E F)).toAlgebra
  have tower : IsScalarTower E F S := .of_algebraMap_eq fun _ => rfl
  have ex (p : MvPolynomial (Fin h) F) : S.val (aeval xs p) = aeval M.x p := by
    rw [comp_aeval_apply]; exact congrArg (fun z => aeval z p) hx
  have rootS (j) : aeval xs (g j) = 0 := S.val.injective ((ex _).trans ((hroot j).trans (map_zero _).symm))
  let Jsource :=  Matrix.of fun j l => aeval xs (pderiv l (g j))
  have Jmap : Jsource.map S.val = Matrix.of fun j l => aeval M.x (pderiv l (g j)) := by
    ext j l
    exact ex _
  have hj : Jsource.det ≠ 0 := by
    intro hz
    apply hJ
    rw [← Jmap]
    exact (S.val.map_det Jsource).symm.trans ((congrArg S.val hz).trans (map_zero _))
  have hreg (p : Polynomial E) : algebraMap F S (algebraMap _ _ p) ∈ V := by
    apply ValuationSubring.mem_comap.mpr
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, embedPoly]
    exact M.regular _
  have h0 : algebraMap F S (algebraMap (Polynomial E) F Polynomial.X) ∈ V.nonunits := by
    apply (vanishes_at_comap M.place S.val.toRingHom _).mpr
    change S.val (algebraMap F S _) ∈ M.place.nonunits
    rw [AlgHom.commutes, embedPoly]; simpa using M.parameter_zero
  have out (j) : aeval xs (Y j) ∈ V ∧ aeval xs (Y j) - algebraMap E S (c j) ∈ V.nonunits := by
    have ey : aeval xs (map (algebraMap E F) (Y j)) = aeval xs (Y j) := by
      rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq E F S]; rfl
    rw [IsScalarTower.algebraMap_apply E F S]
    simpa only [ey, Function.comp_apply] using ho j
  let N : GeometricBranch Y c g :=
    { L := S
      x := xs
      generates := gen
      finiteDegree := hd
      separable := hs
      root := rootS
      jacobian := hj
      place := V
      discrete := hdisc
      regular := hreg
      parameter_zero := h0
      outputs := out }
  exact ⟨N, hfin⟩

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchNumberedReader

/-! # The numbered universal table in the affine-equation reader

The chart variables use the enumeration of production labels of the universal grammar.
For every assignment to these variables, the degree-component sum in the weighted
affine equation is exactly one dynamic-programming table entry. All degree-component
monomials are accounted for, even when a coefficient specializes to zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP ParseTable

variable {E R : Type*} [Field E] [Field R] {v k s : ℕ}

/-- Read grammar production labels from the numbered parameter vector. -/
noncomputable def numberedGrammar (x : Fin (parameterCount v k s) → R) :
    ParseGrammar R (Fin v) (State (Fin v) s) (k+1) where
  terminal j i := x (Fintype.equivFin _ (.inl (j,i)))
  binary d j r l u := x (Fintype.equivFin _ (.inr ⟨d,j,r,l,u⟩))

/-- Evaluating any one coordinate of the numbered table reads the corresponding
coefficient of the specialized grammar polynomial. -/
theorem eval_numberedTable (f : E →+* R) (x : Fin (parameterCount v k s) → R)
    (ν : DegreeMonomial (Fin v) (k+1)) :
    eval₂Hom f x (numberedTable E v k s ν) =
      ((numberedGrammar x).eval (Fin.last k) 0).coeff ν.val := by
  let G := numberedGrammar x
  have he : G.labelValue = x ∘ Fintype.equivFin _ := by
    funext j
    rcases j with ⟨j,i⟩ | ⟨d,j,r,l,u⟩ <;> rfl
  rw [numberedTable, coe_eval₂Hom, eval₂_rename, eval₂_map,
    show f.comp (Int.castRingHom E) = Int.castRingHom R from Subsingleton.elim .., ← he]
  exact G.specialize_coefficient _ _ _

/-- The full weighted sum of the numbered table's coordinates is one entry in the
shared layer-by-layer table, evaluated at the indicated powers of the slice scalar. -/
theorem numberedTable_weighted [Fintype (DegreeMonomial (Fin v) (k+1))] (f : E →+* R)
    (x : Fin (parameterCount v k s) → R) (a : R) :
    ∑ ν : DegreeMonomial (Fin v) (k+1), eval₂Hom f x (numberedTable E v k s ν) *
      a ^ digitExponent (k+2) ν.val =
    (tableRows (numberedGrammar x) (fun i => a^((k+2)^i.val)) (k+1) le_rfl)[k][0] := by
  classical
  rw [show (tableRows (numberedGrammar x) (fun i => a^((k+2)^i.val)) (k+1) le_rfl)[k][0] =
      eval (fun i => a^((k+2)^i.val)) ((numberedGrammar x).eval (Fin.last k) 0) from
    tableRows_correct _ _ _ _ (Fin.last k) 0, eval_at_digit_powers]
  simp_rw [eval_numberedTable]
  let p := (numberedGrammar x).eval (Fin.last k) 0
  have hh : p.IsHomogeneous (k+1) := (numberedGrammar x).eval_isHomogeneous (Fin.last k) 0
  let inc (i : p.support) : DegreeMonomial (Fin v) (k+1) :=
    ⟨i.val, Classical.byContradiction fun he => (mem_support_iff.mp i.property) (hh.coeff_eq_zero he)⟩
  have hi : Function.Injective inc := fun i j h => Subtype.ext (congrArg (fun q : DegreeMonomial (Fin v) (k+1) => q.val) h)
  change _ = ∑ i ∈ p.support, p.coeff i * a ^ digitExponent (k+2) i
  rw [← Finset.sum_coe_sort p.support]
  symm
  apply Fintype.sum_of_injective inc hi
  · intro ν hn
    have h : ν.val ∉ p.support := fun h => hn ⟨⟨ν.val, h⟩, Subtype.ext rfl⟩
    rw [notMem_support_iff.mp h, zero_mul]
  · intro i
    rfl

/-- Evaluation of the selected branch equation for the actual universal numbered
coefficient map. The only access to the output coefficient vector is via its scalar offset. -/
theorem eval_numbered_affineEquation [Fintype (DegreeMonomial (Fin v) (k+1))] (f : E →+* R)
    (chart : Option (Fin (parameterCount v k s))) (c : DegreeMonomial (Fin v) (k+1) → E)
    (pins : Finset (Fin (parameterCount v k s + 1))) (p : Fin (parameterCount v k s + 1) → E)
    (a target : Fin (parameterCount v k s) → E) (i : Fin (parameterCount v k s)) (t : R)
    (x : Fin (parameterCount v k s) → R) :
    let e := fun ν : DegreeMonomial (Fin v) (k+1) => digitExponent (k+2) ν.val
    let B := (k+2)^v
    let val := eval₂Hom f x
    let den := val (affineChartDen (K := E) chart)
    let row := fun j => graphSliceRow c pins p e B (a j)
    eval₂Hom f (fun o : Option (Fin (parameterCount v k s)) => o.elim t x)
      (affineEquation (numberedTable E v k s) chart row target i) =
      den * ((tableRows (numberedGrammar x) (fun j => (f (a i))^((k+2)^j.val)) (k+1) le_rfl)[k][0] -
        f (weightedOffset c pins p e B (a i))) +
      (∑ j : pins, val (affineChartDen ((_root_.finSuccEquiv _) j.val)) *
        (f (a i))^(residualExponent e B pins (.inr j))) +
      t * (val (affineChartNum chart i) - f (target i) * den) := by
  intro e B val den row
  rw [show eval₂Hom f (fun o : Option (Fin (parameterCount v k s)) => o.elim t x)
      (affineEquation (numberedTable E v k s) chart row target i) = _ from
    eval_weighted_affineEquation f _ chart c pins p e B a target i t x]
  rw [numberedTable_weighted f x]

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankIncidenceCharges

/-! # Pointwise and regional charges for local wire gathering

A site can gather each selected incident cable once, including a self-loop,
and each attached external port once. These counts and widths fit in the
network's own local endpoint records. Singleton bounds can be summed for any
tested region of the same network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Finset
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0104 (filter_sum)

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)

/-- Rows to tie selected incident cables and the site's external ports.
A cable meeting the site at both ends contributes one row. -/
noncomputable def tieRows (keep : N.Edge → Prop) (v : N.Site) : ℕ :=
  Fintype.card {c : N.Edge // keep c ∧ (N.src c = v ∨ N.dst c = v)} +
  Fintype.card {t : P // N.attach t = v}

/-- Unique incident cables and ports with bounded weights fit in the physical
site's charge. The two endpoints of a self-loop are available in that charge. -/
theorem local_incidence_le (ex : Bool) (prior payload : N.Site → ℕ) (v : N.Site)
    (keep : N.Edge → Prop) (cw : N.Edge → ℕ) (pw : P → ℕ)
    (hc : ∀ c, cw c ≤ recordCost ex (N.width c)) (hp : ∀ t, pw t ≤ recordCost ex (bits t)) :
    (∑ c : {c : N.Edge // keep c ∧ (N.src c = v ∨ N.dst c = v)}, cw c.val) +
      (∑ t : {t : P // N.attach t = v}, pw t.val) ≤
      localRecords N ex prior payload (fun u => u = v) := by
  have heq := filter_sum (fun c : N.Edge => keep c ∧ (N.src c = v ∨ N.dst c = v)) cw
  have hpq := filter_sum (fun t : P => N.attach t = v) pw
  have same {I : Type} (a b : Fintype I) (f : I → ℕ) :
      (∑ i ∈ @univ I a, f i) = ∑ i ∈ @univ I b, f i :=
    congrArg (fun t : Fintype I => ∑ i ∈ @univ I t, f i) (Subsingleton.elim a b)
  refine le_trans ((Nat.add_le_add ((same _ _ (fun c : {c : N.Edge // keep c ∧
      (N.src c = v ∨ N.dst c = v)} => cw c.val)).trans heq).le
      hpq.le)) ?_
  unfold localRecords testedWidth
  have he := sum_le_sum (s := (univ : Finset N.Edge)) (f := fun c =>
      if keep c ∧ (N.src c = v ∨ N.dst c = v) then cw c else 0)
    (g := fun c => (if N.src c = v then recordCost ex (N.width c) else 0) +
      (if N.dst c = v then recordCost ex (N.width c) else 0)) (fun c _ => by
      by_cases h : keep c <;> by_cases hs : N.src c = v <;> by_cases hd : N.dst c = v <;>
        simp [h,hs,hd] <;> have := hc c <;> omega)
  have hports := sum_le_sum (s := (univ : Finset P)) (f := fun t => if N.attach t = v then pw t else 0)
    (g := fun t => if N.attach t = v then recordCost ex (bits t) else 0) (fun t _ => by
      by_cases h : N.attach t = v <;> simp [h,hp t])
  rw [sum_add_distrib] at he
  have middle := Nat.add_le_add he hports
  refine le_trans ?_ ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_left _ _) _) _))
  convert! middle using 1
  congr! 3

/-- The sparse tie list fits in the public or expanded count of the owning site. -/
theorem tieRows_le (ex : Bool) (prior payload : N.Site → ℕ) (keep : N.Edge → Prop) (v : N.Site) :
    tieRows N keep v ≤ localRecords N ex prior payload (fun u => u = v) := by
  have h := local_incidence_le N ex prior payload v keep (fun _ => 1) (fun _ => 1)
    (fun c => Nat.le_add_right 1 _) (fun t => Nat.le_add_right 1 _)
  simpa [tieRows] using h

/-- Every singleton of an actual network includes its own mandatory box record. -/
theorem one_le_siteRecords (ex : Bool) (prior payload : N.Site → ℕ) (v : N.Site) :
    1 ≤ localRecords N ex prior payload (fun u => u = v) := by
  simp [localRecords,testedWidth,boxCost,recordCost]
  omega

/-- Changing only the history and payload at the sites adds exactly the
corresponding local box charge. The incident records coincide pointwise. -/
theorem exchange_site_records (ex : Bool) (prior payload newPrior newPayload : N.Site → ℕ) (v : N.Site) :
    localRecords N ex newPrior newPayload (fun u => u = v) + boxCost ex (prior v) (payload v) =
      localRecords N ex prior payload (fun u => u = v) + boxCost ex (newPrior v) (newPayload v) := by
  simp [localRecords,testedWidth]
  omega

/-- Regional local records inherit any common multiplicative singleton bound. -/
theorem localRecords_of_singletons (ex : Bool) (prior payload newPrior newPayload : N.Site → ℕ)
    (C : ℕ) (h : ∀ v, localRecords N ex newPrior newPayload (fun u => u = v) ≤
      C * localRecords N ex prior payload (fun u => u = v)) (test : N.Site → Prop) :
    localRecords N ex newPrior newPayload test ≤ C * localRecords N ex prior payload test := by
  let near := univ.filter test
  have he : test = fun u => id u ∈ near := by funext u; apply propext; simp [near]
  rw [he,localRecords_near N ex newPrior newPayload id near,localRecords_near N ex prior payload id near,
    mul_sum]
  exact sum_le_sum (fun v _ => h v)

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACompactWriteModel

/-! # Fixed native instructions for packing a private descriptor

The caller supplies the machine width, source base, payload length and destination base
in registers two through five. Each pair of payload instructions emits a one marker
followed by the actual Boolean word read from the source. Register nine accumulates
the current word, with register ten holding its next binary place value. The final store
writes the partially filled word containing the mandatory zero terminator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactWrite

/-- Zero the cursor and accumulator and initialize the binary place and word address. -/
def setup : Code := .block [.constant 0 0, .constant 1 1, .copy 6 0, .copy 7 5,
  .copy 8 0, .copy 9 0, .copy 10 1]

/-- Write a completed word, advance the output address and reset the binary place. -/
def flush : Code := .block [.store 7 9, .binary .add 7 7 1, .copy 8 0, .copy 9 0, .copy 10 1]

/-- Append a bit to the current little-endian word. Only the last bit triggers a store. -/
def emit (bit : Reg) : Code := .block [.ifEq bit 0 .nop (.binary .add 9 9 10),
  .binary .add 8 8 1, .ifEq 8 2 flush (.binary .add 10 10 10)]

/-- Read and check a Boolean payload word, emit the marker and digit, and advance the input cursor. -/
def step : Code := .block [.binary .add 12 3 6, .load 11 12,
  .ifEq 11 0 .nop (requireEq 11 1), emit 1, emit 11, .binary .add 6 6 1]

/-- The packed descriptor writer, including the single store for the terminator and padding. -/
def writer : Code := .seq setup (.seq (.whileLt 6 4 step) (.store 7 9))

/-- Original memory outside the completed prefix, target word values inside it. -/
def image (words original : ℕ → ℕ) (dst k a : ℕ) : ℕ :=
  if dst ≤ a ∧ a-dst < k then words (a-dst) else original a

/-- The numerical accumulator and actual memory image after emitting exactly `j` bits. -/
structure At (w dst : ℕ) (words original : ℕ → ℕ) (j : ℕ) (z : NatState) : Prop where
  /-- Current output address. -/
  address : z.reg 7 = dst+j/w
  /-- Bits filled in the current word. -/
  used : z.reg 8 = j%w
  /-- Low-order bits already written into the accumulator. -/
  value : z.reg 9 = words (j/w) % 2^(j%w)
  /-- Place value of the next bit in the current word. -/
  place : z.reg 10 = 2^(j%w)
  /-- Exact completed-word prefix and unchanged remainder of memory. -/
  memory : z.mem = image words original dst (j/w)

/-- Register values retained across all iterations of the payload scan. -/
structure Ready (w src n dst i : ℕ) (z : NatState) : Prop where
  /-- Zero. -/
  zero : z.reg 0 = 0
  /-- One. -/
  one : z.reg 1 = 1
  /-- Machine word width. -/
  width : z.reg 2 = w
  /-- Input base. -/
  source : z.reg 3 = src
  /-- Input word count. -/
  length : z.reg 4 = n
  /-- Output base. -/
  destination : z.reg 5 = dst
  /-- Current input index. -/
  index : z.reg 6 = i

end RoutingISA.CompactWrite

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDirectoryWriter

/-! # Native stores for the seven-word placement directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (word word_val word_add)

variable {w : ℕ}

/-- Chronological stores at consecutive natural addresses. -/
def putWords (m : Memory w) (atWord : ℕ) : List (Word w) → Memory w
  | [] => m
  | x::xs => putWords (Function.update m atWord x) (atWord+1) xs

/-- The seven-word writer fills just the declared interval. -/
theorem putWords_outside (m : Memory w) (a j : ℕ) (xs : List (Word w))
    (outside : j < a ∨ a + xs.length ≤ j) : putWords m a xs j = m j := by
  induction xs generalizing a m with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at outside
    rw [putWords, ih (Function.update m a x) (a+1) (by omega), Function.update_of_ne (by omega : j ≠ a)]

/-- The output directory can be appended by emitting successive record intervals. -/
theorem putWords_append (m : Memory w) (a : ℕ) (xs ys : List (Word w)) :
    putWords m a (xs++ys) = putWords (putWords m a xs) (a+xs.length) ys := by
  induction xs generalizing m a with
  | nil => simp [putWords]
  | cons x xs ih => simp only [List.cons_append, List.length_cons, putWords, ih]; congr 1; omega

/-- The word at any written address is the matching source-list element. -/
theorem putWords_read (m : Memory w) (a : ℕ) (xs : List (Word w)) (i : Fin xs.length) :
    putWords m a xs (a+i) = xs[i] := by
  induction xs generalizing m a with
  | nil => exact i.elim0
  | cons x xs ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.val_zero, Nat.add_zero, putWords]
      rw [putWords_outside _ _ _ _ (Or.inl (by omega)), Function.update_self]
      rfl
    · simp only [Fin.val_succ, putWords]
      simpa [Nat.add_assoc, Nat.add_comm 1] using ih (Function.update m a x) (a+1) k

/-- A list of store/increment instructions copies exactly the requested registers into
memory, preserving their values and advancing the cursor once per word. -/
theorem pushWords_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (rs : List Reg)
    (s : Bank w) (m : Memory w) (a : ℕ) (hc : s 20 = word w a) (hu : s 1 = 1)
    (hfit : a + rs.length < 2^w) (hreg : ∀ r ∈ rs, r ≠ 20) :
    ∃ es, Runs pub macros (pushWords rs) s m es
      (Function.update s 20 (word w (a+rs.length))) (putWords m a (rs.map s)) ∧
      traceCost es = 2*rs.length+1 := by
  induction rs generalizing s m a with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, List.map_nil, putWords, pushWords, ← hc, Function.update_eq_self]
    exact ⟨_, Runs.localStep m rfl rfl, rfl⟩
  | cons r rs ih =>
    simp only [List.length_cons] at hfit
    have ha : (s 20).val = a := hc ▸ word_val w a (by omega)
    let m' := Function.update m a (s r)
    let s' := Function.update s 20 (word w (a+1))
    have store := Runs.store pub macros 20 r s m
    rw [ha] at store
    have add : Runs pub macros (.binary .add 20 20 1) s m' [tick w] s' m' := by
      apply Runs.localStep _ rfl
      simp only [s',Code.atom,BinaryOp.eval,hc,hu,word_add,DiagonalResidueRAM.word_one]
      rfl
    have hs' : s' 1 = 1 := by simpa [s'] using hu
    obtain ⟨es,h,ct⟩ := ih s' m' (a+1) (Function.update_self ..) hs' (by omega)
      (fun v hv => hreg v (List.mem_cons_of_mem _ hv))
    have map_eq : rs.map s' = rs.map s := by
      apply List.map_congr_left
      intro v hv
      exact Function.update_of_ne (hreg v (List.mem_cons_of_mem _ hv)) ..
    have rend : Function.update s' 20 (word w (a+1+rs.length)) =
        Function.update s 20 (word w (a+(rs.length+1))) := by
      dsimp only [s']; rw [Function.update_idem]; congr 2; omega
    rw [rend, map_eq] at h
    exact ⟨_, .seq store (.seq add h), by
      change 1+(1+traceCost es) = 2*(rs.length+1)+1
      omega⟩

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyRAMSum

/-! # Summing a column of team subtotals

The verified broadcast is team-major. The values for one fixed coordinate
therefore lie at a regular stride. This fixed table reads exactly those words and
accumulates their sum in a single register, leaving every input array untouched.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- One probe of the current team subtotal. Advance by one row's width. -/
def sumOne : Code := .block [.load 54 48, .binary .add 52 52 54,
  .binary .add 48 48 49, .binary .add 51 51 63]

/-- The column loop. Registers 48–52 carry the pointer, stride, team limit,
current team, and sum. Register 63 holds one. -/
def sumColumn : Code := .whileLt 51 50 sumOne

/-- Word sum of a finite strided sequence, read from the actual memory. -/
def stridedSum (m : Memory w) (stride : ℕ) (ptr : ℕ) : ℕ → Word w
  | 0 => 0
  | n+1 => m ptr + stridedSum m stride (ptr+stride) n

/-- The strided scan visits each broadcast subtotal exactly once. -/
theorem stridedSum_eq (m : Memory w) (stride ptr n : ℕ) :
    stridedSum m stride ptr n = ∑ i : Fin n, m (ptr+stride*i.val) := by
  induction n generalizing ptr with
  | zero => simp [stridedSum]
  | succ n ih =>
    rw [stridedSum, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero, Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.mul_succ]
    congr 1
    omega

/-- The registers outside the loop's four scratch destinations survive it. -/
def ColumnFrame (s t : Bank w) : Prop :=
  ∀ j : Reg, j ≠ 48 → j ≠ 51 → j ≠ 52 → j ≠ 54 → t j = s j

private theorem sumOne_effect (s : Bank w) (m : Memory w) :
    let e := effect false s m sumOne
    e.bank 48 = s 48+s 49 ∧ e.bank 51 = s 51+s 63 ∧
    e.bank 52 = s 52+m (s 48).val ∧ ColumnFrame s e.bank ∧
    e.mem = m ∧ TraceOK e.trace [] 4 := by
  simp [sumOne, Code.block, effect, BinaryOp.eval, TraceOK, tick, ColumnFrame, Function.update]
  intro j ha hb hc hd
  simp [ha, hb, hc, hd]

/-- Native evaluation of a whole column. Its full trace has five ticks per
word and a final loop test. All accumulation takes place at word width. -/
theorem sumColumn_runs (len i ptr stride : ℕ) (s : Bank w) (m : Memory w)
    (hptr : ptr + stride*len < 2^w) (hidx : i+len < 2^w)
    (h48 : s 48 = word w ptr) (h49 : s 49 = word w stride)
    (h50 : s 50 = word w (i+len)) (h51 : s 51 = word w i) (h63 : s 63 = 1) :
    ∃ es t, Runs pub macros sumColumn s m es t m ∧ TraceOK es [] (5*len+1) ∧
      t 48 = word w (ptr+stride*len) ∧ t 51 = word w (i+len) ∧
      t 52 = s 52 + stridedSum m stride ptr len ∧ ColumnFrame s t := by
  induction len generalizing i ptr s with
  | zero =>
    refine ⟨_,_, .whileDone (by rw [h51,h50]; simp), ?_, ?_⟩
    · simp [TraceOK, tick]
    · simp [h48,h51,stridedSum,ColumnFrame]
  | succ len ih =>
    have hg : s 51 < s 50 := by
      change (s 51).val < (s 50).val
      rw [h51,h50,word_val _ _ (by omega),word_val _ _ hidx]; omega
    let e := effect false s m sumOne
    obtain ⟨hp,hj,hs,hframe,hm,ht⟩ := sumOne_effect s m
    have body := effect_runs pub macros false s m sumOne (by decide)
    change Runs pub macros sumOne s m e.trace e.bank e.mem at body
    change e.mem = m at hm
    rw [hm] at body
    have hp' : e.bank 48 = word w (ptr+stride) := by rw [hp,h48,h49,word_add]
    have hj' : e.bank 51 = word w (i+1) := by rw [hj,h51,h63,word_add,word_one]
    have h49' := (hframe 49 (by decide) (by decide) (by decide) (by decide)).trans h49
    have h50' := (hframe 50 (by decide) (by decide) (by decide) (by decide)).trans h50
    have h63' := (hframe 63 (by decide) (by decide) (by decide) (by decide)).trans h63
    have ptrEq : ptr+stride+stride*len = ptr+stride*(len+1) := by ring
    obtain ⟨fs,t,loop,ft,ep,ej,et,ef⟩ :=
      ih (i+1) (ptr+stride) e.bank (ptrEq ▸ hptr) (by omega) hp' h49'
        (by rw [h50']; congr 1; omega) hj' h63'
    refine ⟨_,_, .whileStep hg body loop, ?_, ep.trans (congrArg _ ptrEq), ?_, ?_, ?_⟩
    · rw [show 5*(len+1)+1 = (4+(5*len+1))+1 by omega]
      exact (ht.append ft).cons_tick
    · rw [ej]; congr 1; omega
    · rw [et, hs, h48, word_val _ _ (by omega), stridedSum, add_assoc]
    · intro j ha hb hc hd
      exact (ef j ha hb hc hd).trans (hframe j ha hb hc hd)

/-- Each valid column scan has at most one trace. -/
theorem sumColumn_unique {s t u : Bank w} {m mt mu : Memory w} {es fs}
    (a : Runs pub macros sumColumn s m es t mt) (b : Runs pub macros sumColumn s m fs u mu) :
    es = fs ∧ t = u ∧ mt = mu := a.unique_of_deterministic (by decide) b

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankHooks

/-! # Canonical hook words at a sewn terminal

A physical hook in the sewn layout already carries only the clipped interval.
Its local source index therefore starts at zero. At the gathered terminal the
interval starts at its public ordinal. Both orientation choices use that same
ordinal. The complete set of sparse rows forces every bit of the gathered word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open CellSparse Shortening Shortening.SeedIntervals Crossing
open scoped Classical

/-- Bind an already clipped physical hook to the common terminal word. -/
def directHook (desc : CutDescriptor) (hook gathered : Port) : Record :=
  .equal 1 desc.span hook (desc.terminalPort gathered)

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ) (siteName : N.Site → ℕ) (positive : N.Edge → Bool) (a : A)

private abbrev Old (d : Fin D) := {e : N.Edge // bin e = some (perm d a)}

private noncomputable abbrev W (d : Fin D) (e : Old N bin perm a d) := (layout N bin perm m).width (e.val,some (d,true))

/-- Every axis interval in the ordered matched bundle has its public old-cable preimage. -/
theorem prefixEdge_onto (d : Fin D) : Function.Surjective (prefixEdge N bin perm m a d) := by
  intro z
  have hbin := (bin_selected N bin perm m z.val).trans (by rw [z.property])
  refine ⟨⟨z.val.val.1,hbin⟩,Subtype.ext (Subtype.ext (Prod.ext rfl ?_))⟩
  have h := (Finset.mem_filter.mp z.val.property).2.1
  rw [z.property] at h
  exact h.symm

variable (s : Ports ((layout N bin perm m).cutWidths ((partition N bin perm m).part a)))

/-- The physical value on a specific retained source or destination hook. -/
noncomputable def hookBit (d : Fin D) (e : Old N bin perm a d) (source : Bool) (k : Fin (W N bin perm m a d e)) : Bool :=
  let z := (prefixEdge N bin perm m a d e).val
  if source then s (.inl z) k else s (.inr z) k

variable (hooks : ∀ d, Old N bin perm a d → Bool → Port) (terminal : Fin D × Bool → Port)
private theorem hook_interval_iff (d : Fin D) (e : Old N bin perm a d) (source : Bool)
    (boxes : List (List Factor)) (bank : ℕ → Bool)
    (hread : ∀ k, bank ((hooks d e source).atBit 0 k.val) = hookBit N bin perm m a s d e source k) :
    let B := bundle N bin perm m positive a
    let r := endpointRecord N bin perm m binName siteName positive a d e source
    (directHook r.wire (hooks d e source) (terminal (d,r.side))).Valid boxes bank ↔
        ∀ k : Fin (W N bin perm m a d e), let i := B.order d ⟨prefixEdge N bin perm m a d e,k⟩
          bank ((terminal (d,r.side)).atBit 0 i.val) = B.gather s (d,r.side) i := by
  intro B r
  have hw := descriptor_width N bin perm m binName e (some (d,true))
  have hslot (k : Fin (W N bin perm m a d e)) :=
    terminalPort_atBit N bin perm m binName positive a d e (terminal (d,r.side)) 0 k
  have hvalue (k : Fin (W N bin perm m a d e)) :=
    endpointRecord_gather N bin perm m binName siteName positive a d e source s k
  constructor
  · intro h k i
    exact (congrArg bank (hslot k)).symm.trans
      ((h 0 (by decide) k.val (k.isLt.trans_eq hw)).symm.trans
        ((hread k).trans (hvalue k).symm))
  · intro h copy hcopy k hk
    have hzero : copy = 0 := by omega
    subst copy
    let i : Fin (W N bin perm m a d e) := ⟨k,hk.trans_eq hw.symm⟩
    exact (hread i).trans ((hvalue i).symm.trans
      ((h i).symm.trans (congrArg bank (hslot i)).symm))


/-- Exactly the clipped rows owned by a specified terminal fix its gathered word;
the other cells' wire assignments can be chosen independently. -/
theorem directHooksOne_iff (t : Fin D × Bool) (boxes : List (List Factor)) (bank : ℕ → Bool)
    (hread : ∀ d e src, let r := endpointRecord N bin perm m binName siteName positive a d e src
      (d,r.side) = t → ∀ k, bank ((hooks d e src).atBit 0 k.val) = hookBit N bin perm m a s d e src k) :
    (∀ d e src, let r := endpointRecord N bin perm m binName siteName positive a d e src
      (d,r.side) = t → (directHook r.wire (hooks d e src) (terminal t)).Valid boxes bank) ↔
      ∀ k, bank ((terminal t).atBit 0 k.val) = (bundle N bin perm m positive a).gather s t k := by
  let B := bundle N bin perm m positive a
  obtain ⟨d,side⟩ := t
  constructor
  · intro h k
    obtain ⟨⟨z,i⟩,rfl⟩ := (B.order d).surjective k
    obtain ⟨e,rfl⟩ := prefixEdge_onto N bin perm m a d z
    have fromSide (src : Bool) (hs : (endpointRecord N bin perm m binName siteName positive a d e src).side = side) :
        bank ((terminal (d,side)).atBit 0 (B.order d ⟨prefixEdge N bin perm m a d e,i⟩).val) =
          B.gather s (d,side) (B.order d ⟨prefixEdge N bin perm m a d e,i⟩) := by
      have hpair := congrArg (Prod.mk d) hs
      have hi := hook_interval_iff N bin perm m binName siteName positive a s hooks terminal d e src boxes bank
        (hread d e src hpair)
      dsimp only at hi
      rw [hs] at hi
      exact hi.mp (h d e src hpair) i
    by_cases hs : positive e.val = side
    · exact fromSide true hs
    · have hn : (!(positive e.val)) = side := by cases he : positive e.val <;> cases side <;> simp_all
      exact fromSide false hn
  · intro h d' e src r he
    have hi := hook_interval_iff N bin perm m binName siteName positive a s hooks terminal d' e src boxes bank
      (hread d' e src he)
    dsimp only at hi
    change (directHook r.wire (hooks d' e src) (terminal (d',r.side))).Valid boxes bank ↔ _ at hi
    rw [he] at hi
    exact hi.mpr (fun _ => h _)

/-- In the assignment bank of each terminal's owning cell, the clipped-hook rows
recover the concatenated word at every public ordinal and both orientations. -/
theorem directHooksAt_iff
    (boxesAt : Fin D × Bool → List (List Factor)) (bankAt : Fin D × Bool → ℕ → Bool)
    (hread : ∀ d e source k, let r := endpointRecord N bin perm m binName siteName positive a d e source
      bankAt (d,r.side) ((hooks d e source).atBit 0 k.val) =
      hookBit N bin perm m a s d e source k) :
    (∀ d e source,
      let r := endpointRecord N bin perm m binName siteName positive a d e source
      (directHook r.wire (hooks d e source) (terminal (d,r.side))).Valid (boxesAt (d,r.side)) (bankAt (d,r.side))) ↔
      ∀ t k, bankAt t ((terminal t).atBit 0 k.val) = (bundle N bin perm m positive a).gather s t k := by
  let B := bundle N bin perm m positive a
  have one (d : Fin D) (e : Old N bin perm a d) (source : Bool) :=
    let r := endpointRecord N bin perm m binName siteName positive a d e source
    hook_interval_iff N bin perm m binName siteName positive a s hooks terminal d e source
      (boxesAt (d,r.side)) (bankAt (d,r.side)) (fun k => hread d e source k)
  constructor
  · intro h ⟨d,side⟩ k
    obtain ⟨⟨z,t⟩,rfl⟩ := (B.order d).surjective k
    obtain ⟨e,rfl⟩ := prefixEdge_onto N bin perm m a d z
    by_cases hs : positive e.val = side
    · exact hs ▸ (one d e true).mp (h d e true) t
    · have hn : (!(positive e.val)) = side := by
        cases he : positive e.val <;> cases side <;> simp_all
      exact hn ▸ (one d e false).mp (h d e false) t
  · intro h d e source
    exact (one d e source).mpr (fun _ => h _ _)

variable (boxes : List (List Factor)) (bank : ℕ → Bool)

/-- All the physical clipped-hook rows are valid exactly when the bank's gathered
terminal words agree with the bundle's true concatenation, at every public ordinal. -/
theorem directHooks_iff
    (hread : ∀ d e source k, bank ((hooks d e source).atBit 0 k.val) =
      hookBit N bin perm m a s d e source k) :
    (∀ d e source,
      let r := endpointRecord N bin perm m binName siteName positive a d e source
      (directHook r.wire (hooks d e source) (terminal (d,r.side))).Valid boxes bank) ↔
      ∀ t k, bank ((terminal t).atBit 0 k.val) = (bundle N bin perm m positive a).gather s t k :=
  directHooksAt_iff N bin perm m binName siteName positive a s hooks terminal (fun _ => boxes) (fun _ => bank) hread

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicPaddedCapacity

/-!
# Padded site and cable capacities over the full shortening history

The static old-edge rectangles reserve both hooks and a retained band, including
holes. Each combining round first places the complete arrays of all child packs
side by side and then reserves the actual bank templates. Congruence reduction
bounds the number of geometric seed tiles by the starting cover volume.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing
open scoped Classical

/-- Numbers of reserved site and cable identifiers in one stable pack. -/
structure Shape where
  /-- Number of reserved site records. -/
  sites : ℕ
  /-- Number of reserved cable records, including unused band names. -/
  edges : ℕ

/-- Global array length, counting a single query lane per available tile. -/
def Shape.volume (s : Shape) (tiles : ℕ) : ℕ := s.sites+s.edges+tiles+1

/-- Row-major disjoint union of complete child tables. -/
def Shape.parallel (s : Shape) (fan : ℕ) : Shape := ⟨fan*s.sites,fan*s.edges⟩

/-- An epoch's initial subdivision reserves up to `extra` interior sites per
old cable and up to `extra+1` resulting hop cables, including holes. -/
def Shape.subdivide (s : Shape) (extra : ℕ) : Shape :=
  ⟨s.sites+extra*s.edges,(extra+1)*s.edges⟩

/-- Actual capacity of one sparse successor serialization, including all
retained and cut band slots regardless of which histogram selects them. -/
noncomputable def Shape.sew {D m : ℕ} {K : Type*} [Field K] (s : Shape)
    (e : PaidIdentity K D m) (seeds : ℕ) : Shape :=
  ⟨StaticRows.siteCapacity e s.sites seeds,StaticRows.edgeCapacity e s.edges seeds⟩

/-- Congruence reduction gives enough distinct initial tiles for every
intermediate stage, uniformly in the varying cover level. -/
theorem tiles_mono (I : Type*) [Fintype I] {l z : ℕ} (h : l ≤ z) :
    Fintype.card (I → Deck l) ≤ Fintype.card (I → Deck z) :=
  Fintype.card_le_of_surjective (fun x i => deckReduction h (x i))
    (Function.Surjective.piMap fun _ : I => deckReduction_surjective h)

/-- Exact geometric seed arity, bounded using the common starting cover. -/
theorem seed_card_le (I B : Type*) [Fintype I] [Fintype B] {l z bins : ℕ}
    (h : l ≤ z) (hb : Fintype.card B ≤ bins) :
    Fintype.card ((I → Deck l) × B) ≤ Fintype.card (I → Deck z)*bins := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul (tiles_mono I h) hb

/-- Subdivision and pack replication multiply the linear volume only by
their fixed arities. -/
theorem Shape.subdivide_volume (s : Shape) (extra V : ℕ) :
    (s.subdivide extra).volume V ≤ (2*extra+1)*s.volume V := by
  simp only [Shape.volume,Shape.subdivide]
  nlinarith

theorem Shape.parallel_volume (s : Shape) {fan : ℕ} (hf : 1 ≤ fan) (V : ℕ) :
    (s.parallel fan).volume V ≤ fan*s.volume V := by
  simp only [Shape.volume,Shape.parallel]
  nlinarith [Nat.mul_le_mul_right (V+1) hf]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Fixed factor covering every rectangular old-band and seed allocation. -/
noncomputable def sewFactor (bins : ℕ) :=
  3*(2*D+1)+bins*(Fintype.card (StaticRows.TemplateSite e)+Fintype.card (StaticRows.TemplateEdge e))+1

theorem sewFactor_pos (bins : ℕ) : 1 ≤ sewFactor e bins := by unfold sewFactor; omega

/-- Concrete stable row capacity of a combine: K complete old arrays plus the
fixed cut and bank rectangles. Unused cable names are all charged in this bound. -/
theorem Shape.sew_volume (s : Shape) (bins V seeds : ℕ) (hs : seeds ≤ V*bins) :
    (s.sew e seeds).volume V ≤ sewFactor e bins*s.volume V := by
  let N := s.volume V
  let bank := Fintype.card (StaticRows.TemplateSite e)+Fintype.card (StaticRows.TemplateEdge e)
  let bands := 3*(2*D+1)
  have hsites : s.sites+V+1 ≤ N := by dsimp [N,Shape.volume]; omega
  have hedges : bands*s.edges ≤ bands*N := Nat.mul_le_mul_left _ (by dsimp [N,Shape.volume]; omega)
  have htiles : V ≤ N := by dsimp [N,Shape.volume]; omega
  have hb : seeds*bank ≤ bins*bank*N := (Nat.mul_le_mul_right _ hs).trans (by
    rw [show V*bins*bank = bins*bank*V by ring]
    exact Nat.mul_le_mul_left _ htiles)
  calc
    _ = s.sites+V+1 + bands*s.edges + seeds*bank := by
      simp only [Shape.volume,Shape.sew,StaticRows.edgeCapacity_eq,StaticRows.siteCapacity,bank,bands]; ring
    _ ≤ N + bands*N + bins*bank*N := Nat.add_le_add (Nat.add_le_add hsites hedges) hb
    _ = _ := by change _ = (bands+bins*bank+1)*N; ring

/-- State after `j` combining subrounds of one epoch. -/
noncomputable def combineRows (fan : ℕ) (seeds : ℕ → ℕ) (base : Shape) : ℕ → Shape
  | 0 => base
  | j+1 => ((combineRows fan seeds base j).parallel fan).sew e (seeds j)

/-- Capacity growth throughout the subrounds, even if every possible band
and bank is reserved at every stage. -/
theorem combineRows_le {fan : ℕ} (hf : 1 ≤ fan) (V bins : ℕ) (seeds : ℕ → ℕ)
    (hs : ∀ j, seeds j ≤ V*bins) (base : Shape) (j : ℕ) :
    (combineRows e fan seeds base j).volume V ≤ (sewFactor e bins*fan)^j * base.volume V := by
  induction j with
  | zero => simp [combineRows]
  | succ j ih =>
    calc
      _ ≤ sewFactor e bins*((combineRows e fan seeds base j).parallel fan).volume V :=
        Shape.sew_volume e _ _ _ _ (hs j)
      _ ≤ sewFactor e bins*(fan*((sewFactor e bins*fan)^j*base.volume V)) :=
        Nat.mul_le_mul_left _ ((Shape.parallel_volume _ hf _).trans (Nat.mul_le_mul_left _ ih))
      _ = _ := by rw [pow_succ]; ring

/-- The static pack at each epoch boundary. Rounding changes physical sites
and charge flags, while the row and cable shapes are those of the sewn layout. -/
noncomputable def epochRows (fan rounds extra : ℕ) (seeds : ℕ → ℕ → ℕ) (initial : Shape) : ℕ → Shape
  | 0 => initial
  | t+1 => combineRows e fan (seeds t) ((epochRows fan rounds extra seeds initial t).subdivide extra) rounds

/-- Total fixed row multiplier in one epoch, including subdivision and all pack copies. -/
noncomputable def epochFactor (fan rounds extra bins : ℕ) :=
  (sewFactor e bins*fan)^rounds*(2*extra+1)

theorem epochFactor_pos {fan : ℕ} (hf : 1 ≤ fan) (rounds extra bins : ℕ) :
    1 ≤ epochFactor e fan rounds extra bins := by
  exact Nat.mul_pos (Nat.one_le_pow _ _ (Nat.mul_pos (sewFactor_pos e bins) hf)) (by omega)

/-- Actual stable rectangle capacity at every epoch boundary. -/
theorem epochRows_le {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ) (seeds : ℕ → ℕ → ℕ)
    (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) (t : ℕ) :
    (epochRows e fan rounds extra seeds initial t).volume V ≤
      (epochFactor e fan rounds extra bins)^t * initial.volume V := by
  induction t with
  | zero => simp [epochRows]
  | succ t ih =>
    let old := epochRows e fan rounds extra seeds initial t
    calc
      _ ≤ (sewFactor e bins*fan)^rounds * (old.subdivide extra).volume V :=
        combineRows_le e hf V bins (seeds t) (hs t) _ rounds
      _ ≤ (sewFactor e bins*fan)^rounds *
          ((2*extra+1)*((epochFactor e fan rounds extra bins)^t*initial.volume V)) :=
        Nat.mul_le_mul_left _ ((old.subdivide_volume _ _).trans (Nat.mul_le_mul_left _ ih))
      _ = _ := by rw [pow_succ]; unfold epochFactor; ring

/-- Raw histogram inputs include the K children of the currently processed
node. One remaining combining step already pays for this replication. Thus
there is a single geometric-growth power per epoch, including padded holes. -/
theorem joinedRows_le {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ) (seeds : ℕ → ℕ → ℕ)
    (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) {t T j : ℕ} (ht : t<T) (hj : j<rounds) :
    let old := epochRows e fan rounds extra seeds initial t
    let sub := combineRows e fan (seeds t) (old.subdivide extra) j
    (sub.parallel fan).volume V ≤ (epochFactor e fan rounds extra bins)^T * initial.volume V := by
  intro old sub
  let C := sewFactor e bins*fan
  let G := epochFactor e fan rounds extra bins
  have hp : 1 ≤ C := Nat.mul_pos (sewFactor_pos e bins) hf
  have hfan : fan ≤ C := Nat.le_mul_of_pos_left fan (sewFactor_pos e bins)
  have pow : fan*C^j ≤ C^rounds := (Nat.mul_le_mul_right _ hfan).trans
    ((by rw [←pow_succ']; exact Nat.pow_le_pow_right hp hj : C*C^j ≤ C^rounds))
  have oldcap := epochRows_le e hf rounds extra V bins seeds hs initial t
  have subcap := combineRows_le e hf V bins (seeds t) (hs t) (old.subdivide extra) j
  calc
    _ ≤ fan*(C^j*((2*extra+1)*(G^t*initial.volume V))) :=
      (sub.parallel_volume hf _).trans (Nat.mul_le_mul_left _ (subcap.trans (Nat.mul_le_mul_left _
        ((old.subdivide_volume _ _).trans (Nat.mul_le_mul_left _ oldcap)))))
    _ = (fan*C^j)*((2*extra+1)*(G^t*initial.volume V)) := by ring
    _ ≤ C^rounds*((2*extra+1)*(G^t*initial.volume V)) := Nat.mul_le_mul_right _ pow
    _ = G^(t+1)*initial.volume V := by rw [pow_succ']; dsimp [G,epochFactor,C]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (epochFactor_pos e hf _ _ _) ht)

/-- Across the whole tree, the number of nodes at a level cancels the
fan-in powers already included in each node's rectangle. All levels thus
carry just one full leaf multiplicity, including every padded hole. -/
theorem tree_level_volume {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ) (seeds : ℕ → ℕ → ℕ)
    (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) {t T j : ℕ} (ht : t<T) (hj : j<rounds) :
    let old := epochRows e fan rounds extra seeds initial t
    let sub := combineRows e fan (seeds t) (old.subdivide extra) j
    fan^(rounds*T-(rounds*t+j+1))*(sub.parallel fan).volume V ≤
      (epochFactor e fan rounds extra bins)^T * initial.volume V := by
  intro old sub
  let F := sewFactor e bins
  let P := 2*extra+1
  let G := epochFactor e fan rounds extra bins
  have hF : 1 ≤ F := sewFactor_pos e bins
  have hP : 1 ≤ P := by dsimp [P]; omega
  have hdepth : rounds*t+j+1 ≤ rounds*T := by
    have hm := Nat.mul_le_mul_left rounds ht
    rw [Nat.mul_succ] at hm
    omega
  have hleaf : fan^(rounds*T-(rounds*t+j+1)) * fan^(rounds*t+j+1) = fan^(rounds*T) := by
    rw [←pow_add,Nat.sub_add_cancel hdepth]
  have each : (sub.parallel fan).volume V ≤
      fan^(rounds*t+j+1)*(F^(rounds*t+j)*P^(t+1))*initial.volume V := by
    have oldcap := epochRows_le e hf rounds extra V bins seeds hs initial t
    have subcap := combineRows_le e hf V bins (seeds t) (hs t) (old.subdivide extra) j
    apply (sub.parallel_volume hf _).trans
    apply (Nat.mul_le_mul_left fan (subcap.trans (Nat.mul_le_mul_left _
      ((old.subdivide_volume _ _).trans (Nat.mul_le_mul_left _ oldcap))))).trans_eq
    dsimp only [G,epochFactor,F,P]
    simp only [mul_pow,pow_add,pow_mul,pow_one]
    ring
  have Fbound := Nat.pow_le_pow_right hF (show rounds*t+j ≤ rounds*T by omega)
  have Pbound := Nat.pow_le_pow_right hP ht
  calc
    _ ≤ fan^(rounds*T-(rounds*t+j+1))*(fan^(rounds*t+j+1)*(F^(rounds*t+j)*P^(t+1))*initial.volume V) :=
      Nat.mul_le_mul_left _ each
    _ = fan^(rounds*T)*(F^(rounds*t+j)*P^(t+1))*initial.volume V := by
      rw [←hleaf]; ring
    _ ≤ fan^(rounds*T)*(F^(rounds*T)*P^T)*initial.volume V :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul Fbound Pbound))
    _ = _ := by dsimp [epochFactor,F,P]; simp only [mul_pow,pow_mul]; ring

/-- Summing over every epoch and combining subround charges at most
the number of levels times the single terminal tree capacity. -/
theorem tree_volume {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ) (seeds : ℕ → ℕ → ℕ)
    (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) (T : ℕ) :
    (∑ tj : Fin T × Fin rounds,
      let old := epochRows e fan rounds extra seeds initial tj.1.val
      let sub := combineRows e fan (seeds tj.1.val) (old.subdivide extra) tj.2.val
      fan^(rounds*T-(rounds*tj.1.val+tj.2.val+1))*(sub.parallel fan).volume V) ≤
      T*rounds*((epochFactor e fan rounds extra bins)^T*initial.volume V) := by
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using
    Finset.sum_le_sum (s := Finset.univ) fun (tj : Fin T × Fin rounds) _ =>
      tree_level_volume e hf rounds extra V bins seeds hs initial tj.1.isLt tj.2.isLt

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end
