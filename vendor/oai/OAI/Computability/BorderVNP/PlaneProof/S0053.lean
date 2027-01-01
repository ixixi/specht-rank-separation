module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0043
public import OAI.Computability.BorderVNP.PlaneProof.S0040
public import OAI.Computability.BorderVNP.PlaneProof.S0030

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PrivatePlacementSupplied

/-! # The supplied prefix in the actual packed network's cell-bank addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.PrivateBank

open Crossing CellAddresses Function
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0040 (endRow)
open scoped Classical

variable {D C m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin C)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- All supplied words of all cells, including each oriented crossing incidence and
each actual attached external port. -/
abbrev SuppliedWord := (c : Fin C) × Supplied N cell c

private noncomputable def rowBounded (c : Fin C) : Supplied N cell c ↪ Fin ((m+m)+n) :=
  (((endRow N cell c edgeID).trans finSumFinEquiv.toEmbedding).sumMap
    ((Embedding.subtype _).trans portID)).trans finSumFinEquiv.toEmbedding

/-- Number supplied words first by their cell and then by the native sparse cable and
port row inside that cell. -/
noncomputable def suppliedID : SuppliedWord N cell ↪ Fin (C*((m+m)+n)) where
  toFun x := finProdFinEquiv (x.1,rowBounded N cell edgeID portID x.1 x.2)
  inj' := by
    rintro ⟨c,a⟩ ⟨c',b⟩ eq
    have parts := finProdFinEquiv.injective eq
    obtain rfl : c = c' := congrArg Prod.fst parts
    exact congrArg (Sigma.mk c) ((rowBounded N cell edgeID portID c).injective (congrArg Prod.snd parts))

/-- Width of a supplied network word, on its actual owning cell. -/
def supplyWidth (x : SuppliedWord N cell) := suppliedWidth N cell x.1 x.2

/-- In the original network's physical supplied bank, the cell-keyed total is the
sum of its true crossing and argument widths. -/
theorem dataSlabs_size (c : Fin C) :
    DataSlabs.size (fun x : SuppliedWord N cell => x.1) (supplyWidth N cell) c = suppliedSize N cell c := by
  rw [DataSlabs.size, Fintype.sum_sigma]
  rw [Finset.sum_eq_single c]
  · simp only [supplyWidth,suppliedSize,ite_true]
    apply Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
    exact fun _ _ => rfl
  · intro c' _ ne; simp [ne]
  · simp

/-- The within-cell prefix in the global supplied-word table agrees exactly with the
cell-local ordinal used by the native packet-scatter and private-cell compiler. -/
theorem dataSlabs_base (c : Fin C) (a : Supplied N cell c) :
    DataSlabs.base (fun x : SuppliedWord N cell => x.1)
      ((suppliedID N cell edgeID portID).trans Fin.valEmbedding) (supplyWidth N cell) ⟨c,a⟩ =
      CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) a := by
  rw [DataSlabs.base, CellSlabs.start, Fintype.sum_sigma]
  rw [Finset.sum_eq_single c]
  · apply Finset.sum_congr rfl
    intro b _
    have ib : (rowBounded N cell edgeID portID c b).val = suppliedRow N cell c edgeID portID b := rfl
    have ia : (rowBounded N cell edgeID portID c a).val = suppliedRow N cell c edgeID portID a := rfl
    change (if (finProdFinEquiv (c,rowBounded N cell edgeID portID c b)).val <
      (finProdFinEquiv (c,rowBounded N cell edgeID portID c a)).val then
      (if c = c then suppliedWidth N cell c b else 0) else 0) = _
    simp only [finProdFinEquiv_apply_val, ib, ia, Nat.add_lt_add_iff_right,ite_true]
  · intro c' _ ne
    apply Finset.sum_eq_zero; intro b _
    change (if _ then (if c' = c then _ else 0) else 0) = 0
    simp [ne]
  · simp

/-- The attached external port is an actual supplied word. Distinct port indices
remain distinct even when their sites are packed into the same cell. -/
def suppliedPort : P ↪ SuppliedWord N cell where
  toFun p := ⟨cell (N.attach p),.inr ⟨p,rfl⟩⟩
  inj' := by
    intro p q h
    let port? : SuppliedWord N cell → Option P := fun x => x.2.elim (fun _ => none) (fun a => some a.val)
    exact Option.some.inj (congrArg port? h)

end Packing.Directory.PrivateBank

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.OrderedRankDescent

/-!
# Characteristic invariance of ordered border size

The constants of a fixed ordered circuit may be replaced by independent scalar
parameters. An equation for its degree component over an infinite field therefore
continues to hold over every extension. This permits the two-cut dichotomy to be
run over a single algebraic closure for each characteristic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Ordered

open MvPolynomial
open VPVNP

/-- Extending the scalars of a circuit extends each formal word coefficient. -/
theorem coefficients_mapConstants {R S σ : Type*} [CommRing R] [CommRing S] {m : ℕ}
    (d : ℕ) (c : Circuit R σ m) (f : R →+* S) :
    coefficients d (output (c.mapConstants f)) = f ∘ coefficients d (output c) := by
  let h := MonoidAlgebra.mapRingHom (FreeMonoid σ) f
  have he : output (c.mapConstants f) = h (output c) := by
    unfold output Circuit.mapConstants
    rw [Circuit.eval_subst, Circuit.eval_hom]
    congr 1
    · funext r
      simp [h]
    · funext i
      simp [h]
  rw [he]
  funext a
  exact MonoidAlgebra.coeff_mapRingHom f _ _

private theorem eval_generic_word {K T α σ : Type*} [Field K] [CommRing T] {m d : ℕ}
    (c : Circuit (MvPolynomial α K) σ m) (t : MvPolynomial (Fin d → σ) K)
    (f : MvPolynomial α K →+* T) :
    eval₂ (f.comp C) (coefficients d (output (c.mapConstants f))) t =
      f (eval₂ C (coefficients d (output c)) t) := by
  rw [hom_eval₂, coefficients_mapConstants]
  rfl

variable {K E σ : Type*} [Field K] [Field E] [Algebra K E]

/-- Polynomial equations for the finite-gate image over an infinite field remain
valid after extending the scalar labels and coefficients. -/
theorem degreeImage_equation_extend [Infinite K] {d s : ℕ}
    (t : MvPolynomial (Fin d → σ) K)
    (ht : ∀ v ∈ degreeImage K σ d s, eval v t = 0) :
    ∀ v ∈ degreeImage E σ d s, eval v (map (algebraMap K E) t) = 0 := by
  rintro _ ⟨m, hm, c, rfl⟩
  let g := c.mapConstants (X : E → MvPolynomial E K)
  let u := eval₂ C (coefficients d (output g)) t
  have hu : u = 0 := by
    apply MvPolynomial.funext
    intro a
    rw [map_zero, ← eval_generic_word g t (eval a)]
    have ha : (eval a).comp C = RingHom.id K := by ext z; simp
    simpa only [ha, eval₂_id] using ht _ ⟨m, hm, g.mapConstants (eval a), rfl⟩
  let f := (aeval (id : E → E) : MvPolynomial E K →ₐ[K] E).toRingHom
  have hc : g.mapConstants f = c := by
    rw [Circuit.mapConstants_comp]
    apply Circuit.mapConstants_self
    intro x _
    simp [f]
  have hf : f.comp C = algebraMap K E := by ext x; simp [f]
  rw [eval_map, ← hf, ← hc, eval_generic_word]
  change f u = 0
  rw [hu, map_zero]

/-- Closure membership for a word coefficient vector over an infinite ground
field is invariant under extension of the ambient field. -/
theorem degreeImage_closure_extend_iff [Infinite K] {d s : ℕ} (v : (Fin d → σ) → K) :
    (algebraMap K E ∘ v) ∈ imageClosure (degreeImage E σ d s) ↔
    v ∈ imageClosure (degreeImage K σ d s) := by
  constructor
  · intro h t ht
    have he := h (map (algebraMap K E) t) (degreeImage_equation_extend t ht)
    rw [← map_eval] at he
    exact (algebraMap K E).injective (he.trans (map_zero _).symm)
  · apply map_mem_imageClosure
    rintro _ ⟨m, hm, c, rfl⟩
    exact ⟨m, hm, c.mapConstants (algebraMap K E), coefficients_mapConstants ..⟩

private theorem rowImage_extend_iff [Infinite K] (n s : ℕ) (signed : Bool) :
    coefficients n (rowPolynomial E n signed) ∈ imageClosure (degreeImage E _ n s) ↔
      coefficients n (rowPolynomial K n signed) ∈ imageClosure (degreeImage K _ n s) := by
  rw [← map_rowPolynomial (algebraMap K E) n signed]
  have he : coefficients n (MonoidAlgebra.mapRingHom _ (algebraMap K E) (rowPolynomial K n signed)) =
      algebraMap K E ∘ coefficients n (rowPolynomial K n signed) := by
    funext a
    exact MonoidAlgebra.coeff_mapRingHom ..
  rw [he, degreeImage_closure_extend_iff]

private theorem rowSize_le_iff (F : Type*) [Field F] (n s : ℕ) (signed : Bool) :
    borderSize n (rowPolynomial F n signed) ≤ s ↔
      coefficients n (rowPolynomial (AlgebraicClosure F) n signed) ∈
        imageClosure (degreeImage (AlgebraicClosure F) _ n s) := by
  rw [borderSize_le_iff, ← map_rowPolynomial (algebraMap F (AlgebraicClosure F)) n signed]
  have he : coefficients n (MonoidAlgebra.mapRingHom _ (algebraMap F (AlgebraicClosure F))
      (rowPolynomial F n signed)) = fun a =>
        algebraMap F (AlgebraicClosure F) (coefficients n (rowPolynomial F n signed) a) := by
    funext a
    exact MonoidAlgebra.coeff_mapRingHom ..
  rw [he]
  rfl

/-- The ordered border size of either row-permutation family is invariant under field
extensions, with the algebraic closure convention on both sides. -/
theorem row_borderSize_extension (n : ℕ) (signed : Bool) :
    borderSize n (rowPolynomial E n signed) = borderSize n (rowPolynomial K n signed) := by
  let : Algebra K (AlgebraicClosure E) :=
    ((algebraMap E (AlgebraicClosure E)).comp (algebraMap K E)).toAlgebra
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure E := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure E) := i.toRingHom.toAlgebra
  have hi (s : ℕ) : borderSize n (rowPolynomial E n signed) ≤ s ↔
      borderSize n (rowPolynomial K n signed) ≤ s := by
    rw [rowSize_le_iff, rowSize_le_iff]
    exact rowImage_extend_iff (K := AlgebraicClosure K) (E := AlgebraicClosure E) n s signed
  exact Nat.le_antisymm ((hi _).mpr le_rfl) ((hi _).mp le_rfl)

/-- The ordered border circuit size of the row permanent and row determinant depends
only on the characteristic. In characteristic zero it equals its value over the rationals. -/
theorem row_borderSize_characteristic (F E : Type*) [Field F] [Field E] (q n : ℕ)
    [CharP F q] [CharP E q] (signed : Bool) :
    borderSize n (rowPolynomial F n signed) = borderSize n (rowPolynomial E n signed) := by
  have through (k : Type) [Field k] [Algebra k F] [Algebra k E] :
      borderSize n (rowPolynomial F n signed) = borderSize n (rowPolynomial E n signed) :=
    (row_borderSize_extension (K := k) (E := F) n signed).trans
      (row_borderSize_extension (K := k) (E := E) n signed).symm
  rcases CharP.char_is_prime_or_zero F q with hp | rfl
  · let : Fact q.Prime := ⟨hp⟩
    let := ZMod.algebra F q
    let := ZMod.algebra E q
    exact through (ZMod q)
  · let := CharP.charP_to_charZero F
    let := CharP.charP_to_charZero E
    exact through ℚ

end Ordered

end BorderVNP
end Computability
end OAI

end
