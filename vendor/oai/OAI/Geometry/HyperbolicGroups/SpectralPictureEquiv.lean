module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Extracted the required lemmas from IndexedFillingValue. -/
public import OAI.Geometry.HyperbolicGroups.IndexedFace
public import OAI.Geometry.HyperbolicGroups.PictureEuler

@[expose] public section

/- Extracted from OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15,
   OAI/Geometry/HyperbolicGroups/IndexedFillingValue.lean. See LICENSE. -/
namespace OAI.HyperbolicObstruction.PictureSwitch
noncomputable section
section
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

lemma cycles_equiv (f : Perm D) (g : Perm E) (e : D ≃ E)
    (h : ∀ x, e (f x) = g (e x)) : cycles f = cycles g := by
  have hs : ∀ x, e.symm (g x) = f (e.symm x) := by
    intro x
    apply e.injective
    simp only [apply_symm_apply,h]
  let q : Quotient (SameCycle.setoid f) ≃ Quotient (SameCycle.setoid g) := {
    toFun := Quotient.map e (fun _ _ => semiconj_perm_sameCycle h)
    invFun := Quotient.map e.symm (fun _ _ => semiconj_perm_sameCycle hs)
    left_inv := by
      intro x; induction x using Quotient.inductionOn with
      | h x => simp only [Quotient.map_mk,symm_apply_apply]
    right_inv := by
      intro x; induction x using Quotient.inductionOn with
      | h x => simp only [Quotient.map_mk,apply_symm_apply] }
  rw [cycles_eq_card_classes,cycles_eq_card_classes]
  exact_mod_cast Nat.card_congr q

end

section
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
namespace PictureMap
variable (M : PictureMap D) (N : PictureMap E) (e : D ≃ E)
  (hf : ∀ x, e (M.face x) = N.face (e x)) (he : ∀ x, e (M.edge x) = N.edge (e x))

include hf he

lemma euler_equiv : M.euler = N.euler := by
  have hv : ∀ x, e (M.vertex x) = N.vertex (e x) := by
    intro x; simp only [vertex,mul_apply,hf,he]
  rw [euler,euler,cycles_equiv M.vertex N.vertex e hv,cycles_equiv M.face N.face e hf,
    Fintype.card_congr e]

omit [DecidableEq D] [DecidableEq E] in
lemma components_equiv (x y : D) : M.components x y ↔ N.components (e x) (e y) := by
  have h₁ : M.components ≤ N.components.comap e := by
    apply M.components_le
    · intro x; change N.components (e x) (e (M.face x)); rw [hf]
      exact N.face_le_components SameCycle.rfl.apply_right
    · intro x; change N.components (e x) (e (M.edge x)); rw [he]
      exact N.edge_le_components SameCycle.rfl.apply_right
  have hf' : ∀ x, e.symm (N.face x) = M.face (e.symm x) := by
    intro x; apply e.injective; simp only [apply_symm_apply,hf]
  have he' : ∀ x, e.symm (N.edge x) = M.edge (e.symm x) := by
    intro x; apply e.injective; simp only [apply_symm_apply,he]
  have h₂ : N.components ≤ M.components.comap e.symm := by
    apply N.components_le
    · intro x; change M.components (e.symm x) (e.symm (N.face x)); rw [hf']
      exact M.face_le_components SameCycle.rfl.apply_right
    · intro x; change M.components (e.symm x) (e.symm (N.edge x)); rw [he']
      exact M.edge_le_components SameCycle.rfl.apply_right
  exact ⟨fun h => h₁ h,fun h => by simpa only [Setoid.comap_rel,symm_apply_apply] using h₂ h⟩

omit [DecidableEq D] [DecidableEq E] in
lemma components_card_equiv : Nat.card (Quotient M.components) = Nat.card (Quotient N.components) := by
  let q : Quotient M.components ≃ Quotient N.components := {
    toFun := Quotient.map e (fun _ _ h => (components_equiv M N e hf he _ _).mp h)
    invFun := Quotient.map e.symm (by
      intro x y h
      apply (components_equiv M N e hf he _ _).mpr
      simpa only [apply_symm_apply] using h)
    left_inv := by
      intro x; induction x using Quotient.inductionOn with
      | h x => simp only [Quotient.map_mk,symm_apply_apply]
    right_inv := by
      intro x; induction x using Quotient.inductionOn with
      | h x => simp only [Quotient.map_mk,apply_symm_apply] }
  exact Nat.card_congr q

lemma genusZero_equiv : M.GenusZero ↔ N.GenusZero := by
  simp only [GenusZero,euler_equiv M N e hf he,components_card_equiv M N e hf he]

end PictureMap
end

end
end OAI.HyperbolicObstruction.PictureSwitch
