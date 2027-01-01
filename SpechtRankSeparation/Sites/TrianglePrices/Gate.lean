module
public import Mathlib.Analysis.Complex.Basic
public import OAI.LinearAlgebra.SpectralBooks.SpectralSpace
public import OAI.LinearAlgebra.SpectralBooks.PriceOrdinary
public import OAI.LinearAlgebra.SpectralBooks.SiteTensor.Diagonal
public import OAI.LinearAlgebra.SpectralBooks.SiteTensor.Nonzero
public import OAI.LinearAlgebra.SpectralBooks.ZariskiCurve

@[expose] public section

/-! A four-site specialization of the two-site uncrossing operation.
The input triangles have vertices 012 and 123. Keep only the excitation
on 023 in the output and the shared bit at 1 and 2. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace TrianglePrices
open OAI.LinearAlgebra.SpectralBooks
open SiteTensor

abbrev Bit := Fin 2

abbrev three {A : Fin 3 → Sort _} (x : A 0) (y : A 1) (z : A 2) :
    (i : Fin 3) → A i
  | 0 => x
  | 1 => y
  | 2 => z

abbrev four {A : Fin 4 → Sort _} (x : A 0) (y : A 1) (z : A 2) (w : A 3) :
    (i : Fin 4) → A i
  | 0 => x
  | 1 => y
  | 2 => z
  | 3 => w

def basis3 (i j : Fin 3) : Bit := if i=j then 1 else 0

abbrev excite : Raw.{0} (Fin 3) ℂ :=
  ⟨fun _ => Bit, fun _ => inferInstance, Crossing.basisTensor basis3⟩

abbrev leftSide : Fin 3 → Fin 4 := ![0,1,2]
abbrev rightSide : Fin 3 → Fin 4 := ![1,2,3]
abbrev outer : Fin 3 → Fin 4 := ![0,2,3]

abbrev double : Raw.{0} (Fin 4) ℂ :=
  (excite.group leftSide).mul (excite.group rightSide)

def pairTerm (s : Fin 3 × Fin 3) (i : Fin 4) : double.Leg i :=
  (fun j => basis3 s.1 j.val, fun j => basis3 s.2 j.val)

theorem pair_coeff : double.coeff = Crossing.basisTensor pairTerm := by
  funext x
  let p := fun i => (x (leftSide i)).1 ⟨i,rfl⟩
  let q := fun i => (x (rightSide i)).2 ⟨i,rfl⟩
  have ht (i j : Fin 3) : x = pairTerm (i,j) ↔ p = basis3 i ∧ q = basis3 j := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · rintro ⟨hp,hq⟩
      funext t
      apply Prod.ext
      · funext r
        obtain ⟨a,rfl⟩ := r
        exact congrFun hp a
      · funext r
        obtain ⟨b,rfl⟩ := r
        exact congrFun hq b
  change (Crossing.basisTensor basis3 p : ℂ) * Crossing.basisTensor basis3 q = _
  simp only [Crossing.basisTensor,Fintype.sum_prod_type,sum_mul,mul_sum,ht,ite_mul,
    one_mul,zero_mul,← ite_and]
  rw [Finset.sum_comm]
  congr! 3

def hit (a b : Bit) : ℂ := if a=b then 1 else 0

def leading (x i j v k : Bit) : ℂ :=
  (hit i 0 * hit v 0 + hit i 1 * hit v 1) *
    ((hit x 1 * hit j 0 + hit x 0 * hit j 1) * hit k 0) +
  (hit i 1 * hit v 1 - hit i 0 * hit v 0) * hit x 0 * hit j 0 * hit k 1

def errorTerm (x i j v k : Bit) : ℂ :=
  hit i 0 * hit v 1 * (hit x 1 * hit j 0 + hit x 0 * hit j 1) * hit k 1

abbrev target : Raw.{0} (Fin 4) ℂ where
  Leg := four (A:=fun _ => Type) Bit Bit (Bit × Bit) Bit
  finiteLeg := four (inferInstanceAs (Fintype Bit)) (inferInstanceAs (Fintype Bit))
    (inferInstanceAs (Fintype (Bit × Bit))) (inferInstanceAs (Fintype Bit))
  coeff a := leading (a 0) (a 1) (a 2).1 (a 2).2 (a 3)

def family (a : ∀ i, target.Leg i) : ℂ[X] :=
  C (target.coeff a) + X^2 * C (errorTerm (a 0) (a 1) (a 2).1 (a 2).2 (a 3))

def sideMap (t : ℂ) (v u : Bit) : ℂ :=
  if u=0 then hit v 0 else t * hit v 1

def fstMap (t : ℂ) (v a b : Bit) : ℂ :=
  if a=0 then (if b=0 then hit v 0 else t⁻¹ * hit v 1)
  else (if b=0 then t⁻¹ * hit v 1 else 0)

def sndMap (t : ℂ) (j v a b : Bit) : ℂ :=
  if a=0 then (if b=0 then hit j 0 * hit v 1 else t⁻¹ * hit j 0 * hit v 0)
  else (if b=0 then t * hit j 1 * hit v 1 - t⁻¹ * hit j 0 * hit v 0
        else hit j 1 * hit v 0)

def gate (t : ℂ) (i : Fin 4) : target.Leg i → double.Leg i → ℂ :=
  four (A:= fun i => target.Leg i → double.Leg i → ℂ)
    (fun x u => sideMap t x (u.1 ⟨0,rfl⟩))
    (fun i u => fstMap t i (u.1 ⟨1,rfl⟩) (u.2 ⟨0,rfl⟩))
    (fun j u => sndMap t j.1 j.2 (u.1 ⟨2,rfl⟩) (u.2 ⟨1,rfl⟩))
    (fun k u => sideMap t k (u.2 ⟨2,rfl⟩)) i

theorem gate_eval (t : ℂ) (ht : t ≠ 0) (a : ∀ i, target.Leg i) :
    (family a).eval t = ∑ s, ∏ i, gate t i (a i) (pairTerm s i) := by
  have he (s : Fin 3 × Fin 3) :
      (∏ i, gate t i (a i) (pairTerm s i)) =
      sideMap t (a 0) (basis3 s.1 0) *
      fstMap t (a 1) (basis3 s.1 1) (basis3 s.2 0) *
      sndMap t (a 2).1 (a 2).2 (basis3 s.1 2) (basis3 s.2 1) *
      sideMap t (a 3) (basis3 s.2 2) := by
    rw [Fin.prod_univ_four]
    rfl
  simp only [family,eval_add,eval_mul,eval_pow,eval_C,eval_X,Fintype.sum_prod_type,
    Fin.sum_univ_three,he]
  change leading (a 0) (a 1) (a 2).1 (a 2).2 (a 3) + t ^ 2 * _ = _
  norm_num [basis3, leading, errorTerm, sideMap, fstMap, sndMap]
  field_simp
  ring

theorem gate_closure : target.coeff ∈ affineZariskiClosure
    {S | Crossing.IsRestriction S double.coeff} := by
  have ht (t : ℂ) (ht : t ≠ 0) : (fun x => (family x).eval t) ∈
      {S | Crossing.IsRestriction S double.coeff} := by
    change Crossing.IsRestriction _ _
    rw [pair_coeff]
    exact (Crossing.restriction_basisTensor_iff _ _).mpr ⟨gate t,gate_eval t ht⟩
  have hh := polynomialCurve_zero_mem_affineZariskiClosure family ht
  simpa only [family,eval_add,eval_mul,eval_C,eval_X,eval_pow,zero_pow (by decide : 2 ≠ 0),
    zero_mul,add_zero] using hh

end TrianglePrices
