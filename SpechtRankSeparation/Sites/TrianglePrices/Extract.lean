module
public import SpechtRankSeparation.Sites.TrianglePrices.Gate
public import OAI.LinearAlgebra.SpectralBooks.CopyLabelTensor
public import OAI.LinearAlgebra.SpectralBooks.DiagonalProduct

@[expose] public section

/-! Read the copied bit, correct the sign on the last leg, and recover a
diagonal on sites 123 times the excitation on 023. -/
noncomputable section
open Finset
open scoped Classical
namespace TrianglePrices
open OAI.LinearAlgebra.SpectralBooks
open SiteTensor

theorem choose_rows {ι : Type} [Fintype ι] (X Y : Raw.{0} ι ℂ)
    (r : ∀ i, X.Leg i → Y.Leg i) (v : ∀ i, X.Leg i → ℂ)
    (he : ∀ z, X.coeff z = Y.coeff (fun i => r i (z i)) * ∏ i, v i (z i)) :
    X.Restricts Y := by
  refine ⟨fun i a b => if b = r i a then v i a else 0,fun z => ?_⟩
  rw [he]
  simp_rw [Fintype.prod_ite_zero]
  simp [← funext_iff,mul_ite]

theorem excite_formula (z : Fin 3 → Bit) :
    excite.coeff z =
      (hit (z 0) 1 * hit (z 1) 0 + hit (z 0) 0 * hit (z 1) 1) * hit (z 2) 0 +
        hit (z 0) 0 * hit (z 1) 0 * hit (z 2) 1 := by
  have he (s : Fin 3) : z = basis3 s ↔
      z 0 = basis3 s 0 ∧ z 1 = basis3 s 1 ∧ z 2 = basis3 s 2 := by
    constructor
    · intro h
      exact ⟨congrFun h 0,congrFun h 1,congrFun h 2⟩
    · rintro ⟨h₁,h₂,h₃⟩
      funext i
      fin_cases i <;> assumption
  change Crossing.basisTensor basis3 z = _
  simp only [Crossing.basisTensor,Fin.sum_univ_three,he]
  generalize z 0 = x, z 1 = y, z 2 = w
  fin_cases x <;> fin_cases y <;> fin_cases w <;> norm_num [basis3,hit]

theorem leading_zero {x i j v k : Bit} (h : i ≠ v) : leading x i j v k = 0 := by
  fin_cases i <;> fin_cases v <;> first | contradiction | simp [leading,hit]

theorem same_bit (p : ∀ i, target.Leg i) (hp : target.coeff p ≠ 0) :
    p 1 = (p 2).2 := by
  exact by_contra fun h => hp (leading_zero h)

def signAt (k s : Bit) : ℂ := if k=1 ∧ s=0 then -1 else 1

theorem sign_correction (x i j k : Bit) :
    leading x i j i k * signAt k i = excite.coeff ![x,j,k] := by
  rw [excite_formula]
  fin_cases i <;> fin_cases k <;> fin_cases x <;> fin_cases j <;> norm_num [signAt,leading,hit]

abbrev copied := target.appendLabel 3 Bit (fun p => p 1)
abbrev tripleBit := Raw.diagonal (Fin 3) ℂ Bit
abbrev recorded := (excite.group outer).mul (tripleBit.group rightSide)

def readRows (i : Fin 4) : recorded.Leg i → copied.Leg i :=
  four (A:= fun i => recorded.Leg i → copied.Leg i)
    (fun x => (x.1 ⟨0,rfl⟩,fun _ => 0))
    (fun x => (x.2 ⟨0,rfl⟩,fun _ => 0))
    (fun x => ((x.1 ⟨1,rfl⟩,x.2 ⟨1,rfl⟩),fun _ => 0))
    (fun x => (x.1 ⟨2,rfl⟩,fun _ => x.2 ⟨2,rfl⟩)) i

def correctRows (i : Fin 4) : recorded.Leg i → ℂ :=
  four (A:= fun i => recorded.Leg i → ℂ) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun x => signAt (x.1 ⟨2,rfl⟩) (x.2 ⟨2,rfl⟩)) i

theorem bit_formula (z : Fin 3 → Bit) :
    tripleBit.coeff z = if z 1=z 0 ∧ z 2=z 0 then 1 else 0 := by
  rw [Raw.diagonal_coeff_at 0]
  congr! 1
  exact ⟨fun h => ⟨h 1,h 2⟩,fun ⟨h₁,h₂⟩ i => by fin_cases i <;> first | rfl | assumption⟩

theorem record_restricts : recorded.Restricts copied := by
  apply choose_rows recorded copied readRows correctRows
  intro p
  let u : Fin 3 → Bit := fun i => (p (outer i)).1 ⟨i,rfl⟩
  let v : Fin 3 → Bit := fun i => (p (rightSide i)).2 ⟨i,rfl⟩
  rw [Fin.prod_univ_four]
  change excite.coeff u * tripleBit.coeff v =
    (@ite ℂ (v 2 = v 0) (Classical.propDecidable _) (leading (u 0) (v 0) (u 1) (v 1) (u 2)) 0) *
      (1 * 1 * 1 * signAt (u 2) (v 2))
  rw [bit_formula,one_mul,one_mul]
  by_cases h₂ : v 2 = v 0
  · by_cases h₁ : v 1 = v 0
    · rw [h₁,h₂,ite_eq_left ⟨rfl,rfl⟩,ite_eq_left rfl,mul_one,one_mul,sign_correction]
      congr 1
      funext i
      fin_cases i <;> rfl
    · simp [h₁,h₂,leading_zero (Ne.symm h₁)]
  · simp [h₂]

theorem excite_ne_zero : excite.coeff ≠ 0 := by
  intro h
  have hh := congrFun h (![1,0,0] : Fin 3 → Bit)
  rw [excite_formula] at hh
  simp [hit] at hh

theorem tripleBit_ne_zero : tripleBit.coeff ≠ 0 := by
  intro h
  have hh := congrFun h (fun _ => 0 : Fin 3 → Bit)
  change tripleBit.coeff (fun _ => (0:Bit)) = (0 : ℂ) at hh
  rw [bit_formula] at hh
  simp at hh

end TrianglePrices
