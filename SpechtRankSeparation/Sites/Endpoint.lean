module
public import SpechtRankSeparation.Sites.TrianglePrices.Strip
public import SpechtRankSeparation.Sites.Transport

@[expose] public section

/-! Recover the three-site value from the excitation and take a single
point for all three-way partitions. -/
noncomputable section
open Finset Real
open scoped Classical
namespace SpechtRankSeparation.Sites
open OAI.LinearAlgebra.SpectralBooks
open SiteTensor
open TrianglePrices

def fromBit (t : Bit) : Slots 1 := if t=1 then univ else ∅

theorem excite_full : excite.Restricts (raw (full 1)) := by
  apply choose_rows excite (raw (full 1))
    (SpechtRankSeparation.Sites.three (A:= fun i => excite.Leg i → (raw (full 1)).Leg i) fromBit fromBit fromBit) (fun _ _ => 1)
  intro z
  rw [prod_const_one,mul_one]
  change excite.coeff z = full 1 (fromBit (z 0)) (fromBit (z 1)) (fromBit (z 2))
  rw [excite_formula]
  change Fin 3 → Bit at z
  generalize z 0 = x, z 1 = y, z 2 = w
  fin_cases x <;> fin_cases y <;> fin_cases w <;>
    norm_num [hit,fromBit,full,BoundaryWork.separate]

theorem prices_at_equilateral {d : ℕ} (P : SpectralPlacementPrices ℂ (Space d))
    (x y z : Space d) (he : Equilateral x y z) :
    width P he = 3 * dist x y / 2 ∧ width P he ≤ P.price (raw (full 1)) (place he) := by
  change P.price (Raw.diagonal (Fin 3) ℂ (Fin 2)) ![x,y,z] = _ ∧
    P.price (Raw.diagonal (Fin 3) ℂ (Fin 2)) ![x,y,z] ≤ P.price (raw (full 1)) ![x,y,z]
  rw [diagonal_price]
  constructor
  · rw [← he.2.1, ← he.2.2]
    ring
  · exact (charge_strip P x y z).trans (price_le P ![x,y,z] excite_full)

end SpechtRankSeparation.Sites
