module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0027
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.GroupTheory.OrderOfElement
public import OAI.Computability.BorderVNP.PlaneProof.S0028
public import OAI.Computability.BorderVNP.PlaneProof.S0004
public import Mathlib.Data.Fin.VecNotation
public import OAI.Computability.BorderVNP.PlaneProof.S0026
public import OAI.Computability.BorderVNP.PlaneProof.S0003

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzMatrix

/-!
# Real matrix representation of the congruence order

Over the reals, `i` is diagonal with entries `√2,-√2` and
`j` has off-diagonal entries `3,1`. We retain the integral coordinates for
the congruence computations and use this faithful representation in the geometric host.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix
open scoped Matrix

/-- The real matrix algebra used to model the quaternion order. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- Real splitting of the integral quaternion order. -/
noncomputable def split : Order →+* Mat where
  toFun x := !![(x.re : ℝ) + Real.sqrt 2*x.imI, 3*x.imJ + 3*Real.sqrt 2*x.imK;
                (x.imJ : ℝ) - Real.sqrt 2*x.imK, (x.re : ℝ) - Real.sqrt 2*x.imI]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_mul' x y := by
    rcases x with ⟨a,b,c,d⟩
    rcases y with ⟨e,f,g,h⟩
    have ht := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [QuaternionAlgebra.mk_mul_mk,Matrix.mul_apply,Fin.sum_univ_two] <;>
      ring_nf <;> rw [ht] <;> ring

/-- The reduced norm becomes the ordinary matrix determinant. -/
theorem det_split (x : Order) : (split x).det = norm x := by
  rcases x with ⟨a,b,c,d⟩
  simp [Matrix.det_fin_two,split,norm]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- The integral representation is faithful. -/
theorem split_injective : Function.Injective split := by
  intro x y h
  have h' : norm (x-y) = 0 := by
    have e := det_split (x-y)
    rw [map_sub,h,sub_self, Matrix.det_zero] at e
    exact_mod_cast e.symm
  exact sub_eq_zero.mp (eq_zero_of_norm_eq_zero _ h')

/-- A real special-linear representation of the level group. -/
noncomputable def gammaSL (d : ℕ) : gamma d →* Matrix.SpecialLinearGroup (Fin 2) ℝ where
  toFun u := ⟨split (u : Orderˣ), by rw [det_split,u.2.1,Int.cast_one]⟩
  map_one' := Subtype.ext (map_one split)
  map_mul' x y := Subtype.ext (map_mul split x.val.val y.val.val)

/-- The represented congruence group acts faithfully in the real matrix model. -/
theorem gammaSL_injective (d : ℕ) : Function.Injective (gammaSL d) := by
  intro x y h
  exact Subtype.ext (Units.ext (split_injective (congrArg Subtype.val h)))

/-- The four coordinates of the basis matrices after multiplication on the right by `g`. -/
noncomputable def rightMatrix (g : Mat) : Matrix (Fin 4) (Fin 4) ℝ :=
  let t := Real.sqrt 2
  let a := g 0 0
  let b := g 0 1
  let c := g 1 0
  let d := g 1 1
  !![a,t*a,3*c,3*t*c; b,t*b,3*d,3*t*d;
     c,-t*c,a,-t*a; d,-t*d,b,-t*b]

/-- The covolume determinant of the four integral quaternion basis matrices after translation. -/
theorem det_rightMatrix (g : Mat) : (rightMatrix g).det = 24 * g.det^2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, Matrix.det_fin_two]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply,
    show ((0 : Fin 4).succAbove (0 : Fin 3)) = 1 by decide,
    show ((0 : Fin 4).succAbove (1 : Fin 3)) = 2 by decide,
    show ((0 : Fin 4).succAbove (2 : Fin 3)) = 3 by decide,
    show ((1 : Fin 4).succAbove (0 : Fin 3)) = 0 by decide,
    show ((1 : Fin 4).succAbove (1 : Fin 3)) = 2 by decide,
    show ((1 : Fin 4).succAbove (2 : Fin 3)) = 3 by decide,
    show ((2 : Fin 4).succAbove (0 : Fin 3)) = 0 by decide,
    show ((2 : Fin 4).succAbove (1 : Fin 3)) = 1 by decide,
    show ((2 : Fin 4).succAbove (2 : Fin 3)) = 3 by decide,
    show ((3 : Fin 4).succAbove (0 : Fin 3)) = 0 by decide,
    show ((3 : Fin 4).succAbove (1 : Fin 3)) = 1 by decide,
    show ((3 : Fin 4).succAbove (2 : Fin 3)) = 2 by decide]
  simp [rightMatrix]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Multiplying an integral quaternion matrix on the right by `g` in row-major coordinates. -/
theorem rightMatrix_coordinates (g : Mat) (x : Order) :
    (rightMatrix g).mulVec ![(x.re:ℝ),x.imI,x.imJ,x.imK] =
      ![(split x*g) 0 0, (split x*g) 0 1, (split x*g) 1 0, (split x*g) 1 1] := by
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four,
      split, rightMatrix] <;> ring

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzTorsion

/-!
# Separation and torsion in the congruence tower

The principal congruence kernels separate integral quaternion units. A nontrivial
unit at positive depth has infinitely many distinct seventh powers, because each
seventh power raises its exact depth by one. This proves the torsion assertion of §5.1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- Monotonicity of the principal norm-one subgroups in the level. -/
theorem gamma_antitone : Antitone gamma := by
  intro i j hij
  induction hij with
  | refl => exact le_rfl
  | step h ih => exact (gamma_next _).trans ih

private theorem zero_of_divisible_at_all_depths (a : ℤ)
    (h : ∀ d : ℕ, (7:ℤ)^(d+1) ∣ a) : a = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h a.natAbs)
  have hs := Nat.lt_pow_self (n := a.natAbs+1) (by decide : 1 < 7)
  simpa [Int.natAbs_pow] using (Nat.lt_succ_self a.natAbs).trans hs

/-- Only the identity belongs to every positive congruence level. -/
theorem eq_one_of_mem_all {u : Orderˣ} (h : ∀ d, u ∈ gamma (d+1)) : u = 1 := by
  have hdiv (π : Order →ₗ[ℤ] ℤ) (d : ℕ) : (7:ℤ)^(d+1) ∣ π ((u:Order)-1) := by
    obtain ⟨_,x,hx⟩ := h d
    exact ⟨π x,by rw [hx,atDepth,add_sub_cancel_left,map_smul]; rfl⟩
  have hzero : (u:Order) - 1 = 0 := by
    ext
    · exact zero_of_divisible_at_all_depths _ (hdiv (QuaternionAlgebra.reₗ 2 0 3))
    · exact zero_of_divisible_at_all_depths _ (hdiv (QuaternionAlgebra.imIₗ 2 0 3))
    · exact zero_of_divisible_at_all_depths _ (hdiv (QuaternionAlgebra.imJₗ 2 0 3))
    · exact zero_of_divisible_at_all_depths _ (hdiv (QuaternionAlgebra.imKₗ 2 0 3))
  exact Units.ext (sub_eq_zero.mp hzero)

/-- Membership in level `d+1` with nonzero coefficient in its quotient by level `d+2`. -/
def ExactDepth (d : ℕ) (u : Orderˣ) : Prop := u ∈ gamma (d+1) ∧ u ∉ gamma (d+2)

/-- Every nonidentity unit of the base group has a unique first nonzero coefficient. -/
theorem exists_exactDepth {u : Orderˣ} (hu : u ∈ gamma 1) (hne : u ≠ 1) :
    ∃ d, ExactDepth d u := by
  classical
  have some : ∃ k, u ∉ gamma (k+1) := by
    by_contra! h
    exact hne (eq_one_of_mem_all h)
  have hs := Nat.find_spec some
  have hpos : Nat.find some ≠ 0 := fun e => by rw [e] at hs; exact hs hu
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  refine ⟨d, ?_, by rwa [hd] at hs⟩
  by_contra h
  exact Nat.find_min some (by omega : d < Nat.find some) h

/-- Seventh powers raise the exact congruence depth by one. -/
theorem ExactDepth.seventh {u : Orderˣ} {d : ℕ} (h : ExactDepth d u) :
    ExactDepth (d+1) (u^7) := by
  let g : gamma (d+1) := ⟨u,h.1⟩
  let x := coefficient (d+1) g
  have hx : (u:Order) = atDepth (d+1) x := coefficient_spec _ g
  have hn : norm (u:Order) = 1 := g.2.1
  have hr : residues x ≠ 0 := by
    intro he
    have hm : g ∈ (leading d).ker := he
    rw [leading_kernel] at hm
    exact h.2 hm
  obtain ⟨y,hy,he⟩ := depth_seventh d x
  have hz : ((u^7 : Orderˣ) : Order) = atDepth (d+2) y := by
    rw [Units.val_pow_eq_pow_val,hx,hy]
  have hg : u^7 ∈ gamma (d+2) := ⟨by rw [Units.val_pow_eq_pow_val,norm_pow,hn,one_pow],y,hz⟩
  refine ⟨hg,?_⟩
  intro deeper
  let v : gamma (d+2) := ⟨u^7,hg⟩
  have hv : v ∈ (leading (d+1)).ker := (leading_kernel _).symm ▸ deeper
  change residues (coefficient (d+2) v) = 0 at hv
  have hcoeff : coefficient (d+2) v = y := atDepth_inj _ ((coefficient_spec _ v).symm.trans hz)
  rw [hcoeff,residues_congr he] at hv
  exact hr hv

private theorem exactDepth_unique {u : Orderˣ} {d e : ℕ}
    (hd : ExactDepth d u) (he : ExactDepth e u) : d = e := by
  rcases lt_trichotomy d e with h|h|h
  · exact (hd.2 (gamma_antitone (show d+2 ≤ e+1 by omega) he.1)).elim
  · exact h
  · exact (he.2 (gamma_antitone (show e+2 ≤ d+1 by omega) hd.1)).elim

/-- The base group of the cover is torsion-free. -/
theorem eq_one_of_finite_order {u : Orderˣ} (hu : u ∈ gamma 1) (h : IsOfFinOrder u) :
    u = 1 := by
  by_contra hne
  obtain ⟨d,hd⟩ := exists_exactDepth hu hne
  have hp (k : ℕ) : ExactDepth (d+k) (u^(7^k)) := by
    induction k with
    | zero => simpa only [pow_zero,pow_one,Nat.add_zero] using hd
    | succ k ih => simpa only [pow_succ (7 : ℕ), pow_mul, Nat.add_assoc] using ih.seventh
  let f (k : ℕ) : Subgroup.zpowers u := ⟨u^(7^k),Subgroup.npow_mem_zpowers _ _⟩
  have hf : Function.Injective f := by
    intro i j hij
    have he : u^(7^i) = u^(7^j) := congrArg Subtype.val hij
    have hdep := exactDepth_unique ((he ▸ hp i) : ExactDepth (d+i) (u^(7^j))) (hp j)
    omega
  have := h.finite_zpowers
  exact not_injective_infinite_finite f hf

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckAddress

/-!
# Modular addresses for quaternion tiles

A tile in the actual deck quotient is faithfully represented by the four
quaternion coordinates reduced modulo `7^l`. Right multiplication in the
quotient becomes multiplication of these four residues.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- Four quaternion coordinates modulo the level modulus. -/
abbrev Address (l : ℕ) := QuaternionAlgebra (ZMod (7^l)) 2 0 3

/-- Reduction of all four integral coordinates is a ring homomorphism. -/
def reduce (l : ℕ) : Order →+* Address l where
  toFun x := ⟨x.re,x.imI,x.imJ,x.imK⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by
    rcases x with ⟨a,b,c,d⟩
    rcases y with ⟨e,f,g,h⟩
    ext <;> simp [QuaternionAlgebra.mk_mul_mk]
    ring

private theorem reduce_sub_one (l : ℕ) (x : Order) :
    reduce l x = 1 ↔ ∃ y : Order, x = atDepth l y := by
  constructor
  · intro h
    have hn : reduce l (x-1) = 0 := by simp [map_sub,h]
    let v := x-1
    have div (f : Order → ℤ) (h : ((f v : ℤ) : ZMod (7^l)) = 0) : (7:ℤ)^l ∣ f v := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd (f v) (7^l)).mp h
    obtain ⟨a,ha⟩ := div QuaternionAlgebra.re (congrArg QuaternionAlgebra.re hn)
    obtain ⟨b,hb⟩ := div QuaternionAlgebra.imI (congrArg QuaternionAlgebra.imI hn)
    obtain ⟨c,hc⟩ := div QuaternionAlgebra.imJ (congrArg QuaternionAlgebra.imJ hn)
    obtain ⟨d,hd⟩ := div QuaternionAlgebra.imK (congrArg QuaternionAlgebra.imK hn)
    let y : Order := ⟨a,b,c,d⟩
    have he : v = (7:ℤ)^l • y := QuaternionAlgebra.ext ha hb hc hd
    exact ⟨y, by change x = 1 + (7:ℤ)^l • y; rw [← he]; dsimp [v]; abel⟩
  · rintro ⟨y,rfl⟩
    have hz : (((7:ℤ)^l : ℤ) : ZMod (7^l)) = 0 := by
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simp)
    rw [atDepth, map_add, map_one]
    suffices h : reduce l ((7:ℤ)^l • y) = 0 by rw [h,add_zero]
    ext <;> change (((7:ℤ)^l * _ : ℤ) : ZMod (7^l)) = 0 <;> rw [Int.cast_mul,hz,zero_mul]

/-- Modular multiplication acts on tile addresses, taking a norm-one
quaternion to a unit in the residue ring. -/
def addressHom (l : ℕ) : gamma 1 →* (Address l)ˣ :=
  (Units.map (reduce l).toMonoidHom).comp (gamma 1).subtype

/-- Two words have the same four-residue address precisely when they have
the same endpoint in the deck quotient. -/
theorem addressHom_ker (l : ℕ) :
    (addressHom l).ker = (gamma l).subgroupOf (gamma 1) := by
  ext x
  rw [MonoidHom.mem_ker, Units.ext_iff]
  change reduce l x.val.val = 1 ↔ norm x.val.val = 1 ∧ ∃ y, x.val.val = atDepth l y
  rw [reduce_sub_one, and_iff_right x.2.1]

/-- The faithful representation of each deck group by modular quaternion units. -/
def deckAddress (l : ℕ) : Deck l →* (Address l)ˣ :=
  QuotientGroup.lift _ (addressHom l) (by rw [addressHom_ker])

/-- The four coordinates uniquely determine the tile. -/
theorem deckAddress_injective (l : ℕ) : Function.Injective (deckAddress l) := by
  intro x y h
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective ((gamma l).subgroupOf (gamma 1)) x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective ((gamma l).subgroupOf (gamma 1)) y
  have he := (addressHom l).eq_iff.mp (show addressHom l a = addressHom l b from h)
  rw [addressHom_ker] at he
  apply (QuotientGroup.mk' _).eq_iff.mpr
  rwa [QuotientGroup.ker_mk']

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckRoutingWords

/-!
# Short words in the congruence layers

In Lemma 5.1 commutators of words at two balanced depths produce a word
realizing any multiple of a basis direction at the sum of the depths. The
bound below is `(d-1)^2` letters at depth `d ≥ 2`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- A word in the fixed list of right-multiplication generators with the
indicated length bound and product in the integral quaternion unit group. -/
def HasWord (S : Finset Orderˣ) (n : ℕ) (g : Orderˣ) : Prop :=
  ∃ w : List Orderˣ, (∀ s ∈ w, s ∈ S) ∧ w.length ≤ n ∧ w.prod = g

/-- Concatenating two words adds their length bounds. -/
theorem HasWord.mul {S : Finset Orderˣ} {n m : ℕ} {x y : Orderˣ}
    (hx : HasWord S n x) (hy : HasWord S m y) : HasWord S (n+m) (x*y) := by
  obtain ⟨u,hu,lu,rfl⟩ := hx
  obtain ⟨v,hv,lv,rfl⟩ := hy
  exact ⟨u++v,fun s h => (List.mem_append.mp h).elim (hu s) (hv s),
    by simpa only [List.length_append] using Nat.add_le_add lu lv, List.prod_append⟩

/-- A word over a symmetric set can be inverted at the same length. -/
theorem HasWord.inv {S : Finset Orderˣ} (hs : ∀ s ∈ S, s⁻¹ ∈ S) {n : ℕ} {x : Orderˣ}
    (hx : HasWord S n x) : HasWord S n x⁻¹ := by
  obtain ⟨u,hu,lu,rfl⟩ := hx
  refine ⟨(u.map (·⁻¹)).reverse, ?_, by simpa using lu, (List.prod_inv_reverse u).symm⟩
  intro s h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
  exact hs _ (hu _ hv)

/-- Increasing a word budget preserves its witness. -/
theorem HasWord.mono {S : Finset Orderˣ} {n m : ℕ} {x : Orderˣ} (h : HasWord S n x)
    (hn : n ≤ m) : HasWord S m x := by
  obtain ⟨u,hu,lu,hx⟩ := h
  exact ⟨u,hu,lu.trans hn,hx⟩

/-- A single generator gives a word of length one. -/
theorem HasWord.single {S : Finset Orderˣ} {x : Orderˣ} (h : x ∈ S) : HasWord S 1 x :=
  ⟨[x], by simpa using h, by simp, by simp⟩

/-- The imaginary residue module in the congruence tower. -/
abbrev Layer := ZMod 7 × ZMod 7 × ZMod 7

/-- A multiple of an individual basis direction in the imaginary residue module. -/
def axis (i : Fin 3) (t : ZMod 7) : Layer :=
  if i = 0 then (t,0,0) else if i = 1 then (0,t,0) else (0,0,t)

/-- The imaginary coordinates of the quaternion bracket modulo seven. -/
def bracket (x y : Layer) : Layer :=
  (-6 * (x.2.1 * y.2.2 - x.2.2 * y.2.1),
   -4 * (x.2.2 * y.1 - x.1 * y.2.2),
   2 * (x.1 * y.2.1 - x.2.1 * y.1))

private theorem residues_bracket (x y : Order) :
    residues (x*y-y*x) = bracket (residues x) (residues y) := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨u,v,w,z⟩
  ext <;> simp [residues, bracket, QuaternionAlgebra.mk_mul_mk] <;> ring

private theorem axis_bracket : ∀ (i : Fin 3) (t : ZMod 7),
    ∃ j k : Fin 3, ∃ r s : ZMod 7, bracket (axis j r) (axis k s) = axis i t := by decide

/-- A group commutator has the bracket as its leading residue. -/
theorem commutator_lift (d e : ℕ) (x : gamma (d+2)) (y : gamma (e+2)) :
    ∃ z : gamma (d+e+4), z.val = x.val*y.val*x.val⁻¹*y.val⁻¹ ∧
      (leading (d+e+3) z).toAdd =
        bracket (leading (d+1) x).toAdd (leading (e+1) y).toAdd := by
  let a := coefficient (d+2) x
  let b := coefficient (e+2) y
  have ha : x.val.val = atDepth (d+2) a := coefficient_spec _ x
  have hb : y.val.val = atDepth (e+2) b := coefficient_spec _ y
  obtain ⟨c,hc,hr⟩ := depth_commutator (d+1) (e+1) a b (ha ▸ x.2.1) (hb ▸ y.2.1)
  rw [show d+1+(e+1)+2 = d+e+4 by omega] at hc
  let g := x.val*y.val*x.val⁻¹*y.val⁻¹
  have hg : (g : Order) = atDepth (d+e+4) c := by
    simp only [g, Units.val_mul, inverse_star _ x.2.1, inverse_star _ y.2.1, ha, hb]
    exact hc
  have hm : norm (g : Order) = 1 := by
    simp only [g, Units.val_mul, norm_mul, inverse_star _ x.2.1, inverse_star _ y.2.1,
      norm_star, x.2.1, y.2.1, one_mul]
  let z : gamma (d+e+4) := ⟨g, hm, c, hg⟩
  have hz : coefficient (d+e+4) z = c :=
    atDepth_inj _ ((coefficient_spec _ z).symm.trans hg)
  refine ⟨z,rfl,?_⟩
  change residues (coefficient (d+e+4) z) = bracket (residues a) (residues b)
  rw [hz,residues_congr hr,residues_bracket]

/-- If the fixed symmetric generating list contains one lift for each basis
multiple at depths two and three, then all higher depths have quadratic-length
words. Each recursively constructed word is in the actual congruence subgroup. -/
theorem axis_word (S : Finset Orderˣ) (hs : ∀ s ∈ S, s⁻¹ ∈ S)
    (base : ∀ d ≤ 1, ∀ (i : Fin 3) (t : ZMod 7), ∃ x : gamma (d+2),
      x.val ∈ S ∧ (leading (d+1) x).toAdd = axis i t) (d : ℕ) (i : Fin 3) (t : ZMod 7) :
    ∃ x : gamma (d+2), HasWord S ((d+1)^2) x.val ∧ (leading (d+1) x).toAdd = axis i t := by
  induction d using Nat.strong_induction_on generalizing i t with
  | h d ih =>
    by_cases hd : d ≤ 1
    · obtain ⟨x,hx,hr⟩ := base d hd i t
      exact ⟨x, (HasWord.single hx).mono (Nat.one_le_pow 2 _ (by omega)), hr⟩
    · let e := (d-2)/2
      let f := (d-1)/2
      have he : e < d := by dsimp [e]; omega
      have hf : f < d := by dsimp [f]; omega
      have hsplit : d = e+f+2 := by dsimp [e,f]; omega
      obtain ⟨j,k,r,s,hbr⟩ := axis_bracket i t
      obtain ⟨x,hx,lx⟩ := ih e he j r
      obtain ⟨y,hy,ly⟩ := ih f hf k s
      obtain ⟨z,hz,lz⟩ := commutator_lift e f x y
      rw [lx,ly,hbr] at lz
      have hb : (e+1)^2 + (f+1)^2 + (e+1)^2 + (f+1)^2 ≤ (e+f+2+1)^2 := by
        have hef : e ≤ f := by dsimp [e,f]; omega
        have hfe : f ≤ e+1 := by dsimp [e,f]; omega
        have hsq := Nat.pow_le_pow_left (Nat.succ_le_succ hef) 2
        have hlarge := Nat.pow_le_pow_left (show 2*(f+1) ≤ e+f+2+1 by omega) 2
        nlinarith
      rw [hsplit]
      refine ⟨z, ?_,lz⟩
      rw [hz]
      exact (((hx.mul hy).mul (hx.inv hs)).mul (hy.inv hs)).mono hb

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochGeodesic

/-!
# Actual oriented geodesic segments in the hyperbolic host

Every endpoint pair determines a geodesic with its midpoint as origin and
oppositely oriented ends. This file proves the assertion in the upper
half-plane using spatial hyperboloid coordinates. Equal radial distances
and equality in the triangle inequality force the two spatial vectors
to be negatives of each other.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Real UpperHalfPlane

/-- Affine orientation-preserving isometry sending the standard point to `c`. -/
noncomputable def shiftFactor (c z : UpperHalfPlane) : UpperHalfPlane :=
  c.re +ᵥ ((⟨c.im, c.im_pos⟩ : {y : ℝ // 0 < y}) • z)

/-- Inverse affine isometry from the local frame at `c` to the standard frame. -/
noncomputable def unshiftFactor (c z : UpperHalfPlane) : UpperHalfPlane :=
  ⟨⟨(z.re - c.re) / c.im, z.im / c.im⟩, div_pos z.im_pos c.im_pos⟩

/-- Translation to the representative center is an isometry in one factor. -/
theorem shiftFactor_isometry (c : UpperHalfPlane) : Isometry (shiftFactor c) :=
  (isometry_real_vadd c.re).comp (isometry_pos_mul ⟨c.im,c.im_pos⟩)

/-- The inverse affine placement recovers every upper-half-plane point. -/
theorem shiftFactor_unshift (c z : UpperHalfPlane) : shiftFactor c (unshiftFactor c z) = z := by
  apply ext_re_im
  · rw [shiftFactor, vadd_re, pos_real_re]
    change c.re + c.im * ((z.re-c.re) / c.im) = z.re
    field_simp; ring
  · rw [shiftFactor, vadd_im, pos_real_im]
    change c.im * (z.im / c.im) = z.im
    field_simp

/-- The shifted hyperboloid origin is the specified center. -/
theorem shiftFactor_chart_origin (c : UpperHalfPlane) : shiftFactor c (tangentChart 0) = c := by
  apply ext_re_im <;> simp [shiftFactor, tangentChart, timeCoord, vadd_re, pos_real_re, vadd_im, pos_real_im]

/-- Recover the spatial coordinates of an arbitrary upper-half-plane point. -/
noncomputable def spatialCoords (z : UpperHalfPlane) : ℂ :=
  ⟨z.re / z.im, (z.re^2 + z.im^2 - 1) / (2*z.im)⟩

/-- The spatial chart covers the full upper half-plane. -/
theorem tangentChart_spatialCoords (z : UpperHalfPlane) : tangentChart (spatialCoords z) = z := by
  let x := z.re
  let y := z.im
  have hy : 0 < y := z.im_pos
  have htime : timeCoord (spatialCoords z) = (x^2+y^2+1)/(2*y) := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    change √(1 + (x / y)^2 + ((x^2+y^2-1)/(2*y))^2)^2 = _
    rw [sq_sqrt (by positivity)]
    field_simp; ring
  have hd : timeCoord (spatialCoords z) - (spatialCoords z).im = 1/y := by
    rw [htime]; change _ - (x^2+y^2-1)/(2*y) = _; field_simp; ring
  apply ext_re_im
  · change (x/y) / (timeCoord (spatialCoords z) - (spatialCoords z).im) = x
    rw [hd]; field_simp
  · change 1 / (timeCoord (spatialCoords z) - (spatialCoords z).im) = y
    rw [hd, one_div_one_div]

private theorem tangentChart_radial (v : ℂ) :
    tangentLine (unitDirection v) (arsinh ‖v‖) = tangentChart v := by
  rw [tangentLine, sinh_arsinh, norm_smul_unitDirection]

private theorem factor_dist_radius (v : ℂ) :
    dist (tangentChart 0) (tangentChart v) = arsinh ‖v‖ := by
  have h := dist_tangentLine (unitDirection v) (unitDirection_norm _) 0 (arsinh ‖v‖)
  rw [tangentChart_radial, show tangentLine (unitDirection v) 0 = tangentChart 0 by simp [tangentLine]] at h
  simpa [abs_of_nonneg (arsinh_nonneg_iff.mpr (norm_nonneg v))] using h

private theorem factor_midpoint (a b : UpperHalfPlane) :
    ∃ c, dist c a = dist a b / 2 ∧ dist c b = dist a b / 2 := by
  let v := spatialCoords (unshiftFactor a b)
  let u := unitDirection v
  let r := arsinh ‖v‖
  have hr : 0 ≤ r := arsinh_nonneg_iff.mpr (norm_nonneg _)
  have ha : shiftFactor a (tangentLine u 0) = a := by simpa [tangentLine] using shiftFactor_chart_origin a
  have hb : shiftFactor a (tangentLine u r) = b := by
    rw [show tangentLine u r = tangentChart v from tangentChart_radial v]
    rw [show tangentChart v = unshiftFactor a b from tangentChart_spatialCoords _, shiftFactor_unshift]
  have hi : Isometry (fun t => shiftFactor a (tangentLine u t)) :=
    (shiftFactor_isometry a).comp (Isometry.of_dist_eq (fun x y => dist_tangentLine u (unitDirection_norm v) x y))
  have hd : dist a b = r := by rw [← ha, ← hb, hi.dist_eq 0 r, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hr]
  refine ⟨shiftFactor a (tangentLine u (r/2)), ?_, ?_⟩
  · rw [hd]
    calc
      _ = dist (shiftFactor a (tangentLine u (r/2))) (shiftFactor a (tangentLine u 0)) := by rw [ha]
      _ = _ := by rw [hi.dist_eq (r/2) 0,Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  · rw [hd,← hb,hi.dist_eq (r/2) r,Real.dist_eq,abs_of_nonpos (by linarith)]; ring

private theorem antipodal_of_radial_dist {v w : ℂ} {s : ℝ}
    (hv : dist (tangentChart 0) (tangentChart v) = s)
    (hw : dist (tangentChart 0) (tangentChart w) = s)
    (hvw : dist (tangentChart v) (tangentChart w) = 2*s) : v = -w := by
  have ht (x : ℂ) (h : dist (tangentChart 0) (tangentChart x) = s) : timeCoord x = cosh s := by
    rw [← h, cosh_dist_tangentChart]
    simp [timeCoord]
  have hdot := cosh_dist_tangentChart v w
  rw [hvw, ht v hv, ht w hw, cosh_two_mul, cosh_sq'] at hdot
  have hs (x : ℂ) (h : dist (tangentChart 0) (tangentChart x) = s) :
      x.re ^ 2 + x.im ^ 2 = sinh s ^ 2 := by
    rw [factor_dist_radius] at h
    rw [← h, sinh_arsinh, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsum : (v.re+w.re)^2 + (v.im+w.im)^2 = 0 := by
    nlinarith only [hs v hv, hs w hw, hdot, cosh_sq' s]
  apply Complex.ext <;> simp only [Complex.neg_re,Complex.neg_im]
  · nlinarith only [hsum, sq_nonneg (v.im+w.im)]
  · nlinarith only [hsum, sq_nonneg (v.re+w.re)]

/-- Any oriented factor segment has opposite endpoints on one unit-speed
geodesic through a common midpoint. This includes the zero-length case. -/
theorem exists_factor_midpoint_line (a b : UpperHalfPlane) :
    ∃ (c : UpperHalfPlane) (u : ℂ), ‖u‖ = 1 ∧
      shiftFactor c (tangentLine u (-(dist a b / 2))) = a ∧
      shiftFactor c (tangentLine u (dist a b / 2)) = b := by
  obtain ⟨c,ha,hb⟩ := factor_midpoint a b
  let v := spatialCoords (unshiftFactor c a)
  let w := spatialCoords (unshiftFactor c b)
  have hva : shiftFactor c (tangentChart v) = a := by dsimp only [v]; rw [tangentChart_spatialCoords,shiftFactor_unshift]
  have hwb : shiftFactor c (tangentChart w) = b := by dsimp only [w]; rw [tangentChart_spatialCoords,shiftFactor_unshift]
  have hv : dist (tangentChart 0) (tangentChart v) = dist a b / 2 := by
    rw [← (shiftFactor_isometry c).dist_eq,shiftFactor_chart_origin,hva,ha]
  have hw : dist (tangentChart 0) (tangentChart w) = dist a b / 2 := by
    rw [← (shiftFactor_isometry c).dist_eq,shiftFactor_chart_origin,hwb,hb]
  have hvw : dist (tangentChart v) (tangentChart w) = 2*(dist a b / 2) := by
    rw [← (shiftFactor_isometry c).dist_eq, hva, hwb]; ring
  have hanti := antipodal_of_radial_dist hv hw hvw
  rw [factor_dist_radius] at hw
  refine ⟨c, unitDirection w,unitDirection_norm _,?_,?_⟩
  · rw [← hw, tangentLine, sinh_neg, sinh_arsinh, _root_.neg_smul, norm_smul_unitDirection, ← hanti, hva]
  · rw [← hw, tangentChart_radial, hwb]

end Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBooleanLayout

/-! # Ternary factors for a shared Boolean circuit and weighted guesses

Only the distinguished unary factors need non-Boolean entries. Two private
wires, checked against their names, provide the two Boolean constants.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.BooleanLayout

open VPVNP (Ref)
open VPVNP.BooleanTranscript
open scoped Classical

variable {X W J : Type} {s : ℕ}

/-- Private guesses, intermediate Boolean gate values and two fixed Boolean constants. -/
abbrev Hidden (W : Type) (s : ℕ) := W ⊕ (Fin s ⊕ Bool)

/-- The gate constraints, constant checks, output acceptance and unary weight factors. -/
abbrev Tests (J : Type) (s : ℕ) := Fin s ⊕ (Bool ⊕ (Unit ⊕ J))

/-- Every Boolean gate test takes two operands and its output. All other tests are unary. -/
abbrev arity : Tests J s → ℕ := Sum.elim (fun _ => 3) (fun _ => 1)

private def wire {k : ℕ} (emb : Fin k → Fin s) : Ref Bool (X ⊕ W) k → X ⊕ Hidden W s
  | .var (.inl x) => .inl x
  | .var (.inr w) => .inr (.inl w)
  | .gate i => .inr (.inr (.inl (emb i)))
  | .const b => .inr (.inr (.inr b))

private def earlier (i : Fin s) (j : Fin i.val) : Fin s := ⟨j.val,j.isLt.trans i.isLt⟩

private def gateArgs (i : Fin s) (g : Gate (X ⊕ W) i.val) : Fin 3 → X ⊕ Hidden W s :=
  match g with
  | .and a b => ![wire (earlier i) a, wire (earlier i) b, .inr (.inr (.inl i))]
  | .not a => ![wire (earlier i) a, .inr (.inr (.inr false)), .inr (.inr (.inl i))]

/-- Assignment of each local argument to its original variable. -/
def args (c : Circuit (X ⊕ W) s) (weighted : J → W) :
    (t : Tests J s) → Fin (arity t) → X ⊕ Hidden W s
  | .inl i => gateArgs i (BooleanRows.row c.program i)
  | .inr (.inl b) => fun _ => .inr (.inr (.inr b))
  | .inr (.inr (.inl _)) => fun _ => wire id c.output
  | .inr (.inr (.inr j)) => fun _ => .inr (.inl (weighted j))

variable {R : Type*} [CommSemiring R]

private def gateOk {σ : Type} {k : ℕ} (g : Gate σ k) (z : Fin 3 → Bool) : Bool :=
  match g with
  | .and _ _ => (z 0 && z 1) == z 2
  | .not _ => (!z 0) == z 2

/-- The local tensor tables of the Boolean computation. -/
def factor (c : Circuit (X ⊕ W) s) (weight : J → Bool → R) :
    (t : Tests J s) → (Fin (arity t) → Bool) → R
  | .inl i => fun z => if gateOk (BooleanRows.row c.program i) z then 1 else 0
  | .inr (.inl b) => fun z => if z (0 : Fin 1) = b then 1 else 0
  | .inr (.inr (.inl _)) => fun z => if z (0 : Fin 1) then 1 else 0
  | .inr (.inr (.inr j)) => fun z => weight j (z (0 : Fin 1))

/-- A particular truth assignment before splitting variables across their occurrences. -/
def assignment (x : X → Bool) (w : W → Bool) (v : Fin s → Bool) (k : Bool → Bool) :
    X ⊕ Hidden W s → Bool := Sum.elim x (Sum.elim w (Sum.elim v k))

private theorem read_wire {k : ℕ} (emb : Fin k → Fin s) (r : Ref Bool (X ⊕ W) k)
    (x : X → Bool) (w : W → Bool) (v : Fin s → Bool) :
    assignment x w v id (wire emb r) = r.read id (Sum.elim x w) (v ∘ emb) := by
  cases r with
  | var a => cases a <;> rfl
  | gate i => rfl
  | const b => rfl

private theorem check_gate (i : Fin s) (g : Gate (X ⊕ W) i.val)
    (x : X → Bool) (w : W → Bool) (v : Fin s → Bool) :
    gateOk g (assignment x w v id ∘ gateArgs i g) =
      decide (g.eval (Sum.elim x w) (BooleanRows.before v i) = v i) := by
  cases g with
  | and a b =>
    change ((assignment x w v id (wire (earlier i) a) &&
      assignment x w v id (wire (earlier i) b)) == v i) = _
    rw [read_wire, read_wire]
    rfl
  | not a =>
    change ((!assignment x w v id (wire (earlier i) a)) == v i) = _
    rw [read_wire]
    rfl

/-- Multiplying all local factors enforces the Boolean transcript and its accepted output. -/
theorem factors_eq [Fintype J] (c : Circuit (X ⊕ W) s) (weighted : J → W) (weight : J → Bool → R)
    (x : X → Bool) (w : W → Bool) (v : Fin s → Bool) (k : Bool → Bool) :
    (∏ t, factor c weight t (assignment x w v k ∘ args c weighted t)) =
      if k = id then if v = c.program.run (Sum.elim x w) then
        (if c.eval (Sum.elim x w) then 1 else 0) * ∏ j, weight j (w (weighted j))
      else 0 else 0 := by
  classical
  let test (i : Fin s) := gateOk (BooleanRows.row c.program i)
    (assignment x w v k ∘ gateArgs i (BooleanRows.row c.program i))
  have expand :
      (∏ t, factor c weight t (assignment x w v k ∘ args c weighted t)) =
        (∏ i : Fin s, (if test i then 1 else 0 : R)) *
        ((∏ b : Bool, (if k b = b then 1 else 0 : R)) *
        ((if assignment x w v k (wire id c.output) then 1 else 0) *
          ∏ j, weight j (w (weighted j)))) := by
    simp only [test, Fintype.prod_sum_type, Fintype.prod_unique, factor, args,
      Function.comp_apply, assignment, Sum.elim_inl, Sum.elim_inr]
    rfl
  have constCheck : (∏ b : Bool, (if k b = b then 1 else 0 : R)) =
      if k = id then 1 else 0 := by
    rw [Fintype.prod_boole]
    congr 1
    exact propext ⟨fun h => funext h, fun h b => congrFun h b⟩
  rw [expand, constCheck]
  by_cases hk : k = id
  · subst k
    have good : (∀ i, test i = true) ↔ v = c.program.run (Sum.elim x w) := by
      simpa only [test, check_gate, decide_eq_true_eq] using
        (BooleanRows.rows_iff c.program (Sum.elim x w) v)
    simp only [Fintype.prod_boole, good]
    by_cases hv : v = c.program.run (Sum.elim x w)
    · subst v
      have out : assignment x w (c.program.run (Sum.elim x w)) id (wire id c.output) =
          c.eval (Sum.elim x w) := read_wire id c.output x w _
      simp [out]
    · simp [hv]
  · simp [hk]

end ParseBatch.BooleanLayout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchLookupSort

/-!
# Joining the Boolean sort to the simultaneous table-read checks

The tag and address are obtained from the sorted binary word itself. The
arbitrary low-order suffix can store a request identifier and proposed data.
All table rows and all requests, with their multiplicities, are carried by the sort.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup

open VPVNP.VerifierNetwork BorderVNP.ParseBatchSort

/-- Decode the sort key of an actual row. The payload is any selected group of
bits, so a caller may also reserve an identifier in the low field. -/
def fromWord {α : Type*} {w : ℕ} (low : ℕ) (get : (Fin w → Bool) → α)
    (x : Fin w → Bool) : Row α where
  address := value x / 2^low / 2
  request := decide (value x / 2^low % 2 = 1)
  payload := get x

/-- Extracting the combined address/tag key drops the low bits. -/
theorem key_fromWord {α : Type*} {w : ℕ} (low : ℕ) (get : (Fin w → Bool) → α)
    (x : Fin w → Bool) : (fromWord low get x).key = value x / 2 ^ low := by
  unfold fromWord Row.key
  let k := value x / 2 ^ low
  change 2*(k/2) + (decide (k % 2 = 1)).toNat = k
  by_cases hk : k%2 = 1 <;> simp [hk] <;> omega

/-- The address and request flag of a packed record decode without consulting its suffix. -/
theorem fromWord_bits {α : Type*} {a w : ℕ} (get : (Fin ((w + 1) + a) → Bool) → α)
    (address : Fin a → Bool) (request : Bool) (tail : Fin w → Bool) :
    fromWord w get (bits address request tail) =
      ⟨value address, request, get (bits address request tail)⟩ := by
  unfold fromWord
  rw [bits_key]
  cases request <;> simp
  omega

/-- Local comparisons on the outputs of the actual Boolean DAG accept precisely
the true answers on its original table and request ports. A failed read is rejected
on every internal assignment. -/
theorem checks_after_sort_iff {α σ : Type*} [Fintype σ] {b w : ℕ} (f : Frame σ (Pins b w))
    (x : σ → Bool) (low : ℕ) (get : (Fin w → Bool) → α) (table : ℕ → Option α)
    (ht : TableSpec table (fun i => fromWord low get (fun k => f.eval x (i,k)))) :
    Adjacent (fun i => fromWord low get (fun k => (phases b le_rfl f).eval x (i,k))) ↔
      ∀ i, table (fromWord low get (fun k => f.eval x (i,k))).address =
        some (get (fun k => f.eval x (i,k))) := by
  let before := fun i : Fin (2^b) => fun k => f.eval x (i,k)
  let after := fun i : Fin (2^b) => fun k => (phases b le_rfl f).eval x (i,k)
  have perm : (List.ofFn after).Perm (List.ofFn before) := phases_perm f x
  have forward (i) : ∃ j, after i = before j := by
    have hi : after i ∈ List.ofFn after := List.mem_ofFn.mpr ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (perm.mem_iff.mp hi)
    exact ⟨j,hj.symm⟩
  have backward (i) : ∃ j, before i = after j := by
    have hi : before i ∈ List.ofFn before := List.mem_ofFn.mpr ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (perm.mem_iff.mpr hi)
    exact ⟨j,hj.symm⟩
  have htable : TableSpec table (fun i => fromWord low get (after i)) := by
    constructor
    · intro i
      obtain ⟨j,hj⟩ := forward i
      dsimp only
      rw [hj]
      exact ht.1 j
    · intro a v hv
      obtain ⟨i,hi,ha⟩ := ht.2 a v hv
      obtain ⟨j,hj⟩ := backward i
      refine ⟨j, ?_⟩
      dsimp only
      rw [← hj]
      exact ⟨hi,ha⟩
  have hs : Monotone (fun i => (fromWord low get (after i)).key) := by
    intro i j hij
    change (fromWord low get (after i)).key ≤ (fromWord low get (after j)).key
    rw [key_fromWord, key_fromWord]
    exact Nat.div_le_div_right (phases_monotone f x hij)
  rw [adjacent_iff table _ htable hs]
  constructor
  · intro h i
    obtain ⟨j,hj⟩ := backward i
    change table (fromWord low get (before i)).address = some (get (before i))
    rw [hj]
    exact h j
  · intro h i
    obtain ⟨j,hj⟩ := forward i
    change table (fromWord low get (after i)).address = some (get (after i))
    rw [hj]
    exact h j

end ParseBatchLookup

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchVerifierAdjacent

/-! # Boolean gates for adjacent read verification

After the address-major sort in Lemma 2.3, every request must agree with its
predecessor in both the address and the proposed value. The first slot accepts
only table rows. A final conjunction checks every slot, sharing the already
computed sort wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup
open BorderVNP.ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {τ : Type*} {k a w : ℕ}

private def mismatch (u v : τ) : Expr τ :=
  StatementCircuit.Expr.mux (.input u) (.not (.input v)) (.input v)

private theorem mismatch_eval (z : τ → Bool) (u v : τ) :
    (mismatch u v).eval z = true ↔ z u ≠ z v := by
  cases h : z u <;> cases h' : z v <;> simp [mismatch, StatementCircuit.Expr.eval, h, h']

private def sameWord (u v : Fin w → τ) : Expr τ :=
  .not (StatementCircuit.Expr.disjoin (List.ofFn fun i => mismatch (u i) (v i)))

private theorem sameWord_eval (z : τ → Bool) (u v : Fin w → τ) :
    (sameWord u v).eval z = true ↔ z ∘ u = z ∘ v := by
  rw [sameWord, StatementCircuit.Expr.eval, Bool.not_eq_true', Bool.eq_false_iff]
  change ¬ (_ = true) ↔ _
  rw [StatementCircuit.Expr.eval_disjoin_true]
  simp [List.mem_ofFn, mismatch_eval, funext_iff, Function.comp_def]

private theorem sameWord_size (u v : Fin w → τ) : (sameWord u v).size ≤ 10 * w + 2 := by
  have h := StatementCircuit.Expr.size_disjoin_le (List.ofFn fun i => mismatch (u i) (v i)) 9 (by
    rintro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    rfl)
  simp only [List.length_ofFn] at h
  change _ + 1 ≤ _
  omega

private def predecessor (i : Fin k) : Fin k := ⟨i.val - 1, by have := i.isLt; omega⟩

/-- Interpret the indicated live pins as an addressed batch of words. -/
def pinRows (address : Fin k → Fin a → τ) (request : Fin k → τ)
    (payload : Fin k → Fin w → τ) (z : τ → Bool) : Fin k → Row (Fin w → Bool) :=
  fun i => ⟨value (z ∘ address i), z (request i), z ∘ payload i⟩

/-- The local test at one sorted position, including the special first position. -/
def adjacentExpr (address : Fin k → Fin a → τ) (request : Fin k → τ)
    (payload : Fin k → Fin w → τ) (i : Fin k) : Expr τ :=
  let noRead : Expr τ := .not (.input (request i))
  if i.val = 0 then noRead
  else .or noRead (.and (sameWord (address (predecessor i)) (address i))
    (sameWord (payload (predecessor i)) (payload i)))

/-- Each row check implements exactly its local implication in `Adjacent`. -/
theorem adjacentExpr_eval (address : Fin k → Fin a → τ) (request : Fin k → τ)
    (payload : Fin k → Fin w → τ) (i : Fin k) (z : τ → Bool) :
    (adjacentExpr address request payload i).eval z = true ↔
      (pinRows address request payload z i).request = true →
        ∃ j : Fin k, j.val + 1 = i.val ∧
          (pinRows address request payload z j).address = (pinRows address request payload z i).address ∧
          (pinRows address request payload z j).payload = (pinRows address request payload z i).payload := by
  by_cases hi : i.val = 0
  · cases htag : z (request i) <;> simp [adjacentExpr, hi, pinRows, StatementCircuit.Expr.eval, htag]
  · have hpred : (predecessor i).val + 1 = i.val := by dsimp [predecessor]; omega
    cases htag : z (request i) with
    | false => simp [adjacentExpr, hi, pinRows, StatementCircuit.Expr.eval, htag]
    | true =>
      simp only [adjacentExpr, ite_eq_right hi, pinRows, StatementCircuit.Expr.eval, htag,
        Bool.not_true, Bool.false_or, Bool.and_eq_true, sameWord_eval, true_implies]
      constructor
      · rintro ⟨ha, hp⟩
        exact ⟨predecessor i, hpred, congrArg value ha, hp⟩
      · rintro ⟨j, hj, ha, hp⟩
        have hji : j = predecessor i := Fin.ext (by omega)
        subst j
        exact ⟨value_injective a ha, hp⟩

/-- Linear cost of one local adjacency test in the widths of the two compared fields. -/
theorem adjacentExpr_size (address : Fin k → Fin a → τ) (request : Fin k → τ)
    (payload : Fin k → Fin w → τ) (i : Fin k) :
    (adjacentExpr address request payload i).size ≤ 10 * (a + w) + 8 := by
  have ha := sameWord_size (address (predecessor i)) (address i)
  have hp := sameWord_size (payload (predecessor i)) (payload i)
  unfold adjacentExpr
  split <;> simp only [StatementCircuit.Expr.size] <;> omega

private def allRows (k : ℕ) : Expr (Fin k) :=
  .not (StatementCircuit.Expr.disjoin (List.ofFn fun i : Fin k => .not (.input i)))

private theorem allRows_eval (z : Fin k → Bool) :
    (allRows k).eval z = true ↔ ∀ i, z i = true := by
  rw [allRows, StatementCircuit.Expr.eval, Bool.not_eq_true', Bool.eq_false_iff]
  change ¬ (_ = true) ↔ _
  rw [StatementCircuit.Expr.eval_disjoin_true]
  simp [List.mem_ofFn, StatementCircuit.Expr.eval]

private theorem allRows_size (k : ℕ) : (allRows k).size ≤ 3 * k + 2 := by
  have h := StatementCircuit.Expr.size_disjoin_le (List.ofFn fun i : Fin k =>
    StatementCircuit.Expr.not (.input i)) 2 (by
      rintro e he
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
      rfl)
  simp only [List.length_ofFn] at h
  change _ + 1 ≤ _
  omega

variable {σ : Type*} [Fintype σ] [Fintype τ]

/-- Append the per-row comparisons and the accepting conjunction to the incoming frame. -/
noncomputable def adjacentFrame (f : Frame σ τ) (address : Fin k → Fin a → τ)
    (request : Fin k → τ) (payload : Fin k → Fin w → τ) : Frame σ Unit :=
  (f.step (adjacentExpr address request payload)).step (fun _ => allRows k)

/-- The physical Boolean frame accepts exactly the sorted batch's adjacent-read predicate. -/
theorem adjacentFrame_eval (f : Frame σ τ) (address : Fin k → Fin a → τ)
    (request : Fin k → τ) (payload : Fin k → Fin w → τ) (x : σ → Bool) :
    (adjacentFrame f address request payload).eval x () = true ↔
      Adjacent (pinRows address request payload (f.eval x)) := by
  simp only [adjacentFrame, Frame.step_eval, allRows_eval, adjacentExpr_eval, Adjacent]

/-- The added gates are linear in the number of rows times their bit width, including
a constant final gate budget for an empty batch. -/
theorem adjacentFrame_size (f : Frame σ τ) (address : Fin k → Fin a → τ)
    (request : Fin k → τ) (payload : Fin k → Fin w → τ) :
    (adjacentFrame f address request payload).size ≤ f.size + k * (10 * (a + w) + 11) + 2 := by
  have h₁ := Frame.step_size_le f (adjacentExpr address request payload) _ (adjacentExpr_size address request payload)
  have h₂ := Frame.step_size_le (f.step (adjacentExpr address request payload))
    (fun _ : Unit => allRows k) _ (fun _ => allRows_size k)
  simp only [Fintype.card_fin, Fintype.card_unit, one_mul] at h₁ h₂
  apply h₂.trans
  nlinarith

end ParseBatchLookup

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchChildValidity

/-! # Finite-index interface for the batched child lookups -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP

variable {V H : Type*} {n J : ℕ}

/-- An addressed read of a finite table succeeds precisely when a physical row with the
given index and label exists. This includes rejection beyond the last row. -/
theorem rootAt_ofFn_iff (rs : Fin J → GrammarLabel V H n) (u k : ℕ) (h : H) :
    RootAt (List.ofFn rs) u k h ↔
      ∃ t : Fin J, t.val = u ∧ depth (rs t) = k ∧ state (rs t) = h := by
  constructor
  · rintro ⟨a, ha, hd, hs⟩
    obtain ⟨hu, he⟩ := List.getElem?_eq_some_iff.mp ha
    let t : Fin J := ⟨u, by simpa using hu⟩
    have he' : rs t = a := by simpa only [List.getElem_ofFn] using he
    exact ⟨t, rfl, he' ▸ hd, he' ▸ hs⟩
  · rintro ⟨t, rfl, hd, hs⟩
    refine ⟨rs t, ?_, hd, hs⟩
    exact List.getElem?_eq_some_iff.mpr ⟨by simp, by simp⟩

private theorem local_ofFn_iff (rs : Fin J → GrammarLabel V H n) (u : Fin J) :
    Local (List.ofFn rs) u.val (rs u) ↔ u.val+2*depth (rs u) < J ∧
      ∀ q ∈ childRequests u.val (rs u),
        ∃ t : Fin J, t.val = q.address ∧ depth (rs t) = q.layer ∧ state (rs t) = q.parent := by
  rcases hr : rs u with v | ⟨d,h,b,i,j⟩ <;>
    simp only [Local, List.length_ofFn, childRequests, List.mem_cons, List.not_mem_nil, or_false,
      false_implies, and_true, forall_eq_or_imp, forall_eq, rootAt_ofFn_iff]
  simp

/-- The abstract preorder verifier on a fixed-length physical block is equivalent to the
pointwise format/interval/root checks and the batched lookup relation. -/
theorem valid_ofFn_iff (d : Fin n) (h : H) (rs : Fin (2*d.val+1) → GrammarLabel V H n) :
    Valid d h (List.ofFn rs) ↔
      (∀ u : Fin (2*d.val+1), u.val + 2*depth (rs u) < 2*d.val+1 ∧
        (u.val = 0 → depth (rs u) = d.val ∧ state (rs u) = h)) ∧
      ∀ u : Fin (2*d.val+1), ∀ q ∈ childRequests u.val (rs u),
        ∃ t : Fin (2*d.val+1), t.val = q.address ∧ depth (rs t) = q.layer ∧ state (rs t) = q.parent := by
  have hlocal : (∀ u r, (List.ofFn rs)[u]? = some r → Local (List.ofFn rs) u r) ↔
      ∀ u : Fin (2*d.val+1), Local (List.ofFn rs) u.val (rs u) := by
    constructor
    · intro all u
      exact all _ _ (List.getElem?_eq_some_iff.mpr
        ⟨by simpa only [List.length_ofFn] using u.isLt, by simp only [List.getElem_ofFn]⟩)
    · intro all u r hr
      obtain ⟨hu, he⟩ := List.getElem?_eq_some_iff.mp hr
      let i : Fin (2*d.val+1) := ⟨u, by simpa using hu⟩
      have hi : rs i = r := by simpa only [List.getElem_ofFn] using he
      exact hi ▸ all i
  simp only [Valid, List.length_ofFn, true_and, hlocal, rootAt_ofFn_iff, local_ofFn_iff]
  constructor
  · rintro ⟨⟨root, hroot, hd, hs⟩, all⟩
    refine ⟨fun u => ⟨(all u).1, fun hu => ?_⟩, fun u => (all u).2⟩
    have he : u = root := Fin.ext (hu.trans hroot.symm)
    exact he ▸ ⟨hd, hs⟩
  · rintro ⟨rows, children⟩
    let z : Fin (2*d.val+1) := ⟨0, Nat.succ_pos _⟩
    exact ⟨⟨z, rfl, (rows z).2 rfl⟩, fun u => ⟨(rows u).1, children u⟩⟩

end ParseRecords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchVerifierLeavesEncoding

/-!
# Padded leaf keys for a preorder query block

A key uses a dummy tag, the selected bit and the binary position. Internal
records and the unused sorting lanes have a single, fixed dummy code.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLeaves

open VPVNP BorderVNP.ParseRecords BorderVNP.ParseBatchSort

variable {α : Type*} {m g n rows cap : ℕ}

/-- Fill unused sorting lanes with one fixed value. -/
def pad (rows : Fin rows → α) (dummy : α) (i : Fin cap) : α :=
  if h : i.val < _ then rows ⟨i.val,h⟩ else dummy

private theorem ofFn_pad (a : Fin rows → α) (z : α) (h : rows ≤ cap) :
    List.ofFn (pad (cap := cap) a z) = List.ofFn a ++ List.replicate (cap-rows) z := by
  apply List.ext_getElem
  · simp; omega
  · intro j hj hk
    simp only [List.getElem_ofFn, pad, List.getElem_append, List.length_ofFn]
    split <;> simp_all

/-- The numeric position in a canonical record fits the word width. -/
theorem position_lt (g n : ℕ) (i : Fin m) : i.val < 2 ^ recordWidth m g n :=
  i.isLt.trans_le ((le_max_left ..).trans ((Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)))

/-- The prefix discriminates dummy keys and the selected bit. The position field
retains the same bit order as the physical record. -/
def keyBits (g n : ℕ) : Option (Fin m × Bool) → Fin (recordWidth m g n + 2) → Bool
  | none => Fin.cons true (fun _ => false)
  | some (i, b) => Fin.cons false (Fin.cons b (RAMSerialization.wordBits _ ⟨i.val, position_lt g n i⟩))

/-- Distinct labels, including the dummy, have distinct binary keys. -/
theorem keyBits_injective (m g n : ℕ) : Function.Injective (@keyBits m g n) := by
  rintro (_ | ⟨i,b⟩) (_ | ⟨j,c⟩) e
  · rfl
  · have h := congrFun e 0; simp [keyBits] at h
  · have h := congrFun e 0; simp [keyBits] at h
  · have h := Fin.cons_inj.mp e
    have ht := Fin.cons_inj.mp h.2
    have hij : i = j := Fin.ext (congrArg (fun z : Fin (2 ^ recordWidth m g n) => z.val) ((RAMSerialization.wordBits _).injective ht.2))
    rw [hij, ht.1]

/-- The two sorting arrays contain the same padded words exactly when the queried
variables have the multiset prescribed by the actual leaf records. -/
theorem padded_keys_iff (d : Fin n) (q : Fin m → Fin m × Bool)
    (records : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n)
    (hd : rows = 2*d.val+1) (hm : m = d.val+1) (hcap : rows ≤ cap) :
    (List.ofFn fun i : Fin cap => value (keyBits g n (pad (terminal ∘ records) none i))).Perm
      (List.ofFn fun i : Fin cap => value (keyBits g n (pad (some ∘ q) none i))) ↔
        Matches d q (List.ofFn records) := by
  let K := value ∘ (@keyBits m g n)
  have hK : Function.Injective K := (value_injective _).comp (keyBits_injective m g n)
  have hrep : Multiset.replicate (cap - m) (none : Option (Fin m × Bool)) =
      Multiset.replicate d.val none + Multiset.replicate (cap - rows) none := by
    rw [← Multiset.replicate_add]
    congr 1; omega
  change (List.ofFn (K ∘ pad (cap := cap) (terminal ∘ records) none)).Perm
    (List.ofFn (K ∘ pad (cap := cap) (some ∘ q) none)) ↔ _
  rw [← List.map_ofFn, ← List.map_ofFn, ← Multiset.coe_eq_coe]
  change Multiset.map K (List.ofFn (pad (cap := cap) (terminal ∘ records) none)) =
    Multiset.map K (List.ofFn (pad (cap := cap) (some ∘ q) none)) ↔ _
  rw [(Multiset.map_injective hK).eq_iff, ofFn_pad _ _ hcap, ofFn_pad _ _ (by omega : m ≤ cap)]
  simp only [← Multiset.coe_add, Multiset.coe_replicate]
  change _ ↔ (List.map terminal (List.ofFn records) : Multiset (Option (Fin m × Bool))) =
    Multiset.replicate d.val none + Multiset.map some (List.ofFn q)
  rw [hrep, ← add_assoc, add_left_inj]
  simp [List.map_ofFn, Function.comp_def, add_comm]

end ParseBatchLeaves

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchBitsQuery

/-! # Bijection of bit assignments with the parses counted by a coefficient query -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VPVNP.ParseGrammar

variable {m g n : ℕ}

/-- Decode each fixed-size record in a guessed list. A malformed record rejects the entire
list. -/
def readBlock (m g n : ℕ) (bs : List (BitSlot (recordWidth m g n) → Bool)) :
    Option (List (GrammarLabel (Fin m × Bool) (Fin g) n)) :=
  bs.mapM (fun b => unpack m g n (fieldsOfBits b))

/-- Successful word decoding permits precisely the canonical bit encodings, slot by slot. -/
theorem readBlock_eq_some_iff {bs : List (BitSlot (recordWidth m g n) → Bool)}
    {rs : List (GrammarLabel (Fin m × Bool) (Fin g) n)} :
    readBlock m g n bs = some rs ↔ bs = rs.map packBits := by
  induction bs generalizing rs with
  | nil => cases rs <;> simp [readBlock]
  | cons b bs ih =>
    rw [readBlock, List.mapM_cons]
    change ((unpack m g n (fieldsOfBits b)).bind (fun t =>
      (readBlock m g n bs).bind (fun ts => some (t :: ts)))) = some rs ↔ _
    simp only [Option.bind_eq_some_iff, unpack_bits_iff, ih, Option.some.injEq]
    constructor
    · rintro ⟨t, rfl, ts, rfl, rfl⟩
      rfl
    · cases rs with
      | nil => simp
      | cons t ts =>
        rintro he
        obtain ⟨hb, hbs⟩ := List.cons.inj he
        exact ⟨t, hb, ts, hbs, rfl⟩

/-- The complete test on a fixed-length block of bit guesses. The same dummy-padded
multiset comparison is used for all tree shapes. -/
def CheckedBits (d : Fin n) (h : Fin g) (x : Fin m → Bool)
    (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) : Prop :=
  ∃ rs, readBlock m g n (List.ofFn bs) = some rs ∧ Valid d h rs ∧
    Matches d (fun i => (i,x i)) rs

/-- The raw bits in the physical slot of an ordered tree. -/
def treeBits (d : Fin n) (h : Fin g) (p : OrderedParse (Fin m × Bool) (Fin g) d.val) :
    Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool :=
  fun i => packBits ((encode d h p)[i.val]'((encode_length d h p).symm ▸ i.isLt))

/-- As a list the guessed block has exactly the bits of the preorder records. -/
theorem ofFn_treeBits (d : Fin n) (h : Fin g) (p : OrderedParse (Fin m × Bool) (Fin g) d.val) :
    List.ofFn (treeBits d h p) = (encode d h p).map packBits := by
  apply List.ext_getElem
  · simp [encode_length]
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_map, treeBits]

/-- Guessing all `(2d−1)(2+6w)` node bits and enforcing the local and padded-leaf checks
counts each parse choice exactly once, including in positive characteristic. Here the
degree is one more than the layer `d.val`. -/
noncomputable def queryBitsEquiv (d : Fin n) (h : Fin g) (x : Fin m → Bool) :
    ParseChoice (Fin g) d x ≃
      {bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool // CheckedBits d h x bs} := by
  classical
  let f (a : ParseChoice (Fin g) d x) :
      {bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool // CheckedBits d h x bs} :=
    ⟨treeBits d h a.1, encode d h a.1, readBlock_eq_some_iff.mpr (ofFn_treeBits d h a.1),
      (queryEquiv d h x a).property⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b e
    apply (queryEquiv d h x).injective
    apply Subtype.ext
    have he : treeBits d h a.1 = treeBits d h b.1 := congrArg Subtype.val e
    have hl : List.ofFn (treeBits d h a.1) = List.ofFn (treeBits d h b.1) := congrArg _ he
    rw [ofFn_treeBits, ofFn_treeBits] at hl
    exact Option.some.inj ((readBlock_eq_some_iff.mpr rfl).symm.trans (readBlock_eq_some_iff.mpr hl))
  · rintro ⟨bs, rs, hread, hvalid, hmatch⟩
    obtain ⟨a, ha⟩ := (queryEquiv d h x).surjective ⟨rs, hvalid, hmatch⟩
    have he : encode d h a.1 = rs := congrArg Subtype.val ha
    refine ⟨a, Subtype.ext ?_⟩
    apply List.ofFn_injective
    change List.ofFn (treeBits d h a.1) = List.ofFn bs
    rw [ofFn_treeBits, he, readBlock_eq_some_iff.mp hread]

/-- The forward map in the bit-level bijection is the preorder bit array. -/
theorem queryBitsEquiv_apply (d : Fin n) (h : Fin g) (x : Fin m → Bool)
    (p : ParseChoice (Fin g) d x) : (queryBitsEquiv d h x p).val = treeBits d h p.1 := rfl

end ParseRecords

end BorderVNP
end Computability
end OAI

end
