module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0099
public import OAI.Computability.BorderVNP.PlaneProof.S0057
public import OAI.Computability.RationalHitting.SignedArithmetic
public import OAI.Computability.BorderVNP.PlaneProof.S0081
public import OAI.Computability.BorderVNP.PlaneProof.S0096
public import OAI.Computability.BorderVNP.PlaneProof.S0085
public import OAI.Computability.BorderVNP.PlaneProof.S0004
public import OAI.Computability.VPVNP.VerifierMachineDecodeMatch

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CoverMotionFibers

/-!
# Bounded preimages of a finite-tile placement

The locality estimate in §6 can be expressed directly in tile addresses. Fix
one relative source segment. Its output tile is the motion correction times
a displacement depending only on the fixed low residue. For the same low
residue the displacement cancels. Conjugating back by the inverse motion
then bounds the number of possible input tiles by a fixed congruence index.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

private theorem lift_card (d k l : ℕ) (hl : l = d+k) (hd : 2 ≤ d) (t : Deck d) :
    (CoverDeck.fiber (deckReduction (show d ≤ l by omega)) t).card = (7^3)^k := by
  subst l
  let π := deckReduction (show d ≤ d+k by omega)
  have hs := deckReduction_surjective (show d ≤ d+k by omega)
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := π) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  change Finset.univ.card = ∑ v, (CoverDeck.fiber π v).card at hsum
  simp_rw [CoverDeck.fiber_card_eq_kernel π hs] at hsum
  simp only [Finset.card_univ,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
    ← Nat.card_eq_fintype_card (α := Deck _),deck_card] at hsum
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hd
  have hg : tileCount (d+k) = (7^3)^k * tileCount d := by
    rw [show d+k = (n+k)+2 by omega,show d=n+2 by omega,tileCount_eq (n+k),tileCount_eq n,pow_add]
    ring
  have hp : 0 < tileCount d := by
    rw [show d=n+2 by omega,tileCount_eq n]
    exact Nat.mul_pos (by positivity) tileCount_two_bounds.1
  rw [hg] at hsum
  rw [CoverDeck.fiber_card_eq_kernel π hs t]
  exact Nat.mul_right_cancel hp ((mul_comm _ _).trans hsum.symm)

/-- Two representatives with the same low table entry and the same output
correction at depth `d+2*a` have the same input tile at depth `d`. -/
theorem same_depth_of_same_correction {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (x y : lattice 1) (hl : tile (1+2*a) x = tile (1+2*a) y)
    (ho : tile (d+2*a) (correction hg x) = tile (d+2*a) (correction hg y)) :
    tile d x = tile d y := by
  have hr : lowRepresentative a x = lowRepresentative a y := congrArg Quotient.out hl
  have h := conjugate_lattice hg.inv d ((tile_eq_iff _ _ _).mp ho)
  apply (tile_eq_iff _ _ _).mpr
  change g⁻¹*((g*((y:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹) *
    (g*((x:SL)*(lowRepresentative a x : SL)⁻¹)*g⁻¹)⁻¹)*g⁻¹⁻¹ ∈ lattice d at h
  rw [hr] at h
  simpa only [show g⁻¹*((g*((y:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹) *
    (g*((x:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹)⁻¹)*g⁻¹⁻¹ = (y:SL)*(x:SL)⁻¹ by group] using h

/-- Output tile of one fixed relative pattern. The fixed table determines
the displacement from the correction tile. -/
noncomputable def placedTile {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d)
    (offset : Deck (1+2*a) → Deck (d+2*a)) (x : Deck (d+2*a+2*a)) : Deck (d+2*a) :=
  motionDeck hg (show 1 ≤ d+2*a by omega) x *
    offset (deckReduction (show 1+2*a ≤ d+2*a+2*a by omega) x)

private theorem coarse_of_same_placement {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d)
    (offset : Deck (1+2*a) → Deck (d+2*a)) (x y : Deck (d+2*a+2*a))
    (hl : deckReduction (show 1+2*a ≤ d+2*a+2*a by omega) x =
      deckReduction (show 1+2*a ≤ d+2*a+2*a by omega) y)
    (ho : placedTile hg hd offset x = placedTile hg hd offset y) :
    deckReduction (show d ≤ d+2*a+2*a by omega) x =
      deckReduction (show d ≤ d+2*a+2*a by omega) y := by
  unfold placedTile at ho
  rw [hl] at ho
  have he := mul_right_cancel ho
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective ((gamma _).subgroupOf (gamma 1)) x
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective ((gamma _).subgroupOf (gamma 1)) y
  have hl' := congrArg (deckTileEquiv (1+2*a)) hl
  change tile _ (baseFrame u) = tile _ (baseFrame v) at hl'
  have ho' := congrArg (deckTileEquiv (d+2*a)) he
  change deckTileEquiv _ (motionDeck hg _ (u : Deck (d+2*a+2*a))) =
    deckTileEquiv _ (motionDeck hg _ (v : Deck (d+2*a+2*a))) at ho'
  rw [motionDeck_rep,motionDeck_rep] at ho'
  exact (deckTileEquiv d).injective (same_depth_of_same_correction hg d _ _ hl' ho')

/-- The inverse-image multiplicity of a relative segment's output tile is
bounded independently of the output level. The factor `tileCount (1+2*a)`
counts low table keys, and `343^(4*a)` counts all high lifts after the
inverse-conjugation calculation. -/
theorem placedTile_fiber_bound {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 2 ≤ d)
    (offset : Deck (1+2*a) → Deck (d+2*a)) (t : Deck (d+2*a)) :
    (CoverDeck.fiber (placedTile hg (by omega) offset) t).card ≤
      tileCount (1+2*a) * (7^3)^(4*a) := by
  let P := placedTile hg (show 1 ≤ d by omega) offset
  let L := deckReduction (show 1+2*a ≤ d+2*a+2*a by omega)
  let Q := deckReduction (show d ≤ d+2*a+2*a by omega)
  let S := CoverDeck.fiber P t
  have hh (v : Deck (1+2*a)) : (S.filter (fun x => L x = v)).card ≤ (7^3)^(4*a) := by
    by_cases h : (S.filter (fun x => L x = v)).Nonempty
    · obtain ⟨x,hx⟩ := h
      have sub : S.filter (fun y => L y = v) ⊆ CoverDeck.fiber Q (Q x) := by
        intro y hy
        obtain ⟨sy,ly⟩ := Finset.mem_filter.mp hy
        obtain ⟨sx,lx⟩ := Finset.mem_filter.mp hx
        have he := coarse_of_same_placement hg (by omega) offset y x (ly.trans lx.symm)
          ((Finset.mem_filter.mp sy).2.trans (Finset.mem_filter.mp sx).2.symm)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
      refine (Finset.card_le_card sub).trans_eq ?_
      exact lift_card d (4*a) (d+2*a+2*a) (by omega) hd (Q x)
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have hs := Finset.card_eq_sum_card_fiberwise (f := L) (s := S) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  change S.card ≤ _
  rw [hs]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,
    ← Nat.card_eq_fintype_card (α := Deck _),deck_card] using
      Finset.sum_le_sum (s := Finset.univ) (fun v _ => hh v)

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellAddressEvaluator

/-! # A fixed private machine for arithmetic addresses of bounded syntactic depth

A bounded expression is serialized as a binary tree of fixed depth, with ordinary binary
literals and lexical loop indices. All leaves and operators are data. One program handles
every expression of that depth, including data-dependent literals and nested-loop values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Address

open CellSparse RationalHitting.StackLanguage

/-- First three bits distinguish literal, index, sum, product and difference. -/
abbrev Header := Bool × Bool × Bool × ℕ × Unary

/-- Fixed-depth layout. The literal field is binary; the lexical variable index is unary. -/
def Layout : ℕ → Type
  | 0 => Header
  | d+1 => Header × (Layout d × Layout d)

instance layoutCoding (d : ℕ) : Coding (Layout d) := by
  induction d with
  | zero => exact inferInstanceAs (Coding Header)
  | succ d ih => exact inferInstanceAs (Coding (Header × (Layout d × Layout d)))

/-- Actual syntactic depth needed for an expression. -/
def depth : NatExpr → ℕ
  | .lit _ | .index _ => 0
  | .add a b | .mul a b | .sub a b => max (depth a) (depth b) + 1

private def fields : NatExpr → Header
  | .lit n => (false, false, false, n, ⟨0⟩)
  | .index k => (false, true, false, 0, ⟨k⟩)
  | .add .. => (true, false, false, 0, ⟨0⟩)
  | .mul .. => (true, true, false, 0, ⟨0⟩)
  | .sub .. => (true, true, true, 0, ⟨0⟩)

private def children : NatExpr → NatExpr × NatExpr
  | .add a b | .mul a b | .sub a b => (a,b)
  | _ => (.lit 0,.lit 0)

/-- Serialization uses padding only at the fixed syntactic depth of the arithmetic template. -/
def pack : (d : ℕ) → NatExpr → Layout d
  | 0, e => fields e
  | d+1, e => (fields e, pack d (children e).1, pack d (children e).2)

/-- Inputs from a sparse cell fragment and its current loop counters. -/
abbrev Input (d : ℕ) := Layout d × List ℕ

private def leaf (h : Header) (env : List ℕ) : ℕ :=
  if h.2.1 then (env.drop h.2.2.2.2.val).headD 0 else h.2.2.2.1

/-- Numeric value read from a padded descriptor and its current lexical counter bank. -/
def eval : (d : ℕ) → Input d → ℕ
  | 0, (h, env) => leaf h env
  | d+1, ((h,l,r), env) =>
    if h.1 then
      let x := eval d (l, env)
      let y := eval d (r, env)
      if h.2.1 then if h.2.2.1 then x-y else x*y else x+y
    else leaf h env

/-- The expression evaluator reads the actual literals and lexical counters at every node. -/
theorem eval_pack {d : ℕ} (e : NatExpr) (env : List ℕ) (hd : depth e ≤ d) :
    eval d (pack d e, env) = e.eval env := by
  induction d generalizing e with
  | zero =>
    cases e <;> simp_all [depth, eval, pack, fields, leaf, NatExpr.eval]
  | succ d ih =>
    cases e <;> simp_all [depth, eval, pack, fields, children, leaf, NatExpr.eval]

private theorem nat_sub : Poly (fun a : ℕ × ℕ => a.1-a.2) := by
  apply (Poly.positivePart_poly.comp Poly.natDifference).of_eq
  intro ⟨a,b⟩
  by_cases hab : a < b
  · simp [positivePart, show (a:ℤ)-b < 0 by omega, Nat.sub_eq_zero_of_le hab.le]
  · simp [positivePart, show ¬(a:ℤ)-b < 0 by omega]
    omega

private theorem leaf_poly : Poly (fun x : Header × List ℕ => leaf x.1 x.2) := by
  unfold leaf
  apply Poly.cond (by fun_prop) _ (by fun_prop)
  exact (Poly.listGetD (0:ℕ)).comp (show Poly (fun x : Header × List ℕ => (x.1.2.2.2.2,x.2)) by fun_prop)

/-- Concrete stack procedures built from the checked binary arithmetic, list and conditional
programs. The syntactic depth fixes the procedure before the private input is supplied. -/
theorem feasible (d : ℕ) : Poly (eval d) := by
  induction d with
  | zero => exact leaf_poly
  | succ d ih =>
    change Poly (fun x : (Header × (Layout d × Layout d)) × List ℕ =>
      if x.1.1.1 then
        if x.1.1.2.1 then
          if x.1.1.2.2.1 then eval d (x.1.2.1,x.2)-eval d (x.1.2.2,x.2)
          else eval d (x.1.2.1,x.2)*eval d (x.1.2.2,x.2)
        else eval d (x.1.2.1,x.2)+eval d (x.1.2.2,x.2)
      else leaf x.1.1 x.2)
    have hl : Poly (fun x : (Header × (Layout d × Layout d)) × List ℕ => eval d (x.1.2.1,x.2)) :=
      ih.comp (by fun_prop)
    have hr : Poly (fun x : (Header × (Layout d × Layout d)) × List ℕ => eval d (x.1.2.2,x.2)) :=
      ih.comp (by fun_prop)
    exact Poly.cond (by fun_prop)
      (Poly.cond (by fun_prop) (Poly.cond (by fun_prop) (nat_sub.comp (hl.pair hr))
        (Poly.natMul.comp (hl.pair hr))) (Poly.natAdd.comp (hl.pair hr)))
      (leaf_poly.comp (show Poly (fun x : (Header × (Layout d × Layout d)) × List ℕ => (x.1.1,x.2)) by fun_prop))

/-- The same finite private program runs on all sparse expression/loop environments at this
depth. Its input and output registers are clean, and its cost is polynomial in the binary
description length. -/
theorem machine (d : ℕ) :
    ∃ (p : Procedure (Coding.code : Input d → List Bool) Nat.bits (eval d)),
    ∀ (e : NatExpr) (env : List ℕ), depth e ≤ d →
      ∃ t ≤ 2*p.bound.eval ((Coding.code (pack d e,env)).length+1),
        (Structured.lower p.program).Runs t (single p.input (Coding.code (pack d e,env)))
          (single p.output (e.eval env).bits) := by
  obtain ⟨p⟩ := feasible d
  refine ⟨p, fun e env hd => ?_⟩
  obtain ⟨t, ht, h⟩ := p.correct (pack d e, env)
  obtain ⟨k, hk, hr⟩ := Structured.run h
  rw [eval_pack e env hd] at hr
  exact ⟨k, hk.trans (Nat.mul_le_mul_left _ ht), hr⟩

end CellMacro.Address

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverMotionProgram

/-!
# Bit implementation of the finite quaternion motion table

A fixed positive denominator and a finite table of signed integral entries
are compiled into one stack program. On input the cover depth and four binary
address fields, the program evaluates the exact correction using polynomially
many bit steps in the depth. The output fields are canonical residues.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open RationalHitting RationalHitting.StackLanguage Function

private abbrev Modulus := {n : ℕ // 0 < n}

private def quotientRoutine : Program (Fin 10) := .seq divide (.seq (clear 0) (clear 5))

private theorem eval_quotient (a m : ℕ) (hm : 0 < m) :
    ∃ t ≤ 400*(a.bits.length+m.bits.length+1)^2,
      Eval quotientRoutine (both (0 : Fin 10) 5 a.bits m.bits) (single 7 (a/m).bits) t := by
  let s := both (0 : Fin 10) 5 a.bits m.bits
  obtain ⟨t,ht,he⟩ := eval_divide s (by simp [s,divScratch,both,single])
    (by simp [s,both,single]) (by simp [s,both,single]) (by simpa [s] using hm)
  simp only [s,both_first (by decide : (0 : Fin 10) ≠ 5),both_second,wordValue_bits] at ht he
  let u := update (update s 0 (a%m).bits) 7 (a/m).bits
  let v := update u 0 []
  have hc := Eval.seq he (Eval.seq (eval_clear 0 u) (eval_clear 5 v))
  have hend : update v 5 [] = single 7 (a/m).bits := by
    funext k
    by_cases h0 : k = 0 <;> by_cases h5 : k = 5 <;> by_cases h7 : k = 7 <;>
      simp_all [v,u,s,both,single]
  rw [hend] at hc
  refine ⟨_,?_,hc⟩
  simp [v,u,s]
  have hq := nat_bits_mono (Nat.mod_le a m)
  have hprod : (a.bits.length+1)*(m.bits.length+1) ≤
      (a.bits.length+m.bits.length+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  nlinarith only [ht,hprod,hq,Nat.zero_le a.bits.length,Nat.zero_le m.bits.length,
    Nat.zero_le (a.bits.length^2),Nat.zero_le (m.bits.length^2)]

/-- Binary long division by a positive denominator is polynomial-time on the stack machine. -/
theorem quotient_poly : Poly (fun p : ℕ × Modulus => p.1/p.2.val) := by
  refine ⟨Procedure.fromBinary quotientRoutine 0 5 7 (by decide)
    (400*TimeBound.variable^2) ?_ ?_⟩
  · intro a b
    change ∃ t ≤ 400*(a.bits.length+b.val.bits.length+1)^2,
      Eval quotientRoutine (both 0 5 a.bits b.val.bits) (single 7 (a/b.val).bits) t
    exact eval_quotient a b.val b.2
  · intro a b
    have h := nat_bits_mono (Nat.div_le_self a b.val)
    change (a/b.val).bits.length ≤ 400*(a.bits.length+b.val.bits.length+1)^2
    have hh : a.bits.length+b.val.bits.length+1 ≤ (a.bits.length+b.val.bits.length+1)^2 :=
      Nat.le_self_pow (by decide) _
    omega

private theorem positive_remainder {A : Type} [Coding A] {f : A → ℕ} {m : A → Modulus}
    (hf : Poly f) (hm : Poly m) : Poly (fun a => f a % (m a).val) :=
  modularRemainder_poly.comp (hf.pair hm)

private theorem storedInt_poly (z : ℤ) : Poly (fun m : Modulus => storedInt m.val z) := by
  have hr : Poly (fun m : Modulus => z.natAbs%m.val) :=
    positive_remainder (StackLanguage.Poly.const _) Poly.id
  by_cases hz : z < 0
  · have hd := Poly.natDifferenceAbs.comp ((Poly.subtypeVal _).pair hr)
    have hs : Poly (fun m : Modulus => m.val - z.natAbs%m.val) := hd.of_eq (by
      intro m
      have h := Nat.mod_lt z.natAbs m.2
      have he : ((m.val - z.natAbs%m.val : ℕ) : ℤ) = (m.val:ℤ) - (z.natAbs%m.val:ℕ) :=
        Nat.cast_sub h.le
      rw [← he,Int.natAbs_natCast])
    simpa only [storedInt,hz,↓reduceIte] using positive_remainder hs Poly.id
  · simpa only [storedInt,hz,↓reduceIte] using hr

private theorem storedCoords_poly (z : Order) : Poly (fun m : Modulus => storedCoords m.val z) :=
  (storedInt_poly _).pair ((storedInt_poly _).pair ((storedInt_poly _).pair (storedInt_poly _)))

private theorem lowCoords_poly (m : Modulus) : Poly (lowCoords m.val) := by
  have cut {f : BinaryCoords → ℕ} (hf : Poly f) : Poly (fun z => f z % m.val) :=
    positive_remainder hf (StackLanguage.Poly.const m)
  exact (cut Poly.fst).pair ((cut (by fun_prop)).pair ((cut (by fun_prop)).pair (cut (by fun_prop))))

private theorem coord_eq_poly (v : BinaryCoords) : Poly (fun z : BinaryCoords => decide (z = v)) := by
  have bit {f : BinaryCoords → ℕ} (hf : Poly f) (n : ℕ) : Poly (fun z => decide (f z = n)) :=
    (Poly.natZero.comp (Poly.natDifferenceAbs.comp (hf.pair (StackLanguage.Poly.const n)))).of_eq (by intro z; simp [sub_eq_zero])
  have conj {f g : BinaryCoords → Bool} (hf : Poly f) (hg : Poly g) :
      Poly (fun x => f x && g x) := Poly.boolAnd.comp (hf.pair hg)
  have h := conj (bit Poly.fst v.1) (conj (bit (f := fun x => x.2.1) (by fun_prop) v.2.1)
    (conj (bit (f := fun x => x.2.2.1) (by fun_prop) v.2.2.1)
      (bit (f := fun x => x.2.2.2) (by fun_prop) v.2.2.2)))
  apply h.of_eq
  rintro ⟨a,b,c,d⟩
  rcases v with ⟨u,v,w,z⟩
  by_cases ha : a=u <;> by_cases hb : b=v <;> by_cases hc : c=w <;> by_cases hd : d=z <;> simp [ha,hb,hc,hd]

private theorem lookup_poly (table : List (BinaryCoords × Order)) :
    Poly (fun p : Modulus × BinaryCoords => storedCoords p.1.val (lookupInverse p.2 table)) := by
  induction table with
  | nil => exact (storedCoords_poly 1).comp Poly.fst
  | cons e t ih =>
    apply (Poly.cond ((coord_eq_poly e.1).comp Poly.snd) ((storedCoords_poly e.2).comp Poly.fst)
      ih).of_eq
    intro p
    by_cases h : p.2 = e.1 <;> simp [lookupInverse,h]

private theorem divideCoords_poly (m : Modulus) : Poly (divideCoords m.val) := by
  have cut {f : BinaryCoords → ℕ} (hf : Poly f) : Poly (fun z => f z / m.val) :=
    quotient_poly.comp (hf.pair (StackLanguage.Poly.const m))
  exact (cut Poly.fst).pair ((cut (by fun_prop)).pair ((cut (by fun_prop)).pair (cut (by fun_prop))))

/-- A binary polynomial-time stack procedure evaluates the entire fixed table,
including signed constant reduction, lookup, multiplication and division. -/
theorem tableCorrection_poly (a : ℕ) (u v : Order) (t : List (BinaryCoords × Order)) :
    Poly (fun p : Modulus × BinaryCoords => tableCorrection a u v t p.1 p.2) := by
  have prod {f h : Modulus × BinaryCoords → BinaryCoords} (hf : Poly f) (hh : Poly h) :
      Poly (fun p => binaryProduct (p.1, f p, h p)) :=
    binaryProduct_poly.comp (Poly.fst.pair (hf.pair hh))
  have hi := (lookup_poly t).comp (Poly.fst.pair ((lowCoords_poly ⟨7^(1+2*a),by positivity⟩).comp Poly.snd))
  exact (divideCoords_poly ⟨7^(2*a),by positivity⟩).comp
    (prod (prod (prod ((storedCoords_poly u).comp Poly.fst) Poly.snd) hi)
      ((storedCoords_poly v).comp Poly.fst))

private theorem high_modulus_poly (a : ℕ) :
    Poly (fun d : Unary => (⟨7^(d.val+2*a), by positivity⟩ : Modulus)) := by
  have hp : Poly (fun d : Unary => (7:ℤ)^d.val) := Poly.intPow.comp ((StackLanguage.Poly.const 7).pair Poly.id)
  have hn : Poly (fun d : Unary => (7:ℕ)^d.val) :=
    (Poly.intAbs.comp hp).of_eq (by intro d; simp)
  have h := Poly.natMul.comp (hn.pair (StackLanguage.Poly.const (7^(2*a))))
  exact (h.of_eq (by intro d; exact (pow_add 7 d.val (2*a)).symm)).subtypeMk
    (fun _ => by positivity)

/-- Input to the running machine consists solely of the output depth and the
four binary coordinates of the input tile. -/
def correctionAt (a : ℕ) (u v : Order) (t : List (BinaryCoords × Order))
    (input : Unary × BinaryCoords) : BinaryCoords :=
  tableCorrection a u v t ⟨7^(input.1.val+2*a), by positivity⟩ input.2

private theorem correctionAt_poly (a : ℕ) (u v : Order) (t : List (BinaryCoords × Order)) :
    Poly (correctionAt a u v t) := by
  let next (i : Unary × BinaryCoords) : Modulus × BinaryCoords :=
    (⟨7^(i.1.val+2*a),by positivity⟩,i.2)
  have step : Poly next := Poly.pair ((high_modulus_poly a).comp Poly.fst) Poly.snd
  have h := (tableCorrection_poly a u v t).comp step
  exact h.of_eq (fun _ => rfl)

/-- The unary depth and the four modular coordinates fit in the linear motion-input budget. -/
theorem motionDeck_input_length (d a : ℕ) (x : Address (d+2*a)) :
    (code ((⟨d⟩,binaryCoords (d+2*a) x) : Unary × BinaryCoords)).length+1 ≤
      30*(d+2*a+1) := by
  have bits (z : ZMod (7^(d+2*a))) : z.val.bits.length ≤ 3*(d+2*a) := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact residue_lt_bit_bound _ z
  simp only [binaryCoords,prod_code_length,unary_code_length,nat_code_length]
  have b1 := bits x.re
  have b2 := bits x.imI
  have b3 := bits x.imJ
  have b4 := bits x.imK
  omega

/-- For a fixed finite motion, one finite stack program computes the exact
deck correction from the varying depth and modular input address in a
polynomial number of bit steps. -/
theorem motionDeck_bit_steps {g : SL} {a : ℕ} (hg : Clears g a) :
    ∃ (u v : Order) (p : Procedure code code (correctionAt a u v (inverseTable a))),
      ∀ (d : ℕ) (hd : 1 ≤ d) (x : Deck (d+2*a)), ∃ n ≤ p.bound.eval (30*(d+2*a+1)),
        Eval p.program
          (single p.input (code ((⟨d⟩,binaryCoords _ (deckAddress _ x).val) : Unary × BinaryCoords)))
          (single p.output (code (binaryCoords d (deckAddress d (motionDeck hg hd x)).val))) n := by
  obtain ⟨u,hu⟩ := hg.1
  obtain ⟨v,hv⟩ := hg.2
  obtain ⟨p⟩ := correctionAt_poly a u v (inverseTable a)
  refine ⟨u,v,p,?_⟩
  intro d hd x
  obtain ⟨n,hn,he⟩ := p.correct (⟨d⟩,binaryCoords _ (deckAddress _ x).val)
  rw [show correctionAt a u v (inverseTable a) (⟨d⟩,binaryCoords _ (deckAddress _ x).val) =
    binaryCoords _ (deckAddress _ (motionDeck hg hd x)).val from
      tableCorrection_exact hg hd u v hu hv x] at he
  exact ⟨n,hn.trans (p.bound.monotone (motionDeck_input_length d a _)),he⟩

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDeckScoreSum

/-! # Shared full-width binary dot products for the conditional deck scores -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

open PackedHistogram ParseBatchLookup ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {I σ : Type*} [Fintype I] [Fintype σ] {w : ℕ}

/-- The explicit per-batch gate count for direct source and request pins. -/
def queryCost (b k w : ℕ) : ℕ := 2^b * ((k+1+w) + ((w+b)+1+k) +
    b^2*(24*((w+b)+1+k)+1) + w*(60*k+16*w+33) + b^2*(24*(w+b)+1))

/-- Binary address width for a padded batch with these two kinds of rows. -/
def batchBits (U Q : Type*) [Fintype U] [Fintype Q] := Nat.clog 2 (Fintype.card U + Fintype.card Q)

/-- Width sufficient to sum every full-width unsigned product. -/
def sumBits (I : Type*) [Fintype I] (s : ℕ) := s + Nat.clog 2 (Fintype.card I + 1)

private theorem zeros (k : ℕ) : value (fun _ : Fin k => false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [value] using ih

private def extended (s : ℕ) (i : I) : Fin (sumBits I s) → Expr (I × Fin s) :=
  prepend (fun _ : Fin (Nat.clog 2 (Fintype.card I + 1)) => .const false) (fun j : Fin s => .input (i,j))

private theorem extended_value (s : ℕ) (i : I) (x : I × Fin s → Bool) :
    wordValue x (extended s i) = value (fun j => x (i,j)) := by
  have h := prepend_map (StatementCircuit.Expr.eval x)
    (fun _ : Fin (Nat.clog 2 (Fintype.card I + 1)) => (StatementCircuit.Expr.const false : Expr (I × Fin s)))
    (fun j : Fin s => StatementCircuit.Expr.input (i,j))
  exact (congrArg value h).trans (by simp [value_prepend, Function.comp_def, StatementCircuit.Expr.eval, zeros])

private theorem extended_size (s : ℕ) (i : I) (j : Fin (sumBits I s)) : (extended s i j).size = 1 := by
  let h := prepend_map StatementCircuit.Expr.size
    (fun _ : Fin (Nat.clog 2 (Fintype.card I + 1)) => (StatementCircuit.Expr.const false : Expr (I × Fin s)))
    (fun j : Fin s => StatementCircuit.Expr.input (i,j))
  have he := prepend_map (fun _ : Unit => (1:ℕ)) (fun _ : Fin (Nat.clog 2 (Fintype.card I+1)) => ())
    (fun _ : Fin s => ())
  exact congrFun (h.trans he.symm) j

/-- Sum all lanes in one circuit, with leading zero extension preventing overflow. -/
noncomputable def sumFrame (I : Type*) [Fintype I] (s : ℕ) :
    Frame (I × Fin s) (Fin (sumBits I s)) :=
  (queries (layout I Unit) (fun _ (j : Fin 0) => j.elim0) (extended s)
    (fun _ (j : Fin 0) => j.elim0)).select (fun j => ((),j))

theorem sumFrame_size (I : Type*) [Fintype I] (s : ℕ) :
    (sumFrame I s).size ≤ queryCost (batchBits I Unit) 0 (sumBits I s) := by
  simp only [sumFrame, Frame.select_size]
  simpa only [queryCost, batchBits, Nat.mul_one] using queries_size (layout I Unit)
    (fun _ (j : Fin 0) => j.elim0) (extended s) (fun _ (j : Fin 0) => j.elim0) 1 le_rfl
    (fun _ j => j.elim0) (fun i j => (extended_size s i j).le) (fun _ j => j.elim0)

/-- The summation circuit is exact for every input assignment. -/
theorem sumFrame_value (I : Type*) [Fintype I] (s : ℕ) (x : I × Fin s → Bool) :
    value ((sumFrame I s).eval x) = ∑ i, value (fun j => x (i,j)) := by
  have cap : (∑ i : I, value (fun j => x (i,j))) < 2^(sumBits I s) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (value_lt (fun j => x (i,j))).le)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    apply h.trans_lt
    rw [sumBits, pow_add, Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide : 1 < 2) _)) (Nat.two_pow_pos s)
  let keys := fun (_ : I) (j : Fin 0) => (j.elim0 : Expr (I × Fin s))
  let qs := fun (_ : Unit) (j : Fin 0) => (j.elim0 : Expr (I × Fin s))
  have hzero (f : Fin 0 → Expr (I × Fin s)) : wordValue x f = 0 := rfl
  have hfit (a : ℕ) : (∑ i, if wordValue x (keys i) = a then wordValue x (extended s i) else 0) < 2^(sumBits I s) := by
    by_cases ha : a = 0
    · simpa only [hzero, ha, ite_true, extended_value] using cap
    · simp [hzero, Ne.symm ha]
  have h := queries_value (layout I Unit) keys (extended s) qs x hfit ()
  have he : (sumFrame I s).eval x = fun j => (queries (layout I Unit) keys (extended s) qs).eval x ((),j) :=
    funext fun j => Frame.select_eval _ _ _ _
  rw [he, h]
  simp only [hzero, ite_true, extended_value]

/-- One independent full-width multiplication per lane, followed by the exact shared sum. -/
theorem dotFrames :
    ∃ C e : ℕ, ∀ (I : Type*) [Fintype I] (w : ℕ),
      ∃ f : Frame (I × (Fin w ⊕ Fin w)) (Fin (sumBits I (2*w))),
        f.size ≤ 1 + Fintype.card I*(C*(w+1)^e) + queryCost (batchBits I Unit) 0 (sumBits I (2*w)) ∧
        ∀ x, value (f.eval x) = ∑ i, value (fun j => x (i,.inl j)) * value (fun j => x (i,.inr j)) := by
  obtain ⟨C,e,mult⟩ := StackFrame.multiplicationFrames
  refine ⟨C,e,?_⟩
  intro I inst w
  obtain ⟨f,hf,he⟩ := mult w
  let row (i : I) : Frame (I × (Fin w ⊕ Fin w)) (Fin (2*w)) := f.subst (Frame.initial (fun j => (i,j)))
  obtain ⟨all,ha,hw⟩ := Crossing.exists_parallelFrames (out := fun _ : I => Fin (2*w)) row
  let product := all.select fun ij : I × Fin (2*w) => ⟨ij.1,ij.2⟩
  refine ⟨(sumFrame I (2*w)).subst product, ?_, ?_⟩
  · simp only [row, Frame.subst_size, Frame.initial_size, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ha
    simp only [Frame.subst_size, product, Frame.select_size]
    exact Nat.add_le_add (ha.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hf) _)) (sumFrame_size ..)
  · intro x
    have hval : ((sumFrame I (2*w)).subst product).eval x = (sumFrame I (2*w)).eval (product.eval x) :=
      funext fun j => Frame.subst_eval _ _ _ _
    rw [hval, sumFrame_value]
    apply Finset.sum_congr rfl
    intro i _
    have hz : (Frame.initial (fun j : Fin w ⊕ Fin w => (i,j))).eval x =
        Sum.elim (fun j => x (i,.inl j)) (fun j => x (i,.inr j)) := by
      funext j
      cases j <;> simp
    simpa only [product, Frame.select_eval, hw, row, Frame.subst_eval, hz] using
      he (fun j => x (i,.inl j)) (fun j => x (i,.inr j))

end PackedDeckScore

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckChildFrames

/-!
# Listing the children of a dynamically supplied product-cover residue

One shared literal test identifies each possible parent in the public table.
The second gate layer reads the addresses of that parent's children in
ascending canonical order. The number of tests is the number of actual
parent tiles, independently of the ambient binary key space.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)
open VPVNP.VerifierMachineDecode
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Number of children of any parent at the given level. -/
noncomputable def childCount (q d : ℕ) :=
  (CoverDeck.fiber (productReduction q (Nat.le_succ d)) 1).card

/-- The first quotient layer may be smaller than later layers. Every layer
used in digit refinement has at most this fixed number of children. -/
theorem childCount_le (q d : ℕ) (hd : 1 ≤ d) : childCount q d ≤ 7^(3*q) := by
  rcases d with _ | _ | d
  · omega
  · have h := Finset.card_le_univ (CoverDeck.fiber (productReduction q (Nat.le_succ 1)) 1)
    simp only [Fintype.card_fun,Fintype.card_fin,← Nat.card_eq_fintype_card (α := Deck _),deck_card] at h
    exact h.trans ((Nat.pow_le_pow_left tileCount_two_bounds.2 q).trans_eq (pow_mul ..).symm)
  · exact (product_children_card q d 1).le

/-- The fiber over the identity contains the identity. -/
theorem childCount_pos (q d : ℕ) : 0 < childCount q d := by
  exact Finset.card_pos.mpr ⟨1,by simp [CoverDeck.fiber]⟩

/-- The ordered child list has the same length at each parent. -/
theorem digitChildren_length (q d : ℕ) (u : Fin q → Deck d) :
    (digitChildren q d u).length = childCount q d := by
  simpa [digitChildren,childCount] using
    CoverDeck.fiber_card_eq_kernel _ (productReduction_surjective q (Nat.le_succ d)) u

/-- The child with a specified position in the ordered list. -/
noncomputable def childAt (q d : ℕ) (u : Fin q → Deck d) (j : Fin (childCount q d)) :
    Fin q → Deck (d+1) := (digitChildren q d u)[j.val]'(by rw [digitChildren_length]; exact j.isLt)

theorem childAt_list (q d : ℕ) (u : Fin q → Deck d) :
    List.ofFn (childAt q d u) = digitChildren q d u := by
  apply List.ext_getElem (by simp [digitChildren_length])
  intros
  simp [childAt]

private def parentTest (q d : ℕ) (u : Fin q → Deck d) :=
  matchAt (keyWidth q d) 0 (List.ofFn (keyWord q d u))

private theorem parentTest_eval (q d : ℕ) (u v : Fin q → Deck d) :
    (parentTest q d v).eval (keyWord q d u) = decide (u = v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [parentTest,eval_matchAt_drop,Nat.zero_le,List.drop_zero,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨t,ht⟩
    have hlen := congrArg List.length ht
    simp only [List.length_append,List.length_ofFn] at hlen
    have hempty : t = [] := List.length_eq_zero_iff.mp (by omega)
    have hw := List.ofFn_injective (by simpa [hempty] using ht)
    apply (productKey q d).injective
    exact congrArg (ParseBatchCounts.numberWords _) hw
  · rintro rfl
    exact ⟨[],by simp⟩

private noncomputable def parentFlags (q d : ℕ) : Frame (Fin (keyWidth q d)) (Fin q → Deck d) :=
  (Frame.initial id).step (parentTest q d)

private theorem parentFlags_size (q d : ℕ) : (parentFlags q d).size ≤
    Fintype.card (Fin q → Deck d) * (3 * keyWidth q d + 1) := by
  apply (Frame.step_size_le (Frame.initial id) (parentTest q d) _ ?_).trans_eq (Nat.zero_add _)
  intro u
  simpa [parentTest] using size_matchAt (keyWidth q d) 0 (List.ofFn (keyWord q d u))

/-- Shared parent equality tests followed by hardwired table reads. -/
noncomputable def childrenFrame (q d : ℕ) :
    Frame (Fin (keyWidth q d)) (Fin (childCount q d) × Fin (keyWidth q (d+1))) :=
  (parentFlags q d).step fun p =>
    StatementCircuit.table (fun u => keyWord q (d+1) (childAt q d u p.1) p.2)
      StatementCircuit.Expr.input true

/-- On canonical product-address wires, every output row is the indicated
child of the supplied parent. -/
theorem childrenFrame_eval (q d : ℕ) (u : Fin q → Deck d) (j : Fin (childCount q d))
    (b : Fin (keyWidth q (d+1))) :
    (childrenFrame q d).eval (keyWord q d u) (j,b) = keyWord q (d+1) (childAt q d u j) b := by
  rw [childrenFrame,Frame.step_eval]
  have hf (v : Fin q → Deck d) :
      (StatementCircuit.Expr.input v).eval ((parentFlags q d).eval (keyWord q d u)) = decide (u=v) := by
    have hid : (Frame.initial id).eval (keyWord q d u) = keyWord q d u :=
      funext (Frame.initial_eval id (keyWord q d u))
    simpa [parentFlags,StatementCircuit.Expr.eval,hid] using parentTest_eval q d u v
  simpa using StatementCircuit.eval_table ((parentFlags q d).eval (keyWord q d u))
    (fun v => keyWord q (d+1) (childAt q d v j) b) StatementCircuit.Expr.input u hf true

/-- The table circuit has linear cost in the actual number of parents at
fixed output arity and key width. -/
theorem childrenFrame_size (q d : ℕ) : (childrenFrame q d).size ≤
    Fintype.card (Fin q → Deck d) * (3 * keyWidth q d + 1) +
    (childCount q d * keyWidth q (d+1)) * (Fintype.card (Fin q → Deck d) * 4 + 1) := by
  unfold childrenFrame
  have h := Frame.step_size_le (parentFlags q d)
    (fun (p : Fin (childCount q d) × Fin (keyWidth q (d+1))) =>
      StatementCircuit.table (fun u => keyWord q (d+1) (childAt q d u p.1) p.2)
        StatementCircuit.Expr.input true) _ (fun _ => StatementCircuit.size_table_le _ _ _ 1 (fun _ => le_rfl))
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  exact h.trans (Nat.add_le_add_right (parentFlags_size q d) _)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end
