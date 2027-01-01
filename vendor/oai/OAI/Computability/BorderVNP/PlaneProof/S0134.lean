module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0083
public import OAI.Computability.BorderVNP.PlaneProof.S0124
public import OAI.Computability.BorderVNP.PlaneProof.S0093
public import OAI.Computability.BorderVNP.PlaneProof.S0107
public import OAI.Computability.BorderVNP.PlaneProof.S0004

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedBankRecordWords

/-! # Boolean public fields for the origin and terminal sparse records

The public branch supplies the number of matched blocks and one count per fixed
term. Each row's base, its padding offset, and its padding length are computed
by a fixed straight-line expression in those words. The private verifier reads
the resulting rectangles by copy and lane indices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open ParseBatchSort VPVNP.VerifierNetwork Crossing.Profile.Cell Word
open scoped Classical

/-- A selector spoke at the origin, or a selector, original, or feeder at a terminal. -/
abbrev Slice (D A : ℕ) := (Fin D × Bool) ⊕ (Unit ⊕ Unit ⊕ Fin A)

/-- Mutable address columns of a row of the fixed-stride local assignment bank. -/
inductive SliceColumn where | base | padBase | padWidth
  deriving DecidableEq

instance : Fintype SliceColumn :=
  ⟨{.base,.padBase,.padWidth},by intro c; cases c <;> simp⟩

/-- Pass-through count words, followed by the computed addresses of all sparse rows. -/
abbrev Header (D A : ℕ) := Option (Fin A) ⊕ (Slice D A × SliceColumn)

variable {D A : ℕ} (b : ℕ)

private noncomputable def rank : Slice D A → ℕ
  | .inl u => (Fintype.equivFin (Fin D × Bool) u).val
  | .inr u => (Fintype.equivFin (Unit ⊕ Unit ⊕ Fin A) u).val

/-- The fixed number of lanes per copy in this physical slice. -/
def lanes : Slice D A → ℕ
  | .inl _ | .inr (.inl _) => Nat.clog 2 A
  | .inr (.inr _) => b

private def countField : Slice D A → Option (Fin A)
  | .inr (.inr (.inr a)) => some a
  | _ => none

private def strideScale : Slice D A → ℕ
  | .inl _ => Fintype.card (Fin D × Bool) * Nat.clog 2 A
  | .inr _ => Nat.clog 2 A + 2*b

private noncomputable def code (r : Slice D A) (c : SliceColumn) : WidthExpr (Option (Fin A)) :=
  let base := PoolCircuit.scaleExpr none (rank r * strideScale b r)
  let stride := PoolCircuit.scaleExpr none (strideScale b r)
  let used := PoolCircuit.scaleExpr (countField r) (lanes b r)
  match c with
  | .base => base
  | .padBase => .binary .add base used
  | .padWidth => .binary .sub stride used

/-- Each accepted header has exactly these linear arithmetic field values. -/
noncomputable def headerWord (x : Option (Fin A) → ℕ) : Header D A → ℕ
  | .inl i => x i
  | .inr (r,c) =>
    let stride := strideScale b r * x none
    let start := rank r * stride
    let used := lanes b r * x (countField r)
    match c with
    | .base => start
    | .padBase => start + used
    | .padWidth => stride - used

private noncomputable def expression : Header D A → WidthExpr (Option (Fin A))
  | .inl i => .field i
  | .inr (r,c) => code b r c

private theorem expr_value (x : Option (Fin A) → ℕ) (i : Header D A) :
    (expression b i).eval x = headerWord b x i := by
  rcases i with _ | ⟨r,c⟩
  · rfl
  · cases c <;> simp only [expression,code,headerWord,WidthExpr.eval,PoolCircuit.scale_eval,Op.apply,Nat.mul_assoc]

/-- A bound on the end of every reserved row and its occupied prefix. -/
def HeaderFits (w : ℕ) (x : Option (Fin A) → ℕ) : Prop :=
  ∀ r : Slice D A, (rank r + 1) * (strideScale b r * x none) < 2^w ∧
    lanes b r * x (countField r) ≤ strideScale b r * x none

private theorem expr_fits {w : ℕ} (x : Option (Fin A) → ℕ) (h : ∀ i, x i < 2^w)
    (hf : HeaderFits (D := D) b w x) (i : Header D A) : (expression b i).Fits w x := by
  rcases i with i | ⟨r,c⟩
  · exact h i
  · obtain ⟨hroom,hused⟩ := hf r
    rw [Nat.add_mul,Nat.one_mul] at hroom
    have hstart : rank r * strideScale b r * x none < 2^w := by rw [Nat.mul_assoc]; omega
    have hs := PoolCircuit.scale_fits w x none _ (h none) hstart
    have ht := PoolCircuit.scale_fits w x none (strideScale b r) (h none) (by omega)
    have hu := PoolCircuit.scale_fits w x (countField r) (lanes b r) (h _) (by omega)
    cases c with
    | base => exact hs
    | padBase =>
      refine ⟨hs,hu,?_⟩
      simp only [Op.apply,PoolCircuit.scale_eval,Nat.mul_assoc]
      omega
    | padWidth =>
      refine ⟨ht,hu,?_⟩
      simp only [Op.apply,PoolCircuit.scale_eval]
      omega

/-- Static size coefficient of the public word compiler for one seed. -/
noncomputable def headerNodes (D A b : ℕ) : ℕ :=
  ∑ i : Header D A, (expression b i).nodes

/-- All origin and terminal record operands are emitted by one shared gate list. -/
theorem exists_headerFrame {S σ : Type*} [Fintype S] [Fintype σ] (D A b w : ℕ)
    (source : Frame σ (S × Option (Fin A) × Fin w)) :
    ∃ f : Frame σ (S × Header D A × Fin w),
      f.size ≤ source.size + 1 + Fintype.card S * (headerNodes D A b * (100*(w+1)^2)) ∧
      ∀ x s, let counts := fun i => value (fun j => source.eval x (s,i,j))
        HeaderFits (D := D) b w counts →
          ∀ i, value (fun j => f.eval x (s,i,j)) = headerWord b counts i := by
  classical
  let leaf (p : S × Header D A) := ((expression b p.2).frame w).subst
    (Frame.initial (fun i : Option (Fin A) × Fin w => (p.1,i)))
  obtain ⟨joint,hs,he⟩ := Crossing.exists_parallelFrames leaf
  let pins (i : S × Header D A × Fin w) : Σ _ : S × Header D A, Fin w := ⟨(i.1,i.2.1),i.2.2⟩
  refine ⟨(joint.select pins).subst source, ?_, ?_⟩
  · have hl (p : S × Header D A) : (leaf p).size ≤ (expression b p.2).nodes * (100*(w+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (expression b p.2).frame_size w
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hl t)
    have htotal : (∑ p : S × Header D A, (expression b p.2).nodes * (100*(w+1)^2)) =
        Fintype.card S * (headerNodes D A b * (100*(w+1)^2)) := by
      simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        Nat.cast_id,headerNodes,← Finset.sum_mul,Nat.mul_assoc]
    rw [htotal] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    exact (Nat.add_le_add_left (hs.trans (Nat.add_le_add_left hsum 1)) _).trans_eq (by omega)
  · intro x s counts hfit i
    let z := fun p : Option (Fin A) × Fin w => source.eval x (s,p)
    have hv : (fun j => ((joint.select pins).subst source).eval x (s,i,j)) = ((expression b i).frame w).eval z := by
      funext j
      simp [Frame.subst_eval,pins,he,leaf,z]
      congr 1
      funext k
      simp
    rw [hv]
    exact ((expression b i).frame_value w z (expr_fits b counts (fun _ => value_lt _) hfit i)).trans
      (expr_value b counts i)

/-- Numerical values of the three columns of a physical assignment-bank slice. -/
noncomputable def sliceRead {R : Type*} [Fintype R] (L : BankLayout R) (r : R) : SliceColumn → ℕ
  | .base => address L r 0
  | .padBase => address L r (active L r)
  | .padWidth => L.stride - active L r

/-- At the origin the computed columns use exactly the shared selector-bank stride. -/
theorem origin_word (j : ℕ) (p : Fin A → ℕ) (r : Fin D × Bool) (c : SliceColumn) :
    headerWord b (fun i => i.elim j p) (.inr (.inl r,c)) =
      sliceRead (originLayout (Fin D × Bool) j A) r c := by
  cases c <;> simp only [headerWord,rank,strideScale,lanes,countField,Option.elim,sliceRead,
    address,active,originStride,add_zero] <;> (try simp only [originLayout]) <;> ac_rfl

/-- For an attained histogram the terminal uses the selector and the two copies of the
matched lanes (one gathered and one distributed over the feeders). -/
theorem terminal_word (j : ℕ) (p : Fin A → ℕ) (hp : ∑ a, p a = j)
    (r : Unit ⊕ Unit ⊕ Fin A) (c : SliceColumn) :
    headerWord (D := D) b (fun i => i.elim j p) (.inr (.inr r,c)) =
      sliceRead (terminalLayout j b p) r c := by
  rcases r with _ | _ | _ <;> cases c <;>
    simp only [headerWord,rank,strideScale,lanes,countField,Option.elim,sliceRead,address,
      active,terminalStride j b p hp,add_zero] <;> (try simp only [terminalLayout,Sum.elim_inl,Sum.elim_inr]) <;> ac_rfl

/-- The arithmetic fit conditions follow from the sizes of the two allocated physical
banks and attainability of the count vector. -/
theorem headerFits_of_capacity (w j : ℕ) (p : Fin A → ℕ) (hp : ∑ a, p a = j)
    (ho : Fintype.card (Fin D × Bool) * (originLayout (Fin D × Bool) j A).stride < 2^w)
    (ht : Fintype.card (Unit ⊕ Unit ⊕ Fin A) * (terminalLayout j b p).stride < 2^w) :
    HeaderFits (D := D) b w (fun i => i.elim j p) := by
  intro r
  rcases r with u | v
  · let L := originLayout (Fin D × Bool) j A
    have hstride : strideScale b (.inl u : Slice D A) * j = L.stride := by
      rw [show L.stride = _ from originStride (P := Fin D × Bool) j A]
      dsimp [strideScale]
      ac_rfl
    change (rank (.inl u : Slice D A) + 1) * (strideScale b (.inl u : Slice D A) * j) < 2^w ∧
      Nat.clog 2 A * j ≤ strideScale b (.inl u : Slice D A) * j
    rw [hstride]
    refine ⟨(Nat.mul_le_mul_right _ (Fintype.equivFin (Fin D × Bool) u).isLt).trans_lt ho, ?_⟩
    rw [Nat.mul_comm]
    exact Finset.single_le_sum (f := fun r => L.copies r * L.lanes r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  · let L := terminalLayout j b p
    have hstride : strideScale b (.inr v : Slice D A) * j = L.stride := by
      rw [show L.stride = _ from terminalStride j b p hp]
      exact Nat.mul_comm _ _
    change (rank (.inr v : Slice D A) + 1) * (strideScale b (.inr v : Slice D A) * j) < 2^w ∧
      lanes b (.inr v : Slice D A) * (countField (.inr v : Slice D A)).elim j p ≤ strideScale b (.inr v : Slice D A) * j
    rw [hstride]
    refine ⟨(Nat.mul_le_mul_right _ (Fintype.equivFin (Unit ⊕ Unit ⊕ Fin A) v).isLt).trans_lt ht, ?_⟩
    have h := Finset.single_le_sum (f := fun r => L.copies r * L.lanes r)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    rcases v with _ | _ | _ <;> rw [Nat.mul_comm] <;> exact h

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverPlacedTileFrame

/-!
# Computing the tile of a moved relative pattern

Given the deep tile address, two parallel frames compute the motion correction and
the shallower residue used to select a displacement. Their product is the geometric
placement. The polynomial gate bound depends on the motion and its clearing exponent
and works for every displacement table at every depth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

/-- Polynomial gate bound for the actual relative-pattern placement, uniform over
arbitrary fixed displacements on the finite low-residue domain. -/
theorem placedTile_frames {g : Cover.Frame.SL} {a : ℕ} (hg : Cover.Frame.Clears g a) :
    ∃ C e : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (offset : Deck (1+2*a) → Deck (d+2*a)),
      ∃ f : Frame (Slots (width (d+2*a+2*a))) (Slots (width (d+2*a))),
        f.size ≤ C*(d+1)^e ∧ ∀ x, f.eval (deckWires _ x) =
          deckWires _ (Cover.Frame.placedTile hg hd offset x) := by
  obtain ⟨M,m,hM⟩ := motionDeck_frames hg
  obtain ⟨R,r,hR⟩ := deckReduction_frames
  obtain ⟨U,u,hU⟩ := deckMul_frames
  let k := 1+2*a
  let A := Fintype.card (Deck k)
  let out : TimeBound := TimeBound.variable + .const (2*a)
  let deep : TimeBound := out + .const (2*a)
  let lookup : TimeBound := .const (A*(9*width k+2)) + .const (90*(2*A+1)) * out
  let bound : TimeBound := (.const M * out^m + (.const R * deep^r + lookup)) + .const U * out^u
  obtain ⟨C,e,_,_,hC⟩ := bound.growth
  refine ⟨C,e,?_⟩
  intro d hd offset
  let l := d+2*a
  let z := l+2*a
  have hk : k ≤ z := by dsimp [k,z,l]; omega
  have hl : 1 ≤ l := by dsimp [l]; omega
  obtain ⟨move,hm,hmove⟩ := hM l
  obtain ⟨low,hr,hlow⟩ := hR z k hk
  obtain ⟨table,ht,htable⟩ := offsetFrame k l offset
  obtain ⟨mul,hu,hmul⟩ := hU l
  let pair := Crossing.parallelFrame move (table.subst low)
  refine ⟨mul.subst pair, ?_, ?_⟩
  · have ho : out.eval (d+1) = l+1 := by simp [out,l]; omega
    have hz : deep.eval (d+1) = z+1 := by simp [deep,ho,z]; omega
    have ht' : table.size ≤ lookup.eval (d+1) := by
      simp only [lookup,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,ho]
      exact ht.trans (by dsimp [width,A]; ring_nf; rfl)
    have h := Nat.add_le_add (Nat.add_le_add hm (Nat.add_le_add hr ht')) hu
    simp only [pair,Frame.subst_size,Crossing.parallelFrame_size]
    apply h.trans
    simpa only [bound,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,TimeBound.eval_pow,ho,hz]
      using hC (d+1) (by omega)
  · intro x
    have hpair : pair.eval (deckWires z x) = Sum.elim
        (deckWires l (Cover.Frame.motionDeck hg hl x))
        (deckWires l (offset (deckReduction hk x))) := by
      funext i
      cases i with
      | inl i => simpa only [pair,Crossing.parallelFrame_eval_inl,Sum.elim_inl] using congrFun (hmove hl x) i
      | inr i =>
        simp only [pair,Crossing.parallelFrame_eval_inr,Sum.elim_inr,Frame.subst_eval,hlow,htable]
    funext i
    rw [Frame.subst_eval,hpair]
    exact congrFun (hmul _ _) i

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverProductMetadataFrame

/-!
# Relative metadata selected by low product-tile addresses

A relative catalog entry is supplied by its one-hot type and the current
product tile by its canonical deck wires. Each coordinate is projected to the
fixed low quotient before a single finite lookup emits all requested
metadata bits. The lookup table can contain segment IDs, bins, or histogram
positions, and its gate bound is uniform in the high cover depth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

/-- Dynamic relative type and product-address input for a finite metadata table. -/
def metadataInput {T : Type*} [DecidableEq T] {q : ℕ} (l : ℕ) (t : T) (x : Fin q → Deck l) :
    T ⊕ (Fin q × Slots (width l)) → Bool :=
  Sum.elim (fun s => decide (s=t)) (fun p => deckWires l (x p.1) p.2)

private theorem metadataInput_injective {T : Type*} [DecidableEq T] (q k : ℕ) :
    Function.Injective (fun p : T × (Fin q → Deck k) => metadataInput k p.1 p.2) := by
  intro a b h
  apply Prod.ext
  · have he := congrFun h (.inl a.1)
    simpa [metadataInput] using he
  · funext i
    apply deckWires_injective k
    funext j
    exact congrFun h (.inr (i,j))

/-- A polynomial-size frame performs any fixed finite lookup indexed by the
one-hot relative type and all low residues of a `q`-factor tile. All table
entries share the same actual high-to-low quotient computations. -/
theorem productMetadataFrames {T I : Type*} [Fintype T] [DecidableEq T] [Fintype I]
    (q k : ℕ) :
    ∃ C e : ℕ, ∀ (l : ℕ) (h : k ≤ l) (table : T → (Fin q → Deck k) → I → Bool),
      ∃ f : Frame (T ⊕ (Fin q × Slots (width l))) I, f.size ≤ C*(l+1)^e ∧
        ∀ (t : T) (x : Fin q → Deck l),
          f.eval (metadataInput l t x) = table t (fun i => deckReduction h (x i)) := by
  obtain ⟨D,e,hD⟩ := deckReduction_frames
  let N := Fintype.card (T × (Fin q → Deck k))
  let L := N*(3*Fintype.card (T ⊕ (Fin q × Slots (width k)))+2) + Fintype.card I*(2*N+1)
  refine ⟨1+q*D+L,e,?_⟩
  intro l h table
  obtain ⟨low,hl,hel⟩ := hD l k h
  let read (i : Fin q) (j : Slots (width l)) : T ⊕ (Fin q × Slots (width l)) := .inr (i,j)
  let factors (i : Fin q) := low.subst (Frame.initial (read i))
  obtain ⟨all,ha,hea⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin q => Slots (width k)) factors
  let joint := Crossing.parallelFrame (Frame.initial Sum.inl)
    (all.select fun z : Fin q × Slots (width k) => ⟨z.1,z.2⟩)
  have hj : joint.size ≤ 1+q*D*(l+1)^e := by
    have hb : all.size ≤ 1+q*low.size := by
      simpa [factors] using ha
    simp only [joint, Crossing.parallelFrame_size, Frame.initial_size, zero_add, Frame.select_size]
    exact hb.trans (Nat.add_le_add_left (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left q hl) _)
  have hjEval (t : T) (x : Fin q → Deck l) :
      joint.eval (metadataInput l t x) = metadataInput k t (fun i => deckReduction h (x i)) := by
    funext j
    cases j with
    | inl s => simp [joint,metadataInput]
    | inr z =>
      have hr : (Frame.initial (read z.1)).eval (metadataInput l t x) = deckWires l (x z.1) :=
        funext fun i => by simp [read,metadataInput]
      simp only [joint, Crossing.parallelFrame_eval_inr, Frame.select_eval, hea, factors,
        Frame.subst_eval, hr, hel]
      rfl
  let key (p : T × (Fin q → Deck k)) := metadataInput k p.1 p.2
  obtain ⟨pick,hp,hep⟩ := lookupFrame key (metadataInput_injective q k) (fun p => table p.1 p.2)
  refine ⟨pick.subst joint, ?_, ?_⟩
  · change pick.size ≤ L at hp
    rw [Frame.subst_size]
    have hz : 1 ≤ (l+1)^e := Nat.one_le_pow _ _ (by omega)
    apply (Nat.add_le_add hj hp).trans
    have hL := Nat.mul_le_mul_left L hz
    simp only [Nat.mul_one] at hL
    nlinarith only [hz,hL]
  · intro t x
    funext i
    rw [Frame.subst_eval,hjEval]
    exact congrFun (hep (t,fun j => deckReduction h (x j))) i

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end
