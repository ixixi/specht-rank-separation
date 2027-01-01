module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0267
public import OAI.Computability.BorderVNP.PlaneProof.S0144
public import OAI.Computability.BorderVNP.PlaneProof.S0004
public import OAI.Computability.BorderVNP.PlaneProof.S0205
public import OAI.Computability.BorderVNP.PlaneProof.S0172
public import OAI.Computability.BorderVNP.PlaneProof.S0271
public import OAI.Computability.BorderVNP.PlaneProof.S0255
public import OAI.Computability.BorderVNP.PlaneProof.S0269
public import OAI.Computability.BorderVNP.PlaneProof.S0272
public import OAI.Computability.BorderVNP.PlaneProof.S0186
public import OAI.Computability.BorderVNP.PlaneProof.S0129
public import OAI.Computability.BorderVNP.PlaneProof.S0150
public import OAI.Computability.BorderVNP.PlaneProof.S0260
public import OAI.Computability.BorderVNP.PlaneProof.S0127
public import OAI.Computability.BorderVNP.PlaneProof.S0170
public import OAI.Computability.BorderVNP.PlaneProof.S0268
public import OAI.Computability.BorderVNP.PlaneProof.S0067

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalMoveFrame

/-!
# Computing the first aligned final site move

Each candidate multiplies the source coordinates on the right by a fixed
product deck element. Comparing with the destination uses one gate row per
candidate. The old charge bit and the identity test yield the new charge.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Epoch Crossing Shortening StackFrame RationalHitting
open ParseBatchVerifier
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

/-- Old charge and the two product deck words. True selects the source end. -/
abbrev CableIn (q l : ℕ) := Unit ⊕ (Bool × ProductSlots q l)

/-- The physical inputs to the move-name circuit. -/
def cableInput {q l : ℕ} (charge : Bool) (src dst : Fin q → Deck l) : CableIn q l → Bool :=
  Sum.elim (fun _ => charge) (fun j => productWires l (if j.1 then src else dst) j.2)

private def bitEqual {X : Type*} (a b : X) : Expr X :=
  .or (.and (.input a) (.input b)) (.and (.not (.input a)) (.not (.input b)))

private theorem bitEqual_eval {X : Type*} (a b : X) (x : X → Bool) :
    (bitEqual a b).eval x = true ↔ x a = x b := by
  cases ha : x a <;> cases hb : x b <;> simp [bitEqual,Expr.eval,ha,hb]

/-- One shared equality bit comparing all product-coordinate wires. -/
private noncomputable def equalWords (q l : ℕ) : Frame (ProductSlots q l ⊕ ProductSlots q l) Unit :=
  (Frame.initial id).step fun _ => every fun i : Fin (Fintype.card (ProductSlots q l)) =>
    let t := (Fintype.equivFin (ProductSlots q l)).symm i
    bitEqual (.inl t) (.inr t)

private theorem equalWords_size (q l : ℕ) :
    (equalWords q l).size ≤ 900*q*(l+1)+1 := by
  have h := Frame.step_size_le (Frame.initial (id : ProductSlots q l ⊕ ProductSlots q l → _))
    (fun _ : Unit => every fun i : Fin (Fintype.card (ProductSlots q l)) =>
      let t := (Fintype.equivFin (ProductSlots q l)).symm i
      bitEqual (.inl t) (.inr t)) (10*Fintype.card (ProductSlots q l)+1)
    (fun _ => every_size _ 9 (fun _ => le_rfl))
  simpa [equalWords,ProductSlots,Slots,OAI.Computability.BorderVNP.Cover.AddressCircuit.width,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

private theorem equalWords_eval (q l : ℕ) (x y : Fin q → Deck l) :
    (equalWords q l).eval (Sum.elim (productWires l x) (productWires l y)) () = true ↔ x=y := by
  let z := Sum.elim (productWires l x) (productWires l y)
  have hi : (Frame.initial id).eval z = z := funext (Frame.initial_eval id z)
  change (equalWords q l).eval z () = true ↔ _
  simp only [equalWords,Frame.step_eval,hi,every_eval,bitEqual_eval,z,Sum.elim_inl,Sum.elim_inr]
  constructor
  · intro h
    funext i
    apply deckWires_injective l
    funext j
    simpa only [Equiv.symm_apply_apply,productWires] using h (Fintype.equivFin _ (i,j))
  · rintro rfl; exact fun _ => rfl

/-- Test a single right multiplication against the other end. The cost is
uniform over all fixed displacements in the current quotient. -/
theorem aligned_frames (q : ℕ) : ∃ C k : ℕ, ∀ l (step : Fin q → Deck l),
    ∃ f : Frame (CableIn q l) Unit, f.size ≤ C*(l+1)^k ∧ ∀ charge src dst,
      f.eval (cableInput charge src dst) () = true ↔ dst = src*step := by
  obtain ⟨M,m,hM⟩ := deckMul_frames
  let B : TimeBound := 2 + .const q * (.const 180 * TimeBound.variable + .const M*TimeBound.variable^m) +
    .const (900*q)*TimeBound.variable
  obtain ⟨C,k,_,_,hc⟩ := B.growth
  refine ⟨C,k,?_⟩
  intro l step
  obtain ⟨mul,hs,hmul⟩ := hM l
  let src (i : Fin q) := (Frame.initial (id : CableIn q l → _)).step
    (Sum.elim (fun j : Slots (width l) => Expr.input (.inr (true,i,j)))
      (fun j => Expr.const (deckWires l (step i) j)))
  let lane (i : Fin q) := mul.subst (src i)
  obtain ⟨bank,hbank,he⟩ := exists_parallelFrames (out := fun _ : Fin q => Slots (width l)) lane
  let pair := parallelFrame (bank.select (fun j : ProductSlots q l => ⟨j.1,j.2⟩))
    (Frame.initial fun j : ProductSlots q l => (.inr (false,j) : CableIn q l))
  refine ⟨(equalWords q l).subst pair,?_,?_⟩
  · have hsrc (i : Fin q) : (src i).size ≤ 180*(l+1) := by
      have h := Frame.step_size_le (Frame.initial (id : CableIn q l → _))
        (Sum.elim (fun j : Slots (width l) => Expr.input (.inr (true,i,j)))
          (fun j => Expr.const (deckWires l (step i) j))) 1 (by rintro (j|j) <;> rfl)
      apply h.trans
      simp [Slots,OAI.Computability.BorderVNP.Cover.AddressCircuit.width]
      ring_nf
      rfl
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      show (lane i).size ≤ 180*(l+1)+M*(l+1)^m by rw [show lane i = _ from rfl,Frame.subst_size]; exact Nat.add_le_add (hsrc i) hs)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
    have hout := equalWords_size q l
    simp only [Frame.subst_size,pair,parallelFrame_size,Frame.select_size,Frame.initial_size,add_zero]
    apply le_trans (b := B.eval (l+1)) _ (hc (l+1) (by omega))
    simp only [B,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,TimeBound.eval_numeral,
      TimeBound.eval_pow,TimeBound.eval_variable]
    omega
  · intro ch x y
    let z := cableInput ch x y
    have hr (i : Fin q) : (src i).eval z = Sum.elim (deckWires l (x i)) (deckWires l (step i)) := by
      funext j
      cases j <;> simp [src,z,cableInput,Expr.eval,productWires]
    have hp : pair.eval z = Sum.elim (productWires l (x*step)) (productWires l y) := by
      funext j
      cases j with
      | inl j =>
        simp only [pair,parallelFrame_eval_inl,Frame.select_eval,he,lane,Frame.subst_eval,hr,hmul,Sum.elim_inl]
        rfl
      | inr j => simp [pair,z,cableInput,Frame.initial_eval]
    change ((equalWords q l).subst pair).eval z () = true ↔ _
    rw [Frame.subst_eval,hp,equalWords_eval,eq_comm]

variable {I : Type} [Fintype I] {q : ℕ} (enum : Fin q ≃ I) (L : ℝ)

/-- Exact charge and first-move semantics at canonical deck addresses. -/
structure MoveSemantics (d : ℕ) (f : Frame (CableIn q (d+1)) (Unit ⊕ ↥(allowedMoves I L))) : Prop where
  /-- The old charge survives precisely when the addresses differ. -/
  charge : ∀ b (x y : I → Deck (d+1)),
    f.eval (cableInput b (x ∘ enum) (y ∘ enum)) (.inl ()) = (b && decide (x ≠ y))
  /-- The move index is one-hot at the first alignment. -/
  first : ∀ b (x y : I → Deck (d+1)) t, f.eval (cableInput b (x ∘ enum) (y ∘ enum)) (.inr t) = true ↔
    y = x * reduceMove d t.val ∧ ∀ j ∈ SiteRoutes.alignedIndices L d x y, Fintype.equivFin _ t ≤ j

set_option maxHeartbeats 1000000 in
/-- Scan the fixed move list once, including the identity used by the charge mask. -/
theorem move_frames : ∃ C k : ℕ, ∀ d, ∃ f, MoveSemantics enum L d f ∧ f.size ≤ C*(d+2)^k := by
  obtain ⟨M,m,hM⟩ := aligned_frames q
  let Move := ↥(allowedMoves I L)
  let n := Fintype.card Move
  let B : TimeBound := 1 + .const (n+1)*(.const M*TimeBound.variable^m) + .const ((n+1)*(3*n+4))
  obtain ⟨C,k,_,_,hc⟩ := B.growth
  refine ⟨C,k,?_⟩
  intro d
  let disp : Option Move → I → gamma 1 := Option.elim' 1 Subtype.val
  choose test ht he using fun s => hM (d+1) (reduceMove d (disp s) ∘ enum)
  obtain ⟨bank,hbank,hb⟩ := exists_parallelFrames (out := fun _ : Option Move => Unit) test
  let finish : Unit ⊕ Move → Expr (CableIn q (d+1) ⊕ (Σ _ : Option Move, Unit)) := Sum.elim
    (fun _ => .and (.input (.inl (.inl ()))) (.not (.input (.inr ⟨none,()⟩))))
    (fun t => .and (.input (.inr ⟨some t,()⟩))
      (every fun j : Fin n => if j < Fintype.equivFin Move t
        then .not (.input (.inr ⟨some ((Fintype.equivFin Move).symm j),()⟩)) else .const true))
  let f := bank.withInput.step finish
  have hit (b) (x y : I → Deck (d+1)) (s : Option Move) :
      bank.withInput.eval (cableInput b (x ∘ enum) (y ∘ enum)) (.inr ⟨s,()⟩) = true ↔
        y = x * reduceMove d (disp s) := by
    rw [Frame.withInput_eval_inr,hb,he]
    constructor
    · intro h; funext i; simpa [Function.comp_def] using congrFun h (enum.symm i)
    · intro h; subst y; rfl
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro b x y
    apply Bool.eq_iff_iff.mpr
    simp only [f,Frame.step_eval,finish,Sum.elim_inl,Expr.eval,Bool.and_eq_true,Frame.withInput_eval_inl,
      Bool.not_eq_true',Bool.eq_false_iff,decide_eq_true_eq]
    change (b = true ∧ ¬ bank.withInput.eval (cableInput b (x ∘ enum) (y ∘ enum)) (.inr ⟨none,()⟩) = true) ↔ _
    rw [hit]
    have h : reduceMove d (disp none) = 1 := funext fun _ => rfl
    rw [h,mul_one]; exact and_congr_right fun _ => ne_comm
  · intro b x y t
    simp only [f,Frame.step_eval,finish,Sum.elim_inr,Expr.eval,Bool.and_eq_true,every_eval,hit]
    apply and_congr_right
    intro _
    constructor
    · intro h j hj
      apply le_of_not_gt
      intro hlt
      have hl : j < Fintype.equivFin Move t := hlt
      have hno := h j
      rw [ite_eq_left hl] at hno
      change (! bank.withInput.eval (cableInput b (x ∘ enum) (y ∘ enum))
        (.inr ⟨some ((Fintype.equivFin Move).symm j),()⟩)) = true at hno
      have hy := (hit b x y (some ((Fintype.equivFin Move).symm j))).mpr (Finset.mem_filter.mp hj).2
      rw [hy] at hno; contradiction
    · intro h j
      by_cases hj : j < Fintype.equivFin Move t
      · rw [ite_eq_left hj]
        change (! bank.withInput.eval (cableInput b (x ∘ enum) (y ∘ enum))
          (.inr ⟨some ((Fintype.equivFin Move).symm j),()⟩)) = true
        rw [Bool.not_eq_true',Bool.eq_false_iff]
        intro heq
        let t' : Move := (Fintype.equivFin Move).symm j
        have hs : y = x * reduceMove d t'.val := (hit b x y (some t')).mp heq
        have hm : j ∈ SiteRoutes.alignedIndices L d x y := Finset.mem_filter.mpr ⟨Finset.mem_univ j,hs⟩
        exact hj.not_ge (h j hm)
      · simp [hj,Expr.eval]
  · have hn : Fintype.card (Unit ⊕ Move) = n+1 := by simp [n,Nat.add_comm]
    have hbnd := Frame.step_size_le bank.withInput finish (3*n+4) (by
      rintro (u|t)
      · change 4 ≤ _; omega
      · change 1 + _ + 1 ≤ _
        have h := every_size (fun j : Fin n => if j < Fintype.equivFin Move t
          then Expr.not (Expr.input (Sum.inr (⟨some ((Fintype.equivFin Move).symm j),()⟩ : Σ _ : Option Move,Unit)))
          else (Expr.const true : Expr (CableIn q (d+1) ⊕ (Σ _ : Option Move,Unit)))) 2
          (fun j => by split <;> simp [Expr.size])
        omega)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_option,nsmul_eq_mul] at hsum
    rw [Frame.withInput_size,hn] at hbnd
    have h := hc (d+2) (by omega)
    simp only [B,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,TimeBound.eval_numeral,
      TimeBound.eval_pow,TimeBound.eval_variable] at h
    change (bank.withInput.step finish).size ≤ _
    apply hbnd.trans
    have hs' : bank.size ≤ 1+(n+1)*(M*(d+2)^m) := hbank.trans (Nat.add_le_add_left hsum 1)
    omega

end PackedHistoryCircuit.Terminal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalSiteFrame

/-!
# Computing a moved terminal site's tile from its stored row

The input is a relative catalog index and the product deck coordinates. Deep
levels use modular quaternion arithmetic. The finitely many shallow levels
use finite residue tables with the same geometric semantics.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Shortening Shortening.Catalog Shortening.PublicRelative Epoch
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

variable {I : Type} [Fintype I] {q a : ℕ} (enum : Fin q ≃ I) (S : Finset (HyperbolicHost I))

/-- Stored relative catalog tag and tile coordinates at a lifted site. -/
noncomputable def liftRow (l : ℕ) (x : HyperbolicHost I) (hx : normalize x ∈ S) :
    ↥S ⊕ ProductSlots q l → Bool :=
  Sum.elim (fun t => decide (t=(⟨normalize x,hx⟩ : ↥S))) (tileWord enum l x)

/-- Geometric interpretation of the modular output on all attained rows. -/
def MovesSite {g : I → Cover.Frame.SL} (l : ℕ)
    (f : Frame (↥S ⊕ ProductSlots q (l+2*a)) (ProductSlots q l)) : Prop :=
  ∀ x (hx : normalize x ∈ S), f.eval (liftRow enum S (l+2*a) x hx) =
    tileWord enum l (motion (Equiv.refl I) g x)

private theorem deep_frames {g : I → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d → ∃ f, MovesSite (a := a) enum S (g := g) (d+2*a) f ∧
      f.size ≤ C*(d+1)^k := by
  let rel (t : ↥S) (i : Fin q) := (t.val (enum i)).toSL2R
  obtain ⟨C,k,h⟩ := geometricPackRow_frames (T := ↥S) (I := Empty) (fun i : Fin q => hg (enum i))
  refine ⟨C+90*q*(6*a+2)+S.card, max 1 k,?_⟩
  intro d hd
  let l := d+2*a
  let X := ↥S ⊕ ProductSlots q (l+2*a)
  obtain ⟨f,hsize,he⟩ := h d hd (Equiv.refl _) rel (fun _ _ j => j.elim)
  let pins : ↥S ⊕ (ProductSlots q l ⊕ ProductSlots q (l+2*a)) → Expr X := Sum.elim
    (fun t => .input (.inl t)) (Sum.elim (fun s => .const (productWires l (fun _ : Fin q => 1) s))
      (fun s => .input (.inr s)))
  let read := (Frame.initial id).step pins
  refine ⟨(f.select Sum.inl).subst read,?_,?_⟩
  · intro x hx
    let t : ↥S := ⟨normalize x,hx⟩
    let one (i : Fin q) : gamma 1 := 1
    let old i := carry x (enum i)
    have hr : read.eval (liftRow enum S _ x hx) =
        rowInput t (fun i => (one i : Deck l)) (fun i => (old i : Deck (l+2*a))) := by
      funext j
      rcases j with u | s | s <;> simp [read,pins,liftRow,rowInput,Expr.eval,one,old,t,tileWord]
    funext j
    rw [Frame.subst_eval,hr,Frame.select_eval,he t one old]
    change deckWires l (Cover.Frame.frameCarry (gammaSL 1 1 * (g (enum j.1) *
      (gammaSL 1 (carry x (enum j.1)) * (normalize x (enum j.1)).toSL2R))) : Deck l) j.2 = _
    rw [map_one,one_mul]
    unfold Cover.Frame.frameCarry
    rw [mul_smul,mul_smul,UpperHalfPlane.toSL2R_smul_I,carry_smul_normalize]
    rfl
  · have hr := Frame.step_size_le (Frame.initial (id : X → X)) pins 1 (by
        rintro (t | s | s) <;> rfl)
    have hout : read.size ≤ S.card + 90*q*(l+1)+90*q*(l+2*a+1) := by
      simpa [read,ProductSlots,StackFrame.Slots,OAI.Computability.BorderVNP.Cover.AddressCircuit.width,Nat.mul_add,Nat.add_mul,Nat.mul_comm,Nat.mul_left_comm,
        Nat.mul_assoc,Nat.add_assoc] using hr
    have hu : (d+1)^k ≤ (d+1)^max 1 k := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hlin : d+1 ≤ (d+1)^max 1 k := (pow_one (d+1)).symm.le.trans
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    rw [Frame.subst_size,Frame.select_size]
    -- Wiring the fixed unit shift uses one gate per field.
    have h1 : S.card ≤ S.card*(d+1)^max 1 k := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    have hl : (l+1)+(l+2*a+1) ≤ (6*a+2)*(d+1)^max 1 k :=
      (show (l+1)+(l+2*a+1) ≤ (6*a+2)*(d+1) by dsimp [l]; nlinarith).trans
        (Nat.mul_le_mul_left _ hlin)
    have h₂ := Nat.mul_le_mul_left (90*q) hl
    have h₃ := Nat.mul_le_mul_left C hu
    rw [Nat.mul_add] at h₂
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
    omega

/-- The quotient point represented by a tile and a relative position. -/
private noncomputable def pointFromTile (l : ℕ) (z : UpperHalfPlane) : Deck l → Surface l :=
  Quotient.lift (fun b : gamma 1 => projectPoint l (gammaSL 1 b • z)) (by
    intro a b h
    have h' := QuotientGroup.leftRel_apply.mp h
    have hc : b.val * a.val⁻¹ ∈ gamma l := (gammaNormal _).mem_comm h'
    let c : gamma l := ⟨_,hc⟩
    apply Quotient.sound
    refine ⟨c,?_⟩
    change gammaSL 1 (b*a⁻¹) • (gammaSL 1 a • z) = _
    simp [mul_smul])

private theorem small_frame {g : I → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) (d : ℕ) :
    ∃ f, MovesSite (a := a) enum S (g := g) (d+2) f := by
  let l := d+2
  let z := l+2*a
  let A := ↥S × (Fin q → Deck z)
  let enc (v : A) : ↥S ⊕ ProductSlots q z → Bool :=
    Sum.elim (fun t => decide (t=v.1)) (productWires z v.2)
  let point (v : A) : SurfaceHost I z :=
    WithLp.toLp 2 fun i => pointFromTile z (v.1.val i) (v.2 (enum.symm i))
  let table (v : A) := productWires l fun i => productAddress (d+1)
    (productMotion l (Equiv.refl _) hg (point v)) (enum i)
  have inj : Function.Injective enc := by
    intro x y eqn
    apply Prod.ext
    · have hh := congrFun eqn (.inl x.1)
      simpa [enc] using hh
    · funext i
      apply deckWires_injective z
      exact funext fun j => congrFun eqn (.inr (i,j))
  obtain ⟨f,_,hf⟩ := lookupFrame enc inj table
  refine ⟨f,?_⟩
  intro x hx
  let key : A := (⟨normalize x,hx⟩,fun i => (carry x (enum i) : Deck z))
  have hp : point key = productProjection z x := by
    ext1 i
    change pointFromTile z (normalize x i) (carry x (enum (enum.symm i)) : Deck z) = _
    rw [Equiv.apply_symm_apply]
    change projectPoint z (gammaSL 1 (carry x i) • normalize x i) = _
    rw [carry_smul_normalize]; rfl
  have he : liftRow enum S z x hx = enc key := rfl
  rw [he,hf]
  change productWires l (fun i => productAddress (d+1) (productMotion l (Equiv.refl _) hg (point key)) (enum i)) = _
  rw [hp]; rfl

/-- For every output level at least two the actual rounded site address is
read by a polynomial-size shared circuit. The constants depend only on the
fixed motion and catalog. -/
theorem site_frames {g : I → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) :
    ∃ C k : ℕ, ∀ d, ∃ f, MovesSite (a := a) enum S (g := g) (d+2) f ∧ f.size ≤ C*(d+3)^k := by
  obtain ⟨C,k,hdeep⟩ := deep_frames enum S hg
  choose f hf using fun i : Fin (2*a) => small_frame enum S hg i.val
  let M := Finset.univ.sup (fun i => (f i).size)
  refine ⟨C+M,k,?_⟩
  intro d
  by_cases hd : d+1 < 2*a
  · let i : Fin (2*a) := ⟨d,by omega⟩
    refine ⟨f i,hf i,(Finset.le_sup (f := fun i => (f i).size) (Finset.mem_univ i)).trans ?_⟩
    exact (Nat.le_add_left M C).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 2*a ≤ d+1 by omega)
    have hz : d+2 = (u+1)+2*a := by omega
    obtain ⟨y,hy,hs⟩ := hdeep (u+1) (by omega)
    rw [hz]
    refine ⟨y,hy,hs.trans ?_⟩
    exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_left (by omega) _)

end PackedHistoryCircuit.Terminal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridWitnessBudget

/-! # Public capacities for the fixed private verifier in every actual seed-grid cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

/-- Uniform capacity for old and inserted fine sites, in terms of the public
deck and batch parameters alone. -/
noncomputable def seedSiteCapacity (n r q depth : ℕ) :=
  siteCapacity (Fintype.card (Fin q → Deck (depth+2))) (r*n) (batchVolume n r) (q*(1+3*depth^3))

namespace WiredWitness

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance witnessBudgetDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

/-- All old verifier vertices and all equality hops stored in the named cell fit
in the published one-copy factor capacity. -/
theorem seed_sites_le (c : Fin q → Deck (depth+2)) :
    Fintype.card {v : ((wiredFine G d D W.trees).subdivide (wireRoutes position W.route)).Site //
      cell position W.route v = c} ≤ seedSiteCapacity n r q depth :=
  routed_capacity (wiredFine G d D W.trees) finProdFinEquiv (wiredLayout G d W.trees).distinct_input_leaves
    order (r*n) _ position W.route ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans W.volume)) c

/-- The actual guessed and supplied per-copy bit lanes of the sparse box fit in
three times the same public capacity, independent of private route choices. -/
theorem seed_stride_le (c : Fin q → Deck (depth+2)) :
    GridBoxes.stride ((wiredFine G d D W.trees).subdivide (wireRoutes position W.route)) (cell position W.route) c ≤
      3*seedSiteCapacity n r q depth :=
  routed_stride (wiredFine G d D W.trees) finProdFinEquiv (wiredLayout G d W.trees).distinct_input_leaves
    order (r*n) _ position W.route (BooleanLayout.trivalent (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d))
    ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans W.volume)) c

include position in
/-- Distinct live weighted positions in a cell occupy distinct true verifier
vertices even if all their public owner names coincide. -/
theorem seed_report_count (c : Fin q → Deck (depth+2)) :
    Fintype.card {j : WeightSites n g r d // finePlace G d D q depth order W.trees
      (BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) j) = c} ≤
      seedSiteCapacity n r q depth := by
  let sites := BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d)
  let f : {j // finePlace G d D q depth order W.trees (sites j) = c} →
      {v : ((wiredFine G d D W.trees).subdivide (wireRoutes position W.route)).Site // cell position W.route v = c} :=
    fun j => ⟨.inl (sites j.val),j.property⟩
  apply (Fintype.card_le_of_injective f ?_).trans (W.seed_sites_le position c)
  intro a b hab
  apply Subtype.ext
  exact sites.injective (Sum.inl.inj (congrArg Subtype.val hab))

end WiredWitness
end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomGridBank

/-! # The private one-copy wiring of the padded bottom box

The private fine-circuit lanes retain their original order inside a fixed
capacity. The canonical public incidence words occupy the next interval.
Stored two-bit tables tie every fine supplied bit to its actual grouped
exterior lane or to its private lane of a public cable. Private zero tables
fix the unused part of the fine storage and all unused public cable lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)

/-- The actual one-copy public host with its grouped exterior intervals. -/
noncomputable abbrev grouped : Network D A width := ((N.cellNetwork cell position).uniformGrid src dst H).packExternal width owner

/-- The actual fine supplied bit and its within-word index. -/
abbrev FineInput := Σ u : Supplied N cell v, Fin (suppliedWidth N cell v u)

/-- Read each fine supplied bit at its true channel lane or external slot. -/
noncomputable def publicLane :
    FineInput N cell v → InputLane (grouped (H := H) (src := src) (dst := dst) N cell position width owner) v
  | ⟨.inl e,k⟩ =>
    .inl ⟨⟨pack.channel e.val,e.property.imp ((pack.src_eq e.val).trans) ((pack.dst_eq e.val).trans)⟩,
      (pack.address ⟨e.val,k⟩).2⟩
  | ⟨.inr p,_⟩ => .inr ⟨⟨(lane p.val).1,(aligned p.val).trans p.property⟩,(lane p.val).2⟩

/-- Translate the compact fine supplied order to the actual public grouped order. -/
noncomputable def publicIndex (k : Fin (suppliedSize N cell v)) :
    Fin (incoming (grouped (H := H) (src := src) (dst := dst) N cell position width owner) v) :=
  sourceOrder (grouped (H := H) (src := src) (dst := dst) N cell position width owner) channelID groupID v (publicLane N cell position pack width owner lane aligned v
    ((CellSlabs.ordinal (suppliedRow N cell v edgeID portID) (suppliedWidth N cell v)).symm k))

/-- At a named fine input, the relocation reads the actual packed lane. -/
theorem publicIndex_supplied (u : Supplied N cell v) (k : Fin (suppliedWidth N cell v u)) :
    publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
      (suppliedOrdinal N cell v edgeID portID u k) =
    sourceOrder (grouped (H := H) (src := src) (dst := dst) N cell position width owner) channelID groupID v (publicLane N cell position pack width owner lane aligned v ⟨u,k⟩) := by
  simp only [publicIndex,suppliedOrdinal,Equiv.symm_apply_apply]

/-- Private fine-to-public copies are described only once, independently of the
number of copies in this bottom bundle. -/
noncomputable def fineTies (capFine : ℕ) : List Factor :=
  List.ofFn fun k : Fin (suppliedSize N cell v) =>
    compareUse (guessedSize N cell v+k.val)
      (capFine+(publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v k).val)

/-- The private address list realizes exactly the pullback from the public grouped
words to the compact fine input, at the current physical copy's offset. -/
theorem fineTies_pass (capFine off copy : ℕ) (bank : ℕ → Bool) :
    ((fineTies N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine).all
      (fun f => (f.observe bank off copy).isSome)) = true ↔
      ∀ k : Fin (suppliedSize N cell v), bank (off+(guessedSize N cell v+k.val)) =
        bank (off+(capFine+(publicIndex N cell position pack width owner lane aligned
          edgeID portID channelID groupID v k).val)) := by
  simp only [fineTies,List.all_eq_true,List.forall_mem_ofFn_iff,
    compareUse_observe]
  constructor
  · intro h k
    by_contra! hn
    simpa [hn] using h k
  · intro h k
    simp [h k]

/-- Private one-bit truth factors for the unused fine-storage suffix. -/
def fineZeros (used capFine : ℕ) : List Factor :=
  (List.range (capFine-used)).map (fun k => GridPadding.zeroFactor (used+k))

/-- A padded fine-storage suffix has exactly one allowed bit at every address. -/
theorem fineZeros_pass (used capFine off copy : ℕ) (bank : ℕ → Bool) :
    ((fineZeros used capFine).all (fun f => (f.observe bank off copy).isSome)) = true ↔
      ∀ k < capFine-used, bank (off+(used+k)) = false := by
  simp only [fineZeros,List.all_eq_true,List.forall_mem_map,List.mem_range,
    GridPadding.observe_zero]
  constructor
  · intro h k hk
    cases he : bank (off+(used+k)) <;> simp_all
  · intro h k hk
    simp [h k hk]

/-- Local cable padding reads the same full grid word as the public repeat ties. -/
noncomputable def channelAddress (capFine : ℕ)
    (z : GridPadding.LocalLane (N := N.cellNetwork cell position) (H := H) (src := src) (dst := dst) v) : ℕ :=
  capFine + (sourceOrder (grouped (H := H) (src := src) (dst := dst) N cell position width owner)
    channelID groupID v (.inl ⟨z.1,z.2⟩)).val

/-- The actual additional private rows: fine-to-public ties, storage zeroes and
unused channel bits. None of these checks receives a weighted source index. -/
noncomputable def wiring (capFine : ℕ) : List Factor :=
  fineTies N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine ++
    fineZeros (GridBoxes.stride N cell v) capFine ++
    GridPadding.factors pack v (channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v capFine)

/-- Staging addresses assigned to weighted sources are independent of all private
copy and zero rows added to realize the physical padded grid. -/
theorem wiring_tags (capFine : ℕ) :
    (wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine).filterMap
      factorTag = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro f hf
  simp only [wiring,List.mem_append,fineTies,List.mem_ofFn,fineZeros,List.mem_map,GridPadding.factors] at hf
  rcases hf with ((⟨k,rfl⟩ | ⟨k,_,rfl⟩) | ⟨k,_,rfl⟩) <;> rfl

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridPaddingBudget

/-! # Static charge and sparse packet fields for private neighbor padding -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPadding

open Crossing CellSparse Finset
open scoped Classical
variable {D H : ℕ} {P Q : Type} {bits : P → ℕ} [Fintype Q] {N : Network D P bits}
variable {src dst : Q → N.Site} (packing : N.ChannelPacking src dst H) (v : N.Site)
variable (addr : LocalLane (H := H) (src := src) (dst := dst) v → ℕ)

/-- Padding uses a single one-bit truth table. Its scalar packet and static comparison
matrix both have length six. -/
theorem zeroFactor_size (i : ℕ) : (Packet.factor (zeroFactor i)).length = 6 ∧
    (zeroFactor i).staticMass = 6 := ⟨rfl,rfl⟩

/-- The only nonconstant raw field of a zero factor is its actual relative lane address. -/
theorem zeroFactor_fields {U i : ℕ} (h2 : 2 ≤ U) (hi : i ≤ U) :
    Packet.FactorFields (zeroFactor i) U := by
  simp [Packet.FactorFields,zeroFactor,Factor.FieldBound,Factor.TableBound,hi,h2]
  omega

/-- Every stored padding factor meets the bound when its privately stored lane address
does. This statement concerns the actual appended factor list. -/
theorem factors_fields {U : ℕ} (h2 : 2 ≤ U) (ha : ∀ l, addr l ≤ U) :
    ∀ f ∈ factors packing v addr, Packet.FactorFields f U := by
  rintro f hf
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hf
  exact zeroFactor_fields h2 (ha l)

/-- Summing the actual scalar word lengths and static matrix masses over the stored
padding tests gives six times their number in either metric. -/
theorem factors_cost :
    ((factors packing v addr).map (fun f => (Packet.factor f).length)).sum =
        6*(factors packing v addr).length ∧
      ((factors packing v addr).map Factor.staticMass).sum = 6*(factors packing v addr).length := by
  unfold factors
  generalize (univ.filter (unused packing v)).toList = ls
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,(zeroFactor_size _).1,
      (zeroFactor_size _).2,ih.1,ih.2,Nat.mul_succ]
    omega

/-- An actual Cayley cell sees no more than one outgoing and one incoming bit word
per generator. The private padding list costs at most that many full cable widths. -/
theorem cayley_ends {G J : Type} [Group G] [Fintype G] [Fintype J] (step : J → G) (g : G) :
    Fintype.card {q : G × J // q.1 = g ∨ q.1 * step q.2 = g} ≤ 2 * Fintype.card J := by
  simp only [Fintype.card_subtype,card_eq_sum_ones,sum_filter]
  apply le_trans (b := ∑ q : G × J, ((if q.1 = g then 1 else 0)+(if q.1*step q.2 = g then 1 else 0)))
  · apply sum_le_sum
    intro q _
    by_cases h : q.1 = g <;> by_cases h' : q.1*step q.2 = g <;> simp [h,h']
  rw [sum_add_distrib,Fintype.sum_prod_type_right,Fintype.sum_prod_type_right]
  have ht (j : J) : (∑ x : G, if x*step j = g then 1 else 0) = 1 := by
    calc
      _ = ∑ x : G, if x = g then 1 else 0 :=
        Equiv.sum_comp (Equiv.mulRight (step j)) (fun x => if x = g then 1 else 0)
      _ = _ := by simp
  simp [ht, two_mul]

end Packing.GridPadding

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedVirtualBank

/-! # Virtual singleton banks at newly inserted profile sites

An origin or a terminal has no self-loop, so its entire internal-guess block
is empty. Its unique site's work bits begin at zero, followed by the supplied
incidence words. These addresses and lookup semantics implement the finite
intrinsic site bank used by subsequent rounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited BankSite CellAddresses CellSparse
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (v : N.Site) (aux : N.Site → ℕ) {ns ne np : ℕ} (siteID : N.Site ↪ Fin ns)
variable (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)

omit [Fintype P] in
/-- The one site's staging block in its own virtual cell has precisely its own work length. -/
theorem singleton_size : siteSize N id v aux = aux v := by
  let : Unique {u : N.Site // id u = v} := ⟨⟨⟨v,rfl⟩⟩,fun z => Subtype.ext z.property⟩
  exact Fintype.sum_unique (fun z : {u : N.Site // id u = v} => aux z.val)

omit [Fintype P] in
/-- In a virtual cell with no internal wire bits the site's work starts at zero. -/
theorem singleton_start (empty : guessedSize N id v = 0) :
    siteBase N id v siteID aux ⟨v,rfl⟩ = 0 := by
  rw [siteBase,empty,zero_add,CellSlabs.start]
  apply Finset.sum_eq_zero
  intro z _
  obtain rfl : z = ⟨v,rfl⟩ := Subtype.ext z.property
  simp

/-- Any incident cable's physical port follows the site's work block at its
stable incidence address, including the case that the cable width vanishes. -/
theorem singleton_wire (noLoop : ∀ z : Incident N v, N.src z.val ≠ N.dst z.val) (z : Incident N v) :
    wireBase N id v edgeID portID aux ⟨v,rfl⟩ z = aux v+wireStart N edgeID portID v z := by
  simp only [wireStart,wireBase,id_eq,noLoop z,dite_false,externalBase,singleton_size,add_zero]
  omega

variable {m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (a : S)

/-- A physical origin or terminal, excluding the paid one-copy sites. -/
def profileNode : Unit ⊕ (Fin D × Bool) → TemplateSite e
  | .inl u => .inl u
  | .inr t => .inr (.inl t)

omit [Fintype P] in
/-- Every wire incident to a new profile origin or terminal joins two distinct
sites, including selected hooks attached to an old self-loop. -/
theorem profile_noLoop (r : Unit ⊕ (Fin D × Bool)) :
    let v := seedSite e p bin perm positive first q a (profileNode e r)
    ∀ z : Incident (G e p bin perm positive first q) v,
      (G e p bin perm positive first q).src z.val ≠ (G e p bin perm positive first q).dst z.val := by
  intro v z h
  have hs := z.property.elim id (h.trans ·)
  obtain ⟨z,hz⟩ := z
  rcases z with z | z | ⟨s,z⟩
  · cases h
  · dsimp only [v,seedSite] at hs
    cases hs
  · have hf := bank_fields e p bin perm positive first q s z
    change (G e p bin perm positive first q).src (.inr (.inr ⟨s,z⟩)) = _ at hs h
    rw [hf.1,hf.2.1] at h
    rw [hf.1] at hs
    rcases z with t | ⟨u,t⟩ | ⟨u,c⟩
    · cases h
    · cases h
    · rcases r with ⟨⟩ | t <;> dsimp only [v,seedSite,profileNode,templateSrc] at hs <;> cases hs

omit [Fintype P] in
/-- The virtual internal block at a profile site is empty. -/
theorem profile_empty (r : Unit ⊕ (Fin D × Bool)) :
    let v := seedSite e p bin perm positive first q a (profileNode e r)
    guessedSize (G e p bin perm positive first q) id v = 0 := by
  intro v
  apply Finset.sum_eq_zero
  intro z _
  exact False.elim (profile_noLoop e p bin perm positive first q a r ⟨z.val,.inl z.property.1⟩
    (z.property.1.trans z.property.2.symm))

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedLayerCircuit

/-! # Public source fields of every inherited equality row

Two static successor hook candidates and the retained candidate are available
at known slots. The live hook flag chooses which address to read. The old
source and destination pointer comparison suppresses the second row of a loop.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows CellAddressCircuit
open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0056 (eqWord eqWord_eval eqWord_size)
open scoped Classical

/-- Six numeric operands needed by an inherited equality command. -/
inductive Arg where | work | extent | oldBase | clip | newBase | width
  deriving DecidableEq

instance : Fintype Arg := ⟨{.work,.extent,.oldBase,.clip,.newBase,.width},by intro x; cases x <;> simp⟩

/-- A public row carries its enable bit, the owning site pointer, and six scalar operands. -/
abbrev Column (d w : ℕ) := Unit ⊕ (Fin d ⊕ (Arg × Fin w))

variable {D m old np seeds d w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Pointers to the actual preceding and successor sparse circuit fields. -/
structure Fields (σ : Type*) where
  /-- Presence of an old cable row, including live cables of width zero. -/
  occupied : Fin old → σ
  /-- Static occupancy of the exterior argument directory. -/
  portUsed : Fin np → Bool
  /-- Presence of each sewn successor row. -/
  successor : Fin (edgeCapacity e old seeds) → σ
  /-- Old source, destination and attachment names. -/
  pointer : End old np → Fin d → σ
  /-- Old canonical incidence starts, from the singleton-cell view pass. -/
  oldView : End old np → Fin w → σ
  /-- New canonical incidence starts, from the successor view pass. -/
  newView : End (edgeCapacity e old seeds) np → Fin w → σ
  /-- Actual clipped old starts and spans from the band cutting circuit. -/
  cut : Fin old × Band D → CutCircuit.Result → Fin w → σ
  /-- Current exterior word widths, unchanged by the cut pass. -/
  portWidth : Fin np → Fin w → σ
  /-- Lookup of the owning site's old private work prefix. -/
  work : End old np → Fin w → σ
  /-- Lookup of the owning site's full old extent (work plus old incoming). -/
  extent : End old np → Fin w → σ

/-- Select source or destination of an old endpoint row. -/
def edgeEnd {M n : ℕ} (r : Fin M) (side : Bool) : End M n :=
  .inl (if side then .inl r else .inr r)

/-- The endpoint supplying a public row's pointer and old local address. -/
def endpoint : Row old D np → End old np
  | .inl ((r,_),side) => edgeEnd r side
  | .inr p => .inr p

variable {σ : Type*} [Fintype σ] (F : Fields (old := old) (np := np) (seeds := seeds) (d := d) (w := w) e σ)

private def chosen (r : Fin old) (b : Band D) : Expr σ :=
  .input (F.successor (bandCandidate e seeds 0 r b))

private def distinctEnds (r : Fin old) : Expr σ :=
  .not (eqWord (fun j => .input (F.pointer (.inl (.inl r)) j)) (fun j => .input (F.pointer (.inl (.inr r)) j)))

private def enabled : Row old D np → Expr σ
  | .inr p => .const (F.portUsed p)
  | .inl ((r,_),true) => .input (F.occupied r)
  | .inl ((r,_),false) => .and (.input (F.occupied r)) (distinctEnds e F r)

private def next (r : Fin old) (b : Band D) (side : Bool) (j : Fin w) : Expr σ :=
  mux (chosen e F r b) (.input (F.newView (edgeEnd (bandCandidate e seeds (if side then 0 else 1) r b) true) j))
    (.input (F.newView (edgeEnd (bandCandidate e seeds 2 r b) side) j))

private def operand (row : Row old D np) (j : Fin w) : Arg → Expr σ
  | .work => .input (F.work (endpoint row) j)
  | .extent => .input (F.extent (endpoint row) j)
  | .oldBase => .input (F.oldView (endpoint row) j)
  | .clip => row.elim (fun u => .input (F.cut u.1 .start j)) (fun _ => .const false)
  | .newBase => row.elim (fun u => next e F u.1.1 u.1.2 u.2 j) (fun p => .input (F.newView (.inr p) j))
  | .width => row.elim (fun u => .input (F.cut u.1 .span j)) (fun p => .input (F.portWidth p j))

private def expression : Row old D np × Column d w → Expr σ
  | (r,.inl ()) => enabled e F r
  | (r,.inr (.inl j)) => .input (F.pointer (endpoint r) j)
  | (r,.inr (.inr (a,j))) => operand e F r j a

/-- A single fixed sparse pass supplying the fields of every possible old endpoint/port tie. -/
noncomputable def source : Frame σ (Row old D np × Column d w) := (Frame.initial id).step (expression e F)

/-- Gate bound of the source/retained mux pass, allowing arbitrary endpoint and width word sizes. -/
theorem source_size : (source e F).size ≤ Fintype.card (Row old D np) * (1+d+6*w)*(30*d+16) := by
  have he (r : Fin old) : (distinctEnds e F r).size ≤ 30*d+4 := by
    have h := eqWord_size (fun j => (StatementCircuit.Expr.input (F.pointer (.inl (.inl r)) j)))
      (fun j => (StatementCircuit.Expr.input (F.pointer (.inl (.inr r)) j))) (fun _ => le_rfl) (fun _ => le_rfl)
    simp only [distinctEnds,StatementCircuit.Expr.size]
    omega
  have bound (i : Row old D np × Column d w) : (expression e F i).size ≤ 30*d+16 := by
    rcases i with ⟨row,col⟩
    rcases row with ⟨⟨r,b⟩,side⟩ | p
    all_goals rcases col with u | j | ⟨a,j⟩
    all_goals try cases u
    all_goals first | cases side <;> cases a | cases side | cases a | skip
    all_goals simp only [expression,enabled,operand,Sum.elim_inl,Sum.elim_inr,next,
      mux,chosen,StatementCircuit.Expr.size]
    all_goals first | omega | exact (by have := he r; omega)
  have h := Frame.step_size_le (Frame.initial (id : σ → σ)) (expression e F) (30*d+16) bound
  have hA : Fintype.card Arg = 6 := by decide
  simpa [source,Fintype.card_prod,Fintype.card_sum,hA,Nat.add_assoc] using h

/-- The source flag reads old row presence and suppresses precisely the duplicated destination of a loop. -/
theorem source_live (x : σ → Bool) (r : Fin old) (b : Band D) (side : Bool) :
    (source e F).eval x (.inl ((r,b),side),.inl ()) = true ↔ x (F.occupied r) = true ∧
    (side = true ∨ value (x ∘ F.pointer (.inl (.inl r))) ≠ value (x ∘ F.pointer (.inl (.inr r)))) := by
  cases side
  · simp only [source,Frame.step_eval,expression,enabled,distinctEnds,StatementCircuit.Expr.eval,
      Bool.and_eq_true,Bool.not_eq_true',Bool.false_eq_true,false_or]
    have h := eqWord_eval (fun j => StatementCircuit.Expr.input (F.pointer (.inl (.inl r)) j))
      (fun j => StatementCircuit.Expr.input (F.pointer (.inl (.inr r)) j)) ((Frame.initial id).eval x)
    simp only [wordValue,StatementCircuit.Expr.eval,Frame.initial_eval,id_eq] at *
    rw [Bool.eq_false_iff]
    exact and_congr_right' (not_congr h)
  · simp [source,expression,enabled,StatementCircuit.Expr.eval]

/-- Exterior row presence comes directly from the fixed argument layout. -/
theorem source_port_live (x : σ → Bool) (p : Fin np) :
    (source e F).eval x (.inr p,.inl ()) = F.portUsed p := by
  simp [source,expression,enabled,StatementCircuit.Expr.eval]

/-- The stored owner is the actual pointer of this endpoint or argument. -/
theorem source_owner (x : σ → Bool) (r : Row old D np) (j : Fin d) :
    (source e F).eval x (r,.inr (.inl j)) = x (F.pointer (endpoint r) j) := by
  simp [source,expression,StatementCircuit.Expr.eval]

/-- Values selected from the previously computed old and new physical directory columns. -/
def argValue (x : σ → Bool) (row : Row old D np) : Arg → ℕ
  | .work => value (x ∘ F.work (endpoint row))
  | .extent => value (x ∘ F.extent (endpoint row))
  | .oldBase => value (x ∘ F.oldView (endpoint row))
  | .clip => row.elim (fun u => value (x ∘ F.cut u.1 .start)) (fun _ => 0)
  | .newBase => row.elim (fun u =>
      if x (F.successor (bandCandidate e seeds 0 u.1.1 u.1.2)) then
        value (x ∘ F.newView (edgeEnd (bandCandidate e seeds (if u.2 then 0 else 1) u.1.1 u.1.2) true))
      else value (x ∘ F.newView (edgeEnd (bandCandidate e seeds 2 u.1.1 u.1.2) u.2)))
    (fun p => value (x ∘ F.newView (.inr p)))
  | .width => row.elim (fun u => value (x ∘ F.cut u.1 .span)) (fun p => value (x ∘ F.portWidth p))

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0098 (zero_value)

/-- Each returned field has its prescribed scalar value on every actual assignment. -/
theorem source_value (x : σ → Bool) (row : Row old D np) (a : Arg) :
    value (fun j => (source e F).eval x (row,.inr (.inr (a,j)))) = argValue e F x row a := by
  cases row with
  | inl u =>
    cases hx : x (F.successor (bandCandidate e seeds 0 u.1.1 u.1.2)) <;> cases a <;>
      simp [source,expression,operand,argValue,chosen,next,mux_eval,StatementCircuit.Expr.eval,hx,Function.comp_def]
  | inr p => cases a <;>
      simp [source,expression,operand,argValue,StatementCircuit.Expr.eval,Function.comp_def,zero_value]

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedFlatOrder

/-! # Private incidence order on a flattened pack's free ports

The final public port has a flat copy number and its original slot. Transport
the public port row through that bijection. Its numerical ID, width and local
address then coincide with those used by the last shortening epoch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Flat

open Crossing Shortening Adaptive CellAddresses
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0268 (start_equiv)
open scoped Classical

variable {k D M np : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} (b : ℕ)
    (p : Pack D (Port k P b) (width bits k b) R) (rows : p.layout.Edge ↪ Fin M)
    (portID : Port k P b ↪ Fin np) (v : p.layout.Site)

/-- The stable exterior port IDs expressed on flat leaf and port indices. -/
def portRows (ids : Port k P b ↪ Fin np) : Fin (k^b) × P ↪ Fin np :=
  (portEquiv k P b).symm.toEmbedding.trans ids

private abbrev L := (flattenPack b p).layout

/-- Exactly the original attached words with their flat free-port labels. -/
def attached : Attached p.layout v ≃ Attached (L b p) v :=
  (portEquiv k P b).subtypeEquiv (fun u => by
    change p.layout.attach u = v ↔ p.layout.attach ((portEquiv k P b).symm (portEquiv k P b u)) = v
    rw [Equiv.symm_apply_apply])

private def supplied : Supplied p.layout id v ≃ Supplied (L b p) id v :=
  Equiv.sumCongr (Equiv.refl _) (attached b p v)

private theorem supply_width (u : Supplied p.layout id v) :
    suppliedWidth (L b p) id v (supplied b p v u) = suppliedWidth p.layout id v u := by
  rcases u with e|x
  · rfl
  · exact (width_portEquiv bits k b x.val).symm

private theorem supply_row (u : Supplied p.layout id v) :
    suppliedRow (L b p) id v rows (portRows b portID) (supplied b p v u) =
    suppliedRow p.layout id v rows portID u := by
  rcases u with e|x
  · rfl
  · have he : portRows b portID (attached b p v x).val = portID x.val :=
      congrArg portID ((portEquiv k P b).symm_apply_apply x.val)
    exact congrArg (fun j => (finSumFinEquiv (Sum.inr j : Fin (M+M) ⊕ Fin np)).val) he

variable [Fintype P] [Fintype (Port k P b)]

/-- Flat port names give the same full local incidence capacity. -/
theorem incoming_eq : incoming (flattenPack b p).layout v = incoming p.layout v := by
  unfold incoming
  congr 1
  unfold suppliedSize
  rw [←(supplied b p v).sum_comp]
  exact Finset.sum_congr rfl (fun x _ => supply_width b p v x)

private theorem supply_start (u : Supplied p.layout id v) :
    CellSlabs.start (suppliedRow (L b p) id v rows (portRows b portID)) (suppliedWidth (L b p) id v) (supplied b p v u) =
    CellSlabs.start (suppliedRow p.layout id v rows portID) (suppliedWidth p.layout id v) u :=
  start_equiv (supplied b p v) _ _ _ _ (supply_row b p rows portID v) (supply_width b p v) u

/-- Cable starts keep their old local ordinals after port flattening. -/
theorem wireStart_eq (z : Incident p.layout v) :
    wireStart (flattenPack b p).layout rows (portRows b portID) v z = wireStart p.layout rows portID v z := by
  unfold wireStart wireBase
  by_cases h : p.layout.src z.val = p.layout.dst z.val
  · rw [dite_eq_left (show id ((L b p).src z.val) = id ((L b p).dst z.val) from h),
      dite_eq_left (show id (p.layout.src z.val) = id (p.layout.dst z.val) from h)]
    rfl
  · rw [dite_eq_right (show id ((L b p).src z.val) ≠ id ((L b p).dst z.val) from h),
      dite_eq_right (show id (p.layout.src z.val) ≠ id (p.layout.dst z.val) from h)]
    exact congrArg (_ + ·) (supply_start b p rows portID v (.inl ⟨⟨z.val,h⟩,z.property⟩))

/-- The start of a port word at its flat copy-and-port label. -/
theorem portStart_eq (u : Attached p.layout v) :
    portStart (flattenPack b p).layout rows (portRows b portID) v (attached b p v u) =
    portStart p.layout rows portID v u :=
  congrArg (_ + ·) (supply_start b p rows portID v (.inr u))

end Packing.Inherited.Flat

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedParallelValue

/-! # Parallel composition of persistent private site programs

Every site in the disjoint union executes its child's original private
program, including the observations of newly born paid entries. Its table
is the actual parallel tensor table, on every external and internal input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening PublicParallel Parallel

variable {copies D M np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Fin copies → Network D P bits)
    (rows : ∀ i, (N i).Edge ↪ Fin M) (portID : P ↪ Fin np) (i : Fin copies) (v : (N i).Site)

private abbrev union := Network.parallel N

private theorem wireOrdinal_eq (z : Incident (N i) v) (k : Fin ((N i).width z.val)) :
    sourceOrder (union N) (parallelName rows) (portRows copies portID) ⟨i,v⟩ (.inl ⟨incident N i v z,k⟩) =
    Fin.cast (incoming_eq N i v).symm (sourceOrder (N i) (rows i) portID v (.inl ⟨z,k⟩)) := by
  apply Fin.ext
  exact (wireOrdinal (union N) _ _ _ (incident N i v z) k).trans
    ((congrArg (· + k.val) (wireStart_eq N rows portID i v z)).trans (wireOrdinal (N i) _ _ _ z k).symm)

private theorem portOrdinal_eq (p : Attached (N i) v) (k : Fin (bits p.val)) :
    sourceOrder (union N) (parallelName rows) (portRows copies portID) ⟨i,v⟩ (.inr ⟨attached N i v p,k⟩) =
    Fin.cast (incoming_eq N i v).symm (sourceOrder (N i) (rows i) portID v (.inr ⟨p,k⟩)) := by
  apply Fin.ext
  exact (portOrdinal (union N) _ _ _ (attached N i v p) k).trans
    ((congrArg (· + k.val) (portStart_eq N rows portID i v p)).trans (portOrdinal (N i) _ _ _ p k).symm)

/-- At a copy-site, the disjoint union's incoming vector reads exactly the original child's rows. -/
theorem parallel_inputWords
    (z : ∀ c : Incident (union N) ⟨i,v⟩, Fin ((union N).width c.val) → Bool)
    (x : ∀ u : Attached (union N) ⟨i,v⟩, Fin (bits u.val.2) → Bool) (k : Fin (incoming (N i) v)) :
    inputWords (union N) (parallelName rows) (portRows copies portID) ⟨i,v⟩ z x (Fin.cast (incoming_eq N i v).symm k) =
      inputWords (N i) (rows i) portID v (fun c => z (incident N i v c)) (fun u => x (attached N i v u)) k := by
  obtain ⟨t,rfl⟩ := (sourceOrder (N i) (rows i) portID v).surjective k
  rcases t with ⟨c,k⟩ | ⟨u,k⟩
  · rw [←wireOrdinal_eq]
    exact (inputWords_wire (union N) _ _ _ z x (incident N i v c) k).trans (inputWords_wire (N i) (rows i) portID v (fun t => z (incident N i v t)) (fun t => x (attached N i v t)) c k).symm
  · rw [←portOrdinal_eq]
    exact (inputWords_port (union N) _ _ _ z x (attached N i v u) k).trans (inputWords_port (N i) (rows i) portID v (fun t => z (incident N i v t)) (fun t => x (attached N i v t)) u k).symm

/-- The child state models its actual table in the parent parallel pack, for arbitrary observation weights. -/
theorem Site.Models.parallelPacks {R : Type*} [AddCommMonoid R] (p : Fin copies → Pack D P bits R)
    (rows : ∀ i, (p i).layout.Edge ↪ Fin M) (portID : P ↪ Fin np) (i : Fin copies) (v : (p i).layout.Site)
    (s : Site) (hsize : s.incoming = Inherited.incoming (p i).layout v) (weight : List (Bool × Option ℕ) → R)
    (models : s.Models (p i).layout (rows i) portID v hsize weight (p i).table) :
    let L := Packing.parallelPacks p
    s.Models L.layout (parallelName rows) (portRows copies portID) ⟨i,v⟩
      (hsize.trans (incoming_eq (fun j => (p j).layout) i v).symm) weight L.table := by
  dsimp only
  intro z x
  have hbits (k : Fin s.incoming) := parallel_inputWords (fun j => (p j).layout) rows portID i v z x (Fin.cast hsize k)
  exact (congrArg (s.value weight) (funext hbits)).trans (models _ _)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end
