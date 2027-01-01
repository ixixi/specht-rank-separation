module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0124
public import OAI.Computability.BorderVNP.PlaneProof.S0107
public import OAI.Computability.BorderVNP.PlaneProof.S0004
public import OAI.Computability.BorderVNP.PlaneProof.S0119
public import OAI.Computability.BorderVNP.PlaneProof.S0125
public import OAI.Computability.BorderVNP.PlaneProof.S0065
public import OAI.Computability.QuantumFactoring.BitEncoding
public import OAI.Computability.BorderVNP.PlaneProof.S0075

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedDeckCandidateScore

/-! # Computing the entire score of each finite candidate before any digit is chosen -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open PackedDeckScore ParseBatchSort VPVNP.VerifierNetwork

variable {B G : Type*} [Fintype B] [Fintype G] {m w : ℕ}

/-- Scalar formula applied to the four computed moments in one bin. -/
def scalar (D n : ℕ) : Bool → Word.Formula (Fin 4)
  | false => .add (.mul (.num (D*n)) (.var 3)) (.mul (.mul (.num (2*D)) (.var 1)) (.var 2))
  | true => .mul (.mul (.num (2*n)) (.var 0)) (.var 2)

/-- Per-bin positive or negative score before reducing to the working width. -/
def charge (D : ℕ) (x : Input B G m w → Bool) (i : Fin m) (neg : Bool) (t : B) : ℕ :=
  (scalar D (Fintype.card G) neg).eval (moment x i t)

private theorem scalar_nodes (D n : ℕ) (neg : Bool) : (scalar D n neg).nodes ≤ 9 := by
  cases neg <;> simp [scalar, Word.Formula.nodes]

/-- Gates per bin and channel, including all moment computations. -/
def scalarCost (G : Type*) [Fintype G] (w C e M z : ℕ) :=
  momentCost G w C e + 9*(M*(w+1)^z+w*(16*w+22)+1)

/-- All scalar charge circuits use the same constants, independent of the group and candidate list. -/
theorem scalarFrames :
    ∃ C e M z : ℕ, ∀ (B : Type*) (G : Type*) [Fintype B] [Fintype G] (m w D : ℕ)
      (i : Fin m) (neg : Bool) (t : B),
      ∃ f : Frame (Input B G m w) (Fin w), f.size ≤ scalarCost G w C e M z ∧
        ∀ x, value (f.eval x) = charge D x i neg t % 2^w := by
  obtain ⟨C,e,hfields⟩ := exists_moments
  obtain ⟨M,z,hmul⟩ := StackFrame.multiplicationFrames
  refine ⟨C,e,M,z,?_⟩
  intro B G instB instG m w D i neg t
  obtain ⟨fields,hf,he⟩ := hfields B G m w i t
  obtain ⟨mul,hs,hm⟩ := hmul w
  let p := scalar D (Fintype.card G) neg
  refine ⟨(p.compile mul).subst fields, ?_, ?_⟩
  · rw [Frame.subst_size]
    apply Nat.add_le_add hf
    apply (p.compile_size mul).trans
    apply Nat.mul_le_mul (scalar_nodes ..)
    omega
  · intro x
    have hw : ((p.compile mul).subst fields).eval x = (p.compile mul).eval (fields.eval x) :=
      funext fun j => Frame.subst_eval _ _ _ _
    rw [hw, p.compile_value _ hm]
    have hfield : (fun l => value (fun j => fields.eval x (l,j))) = fun l => moment x i t l % 2^w :=
      funext (he x)
    rw [hfield, p.eval_mod]
    rfl

/-- Cost of aggregating one signed score channel over all relative bins. -/
def channelCost (B G : Type*) [Fintype B] [Fintype G] (w C e M z : ℕ) :=
  1 + Fintype.card B*scalarCost G w C e M z + queryCost (batchBits B Unit) 0 (sumBits B w)

/-- The accumulated wide channels give the two exact integer numerators. -/
theorem scoreFrames :
    ∃ C e M z : ℕ, ∀ (B : Type*) (G : Type*) [Fintype B] [Fintype G] (m w D : ℕ),
      ∃ f : Frame (Input B G m w) (ScorePin m (sumBits B w)),
        f.size ≤ 1 + m*2*channelCost B G w C e M z ∧
        ∀ x, (∀ i neg t, charge D x i neg t < 2^w) →
          ∀ i neg, channel (f.eval x) i neg =
            if neg then negative (meanNumerator x) (inputCounts x (some i))
            else positive D (inputCounts x none) (inputCounts x (some i)) := by
  obtain ⟨C,e,M,z,h⟩ := scalarFrames
  refine ⟨C,e,M,z,?_⟩
  intro B G instB instG m w D
  choose sf hsize he using h B G m w D
  have per (ij : Fin m × Bool) := Crossing.exists_parallelFrames (out := fun _ : B => Fin w) (sf ij.1 ij.2)
  choose terms ht hb using per
  let out (ij : Fin m × Bool) :=
    (sumFrame B w).subst ((terms ij).select (fun tj : B × Fin w => ⟨tj.1,tj.2⟩))
  obtain ⟨all,ha,hval⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin m × Bool => Fin (sumBits B w)) out
  let names (p : ScorePin m (sumBits B w)) : Σ _ : Fin m × Bool, Fin (sumBits B w) := ⟨(p.1,p.2.1),p.2.2⟩
  refine ⟨all.select names, ?_, ?_⟩
  · have hc (ij : Fin m × Bool) : (out ij).size ≤ channelCost B G w C e M z := by
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hsize ij.1 ij.2 t)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at hh
      simp only [out, Frame.subst_size, Frame.select_size, channelCost]
      exact Nat.add_le_add ((ht ij).trans (Nat.add_le_add_left hh 1)) (sumFrame_size ..)
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun ij _ => hc ij)
    simpa only [Frame.select_size, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_id] using ha.trans (Nat.add_le_add_left hh 1)
  · intro x fits i neg
    let y := ((terms (i,neg)).select (fun tj : B × Fin w => ⟨tj.1,tj.2⟩)).eval x
    have hs : channel ((all.select names).eval x) i neg = value ((sumFrame B w).eval y) := by
      apply congrArg value
      funext j
      simp only [Frame.select_eval, names, hval, out, Frame.subst_eval, y]
    have hy (t : B) : value (fun j => y (t,j)) = charge D x i neg t := by
      have hh := he i neg t x
      rw [Nat.mod_eq_of_lt (fits i neg t)] at hh
      simpa only [y, Frame.select_eval, hb] using hh
    rw [hs, sumFrame_value]
    simp only [hy]
    cases neg <;> rfl

/-- A full deterministic finite-candidate comparison chooses the first minimum of the exact
unconditioned rational increment, including the candidate-dependent squared norm. -/
theorem exists_choice :
    ∃ C e M z : ℕ, ∀ (B : Type*) (G : Type*) [Fintype B] [Fintype G] [Group G]
      (m w D : ℕ) (_ : 0 < D),
      ∃ f : Frame (Input B G m w) (Fin m),
        f.size ≤ 1 + m*2*channelCost B G w C e M z +
          m*m*(sumBits B w+1)*(16*(sumBits B w+1)+22) + m*((15*(sumBits B w+1)+3)*m+1) ∧
        ∀ x (base mean : B → ℚ), (∀ t, (D:ℚ)*(base t+mean t) = meanNumerator x t) →
          (∀ i neg t, charge D x i neg t < 2^w) →
          ∀ i, f.eval x i = true ↔ (List.finRange m).argmin
            (fun l => uniformScore (inputCounts x none) (inputCounts x (some l)) base mean) = some i := by
  obtain ⟨C,e,M,z,h⟩ := scoreFrames
  refine ⟨C,e,M,z,?_⟩
  intro B G instB instG groupG m w D hd
  obtain ⟨f,hf,he⟩ := h B G m w D
  refine ⟨(compare m (sumBits B w)).subst f, ?_, ?_⟩
  · rw [Frame.subst_size]
    simpa only [Nat.add_assoc] using Nat.add_le_add hf (compare_size m (sumBits B w))
  · intro x base mean ht fits i
    rw [Frame.subst_eval]
    apply compare_eval
    intro j l
    simp only [he x fits, ite_false, ite_true, Bool.false_eq_true]
    exact (score_le_iff D hd (meanNumerator x) (inputCounts x none) (inputCounts x (some j))
      (inputCounts x (some l)) base mean ht).symm

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckTranslationKeys

/-!
# Translated lookup keys for a digit of a product deck motion

For each candidate translation and residue, modular quaternion multipliers
compute the translated address used by the sparse histogram lookup. The
network uses one multiplication per factor and query row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin

/-- All translated histogram read addresses at one level. Each row is
obtained by left multiplication by its candidate's dynamic translation. -/
theorem translationKeys_frames :
    ∃ C e : ℕ, ∀ q d m : ℕ, ∃ f :
      Frame (Fin m × Fin (keyWidth q d)) (Fin m × (Fin q → Deck d) × Fin (keyWidth q d)),
      f.size ≤ 1 + (m * (Fintype.card (Fin q → Deck d) * q)) * (3 * width d + C * (d+1)^e) ∧
      ∀ (c : Fin m → Fin q → Deck d) j v b,
        f.eval (fun p => keyWord q d (c p.1) p.2) (j,v,b) = keyWord q d (c j * v) b := by
  obtain ⟨C,e,hce⟩ := deckMul_frames
  refine ⟨C,e,?_⟩
  intro q d m
  obtain ⟨mul,hsize,heval⟩ := hce d
  let J := Fin m × (Fin q → Deck d) × Fin q
  let S := Fin m × Fin (keyWidth q d)
  let left (p : J) : Frame S (Slots (width d)) := Frame.initial (fun b => (p.1,keySlots q d (p.2.2,b)))
  let right (p : J) : Frame S (Slots (width d)) :=
    (Frame.initial (Empty.elim : Empty → S)).step fun b => .const (deckWires d (p.2.1 p.2.2) b)
  let single (p : J) := mul.subst (Crossing.parallelFrame (left p) (right p))
  have hs (p : J) : (single p).size ≤ 3*width d + C*(d+1)^e := by
    have hr := Frame.step_size_le (Frame.initial (Empty.elim : Empty → S))
      (fun b : Slots (width d) => .const (deckWires d (p.2.1 p.2.2) b)) 1 (fun _ => le_rfl)
    have hr' : (right p).size ≤ 3*width d := by simpa [right,Slots,mul_comm] using hr
    simpa [single,left] using Nat.add_le_add hr' hsize
  have hev (p : J) (c : Fin m → Fin q → Deck d) :
      (single p).eval (fun z => keyWord q d (c z.1) z.2) =
      deckWires d ((c p.1 * p.2.1) p.2.2) := by
    let x : S → Bool := fun z => keyWord q d (c z.1) z.2
    have hpair : (Crossing.parallelFrame (left p) (right p)).eval x =
        Sum.elim (deckWires d (c p.1 p.2.2)) (deckWires d (p.2.1 p.2.2)) := by
      funext a
      cases a <;> simp [left,right,x,StatementCircuit.Expr.eval]
    funext b
    simpa [single,← show x = (fun z => keyWord q d (c z.1) z.2) from rfl,hpair] using
      congrFun (heval (c p.1 p.2.2) (p.2.1 p.2.2)) b
  obtain ⟨all,ha,hal⟩ := Crossing.exists_parallelFrames (out := fun _ : J => Slots (width d)) single
  let lookup (p : Fin m × (Fin q → Deck d) × Fin (keyWidth q d)) : Σ _ : J, Slots (width d) :=
    let i := (keySlots q d).symm p.2.2
    ⟨(p.1,p.2.1,i.1),i.2⟩
  refine ⟨all.select lookup,?_,?_⟩
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hs p)
    simpa [J] using ha.trans (Nat.add_le_add_left h 1)
  · intro c j v b
    simp only [Frame.select_eval,lookup,hal]
    exact congrFun (hev (j,v,((keySlots q d).symm b).1) c) ((keySlots q d).symm b).2

/-- The gate cost of all lookup requests and child outputs, after identifying
the parent once in its table. -/
theorem childRequests_frames :
    ∃ C e : ℕ, ∀ q d : ℕ, ∃ f :
      Frame (Fin (keyWidth q d))
        ((Fin (childCount q d) × Fin (keyWidth q (d+1))) ⊕
        (Fin (childCount q d) × (Fin q → Deck (d+1)) × Fin (keyWidth q (d+1)))),
      f.size ≤ (childrenFrame q d).size + 1 +
        (childCount q d * (Fintype.card (Fin q → Deck (d+1)) * q)) *
          (3 * width (d+1) + C * (d+1+1)^e) ∧
      (∀ u j b, f.eval (keyWord q d u) (.inl (j,b)) = keyWord q (d+1) (childAt q d u j) b) ∧
      ∀ u j v b, f.eval (keyWord q d u) (.inr (j,v,b)) =
        keyWord q (d+1) (childAt q d u j * v) b := by
  obtain ⟨C,e,hce⟩ := translationKeys_frames
  refine ⟨C,e,?_⟩
  intro q d
  obtain ⟨f,hs,h⟩ := hce q (d+1) (childCount q d)
  refine ⟨f.withInput.subst (childrenFrame q d),?_,?_,?_⟩
  · simpa [Nat.add_assoc] using Nat.add_le_add_left hs (childrenFrame q d).size
  · intro u j b
    simp [childrenFrame_eval]
  · intro u j v b
    have hu : (childrenFrame q d).eval (keyWord q d u) =
        (fun p => keyWord q (d+1) (childAt q d u p.1) p.2) :=
      funext fun p => childrenFrame_eval q d u p.1 p.2
    simpa [hu] using h (childAt q d u) j v b

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellBoxDepth

/-! # Address and control depths of repeated one-copy tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Address (depth)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0124 (wordIs_fitsAddr)

private theorem rowTest_fitsAddr {α : Type} (off : NatExpr) (w : List ℕ) (p : α → Bool)
    (rows : List α) {d : ℕ} (hd : depth off + 2 ≤ d) :
    (rowTest (tableWires off w) p rows).FitsAddr d := by
  apply Term.any_fitsAddr
  intro t ht
  obtain ⟨z, _, hz⟩ := List.mem_filterMap.mp ht
  split at hz <;> simp_all only [Option.some.injEq, reduceCtorEq]
  subst t
  apply wordIs_fitsAddr
  intro a ha
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  simp [depth]; omega

/-- All reads of a factor's presence test have bounded arithmetic depth. -/
theorem factorPass_fitsAddr (off copy : NatExpr) (f : Factor) {d : ℕ}
    (ho : depth off + 2 ≤ d) (hc : depth copy + 4 ≤ d) : (factorPass off copy f).FitsAddr d := by
  cases f with
  | truth w r => exact rowTest_fitsAddr off w id r ho
  | sign w r => exact rowTest_fitsAddr off w (fun _ => true) r ho
  | gadget w r => exact rowTest_fitsAddr off w (fun _ => true) r ho
  | unary i p =>
    rw [factorPass, Term.equal_fitsAddr]
    simp [Term.FitsAddr, Port.expr, depth]; omega

/-- The sign test has the same wire addressing as the presence test. -/
theorem factorSign_fitsAddr (off : NatExpr) (f : Factor) {d : ℕ} (ho : depth off + 2 ≤ d) :
    (factorSign off f).FitsAddr d := by
  cases f <;> first | exact rowTest_fitsAddr _ _ _ _ ho | trivial

/-- Testing a gadget position requires only two additional address-expression levels. -/
theorem factorSelect_fitsAddr (off : NatExpr) (id : ℕ) (f : Factor) {d : ℕ} (ho : depth off + 2 ≤ d) :
    (factorSelect off id f).FitsAddr d := by
  cases f with
  | gadget w r => exact rowTest_fitsAddr off w (fun a => decide (a = id)) r ho
  | _ => trivial

/-- The range check uses the same address depth as the identifier test. -/
theorem rangeTerm_fitsAddr (limit : ℕ) (off : NatExpr) (f : Factor) {d : ℕ} (ho : depth off + 2 ≤ d) :
    (rangeTerm limit off f).FitsAddr d := by
  cases f <;> first | exact rowTest_fitsAddr _ _ _ _ ho | trivial

private theorem fragment_depth (b : BoxBlock) (start : ℕ) (body : FactorBody) {d h : ℕ}
    (hh : 0 < h)
    (hb : ∀ f j off i, depth j ≤ 3 → depth off ≤ 2 → depth i = 0 →
      (body f j off i).FitsDepth d (h-1)) : (b.fragment start body).FitsDepth d h := by
  refine ⟨hh, Nat.zero_le _, sequence_fitsDepth _ ?_⟩
  intro s hs
  obtain ⟨fj, _, rfl⟩ := List.mem_map.mp hs
  exact hb _ _ _ _ (by simp [depth]) (by simp [depth]) rfl

/-- A public box descriptor adds one loop, its generated offset has depth two, and its
global row index has depth three. Sequences of such blocks require no additional levels. -/
theorem sweep_fitsDepth (body : FactorBody) (blocks : List BoxBlock) (start : ℕ) {d h : ℕ}
    (hh : 0 < h)
    (hb : ∀ f j off i, depth j ≤ 3 → depth off ≤ 2 → depth i = 0 →
      (body f j off i).FitsDepth d (h-1)) : (sweep body blocks start).FitsDepth d h := by
  induction blocks generalizing start with
  | nil => trivial
  | cons b bs ih => exact ⟨fragment_depth b start body hh hb, ih _⟩

/-- The full signed factor sweep fits the fixed generator. -/
theorem factorSweep_fitsDepth (D : Directory) (aux : ℕ) :
    (sweep (factorBody aux) D.blocks 0).FitsDepth 8 3 := by
  apply sweep_fitsDepth _ _ _ (by decide)
  intro f j off i _ hoff hi
  let a := NatExpr.add (.lit aux) off
  have ha : depth a + 2 ≤ 8 := by simp [a, depth]; omega
  exact ⟨Term.guard_fitsDepth _ (factorPass_fitsAddr a i (f.shift aux) ha (by omega)) _,
    Term.emit_fitsDepth _ (factorSign_fitsAddr a (f.shift aux) ha) _ _, trivial⟩

/-- A private range guard consumes just the box loop, independently of table dimensions. -/
theorem Directory.rangeGuard_fitsDepth (D : Directory) : D.rangeGuard.FitsDepth 8 3 := by
  apply sweep_fitsDepth _ _ _ (by decide)
  intro f _ off _ _ hoff _
  exact Term.guard_fitsDepth _ (rangeTerm_fitsAddr _ off f (by omega)) _

/-- Box-copy traversal plus the count-row loop and comparison fit the decoder's three levels. -/
theorem Gadget.steps_fitsDepth (D : Directory) (cap aux id : ℕ) :
    (sweep (stepBody cap aux id) D.blocks 0).FitsDepth 8 3 := by
  apply sweep_fitsDepth _ _ _ (by decide)
  intro f j off i hj hoff _
  apply Prefix.stepGen_fitsDepth _ _ _ _ (by omega) _ (by decide)
  apply factorSelect_fitsAddr
  simp [depth]
  omega

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACompactFrame

/-! # Word packing for the compact private cell input

The outer team stores the generator descriptor as little-endian machine words.
A presence bit precedes each payload digit. A zero terminator ends the descriptor,
and the last word is padded with zeros up to the machine width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactFrame

open VPVNP.BurstRAM ExactQuantumFactoring

private theorem frame_length (bs : List Bool) :
    (frameBits bs).length = 2 * bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [frameBits, CellMacro.FieldDecoder.frame] at ih ⊢; omega

/-- Number of physical words occupied by the terminated, padded input descriptor. -/
def wordCount (w : ℕ) (payload : List Bool) := (2*payload.length+1+w-1)/w

/-- Unused bits in the final word of the packed descriptor. -/
def padding (w : ℕ) (payload : List Bool) := wordCount w payload * w - (2*payload.length+1)

private theorem room {w : ℕ} (hw : 0 < w) (payload : List Bool) :
    2*payload.length+1 ≤ wordCount w payload * w ∧
      wordCount w payload * w < 2*payload.length+1+w := by
  let l := 2*payload.length+1
  have h := Nat.div_add_mod (l+w-1) w
  rw [Nat.mul_comm] at h
  have hmod := Nat.mod_lt (l+w-1) hw
  change l ≤ (l+w-1)/w*w ∧ (l+w-1)/w*w < l+w
  omega

/-- The canonical packing uses fewer than one word of zero padding. -/
theorem padding_lt {w : ℕ} (hw : 0 < w) (payload : List Bool) : padding w payload < w := by
  have h := room hw payload
  unfold padding
  omega

private def firstWord (w : ℕ) (bs : List Bool) : Word w :=
  (bitsValue (fun j : Fin w => bs[j.val]?.getD false)).toFin

private def blocks (w : ℕ) : ℕ → List Bool → List (Word w)
  | 0, _ => []
  | n+1, bs => firstWord w bs :: blocks w n (bs.drop w)

private theorem length_blocks (w n : ℕ) (bs : List Bool) : (blocks w n bs).length = n := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => simp [blocks,ih]

private theorem firstWord_bits (w : ℕ) (bs : List Bool) (hw : w ≤ bs.length) :
    List.ofFn (fun j : Fin w => (firstWord w bs).val.testBit j.val) = bs.take w := by
  have val (j : Fin w) : (firstWord w bs).val.testBit j.val = bs[j.val]?.getD false := bitsValue_bit _ j
  apply List.ext_getElem
  · simp [Nat.min_eq_left hw]
  · intro j h₁ _
    have hj : j < w := by simpa using h₁
    simp [val, List.getElem?_eq_getElem (hj.trans_le hw)]

private theorem unpack_blocks (w n : ℕ) (bs : List Bool) (fit : bs.length = n*w) :
    TeamPrivateCall.inputBits (blocks w n bs) = bs := by
  induction n generalizing bs with
  | zero =>
    have h : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using fit)
    subst bs
    rfl
  | succ n ih =>
    rw [Nat.succ_mul] at fit
    change List.ofFn (fun j : Fin w => (firstWord w bs).val.testBit j.val) ++
      TeamPrivateCall.inputBits (blocks w n (bs.drop w)) = bs
    rw [firstWord_bits w bs (by omega), ih _ (by simp [fit]), List.take_append_drop]

/-- Store the framed payload in consecutive words with the least significant bit first. -/
def pack (w : ℕ) (payload : List Bool) : List (Word w) :=
  blocks w (wordCount w payload) (frameBits payload ++ List.replicate (padding w payload) false)

/-- The physical read interval uses exactly the ceiling of the framed bit length divided by width. -/
theorem length_pack (w : ℕ) (payload : List Bool) :
    (pack w payload).length = (2*payload.length+1+w-1)/w := length_blocks ..

/-- The genuine private input operation recovers every prefix marker, digit and padding bit. -/
theorem inputBits_pack {w : ℕ} (hw : 0 < w) (payload : List Bool) :
    TeamPrivateCall.inputBits (pack w payload) =
      frameBits payload ++ List.replicate (padding w payload) false := by
  apply unpack_blocks
  simp only [List.length_append, List.length_replicate, frame_length, padding]
  have h := (room hw payload).1
  omega

/-- On the actual word burst the fixed parser consumes the input, leaves the ordered
payload in the destination, and takes at most three steps per input bit. -/
theorem decode_packed {K : Type} [DecidableEq K] {src dst : K} (different : src ≠ dst)
    {w : ℕ} (hw : 0 < w) (payload : List Bool) (s : VPVNP.RAMTape.Stacks K)
    (input : s src = TeamPrivateCall.inputBits (pack w payload)) (empty : s dst = []) :
    ∃ t ≤ 3*((pack w payload).length*w), (decode src dst).Runs t s
      (Function.update (Function.update s src []) dst payload) := by
  refine ⟨_,?_,decode_run different payload (padding w payload) s (input.trans (inputBits_pack hw payload)) empty⟩
  have n := TeamPrivateCall.inputBits_length (pack w payload)
  rw [inputBits_pack hw, List.length_append, frame_length, List.length_replicate] at n
  omega

end RoutingISA.CompactFrame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankBoxWords

/-! # Emitting the address words of repeated paid boxes

The finite one-copy identity fixes the row and lane order. Each nonconstant
operand of a staging or box record is an affine function of its term's public
histogram word. A shared Boolean frame supplies the operands for every seed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBox

open Crossing Crossing.CellBox CellSparse Word ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

/-- Copy count, box base, or one source/destination base of a strided equality. -/
abbrev Operand (d : ℕ) := Option (Option (Fin d × Bool))

variable {n : ℕ} (w : Fin n → ℕ)

private def affine : Operand (∑ r, w r) → Option (ℕ × ℕ)
  | none => none
  | some none => some (∑ r, w r, 0)
  | some (some (k,false)) =>
    let b := (finSigmaFinEquiv (n := w)).symm k
    some (start w b.1, b.2.val)
  | some (some (k,true)) => some (∑ r, w r, k.val)

/-- Natural values serialized into one site's public record operands. -/
def header (copies : ℕ) (h : Operand (∑ r, w r)) : ℕ :=
  match affine w h with
  | none => copies
  | some (s,k) => s*copies+k

/-- Dynamic base and count words, including the inert operands for a zero-copy
box, are bounded by the one-copy arity and the physical repeated width. -/
theorem header_le (copies : ℕ) (h : Operand (∑ r,w r)) :
    header w copies h ≤ copies + copies*(∑ r,w r) + ∑ r,w r := by
  rcases h with _ | (_ | ⟨k,b⟩)
  · simp only [header,affine]; omega
  · simp [header,affine,Nat.mul_comm copies]; omega
  · let z := (finSigmaFinEquiv (n := w)).symm k
    have hz : start w z.1 + z.2.val = k.val :=
      (finSigmaFinEquiv_apply (n := w) z).symm.trans
        (congrArg Fin.val ((finSigmaFinEquiv (n := w)).apply_symm_apply k))
    have hk := k.isLt
    cases b with
    | false =>
      change start w z.1 * copies + z.2.val ≤ _
      have hp := Nat.mul_le_mul_right copies (show start w z.1 ≤ ∑ r,w r by omega)
      rw [Nat.mul_comm (∑ r,w r)] at hp
      omega
    | true =>
      change (∑ r,w r)*copies + k.val ≤ _
      rw [Nat.mul_comm (∑ r,w r)]
      omega

/-- Decode emitted fields to the public records. All remaining operands come from
the fixed one-copy site, including the local directory ID and the two strides. -/
def decode (get : Operand (∑ r, w r) → ℕ) : List Record :=
  (List.ofFn (fun k : Fin (∑ r, w r) =>
    let b := (finSigmaFinEquiv (n := w)).symm k
    Record.equal (get none) 1 ⟨get (some (some (k,false))),w b.1,1⟩
      ⟨get (some (some (k,true))),∑ r, w r,1⟩)) ++
    [.box 0 (get (some none)) (get none) (∑ r, w r)]

variable {K : Type*} [Field K] {D m : ℕ} (e : PaidIdentity K D m)

/-- The emitted operands recover the entire public record list of the paid-term site. -/
theorem decode_header (pos : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) (copies : ℕ) :
    let w := widths (e.net a) v
    decode w (header w copies) = (siteDirectory e pos a v copies).records := by
  dsimp only
  simp only [decode,header,affine,siteDirectory,stageRecords,src,stagePort,arity]
  simp only [Nat.mul_comm copies, Nat.add_zero]

private def code (h : Operand (∑ r, w r)) : WidthExpr Unit :=
  match affine w h with
  | none => .field ()
  | some (s,k) => .binary .add (PoolCircuit.scaleExpr () s) (.const k)

private theorem code_eval (x : Unit → ℕ) (h : Operand (∑ r, w r)) :
    (code w h).eval x = header w (x ()) h := by
  cases ha : affine w h with
  | none => simp [code,header,ha,WidthExpr.eval]
  | some sk => rcases sk with ⟨s,k⟩; simp [code,header,ha,WidthExpr.eval,PoolCircuit.scale_eval,Op.apply]

private theorem code_fits (B : ℕ) (x : Unit → ℕ) (h : Operand (∑ r, w r))
    (hx : x () < 2^B) (hh : header w (x ()) h < 2^B) : (code w h).Fits B x := by
  cases ha : affine w h with
  | none => simpa only [code,ha,WidthExpr.Fits] using hx
  | some sk =>
    rcases sk with ⟨s,k⟩
    simp only [header,ha] at hh
    simp only [code,ha,WidthExpr.Fits]
    refine ⟨PoolCircuit.scale_fits _ _ _ _ hx (by omega), by omega, ?_⟩
    simpa only [Op.apply,PoolCircuit.scale_eval,WidthExpr.eval] using hh

/-- The fixed site/operand pins for a single seed. -/
abbrev Pin := Σ a : Fin e.count, Σ v : (e.net a).Site, Operand (arity e a v)

private noncomputable def pinCode (u : Pin e) : WidthExpr Unit := code (widths (e.net u.1) u.2.1) u.2.2

/-- Total expression size per seed, determined by the fixed one-copy identity alone. -/
noncomputable def nodeBound := ∑ u : Pin e, (pinCode e u).nodes

/-- One Boolean frame writes all dynamic operands of the internal paid sites.
The gate bound is linear in the number of seeds and quadratic in the word width. -/
theorem exists_frame {S σ : Type*} [Fintype S] [Fintype σ] (B : ℕ)
    (source : Frame σ (S × Fin e.count × Fin B)) :
    ∃ f : Frame σ (S × Pin e × Fin B),
      f.size ≤ source.size + 1 + Fintype.card S * (nodeBound e * (100*(B+1)^2)) ∧
      ∀ x s (u : Pin e),
        let c := value (fun j => source.eval x (s,u.1,j))
        let h := header (widths (e.net u.1) u.2.1) c u.2.2
        h < 2^B → value (fun j => f.eval x (s,u,j)) = h := by
  classical
  let leaf (t : S × Pin e) := ((pinCode e t.2).frame B).subst
    (Frame.initial fun i : Unit × Fin B => (t.1,t.2.1,i.2))
  obtain ⟨joint,hs,he⟩ := Crossing.exists_parallelFrames leaf
  let pins (i : S × Pin e × Fin B) : Σ _ : S × Pin e, Fin B := ⟨(i.1,i.2.1),i.2.2⟩
  refine ⟨(joint.select pins).subst source, ?_, ?_⟩
  · have hl (p : S × Pin e) : (leaf p).size ≤ (pinCode e p.2).nodes * (100*(B+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (pinCode e p.2).frame_size B
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hl t)
    have htotal : (∑ p : S × Pin e, (pinCode e p.2).nodes * (100*(B+1)^2)) =
        Fintype.card S * (nodeBound e * (100*(B+1)^2)) := by
      simp [Fintype.sum_prod_type,nodeBound,Finset.sum_mul]
    rw [htotal] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    exact (Nat.add_le_add_left (hs.trans (Nat.add_le_add_left hsum 1)) _).trans_eq (by omega)
  · intro x s u
    dsimp only
    intro hfit
    let z := fun i : Unit × Fin B => source.eval x (s,u.1,i.2)
    have hv : (fun j => ((joint.select pins).subst source).eval x (s,u,j)) =
        ((pinCode e u).frame B).eval z := by
      funext j
      simp [Frame.subst_eval,pins,he,leaf,z]
      congr 1
      funext k
      simp
    rw [hv]
    exact ((pinCode e u).frame_value B z
      (code_fits _ _ _ u.2.2 (value_lt _) hfit)).trans (code_eval _ _ _)

end Packing.PaidBox

end BorderVNP
end Computability
end OAI

end
