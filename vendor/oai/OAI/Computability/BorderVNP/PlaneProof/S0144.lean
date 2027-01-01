module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0124
public import OAI.Computability.BorderVNP.PlaneProof.S0132
public import OAI.Computability.BorderVNP.PlaneProof.S0006
public import OAI.Computability.BorderVNP.PlaneProof.S0133
public import OAI.Computability.BorderVNP.PlaneProof.S0096
public import OAI.Computability.BorderVNP.PlaneProof.S0128
public import OAI.Computability.BorderVNP.PlaneProof.S0000
public import OAI.Computability.BorderVNP.PlaneProof.S0125
public import OAI.Computability.BorderVNP.PlaneProof.S0134
public import OAI.Computability.BorderVNP.PlaneProof.S0116

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedDeckMean

/-!
# Computing the cleared bin means for finite motion candidates

The previous numerator is carried in the mean bank. Each update appends one
weighted dot product over candidates and physical tiles. The extra lane for
the previous numerator permits the same circuit to add it without reading
earlier packs again.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckMean

open PackedDeckCandidate PackedDeckScore ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin

variable {B G : Type*} [Fintype B] [Fintype G] {m w : ℕ}

/-- Previous bin numerator plus this pack's exact contribution. -/
def nextNumerator (pnum : Fin m → ℕ) (x : Input B G m w → Bool) (b : B) : ℕ :=
  meanNumerator x b + weighted pnum (fun c => inputCounts x (some c)) b

/-- Per-bin cost, with a single lane for each pair of candidate and tile,
and one additional lane for the previous numerator. -/
def meanCost (G : Type*) [Fintype G] (m w C e : ℕ) : ℕ :=
  let I := Option (Fin m × G)
  Fintype.card I * (2*w) +
    (1 + Fintype.card I * (C*(w+1)^e) + queryCost (batchBits I Unit) 0 (sumBits I (2*w)))

/-- Sorting contributes a logarithmic-width polynomial per physical lane.
The estimate also covers the empty candidate list. -/
theorem meanCost_le (G : Type*) [Fintype G] (m w C e : ℕ) :
    let n := m * Fintype.card G + 1
    let b := Nat.clog 2 (n+1)
    meanCost G m w C e ≤ n*(2*w) + (1+n*(C*(w+1)^e)+2400*(n+1)*(b+w+1)^3) := by
  let I := Option (Fin m × G)
  let n := m * Fintype.card G + 1
  let b := Nat.clog 2 (n+1)
  have hn : Fintype.card I = n := by simp [I,n]
  have hb : batchBits I Unit = b := by simp [batchBits,hn,b]
  have hw : sumBits I (2*w) = 2*w+b := by simp [sumBits,hn,b]
  have hp : 2^b ≤ 2*(n+1) := by
    have hs := PackedHistogram.layout_size I Unit (by simp)
    simpa [b, hn] using hs.le
  have h₁ : b + 0 + (2*w+b) + 1 ≤ 2*(b+w+1) := by omega
  have hquery := (queryCost_le b 0 (2*w+b)).trans
    (Nat.mul_le_mul hp (Nat.mul_le_mul_left 150 (Nat.pow_le_pow_left h₁ 3)))
  have he : queryCost b 0 (2*w+b) ≤ 2400*(n+1)*(b+w+1)^3 := by
    exact hquery.trans_eq (by ring)
  change Fintype.card I*(2*w) + (1+Fintype.card I*(C*(w+1)^e)+
    queryCost (batchBits I Unit) 0 (sumBits I (2*w))) ≤ _
  rw [hn,hb,hw]
  exact Nat.add_le_add_left (Nat.add_le_add_left he _) _

/-- Compute all updated bin numerators simultaneously. The word width is
shared with the finite-candidate score and sufficient final range implies
exact output for each bin. -/
theorem numeratorFrames :
    ∃ C e : ℕ, ∀ (B G : Type*) [Fintype B] [Fintype G] (m w : ℕ) (_ : 0 < w)
      (pnum : Fin m → ℕ) (_ : ∀ c, pnum c < 2^w),
      ∃ f : Frame (Input B G m w) (B × Fin w), f.size ≤ 1 + Fintype.card B * meanCost G m w C e ∧
        ∀ (x : Input B G m w → Bool) (b : B),
          value (fun j => f.eval x (b,j)) = nextNumerator pnum x b % 2^w := by
  obtain ⟨C,e,makeDot⟩ := dotFrames
  refine ⟨C,e,?_⟩
  intro B G instB instG m w hw pnum hp
  let I := Option (Fin m × G)
  let weight : I → Fin (2^w)
    | none => ⟨1,one_lt_pow₀ (by decide) (by omega)⟩
    | some p => ⟨pnum p.1,hp p.1⟩
  let raw (b : B) : I → Fin w → Input B G m w
    | none, j => .inr (b,j)
    | some p, j => .inl (some p.1,b,p.2,j)
  let pin (b : B) (z : I × (Fin w ⊕ Fin w)) : Expr (Input B G m w) :=
    z.2.elim (fun j => .const ((numberWords w).symm (weight z.1) j)) (fun j => .input (raw b z.1 j))
  let pins (b : B) := (Frame.initial id).step (pin b)
  obtain ⟨dot,hs,heval⟩ := makeDot I w
  have hwidth : w ≤ sumBits I (2*w) := by dsimp [sumBits]; omega
  let one (b : B) := Word.trim hwidth (dot.subst (pins b))
  have hpin (b : B) : (pins b).size ≤ Fintype.card I*(2*w) := by
    have h := Frame.step_size_le (Frame.initial id) (pin b) 1 (fun p => by rcases p with ⟨i,j|j⟩ <;> rfl)
    simpa [pins,two_mul] using h
  have hsize (b : B) : (one b).size ≤ meanCost G m w C e := by
    simpa only [one,Word.trim,Frame.select_size,Frame.subst_size,meanCost] using Nat.add_le_add (hpin b) hs
  have hval (x : Input B G m w → Bool) (b : B) :
      value ((one b).eval x) = nextNumerator pnum x b % 2^w := by
    rw [show value ((one b).eval x) = value ((dot.subst (pins b)).eval x) % 2^w from Word.trim_value ..]
    have hd : (dot.subst (pins b)).eval x = dot.eval ((pins b).eval x) :=
      funext (Frame.subst_eval dot (pins b) x)
    rw [hd,heval]
    have hleft (i : I) : (fun j => (pins b).eval x (i,Sum.inl j)) = (numberWords w).symm (weight i) := by
      funext j; simp [pins,pin,StatementCircuit.Expr.eval]
    have hright (i : I) : (fun j => (pins b).eval x (i,Sum.inr j)) = x ∘ raw b i := by
      funext j; simp [pins,pin,StatementCircuit.Expr.eval]
    simp_rw [hleft,value_encode,hright]
    congr 1
    rw [Fintype.sum_option,Fintype.sum_prod_type]
    simp only [weight,raw,one_mul,nextNumerator,weighted,Finset.mul_sum,inputCounts,meanNumerator,Function.comp_def]
  obtain ⟨all,ha,hal⟩ := Crossing.exists_parallelFrames (out := fun _ : B => Fin w) one
  let f := all.select fun p : B × Fin w => ⟨p.1,p.2⟩
  refine ⟨f,?_,?_⟩
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hsize b)
    simpa [f] using ha.trans (Nat.add_le_add_left h 1)
  · intro x b
    have hrow : (fun j => f.eval x (b,j)) = (one b).eval x := by funext j; simp [f,hal]
    rw [hrow,hval]

/-- Retain the physical count banks and replace the old numerator by the
updated one. The finite-candidate comparison accepts this output directly. -/
theorem updateFrames :
    ∃ C e : ℕ, ∀ (B G : Type*) [Fintype B] [Fintype G] (m w : ℕ) (_ : 0 < w)
      (pnum : Fin m → ℕ) (_ : ∀ c, pnum c < 2^w),
      ∃ f : Frame (Input B G m w) (Input B G m w), f.size ≤ 1 + Fintype.card B * meanCost G m w C e ∧
        (∀ x j, f.eval x (.inl j) = x (.inl j)) ∧
        ∀ x b, nextNumerator pnum x b < 2^w → meanNumerator (f.eval x) b = nextNumerator pnum x b := by
  obtain ⟨C,e,h⟩ := numeratorFrames
  refine ⟨C,e,?_⟩
  intro B G instB instG m w hw pnum hp
  obtain ⟨f,hs,hval⟩ := h B G m w hw pnum hp
  let out := f.withInput.select (Sum.elim (fun j => .inl (.inl j)) Sum.inr)
  refine ⟨out,by simpa [out] using hs,fun _ _ => by simp [out],?_⟩
  intro x b hb
  have he : (fun j => out.eval x (.inr (b,j))) = (fun j => f.eval x (b,j)) := by funext j; simp [out]
  rw [meanNumerator,he,hval,Nat.mod_eq_of_lt hb]

end PackedDeckMean

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDeckCandidateBounds

/-! # A logarithmic working width for the varying-norm score -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open PackedDeckScore

variable {B G : Type*} [Fintype G] {m w : ℕ}

/-- Working width sufficient for input counts, cleared mean numerators, and every scalar
charge before summation over relative bins. -/
def choiceBits (N D K L : ℕ) :=
  Nat.log2 (K + L + 3*D*N^2*K^2 + 2*N^2*L*K) + 1

private theorem sum_bound (f : G → ℕ) (K : ℕ) (hk : ∀ g, f g ≤ K) : (∑ g, f g) ≤ Fintype.card G*K := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun g _ => hk g)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] using h

/-- The capacity needed in the score circuit follows from the magnitude of the raw counts and
the common-denominator numerators. -/
theorem charge_fits (D K L : ℕ) (x : Input B G m w → Bool)
    (counts_le : ∀ p t g, inputCounts x p t g ≤ K) (mean_le : ∀ t, meanNumerator x t ≤ L)
    (width : choiceBits (Fintype.card G) D K L ≤ w) (i : Fin m) (neg : Bool) (t : B) :
    charge D x i neg t < 2^w := by
  let n := Fintype.card G
  have h (p) := sum_bound (inputCounts x p t) K (counts_le p t)
  have hs := sum_bound (fun g => inputCounts x (some i) t g * inputCounts x (some i) t g)
    (K*K) (fun g => Nat.mul_le_mul (counts_le _ _ g) (counts_le _ _ g))
  have hc : charge D x i neg t ≤ K + L + 3*D*n^2*K^2 + 2*n^2*L*K := by
    cases neg with
    | false =>
      change D*n*(∑ g, inputCounts x (some i) t g * inputCounts x (some i) t g) +
        2*D*(∑ g, inputCounts x none t g)*(∑ g, inputCounts x (some i) t g) ≤ _
      calc
        _ ≤ D*n*(n*(K*K)) + 2*D*(n*K)*(n*K) := Nat.add_le_add (Nat.mul_le_mul_left _ hs)
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (h none)) (h (some i)))
        _ = 3*D*n^2*K^2 := by ring
        _ ≤ _ := by omega
    | true =>
      change 2*n*(meanNumerator x t)*(∑ g, inputCounts x (some i) t g) ≤ _
      calc
        _ ≤ 2*n*L*(n*K) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (mean_le t)) (h _)
        _ = 2*n^2*L*K := by ring
        _ ≤ _ := by omega
  exact (lt_of_le_of_lt hc Nat.lt_log2_self).trans_le (Nat.pow_le_pow_right (by decide) width)

/-- Input fields are representable at the same working width. -/
theorem fields_fit (N D K L : ℕ) :
    K < 2^choiceBits N D K L ∧ L < 2^choiceBits N D K L := by
  have h : K + L + 3*D*N^2*K^2 + 2*N^2*L*K < 2^choiceBits N D K L := Nat.lt_log2_self
  omega

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckDigitRead

/-! # Reading the selected child of a product-cover residue -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)

/-- Read the ordinary child address whose flag is set. -/
noncomputable def readFlagged (m k : ℕ) : Frame ((Fin m × Fin k) ⊕ Fin m) (Fin k) :=
  (Frame.initial id).step fun b => PackedChoiceMux.read Sum.inr (fun j => .inl (j,b))

theorem readFlagged_size (m k : ℕ) : (readFlagged m k).size ≤ k*(4*m+1) := by
  unfold readFlagged
  exact (Frame.step_size_le _ _ (4*m+1) (fun _ => PackedChoiceMux.read_size _ _)).trans (by simp)

/-- A one-hot first-minimum flag selects precisely that row's wire value. -/
theorem readFlagged_eval (m k : ℕ) (x : (Fin m × Fin k) ⊕ Fin m → Bool) (j : Fin m)
    (h : ∀ i, x (.inr i) = true ↔ i = j) (b : Fin k) :
    (readFlagged m k).eval x b = x (.inl (j,b)) := by
  have hid : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
  simpa [readFlagged,hid] using PackedChoiceMux.read_eval Sum.inr (fun i => Sum.inl (i,b)) x j h

/-- Gate bound for one complete digit, including the translated lookup keys,
two batched histograms per bin, the score comparisons, and the child read. -/
noncomputable def digitCost (B : Type*) [Fintype B] (q d l w U t C e : ℕ) : ℕ :=
  (childrenFrame q d).size + 1 + (childCount q d * (Fintype.card (Fin q → Deck (d+1)) * q)) *
      (3 * width (d+1) + U * (d+1+1)^t) +
    (1 + childCount q d * PackedDeckScore.childCost B (Fin q → Deck l) (Fin q → Deck (d+1))
        (keyWidth q (d+1)) w C e +
      childCount q d * ((15*PackedDeckScore.scoreBits B (Fin q → Deck (d+1)) w+3)*childCount q d+1)) +
    keyWidth q (d+1)*(4*childCount q d+1)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellLoopCounter

/-! # Binary loop index for repeated sparse private blocks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape RationalHitting.StackLanguage

variable {K : Type} [DecidableEq K]

/-- Release a port's contents before returning to the caller. -/
def erase (k : K) : Fragment K := plain (Structured.lower (clear k))

/-- Erasing costs at most twice the checked time of the binary stack clear program. -/
theorem erase_run (k : K) (s : Stacks K) :
    ∃ t ≤ 2*(2*(s k).length+1), (erase k).Runs t s (Function.update s k []) := by
  obtain ⟨t, ht, hr⟩ := Structured.run (eval_clear k s)
  exact ⟨t,ht,runs_plain hr⟩

/-- Increment and normalize the canonical little-endian counter held on a caller port. -/
def advance (k : K) : Fragment K where
  Scratch := Bool
  body := Structured.lower <| .seq (increment (.inl k) (.inr false) (.inr true))
    (normalize (.inl k) (.inr false) (.inr true))

private theorem stepEval (k : K) (s : Stacks K) (a : ℕ) (hs : s k = a.bits) :
    ∃ t ≤ 14*a.bits.length+42, Eval
      (.seq (increment (.inl k) (.inr false) (.inr true))
        (normalize (.inl k) (.inr false) (.inr true)))
      (Sum.elim s (fun _ : Bool => []))
      (Sum.elim (Function.update s k (a+1).bits) (fun _ : Bool => [])) t := by
  let v : Stacks (K ⊕ Bool) := Sum.elim s (fun _ => [])
  let mid := Function.update v (.inl k) (incrementWord a.bits)
  have clean {u : Stacks (K ⊕ Bool)} (h0 : u (.inr false) = []) (h1 : u (.inr true) = []) :
      Function.update (Function.update u (.inr false) []) (.inr true) [] = u := by
    have hc : Function.update u (.inr false) [] = u := Function.update_eq_self_iff.mpr h0.symm
    rw [hc]
    exact Function.update_eq_self_iff.mpr h1.symm
  obtain ⟨t,ht,hr⟩ := eval_increment (a := Sum.inl k) (tmp := Sum.inr false) (flag := Sum.inr true)
    (by simp) (by simp) (by simp) v
  have hu : v (.inl k) = a.bits := hs
  rw [hu, clean (by rfl) (by rfl)] at hr
  obtain ⟨d,hd,hn⟩ := eval_normalize (a := Sum.inl k) (tmp := Sum.inr false) (flag := Sum.inr true)
    (by simp) (by simp) (by simp) mid
  have hm : mid (.inl k) = incrementWord a.bits := Function.update_self ..
  rw [hm, clean (by rfl) (by rfl)] at hn
  have hnrm : normalizeWord (incrementWord a.bits) = (a+1).bits := by
    rw [normalizeWord_eq_bits, incrementWord_value, wordValue_bits]
  rw [hnrm] at hn
  have he : Function.update mid (.inl k) (a+1).bits = Sum.elim (Function.update s k (a+1).bits) (fun _ => []) := by
    dsimp only [mid]
    rw [Function.update_idem]
    funext i
    rcases i with (j|b)
    · change Function.update v (.inl k) (a+1).bits (.inl j) = Function.update s k (a+1).bits j
      by_cases h : j = k
      · subst j; simp
      · rw [Function.update_of_ne (fun he => h (Sum.inl.inj he)), Function.update_of_ne h]
        rfl
    · change Function.update v (.inl k) (a+1).bits (.inr b) = []
      rw [Function.update_of_ne (by simp)]
      rfl
  rw [he] at hn
  refine ⟨1+t+d, ?_, Eval.seq hr hn⟩
  rw [hu] at ht
  rw [hm] at hd
  have hg := incrementWord_length a.bits
  change t ≤ 7*a.bits.length+2*0+2*0+18 at ht
  change d ≤ 7*(incrementWord a.bits).length+2*0+2*0+16 at hd
  omega

/-- Increment works through arbitrarily many carry bits and canonicalizes the result. -/
theorem advance_run (k : K) (s : Stacks K) (a : ℕ) (hs : s k = a.bits) :
    ∃ t ≤ 2*(14*a.bits.length+42), (advance k).Runs t s (Function.update s k (a+1).bits) := by
  obtain ⟨t,ht,hr⟩ := stepEval k s a hs
  obtain ⟨d,hd,h⟩ := Structured.run hr
  exact ⟨d,hd.trans (Nat.mul_le_mul_left _ ht),h⟩

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellMoveWord

/-! # Order-preserving transfer of a generator word -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape RationalHitting.StackLanguage

variable {K : Type} [DecidableEq K]

/-- Updating one public register does not affect the private bank. -/
theorem update_left {J : Type} [DecidableEq J] (s : Stacks K) (z : Stacks J) (k : K) (w : List Bool) :
    Function.update (Sum.elim s z) (.inl k) w = Sum.elim (Function.update s k w) z := by
  funext i
  cases i with
  | inl i => by_cases hi : i = k <;> simp [hi]
  | inr i => simp

/-- Updating one private register does not affect the public bank. -/
theorem update_right {J : Type} [DecidableEq J] (s : Stacks K) (z : Stacks J) (j : J) (w : List Bool) :
    Function.update (Sum.elim s z) (.inr j) w = Sum.elim s (Function.update z j w) := by
  funext i
  cases i with
  | inl i => simp
  | inr i => by_cases hi : i = j <;> simp [hi]

/-- Move a word to an empty destination, using two reversals through a private register. -/
def moveWord (src dst : K) : Fragment K where
  Scratch := Unit
  body := Structured.lower (move (.inl src) (.inl dst) (.inr ()))

/-- Both the source and the temporary register are empty on return. -/
theorem moveWord_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) (hdst : s dst = []) :
    ∃ t ≤ 2*(4*(s src).length+3), (moveWord src dst).Runs t s
      (Function.update (Function.update s src []) dst (s src)) := by
  let r := moveWord src dst
  obtain ⟨t, ht, hr⟩ := Structured.run (eval_move (a := Sum.inl src) (b := Sum.inl dst)
    (tmp := Sum.inr ()) (by simpa) (by simp) (by simp) (r.bank s) hdst rfl)
  refine ⟨t, ht, ?_⟩
  erw [update_left, update_left] at hr
  exact hr

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellLoopBound

/-! # Decoding the loop trip count on private tapes

The number of copies comes in binary. Reversing its little-endian digits onto a framed
stack permits the existing doubling parser to prepare the unary iteration counter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage

private def prepBody (b : Bool) : Routine (Fin 2) (Unit ⊕ Unit) :=
  (Routine.push 1 b).followedBy (Routine.push 1 true)

private def prepLoop :=
  Routine.popLoop 0 (fun _ => true) (prepBody false) (prepBody true)

private def prep : FiniteRoutine (Fin 2) :=
  .ofRoutine ((Routine.push 1 false).followedBy prepLoop)

private def two (x y : List Bool) : Stacks (Fin 2) := ![x,y]

private theorem two_right (x y : List Bool) : two x y 1 = y := rfl

private theorem setFirst (x y z : List Bool) : Function.update (two x y) 0 z = two z y := by
  funext i; fin_cases i <;> simp [two]

private theorem setSecond (x y z : List Bool) : Function.update (two x y) 1 z = two x z := by
  funext i; fin_cases i <;> simp [two]

private theorem prepBody_run (b : Bool) (x y : List Bool) :
    (prepBody b).Runs 2 (two x y) (two x (true :: b :: y)) := by
  apply Routine.Runs.followedBy (u := two x (b :: y)) (n := 1) (m := 1)
  · simpa only [setSecond,two_right] using Routine.runs_push 1 b (two x y)
  · simpa only [setSecond,two_right] using Routine.runs_push 1 true (two x (b :: y))

private def tags : List Bool → List Bool
  | [] => []
  | b :: xs => true :: b :: tags xs

private theorem tags_append (x y : List Bool) : tags (x++y) = tags x ++ tags y := by
  induction x with | nil => rfl | cons b x ih => simp [tags, ih]

private theorem frame_eq (x : List Bool) : FieldDecoder.frame x = tags x ++ [false] := by
  induction x with | nil => rfl | cons b x ih => simp [FieldDecoder.frame, tags, ih]

private theorem prepLoop_run (x y : List Bool) :
    prepLoop.Runs (3*x.length+1) (two x y) (two [] (tags x.reverse ++ y)) := by
  induction x generalizing y with
  | nil => exact Routine.Runs.popLoop_empty _ _ _ _ (show two [] y 0 = [] from rfl)
  | cons b x ih =>
    rw [List.length_cons, Nat.mul_succ, show 3*x.length+3+1 = 1+2+(3*x.length+1) by omega,
      List.reverse_cons, tags_append, List.append_assoc]
    have body := prepBody_run b x y
    have pop : Function.update (two (b::x) y) 0 x = two x y := setFirst ..
    cases b
    · exact Routine.Runs.popLoop_false_continue (s := two (false::x) y) 0 _ _ _ rfl rfl
        (pop ▸ body) (ih _)
    · exact Routine.Runs.popLoop_true_continue (s := two (true::x) y) 0 _ _ _ rfl rfl
        (pop ▸ body) (ih _)

private theorem prep_run (xs : List Bool) : prep.Runs (1+(3*xs.length+1)) (two xs [])
    (two [] (FieldDecoder.frame xs.reverse)) := by
  rw [frame_eq]
  apply Routine.Runs.followedBy (u := two xs [false])
  · simpa only [setSecond,two_right] using Routine.runs_push 1 false (two xs [])
  · exact prepLoop_run xs [false]

private theorem magnitude_append (xs ys : List Bool) (a : ℕ) :
    FieldDecoder.magnitude a (xs++ys) = FieldDecoder.magnitude (FieldDecoder.magnitude a xs) ys := by
  induction xs generalizing a with | nil => rfl | cons b xs ih => exact ih (2*a+b.toNat)

private theorem magnitude_reverse (xs : List Bool) :
    FieldDecoder.magnitude 0 xs.reverse = wordValue xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.reverse_cons, magnitude_append, ih]
    cases b <;> simp [FieldDecoder.magnitude, wordValue, Nat.add_comm]

variable {K : Type} [DecidableEq K]

private def ports (src : K) : Fin 2 → K ⊕ Bool := ![.inl src,.inr false]
private def fieldPorts (dst : K) : FieldDecoder.Port → K ⊕ Bool
  | .input => .inr false
  | .count => .inl dst
  | .scratch => .inr true

private def finished (q : FieldDecoder.Phase) := q == .done

/-- Binary source is consumed, destination receives one marker per iteration. -/
def loopBound (src dst : K) : Fragment K where
  Scratch := Bool
  body := (prep.onPorts (ports src)).followedBy
    (.ofStackCode FieldDecoder.code (fieldPorts dst) .tag finished)

private def middle (s : Stacks K) (src : K) (xs : List Bool) : Stacks (K ⊕ Bool) :=
  Sum.elim (Function.update s src []) (fun b => if b then [] else FieldDecoder.frame xs.reverse)

/-- The true number of loop iterations is decoded privately at cost proportional to the
digit length times the local trip count, including a zero bound. -/
theorem loopBound_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) (a : ℕ)
    (hs : s src = a.bits) (ht : s dst = []) :
    ∃ d ≤ (7*a+8)*a.bits.length+3, (loopBound src dst).Runs d s
      (Function.update (Function.update s src []) dst (List.replicate a true)) := by
  let xs := a.bits
  have hm : FieldDecoder.magnitude 0 xs.reverse = a := (magnitude_reverse xs).trans (wordValue_bits a)
  have clock := FieldDecoder.steps_le 0 xs.reverse
  rw [hm, List.length_reverse] at clock
  refine ⟨(1+(3*xs.length+1))+FieldDecoder.steps 0 xs.reverse, ?_, ?_⟩
  · dsimp only [xs] at *
    rw [show 7*a+8 = 3+(7*a+5) by omega, Nat.add_mul]; omega
  apply FiniteRoutine.Runs.followedBy (t := middle s src xs)
  · have hp : Function.Injective (ports src) := by
      intro i j h; fin_cases i <;> fin_cases j <;> simp_all [ports]
    apply prep.runs_onPorts_framed hp (prep_run xs)
    · intro i; fin_cases i
      · exact hs
      · rfl
    · intro i; fin_cases i
      · exact Function.update_self ..
      · rfl
    · intro j hj
      rcases j with (k | b)
      · have hn : k ≠ src := fun he => hj 0 (congrArg Sum.inl he.symm)
        exact Function.update_of_ne hn ..
      · cases b with | true => rfl | false => exact (hj 1 rfl).elim
  · have r := FieldDecoder.run xs.reverse [] 0
    rw [List.append_nil, hm] at r
    have hp : Function.Injective (fieldPorts dst) := by
      intro i j h; cases i <;> cases j <;> simp_all [fieldPorts]
    have hn : ∀ q, finished q = true → (FieldDecoder.code q).returns = true := by
      intro q h; cases q <;> simp_all [finished, FieldDecoder.code, StackOp.returns]
    apply FiniteRoutine.runs_ofStackCode_framed (ports := fieldPorts dst) (normal := finished)
      hp rfl rfl hn r
    · intro i; cases i with
      | input | scratch => rfl
      | count => exact (Function.update_of_ne hd.symm ..).trans ht
    · intro i; cases i with
      | input | scratch => rfl
      | count => exact Function.update_self ..
    · intro j hj
      rcases j with (k|b)
      · have hn : k ≠ dst := fun he => hj .count (congrArg Sum.inl he.symm)
        exact Function.update_of_ne hn ..
      · cases b
        · exact (hj .input rfl).elim
        · exact (hj .scratch rfl).elim

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellRecordGuardsDepth

/-! # A fixed generator depth for all public directory records

The number of descriptors and the number of copies per cable may grow. The
generator's lexical and arithmetic depth remain bounded at three and eight.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Address (depth)

/-- The two scratch-management loops require just one control level;
neither wraps the profile checker in another loop. -/
theorem localFlags_fitsDepth {d h : ℕ} (len : ℕ) (s : Stmt) (hs : s.FitsDepth d h) (hh : 0 < h) :
    (localFlags len s).FitsDepth d h := by
  simpa only [localFlags, Stmt.FitsDepth, depth, Nat.zero_le, true_and, and_true, hh] using hs

/-- A single record has uniform depth for the fixed cell decoder. -/
theorem recordGuard_fitsDepth (boxes : List (List Factor)) (r : Record) :
    (recordGuard boxes r).FitsDepth 8 3 := by
  cases r with
  | zero c l p =>
    refine ⟨by decide, by simp [depth], by decide, by simp [depth], Term.guard_fitsDepth _ ?_ _⟩
    simp [Term.FitsAddr, Port.expr, depth]
  | equal c l p q =>
    refine ⟨by decide, by simp [depth], by decide, by simp [depth], Term.guard_fitsDepth _ ?_ _⟩
    simp [Term.equal_fitsAddr, Term.FitsAddr, Port.expr, depth]
  | profile c p w hist routes =>
    exact localFlags_fitsDepth _ _ (Profile.profileGen_fitsDepth ..) (by decide)
  | box id base copies stride => exact Term.guard_fitsDepth (.lit _) trivial _

/-- Sequential composition of arbitrarily many public records preserves the
fixed decoder depths, including each profile's flag initialization and disposal. -/
theorem Directory.recordGuards_fitsDepth (D : Directory) :
    D.recordGuards.FitsDepth 8 3 := by
  apply sequence_fitsDepth
  intro s hs
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs
  exact recordGuard_fitsDepth D.boxes r

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPrivateBudget

/-! # Private cell input and execution bounds at the physical word interface

The expanded incidence weight and the delivered input bits have different exponents in
Proposition 7.2. A quadratic contribution in the incidence weight still fits the private
input allowance. Fixed polynomial costs in binary index lengths are absorbed by the choice
of the batch exponent.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open Filter TeamScales RoutingISA

/-- A nonempty word width uses at most one physical word per framed input bit. -/
theorem packed_words_le_framed {w : ℕ} (hw : 0 < w) (payload : List Bool) :
    (CompactFrame.pack w payload).length ≤ 2*payload.length+1 := by
  rw [CompactFrame.length_pack, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hw]
  let l := 2*payload.length+1
  change l+w-1 < l.succ*w
  have := Nat.mul_le_mul_left l (show 1 ≤ w from hw)
  rw [Nat.mul_one] at this
  rw [Nat.succ_mul]
  omega

private theorem logWidth_pos {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) : 1 ≤ logWidth r n := by
  have h : 2 ≤ 2*(n:ℝ)*r := by
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    nlinarith
  have : (1:ℝ) ≤ Real.logb 2 (2*(n:ℝ)*r) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
    exact (Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr h
  have hceil : (1:ℝ) ≤ logWidth r n := this.trans (Nat.le_ceil _)
  exact_mod_cast hceil

private theorem compact_scale {M E n : ℕ} (hn : 1 ≤ n) (hM : M ≤ width n (1/5))
    (hE : E ≤ width n (1/4)) :
    ((M:ℝ)+1)^2+E+1 ≤ 6*(n:ℝ)^(2/5:ℝ) ∧
      ((M:ℝ)+E+1)^96 ≤ 3^96*(n:ℝ)^(24:ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  have hm : (M:ℝ) ≤ (n:ℝ)^(1/5:ℝ) :=
    (Nat.cast_le.mpr hM).trans (Nat.floor_le (Real.rpow_nonneg hnpos.le _))
  have he : (E:ℝ) ≤ (n:ℝ)^(1/4:ℝ) :=
    (Nat.cast_le.mpr hE).trans (Nat.floor_le (Real.rpow_nonneg hnpos.le _))
  have h1 := Real.one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 1/5)
  have h25 := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/5:ℝ) ≤ 1/4)
  have h40 := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/4:ℝ) ≤ 2/5)
  constructor
  · have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ M+1)
      (show (M:ℝ)+1 ≤ 2*(n:ℝ)^(1/5:ℝ) by linarith) 2
    rw [mul_pow, ← Real.rpow_natCast ((n:ℝ)^(1/5:ℝ)) 2, ← Real.rpow_mul hnpos.le] at h
    norm_num at h
    linarith
  · have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ M+E+1)
      (show (M:ℝ)+E+1 ≤ 3*(n:ℝ)^(1/4:ℝ) by linarith) 96
    rwa [mul_pow, ← Real.rpow_natCast ((n:ℝ)^(1/4:ℝ)) 96, ← Real.rpow_mul hnpos.le,
      show (1/4:ℝ)*(96:ℕ) = 24 by norm_num] at h

/-- One batch exponent works for every fixed coefficient. The work input includes generation,
the final reversal of the bytecode, and the interpreter. The conclusion accounts for the
framed word decoder and the factor of two for native tape steps as well. -/
theorem eventually_private_budget (D : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r M E w : ℕ,
      1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) →
      0 < w → w ≤ n → ∀ (payload : List Bool) (work : ℕ),
      payload.length ≤ A*((M+1)^2+E+1)*(logWidth r n+1)^D →
      work ≤ A*(M+E+1)^96*(logWidth r n+1)^D →
      (CompactFrame.pack w payload).length ≤ width n (1/2) ∧
      2*(3*((CompactFrame.pack w payload).length*w)+work) ≤ n^25 := by
  obtain ⟨ω,hω,hp⟩ := exists_polylog_budget D (by norm_num : (0:ℝ) < 1/100)
  refine ⟨ω,hω,fun A => ?_⟩
  let c : ℝ := A*2^D
  have hs := eventually_rpow_gap (by norm_num : (2/5:ℝ)+1/100 < 1/2) (12*c+1)
  have ht := eventually_rpow_gap (by norm_num : (24:ℝ)+1/100 < 25) (6+2*c*3^96)
  filter_upwards [hp,hs,ht,eventually_ge_atTop 1] with n hp hs ht hn
  intro r M E w hr hrω hM hE hw hwn payload work hpayload hwork
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  have hl : (1:ℝ) ≤ logWidth r n := by exact_mod_cast logWidth_pos hn hr
  have hlog : ((logWidth r n:ℝ)+1)^D ≤ 2^D*(n:ℝ)^(1/100:ℝ) := by
    calc _ ≤ (2*(logWidth r n:ℝ))^D := pow_le_pow_left₀ (by positivity) (by linarith) _
         _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hp r hr hrω) (by positivity)
  obtain ⟨hcompact,hrun⟩ := compact_scale hn hM hE
  have hpl : (payload.length:ℝ) ≤ (A:ℝ)*(((M:ℝ)+1)^2+E+1)*((logWidth r n:ℝ)+1)^D := by
    exact_mod_cast hpayload
  have hc : (payload.length:ℝ) ≤ 6*c*(n:ℝ)^((2/5:ℝ)+1/100) := by
    calc _ ≤ (A:ℝ)*(6*(n:ℝ)^(2/5:ℝ))*(2^D*(n:ℝ)^(1/100:ℝ)) := hpl.trans (by gcongr)
         _ = _ := by rw [Real.rpow_add hnpos]; dsimp [c]; ring
  have hwds : (CompactFrame.pack w payload).length ≤ width n (1/2) := by
    apply (packed_words_le_framed hw payload).trans (Nat.le_floor ?_)
    push_cast
    have h1 := Real.one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 2/5+1/100)
    linarith only [hc,hs,h1]
  refine ⟨hwds,?_⟩
  have hwds' : (CompactFrame.pack w payload).length ≤ n := by
    apply hwds.trans
    have := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/2:ℝ) ≤ 1))
    simpa only [width, Real.rpow_one, Nat.floor_natCast] using this
  have hwl : (work:ℝ) ≤ (A:ℝ)*((M:ℝ)+E+1)^96*((logWidth r n:ℝ)+1)^D := by exact_mod_cast hwork
  have hc' : (work:ℝ) ≤ c*3^96*(n:ℝ)^((24:ℝ)+1/100) := by
    calc _ ≤ (A:ℝ)*(3^96*(n:ℝ)^(24:ℝ))*(2^D*(n:ℝ)^(1/100:ℝ)) := hwl.trans (by gcongr)
         _ = _ := by rw [Real.rpow_add hnpos]; dsimp [c]; ring
  have hwords : ((CompactFrame.pack w payload).length:ℝ)*w ≤ (n:ℝ)^((24:ℝ)+1/100) := by
    calc _ ≤ (n:ℝ)^2 := by rw [pow_two]; exact mul_le_mul (Nat.cast_le.mpr hwds')
                                                (Nat.cast_le.mpr hwn) (by positivity) (by positivity)
         _ ≤ _ := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  rw [show (25:ℝ) = (25:ℕ) by norm_num, Real.rpow_natCast] at ht
  exact_mod_cast (show (2:ℝ)*(3*(((CompactFrame.pack w payload).length:ℝ)*w)+work) ≤ (n:ℝ)^25 by
    linarith only [ht,hwords,hc'])

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACompactPacketSeed

/-! # Private initialization of the external values from a typed sparse packet

The actual external bits are kept in a private stack during translation of the
metadata. A fixed linear sweep prepares deterministic literal instructions for
the interpreter without transmitting those instructions on the burst.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactPacket

open CellMacro CellMacro.Generator VPVNP.RAMTape

/-- One additional private stack holds the typed packet and then the reversed boundary bits. -/
abbrev Port := IO ⊕ Unit

/-- State of the four exposed stacks during private packet preparation. -/
def bank (r e o spare : List Bool) : Stacks Port := Sum.elim (io r e o) (fun _ => spare)

/-- The bit stack decoded by the input loader. -/
abbrev row : Port := .inl .row
/-- Lexical environment or temporarily the translated command list. -/
abbrev env : Port := .inl .env
/-- The reversed stream under construction. -/
abbrev out : Port := .inl .out
/-- Temporary stack privately reused after translation. -/
abbrev scratch : Port := .inr ()

private theorem updateSpare (r e o z v : List Bool) : Function.update (bank r e o z) scratch v =
    bank r e o v := by funext k; cases k <;> simp [scratch,bank]
private theorem updateOut (r e o z v : List Bool) : Function.update (bank r e o z) out v =
    bank r e v z := by
  funext k; cases k with
  | inr u => simp [out,bank]
  | inl j => cases j <;> simp [out,bank,io]

private def emitBit (b : Bool) := (Routine.push out false).followedBy (Routine.push out b)

/-- Emit the reverse binary stream for the remaining literal instructions, paying one pop
and two pushes per input bit. -/
def emitLiterals : FiniteRoutine Port := .ofRoutine
  (Routine.popLoop scratch (fun _ => true) (emitBit false) (emitBit true))

private theorem emitBit_run (b : Bool) (r e o z : List Bool) :
    (emitBit b).Runs 2 (bank r e o z) (bank r e (b::false::o) z) := by
  have h := Routine.runs_push out false (bank r e o z)
  rw [updateOut] at h
  have h' := Routine.runs_push out b (bank r e (false::o) z)
  rw [updateOut] at h'
  exact h.followedBy h'

private theorem emit_run (r e : List Bool) (z o : List Bool) :
    emitLiterals.Runs (3*z.length+1) (bank r e o z)
      (bank r e ((stream (z.map Op.literal)).reverse ++ o) []) := by
  induction z generalizing o with
  | nil => exact Routine.Runs.popLoop_empty scratch (fun _ => true) (emitBit false) (emitBit true) rfl
  | cons b z ih =>
    have h : (stream ((b::z).map Op.literal)).reverse ++ o =
        (stream (z.map Op.literal)).reverse ++ b::false::o := by
      simp [stream,Op.bits,List.append_assoc]
    rw [h,show 3*(b::z).length+1 = 1+2+(3*z.length+1) by simp; omega]
    apply Routine.Runs.popLoop_continue scratch (fun _ => true) (emitBit false) (emitBit true) (b := b) (hstack := rfl) (hrep := rfl) _ (ih _)
    rw [updateSpare]
    cases b <;> exact emitBit_run _ _ _ _ _

/-- Both source-order recovery and literal emission are local to the private machine. -/
def seed : Fragment Port := Fragment.plain
  ((VPVNP.EvaluatorRadixDivision.reverseOnto row scratch).followedBy emitLiterals)

/-- Seeding costs five private stack steps per real external bit plus two terminating pops. -/
theorem seed_run (ext description acc : List Bool) :
    seed.Runs (5*ext.length+2) (bank ext description acc [])
      (bank [] description ((stream (ext.reverse.map Op.literal)).reverse ++ acc) []) := by
  have rev := VPVNP.EvaluatorRadixDivision.reverseOnto_runs (src := row) (dst := scratch)
    (by decide) (bank ext description acc []) (bank [] description acc ext.reverse) rfl (by simp [bank,row,scratch,io])
    (by intro k a b; cases k with
        | inl j => cases j <;> simp_all [bank,row,io]
        | inr u => cases u; exact (b rfl).elim)
  have fill := emit_run [] description ext.reverse acc
  rw [List.length_reverse] at fill
  change (VPVNP.EvaluatorRadixDivision.reverseOnto row scratch).Runs (2*ext.length+1) _ _ at rev
  rw [show 5*ext.length+2 = (2*ext.length+1)+(3*ext.length+1) by omega]
  exact Fragment.runs_plain (rev.followedBy fill)

end RoutingISA.CompactPacket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankRecords

/-! # Origin and terminal descriptors assembled from the public words

The generated ports use the computed row addresses. Each row has one suffix
zero check. On the unique padded bank the whole generated list checks exactly
the local predicate of the physical network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open Crossing.Profile Crossing.Profile.Cell CellSparse
open scoped Classical

variable {D A : ℕ} (b : ℕ)

/-- Reconstruct the strided port from its publicly computed base and fixed lane count. -/
def readPort (words : Header D A → ℕ) (r : Slice D A) : Port :=
  ⟨words (.inr (r,.base)),lanes b r,1⟩

/-- The zero-padding command uses the two generated padding columns. -/
def readPadding (words : Header D A → ℕ) (r : Slice D A) : Record :=
  .zero 1 (words (.inr (r,.padWidth))) ⟨words (.inr (r,.padBase)),0,1⟩

/-- Enumerate the fixed rows of one sparse header in public template order. -/
noncomputable def allRows {R : Type*} [Fintype R] (f : R → Record) : List Record :=
  List.ofFn fun i : Fin (Fintype.card R) => f ((Fintype.equivFin R).symm i)

private theorem allRows_valid {R : Type*} [Fintype R] (f : R → Record) (P : Record → Prop) :
    (∀ t ∈ allRows f, P t) ↔ ∀ r, P (f r) := by
  simp only [allRows,List.forall_mem_ofFn_iff]
  constructor
  · intro h r
    simpa using h (Fintype.equivFin R r)
  · exact fun h i => h _

/-- The origin reads one route-free profile header and compares each selector spoke
with its reference spoke. One further row per spoke checks the bank padding. -/
noncomputable def originList (words : Header D A → ℕ) (first : Fin D × Bool) : List Record :=
  originRecords (words (.inl none)) (fun t => words (.inl (some t))) first
    (fun u => readPort b words (.inl u)) ++ allRows (fun u => readPadding words (.inl u))

/-- Each terminal needs one histogram routing record and one zero record per row. -/
noncomputable def terminalList (words : Header D A → ℕ) : List Record :=
  terminalRecord (words (.inl none)) b (fun t => words (.inl (some t))) (readPort b words (.inr (.inl ())))
    (readPort b words (.inr (.inr (.inl ())))) (fun t => readPort b words (.inr (.inr (.inr t)))) ::
      allRows (fun u => readPadding words (.inr u))

/-- The record count at an origin is independent of its matched multiplicity. -/
theorem originList_length (words : Header D A → ℕ) (first : Fin D × Bool) :
    (originList b words first).length = 1+2*Fintype.card (Fin D × Bool) := by
  simp only [originList,originRecords,allRows,List.length_append,List.length_cons,List.length_ofFn]
  omega

/-- Terminal record multiplicity depends only on the alphabet of the paid identity. -/
theorem terminalList_length (words : Header D A → ℕ) : (terminalList b words).length = A+3 := by
  simp [terminalList,allRows]; omega

variable (j : ℕ) (p : Fin A → ℕ)

/-- The compiled public words supply the exact origin ports used by the assignment layout. -/
theorem origin_port (r : Fin D × Bool) :
    readPort b (headerWord b (fun i => i.elim j p)) (.inl r) =
      (originLayout (Fin D × Bool) j A).port r := by
  unfold readPort
  rw [origin_word]
  simp [sliceRead,address,BankLayout.port,lanes,originLayout]

/-- The generated zero record constrains precisely the unused origin suffix. -/
theorem origin_padding (r : Fin D × Bool) :
    readPadding (headerWord b (fun i => i.elim j p)) (.inl r) =
      padding (originLayout (Fin D × Bool) j A) r := by
  unfold readPadding
  rw [origin_word,origin_word]
  rfl

/-- The compiled public words give the exact selector, original, and feeder ports. -/
theorem terminal_port (hp : ∑ a, p a = j) (r : Unit ⊕ Unit ⊕ Fin A) :
    readPort b (headerWord (D := D) b (fun i => i.elim j p)) (.inr r) = (terminalLayout j b p).port r := by
  unfold readPort
  rw [terminal_word b j p hp]
  rcases r with _ | _ | _ <;> simp [sliceRead,address,BankLayout.port,lanes,terminalLayout]

/-- At each terminal the two emitted words constrain precisely the unused suffix. -/
theorem terminal_padding (hp : ∑ a, p a = j) (r : Unit ⊕ Unit ⊕ Fin A) :
    readPadding (headerWord (D := D) b (fun i => i.elim j p)) (.inr r) = padding (terminalLayout j b p) r := by
  unfold readPadding
  rw [terminal_word b j p hp,terminal_word b j p hp]
  rfl

/-- The generated origin records on the padded physical bits test exactly the source
profile's common selector and attained histogram. -/
theorem originList_exact (first : Fin D × Bool) (boxes : List (List Factor))
    (s : (Fin D × Bool) → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
    let L := originLayout (Fin D × Bool) j A
    let bank := paddedBank L (fun u i k => finTwoEquiv (s u i k))
    (∀ r ∈ originList b (headerWord b (fun i => i.elim j p)) first, r.Valid boxes bank) ↔ originTest first p s := by
  intro L bank
  rw [originList,List.forall_mem_append,allRows_valid]
  have hpad (u : Fin D × Bool) : (readPadding (headerWord b (fun i => i.elim j p)) (.inl u)).Valid boxes bank := by
    rw [origin_padding]; exact padded_valid _ _ _ _
  rw [and_iff_left hpad]
  have hports : (fun u => readPort b (headerWord b (fun i => i.elim j p)) (.inl u)) = L.port :=
    funext (origin_port b j p)
  rw [hports]
  change (∀ r ∈ originRecords j p first L.port, r.Valid boxes bank) ↔ _
  rw [origin_records_iff]
  have he : (fun u => selector (A := A) (j := j) bank (L.port u)) = s := by
    funext u i k
    exact (congrArg finTwoEquiv.symm (padded_read L _ u i k)).trans (finTwoEquiv.symm_apply_apply _)
  rw [he]

/-- The generated terminal records check precisely the private order-preserving feeder
routing of the physical profile table. Every padded bit is fixed by the zero rows. -/
theorem terminalList_exact (hp : ∑ a, p a = j) (boxes : List (List Factor))
    (s : Fin j → Fin (Nat.clog 2 A) → Fin 2) (f : ∀ a, Fin (p a) → Fin b → Bool)
    (x : Fin (j*b) → Bool) :
    let L := terminalLayout j b p
    let bank := paddedBank L (terminalData p s f x)
    (∀ r ∈ terminalList b (headerWord (D := D) b (fun i => i.elim j p)), r.Valid boxes bank) ↔ terminalTest p s f x := by
  intro L bank
  rw [terminalList,List.forall_mem_cons,allRows_valid]
  have hpad (r : Unit ⊕ Unit ⊕ Fin A) :
      (readPadding (headerWord (D := D) b (fun i => i.elim j p)) (.inr r)).Valid boxes bank := by
    rw [terminal_padding b j p hp]; exact padded_valid _ _ _ _
  rw [and_iff_left hpad]
  simp only [terminal_port b j p hp]
  change profileValid bank j (L.port (.inl ())) (Nat.clog 2 A) (List.ofFn p)
    (routes A b (L.port (.inr (.inl ()))) (fun a => L.port (.inr (.inr a)))) ↔ _
  rw [terminal_record_iff]
  have hs : selector (A := A) (j := j) bank (L.port (.inl ())) = s := by
    funext i k
    exact (congrArg finTwoEquiv.symm (padded_read L _ (.inl ()) i k)).trans (finTwoEquiv.symm_apply_apply _)
  have hf : feeders (b := b) p bank (fun a => L.port (.inr (.inr a))) = f := by
    funext a i k
    exact padded_read L _ (.inr (.inr a)) i k
  have hx : external (j := j) (b := b) bank (L.port (.inr (.inl ()))) = x := by
    apply blocks.injective
    funext i k
    rw [external,Equiv.apply_symm_apply]
    exact padded_read L _ (.inr (.inl ())) i k
  rw [hs,hf,hx]

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACompactWriteBits

/-! # Individual bits of the packed cell descriptor

Even positions before the terminator contain one tags, and odd positions hold
the payload bits. At and beyond the terminator the stream is all zero. Reading
a bit by its word quotient and little-endian remainder gives this same stream.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactFrame

open VPVNP.BurstRAM

/-- The infinite zero extension of the terminated bit frame. -/
def letter (xs : List Bool) (j : ℕ) : Bool := (frameBits xs)[j]?.getD false

/-- The word containing bit address `j`, with zero beyond the packed array. -/
def atWord (w : ℕ) (xs : List Bool) (j : ℕ) : Word w := ((pack w xs)[j/w]?).getD 0

private theorem letter_cons (b : Bool) (xs : List Bool) (j : ℕ) :
    letter (b :: xs) (j+2) = letter xs j := rfl

/-- Each payload digit starts with a one tag. -/
theorem letter_tag (xs : List Bool) {i : ℕ} (hi : i < xs.length) : letter xs (2*i) = true := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons b xs ih =>
    cases i with
    | zero => rfl
    | succ i => rw [Nat.mul_succ, letter_cons, ih (by simpa using hi)]

/-- Immediately after its tag comes the original payload digit. -/
theorem letter_data (xs : List Bool) {i : ℕ} (hi : i < xs.length) : letter xs (2*i+1) = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons b xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [show 2*(i+1)+1 = (2*i+1)+2 by omega, letter_cons]
      exact ih (by simpa using hi)

/-- The terminator and all remaining positions are zero. -/
theorem letter_end (xs : List Bool) {j : ℕ} (hj : 2*xs.length ≤ j) : letter xs j = false := by
  induction xs generalizing j with
  | nil => cases j <;> rfl
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ] at hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k+2 := ⟨j-2, by omega⟩
    exact (letter_cons b xs k).trans (ih (by omega))

private theorem input_bit {w : ℕ} (words : List (Word w)) (row col : ℕ) (hc : col < w) :
    (TeamPrivateCall.inputBits words)[row*w+col]?.getD false = (words[row]?.getD 0).val.testBit col := by
  induction words generalizing row with
  | nil => simp [TeamPrivateCall.inputBits]
  | cons x xs ih =>
    change ((List.ofFn (fun i : Fin w => x.val.testBit i.val)) ++ TeamPrivateCall.inputBits xs)[row*w+col]?.getD false = _
    cases row with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem?_cons_zero, Option.getD_some]
      rw [List.getElem?_append_left (by simpa using hc)]
      simp [hc]
    | succ row =>
      rw [Nat.succ_mul, List.getElem?_append_right (by simp; omega), List.length_ofFn,
        show row*w+w+col-w = row*w+col by omega]
      exact ih row

private theorem padded_letter (xs : List Bool) (pad j : ℕ) :
    (frameBits xs ++ List.replicate pad false)[j]?.getD false = letter xs j := by
  by_cases h : j < (frameBits xs).length
  · exact congrArg (fun o => o.getD false) (List.getElem?_append_left h)
  · have hz : (frameBits xs)[j]? = none := List.getElem?_eq_none (by omega)
    rw [List.getElem?_append_right (by omega), letter, hz, List.getElem?_replicate]
    split <;> rfl

/-- Row and lane addressing reads the corresponding position of the original frame. -/
theorem packed_word_bit {w : ℕ} (hw : 0 < w) (xs : List Bool) (row col : ℕ) (hc : col < w) :
    (((pack w xs)[row]?).getD 0).val.testBit col = letter xs (row*w+col) := by
  rw [← input_bit _ row col hc, inputBits_pack hw, padded_letter]

/-- Quotient and remainder select the actual word and the little-endian lane. -/
theorem atWord_bit {w : ℕ} (hw : 0 < w) (xs : List Bool) (j : ℕ) :
    (atWord w xs j).val.testBit (j%w) = letter xs j := by
  rw [atWord, packed_word_bit hw xs (j/w) (j%w) (Nat.mod_lt j hw),
    Nat.mul_comm (j/w), Nat.div_add_mod]

/-- The packed interval includes the word holding the terminator, even at a word boundary. -/
theorem wordCount_terminator {w : ℕ} (hw : 0 < w) (xs : List Bool) :
    wordCount w xs = (2*xs.length)/w + 1 := by
  unfold wordCount
  rw [show 2*xs.length+1+w-1 = 2*xs.length+w by omega, Nat.add_div_right _ hw]

/-- Every data and tag position, as well as the terminator, has a word in the array. -/
theorem word_in_range {w : ℕ} (hw : 0 < w) (xs : List Bool) (j : ℕ) (hj : j ≤ 2*xs.length) :
    j/w < (pack w xs).length := by
  rw [length_pack, ← wordCount, wordCount_terminator hw]
  exact Nat.lt_succ_of_le (Nat.div_le_div_right hj)

/-- No high bits of the final word need writing. At a word boundary this says
the entire last word, containing the terminator and padding, is zero. -/
theorem last_partial {w : ℕ} (hw : 0 < w) (xs : List Bool) :
    (atWord w xs (2*xs.length)).val % 2^(2*xs.length%w) = (atWord w xs (2*xs.length)).val := by
  apply Nat.mod_eq_of_lt
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases lane : i < w
  · rw [atWord, packed_word_bit hw xs _ _ lane]
    apply letter_end
    have h := Nat.div_add_mod (2*xs.length) w
    rw [Nat.mul_comm] at h
    omega
  · apply Nat.testBit_lt_two_pow
    exact (atWord w xs (2*xs.length)).isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

end RoutingISA.CompactFrame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverProductPlacementFrame

/-! # Moving a row of product-tile addresses

For a fixed finite Hecke motion in each factor, a fixed permutation rewires the
factor inputs. Each factor computes the carry from its finite relative-type table
and the modular correction. A second variable deck operand translates each
result on the left, as in the product pack law.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

/-- The concatenated address wires of the surface factors. -/
abbrev ProductSlots (q l : ℕ) := Fin q × Slots (width l)

/-- The canonical simultaneous address of a tuple of deck elements. -/
def productWires {q : ℕ} (l : ℕ) (x : Fin q → Deck l) : ProductSlots q l → Bool :=
  fun j => deckWires l (x j.1) j.2

/-- The product-tile output of a common pack motion with a specified permutation,
displacement table per factor, and independently supplied left translations. -/
noncomputable def translatedProductPlacement {q a d : ℕ}
    {g : Fin q → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) (hd : 1 ≤ d)
    (perm : Equiv.Perm (Fin q)) (offset : Fin q → Deck (1+2*a) → Deck (d+2*a))
    (shift : Fin q → Deck (d+2*a)) (x : Fin q → Deck (d+2*a+2*a)) : Fin q → Deck (d+2*a) :=
  fun i => shift i * Cover.Frame.placedTile (hg i) hd (offset i) (x (perm i))

/-- A genuine geometric table, built from the representative frame in each
factor, produces the carries of the moved frames. The left translations are
integral representatives of the output deck labels. -/
theorem translatedProductPlacement_geometric {q a d : ℕ} {g : Fin q → Cover.Frame.SL}
    (hg : ∀ i, Cover.Frame.Clears (g i) a) (hd : 1 ≤ d) (perm : Equiv.Perm (Fin q))
    (relative : Fin q → Cover.Frame.SL) (shift x : Fin q → gamma 1) :
    translatedProductPlacement hg hd perm
      (fun i low => (Cover.Frame.frameCarry (Cover.Frame.movedLowFrame (g i) low (relative (perm i))) :
        Deck (d+2*a))) (fun i => (shift i : Deck (d+2*a))) (fun i => (x i : Deck (d+2*a+2*a))) =
      fun i => (Cover.Frame.frameCarry (gammaSL 1 (shift i) *
        (g i * (gammaSL 1 (x (perm i)) * relative (perm i)))) : Deck (d+2*a)) := by
  funext i
  rw [Cover.Frame.frameCarry_translate, QuotientGroup.mk_mul, Cover.Frame.moved_carry_eq (hg i) hd]
  rfl

/-- Shared polynomial-size circuits for translated product placements. The
same bound works for every permutation, displacement table and input tuple. -/
theorem translatedProductPlacement_frames {q a : ℕ} {g : Fin q → Cover.Frame.SL}
    (hg : ∀ i, Cover.Frame.Clears (g i) a) :
    ∃ C e : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (perm : Equiv.Perm (Fin q))
      (offset : Fin q → Deck (1+2*a) → Deck (d+2*a)),
      ∃ f : Frame (ProductSlots q (d+2*a) ⊕ ProductSlots q (d+2*a+2*a)) (ProductSlots q (d+2*a)),
      f.size ≤ C*(d+1)^e ∧ ∀ shift x,
        f.eval (Sum.elim (productWires _ shift) (productWires _ x)) =
          productWires _ (translatedProductPlacement hg hd perm offset shift x) := by
  classical
  choose M m hM using fun i => placedTile_frames (hg i)
  obtain ⟨U,u,hU⟩ := deckMul_frames
  let P := ∑ i, M i
  let e := Finset.univ.sup m
  let out : TimeBound := TimeBound.variable + .const (2*a)
  let bound : TimeBound := 1 + .const q * (.const P * TimeBound.variable^e + .const U * out^u)
  obtain ⟨C,k,_,_,hb⟩ := bound.growth
  refine ⟨C,k,?_⟩
  intro d hd perm offset
  let l := d+2*a
  let z := l+2*a
  let X := ProductSlots q l ⊕ ProductSlots q z
  choose place hp he using fun i => hM i d hd (offset i)
  obtain ⟨mul,hm,hmul⟩ := hU l
  let shiftInput (i : Fin q) : Frame X (Slots (width l)) := Frame.initial (fun j => .inl (i,j))
  let permInput (i : Fin q) : Frame X (Slots (width z)) := Frame.initial (fun j => .inr (perm i,j))
  let lane (i : Fin q) := mul.subst (Crossing.parallelFrame (shiftInput i) ((place i).subst (permInput i)))
  obtain ⟨p,hs,heval⟩ := Crossing.exists_parallelFrames lane
  refine ⟨p.select (fun j => ⟨j.1,j.2⟩), ?_, ?_⟩
  · have hm' (i : Fin q) : M i ≤ P := Finset.single_le_sum (f := M)
        (fun j _ => Nat.zero_le (M j)) (Finset.mem_univ i)
    have hlane (i : Fin q) : (lane i).size ≤ P*(d+1)^e + U*(l+1)^u := by
      simp only [lane,shiftInput,permInput,Frame.subst_size,Crossing.parallelFrame_size,
        Frame.initial_size,zero_add]
      exact Nat.add_le_add ((hp i).trans (Nat.mul_le_mul (hm' i)
        (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ i))))) hm
    have hs' := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hlane i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs'
    have ho : out.eval (d+1) = l+1 := by simp [out,l]; omega
    have hb' := hb (d+1) (by omega)
    simp only [bound,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,TimeBound.eval_pow,
      TimeBound.eval_variable,TimeBound.eval_numeral,ho] at hb'
    exact (hs.trans (Nat.add_le_add_left hs' 1)).trans hb'
  · intro shift x
    let input := Sum.elim (productWires _ shift) (productWires _ x)
    funext ⟨i,j⟩
    rw [Frame.select_eval,heval]
    have hi : (permInput i).eval input = deckWires z (x (perm i)) :=
      funext fun b => by simp [permInput,input,productWires,z,l]
    have ha : (Crossing.parallelFrame (shiftInput i) ((place i).subst (permInput i))).eval input =
        Sum.elim (deckWires l (shift i)) (deckWires l (Cover.Frame.placedTile (hg i) hd (offset i) (x (perm i)))) := by
      funext b
      cases b with
      | inl b => simp [shiftInput,input,productWires,l]
      | inr b =>
        rw [Crossing.parallelFrame_eval_inr,Frame.subst_eval,hi,Sum.elim_inr]
        exact congrFun (he i (x (perm i))) b
    change (mul.subst _).eval input j = _
    rw [Frame.subst_eval,ha]
    exact congrFun (hmul _ _) j

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end
