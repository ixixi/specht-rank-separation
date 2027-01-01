module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0038
public import OAI.Computability.BorderVNP.PlaneProof.S0037
public import OAI.Computability.BorderVNP.PlaneProof.S0028

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ParseBooleanNetwork

/-! # Weighted Boolean verifiers as bounded-degree bit networks

The network sums over each original guess once. The checks fix the two constant
wires and all intermediate gate values, and the chains fix every copy bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.BooleanLayout

open VPVNP.BooleanTranscript
open scoped Classical

variable {X W J : Type} {s : ℕ} [Fintype X] [Fintype W] [Fintype J]

/-- The physical layout of the verifier and its unary weights. -/
noncomputable def layout (c : Circuit (X ⊕ W) s) (weighted : J → W) :
    Layout X (Hidden W s) (Tests J s) := Layout.ofArguments arity (args c weighted)

private theorem sum_split {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (f : (α ⊕ β → Bool) → R) :
    ∑ z, f z = ∑ a : α → Bool, ∑ b : β → Bool, f (Sum.elim a b) := by
  rw [← (Equiv.sumArrowEquivProdArrow α β Bool).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem sum_split_with {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    [Fintype (α ⊕ β → Bool)] [Fintype (α → Bool)] [Fintype (β → Bool)]
    (f : (α ⊕ β → Bool) → R) :
    ∑ z, f z = ∑ a : α → Bool, ∑ b : β → Bool, f (Sum.elim a b) := by
  convert (sum_split f) using 1
  · apply Finset.sum_congr (Finset.ext fun z => by simp)
    intros; rfl
  · apply Finset.sum_congr (Finset.ext fun a => by simp)
    intro a _
    apply Finset.sum_congr (Finset.ext fun b => by simp)
    intros; rfl

variable (c : Circuit (X ⊕ W) s) (weighted : J → W)

/-- Each accepted original guess contributes its product of unary weights. -/
theorem value_eq {R : Type*} [CommSemiring R] (weight : J → Bool → R) (x : X → Bool) :
    (layout c weighted).network.value ((layout c weighted).tables (factor c weight))
        (fun i _ => x i) =
      ∑ w : W → Bool, if c.eval (Sum.elim x w) then ∏ j, weight j (w (weighted j)) else 0 := by
  refine ((layout c weighted).network_value (factor c weight) x).trans ?_
  trans ∑ h : Hidden W s → Bool, ∏ t, factor c weight t (Sum.elim x h ∘ args c weighted t)
  · unfold Layout.contract
    apply Finset.sum_congr (Finset.ext fun h => by simp)
    intro h _
    apply Finset.prod_congr (Finset.ext fun t => by simp)
    intro t _
    rfl
  let contribution (h : Hidden W s → Bool) := ∏ t, factor c weight t
    (Sum.elim x h ∘ args c weighted t)
  refine (sum_split_with (α := W) (β := Fin s ⊕ Bool) contribution).trans ?_
  apply Finset.sum_congr (Finset.ext fun w => by simp)
  intro w _
  refine (sum_split_with (α := Fin s) (β := Bool) (fun h => contribution (Sum.elim w h))).trans ?_
  change (∑ v : Fin s → Bool, ∑ k : Bool → Bool, ∏ t, factor c weight t
    (assignment x w v k ∘ args c weighted t)) = _
  simp only [factors_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split <;> simp_all

/-- All vertices in the physical network have at most three incident endpoints. -/
theorem degree_bound (v : (layout c weighted).Site) :
    (Finset.univ.filter (fun e : (layout c weighted).Endpoint =>
      (layout c weighted).incident e = v)).card ≤ 3 := by
  have ht (t : Tests J s) : (layout c weighted).arity t ≤ 3 := by
    rcases t with i | t
    · exact le_rfl
    · exact Nat.le_add_right 1 2
  convert (layout c weighted).degree_le_three ht v using 2
  ext e
  simp

/-- Vertices, wires and external pins together have linear size. -/
theorem volume_bound :
    Fintype.card (layout c weighted).Site + Fintype.card (layout c weighted).Edge + Fintype.card X ≤
      20 * (Fintype.card X + Fintype.card W + Fintype.card J + s + 1) := by
  rw [Layout.volume_eq, Layout.uses_eq]
  change Fintype.card (Tests J s) + 3 * (∑ t : Tests J s, arity t) +
    3 * Fintype.card (X ⊕ Hidden W s) + Fintype.card X ≤ _
  simp [Tests, Hidden, arity, Fintype.sum_sum_type]
  omega

omit [Fintype X] [Fintype W] [Fintype J] in
/-- Every original table except the specified unary weight tables has Boolean entries. -/
theorem factor_zero_one {R : Type*} [CommSemiring R] (weight : J → Bool → R) (t : Tests J s)
    (h : ∀ j : J, t ≠ .inr (.inr (.inr j))) (z : Fin (arity t) → Bool) :
    factor c weight t z = 0 ∨ factor c weight t z = 1 := by
  rcases t with i | (b | (u | j))
  · simp only [factor]; split <;> simp
  · simp only [factor]; split <;> simp
  · simp only [factor]; split <;> simp
  · exact (h j rfl).elim

end ParseBatch.BooleanLayout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchLookupFrame

/-! # Shared Boolean circuit for simultaneous reads

The sort reads address bits followed by a table/read tag and a suffix. The
adjacent check reads these same physical wires after sorting. The optional
payload positions in the suffix may omit the request number and other tie breakers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup

open VPVNP.VerifierNetwork BorderVNP.ParseBatchSort

/-- Physical positions of the high field of a packed word. -/
def highPin (w : ℕ) : {a : ℕ} → Fin a → Fin (w+a)
  | 0, i => i.elim0
  | _+1, i => Fin.cases 0 (fun j => (highPin w j).succ) i

/-- Physical positions of the low field after skipping the high field. -/
def lowPin {w : ℕ} : (a : ℕ) → Fin w → Fin (w+a)
  | 0, j => j
  | a+1, j => (lowPin a j).succ

private theorem repack {w a : ℕ} (z : Fin (w+a) → Bool) :
    prepend (z ∘ highPin w) (z ∘ lowPin a) = z := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [prepend, highPin]
    · change (Fin.cons (α := fun _ => Bool) _ (prepend (fun j => z ((highPin w j).succ))
        (fun j => z ((lowPin a j).succ)))) j.succ = _
      rw [Fin.cons_succ]
      exact congrFun (ih (z ∘ Fin.succ)) j

/-- Decode a designated subset of the low-field pins after the address and tag. -/
def selectedPayload {p w : ℕ} (a : ℕ) (pick : Fin p → Fin w) (z : Fin ((w+1)+a) → Bool) :
    Fin p → Bool := fun j => z (lowPin a (pick j).succ)

/-- Reading the physical slice pins recovers the decoder used to prove lookup correctness. -/
theorem row_from_pins {a p w : ℕ} (pick : Fin p → Fin w) (z : Fin ((w+1)+a) → Bool) :
    fromWord w (selectedPayload a pick) z =
      ⟨value (z ∘ highPin (w+1)), z (lowPin a 0), selectedPayload a pick z⟩ := by
  let tag := z (lowPin a 0)
  let address := z ∘ highPin (w+1)
  let tail := fun j : Fin w => z (lowPin a j.succ)
  have hz : bits address tag tail = z := by
    have ht : Fin.cons tag tail = z ∘ lowPin a := by
      funext i; exact Fin.cases rfl (fun _ => rfl) i
    rw [bits, ht]
    exact repack z
  simpa only [hz] using fromWord_bits (selectedPayload a pick) address tag tail

variable {σ : Type*} [Fintype σ] {b a w p : ℕ}

/-- Sort and check all rows, selecting payload pins inside the low field. -/
noncomputable def lookupFrame (f : Frame σ (Pins b ((w+1)+a))) (pick : Fin p → Fin w) :
    Frame σ Unit :=
  adjacentFrame (phases b le_rfl f) (fun i j => (i, highPin (w+1) j))
    (fun i => (i, lowPin a 0)) (fun i j => (i, lowPin a (pick j).succ))

/-- The actual sorted circuit accepts exactly the prescribed table reads, in their original
positions. The only inputs are the table data and requests, including proposed values. -/
theorem lookupFrame_eval (f : Frame σ (Pins b ((w+1)+a))) (pick : Fin p → Fin w)
    (x : σ → Bool) (table : ℕ → Option (Fin p → Bool))
    (ht : TableSpec table (fun i => fromWord w (selectedPayload a pick) (fun j => f.eval x (i,j)))) :
    (lookupFrame f pick).eval x () = true ↔ ∀ i,
      table (value (fun j => f.eval x (i,highPin (w+1) j))) =
        some (fun j => f.eval x (i,lowPin a (pick j).succ)) := by
  rw [lookupFrame, adjacentFrame_eval]
  have hrows : pinRows (fun i j => (i, highPin (w+1) j)) (fun i => (i, lowPin a 0))
      (fun i j => (i, lowPin a (pick j).succ)) ((phases b le_rfl f).eval x) =
      fun i => fromWord w (selectedPayload a pick) (fun j => (phases b le_rfl f).eval x (i,j)) := by
    funext i
    rw [row_from_pins]
    rfl
  rw [hrows, checks_after_sort_iff f x w (selectedPayload a pick) table ht]
  simp only [row_from_pins, Function.comp_def]
  rfl

/-- Explicit gate cost of the complete sort, physical slice comparisons, and final conjunction. -/
theorem lookupFrame_size (f : Frame σ (Pins b ((w+1)+a))) (pick : Fin p → Fin w) :
    (lookupFrame f pick).size ≤ f.size + b^2 * (2^b*(24*((w+1)+a)+1)) +
      2^b*(10*(a+p)+11)+2 := by
  apply (adjacentFrame_size _ _ _ _).trans
  have h := phases_size b le_rfl f
  omega

end ParseBatchLookup

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchRawFormat

/-! # Field checks on the physical parse-record input pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP.VerifierNetwork BorderVNP.ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

private def operand (m g n w v : ℕ) : FormatWord → Fin w → Expr (BitSlot v)
  | .parent => rawWord w 0
  | .layer => rawWord w 1
  | .split => rawWord w 2
  | .left => rawWord w 3
  | .right => rawWord w 4
  | .position => rawWord w 5
  | .variables => constWord w m
  | .states => constWord w g
  | .layers => constWord w n
  | .zero => constWord w 0

private def pins (m g n : ℕ) :
    FormatPin (recordWidth m g n + 3) → Expr (BitSlot (recordWidth m g n))
  | .inl t => .input (.inl t)
  | .inr (f,i) => operand m g n _ _ f i

/-- Evaluate the range and padding tests on the actual guessed record, supplying the
bounds as constants and converting its six numerical fields to the working bit order. -/
def rawFormat (m g n : ℕ) : Expr (BitSlot (recordWidth m g n)) :=
  plugExpr (pins m g n) (formatExpr (recordWidth m g n+3))

/-- Acceptance of the physical expression is precisely successful canonical decoding. -/
theorem rawFormat_eval (m g n : ℕ) (z : BitSlot (recordWidth m g n) → Bool) :
    (rawFormat m g n).eval z = true ↔ ∃ t, unpack m g n (fieldsOfBits z) = some t := by
  let w := recordWidth m g n + 3
  let y (i : FormatPin w) := (pins m g n i).eval z
  have hmax : max m (max g n) < 2^w := by
    have h : max m (max g n) + 1 ≤ 2^recordWidth m g n := Nat.le_pow_clog (by decide) _
    exact (Nat.lt_of_succ_le h).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [w]; omega))
  have hf (f : FormatWord) : formatWord y f = wordValue z (operand m g n w _ f) := rfl
  have hz : formatWord y .zero = 0 := (hf _).trans (constWord_value z w 0 (by positivity))
  have hm : formatWord y .variables = m := (hf _).trans (constWord_value z w m (by omega))
  have hg : formatWord y .states = g := (hf _).trans (constWord_value z w g (by omega))
  have hn : formatWord y .layers = n := (hf _).trans (constWord_value z w n (by omega))
  have hw : recordWidth m g n ≤ w := by dsimp [w]; omega
  have hfields : fieldsFromPins y = fieldsOfBits z := by
    simp only [fieldsFromPins, hf, operand, rawWord_value hw, Fields.word]
    rfl
  rw [rawFormat, plugExpr_eval]
  exact (formatExpr_eval y hz).trans (by rw [hm, hg, hn, hfields])

/-- Physical bit selection and fixed bounds retain the original linear size estimate. -/
theorem rawFormat_size (m g n : ℕ) : (rawFormat m g n).size ≤ 165*(recordWidth m g n+3)+40 := by
  have hs (i : FormatPin (recordWidth m g n+3)) : (pins m g n i).size ≤ 1 := by
    rcases i with t | ⟨f,i⟩
    · exact le_rfl
    · cases f <;> simp [pins, operand, rawWord_size, constWord_size]
  exact (plugExpr_size _ _ le_rfl hs).trans (by simpa only [Nat.mul_one] using formatExpr_size _)

end ParseRecords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchChildWords

/-! # Address and label words emitted by a binary parse record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Three extra address bits suffice for all intermediate calculations on a whole tree. -/
def workingWidth (m g n : ℕ) := recordWidth m g n + 3

/-- The widened word range contains all input bounds and all addresses up to four
times the largest field bound. -/
theorem workingWidth_bound (m g n : ℕ) :
    4*max m (max g n) + 2 < 2 ^ workingWidth m g n := by
  have h : max m (max g n)+1 ≤ 2^recordWidth m g n :=
    Nat.le_pow_clog (by decide) _
  simp only [workingWidth, pow_add]
  omega

/-- Six most-significant-bit-first output words: left address, layer, state and then
right address, layer, state. These outputs are consumed only on a binary record. -/
def requestWordExpr (m g n u : ℕ) :
    Fin 6 → Fin (workingWidth m g n) → Expr (BitSlot (recordWidth m g n)) :=
  let w := workingWidth m g n
  let b := rawWord w 2
  ![constWord w (u+1), b, rawWord w 3,
    addWord (constWord w (u+2)) (doubleWord b),
    subWord (rawWord w 1) (incWord b), rawWord w 4]

/-- Mathematical payload of the six words from one binary production. -/
def requestValues {g n : ℕ} (u : ℕ) (d : Fin n) (b : Fin d.val) (i j : Fin g) : Fin 6 → ℕ :=
  ![u+1, b.val, i.val, u+2*(b.val+1), d.val-1-b.val, j.val]

/-- Every word of the two requests decodes to its unbounded natural number. In particular
no wrapping address or borrow changes a lookup in a valid block. -/
theorem requestWordExpr_eval {m g n : ℕ} (u : ℕ) (hu : u < 2*n)
    (a : Fin n) (h i j : Fin g) (b : Fin a.val)
    (z : BitSlot (recordWidth m g n) → Bool)
    (hz : fieldsOfBits z = pack (.inr ⟨a, h, b, i, j⟩ : GrammarLabel (Fin m × Bool) (Fin g) n))
    (k : Fin 6) :
    wordValue z (requestWordExpr m g n u k) = requestValues u a b i j k := by
  let w := workingWidth m g n
  have hh := workingWidth_bound m g n
  have ha := a.isLt
  have hb := b.isLt
  have hw : recordWidth m g n ≤ w := by dsimp [w, workingWidth]; omega
  have val (l : Fin 6) : wordValue z (rawWord w l) =
      (pack (.inr ⟨a,h,b,i,j⟩ : GrammarLabel (Fin m × Bool) (Fin g) n)).word l := by
    rw [rawWord_value hw, hz]
  have hsplit : wordValue z (rawWord w 2) = b.val := val 2
  have hlayer : wordValue z (rawWord w 1) = a.val := val 1
  have hdouble := doubleWord_value z (rawWord w 2) (by rw [hsplit]; dsimp [w]; omega)
  have hinc := incWord_value z (rawWord w 2) (by rw [hsplit]; dsimp [w]; omega)
  have hc := constWord_value z w (u+2) (by dsimp [w]; omega)
  have hadd := addWord_value z (constWord w (u+2)) (doubleWord (rawWord w 2))
    (by rw [hc, hdouble, hsplit]; dsimp [w]; omega)
  have hsub := subWord_value z (rawWord w 1) (incWord (rawWord w 2)) (by rw [hinc, hlayer, hsplit]; omega)
  fin_cases k
  · exact constWord_value z w _ (by dsimp [w]; omega)
  · exact val 2
  · exact val 3
  · change wordValue z (addWord (constWord w (u+2)) (doubleWord (rawWord w 2))) = u+2*(b.val+1)
    rw [hadd, hc, hdouble, hsplit]
    omega
  · change wordValue z (subWord (rawWord w 1) (incWord (rawWord w 2))) = a.val-1-b.val
    rw [hsub, hlayer, hinc, hsplit]
    omega
  · exact val 4

/-- Every request bit has quadratic formula size even if its ripple carry is copied.
There are six words of these bits per row. -/
theorem requestWordExpr_size (m g n u : ℕ) (k : Fin 6) (j : Fin (workingWidth m g n)) :
    (requestWordExpr m g n u k j).size ≤ 300*(workingWidth m g n+1)^2 := by
  let w := workingWidth m g n
  have raw (a : Fin 6) (i : Fin w) : ((rawWord (v := recordWidth m g n) w a i).size) ≤ 1 :=
    (rawWord_size ..).le
  have con (a : ℕ) (i : Fin w) : ((constWord w a i : Expr (BitSlot (recordWidth m g n))).size) ≤ 1 := le_rfl
  have inc (i : Fin w) : ((incWord (rawWord (v := recordWidth m g n) w 2) i).size) ≤ 16*w+22 :=
    sumWord_size_le true _ _ 1 (raw 2) (fun _ => le_rfl) i
  have hd (i : Fin w) : ((doubleWord (rawWord (v := recordWidth m g n) w 2) i).size) ≤ 1 :=
    doubleWord_size_le _ 1 (raw 2) i
  have hsum := sumWord_size_le false _ _ 1 (con (u+2)) hd j
  have hsub := subWord_size_le (rawWord w 1) (incWord (rawWord w 2)) (16*w+22)
    (fun i => (raw 1 i).trans (by omega)) inc j
  change _ ≤ 300*(w+1)^2
  fin_cases k
  · change 1 ≤ _; nlinarith
  · exact (raw 2 j).trans (by nlinarith)
  · exact (raw 3 j).trans (by nlinarith)
  · exact hsum.trans (by nlinarith)
  · exact hsub.trans (by nlinarith)
  · exact (raw 4 j).trans (by nlinarith)

end ParseRecords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchVerifierLeaves

/-!
# Circuit for the leaf check in Lemma 2.3

The free wires are the query and the guessed preorder record bits. Each sorting
lane selects just the tag, selected bit and position field of its record.
No bits are guessed for the padding or for the reference query array.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLeaves

open VPVNP VPVNP.VerifierNetwork BorderVNP.ParseRecords BorderVNP.ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

variable {m g n rows b : ℕ}

/-- Query bits followed by all guessed bits of the preorder records. -/
abbrev Inputs (m g n rows : ℕ) := Fin m ⊕ (Fin rows × BitSlot (recordWidth m g n))

private def rowExpr (m g n rows : ℕ) (i : Fin rows) :
    Fin (recordWidth m g n + 2) → Expr (Inputs m g n rows) :=
  Fin.cons (.input (.inr (i, .inl false)))
    (Fin.cons (.input (.inr (i, .inl true))) fun j => .input (.inr (i, .inr (5, j))))

private def queryExpr (g n rows : ℕ) (i : Fin m) :
    Fin (recordWidth m g n + 2) → Expr (Inputs m g n rows) :=
  Fin.cons (.const false) (Fin.cons (.input (.inl i)) fun j =>
    .const (RAMSerialization.wordBits _ ⟨i.val, position_lt g n i⟩ j))

private def dummyExpr (m g n rows : ℕ) :
    Fin (recordWidth m g n + 2) → Expr (Inputs m g n rows) :=
  fun j => .const (keyBits (m := m) g n none j)

private def prepare (m g n rows b : ℕ) :
    SortInputs b (recordWidth m g n + 2) → Expr (Inputs m g n rows)
  | .inl (i, j) => if h : i.val < rows then rowExpr m g n rows ⟨i.val,h⟩ j else dummyExpr m g n rows j
  | .inr (i, j) => if h : i.val < m then queryExpr g n rows ⟨i.val,h⟩ j else dummyExpr m g n rows j

/-- The shared-gate Boolean verifier for the leaf multiset. Its two sort arrays
are filled deterministically with record labels and the external query. -/
noncomputable def frame (m g n rows b : ℕ) : Frame (Inputs m g n rows) Unit :=
  (compareFrame b (recordWidth m g n + 2)).subst ((Frame.initial id).step (prepare m g n rows b))

/-- Canonical input values used to state the correspondence with typed records. -/
def inputBits (q : Fin m → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n) : Inputs m g n rows → Bool :=
  Sum.elim q (fun a => packBits (r a.1) a.2)

private theorem rowExpr_eval (q : Fin m → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n) (i : Fin rows) :
    (fun j => (rowExpr m g n rows i j).eval (inputBits q r)) = keyBits g n (terminal (r i)) := by
  funext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) j
  all_goals
    rcases hr : r i with ⟨a,v,bit⟩ | ⟨d,a,l,u,v⟩ <;>
      simp [rowExpr, StatementCircuit.Expr.eval, inputBits, hr, packBits, terminal, pack, keyBits,
        Fields.word, RAMSerialization.wordBits_zero]

private theorem queryExpr_eval (q : Fin m → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n) (i : Fin m) :
    (fun j => (queryExpr g n rows i j).eval (inputBits q r)) = keyBits g n (some (i, q i)) := by
  funext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) j <;>
    simp [queryExpr, StatementCircuit.Expr.eval, inputBits, keyBits]

private theorem prepare_left (q : Fin m → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n) (i : Fin (2^b)) :
    (fun j => (prepare m g n rows b (.inl (i,j))).eval (inputBits q r)) =
      keyBits g n (pad (terminal ∘ r) none i) := by
  by_cases h : i.val < rows
  · simpa only [prepare, h, ↓reduceDIte, pad, Function.comp_apply] using rowExpr_eval q r ⟨i.val,h⟩
  · simp [prepare, h, pad, dummyExpr, StatementCircuit.Expr.eval]

private theorem prepare_right (q : Fin m → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n) (i : Fin (2^b)) :
    (fun j => (prepare m g n rows b (.inr (i,j))).eval (inputBits q r)) =
      keyBits g n (pad (fun t => some (t, q t)) none i) := by
  by_cases h : i.val < m
  · simpa only [prepare, h, ↓reduceDIte, pad] using queryExpr_eval q r ⟨i.val,h⟩
  · simp [prepare, h, pad, dummyExpr, StatementCircuit.Expr.eval]

/-- On canonical preorder records the concrete Boolean circuit accepts exactly the
multiset of leaves requested by the external query, with all multiplicities. -/
theorem frame_eval (d : Fin n) (q : Fin m → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n)
    (hd : rows = 2*d.val+1) (hm : m = d.val+1) (hcap : rows ≤ 2^b) :
    (frame m g n rows b).eval (inputBits q r) () = true ↔
      Matches d (fun i => (i, q i)) (List.ofFn r) := by
  have hinput : (Frame.initial id).eval (inputBits q r) = inputBits q r := by
    funext t
    simp
  simp only [frame, Frame.subst_eval, compareFrame_eval, Frame.step_eval, hinput]
  simp_rw [prepare_left, prepare_right]
  exact padded_keys_iff d (fun i => (i, q i)) r hd hm hcap

/-- Arbitrary guessed bit strings that pass the format checks agree with the
canonical input. In particular, unused bits create no extra accepting encodings. -/
theorem frame_eval_of_unpacked (d : Fin n) (x : Inputs m g n rows → Bool)
    (r : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n)
    (hr : ∀ i, unpack m g n (fieldsOfBits (fun j => x (.inr (i,j)))) = some (r i))
    (hd : rows = 2*d.val+1) (hm : m = d.val+1) (hcap : rows ≤ 2^b) :
    (frame m g n rows b).eval x () = true ↔
      Matches d (fun i => (i, x (.inl i))) (List.ofFn r) := by
  have hx : x = inputBits (fun i => x (.inl i)) r := by
    funext i
    rcases i with t | ⟨i,j⟩
    · rfl
    · exact congrFun (unpack_bits_iff.mp (hr i)) j
  conv_lhs => rw [hx]
  exact frame_eval d _ r hd hm hcap

private theorem prepare_size (t : SortInputs b (recordWidth m g n + 2)) :
    (prepare m g n rows b t).size ≤ 1 := by
  rcases t with ⟨i,j⟩ | ⟨i,j⟩ <;> simp only [prepare] <;> split
  all_goals
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) j <;>
      simp [rowExpr, queryExpr, dummyExpr, StatementCircuit.Expr.size]

/-- Near-linear gate count at a power-of-two row bound. The additive cost is
the wiring of the two key blocks and the scan after sorting. -/
theorem frame_size (m g n rows b : ℕ) :
    let w := recordWidth m g n + 2
    (frame m g n rows b).size ≤ 2 * (b^2 * (2^b * (24*w+1))) + 12 * (2^b * w) + 2 := by
  let w := recordWidth m g n + 2
  have h := Frame.step_size_le (Frame.initial (id : Inputs m g n rows → Inputs m g n rows))
    (prepare m g n rows b) 1 (fun t => prepare_size t)
  simp only [Frame.initial_size, zero_add, mul_one, SortInputs, Pins, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin] at h
  have hs := compareFrame_size b w
  dsimp only
  rw [frame, Frame.subst_size]
  dsimp only [w] at hs
  omega

end ParseBatchLeaves

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchBitSum

/-! # Lemma 2.3's weighted contraction over the actual guessed record bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch

open MvPolynomial VPVNP VPVNP.ParseGrammar BorderVNP.ParseRecords
open scoped Classical

variable {m g n r : ℕ}

/-- The bit-guess domain for `r` fixed-size blocks, before imposing any range, child,
or leaf constraints. -/
abbrev Guess (m g n r : ℕ) (d : Fin n) :=
  Fin r → Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool

/-- All the range, structure, and leaf conditions at once. -/
def Accepted (d : Fin n) (h : Fin g) (x : Fin r → Fin m → Bool) (bs : Guess m g n r d) : Prop :=
  ∀ i, CheckedBits d h (x i) (bs i)

/-- Count uses of one parameter by comparing its canonical record bits with the guessed
record at every slot. Sorting the same keys and counting each run yields this count. -/
noncomputable def uses (d : Fin n) (bs : Guess m g n r d)
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) : ℕ :=
  ∑ i, (List.ofFn (bs i)).count (packBits t)

private theorem count_packed (rs : List (GrammarLabel (Fin m × Bool) (Fin g) n))
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    (rs.map packBits).count (packBits t) = (rs.map (fun z => Finsupp.single z (1 : ℕ))).sum t := by
  induction rs with
  | nil => simp
  | cons a rs ih =>
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.single_apply, ih,
      List.count_cons, beq_iff_eq, packBits_injective.eq_iff]
    omega

/-- The count obtained from the raw record bits agrees with the grammar's occurrence
histogram for every tuple of accepted parses. -/
theorem uses_treeBits (d : Fin n) (h : Fin g) (x : Fin r → Fin m → Bool)
    (p : ∀ i, ParseChoice (Fin g) d (x i)) (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    uses d (fun i => treeBits d h (p i).1) t = counts d h x p t := by
  rw [uses, counts, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ofFn_treeBits, count_packed, encode_histogram]

/-- A guessed batch is weighted by at most one unary polynomial factor for every
parameter and bit position in its total occurrence count. -/
noncomputable def bitWeight (d : Fin n) (bs : Guess m g n r d) :
    MvPolynomial (GrammarLabel (Fin m × Bool) (Fin g) n) ℤ :=
  ∏ t, ∏ j : Fin (Nat.clog 2 (r*(2*d.val+1)+1)),
    if (uses d bs t).testBit j.val then X t ^ (2^j.val) else 1

/-- Contracting all raw record bits, rejecting malformed guesses and applying the unary
count-bit factors, gives exactly the product of the queried coefficients over the integers. -/
theorem product_eq_bit_sum (d : Fin n) (h : Fin g) (x : Fin r → Fin m → Bool) :
    (∏ i, labelQuery d h (x i)) =
      ∑ bs : Guess m g n r d, if Accepted d h x bs then bitWeight d bs else 0 := by
  let e : (∀ i, ParseChoice (Fin g) d (x i)) ≃ {bs // Accepted d h x bs} :=
    (Equiv.piCongrRight fun i => queryBitsEquiv d h (x i)).trans Equiv.subtypePiEquivPi.symm
  rw [product_eq_binary_weights]
  calc
    _ = ∑ p, bitWeight d (e p).val := by
      refine Finset.sum_congr rfl fun p _ => ?_
      change _ = bitWeight d (fun i => treeBits d h (p i).1)
      simp only [bitWeight, uses_treeBits d h x p]
    _ = ∑ bs : {bs // Accepted d h x bs}, bitWeight d bs.val :=
      e.sum_comp (fun bs => bitWeight d bs.val)
    _ = ∑ bs : Guess m g n r d, if Accepted d h x bs then bitWeight d bs else 0 := by
      rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
      simp

end ParseBatch

end BorderVNP
end Computability
end OAI

end
