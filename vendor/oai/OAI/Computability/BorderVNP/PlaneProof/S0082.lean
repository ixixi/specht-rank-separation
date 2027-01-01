module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0074
public import OAI.Computability.BorderVNP.PlaneProof.S0058
public import OAI.Computability.BorderVNP.PlaneProof.S0073
public import OAI.Computability.BorderVNP.PlaneProof.S0075
public import Mathlib.Data.Nat.Size
public import OAI.Computability.BorderVNP.PlaneProof.S0072
public import OAI.Computability.BorderVNP.PlaneProof.S0000
public import OAI.Computability.BorderVNP.PlaneProof.S0007

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedStableOffsets

/-! # Stable weighted offsets restored to public row order

All source tags are zero. The expanded sort word therefore orders the address,
then the original ordinal, then the weight. Equal-address rows are strictly
ordered by the public ordinal. The exclusive scan is returned by a second sort.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0074 (restore)

namespace Stable

open ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork

variable {b k w : ℕ}

/-- Public rows of address and weight bits, including zero-width unused rows. -/
abbrev Input (b k w : ℕ) := Fin (2^b) × (Fin k ⊕ Fin w)

/-- Read one unsorted address word. -/
def key (x : Input b k w → Bool) (i : Fin (2^b)) := value fun j => x (i,.inl j)

/-- Read one unsorted weight word. -/
def weight (x : Input b k w → Bool) (i : Fin (2^b)) := value fun j => x (i,.inr j)

private def tagPin (p : Raw b k w) : Input b k w ⊕ Unit := match p.2 with
  | .inl j => .inl (p.1,.inl j)
  | .inr (.inl _) => .inr ()
  | .inr (.inr j) => .inl (p.1,.inr j)

private noncomputable def source (b k w : ℕ) : Frame (Input b k w) (Raw b k w) :=
  (((Frame.initial id).step (fun _ : Unit => .const false)).withInput).select tagPin

private theorem source_size (b k w : ℕ) : (source b k w).size ≤ 1 := by
  have hs := Frame.step_size_le (Frame.initial (id : Input b k w → _)) (fun _ : Unit => .const false) 1 (fun _ => le_rfl)
  simpa [source] using hs

private noncomputable def first (b k w : ℕ) : Frame (Input b k w) (Expanded b k w) :=
  (phases b le_rfl (expanded b k w)).subst (source b k w)

private noncomputable def totals (b k w : ℕ) : Frame (Expanded b k w) (Pins b w) :=
  PackedScan.offsetScan (addressWires b k w) (weightWires b k w) (2^b)

private noncomputable def ret (b k w : ℕ) : Frame (Input b k w) (Pins b (w+b)) :=
  ((totals b k w).withInput.select (fun ij : Pins b (w+b) =>
    prepend (fun j => Sum.inl (ij.1,ordinalPin k w j)) (fun j => Sum.inr (ij.1,j)) ij.2)).subst (first b k w)

/-- The exclusive same-bin wire offsets, in the original ordinal order. -/
noncomputable def frame (b k w : ℕ) : Frame (Input b k w) (Pins b w) :=
  (phases b le_rfl (ret b k w)).select fun ij => (ij.1,lowPin b ij.2)

/-- Two shared Batcher sorts and one segmented scan. -/
theorem frame_size (b k w : ℕ) : (frame b k w).size ≤ 1 + 2^b *
    (((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + w*(60*k+40*w+63) + b^2*(24*(w+b)+1)) := by
  have h₁ := expanded_size b k w
  have h₂ := phases_size b le_rfl (expanded b k w)
  have h₃ := PackedScan.offsetScan_size (addressWires b k w) (weightWires b k w) (2^b)
  have h₄ := phases_size b le_rfl (ret b k w)
  have h₅ := source_size b k w
  change (totals b k w).size ≤ _ at h₃
  simp only [ret, first, Frame.subst_size, Frame.select_size, Frame.withInput_size] at h₄
  simp only [frame, ret, first, Frame.select_size]
  nlinarith only [h₁,h₂,h₃,h₄,h₅]

private noncomputable def code (x : Input b k w → Bool) (i : Fin (2^b)) :=
  record (fun j => x (i,.inl j)) false ((numberWords b).symm i) (fun j => x (i,.inr j))

private theorem source_word (x : Input b k w → Bool) (i : Fin (2^b)) :
    rawWord ((source b k w).eval x) i = code x i := by
  simp [rawWord, source, code, isQuery, tagPin, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]

private theorem code_rank (x : Input b k w → Bool) (i : Fin (2^b)) :
    value (code x i) / 2^w = 2*key x i*2^b+i.val := by
  have h : value (code x i) = 2^w * (2*key x i*2^b+i.val) + weight x i := by
    simp only [code, record, bits, value_prepend, value, Fin.cons_zero, Fin.cons_succ,
      Bool.toNat_false, zero_mul, zero_add, value_encode, key, weight, pow_succ, pow_add]
    ring
  have hw : weight x i < 2^w := value_lt _
  rw [h, Nat.mul_add_div (Nat.two_pow_pos w), Nat.div_eq_of_lt hw, Nat.add_zero]

private theorem prefix_univ {n j : ℕ} (hj : j < n) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range j, f i) = ∑ i : Fin n, if i.val < j then f i.val else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else 0), ← Finset.sum_filter]
  have he : (Finset.range n).filter (· < j) = Finset.range j := by ext k; simp; omega
  rw [he]

/-- All earlier rows with the same input-dependent key contribute their width, with multiplicity.
Rows of width zero may occupy arbitrary holes in the public ordinal table. -/
theorem frame_value (x : Input b k w → Bool)
    (fits : ∀ a, bucket (key x) (weight x) a < 2^w) (i : Fin (2^b)) :
    value (fun j => (frame b k w).eval x (i,j)) =
      ∑ u : Fin (2^b), if key x u = key x i ∧ u < i then weight x u else 0 := by
  let s := (first b k w).eval x
  let y := (source b k w).eval x
  obtain ⟨π,hπ⟩ := phases_order (expanded b k w) y
  have wire (u j) : s (u,j) = code x (π u) j := by
    rw [show s (u,j) = (phases b le_rfl (expanded b k w)).eval y (u,j) from Frame.subst_eval _ _ _ _,
      hπ, expanded_eval, source_word]
  let ks := PackedScan.read s (addressWires b k w)
  let ws := PackedScan.read s (weightWires b k w)
  have hk (u : Fin (2^b)) : ks u.val = key x (π u) := by
    simp [ks, PackedScan.read, addressWires, Function.comp_def, wire, code, key]
  have hw (u : Fin (2^b)) : ws u.val = weight x (π u) := by
    simp [ws, PackedScan.read, weightWires, Function.comp_def, wire, code, weight]
  have rank : Monotone fun u => 2*key x (π u)*2^b+(π u).val := by
    intro u v huv
    have hn := Nat.div_le_div_right (c := 2^w) (phases_monotone (expanded b k w) y huv)
    simpa only [hπ, expanded_eval, y, source_word, code_rank] using hn
  have mono : Monotone (fun u : Fin (2^b) => ks u.val) := by
    intro u v huv
    change ks u.val ≤ ks v.val
    rw [hk,hk]
    have h := rank huv
    change 2*key x (π u)*2^b+(π u).val ≤ 2*key x (π v)*2^b+(π v).val at h
    by_contra! hn
    have h' := Nat.mul_le_mul_right (2^b) (show 2*key x (π v)+1 ≤ 2*key x (π u) by omega)
    rw [Nat.succ_mul] at h'
    have := (π v).isLt
    omega
  have stable (u v : Fin (2^b)) (he : key x (π u) = key x (π v)) : u < v ↔ π u < π v := by
    have weak (l r : Fin (2^b)) (hl : l ≤ r) (eq : key x (π l) = key x (π r)) : π l ≤ π r := by
      have h := rank hl
      change 2*key x (π l)*2^b+(π l).val ≤ 2*key x (π r)*2^b+(π r).val at h
      rw [eq, Nat.add_le_add_iff_left] at h
      exact h
    exact ⟨fun h => lt_of_le_of_ne (weak u v h.le he) (π.injective.ne h.ne),
      fun h => lt_of_not_ge (fun h' => h.not_ge (weak v u h' he.symm))⟩
  have hfit (l : ℕ) (hl : l < 2^b) : PackedScan.segmentTotal ks ws l < 2^w := by
    let u : Fin (2^b) := ⟨l,hl⟩
    have h := segment_le_bucket ks ws mono u
    have bins (a : ℕ) : bucket (fun v : Fin (2^b) => ks v.val) (fun v => ws v.val) a =
        bucket (key x) (weight x) a := by simpa only [hk,hw,Function.comp_def] using bucket_perm (key x) (weight x) π a
    exact h.trans_lt ((bins _).trans_lt (fits _))
  let vals := fun l : Fin (2^b) => fun d : Fin w => (totals b k w).eval s (l,d)
  have retBits (l j) : (ret b k w).eval x (l,j) = prepend ((numberWords b).symm (π l)) (vals l) j := by
    simp only [ret, Frame.subst_eval, Frame.select_eval]
    have h := congrFun (prepend_map ((totals b k w).withInput.eval s)
      (fun d : Fin b => Sum.inl (l,ordinalPin k w d)) (fun d : Fin w => Sum.inr (l,d))) j
    simpa only [Function.comp_def, Frame.withInput_eval_inl, Frame.withInput_eval_inr, wire, code, record_ordinal] using h
  have returned j : (frame b k w).eval x (i,j) = vals (π.symm i) j := by
    rw [frame, Frame.select_eval]
    exact restore _ x π vals retBits i j
  simp only [returned]
  have hsrt (u v : ℕ) (hu : u ≤ v) (hv : v < 2^b) : ks u ≤ ks v :=
    mono (show (⟨u,by omega⟩ : Fin (2^b)) ≤ ⟨v,hv⟩ from hu)
  let l := π.symm i
  change value (fun d => (PackedScan.offsetScan _ _ _).eval s (l,d)) = _
  rw [PackedScan.offsetScan_value _ _ _ s hfit hsrt l]
  change (∑ j ∈ Finset.range l.val, if ks j = ks l.val then ws j else 0) = _
  rw [prefix_univ l.isLt, ← Equiv.sum_comp π (fun u => if key x u = key x i ∧ u < i then weight x u else 0)]
  apply Finset.sum_congr rfl
  intro u _
  have hl : π l = i := π.apply_symm_apply _
  simp only [hk, hw, ← hl]
  by_cases eq : key x (π u) = key x (π l)
  · simp [eq, show (u.val < l.val) ↔ π u < π l from stable u l eq]
  · simp [eq]

end Stable
end PackedHistogram

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankProfiles

/-! # Executing public profile choices at all seeds

An accepted fixed-width tuple indexes one and only one term of the physical tensor sum.
Conversely every term has one such tuple, also at a seed with no matched blocks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open ParseBatchSort VPVNP.VerifierNetwork Shortening

variable {D m : ℕ} {K : Type*} [Field K] (e : Crossing.PaidIdentity K D m) {A : Type}

/-- Publicly guessed histogram bits, with one fixed-width word per term per seed. -/
abbrev HistogramBits (w : ℕ) := A → Fin e.count → Fin w → Bool

/-- Exactly the public bits accepted by the profile count check at every seed. -/
def Accepted (j : A → ℕ) {w : ℕ} (bits : HistogramBits e (A := A) w) : Prop :=
  ∀ a, (fun t => value (bits a t)) ∈ Crossing.Profile.profiles e.count (j a)

/-- With enough bits for the matched size, accepted transcripts are in bijection with
the actual term indices of the simultaneous profile tensor identity. -/
noncomputable def branches {w : ℕ} (j : A → ℕ) (room : ∀ a, j a < 2^w) :
    {bits : HistogramBits e w // Accepted e j bits} ≃ ProfileCounts e j where
  toFun x a := ⟨fun t => value (x.val a t),x.property a⟩
  invFun q := by
    have h (a : A) (t : Fin e.count) : (q a).val t < 2^w :=
      (Finset.single_le_sum (fun i _ => Nat.zero_le ((q a).val i)) (Finset.mem_univ t)).trans_lt
        ((profileCounts_total e j q a).trans_lt (room a))
    let b (a : A) (t : Fin e.count) := (ParseBatchCounts.numberWords w).symm ⟨(q a).val t,h a t⟩
    refine ⟨b, fun a => ?_⟩
    have hb : (fun t => value (b a t)) = (q a).val := funext fun _ => ParseBatchCounts.value_encode _
    rw [hb]
    exact (q a).property
  left_inv x := by
    apply Subtype.ext
    funext a t
    apply value_injective w
    exact ParseBatchCounts.value_encode _
  right_inv q := by
    funext a
    apply Subtype.ext
    funext t
    exact ParseBatchCounts.value_encode _

/-- The physical branch indexed by accepted words has exactly those count values. -/
theorem branches_count {w : ℕ} (j : A → ℕ) (room : ∀ a, j a < 2^w)
    (b : {bits : HistogramBits e w // Accepted e j bits}) (a : A) (t : Fin e.count) :
    (((branches e j room) b a).val t) = value (b.val a t) := rfl

/-- Number of gates sufficient for one count checker, including its carry bits. -/
def guardBudget (terms w : ℕ) : ℕ :=
  let W := w + Nat.clog 2 (terms+1)
  (terms+1)*W + (2*terms+1)*(100*(W+1)^2) + (30*W+3)

/-- The actual Boolean check returns one validity bit per seed. A source frame can
supply the matched sizes from the sorting/pool pass and the guessed count words jointly.
Every bit setting, including a malformed word tuple, has the displayed acceptance semantics. -/
theorem exists_checks [Fintype A] {σ : Type*} [Fintype σ] (w : ℕ)
    (source : Frame σ (A × Option (Fin e.count) × Fin w)) :
    ∃ f : Frame σ A, f.size ≤ source.size + 1 + Fintype.card A * guardBudget e.count w ∧
      ∀ x, (∀ a, f.eval x a = true) ↔ Accepted e
        (fun a => value (fun j => source.eval x (a,none,j)))
        (fun a t j => source.eval x (a,some t,j)) := by
  classical
  obtain ⟨g,hg,hvalue⟩ := exists_profileGuard e.count w
  let one (a : A) := g.subst (Frame.initial (fun i : Option (Fin e.count) × Fin w => (a,i)))
  obtain ⟨joint,hs,he⟩ := Crossing.exists_parallelFrames one
  let pick (a : A) : Σ _ : A, Unit := ⟨a,()⟩
  refine ⟨(joint.select pick).subst source, ?_, fun x => ?_⟩
  · have hlocal (a : A) : (one a).size ≤ guardBudget e.count w := by simpa [one,guardBudget] using hg
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlocal i)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    exact (Nat.add_le_add_left (hs.trans (Nat.add_le_add_left hsum 1)) _).trans_eq (by omega)
  · apply forall_congr'
    intro a
    let z := fun i : Option (Fin e.count) × Fin w => source.eval x (a,i)
    have ha : ((joint.select pick).subst source).eval x a = g.eval z () := by
      simp [pick,he,one,z]
      congr 1
      funext i
      simp
    rw [ha]
    exact hvalue z

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryCircuit

/-! # An actual bottom-up Boolean circuit over all public shortening rounds

The input consists of the original free wires and a static array of guessed
profile slots. Each subtree is evaluated exactly once. Its output state and
acceptance bit are fed into the existing local frame for the next round.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {n : ℕ} {σ : Type*} [Fintype σ] {k b : ℕ} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]

/-- The per-round physical state transform and local validity bit. -/
abbrev Steps (k b : ℕ) (W G : ℕ → Type) [∀ j, Fintype (W j)] [∀ j, Fintype (G j)] :=
  ∀ n, n < b → Frame (LocalPins k (W n) (G n)) (Result (W (n+1)))

/-- A leaf frame attached to its original inputs with a true validity wire. -/
private noncomputable def leaf (f : Frame σ (W 0)) : Frame (σ ⊕ Slot k G 0) (Result (W 0)) :=
  Crossing.parallelFrame (f.subst (Frame.initial Sum.inl))
    ((Frame.initial (id : σ ⊕ Slot k G 0 → _)).step (fun _ : Unit => .const true))

private def restrict (n : ℕ) (i : Fin k) : σ ⊕ Slot k G n → σ ⊕ Slot k G (n+1) :=
  Sum.elim Sum.inl (fun g => .inr (.inl (i,g)))

/-- A child node reads its own disjoint profile slots. -/
def childGuess (g : Slot k G (n+1) → Bool) (i : Fin k) (j : Slot k G n) : Bool := g (.inl (i,j))

/-- Guesses at the current node are shared inputs to its physical layout transform. -/
def nodeGuess (g : Slot k G (n+1) → Bool) (j : G n) : Bool := g (.inr j)

variable (step : Steps k b W G)

/-- Compile the ordered finite history tree. Only physical nodes contribute gate lists.
Alternative profiles are runtime inputs to the same fragment. -/
noncomputable def compile : (n : ℕ) → n ≤ b → Leaves k (Frame σ (W 0)) n →
    Frame (σ ⊕ Slot k G n) (Result (W n))
  | 0, _, f => leaf f
  | n+1, hn, fs => combine (step n (by omega))
      (fun i => (compile n (by omega) (fs i)).subst (Frame.initial (restrict n i))) (fun g => .inr (.inr g))

/-- Read a compiled subtree's physical output state. -/
noncomputable def output (n : ℕ) (hn : n ≤ b) (fs : Leaves k (Frame σ (W 0)) n)
    (x : σ → Bool) (g : Slot k G n → Bool) (w : W n) :=
  (compile step n hn fs).eval (Sum.elim x g) (.inl w)

/-- Read a compiled subtree's single validity flag. -/
noncomputable def flag (n : ℕ) (hn : n ≤ b) (fs : Leaves k (Frame σ (W 0)) n)
    (x : σ → Bool) (g : Slot k G n → Bool) :=
  (compile step n hn fs).eval (Sum.elim x g) (.inr ())

theorem output_zero (f : Frame σ (W 0)) (x : σ → Bool) (g : Slot k G 0 → Bool) :
    output step 0 (Nat.zero_le b) f x g = f.eval x := by
  have h : (Frame.initial (Sum.inl : σ → σ ⊕ Slot k G 0)).eval (Sum.elim x g) = x := funext fun j => Frame.initial_eval _ _ j
  funext j
  simp [output,compile,leaf,h]

theorem flag_zero (f : Frame σ (W 0)) (x : σ → Bool) (g : Slot k G 0 → Bool) :
    flag step 0 (Nat.zero_le b) f x g = true := by
  simp [flag,compile,leaf,BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]

private theorem restrict_eval (n : ℕ) (i : Fin k) (x : σ → Bool) (g : Slot k G (n+1) → Bool) :
    (Frame.initial (restrict n i)).eval (Sum.elim x g) = Sum.elim x (childGuess g i) := by
  funext p
  cases p <;> simp [restrict, childGuess]
  rfl

/-- Live local inputs at a nonleaf, expressed in terms of its already computed child outputs. -/
noncomputable def localInput (n : ℕ) (hn : n+1 ≤ b) (fs : Leaves k (Frame σ (W 0)) (n+1))
    (x : σ → Bool) (g : Slot k G (n+1) → Bool) : LocalPins k (W n) (G n) → Bool :=
  Sum.elim (fun p => output step n (by omega) (fs p.1) x (childGuess g p.1) p.2) (nodeGuess g)

theorem output_succ (n : ℕ) (hn : n+1 ≤ b) (fs : Leaves k (Frame σ (W 0)) (n+1))
    (x : σ → Bool) (g : Slot k G (n+1) → Bool) (w : W (n+1)) :
    output step (n+1) hn fs x g w = (step n hn).eval (localInput step n hn fs x g) (.inl w) := by
  simp only [output,compile,combine_state,Frame.subst_eval,restrict_eval,localInput]
  rfl

theorem flag_succ (n : ℕ) (hn : n+1 ≤ b) (fs : Leaves k (Frame σ (W 0)) (n+1))
    (x : σ → Bool) (g : Slot k G (n+1) → Bool) :
    flag step (n+1) hn fs x g = true ↔
      (∀ i, flag step n (by omega) (fs i) x (childGuess g i) = true) ∧
      (step n hn).eval (localInput step n hn fs x g) (.inr ()) = true := by
  simp only [flag,compile,combine_flag,Frame.subst_eval,restrict_eval,localInput,output]
  rfl

/-- A property holds at every bottom bundle in an ordered tree. -/
def everyLeaf {T : Type*} (test : T → Prop) : (n : ℕ) → Leaves k T n → Prop
  | 0, a => test a
  | n+1, a => ∀ i, everyLeaf test n (a i)

/-- The per-node physical frames and initial bundles give the cost of the full DAG, with
no factor depending on the number of profile assignments. -/
theorem compile_size (n : ℕ) (hn : n ≤ b) (fs : Leaves k (Frame σ (W 0)) n) (L M : ℕ)
    (hl : everyLeaf (fun f : Frame σ (W 0) => f.size ≤ L) n fs)
    (hm : ∀ j (hj : j<n), (step j (lt_of_lt_of_le hj hn)).size + (2*k+4) ≤ M) :
    (compile step n hn fs).size ≤ historyTreeCost k (L+1) M n := by
  induction n with
  | zero =>
    change fs.size ≤ L at hl
    have hc := Frame.step_size_le (Frame.initial (id : σ ⊕ Slot k G 0 → _)) (fun _ : Unit => .const true) 1 (fun _ => le_rfl)
    simp only [Frame.initial_size, Fintype.card_unit, one_mul, zero_add] at hc
    let f : Frame σ (W 0) := fs
    change (leaf (k := k) (G := G) f).size ≤ L+1
    simp only [leaf,Crossing.parallelFrame_size,Frame.subst_size,Frame.initial_size,zero_add]
    exact Nat.add_le_add hl hc
  | succ n ih =>
    let hs (i : Fin k) := (compile step n (by omega) (fs i)).subst (Frame.initial (restrict n i))
    have hchild (i : Fin k) : (hs i).size ≤ historyTreeCost k (L+1) M n := by
      simpa [hs] using ih (by omega) (fs i) (hl i) (fun j hj => hm j (by omega))
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hchild i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
    apply (combine_size (step n hn) hs (fun g => .inr (.inr g))).trans
    simp only [historyTreeCost, Nat.add_assoc]
    exact Nat.add_le_add hsum (hm n (by omega))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellCompactSize

/-! # Binary descriptor length for the private bounded-loop language

Each syntax node has a fixed tag and at most one binary numeric field. A loop
contributes one copy of its body, independent of the run-time iteration count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Number of nodes in an address expression, with binary fields counted as leaves. -/
def NatExpr.mass : NatExpr → ℕ
  | .lit _ | .index _ => 1
  | .add a b | .mul a b | .sub a b => 1+a.mass+b.mass

/-- Largest numeral or lexical depth in an address expression. -/
def NatExpr.field : NatExpr → ℕ
  | .lit n | .index n => n
  | .add a b | .mul a b | .sub a b => max a.field b.field

/-- Node count in the serialized command tree; address subtrees are included. -/
def Stmt.mass : Stmt → ℕ
  | .nil | .fixed _ => 1
  | .read a => 1+a.mass
  | .bit a i => 1+a.mass+i.mass
  | .seq a b => 1+a.mass+b.mass
  | .loop a s => 1+a.mass+s.mass
  | .ifEq a b s t => 1+a.mass+b.mass+s.mass+t.mass

/-- Largest binary literal in the finite descriptor. -/
def Stmt.field : Stmt → ℕ
  | .nil => 0
  | .fixed (.read j) => j
  | .fixed _ => 0
  | .read a => a.field
  | .bit a b => max a.field b.field
  | .seq a b => max a.field b.field
  | .loop a b => max a.field b.field
  | .ifEq a b s t => max (max a.field b.field) (max s.field t.field)

/-- The self-delimiting field uses two symbols per binary digit and an end marker. -/
theorem encodeNat_length (n : ℕ) : (encodeNat n).length = 2*n.size+1 := by
  have h (xs : List Bool) : (xs.flatMap (fun b => [true,b])).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons b xs ih => simp [ih,Nat.mul_succ]
  simp [encodeNat,h,Nat.size_eq_bits_len]

private theorem nat_code_le (a : NatExpr) (M : ℕ) (h : a.field ≤ M) :
    a.code.length ≤ a.mass * (2*M.size+10) := by
  induction a with
  | lit n | index n =>
    change n ≤ M at h
    have hs := Nat.size_le_size h
    simp [NatExpr.code, NatExpr.mass, encodeNat_length]; omega
  | add a b ha hb | sub a b ha hb | mul a b ha hb =>
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    have he := ha h₁
    have hf := hb h₂
    simp [NatExpr.code,NatExpr.mass,Nat.add_mul]; omega

private theorem stmt_code_le (s : Stmt) (M : ℕ) (h : s.field ≤ M) :
    s.code.length ≤ s.mass * (2*M.size+10) := by
  induction s with
  | nil => simp [Stmt.code,Stmt.mass]
  | fixed op =>
    cases op <;> simp [Stmt.code,Stmt.mass,Op.bits,NatExpr.code,encodeNat_length]
    case read k => exact (by have := Nat.size_le_size (show k ≤ M from h); omega)
  | read a =>
    have hh := nat_code_le a M h
    simp [Stmt.code,Stmt.mass,Nat.add_mul]; omega
  | bit a b =>
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    have e := nat_code_le a M h₁
    have f := nat_code_le b M h₂
    simp [Stmt.code,Stmt.mass,Nat.add_mul]; omega
  | seq a b ha hb =>
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    have e := ha h₁
    have f := hb h₂
    simp [Stmt.code,Stmt.mass,Nat.add_mul]; omega
  | loop a b hb =>
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    have e := nat_code_le a M h₁
    have f := hb h₂
    simp [Stmt.code,Stmt.mass,Nat.add_mul]; omega
  | ifEq a b s t hs ht =>
    obtain ⟨hab,hst⟩ := max_le_iff.mp h
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hab
    obtain ⟨h₃,h₄⟩ := max_le_iff.mp hst
    have e := nat_code_le a M h₁
    have f := nat_code_le b M h₂
    have g := hs h₃
    have j := ht h₄
    simp [Stmt.code,Stmt.mass,Nat.add_mul]; omega

/-- Binary public descriptor size is linear in static syntax times the binary
length of the largest numeric field. -/
theorem Stmt.code_length_le (s : Stmt) : s.code.length ≤ s.mass*(2*s.field.size+10) :=
  stmt_code_le s _ le_rfl

/-- Static size of a list of compiled fragments counts only their single copies. -/
theorem mass_sequence (xs : List Stmt) : (sequence xs).mass = xs.length + (xs.map Stmt.mass).sum + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sequence,Stmt.mass] at ih ⊢; omega

/-- Boolean syntax including all named arithmetic address expressions. -/
def Term.mass : Term → ℕ
  | .lit _ => 1
  | .wire a => 1+a.mass
  | .paramBit a b => 1+a.mass+b.mass
  | .not a => 1+a.mass
  | .and a b | .or a b => 1+a.mass+b.mass

/-- The compiled syntax contains only a constant number of nodes per source node,
even inside an expression with dynamic addresses. -/
theorem Term.emit_mass_le (t : Term) (d : ℕ) : (t.emit d).mass ≤ 14*t.mass := by
  induction t generalizing d with
  | lit b => simp [emit,Stmt.mass,Term.mass]
  | wire a => simp [emit,Stmt.mass,Term.mass,NatExpr.mass]; omega
  | paramBit a b => simp [emit,Stmt.mass,Term.mass]
  | not a ha =>
    have h := ha d
    simp [emit,Term.mass,Stmt.mass,flip]; omega
  | and a b ha hb | or a b ha hb =>
    have he := ha d
    have hf := hb (d+1)
    simp [emit,Term.mass,Stmt.mass,mass_sequence,flip]; omega

/-- Compiling a guard adds its test and sequence nodes to the local expression. -/
theorem Term.guard_mass_le (t : Term) : t.guard.mass ≤ 14*t.mass+2 := by
  have h := t.emit_mass_le 0
  simp [guard,Stmt.mass]; omega

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPrefixCount

/-!
# Unique prefix counts in the cell's Boolean witness bank

The row for prefix length `i` has one flag for each integer count from zero to the
cap. If a count exceeds the cap, all those flags are false. The transition checks
force every auxiliary bit, including flags on overflowed prefixes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Prefix

/-- Number of matches among the first `i` entries of a fixed assignment. -/
def count (m : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => count m i + (m i).toNat

/-- There is at most one contribution per position. -/
theorem count_le (m : ℕ → Bool) (i : ℕ) : count m i ≤ i := by
  induction i with
  | zero => rfl
  | succ i ih => cases h : m i <;> simp [count,h] <;> omega

/-- Row-major address of a prefix flag. -/
def address (base cap i k : ℕ) : ℕ := base + i*(cap+1) + k

/-- The Boolean transition at count `k`; count zero has no predecessor on a match. -/
def next (m : Bool) (f : ℕ → Bool) (k : ℕ) : Bool :=
  ((!m) && f k) || (m && (if k = 0 then false else f (k-1)))

/-- Initial row: only zero matches occur in the empty prefix. -/
def Initial (cap : ℕ) (flags : ℕ → ℕ → Bool) : Prop :=
  ∀ k ≤ cap, flags 0 k = decide (k=0)

/-- A single row is obtained from its predecessor by a conditional unit shift. -/
def Step (cap i : ℕ) (m : Bool) (flags : ℕ → ℕ → Bool) : Prop :=
  ∀ k ≤ cap, flags (i+1) k = next m (flags i) k

/-- The auxiliary flags pass their initialization and all prefix transitions. -/
def Valid (copies cap : ℕ) (m : ℕ → Bool) (flags : ℕ → ℕ → Bool) : Prop :=
  Initial cap flags ∧ ∀ i < copies, Step cap i (m i) flags

private theorem next_canonical (m : ℕ → Bool) (i k : ℕ) :
    next (m i) (fun s => decide (count m i = s)) k = decide (count m (i+1) = k) := by
  cases hm : m i <;> cases k <;> simp [next,count,hm]

/-- Each auxiliary bit has the unique value prescribed by the true prefix count. -/
theorem valid_iff (copies cap : ℕ) (m : ℕ → Bool) (flags : ℕ → ℕ → Bool) :
    Valid copies cap m flags ↔ ∀ i ≤ copies, ∀ k ≤ cap, flags i k = decide (count m i = k) := by
  constructor
  · rintro ⟨h₀,hs⟩ i
    induction i with
    | zero =>
      intro _ k hk
      simpa [count, eq_comm] using h₀ k hk
    | succ i ih =>
      intro hi k hk
      rw [hs i (by omega) k hk, ← next_canonical, next, next, ih (by omega) k hk, ih (by omega) (k-1) (by omega)]
  · intro h
    refine ⟨fun k hk => ?_, fun i hi k hk => ?_⟩
    · simpa [count, eq_comm] using h 0 (Nat.zero_le _) k hk
    · rw [h (i+1) (by omega) k hk, ← next_canonical, next, next, h i hi.le k hk, h i hi.le (k-1) (by omega)]

/-- Zero-extend a finite flag table for the natural-index recurrence. -/
def getFlags {copies cap : ℕ} (f : Fin (copies+1) → Fin (cap+1) → Bool) (i k : ℕ) : Bool :=
  if hi : i ≤ copies then if hk : k ≤ cap then f ⟨i, by omega⟩ ⟨k,by omega⟩ else false else false

/-- The rectangular auxiliary bank has exactly one satisfying assignment for each
input match sequence. The finite indices cover every bit in the allocated block. -/
theorem existsUnique_flags (copies cap : ℕ) (m : ℕ → Bool) :
    ∃! f : Fin (copies+1) → Fin (cap+1) → Bool, Valid copies cap m (getFlags f) := by
  refine ⟨fun i k => decide (count m i.val = k.val), (valid_iff ..).mpr ?_, ?_⟩
  · intro i hi k hk
    simp [getFlags,hi,hk]
  · intro f h
    funext i k
    have hi : i.val ≤ copies := by omega
    have hk : k.val ≤ cap := by omega
    simpa [getFlags,hi,hk] using (valid_iff copies cap m (getFlags f)).mp h i.val hi k.val hk

end CellSparse.Prefix

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellLiteralLoops

/-! # Statically literal repetition counts in a cell descriptor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Each loop count occurs literally in the finite descriptor, including in unchosen branches. -/
def Stmt.LiteralLoops : Stmt → Prop
  | .seq a b => a.LiteralLoops ∧ b.LiteralLoops
  | .loop e b => (∃ k, e = .lit k) ∧ b.LiteralLoops
  | .ifEq _ _ y n => y.LiteralLoops ∧ n.LiteralLoops
  | _ => True

/-- Scanning a finite sequence preserves literal bounds. -/
theorem sequence_literalLoops (ss : List Stmt) (h : ∀ s ∈ ss, s.LiteralLoops) :
    (sequence ss).LiteralLoops := by
  induction ss with
  | nil => trivial
  | cons s ss ih => exact ⟨h _ List.mem_cons_self, ih (fun x hx => h x (.tail _ hx))⟩

/-- Emitting a Boolean expression introduces no computed repeat count. -/
theorem Term.emit_literalLoops (t : Term) (d : ℕ) : (t.emit d).LiteralLoops := by
  induction t generalizing d with
  | lit | wire | paramBit => trivial
  | not a ha => simp [emit,Stmt.LiteralLoops,ha,flip]
  | and a b ha hb | or a b ha hb =>
    simp [emit,sequence,Stmt.LiteralLoops,ha,hb,flip]

/-- The final guard instruction introduces no loop. -/
theorem Term.guard_literalLoops (t : Term) : t.guard.LiteralLoops := ⟨t.emit_literalLoops 0,trivial⟩

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseTable

/-! # Boolean tests for one-copy private truth tables and gadget positions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Test a little-endian bit word against a fixed nonnegative integer. The
empty suffix also checks that no high bit of the integer remains. -/
def wordIs : List NatExpr → ℕ → Term
  | [], j => .lit (decide (j = 0))
  | a :: «as», j => .and ((Term.wire a).equal (.lit (decide (j % 2 = 1)))) (wordIs «as» (j / 2))

/-- This test includes the full range check, so out-of-width rows cannot alias
in-range rows. -/
theorem wordIs_correct («as» : List NatExpr) (j : ℕ) (e : List ℕ) (bank : ℕ → Bool) :
    (wordIs «as» j).eval e bank = true ↔ word bank («as».map (NatExpr.eval e)) = j := by
  induction «as» generalizing j with
  | nil => simp [wordIs, Term.eval, word, eq_comm]
  | cons a «as» ih =>
    simp only [wordIs, Term.eval, Bool.and_eq_true, Term.eval_equal,
      List.map_cons, word]
    rw [ih]
    by_cases hb : bank (a.eval e) = true
    · simp [hb]; omega
    · have hz := Bool.eq_false_iff.mpr hb
      simp [hz]; omega

/-- Select the truth-table rows satisfying the requested test. Each row is emitted
once, with its actual integer row number. -/
def rowTest {α : Type} («as» : List NatExpr) (test : α → Bool) (rows : List α) : Term :=
  Term.any (rows.zipIdx.filterMap fun r => if test r.1 then some (wordIs «as» r.2) else none)

/-- Table selection reads precisely the row addressed by the local bits. -/
theorem rowTest_correct {α : Type} («as» : List NatExpr) (test : α → Bool) (rows : List α)
    (e : List ℕ) (bank : ℕ → Bool) :
    (rowTest «as» test rows).eval e bank = true ↔
      ∃ v, rows[word bank («as».map (NatExpr.eval e))]? = some v ∧ test v = true := by
  simp only [rowTest, Term.eval_any, List.any_eq_true, List.mem_filterMap]
  constructor
  · rintro ⟨_, ⟨⟨v, i⟩, hm, hv⟩, ht⟩
    cases h : test v <;> simp [h] at hv
    subst_vars
    rw [wordIs_correct] at ht
    refine ⟨v, ?_, h⟩
    simpa [ht] using (List.mem_zipIdx_iff_getElem?.mp hm)
  · rintro ⟨v, hv, h⟩
    let i := word bank («as».map (NatExpr.eval e))
    exact ⟨wordIs «as» i, ⟨(v, i), List.mem_zipIdx_iff_getElem?.mpr hv, by simp [h]⟩,
      (wordIs_correct ..).mpr rfl⟩

/-- Shift each local wire offset into its physical copy in the assignment bank. -/
def tableWires (offset : NatExpr) (wires : List ℕ) : List NatExpr :=
  wires.map fun i => .add offset (.lit i)

/-- The selected row address uses the same actual wire numbers as the one-copy
table's denotation. -/
theorem tableWires_eval (offset : NatExpr) (wires : List ℕ) (e : List ℕ) :
    (tableWires offset wires).map (NatExpr.eval e) = wires.map (offset.eval e + ·) := by
  simp [tableWires, List.map_map, Function.comp_def, NatExpr.eval]

/-- First conjunct for a one-copy table: its Boolean read passes, or its signed
or gadget row exists. A unary weight checks exactly its announced use bit. -/
def factorPass (offset copy : NatExpr) : Factor → Term
  | .truth wires rows => rowTest (tableWires offset wires) id rows
  | .sign wires rows => rowTest (tableWires offset wires) (fun _ => true) rows
  | .gadget wires rows => rowTest (tableWires offset wires) (fun _ => true) rows
  | .unary i p => (Term.wire (.add offset (.lit i))).equal (.wire (p.expr copy (.lit 0)))

/-- Local negative weight for a passing entry. -/
def factorSign (offset : NatExpr) : Factor → Term
  | .sign wires rows => rowTest (tableWires offset wires) id rows
  | _ => .lit false

/-- Whether the observed table position names this gadget. The test reads the
ID, and never consults the corresponding field scalar. -/
def factorSelect (offset : NatExpr) (id : ℕ) : Factor → Term
  | .gadget wires rows => rowTest (tableWires offset wires) (fun r => decide (r = id)) rows
  | _ => .lit false

/-- The compiled validity check accepts just the successful one-copy reads. -/
theorem factorPass_correct (f : Factor) (off copy : NatExpr) (e : List ℕ) (bank : ℕ → Bool) :
    (factorPass off copy f).eval e bank = true ↔
      (f.observe bank (off.eval e) (copy.eval e)).isSome := by
  cases f with
  | truth wires rows => simp [factorPass, Factor.observe, rowTest_correct, tableWires_eval]
  | sign wires rows =>
    rw [factorPass, rowTest_correct, tableWires_eval]
    simp only [Factor.observe, Option.isSome_map, Option.isSome_iff_exists, and_true]
  | gadget wires rows =>
    rw [factorPass, rowTest_correct, tableWires_eval]
    simp only [Factor.observe, Option.isSome_map, Option.isSome_iff_exists, and_true]
  | unary i p => simp [factorPass, Factor.observe, Term.eval, NatExpr.eval]; exact decide_eq_true_iff

/-- The bit emitted into the sign accumulator is the sign of the selected row. -/
theorem factorSign_correct (f : Factor) (off copy : NatExpr) (e : List ℕ) (bank : ℕ → Bool)
    (b : Bool) (g : Option ℕ) (h : f.observe bank (off.eval e) (copy.eval e) = some (b, g)) :
    (factorSign off f).eval e bank = b := by
  apply Bool.eq_iff_iff.mpr
  cases f with
  | truth wires rows => simp only [Factor.observe] at h; split at h <;> simp_all [factorSign, Term.eval]
  | sign wires rows =>
    simp only [Factor.observe, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [factorSign, rowTest_correct, tableWires_eval, hv]
  | gadget wires rows =>
    simp only [Factor.observe, Option.map_eq_some_iff] at h
    obtain ⟨v, _, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  | unary i p => simp only [Factor.observe] at h; split at h <;> simp_all [factorSign, Term.eval]

/-- The selected gadget flag counts each genuine row, including any zero-valued row. -/
theorem factorSelect_correct (f : Factor) (off copy : NatExpr) (e : List ℕ) (bank : ℕ → Bool)
    (id : ℕ) (b : Bool) (g : Option ℕ)
    (h : f.observe bank (off.eval e) (copy.eval e) = some (b, g)) :
    (factorSelect off id f).eval e bank = true ↔ g = some id := by
  cases f with
  | truth wires rows => simp only [Factor.observe] at h; split at h <;> simp_all [factorSelect, Term.eval] ; simp [← h.2]
  | sign wires rows =>
    simp only [Factor.observe, Option.map_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [factorSelect, Term.eval]
  | gadget wires rows =>
    simp only [Factor.observe, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [factorSelect, rowTest_correct, tableWires_eval, hv]
  | unary i p => simp only [Factor.observe] at h; split at h <;> simp_all [factorSelect, Term.eval] ; simp [← h.2]

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellAuxSlabs

/-!
# Disjoint exhaustive auxiliary flag storage

A cell puts the finite flag slabs consecutively at the top of its value stack.
The row-major equivalence occupies exactly the sum of the slab sizes. Every
guessed bit belongs to a checked slab, including when some slab sizes vanish.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.AuxSlabs

variable {n : ℕ}

/-- Starting stack offset of a slab, after all preceding slabs in row order. -/
def offset (size : Fin n → ℕ) (r : Fin n) : ℕ :=
  ∑ i : Fin r.val, size (Fin.castLE r.isLt.le i)

/-- The slab view of a single full physical flag vector. -/
def view (size : Fin n → ℕ) (x : Fin (∑ r, size r) → Bool) (r : Fin n) (i : Fin (size r)) : Bool :=
  x (finSigmaFinEquiv ⟨r,i⟩)

/-- Pack all prescribed slab values into the unique physical bit vector. -/
def pack (size : Fin n → ℕ) (values : ∀ r, Fin (size r) → Bool) (k : Fin (∑ r, size r)) : Bool :=
  let q := (finSigmaFinEquiv (n := size)).symm k
  values q.1 q.2

/-- Natural-address reads from the prepended physical stack agree with the slab view. -/
theorem lookup_slab (size : Fin n → ℕ) (x : Fin (∑ r, size r) → Bool) (tail : List Bool)
    (r : Fin n) (i : Fin (size r)) :
    lookup (List.ofFn x ++ tail) (offset size r + i.val) = view size x r i := by
  rw [show offset size r + i.val = (finSigmaFinEquiv (n := size) ⟨r,i⟩).val from
    (finSigmaFinEquiv_apply (n := size) ⟨r,i⟩).symm]
  exact lookup_prefix x tail _

/-- All rows of the packed vector return exactly their stipulated flags. -/
theorem view_pack (size : Fin n → ℕ) (values : ∀ r, Fin (size r) → Bool) (r : Fin n) :
    view size (pack size values) r = values r := by
  funext i
  exact congrArg (fun (q : Σ r, Fin (size r)) => values q.1 q.2)
    ((finSigmaFinEquiv (n := size)).symm_apply_apply ⟨r, i⟩)

/-- Checking every slab fixes the entire vector, with no unexamined padding slots. -/
theorem valid_iff (size : Fin n → ℕ) (canonical : ∀ r, Fin (size r) → Bool)
    (valid : Fin n → Prop) (check : ∀ r, (Fin (size r) → Bool) → Prop)
    (hcheck : ∀ r y, check r y ↔ valid r ∧ y = canonical r)
    (x : Fin (∑ r, size r) → Bool) :
    (∀ r, check r (view size x r)) ↔ (∀ r, valid r) ∧ x = pack size canonical := by
  constructor
  · intro h
    refine ⟨fun r => ((hcheck r _).1 (h r)).1, ?_⟩
    funext k
    obtain ⟨⟨r,i⟩, rfl⟩ := (finSigmaFinEquiv (n := size)).surjective k
    change view size x r i = view size (pack size canonical) r i
    rw [view_pack, ((hcheck r _).1 (h r)).2]
  · rintro ⟨h, rfl⟩ r
    exact (hcheck r _).2 ⟨h r, view_pack size canonical r⟩

open scoped Classical in
/-- The signed (or more general additive) sum over all slab guesses retains
one continuation value exactly when every original row is valid. -/
theorem sum_checked {M : Type*} [AddCommMonoid M] (size : Fin n → ℕ)
    (canonical : ∀ r, Fin (size r) → Bool) (valid : Fin n → Prop)
    (check : ∀ r, (Fin (size r) → Bool) → Prop)
    (hcheck : ∀ r y, check r y ↔ valid r ∧ y = canonical r)
    (weight : (Fin (∑ r, size r) → Bool) → M) :
    (∑ x, if ∀ r, check r (view size x r) then weight x else 0) =
      if ∀ r, valid r then weight (pack size canonical) else 0 := by
  classical
  by_cases h : ∀ r, valid r <;> simp [valid_iff size canonical valid check hcheck, h]

end CellSparse.AuxSlabs

namespace CellMacro

open scoped Classical

/-- Execute the actual guesses, checker, and deterministic flag disposal before
an arbitrary signed continuation. A forced vector contributes exactly once. -/
theorem value_uniqueBlock (n : ℕ) (canonical : Fin n → Bool) (test : Prop) (check : List Op)
    (ops : List Op) (f : Flags) (bank : List Bool)
    (hcheck : ∀ (x : Fin n → Bool) (tail : List Op),
      value (check ++ tail) f (List.ofFn x ++ bank) =
        value tail ⟨f.ok && decide (test ∧ x = canonical), f.minus⟩ (List.ofFn x ++ bank)) :
    value (List.replicate n .guess ++ check ++ discardBlock n ++ ops) f bank =
      if test then value ops f bank else 0 := by
  classical
  simp only [List.append_assoc]
  rw [value_guessBlock]
  have step (x : Fin n → Bool) :
      value (check ++ (discardBlock n ++ ops)) f (List.ofFn x ++ bank) =
        if test ∧ x = canonical then value ops f bank else 0 := by
    rw [hcheck]
    have hd := value_discardBlock (List.ofFn x) bank ops
      (⟨f.ok && decide (test ∧ x = canonical), f.minus⟩ : Flags)
    rw [List.length_ofFn] at hd
    rw [hd]
    by_cases h : test ∧ x = canonical
    · cases f
      simp [h]
    · simp [h, value_failed]
  simp_rw [step]
  by_cases h : test <;> simp [h]

/-- Sum over the actual internal wire guesses, followed by the exhaustive auxiliary
flag block. A successful continuation sees the original wire bank and its supplied
external suffix. Every rejected wire assignment contributes zero. -/
theorem value_wireAndAux (wires aux : ℕ)
    (canonical : (Fin wires → Bool) → Fin aux → Bool) (test : (Fin wires → Bool) → Prop)
    (check ops : List Op) (f : Flags) (external : List Bool)
    (hcheck : ∀ (w : Fin wires → Bool) (x : Fin aux → Bool) (tail : List Op),
      value (check ++ tail) f (List.ofFn x ++ (List.ofFn w ++ external)) =
        value tail ⟨f.ok && decide (test w ∧ x = canonical w), f.minus⟩
          (List.ofFn x ++ (List.ofFn w ++ external))) :
    value (List.replicate wires .guess ++ (List.replicate aux .guess ++ check ++ discardBlock aux ++ ops))
        f external =
      ∑ w, if test w then value ops f (List.ofFn w ++ external) else 0 := by
  rw [value_guessBlock]
  exact Finset.sum_congr rfl fun w _ =>
    value_uniqueBlock aux (canonical w) (test w) check ops f (List.ofFn w ++ external) (hcheck w)

end CellMacro

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamPrivateClock

/-! # The processor clock for compiled private tape calls

Each private call starts from the bits of its actual read words. Its loader, native steps,
and final cleanup together cost a fixed multiple of the private time bound. Summing these
costs over the calls of one processor and adding the local record operations gives the
elementary time used by the two-tape compiler.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateClock

open Filter TeamPrivateTape
open VPVNP.BurstRAM (Word)

variable {Q Γ : Type} {m g w n k : ℕ}

/-- One native path on the fixed-width words read by the team RAM. The table and its
entry may vary between calls on the same processor. -/
structure Path (Q Γ : Type) (m g w : ℕ) where
  /-- Native alphabet and its fixed bit-plane width. -/
  alphabet : Alphabet Γ g
  /-- Native symbol for each supplied binary digit. -/
  digit : Bool → Γ
  /-- Tape receiving the word interval. -/
  inputTape : Fin m
  /-- The private machine selected at this call. -/
  table : TapeTable Q Γ m
  /-- Entry state of the native call. -/
  start : Q
  /-- Words read from the burst interval in increasing address order. -/
  words : List (Word w)
  /-- Number of continuing native transitions on this path. -/
  time : ℕ
  /-- Choices taken at native nondeterministic branches. -/
  choices : List Bool
  /-- Signed terminal result. -/
  sign : Option Bool
  /-- The occupied tape cells at return, before cleanup. -/
  finalTapes : Fin (m*g) → Track
  /-- The actual path of the machine starting from these read words. -/
  run : TeamPrivateFragment.Run (trackTable alphabet table) time start
    (tracks alphabet (input alphabet.blank digit inputTape (TeamPrivateCall.inputBits words)))
    choices sign finalTapes

/-- Exact stack instructions in the compiled replay from raw input to clean signed return. -/
def Path.cost (p : Path Q Γ m g w) : ℕ :=
  TeamPrivateInput.steps g (TeamPrivateCall.inputBits p.words) +
    (p.time * (2*(m*g)+2) + 1 + TeamPrivateCleanup.steps (bank p.finalTapes))

/-- Machine-dependent constant for a private call, uniform in the binary input and clock. -/
def coefficient (m g : ℕ) : ℕ := (2*g+4) + (3*(m*g)+2) + (2*(m*g)+5)

/-- The cost counts an actual deterministic replay of the original branch choices. -/
theorem Path.replay (p : Path Q Γ m g w) (suffix : List Bool) :
    VPVNP.RAMTape.StackRuns (TeamPrivateFragment.replay
      (TeamPrivateCompiler.code p.alphabet p.digit p.inputTape p.table p.start)) p.cost
      (.load .start, p.choices ++ suffix) (TeamPrivateInput.initial (TeamPrivateCall.inputBits p.words))
      (.result p.sign, suffix) (fun _ => []) :=
  TeamPrivateCompiler.run_input p.alphabet p.digit p.inputTape p.table p.start _ p.run suffix

/-- A private call reading at most the rounded square-root burst of words and running
for at most the native time bound fits a fixed multiple of that bound in stack instructions. -/
theorem Path.cost_le (p : Path Q Γ m g w) (hn : 1 ≤ n) (hw : w ≤ n)
    (hq : p.words.length ≤ TeamScales.width n (1/2)) (ht : p.time ≤ n^25) :
    p.cost ≤ coefficient m g * n^25 := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hwidth : TeamScales.width n (1/2) ≤ n := by
    have h := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/2 : ℝ) ≤ 1))
    simpa only [TeamScales.width, Real.rpow_one, Nat.floor_natCast] using h
  have hlen : (TeamPrivateCall.inputBits p.words).length ≤ n^25 := by
    rw [TeamPrivateCall.inputBits_length]
    calc
      _ ≤ n*n := Nat.mul_le_mul (hq.trans hwidth) hw
      _ = n^2 := (sq n).symm
      _ ≤ _ := Nat.pow_le_pow_right hn (by decide)
  have hc := TeamPrivateCompiler.run_input_cost_le p.alphabet p.digit p.inputTape p.table p.start _ p.run
  have h1 : 1 ≤ n^25 := one_le_pow₀ hn
  calc
    _ ≤ (2*g+4)*(TeamPrivateCall.inputBits p.words).length + p.time*(3*(m*g)+2) + 2*(m*g)+5 := hc
    _ ≤ (2*g+4)*n^25 + n^25*(3*(m*g)+2) + (2*(m*g)+5)*n^25 := by
      have hconst := Nat.mul_le_mul_left (2*(m*g)+5) h1
      have hinput := Nat.mul_le_mul_left (2*g+4) hlen
      have htime := Nat.mul_le_mul_right (3*(m*g)+2) ht
      omega
    _ = _ := by unfold coefficient; ring

/-- The sum of the exact private-path costs of a processor with at most one call per
local step is bounded by a fixed multiple of the twenty-sixth power of its length. -/
theorem private_sum_le (paths : Fin k → Path Q Γ m g w) (hn : 1 ≤ n) (hw : w ≤ n)
    (hk : k ≤ n) (hq : ∀ j, (paths j).words.length ≤ TeamScales.width n (1/2))
    (ht : ∀ j, (paths j).time ≤ n^25) :
    ∑ j, (paths j).cost ≤ coefficient m g * n^26 := by
  calc
    _ ≤ ∑ _ : Fin k, coefficient m g * n^25 := Finset.sum_le_sum fun j _ =>
      (paths j).cost_le hn hw (hq j) (ht j)
    _ = k * (coefficient m g * n^25) := by simp
    _ ≤ n * (coefficient m g * n^25) := Nat.mul_le_mul_right _ hk
    _ = _ := by ring

/-- Uniform physical clock for all processors of a fixed tape count and alphabet width.
The additional local work consists of at most a quadratic number of operations, each
using at most a fixed multiple of the fourth power of the processor length. -/
theorem eventually_processor_clock (m g ports c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {w k records : ℕ} (paths : Fin k → Path Q Γ m g w)
      (other : Fin records → ℕ), w ≤ n → k ≤ n →
      (∀ j, (paths j).words.length ≤ TeamScales.width n (1/2)) →
      (∀ j, (paths j).time ≤ n^25) → records ≤ n^2 → (∀ j, other j ≤ c*n^4) →
      let T := (∑ j, (paths j).cost) + ∑ j, other j
      T * (6*(n+ports+T)+4) ≤ n^100 := by
  filter_upwards [eventually_ge_atTop 1, TeamStack.eventually_physical_clock
    (max (coefficient m g) c) ports] with n hn clock
  intro w k records paths other hw hk hq ht hr ho
  have hprivate := private_sum_le paths hn hw hk hq ht
  have hother : ∑ j, other j ≤ n^2*(c*n^4) := calc
    _ ≤ ∑ _ : Fin records, c*n^4 := Finset.sum_le_sum fun j _ => ho j
    _ = records*(c*n^4) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hr
  apply clock
  rw [Nat.mul_add]
  apply Nat.add_le_add
  · exact hprivate.trans (by
      rw [← Nat.pow_succ']
      exact Nat.mul_le_mul_right _ (le_max_left ..))
  · exact hother.trans (by
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_right _ (le_max_right ..))

end TeamPrivateClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalPadding

/-! # Embedding a profile's actual crossing cables into the padded packet layout

For a fixed pack at the end of an epoch path the local grid absorbs all
within-cell edges. The remaining oriented cables are taken in their public
order. The balancing inequality supplies enough slots in every pair of product
labels, and their occupied intervals recover exactly the public bit assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing
open scoped Classical

variable {D m n d : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
variable (N : Network D P bits) (cell : N.Site → Cell)

/-- Source cell of a surviving, oriented crossing cable. -/
abbrev crossSrc (e : N.CrossingEdge cell) : Cell := cell (N.src e.val)

/-- Destination cell of a surviving, oriented crossing cable. -/
abbrev crossDst (e : N.CrossingEdge cell) : Cell := cell (N.dst e.val)

/-- Public bit width of the surviving cable. -/
abbrev crossWidth (e : N.CrossingEdge cell) : ℕ := N.width e.val

/-- Number the crossing cables without changing any within-cable bit ordinal. -/
def numberedBits (ord : N.CrossingEdge cell ≃ Fin m) :
    LiveBit N cell ≃ ((i : Fin m) × Fin (crossWidth N cell (ord.symm i))) :=
  Equiv.sigmaCongr ord fun e => finCongr (by rw [ord.symm_apply_apply])

/-- Embed each actual crossing bit in its interval. The interval's bin is the
ordered pair of the two cells' public product labels. -/
def packedSlotEmbedding (ord : N.CrossingEdge cell ≃ Fin m)
    (label : Cell → Label (n+1) d) (blocks bc : ℕ)
    (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) u ≤ blocks*bc) :
    LiveBit N cell ↪ Slot n d blocks bc :=
  (numberedBits N cell ord).toEmbedding.trans (slotEmbedding _ _ blocks bc cap)

/-- The endpoint labels and exact interval offset of every real bit on the
chosen profile path. Distinct bits remain distinct even if their labels agree. -/
theorem packedSlot_address (ord : N.CrossingEdge cell ≃ Fin m)
    (label : Cell → Label (n+1) d) (blocks bc : ℕ) (cap)
    (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let u := cablePair ord (crossSrc N cell) (crossDst N cell) label
    let s := packedSlotEmbedding N cell ord label blocks bc cap ⟨e,j⟩
    s.1 = (label (crossSrc N cell e),label (crossDst N cell e)) ∧
      s.2.val = intervalStart u (crossWidth N cell ∘ ord.symm) (ord e) + j.val := by
  let u := cablePair ord (crossSrc N cell) (crossDst N cell) label
  let y := numberedBits N cell ord ⟨e,j⟩
  have he := slotEmbedding_address u (crossWidth N cell ∘ ord.symm) blocks bc cap y.1 y.2
  have hf : u y.1 = (label (crossSrc N cell e),label (crossDst N cell e)) := by
    change (label (crossSrc N cell (ord.symm (ord e))),label (crossDst N cell (ord.symm (ord e)))) = _
    rw [ord.symm_apply_apply]
  exact ⟨he.1.trans hf, he.2⟩

/-- The unused physical slots of each label pair are precisely the tail
beginning at its total live width. -/
theorem mem_range_packedSlot_iff (ord : N.CrossingEdge cell ≃ Fin m)
    (label : Cell → Label (n+1) d) (blocks bc : ℕ) (cap)
    (u : Label (n+1) d × Label (n+1) d) (j : Fin (blocks*bc)) :
    (u,j) ∈ Set.range (packedSlotEmbedding N cell ord label blocks bc cap) ↔
      j.val < load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
        (crossWidth N cell ∘ ord.symm) u := by
  let E := numberedBits N cell ord
  let s := slotEmbedding _ _ blocks bc cap
  have h : Set.range (s ∘ E) = Set.range s := E.surjective.range_comp s
  change (u,j) ∈ Set.range (s ∘ E) ↔ _
  rw [h]
  exact mem_range_slotEmbedding_iff ..

variable [Fintype Cell] [DecidableEq Cell]

/-- The capacity follows from the actual bit-load inequalities at the chosen
cells, and uses the same block-rounded width as the paper. -/
noncomputable def balancedPackedEmbedding (ord : N.CrossingEdge cell ≃ Fin m)
    (label : Cell → Label (n+1) d) {W : ℝ} (hW : 0 ≤ W) {bc Z : ℕ} (hb : 0 < bc) (hZ : 0 < Z)
    (balanced : ∀ u v, Balancing.load (Balancing.cable
      (fun b : LiveBit N cell => crossSrc N cell b.1) (fun b : LiveBit N cell => crossDst N cell b.1)
      u v) label ≤ 4*W/(Z : ℝ)^2) :
    LiveBit N cell ↪ Slot n d (blocksFor W bc Z) bc :=
  packedSlotEmbedding N cell ord label _ _ (load_le_blocks ord (crossSrc N cell) (crossDst N cell)
    (crossWidth N cell) label (fun e => e.property) hW hb hZ balanced)

omit [Fintype Cell] [DecidableEq Cell] in
/-- A physical packet assignment reconstructs a single bit on each crossing
wire. Conversely, each crossing assignment has exactly one padded completion
satisfying the pins. -/
theorem existsUnique_padded {blocks bc : ℕ} (e : LiveBit N cell ↪ Slot n d blocks bc)
    (w : N.CrossingAssignment cell) :
    ∃! a : Slot n d blocks bc → Bool, (∀ s ∉ Set.range e, a s = false) ∧ ∀ b, a (e b) = w b.1 b.2 := by
  let v (b : LiveBit N cell) := w b.1 b.2
  refine ⟨zeroExtend e v, ⟨fun s hs => zeroExtend_unused e v hs, fun b => zeroExtend_image e v b⟩, ?_⟩
  intro a ha
  have h : a ∘ e = v := funext ha.2
  simpa only [← h] using (zeroExtend_of_pinned e a ha.1).symm

end Cube.Physical

end BorderVNP
end Computability
end OAI

end
