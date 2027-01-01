module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0082
public import OAI.Computability.BorderVNP.PlaneProof.S0019
public import OAI.Computability.BorderVNP.PlaneProof.S0083
public import OAI.Computability.BorderVNP.PlaneProof.S0068
public import OAI.Computability.BorderVNP.PlaneProof.S0073
public import OAI.Computability.BorderVNP.PlaneProof.S0051
public import OAI.Computability.BorderVNP.PlaneProof.S0081
public import OAI.Computability.VPVNP.LogBounds

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellPrefixGenerator

/-!
# Bounded-loop bytecode for one-hot prefix recurrences

Each row is a single loop over candidate counts. A caller can supply the row index
and the match predicate from an enclosing box/copy loop. Entering the candidate
loop shifts those lexical counters by one, preserving their denotations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Embed an address expression under a fresh innermost lexical counter. -/
def NatExpr.weaken : NatExpr → NatExpr
  | .lit n => .lit n
  | .index d => .index (d+1)
  | .add a b => .add a.weaken b.weaken
  | .mul a b => .mul a.weaken b.weaken
  | .sub a b => .sub a.weaken b.weaken

@[simp] theorem NatExpr.eval_weaken (a : NatExpr) (k : ℕ) (e : List ℕ) :
    a.weaken.eval (k :: e) = a.eval e := by
  induction a <;> simp [weaken, eval, *]

/-- Move a Boolean test under one new lexical loop, without changing its bank reads. -/
def Term.weaken : Term → Term
  | .lit b => .lit b
  | .wire a => .wire a.weaken
  | .paramBit a i => .paramBit a.weaken i.weaken
  | .not a => .not a.weaken
  | .and a b => .and a.weaken b.weaken
  | .or a b => .or a.weaken b.weaken

@[simp] theorem Term.eval_weaken (a : Term) (k : ℕ) (e : List ℕ) (bank : ℕ → Bool) :
    a.weaken.eval (k :: e) bank = a.eval e bank := by
  induction a <;> simp [weaken, eval, *]

namespace Prefix

/-- Address of a single Boolean prefix flag in a symbolic row and column. -/
def flagTerm (base cap : ℕ) (i k : NatExpr) : Term :=
  .wire (.add (.add (.lit base) (.mul i (.lit (cap+1)))) k)

@[simp] theorem eval_flagTerm (base cap : ℕ) (i k : NatExpr) (e : List ℕ) (bank : ℕ → Bool) :
    (flagTerm base cap i k).eval e bank = bank (address base cap (i.eval e) (k.eval e)) := rfl

/-- Initialization of the entire zero-prefix row from a single descriptor body. -/
def initGen (base cap : ℕ) : Stmt :=
  let f := flagTerm base cap (.lit 0) (.index 0)
  .loop (.lit (cap+1)) (.ifEq (.index 0) (.lit 0) f.guard f.not.guard)

/-- Compare one next-row flag to the selected preceding candidate. -/
def rowTest (base cap : ℕ) (i k : NatExpr) (m : Term) (prior : Term) : Term :=
  (flagTerm base cap (.add i (.lit 1)) k).equal
    (.or (.and m.not (flagTerm base cap i k)) (.and m prior))

/-- Verify one row at a symbolic prefix index; only the match predicate for this
one occurrence is embedded, independent of the number of preceding occurrences. -/
def stepGen (base cap : ℕ) (i : NatExpr) (m : Term) : Stmt :=
  let j := i.weaken
  let t := m.weaken
  let k := NatExpr.index 0
  .loop (.lit (cap+1)) (.ifEq k (.lit 0)
    (rowTest base cap j k t (.lit false)).guard
    (rowTest base cap j k t (flagTerm base cap j (.sub k (.lit 1)))).guard)

/-- The complete two-loop check with a caller-supplied match predicate. -/
def generator (base copies cap : ℕ) (matched : NatExpr → Term) : Stmt :=
  .seq (initGen base cap) (.loop (.lit copies) (stepGen base cap (.index 0) (matched (.index 0))))

/-- Replacing a guard's predicate by a pointwise equal predicate preserves its bytecode semantics. -/
theorem checks_congr {a : Stmt} {e : List ℕ} {p q : (ℕ → Bool) → Bool}
    (h : Checks a e p) (he : ∀ bank, p bank = q bank) : Checks a e q := fun ops f v =>
  (h ops f v).trans (by rw [he])

/-- Sequencing two compiled guard blocks conjoins the two checks. -/
theorem seq_checks {a b : Stmt} {e : List ℕ} {p q : (ℕ → Bool) → Bool}
    (ha : Checks a e p) (hb : Checks b e q) : Checks (.seq a b) e (fun bank => p bank && q bank) := by
  intro ops f v
  rw [Stmt.expand, List.append_assoc, ha, hb]
  simp [Bool.and_assoc]

open scoped Classical

/-- Initialization checks the exact initial row, with the value and sign stacks restored. -/
theorem initGen_checks (base cap : ℕ) (e : List ℕ) :
    Checks (initGen base cap) e (fun bank => decide (Initial cap fun i k => bank (address base cap i k))) := by
  let t (k : ℕ) (bank : ℕ → Bool) := decide (bank (address base cap 0 k) = decide (k=0))
  apply checks_congr (p := fun bank => (List.range (cap+1)).all (fun k => t k bank))
  · apply loop_checks
    intro k _
    unfold Checks
    intro ops f v
    by_cases hk : k = 0 <;> simp [Stmt.expand,NatExpr.eval,hk,Term.guard,
      CellMacro.value, CellMacro.Op.effect, flagTerm,Term.emit,flip,t,address,lookup]
  · intro bank
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [t, Initial]

/-- Each generated row checks the exact prefix-count recurrence for the indicated
symbolic index and the indicated Boolean expression. -/
theorem stepGen_checks (base cap : ℕ) (i : NatExpr) (m : Term) (e : List ℕ) :
    Checks (stepGen base cap i m) e (fun bank => decide (Step cap (i.eval e) (m.eval e bank)
      fun j k => bank (address base cap j k))) := by
  let t (k : ℕ) (bank : ℕ → Bool) := decide (bank (address base cap (i.eval e + 1) k) =
    next (m.eval e bank) (fun j => bank (address base cap (i.eval e) j)) k)
  apply checks_congr (p := fun bank => (List.range (cap+1)).all (fun k => t k bank))
  · apply loop_checks
    intro k _
    unfold Checks
    intro ops f v
    by_cases hk : k=0 <;> simp only [Stmt.expand, NatExpr.eval, List.getD_cons_zero, ite_true,
      ite_false, Term.value_guard, rowTest, Term.eval_equal, Term.eval, eval_flagTerm, NatExpr.eval_weaken,
      Term.eval_weaken, NatExpr.eval, List.getD_cons_zero, t, next, hk]
  · intro bank
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [t, Step]

/-- The full generator enforces exactly the unique prefix-count flag table. -/
theorem generator_checks (base copies cap : ℕ) (matched : NatExpr → Term) (e : List ℕ)
    (m : (ℕ → Bool) → ℕ → Bool)
    (hm : ∀ bank i, (matched (.index 0)).eval (i :: e) bank = m bank i) :
    Checks (generator base copies cap matched) e (fun bank =>
      decide (Valid copies cap (m bank) fun i k => bank (address base cap i k))) := by
  apply checks_congr (seq_checks (initGen_checks base cap e)
    (loop_checks (.lit copies) _ e (fun i bank => decide (Step cap i (m bank i)
      fun j k => bank (address base cap j k))) ?_))
  · intro bank
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [Valid,NatExpr.eval]
  · intro i _
    apply checks_congr (stepGen_checks base cap (.index 0) (matched (.index 0)) (i :: e))
    intro bank
    simp [NatExpr.eval, hm]

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseSweep

/-! # Scanning original private boxes while retaining their copy multiplicities -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- A single public descriptor referencing a one-copy site description. -/
structure BoxBlock where
  /-- Base index of the first copy in the original bank. -/
  base : ℕ
  /-- Number of co-located copies. -/
  copies : ℕ
  /-- Distance between the banks of consecutive copies. -/
  stride : ℕ
  /-- Original private one-copy factor records. -/
  factors : List Factor

/-- Resolve each sparse site reference once, in record order. -/
def Directory.blocks (D : Directory) : List BoxBlock :=
  D.records.filterMap fun r => match r with
    | .box id base copies stride => some ⟨base, copies, stride, D.boxes.getD id []⟩
    | _ => none

/-- Ordered factor occurrences in one block. -/
def BoxBlock.visits (b : BoxBlock) : List Occurrence :=
  (List.range b.copies).flatMap fun i => b.factors.map (fun f => ⟨f, b.base + i * b.stride, i⟩)

/-- A block contributes exactly one occurrence per factor and copy. -/
theorem BoxBlock.length_visits (b : BoxBlock) : b.visits.length = b.copies * b.factors.length := by
  simp [visits, List.length_flatMap, List.map_const']

/-- The sparse directory visits exactly the local factors in the specified cell semantics. -/
theorem Directory.blocks_visits (D : Directory) : D.blocks.flatMap BoxBlock.visits = D.occurrences := by
  rcases D with ⟨boxes, rs, counts⟩
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp [blocks, occurrences, BoxBlock.visits] at ih ⊢ <;> exact ih

/-- Compiled actions can update guard and sign while preserving the original value bank. -/
def Acts (s : Stmt) (e : List ℕ) (step : (ℕ → Bool) → Flags → Flags) : Prop :=
  ∀ ops f v, value (s.expand e ++ ops) f v = value ops (step (lookup v) f) v

private theorem flatActs {α : Type*} (xs : List α) (emit : α → List Op)
    (step : (ℕ → Bool) → Flags → α → Flags)
    (h : ∀ x ∈ xs, ∀ ops f v, value (emit x ++ ops) f v = value ops (step (lookup v) f x) v)
    (ops : List Op) (f : Flags) (v : List Bool) :
    value (xs.flatMap emit ++ ops) f v = value ops (xs.foldl (step (lookup v)) f) v := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.foldl_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- Folding a sequence of compact fragments composes their flag updates. -/
theorem sequence_acts {α : Type*} (xs : List α) (s : α → Stmt) (e : List ℕ)
    (step : (ℕ → Bool) → Flags → α → Flags)
    (h : ∀ x ∈ xs, Acts (s x) e (fun bank f => step bank f x)) :
    Acts (sequence (xs.map s)) e (fun bank f => xs.foldl (step bank) f) := by
  intro ops f v
  rw [expand_sequence, List.flatMap_map]
  exact flatActs xs _ step h ops f v

/-- One loop body suffices for every copy in an interval. -/
theorem loop_acts (n : ℕ) (s : Stmt) (e : List ℕ) (step : (ℕ → Bool) → Flags → ℕ → Flags)
    (h : ∀ i < n, Acts s (i :: e) (fun bank f => step bank f i)) :
    Acts (.loop (.lit n) s) e (fun bank f => (List.range n).foldl (step bank) f) :=
  fun ops f v => flatActs _ _ _ (fun i hi => h i (List.mem_range.mp hi)) ops f v

/-- A factor body takes the global occurrence number, copy base, and copy number. -/
abbrev FactorBody := Factor → NatExpr → NatExpr → NatExpr → Stmt

/-- Store each one-copy factor fragment once, inside the copy loop. -/
def BoxBlock.fragment (b : BoxBlock) (start : ℕ) (body : FactorBody) : Stmt :=
  let i := NatExpr.index 0
  let off := NatExpr.add (.lit b.base) (.mul i (.lit b.stride))
  let row := NatExpr.add (.lit start) (.mul i (.lit b.factors.length))
  .loop (.lit b.copies) (sequence (b.factors.zipIdx.map fun fj => body fj.1 (.add row (.lit fj.2)) off i))

/-- Compact traversal over public box descriptors, retaining consecutive global occurrence numbers. -/
def sweep (body : FactorBody) : List BoxBlock → ℕ → Stmt
  | [], _ => .nil
  | b :: bs, start => .seq (b.fragment start body) (sweep body bs (start + b.copies * b.factors.length))

private theorem shift_zip {α : Type*} (xs : List α) (n k : ℕ) :
    xs.zipIdx (n+k) = (xs.zipIdx k).map (fun z => (z.1, n + z.2)) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.map_cons, Nat.add_assoc]
    exact congrArg _ (ih (k + 1))

private theorem indexedVisits (base stride count start : ℕ) (fs : List Factor) :
    ((List.range count).flatMap (fun i => fs.map (fun f => (⟨f, base+i*stride, i⟩ : Occurrence)))).zipIdx start =
      (List.range count).flatMap (fun i => fs.zipIdx.map (fun fj =>
        ((⟨fj.1, base+i*stride, i⟩ : Occurrence), start+i*fs.length+fj.2))) := by
  induction count with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.zipIdx_append, ih]
    congr 1
    have hl := BoxBlock.length_visits (⟨base, n, stride, fs⟩ : BoxBlock)
    simp only [BoxBlock.visits] at hl
    rw [hl, List.zipIdx_map, ← Nat.add_zero (start + n * fs.length),
      shift_zip fs (start + n * fs.length) 0]
    simp [List.map_map, Function.comp_def]

private theorem block_acts (b : BoxBlock) (start : ℕ) (body : FactorBody) (e : List ℕ)
    (step : (ℕ → Bool) → Flags → Occurrence × ℕ → Flags)
    (h : ∀ f j off i env, Acts (body f j off i) env (fun bank st =>
      step bank st (⟨f, off.eval env, i.eval env⟩, j.eval env))) :
    Acts (b.fragment start body) e (fun bank st => (b.visits.zipIdx start).foldl (step bank) st) := by
  let g (i : ℕ) (z : Factor × ℕ) : Occurrence × ℕ :=
    (⟨z.1, b.base + i * b.stride, i⟩, start + i * b.factors.length + z.2)
  have hk := loop_acts b.copies _ e (fun bank st i =>
    b.factors.zipIdx.foldl (fun s z => step bank s (g i z)) st) (fun i _ => sequence_acts
      b.factors.zipIdx _ (i :: e) (fun bank st z => step bank st (g i z)) (fun z _ =>
        h z.1 (.add (.add (.lit start) (.mul (.index 0) (.lit b.factors.length))) (.lit z.2))
          (.add (.lit b.base) (.mul (.index 0) (.lit b.stride))) (.index 0) (i :: e)))
  intro ops st v
  unfold BoxBlock.fragment
  rw [hk ops st v]
  simp only [BoxBlock.visits, indexedVisits, List.foldl_flatMap, List.foldl_map, g]

/-- The unexpanded sparse scan produces the same signed guard-state update as
visiting the complete list of indexed factor occurrences. -/
theorem sweep_acts (body : FactorBody) (bs : List BoxBlock) (start : ℕ) (e : List ℕ)
    (step : (ℕ → Bool) → Flags → Occurrence × ℕ → Flags)
    (h : ∀ f j off i env, Acts (body f j off i) env (fun bank st =>
      step bank st (⟨f, off.eval env, i.eval env⟩, j.eval env))) :
    Acts (sweep body bs start) e (fun bank st =>
      ((bs.flatMap BoxBlock.visits).zipIdx start).foldl (step bank) st) := by
  induction bs generalizing start with
  | nil => intro _ _ _; rfl
  | cons b bs ih =>
    intro ops f v
    simp only [sweep, Stmt.expand, List.append_assoc, List.flatMap_cons, List.zipIdx_append,
      List.foldl_append, BoxBlock.length_visits]
    rw [block_acts b start body e step h, ih]

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellProfileCounts

/-!
# Prefix flags certify a histogram and the ranks on every routed cable

For each selector term the auxiliary rectangle records its count before each copy.
The final row certifies the advertised histogram, and the row at the source copy
gives its index on the compact cable. The selector and all lane bits stay fixed
when these auxiliary flags are guessed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix

/-- Private Boolean flags indexed by term, prefix length and candidate occurrence count. -/
abbrev Flags := ℕ → ℕ → ℕ → Bool

/-- Size of the allocated flag block. -/
def auxSize (copies terms : ℕ) := terms * ((copies+1)*(copies+1))

/-- Row-major origin for one term's private prefix table. -/
def termBase (base copies term : ℕ) := base + term * ((copies+1)*(copies+1))

/-- The labelled bit table viewed inside the physical value stack. -/
def bankFlags (bank : ℕ → Bool) (base copies : ℕ) : Flags := fun t i k =>
  bank (address (termBase base copies t) copies i k)

/-- Match sequence for a single label in the fixed selector word. -/
def selects (bank : ℕ → Bool) (s : Port) (w t i : ℕ) := decide (label bank s w i = t)

/-- Prefix flags count exactly the strict predecessors used in the manuscript's route. -/
theorem count_matches (bank : ℕ → Bool) (s : Port) (w t i : ℕ) :
    count (selects bank s w t) i = earlier bank s w t i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [count, ih]
    by_cases h : t = label bank s w i <;> simp [earlier, List.range_succ, selects, h, eq_comm]

/-- Initialization, transitions and final value for an advertised term count. -/
def CountCheck (bank : ℕ → Bool) (copies : ℕ) (s : Port) (w t advertised : ℕ)
    (flags : Flags) : Prop :=
  Valid copies copies (selects bank s w t) (flags t) ∧
    advertised ≤ copies ∧ flags t copies advertised = true

/-- A selected copy uses the unique active prefix-count flag to compare its
original and compact cable lanes. -/
def RouteCheck (bank : ℕ → Bool) (copies : ℕ) (s : Port) (w terms : ℕ) (flags : Flags) (r : Route) : Prop :=
  r.term < terms ∧ ∀ i < copies, ∀ k ≤ copies, ∀ lane < r.lanes,
    label bank s w i = r.term → flags r.term i k = true →
      bank (r.original.atBit i lane) = bank (r.compact.atBit k lane)

/-- Denotation of the compiled checker, including its auxiliary flags. -/
def Accept (bank : ℕ → Bool) (copies : ℕ) (s : Port) (w : ℕ)
    (hist : List ℕ) (routes : List Route) (flags : Flags) : Prop :=
  (∀ i < copies, label bank s w i < hist.length) ∧
  (∀ t : Fin hist.length, CountCheck bank copies s w t.val hist[t] flags) ∧
  ∀ r ∈ routes, RouteCheck bank copies s w hist.length flags r

/-- Every flag of a passing checker is the Boolean equality to the exact occurrence
rank. The remaining constraints are precisely the original sparse profile semantics. -/
theorem accept_iff (bank : ℕ → Bool) (copies : ℕ) (s : Port) (w : ℕ)
    (hist : List ℕ) (routes : List Route) (flags : Flags) :
    Accept bank copies s w hist routes flags ↔
      profileValid bank copies s w hist routes ∧
      ∀ t < hist.length, ∀ i ≤ copies, ∀ k ≤ copies,
        flags t i k = decide (earlier bank s w t i = k) := by
  constructor
  · rintro ⟨hr,hc,hl⟩
    have correct (t : ℕ) (ht : t < hist.length) (i : ℕ) (hi : i ≤ copies) (k : ℕ) (hk : k ≤ copies) :
        flags t i k = decide (earlier bank s w t i = k) := by
      simpa only [count_matches] using (valid_iff copies copies _ _).mp (hc ⟨t,ht⟩).1 i hi k hk
    refine ⟨⟨hr,?_,?_⟩,correct⟩
    · intro t
      have hh := (hc t).2.2
      rw [correct _ t.isLt _ le_rfl _ (hc t).2.1, decide_eq_true_eq] at hh
      exact hh
    · intro r hm
      have h := hl r hm
      refine ⟨h.1,?_⟩
      intro i hi hm lane hl
      have hk : earlier bank s w r.term i ≤ copies :=
        (count_matches bank s w r.term i) ▸ (count_le _ i).trans hi.le
      exact h.2 i hi _ hk lane hl hm (by rw [correct _ h.1 _ hi.le _ hk]; simp)
  · rintro ⟨⟨hr,hc,hl⟩,correct⟩
    refine ⟨hr,?_,?_⟩
    · intro t
      have hk : hist[t] ≤ copies := by
        rw [← hc t, ← count_matches]; exact count_le _ _
      refine ⟨(valid_iff ..).mpr ?_, hk, ?_⟩
      · intro i hi k hk
        rw [count_matches]; exact correct _ t.isLt _ hi _ hk
      · rw [correct _ t.isLt _ le_rfl _ hk, hc t]; simp
    · intro r hm
      have h := hl r hm
      refine ⟨h.1, ?_⟩
      intro i hi k hk lane hLane hs hflag
      rw [correct _ h.1 _ hi.le _ hk,decide_eq_true_eq] at hflag
      rw [← hflag]
      exact h.2 _ hi hs _ hLane

/-- Zero-extended lookup of the finite private flag cube. -/
def get {terms copies : ℕ} (f : Fin terms → Fin (copies+1) → Fin (copies+1) → Bool) : Flags :=
  fun t i k => if ht : t < terms then getFlags (f ⟨t,ht⟩) i k else false

/-- A fixed data bank has exactly one satisfying choice of the private flags precisely
when the original profile is valid. Every finite flag position is forced. -/
theorem existsUnique_accept_iff (bank : ℕ → Bool) (copies : ℕ) (s : Port) (w : ℕ)
    (hist : List ℕ) (routes : List Route) :
    (∃! f : Fin hist.length → Fin (copies+1) → Fin (copies+1) → Bool,
      Accept bank copies s w hist routes (get f)) ↔ profileValid bank copies s w hist routes := by
  constructor
  · rintro ⟨f,h,_⟩
    exact ((accept_iff ..).mp h).1
  · intro h
    refine ⟨fun t i k => decide (earlier bank s w t i = k), (accept_iff ..).mpr ⟨h,?_⟩, ?_⟩
    · intro t ht i hi k hk; simp [get,getFlags,ht,hi,hk]
    · intro f hf; funext t i k
      have hi : i.val ≤ copies := by omega
      have hk : k.val ≤ copies := by omega
      simpa [get,getFlags,t.isLt,hi,hk] using ((accept_iff ..).mp hf).2 t t.isLt i hi k hk

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalPaddingPublic

/-! # Public label selection for a packed network

The rational balancing scan runs on the actual oriented crossing edges and
incoming data descriptors. Its numeric labels are decoded into base-`d`
coordinates. The two bounds of Lemma 8.2 then hold for these product labels,
so the rounded block capacity embeds every actual crossing bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Finset

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)
variable {A : Type*} [Fintype A] (recv : A → Cell) (dataWidth : A → ℕ)

/-- Volume, incidence, and variance bounds on the live crossing and incoming
bits. The bound `M` is on bit incidence at a cell, while the algorithm itself
operates on cable and data descriptors. -/
structure PackedLabelBudget (W : ℝ) (M Z : ℕ) : Prop where
  /-- Total live crossing width is at most twice the volume budget. -/
  cableVolume : (Fintype.card (LiveBit N cell) : ℝ) ≤ 2*W
  /-- Total incoming bit volume is at most the volume budget. -/
  dataVolume : (Fintype.card (Balancing.Bits dataWidth) : ℝ) ≤ W
  /-- Live bits incident at either end of a given cell. -/
  cableIncidence : ∀ c : Cell, (univ.filter (fun b : LiveBit N cell =>
    c ∈ ({crossSrc N cell b.1, crossDst N cell b.1} : Finset Cell))).card ≤ M
  /-- Incoming bits delivered to a given cell. -/
  dataIncidence : ∀ c : Cell, (univ.filter (fun b : Balancing.Bits dataWidth => c = recv b.1)).card ≤ M
  /-- The sum of variance bounds is within the squared slack in Lemma 8.2. -/
  variance : (Z : ℝ)^2 * (4*W*M) + Z*(W*M) ≤ (W/(Z : ℝ)^2)^2

omit [Fintype Cell] in
open Filter in
/-- At the paper's alphabet and cell scales the variance inequality follows
uniformly from the volume lower bound and incidence cap. The threshold is
chosen before the packed network, its partition, and its incoming descriptors. -/
theorem eventually_packedLabelBudget {α ξ : ℝ} (hα : 0 < α) (a : ℕ)
    (hgap : 24*α*a + 1/4 < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (W : ℝ) (M : ℕ), (k : ℝ)^(1-ξ)/2 ≤ W → (M : ℝ) ≤ (k : ℝ)^(1/4 : ℝ) →
      ∀ (N : Network D P bits) (cell : N.Site → Cell) (recv : A → Cell) (dataWidth : A → ℕ),
        (Fintype.card (LiveBit N cell) : ℝ) ≤ 2*W → (Fintype.card (Balancing.Bits dataWidth) : ℝ) ≤ W →
        (∀ c : Cell, (univ.filter (fun b : LiveBit N cell =>
          c ∈ ({crossSrc N cell b.1, crossDst N cell b.1} : Finset Cell))).card ≤ M) →
        (∀ c : Cell, (univ.filter (fun b : Balancing.Bits dataWidth => c = recv b.1)).card ≤ M) →
        PackedLabelBudget N cell recv dataWidth W M (labelCount α a k) := by
  filter_upwards [eventually_balancing_slack hα a hgap] with k hk
  intro W M hW hM N cell recv dataWidth hvol hdata hc ha
  exact ⟨hvol, hdata, hc, ha, hk W M hW (Nat.cast_nonneg _) hM⟩

/-- Decode a label code into its base-`d` digits. -/
def decodeProduct (n d : ℕ) (hd : 0 < d) : Fin (d^(n+1)-1+1) ≃ Label (n+1) d :=
  (finCongr (by have := pow_pos hd (n+1); omega)).trans finFunctionFinEquiv.symm

variable [DecidableEq A] [DecidableEq N.Edge]

/-- The integer cell codes output by the public rational label scan. -/
def packedCodes (cs : List Cell) (z : ℕ) : Cell → Fin (z+1) :=
  let bins := Balancing.labelBins (z := z) (crossSrc N cell) (crossDst N cell) recv
    (crossWidth N cell) dataWidth
  Balancing.publicLabels bins (fun j => Balancing.index (bins j)) cs ∅ (fun _ => 0)
    (Balancing.initialMoments bins ∅ (fun _ => 0))

/-- The product labels used to allocate packet intervals for this network. -/
def publicPackedLabel (cs : List Cell) (n d : ℕ) (hd : 0 < d) : Cell → Label (n+1) d :=
  decodeProduct n d hd ∘ packedCodes N cell recv dataWidth cs (d^(n+1)-1)

/-- On the real packed network the public product labels simultaneously balance
every ordered cable bin and every incoming data bin. -/
theorem publicPackedLoads (cs : List Cell) (hcs : cs.toFinset = univ) (n d : ℕ) (hd : 0 < d)
    {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1))) :
    let label := publicPackedLabel N cell recv dataWidth cs n d hd
    (∀ u v, Balancing.load (Balancing.cable (fun b : LiveBit N cell => crossSrc N cell b.1)
      (fun b : LiveBit N cell => crossDst N cell b.1) u v) label ≤ 4*W/(d^(n+1) : ℕ)^2) ∧
    ∀ u, Balancing.load (Balancing.datum (fun b : Balancing.Bits dataWidth => recv b.1) u)
      label ≤ 4*W/(d^(n+1) : ℕ) := by
  let Z := d^(n+1)
  let z := Z-1
  have hZ : 0 < Z := pow_pos hd _
  have hz : z+1 = Z := by dsimp only [z]; omega
  have hzR : (z : ℝ)+1 = Z := by exact_mod_cast hz
  have hnum := h.variance
  change (Z : ℝ)^2 * (4*W*M) + Z*(W*M) ≤ (W/(Z : ℝ)^2)^2 at hnum
  rw [← hzR] at hnum
  obtain ⟨hc,ha⟩ := Balancing.public_labels_balanced (z := z) (crossSrc N cell) (crossDst N cell)
    recv (crossWidth N cell) dataWidth cs hcs W M (fun e => e.property)
    h.cableVolume h.dataVolume h.cableIncidence h.dataIncidence hnum
  rw [hzR] at hc ha
  refine ⟨balanced_decode (decodeProduct n d hd) (crossSrc N cell) (crossDst N cell)
    (crossWidth N cell) (packedCodes N cell recv dataWidth cs z) (fun e => e.property) _ hc, ?_⟩
  intro u
  have hx := ha ((decodeProduct n d hd).symm u)
  simpa only [Balancing.load, Balancing.datum, Balancing.hit, mem_singleton, forall_eq,
    publicPackedLabel, Function.comp_apply, ← Equiv.eq_symm_apply, packedCodes, z, Z] using hx

/-- The actual crossing bits embed into the rounded common block capacity using
the deterministically selected labels. -/
noncomputable def publicPackedEmbedding (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (hcs : cs.toFinset = univ) (n d : ℕ) (hd : 0 < d) {bc : ℕ} (hb : 0 < bc)
    {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1))) :
    LiveBit N cell ↪ Slot n d (blocksFor W bc (d^(n+1))) bc :=
  balancedPackedEmbedding N cell ord (publicPackedLabel N cell recv dataWidth cs n d hd)
    ((Nat.cast_nonneg _).trans h.dataVolume) hb (pow_pos hd _) (publicPackedLoads N cell recv dataWidth
      cs hcs n d hd h).1

/-- A real crossing bit is placed in the bin of its two public labels, at its
within-edge ordinal after the widths of preceding edges in the same bin. -/
theorem publicPackedEmbedding_address (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (hcs : cs.toFinset = univ) (n d : ℕ) (hd : 0 < d) {bc : ℕ} (hb : 0 < bc)
    {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1)))
    (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let label := publicPackedLabel N cell recv dataWidth cs n d hd
    let s := publicPackedEmbedding N cell recv dataWidth ord cs hcs n d hd hb h ⟨e,j⟩
    s.1 = (label (crossSrc N cell e), label (crossDst N cell e)) ∧
      s.2.val = intervalStart (cablePair ord (crossSrc N cell) (crossDst N cell) label)
        (crossWidth N cell ∘ ord.symm) (ord e) + j.val := by
  exact packedSlot_address N cell ord _ _ _ _ e j

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalDeclarationBudget

/-! # The physical communication budget for the declared cut

The singleton bits are enumerated once for each ordered label pair and each
padded offset. Packet contributions come from the widths of the edges of the
selected ordinary summand. Identifying the two finite sums with the loads of
Section 8.2 applies (8.1) to the concrete least minimizing coordinate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP VPVNP.MotifBase
open scoped Classical BigOperators

/-- Counting the individual retained bit slots that change the coordinate
is exactly the singleton load defined by counting destinations per source. -/
theorem singleSlot_cross_sum (n d blocks width : ℕ) (j : Fin (n+1)) :
    (∑ z : SingleSlot n d blocks width, (decide (z.1.val.1 j ≠ z.1.val.2 j)).toNat) =
      singletonLoad n d blocks width j := by
  let single (p : Label (n+1) d × Label (n+1) d) := ¬∀ i, p.1 i ≠ p.2 i
  let cost (p : Label (n+1) d × Label (n+1) d) := (blocks*width) * (decide (p.1 j ≠ p.2 j)).toNat
  change (∑ z : {p // single p} × Fin (blocks*width), (decide (z.1.val.1 j ≠ z.1.val.2 j)).toNat) = _
  rw [Fintype.sum_prod_type]
  change (∑ p : {p // single p}, ∑ _ : Fin (blocks*width), (decide (p.val.1 j ≠ p.val.2 j)).toNat) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (∑ z : {p // single p}, cost z.val) = _
  rw [← Finset.sum_subtype (p := single) (Finset.univ.filter single) (fun _ => by simp) cost,
    Finset.sum_filter, Fintype.sum_prod_type]
  unfold singletonLoad
  apply Finset.sum_congr rfl
  intro u _
  have hc : ((singletons u).filter fun v => u j ≠ v j).card =
      ∑ v ∈ singletons u, if u j ≠ v j then (1 : ℕ) else 0 := by
    simpa only [Nat.cast_id] using (Finset.sum_boole (R := ℕ) (fun v : Label (n+1) d => u j ≠ v j) (singletons u)).symm
  rw [hc, Finset.mul_sum, singletons, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  change (if single (u,v) then cost (u,v) else 0) =
    (if ∃ i, v i = u i then blocks*width*(if u j ≠ v j then 1 else 0) else 0)
  have hs : single (u,v) ↔ ∃ i, v i = u i := by simp [single, eq_comm]
  by_cases ha : single (u,v)
  · rw [ite_eq_left ha, ite_eq_left (hs.mp ha)]
    by_cases he : u j = v j <;> simp [cost, he]
  · rw [ite_eq_right ha, ite_eq_right (mt hs.mpr ha)]

variable {n d blocks K h : ℕ}

/-- The width computed by the physical declaration is the sum of the actual
selected edge load and the retained singleton load. -/
theorem cutWidth_eq_load (b s : ℕ) (select : Packet n d blocks → Selector n K h) (j : Fin (n+1)) :
    (cutWidth b s select j : ℝ) =
      edgeLoad (fun p e => (payload (onEdge s) (select p).2 e : ℝ)) j + singletonLoad n d blocks (h*b) j := by
  unfold cutWidth
  rw [Fintype.sum_sum_type]
  simp only [crossCount, singleSlot_cross_sum, edgeLoad, Nat.cast_add, Nat.cast_sum]

/-- Equation (8.1) for the grouping coordinate in the unique passing physical
declaration, including one fixed selector encoding per packet. -/
theorem chosen_coordinate_budget (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (hd : 0 < d) {η : ℝ} (hη : 0 ≤ η)
    (hwidth : ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
      2 * 2^n * Real.sqrt (n+1) * (h*b : ℕ))
    (hsel : (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η * (h*b : ℕ)) :
    (cutWidth b s select (chosen b s select) : ℝ) +
        ∑ _p : Packet n d blocks, (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤
      padded n d blocks (h*b) * (2/Real.sqrt (n+1) + (n+1)/d + η) := by
  obtain ⟨i, _, hi⟩ := coordinate_budget n d blocks (h*b) hd hη
    (fun p e => (payload (onEdge s) (select p).2 e : ℝ))
    (fun _ => (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ))
    (fun p => hwidth (select p).2) (fun _ => hsel)
  rw [← cutWidth_eq_load b s select i] at hi
  have hm : cutWidth b s select (chosen b s select) ≤ cutWidth b s select i := firstMinimum_le _ i
  exact (add_le_add_left (Nat.cast_le.mpr hm) _).trans hi

/-- Every field admits arbitrarily large block widths and ordinary antipodal
packet identities whose true selectors satisfy the physical declaration budget
for every positive alphabet size and every block count. -/
theorem exists_identity_with_chosen_budget (F : Type*) [Field F] (n B : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ b h K s : ℕ, B ≤ h*b ∧ 0 < h*b ∧ 1 ≤ K ∧
      BaseIdentity F (@start n) (@stop n) Prod.fst head (fun _ => b) (onEdge s) K h ∧
      ∀ d blocks : ℕ, 0 < d → ∀ select : Packet n d blocks → Selector n K h,
        (cutWidth b s select (chosen b s select) : ℝ) +
          ∑ _p : Packet n d blocks, (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤
        padded n d blocks (h*b) * (2/Real.sqrt (n+1) + (n+1)/d + η) := by
  obtain ⟨b, h, K, s, hB, hb, hK, hident, hsel, hw⟩ := antipodal_wire_identity F n B η hη
  exact ⟨b, h, K, s, hB, hb, hK, hident,
    fun _ _ hd select => chosen_coordinate_budget b s select hd hη.le hw hsel⟩

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalContraction

/-! # The global tagged cube contraction in Sections 8 and 11

A path guesses private wire words once per cell, singleton bits once globally,
each cube's independent endpoint words and selector, and its shared internal
edge words. The product of the actual local records carries both parameter
exponents and all table-position multiplicities. Zero padding rejects extra
histories. This gives the coefficient identity (11.2) at every external input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal.CellEntries MvPolynomial
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0073 (passed_counters)
open scoped Classical

set_option synthInstance.maxSize 768

variable {n d blocks b h K s D : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] {Param Gadget E : Type*} [CommRing E]
variable (N : Network D P bits) (cell : N.Site → Cell)

/-- One complete path after expanding all ordered label pairs at the
publicly chosen block width. Supply assignments depend on their actual selectors. -/
abbrev Path (n d blocks b h K s : ℕ) :=
  (∀ c, N.InsideAssignment cell c) × (SingleSlot n d blocks (h*b) → Bool) ×
    (Packet n d blocks → Ports (fun _ : Ends n => h*b)) ×
    ((u : Packet n d blocks → Selector n K h) × (∀ i, (packetNetwork D b s (u i)).Assignment))

/-- Multiply every cell and cube table event for this path. This includes
tagged unary factors and distinguishes a failed check from a zero scalar. -/
noncomputable def pathTag (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (a : Path N cell n d blocks b h K s) : Entry Param Gadget :=
  globalEntry pos D (host N cell slot tags x a.1) a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2

private theorem sum_two {A R : Type*} [AddCommMonoid R] {l r : Fintype A} {f g : A → R}
    (h : ∀ x, f x = g x) :
    ∑ x ∈ @Finset.univ A l, f x = ∑ x ∈ @Finset.univ A r, g x :=
  Finset.sum_congr (congrArg (@Finset.univ A) (Subsingleton.elim _ _)) (fun x _ => h x)

private theorem packet_explicit {I Sing : Type} [Fintype I] [Fintype Sing]
    (ww : Fintype (Sing → Bool)) (xx : Fintype (I → Ports (fun _ : Ends n => h*b)))
    (uu : Fintype (I → Selector n K h))
    (zz : ∀ u : I → Selector n K h, Fintype (∀ i, (packetNetwork D b s (u i)).Assignment))
    (yy : Fintype (I → Vertex n → Fin (h*b) → Bool))
    (pos : I → TableEntry n b h K s → Gadget) (values : Gadget → E)
    (ht : ∀ i, ValidTables (values ∘ pos i))
    (f : (Sing → Bool) → (I → Ports (fun _ : Ends n => h*b)) → Entry Param Gadget) :
    (∑ w ∈ @Finset.univ _ ww, ∑ x ∈ @Finset.univ _ xx, ∑ u ∈ @Finset.univ _ uu,
      ∑ z ∈ @Finset.univ _ (zz u), interpret values (globalEntry pos D f w x u z)) =
    ∑ w ∈ @Finset.univ _ ww, ∑ y ∈ @Finset.univ _ yy, interpret values (f w (fun i p => y i p.1)) := by
  refine Eq.trans ?_ ((packet_global_expansion pos values ht D f).trans ?_)
  · exact sum_two fun _ => sum_two fun _ => sum_two fun _ => sum_two fun _ => rfl
  · exact sum_two fun _ => sum_two fun _ => rfl

/-- Summing the actual physical paths over all local selectors recovers the
original tagged cell network as an equality of formal polynomials. -/
theorem value_eq_physical_paths (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (values : Gadget → E) (ht : ∀ i, ValidTables (values ∘ pos i)) :
    N.value (fun v r p => interpret values (tags v r p)) x =
      ∑ a : Path N cell n d blocks b h K s, interpret values (pathTag N cell slot tags x pos a) := by
  rw [← sum_common_eq_value N cell slot tags values x]
  simp only [Path, Fintype.sum_prod_type, Fintype.sum_sigma, pathTag]
  apply Finset.sum_congr rfl
  intro inside _
  exact (packet_explicit inferInstance inferInstance inferInstance (fun _ => inferInstance)
    inferInstance pos values ht (host N cell slot tags x inside)).symm

/-- Equation (11.2) with its literal passing path condition, exponent test
and scalar multiplicity product. A zero-valued selected scalar retains its
own address and count in the path record. -/
theorem coefficient_eq_passing_paths (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (values : Gadget → E) (ht : ∀ i, ValidTables (values ∘ pos i)) (μ : Param →₀ ℕ) :
    let record := pathTag N cell slot tags x pos
    (N.value (fun v r p => interpret values (tags v r p)) x).coeff μ =
      ∑ a ∈ Finset.univ.filter (fun a => record a ≠ 0 ∧ (counters (record a)).1 = μ),
        (counters (record a)).2.prod fun g m => values g ^ m := by
  intro tag
  rw [value_eq_physical_paths N cell slot tags x pos values ht, coeff_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  change (interpret values (tag a)).coeff μ = _
  by_cases htag : tag a = 0
  · simp [htag]
  · have eq := congrArg (interpret values) (passed_counters htag)
    rw [← eq, interpret_passed, coeff_monomial]
    simp [htag, eq_comm]

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchAffineRows

/-! # The selected affine slice rows on the graph deformation

Clear each degree-one graph slice in the original parameters, evaluate the chosen
target on the generic component, and obtain the actual roots and nonzero Jacobian
in those parameters. The fiber and the affine equations use the same slice polynomials.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I K T L : Type*} [Field K] [Field T] [Field L] [Algebra K T] [Algebra K L]
  [Algebra T L] [IsScalarTower K T L] {m d : ℕ}

/-- Graph-coordinate numerators in the original affine parameters. -/
noncomputable def affineGraphNums (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m)) :
    Option (Fin m) ⊕ I → MvPolynomial (Fin m) K :=
  Sum.elim affineChartDen (fun i => Y i * affineChartDen k)

/-- Numerator of a degree-one graph slice expressed in the original affine parameters. -/
noncomputable def affineSlice (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (row : MvPolynomial (Option (Fin m) ⊕ I) K) : MvPolynomial (Fin m) K :=
  clearedSubstitution (affineChartDen k) (affineGraphNums Y k) 1 row

/-- A linear graph slice gives an affine numerator of degree at most `d + 1`. -/
theorem affineSlice_degree (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (row : MvPolynomial (Option (Fin m) ⊕ I) K) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (hr : row.totalDegree ≤ 1) : (affineSlice Y k row).totalDegree ≤ d+1 := by
  have hd := (affineChart_degrees (K := K) k).1
  have hn (j) : (affineGraphNums Y k j).totalDegree ≤ d+1 := by
    cases j with
    | inl l => exact (affineChart_degrees (K := K) l).1.trans (by omega)
    | inr i => exact (totalDegree_mul ..).trans (Nat.add_le_add (hY i) hd)
  simpa only [affineSlice, one_mul] using clearedSubstitution_degree (affineChartDen k)
    (affineGraphNums Y k) (hd.trans (by omega)) hn row hr

/-- The graph map whose fiber at `v` is the deformation (9.1) at generic `t`. -/
noncomputable def displacementMap (k : Option (Fin m)) (t : T)
    (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K) (i : Fin m) :
    MvPolynomial (Option (Fin m) ⊕ I) T :=
  X (.inl (chartIndex k i)) + C t⁻¹ * map (algebraMap K T) (D i)

private theorem mapDegree (p : MvPolynomial I K) :
    (map (algebraMap K T) p).totalDegree = p.totalDegree := by
  simp only [totalDegree, support_map_of_injective _ (algebraMap K T).injective]

/-- Select the finite advice-field target for the specified degree-one graph rows. -/
theorem choose_affine_slice_target (E₀ : Type*) [Field E₀] [Fintype E₀] [Algebra E₀ K] [IsAlgClosed K]
    [Infinite T] [Algebra (Polynomial K) T] [IsScalarTower K (Polynomial K) T]
    [IsFractionRing (Polynomial K) T] (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (hY : ∀ i, (Y i).totalDegree ≤ d) (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K)
    (hD : ∀ i, (D i).totalDegree ≤ 1) :
    let t := algebraMap (Polynomial K) T Polynomial.X
    let A := fun i => map (algebraMap K T) (affineSlice Y k (D i))
    let s := m*(2*(d+1))
    ∃ E : IntermediateField E₀ K, Finite E ∧ Nat.card E ≤ Fintype.card E₀ * max (displacementDegree m d (d+1)) 1 ∧
      ∃ (v : Fin m → E) (f : MvPolynomial (Fin m) T), eval (fun i => algebraMap K T (v i : K)) f ≠ 0 ∧
        ∃ q : MvPolynomial (Option (Fin m) ⊕ I) T,
          graphChartMap (fun i => map (algebraMap K T) (Y i)) k
            (aeval (displacementMap k t D) f - affineChartException k t A s * q) = 0 := by
  let t := algebraMap (Polynomial K) T Polynomial.X
  have hψ (i) : (displacementMap k t D i).totalDegree ≤ 1 := by
    apply (totalDegree_add ..).trans (max_le (by simp) _)
    exact (totalDegree_mul ..).trans (by simpa only [totalDegree_C, zero_add, mapDegree] using hD i)
  exact exists_good_affine_target E₀ (fun i => map (algebraMap K T) (Y i)) k
    (fun i => (mapDegree (T := T) _).trans_le (hY i)) (fun i => affineSlice Y k (D i))
    (by omega) (fun i => affineSlice_degree Y k _ hY (hD i)) (displacementMap k t D) hψ

private theorem aeval_map_tower {σ : Type*} (x : σ → L) (p : MvPolynomial σ K) :
    aeval x (map (algebraMap K T) p) = aeval x p := by
  rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq K T L]
  rfl

private theorem root_finite_chart (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (φ : ChartRing Y k →ₐ[K] L) (hk : homogeneousParameters (Fin m) K k ≠ 0)
    (hd : φ (chartRatio Y k none) ≠ 0) :
    let z := Sum.elim (fun j => φ (chartRatio Y k j)) (fun i => φ (chartOutput Y k i))
    let x := chartParameters Y k φ
    ∀ j, z j * aeval x (affineChartDen (K := K) k) = aeval x (affineGraphNums Y k j) := by
  intro z x
  have hgen : chartRatio Y k k = 1 := by
    apply Subtype.ext
    change aeval (graphValues Y k) (X (.inl k)) = 1
    rw [aeval_X]; exact div_self hk
  have hkey : z (.inl k) = 1 := by change φ (chartRatio Y k k) = 1; rw [hgen, map_one]
  have hx (i) : z (.inl (some i)) / z (.inl none) = x i := rfl
  have hden : aeval x (affineChartDen (K := K) k) = (z (.inl none))⁻¹ := by
    cases k with
    | none => simp [affineChartDen, hkey]
    | some j => rw [affineChartDen, Option.elim_some, aeval_X, ← hx, hkey, one_div]
  intro j
  cases j with
  | inl j =>
    rw [hden]
    cases j with
    | none => exact (mul_inv_cancel₀ hd).trans (map_one _).symm
    | some j => simpa only [affineGraphNums, Sum.elim_inl, affineChartDen, Option.elim_some,
        aeval_X, ← div_eq_mul_inv] using hx j
  | inr i =>
    change φ (chartOutput Y k i) * _ = aeval x (Y i * affineChartDen k)
    rw [map_mul, chartOutput_specializes Y k φ hd i]

/-- At every generic component root of the graph deformation the affine row equations
vanish and their actual Jacobian is invertible. -/
theorem affine_slice_component_root [Infinite K] (Y : I → MvPolynomial (Fin m) K)
    (k : Option (Fin m)) (hk : homogeneousParameters (Fin m) K k ≠ 0)
    (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K) (hD : ∀ i, (D i).totalDegree ≤ 1)
    (hY : ∀ i, (Y i).totalDegree ≤ d) (t : T) (ht : t ≠ 0)
    (v : Fin m → T) (f : MvPolynomial (Fin m) T) (hv : eval v f ≠ 0)
    (q : MvPolynomial (Option (Fin m) ⊕ I) T)
    (he : graphChartMap (fun i => map (algebraMap K T) (Y i)) k
      (aeval (displacementMap k t D) f -
        affineChartException k t (fun i => map (algebraMap K T) (affineSlice Y k (D i))) (m*(2*(d+1))) * q) = 0)
    (φ : ChartRing Y k →ₐ[K] L)
    (hroot : ∀ i, φ ((graphChartAlgHom Y k).rangeRestrict (D i)) +
      algebraMap T L t * (φ (chartRatio Y k (chartIndex k i)) - algebraMap T L (v i)) = 0) :
    φ (chartRatio Y k none) ≠ 0 ∧
      let x := chartParameters Y k φ
      let A := fun i => map (algebraMap K T) (affineSlice Y k (D i))
      (∀ i, aeval x (affineRow k t A v i) = 0) ∧
      (Matrix.of fun i j => aeval x (pderiv j (affineRow k t A v i))).det ≠ 0 := by
  let z := Sum.elim (fun j => φ (chartRatio Y k j)) (fun i => φ (chartOutput Y k i))
  let x := chartParameters Y k φ
  let A (i) := map (algebraMap K T) (affineSlice Y k (D i))
  have hmap : aeval (R := K) z = φ.comp (graphChartAlgHom Y k).rangeRestrict := by
    ext j
    rw [aeval_X, AlgHom.comp_apply]
    cases j <;> rfl
  have hz : RingHom.ker (graphChartMap Y k) ≤ RingHom.ker (aeval (R := K) z).toRingHom := by
    intro p hp
    change aeval z p = 0
    rw [hmap, AlgHom.comp_apply]
    have h : (graphChartAlgHom Y k).rangeRestrict p = 0 := by
      apply Subtype.ext
      change (graphChartAlgHom Y k).toRingHom p = 0
      rwa [graphChartAlgHom_toRingHom]
    rw [h, map_zero]
  have hr (i) : aeval z (D i) + algebraMap T L t * (z (.inl (chartIndex k i)) - algebraMap T L (v i)) = 0 := by
    rw [hmap, AlgHom.comp_apply]
    exact hroot i
  have hψ (i) : aeval z (displacementMap k t D i) = algebraMap T L (v i) := by
    simp only [displacementMap, map_add, map_mul, aeval_X, aeval_C, map_inv₀, aeval_map_tower]
    have hn := (map_ne_zero_iff (algebraMap T L) (algebraMap T L).injective).mpr ht
    field_simp [hn]
    linear_combination hr i
  have hJ := affineDisplacementJacobian_degree k t A (d := d+1) (by omega)
    (fun i => (mapDegree (T := T) _).trans_le (affineSlice_degree Y k _ hY (hD i)))
  obtain ⟨hd, hreg⟩ := good_affine_target_nonsingular Y k t A _ hJ _ f q he z hz v hv hψ
  have hchart := root_finite_chart Y k φ hk hd
  have ha (i) : aeval x (affineSlice Y k (D i)) = aeval z (D i) * aeval x (affineChartDen (K := K) k) := by
    rw [affineSlice, eval_clearedSubstitution x z _ _ hchart _ (hD i), pow_one]
  have hu (i) : z (.inl (chartIndex k i)) * aeval x (affineChartDen (K := K) k) =
      aeval x (affineChartDen (K := K) (chartIndex k i)) := hchart (.inl (chartIndex k i))
  have hconstant (j) : aeval (R := T) x (affineChartDen j) = aeval (R := K) x (affineChartDen j) := by
    cases j <;> simp [affineChartDen]
  have roots (i) : aeval x (affineRow k t A v i) = 0 := by
    simp only [affineRow, map_sub, map_add, map_mul, aeval_C, A, aeval_map_tower, ha, hconstant]
    change _ + _ * aeval (R := T) x (affineChartDen (chartIndex k i)) - _ = 0
    rw [hconstant, ← hu]
    linear_combination aeval x (affineChartDen (K := K) k) * hr i
  exact ⟨hd, roots, hreg roots⟩

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchAdviceBits

/-! # Bit lengths of the finite fields used to choose the branch

The parameter count and degree are polynomial in the paper's size parameter `M`.
The number of output coordinates and their scalar exponents can be exponential. Every
extension-cardinality threshold used to choose the slices and the displacement vector
has polynomial binary logarithm under precisely these bounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP VPVNP.RadicalCertificate

private theorem clog_max {f g : ℕ → ℕ}
    (hf : PolynomiallyBounded (fun m ↦ Nat.clog 2 (f m)))
    (hg : PolynomiallyBounded (fun m ↦ Nat.clog 2 (g m))) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (max (f m) (g m))) :=
  (PolynomiallyBounded.clog_add hf hg).of_le fun m ↦ Nat.clog_mono_right _ (by omega)

private theorem perron_clog {h d : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hd : PolynomiallyBounded (fun m ↦ Nat.clog 2 (d m))) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (perronSimplexBound (h m) (d m))) := by
  let c := fun k ↦ (PolynomiallyBounded.const k).clog
  exact PolynomiallyBounded.clog_mul (c 2) (PolynomiallyBounded.clog_pow
    (PolynomiallyBounded.clog_mul (c 2) (PolynomiallyBounded.clog_add hd (c 1))) hh)

private theorem fiber_pin_clog {h d : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hd : PolynomiallyBounded (fun m ↦ Nat.clog 2 (d m))) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (fiberPinBound (h m) (d m))) := by
  let c := PolynomiallyBounded.const
  have hH := PolynomiallyBounded.clog_pow (PolynomiallyBounded.clog_mul (c 2).clog hd)
    ((c 4).mul (hh.add (c 2)))
  exact PolynomiallyBounded.clog_mul (c 2).clog (PolynomiallyBounded.clog_pow
    (PolynomiallyBounded.clog_add (PolynomiallyBounded.clog_add hH hd) (c 1).clog) hh)

private theorem mixture_clog {h d B n : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hd : PolynomiallyBounded d) (hB : PolynomiallyBounded (fun m ↦ Nat.clog 2 (B m)))
    (hn : PolynomiallyBounded (fun m ↦ Nat.clog 2 (n m))) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (mixtureBound (h m) (B m) (n m) (d m))) := by
  let c := PolynomiallyBounded.const
  have hrad := PolynomiallyBounded.clog_pow (PolynomiallyBounded.clog_mul
    (clog_max hB (c 1).clog) (((hh.add (c 1)).mul hd).add (c 1)).clog) hh
  exact PolynomiallyBounded.clog_mul (PolynomiallyBounded.clog_mul hB hn)
    (PolynomiallyBounded.clog_mul (hh.add (c 1)).clog hrad)

/-- The finite constant grid for all fiber cuts has polynomial bit length, even with
exponentially many output coordinates and exponentially large slice exponents. -/
theorem sliceGridBound_clog {h d B n : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hd : PolynomiallyBounded d) (hB : PolynomiallyBounded (fun m ↦ Nat.clog 2 (B m)))
    (hn : PolynomiallyBounded (fun m ↦ Nat.clog 2 (n m))) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (sliceGridBound (h m) (d m) (B m) (n m))) := by
  let c := PolynomiallyBounded.const
  have hgeom := clog_max (c 3).clog (PolynomiallyBounded.clog_mul (c 2).clog
    (perron_clog (hh.add (c 2)) (hd.add (c 3)).clog))
  exact clog_max (fiber_pin_clog (hh.add (c 1)) hgeom) (mixture_clog hh (hd.add (c 1))
    (PolynomiallyBounded.clog_add (PolynomiallyBounded.clog_add hB hh.clog) (c 1).clog)
    (PolynomiallyBounded.clog_add (hh.add (c 1)).clog hn))

/-- The exceptional polynomial in the generic displacement variables has singly
exponential degree, measured in the same size parameter as the grid for the fiber. -/
theorem displacementDegree_clog {h d r : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hd : PolynomiallyBounded d) (hr : PolynomiallyBounded r) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (displacementDegree (h m) (d m) (r m))) := by
  let c := PolynomiallyBounded.const
  exact perron_clog (hh.add (c 1))
    ((((hh.mul ((c 2).mul hr)).add (c 1)).mul (hd.add (c 1))).add (c 1)).clog

/-- Each extension produced by the grid construction keeps polynomial bit length. -/
theorem grid_field_card_clog {q e D : ℕ → ℕ}
    (hq : PolynomiallyBounded (fun m ↦ Nat.clog 2 (q m)))
    (hD : PolynomiallyBounded (fun m ↦ Nat.clog 2 (D m)))
    (he : ∀ m, e m ≤ q m * max (D m) 1) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (e m)) :=
  (PolynomiallyBounded.clog_mul hq (clog_max hD (PolynomiallyBounded.const 1).clog)).of_le
    fun m ↦ Nat.clog_mono_right _ (he m)

/-- The entire matrix of row advice (one scalar, offset, target and `h` slopes per row)
requires polynomially many bits over the final field. -/
theorem slice_advice_bits {h e : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (he : PolynomiallyBounded (fun m ↦ Nat.clog 2 (e m))) :
    PolynomiallyBounded (fun m ↦ h m * (h m + 3) * Nat.clog 2 (e m)) :=
  (hh.mul (hh.add (PolynomiallyBounded.const 3))).mul he

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCellWireView

/-! # Viewing one cell's physical wire inputs as a network assignment

Every incident edge has one unambiguous word, supplied at a crossing or
guessed at an internal wire. Extending these words by zero away from the
cell provides a full network assignment with exactly the local checker reads.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing
open scoped Classical

variable {D m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {C : Type} (cell : N.Site → C) (c : C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Complete the physical cable words at this cell to an assignment on the full layout. -/
noncomputable def assignment (g : Fin (guessedSize N cell c) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) : N.Assignment := fun e k =>
  if hi : cell (N.src e) = c ∧ cell (N.dst e) = c then
    guessedWords N cell c edgeID g ⟨e,hi⟩ k
  else if ho : cell (N.src e) = c ∨ cell (N.dst e) = c then
    let cross : cell (N.src e) ≠ cell (N.dst e) := fun h => hi (by rcases ho with h'|h' <;> simp_all)
    suppliedWords N cell c edgeID portID x (.inl ⟨⟨e,cross⟩,ho⟩) k
  else false

/-- Every original site in the cell sees the completed assignment at every incident bit. -/
theorem assignment_wire (g : Fin (guessedSize N cell c) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (v : {v : N.Site // cell v = c}) (e : {e : N.Edge // N.src e = v.val ∨ N.dst e = v.val})
    (k : Fin (N.width e.val)) :
    (wire N cell c edgeID portID v e k).elim g x = assignment N cell c edgeID portID g x e.val k := by
  have hv : cell (N.src e.val) = c ∨ cell (N.dst e.val) = c := e.property.imp
    (fun h => (congrArg cell h).trans v.property) (fun h => (congrArg cell h).trans v.property)
  by_cases hs : cell (N.src e.val) = cell (N.dst e.val)
  · have hi : cell (N.src e.val) = c ∧ cell (N.dst e.val) = c := by rcases hv with h|h <;> simp_all
    simp only [assignment,dite_eq_left hi,wire,dite_eq_left hs]
    rfl
  · have hi : ¬ (cell (N.src e.val) = c ∧ cell (N.dst e.val) = c) := fun h => hs (h.1.trans h.2.symm)
    simp only [assignment,dite_eq_right hi,dite_eq_left hv,wire,dite_eq_right hs,Sum.elim_inr]
    rfl

/-- A local bank lookup at the canonical cable base reads this full assignment. -/
theorem assignment_at (aux : N.Site → ℕ) (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c aux) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (v : {v : N.Site // cell v = c}) (e : {e : N.Edge // N.src e = v.val ∨ N.dst e = v.val})
    (k : Fin (N.width e.val)) :
    CellSparse.lookup (bank N cell c aux g a x) (wireBase N cell c edgeID portID aux v e + k.val) =
      assignment N cell c edgeID portID g x e.val k :=
  (wire_at N cell c edgeID portID aux g a x v e k).trans (assignment_wire N cell c edgeID portID g x v e k)

/-- Complete the actual external port inputs of a cell by zero at other cells. -/
noncomputable def external (x : Fin (suppliedSize N cell c) → Bool) : Ports bits := fun p k =>
  if h : cell (N.attach p) = c then suppliedWords N cell c edgeID portID x (.inr ⟨p,h⟩) k else false

/-- The exterior word read at an attached argument port agrees with its physical
address in the supplied bit block. -/
theorem external_port (x : Fin (suppliedSize N cell c) → Bool) (v : {v : N.Site // cell v = c})
    (p : {p : P // N.attach p = v.val}) (k : Fin (bits p.val)) :
    x (port N cell c edgeID portID v p k) = external N cell c edgeID portID x p.val k := by
  have h := (congrArg cell p.property).trans v.property
  rw [external,dite_eq_left h]
  rfl

/-- Lookup at the external base yields the completed external-port assignment. -/
theorem external_at (aux : N.Site → ℕ) (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c aux) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (v : {v : N.Site // cell v = c}) (p : {p : P // N.attach p = v.val}) (k : Fin (bits p.val)) :
    CellSparse.lookup (bank N cell c aux g a x) (portBase N cell c edgeID portID aux v p + k.val) =
      external N cell c edgeID portID x p.val k :=
  (port_at N cell c edgeID portID aux g a x v p k).trans (external_port N cell c edgeID portID x v p k)

end Packing.CellAddresses

end BorderVNP
end Computability
end OAI

end
