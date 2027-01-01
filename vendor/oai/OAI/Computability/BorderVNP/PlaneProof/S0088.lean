module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0080
public import OAI.Computability.BorderVNP.PlaneProof.S0073
public import OAI.Computability.BorderVNP.PlaneProof.S0065
public import OAI.Computability.BorderVNP.PlaneProof.S0078
public import OAI.Computability.BorderVNP.PlaneProof.S0037
public import OAI.Computability.BorderVNP.PlaneProof.S0074
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import OAI.Computability.BorderVNP.PlaneProof.S0081
public import OAI.Computability.BorderVNP.PlaneProof.S0057
public import OAI.Computability.BorderVNP.PlaneProof.S0050

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteProductReplay

/-! # Bijection on physical choice tapes under field instrumentation

The field accumulator changes only the next control label. Supplying the same
choice bits to the original and augmented stack programs yields identical
stacks and elapsed time, and one uniquely determined final field element.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldStack

open VPVNP.RAMTape TeamPrivateFragment
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0065 (step_unique)
variable {K Q : Type} [DecidableEq K] {F : Type*} [Field F] [Fintype F]

omit [DecidableEq K] in
private theorem replay_row (c : StackCode K Q) (w : Q → F) (q : Q) (bs : List Bool) (acc : F) :
    replay (productCode c w) ((q,Fintype.equivFin F acc),bs) =
      (replay c (q,bs)).rename id (fun z => ((z.1,Fintype.equivFin F (acc*w q)),z.2)) := by
  cases op : c q with
  | choose l h => cases bs with
    | nil => simp [replay,productCode,op,StackOp.rename]
    | cons b bs => cases b <;> simp [replay,productCode,op,StackOp.rename]
  | _ => simp [replay,productCode,op,StackOp.rename,Function.comp_def]

private theorem lift_step (c : StackCode K Q) (w : Q → F) {q s u out}
    (h : StackStep (replay c) q s u out) (acc : F) :
    StackStep (replay (productCode c w)) ((q.1,Fintype.equivFin F acc),q.2) s
      ((u.1,Fintype.equivFin F (acc*w q.1)),u.2) out := by
  cases h with
  | push h => exact .push (by rw [replay_row,h]; rfl)
  | @pop k f h =>
    exact .pop (k := k) (f := fun b => (((f b).1,Fintype.equivFin F (acc*w q.1)),(f b).2))
      (by rw [replay_row,h]; rfl)
  | goto h => exact .goto (by rw [replay_row,h]; rfl)

/-- Every replay on the original program has a field-augmented replay with exactly
the same steps, consumed choice suffix and stack contents. -/
theorem replay_lift (c : StackCode K Q) (w : Q → F) {q s u out t}
    (h : StackRuns (replay c) t q s u out) (acc : F) :
    ∃ v : F, StackRuns (replay (productCode c w)) t ((q.1,Fintype.equivFin F acc),q.2) s
      ((u.1,Fintype.equivFin F v),u.2) out := by
  induction h generalizing acc with
  | nil => exact ⟨acc,.nil ..⟩
  | cons step _ ih =>
    obtain ⟨v,tail⟩ := ih (acc * w _)
    exact ⟨v,.cons (lift_step c w step acc) tail⟩

/-- Forgetting the finite control's accumulator recovers the literal original replay. -/
theorem replay_project (c : StackCode K Q) (w : Q → F) {q s u out t bs rest v v'}
    (h : StackRuns (replay (productCode c w)) t ((q,v),bs) s ((u,v'),rest) out) :
    StackRuns (replay c) t (q,bs) s (u,rest) out := by
  have lift := TeamLink.replay_lift h c id Function.injective_id Prod.fst s (by
    rintro ⟨z,i⟩ _
    simp only [productCode]
    cases c z <;> rfl)
  have same (b : Stacks K) : installStacks id s b = b := funext fun i => installStacks_at Function.injective_id s b i
  simpa only [same] using lift

private theorem same_end {R : Type} {C : StackCode K R} {t q s u v out out'}
    (h : StackRuns C t q s u out) (h' : StackRuns C t q s v out') : u = v ∧ out = out' := by
  induction h with
  | nil => cases h'; exact ⟨rfl,rfl⟩
  | cons step _ ih =>
    cases h' with
    | cons step' tail =>
      have eq : _ ∧ _ := show _ from step_unique step step'
      obtain ⟨rfl,rfl⟩ := eq
      exact ih tail

/-- There is a bijection on bounded executions and the final accumulator is
unique even when it is zero. No additional choice tape is required. -/
theorem replay_unique_iff (c : StackCode K Q) (w : Q → F) (t : ℕ) (q u : Q) (bs rest : List Bool)
    (s out : Stacks K) (acc : F) :
    (∃! v : F, StackRuns (replay (productCode c w)) t ((q,Fintype.equivFin F acc),bs) s
      ((u,Fintype.equivFin F v),rest) out) ↔ StackRuns (replay c) t (q,bs) s (u,rest) out := by
  constructor
  · rintro ⟨v,h,_⟩; exact replay_project c w h
  · intro h
    obtain ⟨v,hv⟩ := replay_lift c w h acc
    refine ⟨v,hv,?_⟩
    intro u hu
    apply (Fintype.equivFin F).injective
    exact congrArg (fun z => z.1.2) (same_end hu hv).1

omit [DecidableEq K] in
private theorem halt_iff (c : StackCode K Q) (w : Q → F) (q : Q) (v : Fin (Fintype.card F)) :
    productCode c w (q,v) = .halt true ↔ c q = .halt true := by
  cases op : c q <;> simp [productCode,op]

/-- The accepting field leaves and signed leaves have precisely the same physical
choice tapes at the same clock. -/
theorem accepting_choices_iff (c : StackCode K Q) (w term : Q → F) (neg : Q → Bool)
    (t : ℕ) (q : Q) (s : Stacks K) (bs : List Bool) (acc : F) :
    (∃ v, (bs,v) ∈ FieldReplay.leaves (productCode c w) (productOutput w term) t (q,Fintype.equivFin F acc) s) ↔
      ∃ sg, (bs,sg) ∈ TeamContraction.Replay.leaves c neg t q s := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨k,hk,⟨u,acc'⟩,out,run,halt,_⟩ := (FieldReplay.mem_leaves_iff ..).mp hv
    exact ⟨neg u,(TeamContraction.Replay.mem_leaves_iff ..).mpr ⟨k,hk,u,out,replay_project c w run,
      (halt_iff ..).mp halt,rfl⟩⟩
  · rintro ⟨sg,hm⟩
    obtain ⟨k,hk,u,out,run,halt,_⟩ := (TeamContraction.Replay.mem_leaves_iff ..).mp hm
    obtain ⟨v,hr⟩ := replay_lift c w run acc
    exact ⟨_,(FieldReplay.mem_leaves_iff ..).mpr ⟨k,hk,_,out,hr,(halt_iff ..).mpr halt,rfl⟩⟩

/-- Match each original signed accepting leaf with the unique instrumented leaf
having exactly the same physical choice tape. -/
noncomputable def leafEquiv (c : StackCode K Q) (w term : Q → F) (neg : Q → Bool)
    (t : ℕ) (q : Q) (s : Stacks K) (acc : F) :
    ↥(TeamContraction.Replay.leaves c neg t q s) ≃
    ↥(FieldReplay.leaves (productCode c w) (productOutput w term) t (q,Fintype.equivFin F acc) s) := by
  let forward (x : ↥(TeamContraction.Replay.leaves c neg t q s)) :=
    (accepting_choices_iff c w term neg t q s x.val.1 acc).mpr ⟨x.val.2,x.property⟩
  let backward (x : ↥(FieldReplay.leaves (productCode c w) (productOutput w term) t (q,Fintype.equivFin F acc) s)) :=
    (accepting_choices_iff c w term neg t q s x.val.1 acc).mp ⟨x.val.2,x.property⟩
  refine { toFun := fun x => ⟨(x.val.1,(forward x).choose),(forward x).choose_spec⟩
           invFun := fun x => ⟨(x.val.1,(backward x).choose),(backward x).choose_spec⟩
           left_inv := ?_
           right_inv := ?_ }
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    exact TeamContraction.Replay.sign_unique c neg t q s x.val.1 (backward ⟨(x.val.1,(forward x).choose),(forward x).choose_spec⟩).choose_spec x.property
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    exact FieldReplay.output_unique _ _ _ _ _ x.val.1 (forward ⟨(x.val.1,(backward x).choose),(backward x).choose_spec⟩).choose_spec x.property

/-- Matching leaves preserves the entire consumed bit list. -/
theorem leafEquiv_choices (c : StackCode K Q) (w term : Q → F) (neg : Q → Bool)
    (t : ℕ) (q : Q) (s : Stacks K) (acc : F) (x : ↥(TeamContraction.Replay.leaves c neg t q s)) :
    ((leafEquiv c w term neg t q s acc) x).val.1 = x.val.1 := rfl

end FieldStack

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamPrivateTimeout

/-! # A fixed native timer for every private branch

One extra two-sided tape stores a unary budget. Each continuing native
transition consumes one mark in parallel with the original tape moves. At
the boundary an original halt keeps its sign and an attempted continuation
returns zero. The table is independent of the budget and of all private data.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateTimeout

open TeamPrivateTape TeamPrivateValue
open scoped Classical

variable {Q Γ : Type} {m : ℕ} (blank mark : Γ)

/-- Initial timer with its next mark under the head. The left stack records
visited positions and can have any contents. -/
def meter (left : List Γ) : ℕ → SymbolTape Γ
  | 0 => ⟨left,blank,[]⟩
  | n+1 => ⟨left,mark,List.replicate n mark⟩

/-- Add the separate clock tape to an arbitrary native configuration. -/
def timedTapes (left : List Γ) (n : ℕ) (ts : Fin m → SymbolTape Γ) : Fin (m+1) → SymbolTape Γ :=
  Fin.cons (meter blank mark left n) ts

/-- Consume one clock mark in the very step that applies the old command. -/
def command (c : TapeCommand Q Γ m) : TapeCommand Q Γ (m+1) :=
  ⟨c.next, Fin.cons blank c.write, Fin.cons (some true) c.direction⟩

private theorem command_next (c : TapeCommand Q Γ m) : (command blank c).next = c.next := rfl

private theorem step_meter (left : List Γ) (n : ℕ) :
    (meter blank mark left (n+1)).move blank blank (some true) =
      meter blank mark (blank :: left) n := by
  cases n <;> simp [meter,SymbolTape.move,List.replicate_succ]

/-- Simultaneous tape motion consumes exactly one mark and performs exactly
the prescribed operation on every original tape. -/
theorem command_apply (left : List Γ) (n : ℕ) (ts : Fin m → SymbolTape Γ) (c : TapeCommand Q Γ m) :
    (command blank c).apply blank (timedTapes blank mark left (n+1) ts) =
      timedTapes blank mark (blank :: left) n (c.apply blank ts) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [command,TapeCommand.apply,timedTapes] using step_meter blank mark left n
  · simp [command,TapeCommand.apply,timedTapes]

/-- Fixed finite native table. A halted computation can use its last clock
check even when all marks have been consumed. -/
noncomputable def table (P : TapeTable Q Γ m) : TapeTable Q Γ (m+1) := fun q h =>
  match P q (fun i => h i.succ) with
  | .halt a s => .halt a s
  | .one c => if h 0 = mark then .one (command blank c) else .halt false false
  | .two l r => if h 0 = mark then .two (command blank l) (command blank r) else .halt false false

variable (P : TapeTable Q Γ m) (hmark : blank ≠ mark)

private theorem old_heads (left : List Γ) (n : ℕ) (ts : Fin m → SymbolTape Γ) :
    (fun i => (timedTapes blank mark left n ts i.succ).head) = fun i => (ts i).head := by
  funext i
  simp [timedTapes]

include hmark in
/-- Uniform timeout on every branch, including malformed contents of the
original tapes and arbitrarily chosen fresh branch bits. -/
theorem stops (n : ℕ) (q : Q) (left : List Γ) (ts : Fin m → SymbolTape Γ) :
    TapeStops (table blank mark P) blank (n+1) q (timedTapes blank mark left n ts) := by
  induction n generalizing q left ts with
  | zero =>
    cases h : P q (fun i => (ts i).head) <;>
      simp [TapeStops,table,h,timedTapes,meter,hmark]
  | succ n ih =>
    have hm : (timedTapes blank mark left (n+1) ts 0).head = mark := by simp [timedTapes,meter]
    rw [TapeStops]
    cases h : P q (fun i => (ts i).head) with
    | halt a s => simp [table,old_heads,h]
    | one c =>
      simpa only [table,old_heads,h,hm,↓reduceIte,command_apply,command_next]
        using (show TapeStops (table blank mark P) blank (n+1) c.next
          (timedTapes blank mark (blank::left) n (c.apply blank ts)) from
          ih c.next (blank::left) (c.apply blank ts))
    | two l r =>
      simp only [table,old_heads,h,hm,↓reduceIte,command_apply,command_next]
      exact ⟨ih l.next (blank::left) (l.apply blank ts),ih r.next (blank::left) (r.apply blank ts)⟩

include hmark in
/-- A clocked table implements exactly the original truncated integer signed
path sum on any supplied data. A timeout contributes zero. -/
theorem value (n : ℕ) (q : Q) (left : List Γ) (ts : Fin m → SymbolTape Γ) :
    tapePaths (table blank mark P) blank (n+1) q (timedTapes blank mark left n ts) =
      tapePaths P blank (n+1) q ts := by
  induction n generalizing q left ts with
  | zero =>
    cases h : P q (fun i => (ts i).head) <;>
      simp [tapePaths,table,h,timedTapes,meter,hmark,TeamTape.haltWeight]
  | succ n ih =>
    have hm : (timedTapes blank mark left (n+1) ts 0).head = mark := by simp [timedTapes,meter]
    rw [tapePaths.eq_2,tapePaths.eq_2]
    cases h : P q (fun i => (ts i).head) <;>
      simp only [table,old_heads,h,hm,↓reduceIte,command_apply,command_next,ih]

end TeamPrivateTimeout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPowerWords

/-!
# Unary count words inside packed local boxes

Several weighted unary factors can occupy one public cell. A local assignment
of that cell's fine variables determines their individual use bits. Grouping
several copies into a shared cable changes these use bits only by slicing the
word read at the public vertex.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing MvPolynomial
open scoped BigOperators Classical

/-- A unary power occurrence, indexed by its original batch, parameter, and bit. -/
abbrev PowerSlot (Team Param : Type*) (b : ℕ) := Team × Param × Fin b

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)}

/-- Formal exponent contributed by one unary use bit. -/
noncomputable def slotPower (w : PowerSlot Team Param b) (bit : Bool) : Param →₀ ℕ :=
  Finsupp.single w.2.1 (if bit then 2 ^ w.2.2.val else 0)

omit [Fintype Team] [Fintype Param] in
@[simp] theorem slotPower_false (w : PowerSlot Team Param b) : slotPower w false = 0 := by
  simp [slotPower]

/-- Selected powers at a cell, with one unique physical owner for every
original occurrence. The owner map need not be injective. -/
structure PowerWords (Team Param Gadget : Type*) [Fintype Team] [Fintype Param] (b : ℕ)
    (N : Network D P bits) (tags : N.Tables (Entry Param Gadget)) where
  /-- Current host site of each original unary factor. -/
  site : PowerSlot Team Param b → N.Site
  /-- Read the selected original bits from the current local words. -/
  selected : N.Tables (PowerSlot Team Param b → Bool)
  /-- Only the owning host can activate an occurrence. -/
  located : ∀ v z x w, selected v z x w = true → site w = v
  /-- The sum of all recorded contributions is the local parameter exponent. -/
  exact : ∀ v z x, (counters (tags v z x)).1 = ∑ w, slotPower w (selected v z x w)

namespace PowerWords

variable (words : PowerWords Team Param Gadget b N tags)
    (edges : PowerSites.LocalEdges N) (ports : PowerSites.LocalPorts N)

/-- Extract each selected bit at its one physical owner. -/
noncomputable def localUse (t : Team) (p : Param) (j : Fin b) : Bool :=
  let v := words.site (t,p,j)
  words.selected v (edges v) (ports v) (t,p,j)

/-- Even if a single box contains many unary occurrences and opposite
endpoints receive different words, every parameter power is tallied once. -/
theorem sum_local_exponents :
    (∑ v, (counters (tags v (edges v) (ports v))).1) =
      ∑ t, batchExponent (words.localUse edges ports t) := by
  simp_rw [words.exact]
  rw [Finset.sum_comm]
  have h (w : PowerSlot Team Param b) :
      (∑ v, slotPower w (words.selected v (edges v) (ports v) w)) =
        slotPower w (words.selected (words.site w) (edges _) (ports _) w) := by
    apply Finset.sum_eq_single (words.site w)
    · intro v _ hv
      have hfalse : words.selected v (edges v) (ports v) w = false := by
        cases hbit : words.selected v (edges v) (ports v) w with
        | false => rfl
        | true => exact False.elim (hv (words.located v _ _ w hbit).symm)
      simp [hfalse]
    · simp
  simp_rw [h]
  simp only [PowerSlot, Fintype.sum_prod_type, slotPower, batchExponent,
    Finsupp.single_finsetSum, localUse]
  rfl

variable {Extra E : Type*} [Fintype Extra] (extra : Extra → Entry Param Gadget)
    (owner : N.Site ⊕ Extra → Team)

/-- The subtotals of the actual grouped host factors and the extra cube positions. -/
noncomputable def localTally : Tally Team Param Gadget b where
  powers := words.localUse edges ports
  counts t g := ∑ v : {v : N.Site ⊕ Extra // owner v = t},
    (counters (v.val.elim (fun w => tags w (edges w) (ports w)) extra)).2 g

/-- Every passing grouped host and packet term evaluates to the monomial
specified by the subtotals of the respective cells and cube vertices. -/
theorem interpret_local_product [Field E] [Fintype Gadget] (values : Gadget → E)
    (hscalar : ∀ i, (counters (extra i)).1 = 0)
    (hpass : (∏ v, tags v (edges v) (ports v)) * (∏ i, extra i) ≠ 0) :
    interpret values ((∏ v, tags v (edges v) (ports v)) * (∏ i, extra i)) =
      monomial (words.localTally edges ports extra owner).exponents
        ((words.localTally edges ports extra owner).coefficient values) := by
  let factors : N.Site ⊕ Extra → Entry Param Gadget :=
    Sum.elim (fun v => tags v (edges v) (ports v)) extra
  have hsplit : (∏ v, factors v) = (∏ v, tags v (edges v) (ports v)) * (∏ i, extra i) :=
    Fintype.prod_sum_type factors
  rw [← hsplit] at hpass ⊢
  have hp := Finset.prod_ne_zero_iff.mp hpass
  rw [counters_prod factors (fun i => hp i (Finset.mem_univ _)), interpret_passed]
  have hμ : (∑ v, (counters (factors v)).1) = (words.localTally edges ports extra owner).exponents := by
    rw [Fintype.sum_sum_type]
    simp only [factors, Sum.elim_inl, Sum.elim_inr, hscalar, Finset.sum_const_zero, add_zero]
    exact words.sum_local_exponents edges ports
  rw [hμ, Finsupp.prod_pow]
  apply congrArg (monomial _)
  unfold Tally.coefficient
  apply Finset.prod_congr rfl
  intro g _
  apply congrArg (fun i : ℕ => values g ^ i)
  rw [Finsupp.finsetSum_apply]
  exact (Fintype.sum_fiberwise owner (fun v => (counters (factors v)).2 g)).symm

/-- Transport grouped words across cutting and sewing. New local boxes
may contain arbitrarily many scalar gadget factors. -/
noncomputable def cutSew (S : Finset N.Edge)
    (G : Network D (N.CutPorts S) (N.cutWidths S)) (inner : G.Tables (Entry Param Gadget))
    (hzero : ∀ v z x, (counters (inner v z x)).1 = 0) :
    PowerWords Team Param Gadget b ((N.cut S).sew G)
      ((N.cut S).sewTables G (N.cutTables S tags) inner) where
  site w := .inl (words.site w)
  selected := (N.cut S).sewTables G (N.cutTables S words.selected) (fun _ _ _ _ => false)
  located v z x w hbit := by
    rcases v with old | new
    · exact congrArg Sum.inl (words.located old _ _ w hbit)
    · contradiction
  exact v z x := by
    rcases v with old | new
    · exact words.exact old _ _
    · change (counters (inner new _ _)).1 = ∑ w, slotPower w false
      simp only [slotPower_false, Finset.sum_const_zero]
      exact hzero new _ _

end PowerWords
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochProfileWidth

/-!
# Width entering a tile after sewing the selected profile

The sum below is over actual physical edges of the replacement pack. Each
selected interval contributes two endpoint hooks, each seed contributes its
finite profile network, and each unselected interval is retained just once.
Thus the weighted output count in a tile is bounded by the input count in
its neighboring donor addresses times a constant fixed before the pack
size, widths or histogram choices are given.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A]

/-- Total hook and internal-profile width created per matched block, uniformly
over every attainable histogram of every size. -/
noncomputable def profileWidthBound (e : PaidIdentity K D m) : ℕ :=
  2*D*m + Fintype.card (Fin D × Bool) * Nat.clog 2 e.count +
    (∑ _ : Fin D × Bool, m) + ∑ a, ∑ x, (e.net a).width x

omit [Fintype A] in
/-- Hook widths and actual profile-internal widths at one seed are at most the
matched block count times the fixed width bound. -/
theorem seed_width_le (e : PaidIdentity K D m) (j : A → ℕ) {p : Pack D P bits K}
    (t : AddressPartition p.layout A) (b : ∀ a, Bundle p.layout (t.part a) (j a*m))
    (q : ProfileCounts e j) (a : A) :
    (∑ k, p.layout.cutWidths (t.part a) k) +
      (∑ x, (seedNetwork e j t b q a).width x) ≤ profileWidthBound e * j a := by
  have hhook : (∑ k, p.layout.cutWidths (t.part a) k) = 2 * D * (j a*m) := by
    exact_mod_cast (b a).hookWidth
  have hsum := profileCounts_total e j q a
  have terminal_ball (port : Fin D × Bool) : ‖antipodalPosition port‖ ≤ 1 := by
    rcases port with ⟨i,v⟩; cases v <;> simp [antipodalPosition]
  have hnet := Profile.totalWidth e.net antipodalPosition terminal_ball (j a) (q a).val hsum
  have hfactor (i : Fin e.count) : (q a).val i ≤ j a :=
    (single_le_sum (f := (q a).val) (fun k _ => Nat.zero_le _) (mem_univ i)).trans_eq hsum
  have hbound : (∑ i, (q a).val i * ∑ x, (e.net i).width x) ≤
      j a * (∑ i, ∑ x, (e.net i).width x) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hfactor i)
  change _ + (∑ x, (Profile.network e.net antipodalPosition terminal_ball (j a) (q a).val).width x) ≤ _
  rw [hhook,hnet]
  unfold profileWidthBound
  linarith only [hbound]

/-- Width of edges selected by a test, such as positive-length charged
midpoint incidences in one output tile. -/
noncomputable def testedWidth {E : Type*} [Fintype E] (width : E → ℕ) (test : E → Prop) : ℕ :=
  ∑ e, if test e then width e else 0

/-- Width of active old intervals at each actual address. -/
noncomputable def addressWidth {E : Type*} [Fintype E] (width : E → ℕ)
    (active : E → Prop) (addr : E → A) (a : A) : ℕ :=
  testedWidth width (fun x => active x ∧ addr x = a)

omit [Fintype A] in
private theorem testedWidth_near {E : Type*} [Fintype E] (width : E → ℕ) (active : E → Prop)
    (addr : E → A) (near : Finset A) :
    testedWidth width (fun e => active e ∧ addr e ∈ near) =
      ∑ a ∈ near, addressWidth width active addr a := by
  unfold addressWidth testedWidth
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases he : active e <;> simp [he]

variable (e : PaidIdentity K D m) (j : A → ℕ) {p : Pack D P bits K}
  (t : AddressPartition p.layout A) (b : ∀ a, Bundle p.layout (t.part a) (j a*m))
  (q : ProfileCounts e j)

/-- The concrete sewn output layout of a joint histogram choice. -/
noncomputable abbrev sewnProfile := (p.layout.cut t.selected).sew (t.parallel (seedNetwork e j t b q))

/-- Each old retained cable and each new charged hook or profile edge is
charged to a nearby donor address. In particular a single occupied bin with
a large bundle is counted at its full width. -/
theorem sewnProfile_width_le
    (active : p.layout.Edge → Prop) (addr : p.layout.Edge → A) (donor : Equiv.Perm A)
    (near : Finset A) (post : (sewnProfile e j t b q).Edge → Prop)
    (hretain : ∀ x : {x : p.layout.Edge // x ∉ t.selected}, post (.inr (.inl x)) →
      active x.val ∧ addr x.val ∈ near)
    (hhook : ∀ a k, post (.inl (t.includePort a k)) → donor a ∈ near)
    (hnew : ∀ a x, post (.inr (.inr ⟨a,x⟩)) → donor a ∈ near)
    (hwidth : ∀ a, j a ≤ addressWidth p.layout.width active addr (donor a)) :
    testedWidth (sewnProfile e j t b q).width post ≤
      (1 + profileWidthBound e) * ∑ a ∈ near, addressWidth p.layout.width active addr a := by
  classical
  let count := addressWidth p.layout.width active addr
  let nets := seedNetwork e j t b q
  let keep (x : {x : p.layout.Edge // x ∉ t.selected}) :=
    if post (.inr (.inl x)) then p.layout.width x.val else 0
  let hook (k : p.layout.CutPorts t.selected) :=
    if post (.inl k) then p.layout.cutWidths t.selected k else 0
  let new (a : A) (x : (nets a).Edge) :=
    if post (.inr (.inr ⟨a,x⟩)) then (nets a).width x else 0
  have hdecomp : testedWidth (sewnProfile e j t b q).width post =
      (∑ x, keep x) + ∑ a, ((∑ k, hook (t.includePort a k)) + ∑ x, new a x) := by
    change (∑ x : p.layout.CutPorts t.selected ⊕
      ({x : p.layout.Edge // x ∉ t.selected} ⊕ (Σ a, (nets a).Edge)),
      if post x then (sewnProfile e j t b q).width x else 0) = _
    rw [Fintype.sum_sum_type]
    change (∑ k, hook k) + (∑ x : {x : p.layout.Edge // x ∉ t.selected} ⊕ (Σ a, (nets a).Edge),
      if post (.inr x) then (sewnProfile e j t b q).width (.inr x) else 0) = _
    rw [Fintype.sum_sum_type (fun x : {x : p.layout.Edge // x ∉ t.selected} ⊕ (Σ a, (nets a).Edge) =>
      if post (.inr x) then (sewnProfile e j t b q).width (.inr x) else 0)]
    change (∑ k, hook k) + ((∑ x, keep x) + ∑ x : Σ a, (nets a).Edge, new x.1 x.2) = _
    rw [← Equiv.sum_comp t.portIndex hook, Fintype.sum_sigma, Fintype.sum_sigma, sum_add_distrib]
    change (∑ a, ∑ k, hook (t.includePort a k)) + ((∑ x, keep x) + ∑ a, ∑ x, new a x) = _
    omega
  have hkeep : (∑ x, keep x) ≤ ∑ a ∈ near, count a := by
    let f (x : p.layout.Edge) := if active x ∧ addr x ∈ near then p.layout.width x else 0
    have hp (x : {x : p.layout.Edge // x ∉ t.selected}) : keep x ≤ f x.val := by
      dsimp [keep, f]
      by_cases h : post (.inr (.inl x))
      · simp [h,hretain x h]
      · simp [h]
    calc
      _ ≤ ∑ x : {x : p.layout.Edge // x ∉ t.selected}, f x.val := sum_le_sum fun x _ => hp x
      _ ≤ ∑ x, f x := by
        rw [← Fintype.sum_subtype_add_sum_subtype (fun x => x ∉ t.selected) f]
        exact Nat.le_add_right _ _
      _ = ∑ a ∈ near, count a := by
        rw [← testedWidth_near p.layout.width active addr near]
        apply sum_congr rfl
        intro x _
        by_cases hx : active x ∧ addr x ∈ near <;> simp [f,hx]
  have hparts (a : A) :
      (∑ k, hook (t.includePort a k)) + (∑ x, new a x) ≤
        if donor a ∈ near then profileWidthBound e * count (donor a) else 0 := by
    by_cases hn : donor a ∈ near
    · rw [ite_eq_left hn]
      apply le_trans _ (le_trans (seed_width_le e j t b q a) (Nat.mul_le_mul_left _ (hwidth a)))
      apply Nat.add_le_add
      · apply sum_le_sum
        intro k _
        have hk : p.layout.cutWidths t.selected (t.includePort a k) = p.layout.cutWidths (t.part a) k :=
          by cases k <;> rfl
        dsimp only [hook]
        rw [hk]
        split_ifs <;> omega
      · apply sum_le_sum
        intro x _
        change (if post (.inr (.inr ⟨a,x⟩)) then (nets a).width x else 0) ≤ (nets a).width x
        split_ifs <;> omega
    · have hh (k) : ¬post (.inl (t.includePort a k)) := fun h => hn (hhook a k h)
      have hN (x : (nets a).Edge) : ¬post (.inr (.inr ⟨a,x⟩)) := fun h => hn (hnew a x h)
      simp [hn,hook,new,hh,hN]
  have hsum := sum_le_sum (s := univ) fun a _ => hparts a
  have hdonor : (∑ a, if donor a ∈ near then profileWidthBound e * count (donor a) else 0) =
      profileWidthBound e * ∑ a ∈ near, count a := by
    rw [Equiv.sum_comp donor (fun a => if a ∈ near then profileWidthBound e * count a else 0)]
    rw [← sum_filter, Finset.filter_mem_eq_inter, univ_inter, mul_sum]
  rw [hdecomp, add_mul, one_mul]
  exact Nat.add_le_add hkeep (hsum.trans_eq hdonor)

end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzSurface

/-!
# The metric on the congruence surfaces

The distance between two orbits is the smallest hyperbolic distance from a
representative to a translate of the other. Properness gives an attained minimum.
At large depth the quotient projection restricts to an isometric bijection from
each ball onto the ball with the same radius downstairs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane
open scoped Pointwise MatrixGroups

/-- Points of the hyperbolic plane identified by the congruence group. -/
def planeRel (l : ℕ) : Setoid ℍ where
  r x y := ∃ u : gamma l, gammaSL l u • x = y
  iseqv := ⟨fun _ => ⟨1,by simp⟩,by
    rintro x _ ⟨u,rfl⟩
    exact ⟨u⁻¹,by rw [map_inv,inv_smul_smul]⟩,by
    rintro x _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨v*u,by rw [map_mul,mul_smul]⟩⟩

/-- The quotient surface at the given level. -/
def Surface (l : ℕ) := Quotient (planeRel l)

/-- The covering projection from the upper half-plane to its congruence quotient. -/
def projectPoint (l : ℕ) (z : ℍ) : Surface l := Quotient.mk (planeRel l) z

private theorem closest_exists (l : ℕ) (x y : ℍ) : ∃ g : gamma l, ∀ u : gamma l,
    dist x (gammaSL l g • y) ≤ dist x (gammaSL l u • y) := by
  classical
  have hf := finite_movers l (isCompact_singleton (x := y)) (ProperSpace.isCompact_closedBall x (dist x y))
  let s := hf.toFinset
  have hm (u : gamma l) : u ∈ s ↔ dist x (gammaSL l u • y) ≤ dist x y := by
    rw [hf.mem_toFinset]
    simp [movers,Metric.mem_closedBall,dist_comm x]
  have h1 := (hm 1).mpr (by simp)
  obtain ⟨g,hg,hmin⟩ := s.exists_min_image (fun u => dist x (gammaSL l u • y)) ⟨1,h1⟩
  refine ⟨g,fun u => ?_⟩
  by_cases hu : u ∈ s
  · exact hmin _ hu
  · exact ((hm _).mp hg).trans (le_of_not_ge (fun he => hu ((hm _).mpr he)))

/-- Minimum hyperbolic distance between two congruence orbits. -/
noncomputable def orbitDistance (l : ℕ) (x y : ℍ) :=
  dist x (gammaSL l (closest_exists l x y).choose • y)

/-- A translate attains the orbit distance. -/
theorem orbitDistance_attained (l : ℕ) (x y : ℍ) :
    ∃ u : gamma l, orbitDistance l x y = dist x (gammaSL l u • y) :=
  ⟨(closest_exists l x y).choose,rfl⟩

/-- Every representative distance bounds the quotient distance from above. -/
theorem orbitDistance_le (l : ℕ) (x y : ℍ) (u : gamma l) :
    orbitDistance l x y ≤ dist x (gammaSL l u • y) := (closest_exists l x y).choose_spec u

private theorem orbitDistance_le_reindex (l : ℕ) (x y : ℍ) (a b : gamma l) :
    orbitDistance l x y ≤ orbitDistance l (gammaSL l a • x) (gammaSL l b • y) := by
  obtain ⟨c,hc⟩ := orbitDistance_attained l (gammaSL l a • x) (gammaSL l b • y)
  rw [hc]
  have h := orbitDistance_le l x y (a⁻¹*c*b)
  simpa only [map_mul,map_inv,mul_smul, ← dist_smul (gammaSL l a) x
    ((gammaSL l a)⁻¹ • (gammaSL l c • (gammaSL l b • y))),smul_inv_smul] using h

private theorem orbitDistance_invariant {l : ℕ} {x x' y y' : ℍ}
    (hx : (planeRel l).r x x') (hy : (planeRel l).r y y') : orbitDistance l x y = orbitDistance l x' y' := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  apply le_antisymm (orbitDistance_le_reindex _ _ _ a b)
  simpa only [map_inv,inv_smul_smul] using
    orbitDistance_le_reindex l (gammaSL l a • x) (gammaSL l b • y) a⁻¹ b⁻¹

private theorem orbitDistance_comm_le (l : ℕ) (x y : ℍ) : orbitDistance l x y ≤ orbitDistance l y x := by
  obtain ⟨a,ha⟩ := orbitDistance_attained l y x
  rw [ha,dist_comm,← dist_smul ((gammaSL l a)⁻¹),inv_smul_smul]
  simpa only [map_inv] using orbitDistance_le l x y a⁻¹

private theorem orbitDistance_triangle (l : ℕ) (x y z : ℍ) :
    orbitDistance l x z ≤ orbitDistance l x y + orbitDistance l y z := by
  obtain ⟨a,ha⟩ := orbitDistance_attained l x y
  obtain ⟨b,hb⟩ := orbitDistance_attained l y z
  rw [ha,hb,← dist_smul (gammaSL l a) y (gammaSL l b • z)]
  calc
    _ ≤ dist x (gammaSL l (a*b) • z) := orbitDistance_le _ _ _ _
    _ ≤ _ := by rw [map_mul,mul_smul]; exact dist_triangle _ _ _

/-- The genuine quotient metric, using minimization over integral congruence translates. -/
noncomputable instance surfaceMetric (l : ℕ) : MetricSpace (Surface l) where
  dist x y := Quotient.liftOn₂ (s₁ := planeRel l) (s₂ := planeRel l) x y (orbitDistance l)
    (fun _ _ _ _ hx hy => orbitDistance_invariant hx hy)
  dist_self x := Quotient.inductionOn x fun z => by
    change orbitDistance l z z = 0
    exact le_antisymm (by simpa only [map_one,one_smul,dist_self] using orbitDistance_le l z z 1) dist_nonneg
  dist_comm x y := Quotient.inductionOn₂ x y fun a b =>
    le_antisymm (orbitDistance_comm_le l a b) (orbitDistance_comm_le l b a)
  dist_triangle x y z := Quotient.inductionOn₃ x y z (orbitDistance_triangle l)
  eq_of_dist_eq_zero := by
    rintro ⟨x⟩ ⟨y⟩ h
    obtain ⟨a,ha⟩ := orbitDistance_attained l x y
    have he : x = gammaSL l a • y := dist_eq_zero.mp (ha.symm.trans h)
    exact Quotient.sound ((planeRel l).symm ⟨a,he.symm⟩)

/-- The orbit projection contracts distances. -/
theorem dist_projectPoint_le (l : ℕ) (x y : ℍ) :
    dist (projectPoint l x) (projectPoint l y) ≤ dist x y := by
  change orbitDistance l x y ≤ dist x y
  simpa only [map_one,one_smul] using orbitDistance_le l x y 1

/-- Closed balls downstairs are exactly the images of the corresponding balls upstairs. -/
theorem project_closedBall (l : ℕ) (x : ℍ) (r : ℝ) :
    projectPoint l '' Metric.closedBall x r = Metric.closedBall (projectPoint l x) r := by
  ext y
  induction y using Quotient.inductionOn with
  | _ z =>
    constructor
    · rintro ⟨w,hw,he⟩
      change dist (projectPoint l z) (projectPoint l x) ≤ r
      change projectPoint l w = projectPoint l z at he
      rw [← he]
      exact (dist_projectPoint_le l w x).trans hw
    · intro hz
      obtain ⟨a,ha⟩ := orbitDistance_attained l x z
      refine ⟨gammaSL l a • z,?_,?_⟩
      · change dist (gammaSL l a • z) x ≤ r
        rw [dist_comm,← ha]
        change dist (projectPoint l x) (projectPoint l z) ≤ r
        rwa [dist_comm]
      · exact Quotient.sound ((planeRel l).symm ⟨a,rfl⟩)

/-- At each fixed radius, all sufficiently deep covering projections give isometric bijections
on all closed balls simultaneously. -/
theorem eventually_isometry_closedBall (r : ℝ) : ∃ l, ∀ d ≥ l, ∀ o : ℍ,
    Isometry (fun x : Metric.closedBall o r => projectPoint d x.val) ∧
      projectPoint d '' Metric.closedBall o r = Metric.closedBall (projectPoint d o) r := by
  obtain ⟨l,hl⟩ := eventually_ball_distances r
  refine ⟨l,fun d hd o => ⟨Isometry.of_dist_eq ?_,project_closedBall _ _ _⟩⟩
  intro x y
  obtain ⟨u,hu⟩ := orbitDistance_attained d x.val y.val
  change orbitDistance d x.val y.val = dist x.val y.val
  refine le_antisymm (dist_projectPoint_le _ _ _) ?_
  rw [hu]
  exact hl d hd o x.val y.val x.2 y.2 u

/-- The projection of the universal cover is continuous for the quotient metric. -/
theorem continuous_projectPoint (l : ℕ) : Continuous (projectPoint l) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa using dist_projectPoint_le l x y

/-- Each quotient surface is compact for its hyperbolic quotient metric. -/
noncomputable instance surfaceCompact (l : ℕ) : CompactSpace (Surface l) := by
  have he : projectPoint l '' dirichlet l = univ := by
    apply eq_univ_iff_forall.mpr
    rintro ⟨z⟩
    obtain ⟨u,hu⟩ := exists_mem_dirichlet l z
    exact ⟨gammaSL l u • z,hu,Quotient.sound ((planeRel l).symm ⟨u,rfl⟩)⟩
  exact ⟨he ▸ (dirichlet_compact l).image (continuous_projectPoint l)⟩

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzPlaneTile

/-!
# Exact Borel Dirichlet tiles

Ties are resolved by the lexicographically least point of the orbit in the
closed tile. This choice uses only position, hence pulling the tile back to frames
retains every direction at the selected positions. The seams of the resulting
Borel tile lie on the same finite collection of geodesic lines.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane MeasureTheory
open scoped Pointwise MatrixGroups

/-- The Borel σ-algebra on the real frame group. -/
local instance positionFrameMeasurableSpace : MeasurableSpace SL(2,ℝ) := borel _
/-- The frame-group measurable structure is its topological Borel structure. -/
local instance positionFrameBorelSpace : BorelSpace SL(2,ℝ) := ⟨rfl⟩

private def pointRank (z : ℍ) : ℝ ×ₗ ℝ := toLex (z.re,z.im)

private theorem pointRank_injective : Function.Injective pointRank := by
  intro z w h
  have e : (z.re,z.im) = (w.re,w.im) := h
  exact UpperHalfPlane.ext (Complex.ext (congrArg Prod.fst e) (congrArg Prod.snd e))

/-- The canonical position tile at positive depth, using a fixed choice on boundary ties. -/
noncomputable def planeTile (l : ℕ) : Set ℍ :=
  {z | z ∈ dirichlet (l+1) ∧ ∀ u : gamma (l+1), gammaSL (l+1) u • z ∈ dirichlet (l+1) →
    pointRank z ≤ pointRank (gammaSL (l+1) u • z)}

/-- Borel measurability of the position tile with all ties resolved. -/
theorem planeTile_measurable (l : ℕ) : MeasurableSet (planeTile l) := by
  have hD := (dirichlet_compact (l+1)).isClosed.measurableSet
  change MeasurableSet (dirichlet (l+1) ∩ {z : ℍ | ∀ u : gamma (l+1),
    gammaSL (l+1) u • z ∈ dirichlet (l+1) → pointRank z ≤ pointRank (gammaSL (l+1) u • z)})
  apply hD.inter
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro u
  let f : ℍ → ℍ := fun z => gammaSL (l+1) u • z
  have hf : Continuous f := continuous_const_smul _
  change MeasurableSet {z : ℍ | f z ∈ dirichlet (l+1) → pointRank z ≤ pointRank (f z)}
  simp only [imp_iff_not_or,pointRank,Prod.Lex.toLex_le_toLex]
  exact ((hf.measurable hD).compl).union ((isOpen_lt continuous_re (continuous_re.comp hf)).measurableSet.union
    ((isClosed_eq continuous_re (continuous_re.comp hf)).measurableSet.inter
    (isClosed_le continuous_im (continuous_im.comp hf)).measurableSet))

/-- Every point has exactly one group element taking it into the chosen position tile. -/
theorem existsUnique_mem_planeTile (l : ℕ) (z : ℍ) :
    ∃! u : gamma (l+1), gammaSL (l+1) u • z ∈ planeTile l := by
  classical
  have hs := finite_movers (l+1) (isCompact_singleton (x := z)) (dirichlet_compact (l+1))
  let s := hs.toFinset
  have hmem (u : gamma (l+1)) : u ∈ s ↔ gammaSL (l+1) u • z ∈ dirichlet (l+1) := by
    rw [hs.mem_toFinset]
    simp [movers]
  obtain ⟨j,hj⟩ := exists_mem_dirichlet (l+1) z
  obtain ⟨u,hu,hmin⟩ := s.exists_min_image (fun v => pointRank (gammaSL (l+1) v • z)) ⟨j,(hmem _).2 hj⟩
  have htile : gammaSL (l+1) u • z ∈ planeTile l := by
    refine ⟨(hmem _).1 hu,?_⟩
    intro v hv
    rw [← mul_smul,← map_mul] at hv ⊢
    exact hmin (v*u) ((hmem _).2 hv)
  refine ⟨u,htile,?_⟩
  intro v hv
  have huv := htile.2 (v*u⁻¹)
  have hvu := hv.2 (u*v⁻¹)
  simp only [map_mul,map_inv,mul_smul,inv_smul_smul] at huv hvu
  have hpos := pointRank_injective (le_antisymm (hvu htile.1) (huv hv.1))
  have he := eq_one_of_fix (u⁻¹*v) z (by rw [map_mul,map_inv,mul_smul,hpos,inv_smul_smul])
  exact eq_of_inv_mul_eq_one he |>.symm

/-- The exact frame tile over the Borel position tile, with every angle included. -/
theorem exact_position_frame_tile (l : ℕ) :
    MeasurableSet ((fun g : SL(2,ℝ) => g • I) ⁻¹' planeTile l) ∧
    BorderVNP.Hecke.ExactTile (frameGroup (l+1)) ((fun g : SL(2,ℝ) => g • I) ⁻¹' planeTile l) := by
  refine ⟨(show Continuous (fun g : SL(2,ℝ) => g • I) by fun_prop).measurable (planeTile_measurable l),?_⟩
  intro g
  obtain ⟨u,hu,huniq⟩ := existsUnique_mem_planeTile l (g • I)
  refine ⟨⟨gammaSL (l+1) u,u,rfl⟩,?_,?_⟩
  · change ((gammaSL (l+1) u)*g) • I ∈ planeTile l
    rwa [mul_smul]
  · rintro ⟨_,v,rfl⟩ hv
    change (gammaSL (l+1) v * g) • I ∈ planeTile l at hv
    rw [mul_smul] at hv
    exact Subtype.ext (congrArg (gammaSL (l+1)) (huniq v hv))

/-- Every tie removed from the closed tile belongs to a nontrivial site bisector. -/
theorem removed_point_bisector {l : ℕ} {z : ℍ} (h : z ∈ dirichlet (l+1))
    (hz : z ∉ planeTile l) : ∃ u : gamma (l+1), u ≠ 1 ∧ dist z I = dist z (gammaSL (l+1) u • I) := by
  classical
  have h' : ¬ ∀ u : gamma (l+1), gammaSL (l+1) u • z ∈ dirichlet (l+1) →
      pointRank z ≤ pointRank (gammaSL (l+1) u • z) := fun hu => hz ⟨h,hu⟩
  push Not at h'
  obtain ⟨v,hv,hlt⟩ := h'
  have hn : v ≠ 1 := fun h => by simp [h] at hlt
  refine ⟨v⁻¹,inv_ne_one.mpr hn,le_antisymm (h _) ?_⟩
  have he := hv v
  rw [dist_smul] at he
  rw [← dist_smul (gammaSL (l+1) v) z,map_inv,smul_inv_smul]
  exact he

/-- Boundary ties preserve the finite geodesic seam description of the exact Borel tile. -/
theorem planeTile_frontier_bisectors (l : ℕ) :
    ∃ s : Finset (gamma (l+1)), (∀ u ∈ s, u ≠ 1) ∧ ∀ z ∈ frontier (planeTile l),
      ∃ u ∈ s, dist z I = dist z (gammaSL (l+1) u • I) := by
  classical
  obtain ⟨a,ha,had⟩ := dirichlet_frontier_bisectors l
  obtain ⟨R,_,hR⟩ := dirichlet_bounded (l+1)
  have hf := finite_sites (l+1) (ProperSpace.isCompact_closedBall I (2*R))
  let b := hf.toFinset.erase 1
  let s := a ∪ b
  let S : Set ℍ := ⋃ u ∈ s, {z | dist z I = dist z (gammaSL (l+1) u • I)}
  have hS : IsClosed S := s.finite_toSet.isClosed_biUnion
    (fun _ _ => isClosed_eq (by fun_prop) (by fun_prop))
  have hsubset : planeTile l ⊆ dirichlet (l+1) := fun _ hz => hz.1
  have hremoved (z : ℍ) (hz : z ∈ dirichlet (l+1)) (hn : z ∉ planeTile l) : z ∈ S := by
    obtain ⟨u,hu,he⟩ := removed_point_bisector hz hn
    have hd := dist_triangle (gammaSL (l+1) u • I) z I
    rw [dist_comm (gammaSL (l+1) u • I) z, ← he] at hd
    have hr : dist z I ≤ R := hR hz
    have hb : u ∈ b := Finset.mem_erase.mpr ⟨hu,hf.mem_toFinset.mpr (by
      change dist (gammaSL (l+1) u • I) I ≤ 2*R; linarith)⟩
    exact mem_iUnion₂.mpr ⟨u,Finset.mem_union_right _ hb,he⟩
  refine ⟨s,?_,?_⟩
  · intro u hu
    rcases Finset.mem_union.mp hu with h|h
    exacts [ha u h,(Finset.mem_erase.mp h).1]
  · intro z hz
    suffices hzS : z ∈ S by
      obtain ⟨u,hu,he⟩ := mem_iUnion₂.mp hzS
      exact ⟨u,hu,he⟩
    by_contra h
    have hD : z ∈ dirichlet (l+1) := closure_minimal hsubset (dirichlet_compact _).isClosed hz.1
    have hI : z ∈ interior (dirichlet (l+1)) := by
      by_contra hn
      obtain ⟨u,hu,he⟩ := had z ((mem_frontier_iff_notMem_interior hD).2 hn)
      exact h (mem_iUnion₂.mpr ⟨u,Finset.mem_union_left _ hu,he⟩)
    have hU : interior (dirichlet (l+1)) ∩ Sᶜ ⊆ planeTile l := by
      intro x hx
      by_contra hn
      exact hx.2 (hremoved x (interior_subset hx.1) hn)
    exact hz.2 (interior_maximal hU (isOpen_interior.inter hS.isOpen_compl) ⟨hI,h⟩)

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchVerifierTreesPadding

/-!
# Word and lane bounds for the two child reads per production

Each tree uses one table row and two request lanes per record. Rounding this
array to a power of two leaves its capacity linear in the degree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchTrees

open BorderVNP.ParseRecords

/-- Arithmetic work per raw row, the batch sort of requests, and final flag tests. -/
def childWork (J a b : ℕ) : ℕ :=
  J*(a+1)^3 + 2^b*(b+1)^2*(a+1) + (J+1)

/-- The power-of-two padding and widened address words give a linear-in-degree,
cubic-logarithmic bound for the structure verifier. -/
theorem childWork_le {m g n r : ℕ} (d : Fin n) (hm : m = d.val+1)
    (hr : 0 < r) (hw : max m (max g n)+1 ≤ 2*m*r) :
    let J := 2*d.val+1
    childWork J (recordWidth m g n+3) (Nat.clog 2 (3*J)) ≤
      100*m*(Nat.clog 2 (2*m*r)+3)^3 := by
  let J := 2*d.val+1
  let L := Nat.clog 2 (2*m*r)
  let b := Nat.clog 2 (3*J)
  let a := recordWidth m g n+3
  have hJ : J ≤ 2*m := by dsimp [J]; omega
  have hJpos : 0 < J := Nat.succ_pos _
  have hcap : 2^b ≤ 12*m :=
    (TeamSorting.padding_lt_twice (Nat.mul_pos (by decide : 0 < 3) hJpos)).le.trans (by omega)
  have hmr : 2*m ≤ 2*m*r := Nat.le_mul_of_pos_right _ hr
  have hblog : b ≤ L+2 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add]
    have hL : 2*m*r ≤ 2^L := Nat.le_pow_clog (by decide) _
    omega
  have halog : a+1 ≤ 2*(L+3) := by
    have hh : recordWidth m g n ≤ L := Nat.clog_mono_right 2 hw
    dsimp only [a]; omega
  change J*(a+1)^3 + 2^b*(b+1)^2*(a+1) + (J+1) ≤ 100*m*(L+3)^3
  calc
    _ ≤ (2*m)*(2*(L+3))^3 + (12*m)*(L+3)^2*(2*(L+3)) + (2*m+1) := by
      have hb₁ : b+1 ≤ L+3 := by omega
      exact Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul hJ (Nat.pow_le_pow_left halog 3))
        (Nat.mul_le_mul (Nat.mul_le_mul hcap (Nat.pow_le_pow_left hb₁ 2)) halog))
        (Nat.add_le_add_right hJ 1)
    _ ≤ 100*m*(L+3)^3 := by ring_nf; omega

/-- The two row frames, input preparation, sorting phases and adjacency scan fit
a common constant times the three terms of the child-verifier work bound. -/
theorem child_layout_le (J a b : ℕ) :
    let p := a+a
    2*(J*(2+6*a)*(300*(a+1)^2)) + (2*J+1) + 2^b*((p+1)+a)*8 +
      b^2*(2^b*(24*((p+1)+a)+1)) + 2^b*(10*(a+p)+11) + 5 ≤ 10000 * childWork J a b := by
  dsimp [childWork]
  ring_nf
  omega

end ParseBatchTrees

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchParseFamily

/-!
# The actual degree-component coefficient table for the branch construction

The graph chart uses a finite numbering of the grammar labels. Its output coordinates
remain the entire degree component, including nonsquarefree monomials. The weighted
equations use the exponents in base `n+1` specified in Section 9.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP ParseTable BranchSpecialization

/-- Label dimension of the universal table on `v` variables and degree `k+1`. -/
abbrev parameterCount (v k s : ℕ) : ℕ :=
  Fintype.card (GrammarLabel (Fin v) (State (Fin v) s) (k+1))

/-- Actual coefficient map over any specified field, with the grammar labels numbered. -/
noncomputable def numberedTable (K : Type*) [Field K] (v k s : ℕ)
    (ν : DegreeMonomial (Fin v) (k+1)) : MvPolynomial (Fin (parameterCount v k s)) K :=
  rename (Fintype.equivFin _) (map (Int.castRingHom K) (table (Fin v) k s ν))

/-- Numbering the parameters and casting the coefficients preserves the parse-degree bound. -/
theorem numberedTable_degree (K : Type*) [Field K] (v k s : ℕ) (ν : DegreeMonomial (Fin v) (k+1)) :
    (numberedTable K v k s ν).totalDegree ≤ 2*k+1 :=
  (totalDegree_rename_le ..).trans ((Finset.sup_mono (support_map_subset _ _)).trans (table_degree_le _ _ _ _))

/-- A nonempty variable set supplies a terminal label and a nonempty parameter chart. -/
theorem parameterCount_pos {v : ℕ} (hv : 0 < v) (k s : ℕ) : 0 < parameterCount v k s := by
  let : Nonempty (GrammarLabel (Fin v) (State (Fin v) s) (k+1)) := ⟨Sum.inl (0,⟨0,hv⟩)⟩
  exact Fintype.card_pos

/-- The genuine digit exponents distinguish the entire degree component. -/
theorem degreeMonomial_digits (v k : ℕ) :
    Function.Injective (fun ν : DegreeMonomial (Fin v) (k+1) => digitExponent (k+2) ν.val) ∧
      ∀ ν : DegreeMonomial (Fin v) (k+1), digitExponent (k+2) ν.val < (k+2)^v := by
  have hd (ν : DegreeMonomial (Fin v) (k+1)) (j) : ν.val j < k+2 :=
    (Finsupp.le_degree j ν.val).trans_lt (by rw [ν.property]; omega)
  refine ⟨fun p q hp => Subtype.ext (DFunLike.ext' (digitExponent_inj (by omega) (hd p) (hd q) hp)),
    fun p => digitExponent_lt (by omega) (hd p)⟩

/-- Renaming the label parameters by their enumeration preserves the actual image set. -/
theorem numberedTable_image (K : Type*) [Field K] (v k s : ℕ) :
    polynomialImage (numberedTable K v k s) =
      polynomialImage (fun i => map (Int.castRingHom K) (table (Fin v) k s i)) :=
  polynomialImage_rename (Fintype.equivFin _) _

/-- The field change of the numbered table is the coefficientwise extension of the table. -/
theorem numberedTable_map {E K : Type*} [Field E] [Field K] (i : E →+* K) (v k s : ℕ)
    (ν : DegreeMonomial (Fin v) (k+1)) :
    map i (numberedTable E v k s ν) = numberedTable K v k s ν := by
  rw [numberedTable, numberedTable, map_rename, map_map]
  exact congrArg (rename _) (congrArg (fun f : ℤ →+* K => map f (table (Fin v) k s ν))
    (Subsingleton.elim ..))

/-- The §9 input for every integral polynomial supplied by a genuine degree-component
border approximation, over the algebraic closure of the original field. -/
theorem numbered_table_closure_of_borderApprox {F : Type*} [Field F] (v k s : ℕ)
    (p : MvPolynomial (Fin v) ℤ)
    (hp : BorderApprox (k+1) s (map (Int.castRingHom F) p)) :
    Int.castRingHom (AlgebraicClosure F) ∘ coeffVector (k+1) p ∈ imageClosure
      (polynomialImage (numberedTable (AlgebraicClosure F) v k s)) := by
  rw [numberedTable_image]
  exact tableClosure_of_borderApprox_int p k s hp

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellStackTape

/-! # Calling a named-stack cell validator as a private multitape routine

The head of each tape scans the top of one named stack. A blank terminates that stack.
Push moves to the left, then writes. Pop erases the scanned digit and moves right.
Each instruction takes two native steps, with just one binary choice for a guess.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.StackTape

open VPVNP.RAMTape TeamPrivateTape TeamPrivateValue

variable {K Q : Type} {m : ℕ} [DecidableEq K]

/-- Read the occupied portion of a stack tape, stopping at its first blank. -/
def digits : List (Option Bool) → List Bool
  | [] | none :: _ => []
  | some b :: xs => b :: digits xs

/-- Abstract stack bank seen at an instruction boundary. -/
def values (e : K ≃ Fin m) (t : Fin m → SymbolTape (Option Bool)) : Stacks K :=
  fun k => digits ((t (e k)).head :: (t (e k)).right)

/-- Two native transitions per continuing stack instruction. -/
inductive Control (Q : Type) (m : ℕ) where
  | ready (q : Q)
  | idle (q : Q)
  | write (i : Fin m) (bit : Bool) (q : Q)
  deriving Fintype

private abbrev Head (m : ℕ) := Fin m → Option Bool
private abbrev Tapes (m : ℕ) := Fin m → SymbolTape (Option Bool)

private def stay (q : Control Q m) (h : Head m) : TapeCommand (Control Q m) (Option Bool) m :=
  ⟨q, h, fun _ => none⟩

private def seek (q : Q) (i : Fin m) (b : Bool) (h : Head m) : TapeCommand (Control Q m) (Option Bool) m :=
  ⟨.write i b q, h, Function.update (fun _ => none) i (some false)⟩

private def write (q : Q) (i : Fin m) (b : Bool) (h : Head m) : TapeCommand (Control Q m) (Option Bool) m :=
  ⟨.ready q, Function.update h i (some b), fun _ => none⟩

private def pop (f : Option Bool → Q) (i : Fin m) (h : Head m) : TapeCommand (Control Q m) (Option Bool) m :=
  ⟨.idle (f (h i)), Function.update h i none, Function.update (fun _ => none) i ((h i).map fun _ => true)⟩

/-- A fixed native private tape table for any signed validator on finitely many named stacks. -/
def table (e : K ≃ Fin m) (program : StackCode K Q) (neg : Q → Bool) :
    TapeTable (Control Q m) (Option Bool) m
  | .idle q, h => .one (stay (.ready q) h)
  | .write i b q, h => .one (write q i b h)
  | .ready q, h => match program q with
    | .halt ok => .halt ok (neg q)
    | .goto q' => .one (stay (.idle q') h)
    | .choose l r => .two (stay (.idle l) h) (stay (.idle r) h)
    | .push k b q' => .one (seek q' (e k) b h)
    | .pop k f => .one (pop f (e k) h)

private def head (t : Tapes m) : Head m := fun i => (t i).head

private theorem stay_eq (t : Tapes m) (q : Control Q m) :
    (stay q (head t)).apply none t = t := by funext i; rfl

private theorem push_eq (e : K ≃ Fin m) (k : K) (b : Bool) (q : Q) (t : Tapes m) :
    let u := (seek q (e k) b (head t)).apply none t
    values e ((write q (e k) b (head u)).apply none u) =
      Function.update (values e t) k (b :: values e t k) := by
  dsimp only
  funext j
  by_cases hj : j = k
  · subst j
    simp [values, seek, write, TapeCommand.apply, head, SymbolTape.move, digits]
  · have hn : e j ≠ e k := fun he => hj (e.injective he)
    simp [values, seek, write, TapeCommand.apply, head, SymbolTape.move, hj, hn]

private theorem tail_digits (xs : List (Option Bool)) :
    digits (xs.head?.getD none :: xs.tail) = digits xs := by
  cases xs <;> rfl

private theorem pop_eq (e : K ≃ Fin m) (k : K) (f : Option Bool → Q) (t : Tapes m) :
    values e ((pop f (e k) (head t)).apply none t) =
      Function.update (values e t) k (values e t k).tail := by
  funext j
  by_cases hj : j = k
  · subst j
    cases h : (t (e k)).head <;>
      simp [values, pop, TapeCommand.apply, head, SymbolTape.move, digits, h, tail_digits]
  · have hn : e j ≠ e k := fun he => hj (e.injective he)
    simp [values, pop, TapeCommand.apply, head, SymbolTape.move, hj, hn]

omit [DecidableEq K] in
private theorem head_eq (e : K ≃ Fin m) (k : K) (t : Tapes m) :
    (values e t k).head? = (t (e k)).head := by cases h : (t (e k)).head <;> simp [values, h, digits]

/-- At twice the stack clock the native machine has precisely the same signed count and
stops on every branch exactly when the stack machine does. -/
theorem simulation (e : K ≃ Fin m) (program : StackCode K Q) (neg : Q → Bool)
    (fuel : ℕ) (q : Q) (t : Tapes m) :
    (TapeStops (table e program neg) none (2*fuel) (.ready q) t ↔
      StopsWithin program fuel q (values e t)) ∧
    tapePaths (table e program neg) none (2*fuel) (.ready q) t =
      TeamStack.paths program neg fuel q (values e t) := by
  induction fuel generalizing q t with
  | zero => exact ⟨Iff.rfl,rfl⟩
  | succ fuel ih =>
    rw [Nat.mul_succ]
    cases h : program q with
    | halt ok => simp [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h]
    | goto r =>
      simp only [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h, stay]
      exact ih r t
    | choose l r =>
      simp only [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h, stay]
      exact ⟨and_congr (ih l t).1 (ih r t).1, congrArg₂ (· + ·) (ih l t).2 (ih r t).2⟩
    | pop k f =>
      let u := (pop f (e k) (head t)).apply none t
      have hp := ih (f (head t (e k))) u
      simp only [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h, pop, stay]
      rw [← pop_eq e k f t, head_eq]
      exact hp
    | push k b r =>
      let u := (seek r (e k) b (head t)).apply none t
      have hp := ih r ((write r (e k) b (head u)).apply none u)
      simp only [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h, seek, write]
      rw [← push_eq e k b r t]
      exact hp

private theorem digits_map (xs : List Bool) : digits (xs.map some) = xs := by
  induction xs with | nil => rfl | cons b xs ih => simp [digits, ih]

/-- Loading the ordinary private input tape places exactly the incoming bit string on its
named port, with all the other stacks empty. -/
theorem values_input (e : K ≃ Fin m) (i : K) (xs : List Bool) :
    values e (input none some (e i) xs) = Function.update (fun _ => []) i xs := by
  funext k
  by_cases h : k = i
  · subst k
    cases xs with
    | nil => simp [values, input, digits]
    | cons b xs => simp [values, input, digits, digits_map]
  · have he : e k ≠ e i := fun eq => h (e.injective eq)
    simp [values, input, h, he, digits]

end CellMacro.StackTape

end BorderVNP
end Computability
end OAI

end
