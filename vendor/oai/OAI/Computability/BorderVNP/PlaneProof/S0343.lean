module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0272
public import OAI.Computability.BorderVNP.PlaneProof.S0292
public import OAI.Computability.BorderVNP.PlaneProof.S0332
public import OAI.Computability.BorderVNP.PlaneProof.S0298
public import OAI.Computability.BorderVNP.PlaneProof.S0331
public import OAI.Computability.BorderVNP.PlaneProof.S0257
public import OAI.Computability.BorderVNP.PlaneProof.S0231
public import OAI.Computability.BorderVNP.PlaneProof.S0310
public import OAI.Computability.BorderVNP.PlaneProof.S0333
public import OAI.Computability.BorderVNP.PlaneProof.S0282
public import OAI.Computability.BorderVNP.PlaneProof.S0248
public import OAI.Computability.BorderVNP.PlaneProof.S0334
public import OAI.Computability.VPVNP.RAMTapeWordSlice

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedSewnRecordEmitter

/-! # Immutable numeric records of the exterior sewing stage

Each positive maximal interval enables exactly one six-word clamp or nine-word
equality. Both possibilities read the same scalar bank. Old input positions
are relative to the work prefix and successor inputs follow the whole old site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField ParseBatchSort VPVNP.VerifierNetwork CellSparse
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0098 (zero_value)
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- An interval ordinal and a choice of the clamp or equality record. -/
abbrev Row (n : ℕ) := Fin n × Bool
/-- A bit in one of the nine record words reserved at an interval ordinal. -/
abbrev Payload (n w : ℕ) := Fin n × Fin 9 × Fin w
/-- The fragment pins and the work and total-size words supplied for each interval. -/
abbrev Input (n w : ℕ) := Fragment.Pin n w ⊕ (Fin n × Bool × Fin w)

private def count (sourced : Bool) := if sourced then 9 else 6

private theorem count_le (b : Bool) : count b ≤ 9 := by cases b <;> decide

private def tags (b : Bool) := List.ofFn fun k : Fin (count b) => Layer.kind (k.castLE (count_le b))

/-- The two fixed row shapes at each interval ordinal share their physical nine-word bank. -/
def schema (n w : ℕ) : Schema (Row n) (Payload n w) where
  rows := (List.finRange n).flatMap fun i => [(i,false),(i,true)]
  tags r := tags r.2
  width _ := w
  pin r i j := (r.1,⟨i.val,by have h : i.val < (tags r.2).length := i.isLt; simp only [tags,List.length_ofFn] at h; exact h.trans_le (count_le _)⟩,j)

variable {n w : ℕ}

private def lit (a : ℕ) (j : Fin w) : Expr (Input n w) := .const (a.testBit (w-1-j.val))

private def raw (i : Fin n) (k : Fin 4) (j : Fin w) : Expr (Input n w) := .input (.inl (i,.inr (k,j)))

private def plus (i : Fin n) (b : Bool) (k : Fin 4) :=
  addWord (fun j : Fin w => (.input (.inr (i,b,j)) : Expr (Input n w))) (raw i k)

private def scalar (i : Fin n) (k : Fin 9) (j : Fin w) : Expr (Input n w) :=
  ![.and (.input (.inl (i,.inl true))) (lit 1 j),lit 1 j,raw i 2 j,plus i false 1 j,
    lit 0 j,lit 1 j,plus i true 3 j,lit 0 j,lit 1 j] k

private def expr : Pins (Row n) (Payload n w) w → Expr (Input n w)
  | .inl ((i,b),.inl ()) => .and (.input (.inl (i,.inl false))) (if b then .input (.inl (i,.inl true))
      else .not (.input (.inl (i,.inl true))))
  | .inl ((i,_),.inr j) => raw i 0 j
  | .inr (i,k,j) => scalar i k j

/-- The actual Boolean field emitter on the interval frame and the two looked-up prefix words. -/
noncomputable def frame (n w : ℕ) := (Frame.initial (id : Input n w → _)).step (expr (n:=n) (w:=w))

private theorem eval_expr (x : Input n w → Bool) (r) : (frame n w).eval x r = (expr r).eval x := by
  have hid : (Frame.initial (id : Input n w → _)).eval x = x := funext (Frame.initial_eval id x)
  simp only [frame,Frame.step_eval,hid]

private theorem plus_size (i : Fin n) (b : Bool) (k : Fin 4) (j : Fin w) :
    (plus i b k j).size ≤ 16*w+22 := sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) _

/-- Every output has a direct bounded formula. Neither widths nor site capacities index gates. -/
theorem frame_size : (frame n w).size ≤ (2*n*(1+w)+9*n*w)*(16*w+22) := by
  have hb (r) : (expr (n:=n) (w:=w) r).size ≤ 16*w+22 := by
    rcases r with ⟨⟨i,b⟩,u | j⟩ | ⟨i,k,j⟩
    · cases u; cases b <;> simp [expr,StatementCircuit.Expr.size]
    · change 1 ≤ _; omega
    · fin_cases k <;> first | exact plus_size .. | (change 1 ≤ _; omega) | (change 3 ≤ _; omega)
  have h := Frame.step_size_le (Frame.initial (id : Input n w → _)) expr _ hb
  simpa only [frame,Frame.initial_size,zero_add,Pins,Row,Payload,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,Fintype.card_unit,Nat.mul_comm 2 n,Nat.mul_comm 9 n,Nat.mul_assoc] using h

/-- The active slot has exactly the observed opcode. -/
theorem flag (x : Input n w → Bool) (i : Fin n) (b : Bool) :
    (frame n w).eval x (.inl ((i,b),.inl ())) = true ↔
      Fragment.active (x ∘ Sum.inl) i = true ∧ x (.inl (i,.inl true)) = b := by
  cases b <;> simp [eval_expr,expr,Fragment.active,StatementCircuit.Expr.eval]

/-- Both fixed opcode candidates carry the same actual physical site number. -/
theorem owner_eq (x : Input n w → Bool) (i : Fin n) (b : Bool) :
    owner ((frame n w).eval x) (i,b) = (Fragment.parse (x ∘ Sum.inl) i).site := by
  simp [owner,eval_expr,expr,raw,Fragment.parse,Fragment.parseRow,Fragment.word,StatementCircuit.Expr.eval]

private theorem raw_value (x : Input n w → Bool) (i : Fin n) (k : Fin 4) :
    wordValue x (raw i k) = Fragment.word (fun j => x (.inl (i,j))) k := rfl

private theorem lit_value (x : Input n w → Bool) (a : ℕ) (h : a < 2^w) : wordValue x (lit a) = a :=
  (ParseRecords.bigValue_testBit w a).trans (Nat.mod_eq_of_lt h)

private def baseWord (x : Input n w → Bool) (i : Fin n) (b : Bool) := value fun j => x (.inr (i,b,j))

private theorem plus_value (x : Input n w → Bool) (i : Fin n) (b : Bool) (k : Fin 4)
    (fit : baseWord x i b + Fragment.word (fun j => x (.inl (i,j))) k < 2^w) :
    wordValue x (plus i b k) = baseWord x i b + Fragment.word (fun j => x (.inl (i,j))) k :=
  addWord_value _ _ _ fit

private theorem scalar_values (x : Input n w → Bool) (i : Fin n) (s : Site)
    (hw : baseWord x i false = s.work) (he : baseWord x i true = s.size)
    (one : 1 < 2^w) (oldFit : s.work + Fragment.word (fun j => x (.inl (i,j))) 1 < 2^w)
    (newFit : x (.inl (i,.inl true)) = true → s.size + Fragment.word (fun j => x (.inl (i,j))) 3 < 2^w)
    (c : Fin 9) (valid : c.val < count (x (.inl (i,.inl true)))) :
    let z := Fragment.word fun j => x (.inl (i,j))
    value (fun j => (frame n w).eval x (.inr (i,c,j))) =
      ![Bool.toNat (x (.inl (i,.inl true))),1,z 2,s.work+z 1,0,1,s.size+z 3,0,1] c := by
  intro z
  simp only [eval_expr,expr]
  have old := plus_value x i false 1 (by rwa [hw])
  rw [hw] at old
  have h0 := lit_value x 0 (Nat.two_pow_pos _)
  have h1 := lit_value x 1 one
  have op : wordValue x (fun j => scalar i 0 j) = (x (.inl (i,.inl true))).toNat := by
    cases h : x (.inl (i,.inl true)) with
    | false => simpa only [wordValue,scalar,Matrix.cons_val_zero,StatementCircuit.Expr.eval,h,
        Bool.false_and,Bool.toNat_false] using (zero_value w)
    | true => simpa only [wordValue,scalar,Matrix.cons_val_zero,StatementCircuit.Expr.eval,h,
        Bool.true_and,Bool.toNat_true] using h1
  cases hs : x (.inl (i,.inl true)) with
  | false =>
    have hk : c.val < 6 := by simpa [hs,count] using valid
    fin_cases c <;> first | exact op.trans (congrArg Bool.toNat hs) | exact h0 | exact h1 | exact old | rfl | (exfalso; exact (by decide : ¬ (6:ℕ) < 6) hk)
  | true =>
    have new := plus_value x i true 3 (by rw [he]; exact newFit hs)
    rw [he] at new
    fin_cases c <;> first | exact op.trans (congrArg Bool.toNat hs) | exact h0 | exact h1 | exact old | exact new | rfl

private theorem canonical (b : Bool) (s : Site) (start wid new : ℕ) :
    List.ofFn (fun k : Fin (count b) =>
      (Layer.kind (k.castLE (count_le b)),![b.toNat,1,wid,s.work+start,0,1,s.size+new,0,1] (k.castLE (count_le b)))) =
      marked (Interval.record s ⟨start,wid,if b then some new else none⟩) := by cases b <;> rfl

/-- The immutable six or nine words and both address relocation positions describe the
actual selected interval of the retained site's input. Only a live source needs a fitting target. -/
theorem read (x : Input n w → Bool) (i : Fin n) (s : Site) (one : 1 < 2^w)
    (hw : value (fun j => x (.inr (i,false,j))) = s.work)
    (he : value (fun j => x (.inr (i,true,j))) = s.size)
    (oldFit : s.work + (Fragment.parse (x ∘ Sum.inl) i).run.oldStart < 2^w)
    (newFit : ∀ j ∈ (Fragment.parse (x ∘ Sum.inl) i).run.source, s.size+j < 2^w) :
    (schema n w).read ((frame n w).eval x) (i,x (.inl (i,.inl true))) =
      marked ((Fragment.parse (x ∘ Sum.inl) i).run.record s) := by
  let b := x (.inl (i,.inl true))
  let z := Fragment.word (fun j => x (.inl (i,j)))
  have target : b = true → s.size + z 3 < 2^w := by
    intro h
    apply newFit
    change z 3 ∈ (if b then some (z 3) else none)
    simp [h]
  change _ = marked (Interval.record s ⟨z 1,z 2,if b then some (z 3) else none⟩)
  rw [← canonical b s,Schema.read]
  apply List.ext_getElem
  · simp [schema,tags,b]
  · intro j hj hj'
    simp only [schema,List.getElem_ofFn,tags] at *
    have hlt : j < count b := by simpa using hj'
    let c : Fin 9 := ⟨j,hlt.trans_le (count_le b)⟩
    apply Prod.ext
    · change (List.ofFn _)[j]' _ = _
      rw [List.getElem_ofFn]
    · exact scalar_values x i s hw he one oldFit target c hlt

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedProgramBoxRoster

/-! # Public physical slot of each stored private factor

The rectangle for every seed is complete on every accepted histogram. Its
paid sites store one immutable template table even for multiplicity zero.
The old part of the rectangle keeps its original descriptors and its holes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep Shortening.StaticRows Shortening.PublicParallel CellSparse
open scoped Classical

/-- Every retained program has precisely its birth site's one-copy factor tables. -/
theorem Site.Retention.boxes_eq {a s : Site} (h : a.Retention s) : s.boxes = a.boxes := by
  induction h <;> first | rfl | assumption

/-- All stages of this lineage refer to the same immutable factor bodies. -/
theorem Site.Lineage.boxes_eq_birth {w : ℕ} (s : Site.Lineage w) : s.program.boxes = s.birth.boxes :=
  s.retention.boxes_eq

namespace BoxRoster

/-- A fixed padded table specifies the real box bodies and fills every
unoccupied physical site with an empty list. -/
structure Realizes {X α : Type*} {s : ℕ} (row : X ↪ Fin s) (bodies : X → List α)
    (known : Fin s → List α) : Prop where
  live : ∀ v, known (row v) = bodies v
  hole : ∀ i, i ∉ Set.range row → known i = []

/-- Exact equality with the slot lookup used by the final sorted cell. -/
theorem Realizes.slots_eq {X : Type} {α : Type*} {s : ℕ} {row : X ↪ Fin s} {bodies : X → List α}
    {known : Fin s → List α} (h : Realizes row bodies known) (i : Fin s) :
    FinalCell.slots row bodies i = known i := by
  by_cases present : ∃ v, row v = i
  · obtain ⟨v,rfl⟩ := present
    rw [FinalCell.slots,Function.partialInv_left row.injective]
    exact (h.live v).symm
  · have hx : Function.partialInv row i = none := by
      cases he : Function.partialInv row i with
      | none => rfl
      | some v => exact (present ⟨v,(row.injective.isPartialInv v i).mp he⟩).elim
    rw [FinalCell.slots,hx,h.hole i present]
    rfl

/-- Reindex the padded public array along its scheduled capacity equality. -/
theorem Realizes.reindex {X α : Type*} {s t : ℕ} {a : X ↪ Fin s} {body : X → List α}
    {known : Fin s → List α} (h : Realizes a body known) (b : X ↪ Fin t) (f : Fin t ≃ Fin s)
    (eqn : ∀ v, f (b v) = a v) : Realizes b body (known ∘ f) := by
  constructor
  · intro v
    rw [Function.comp_apply,eqn,h.live]
  · intro r hr
    apply h.hole
    rintro ⟨v,hv⟩
    exact hr ⟨v,f.injective ((eqn v).trans hv)⟩

/-- Child-major rectangle of the previous public descriptors. -/
def parallel {α : Type*} {k s : ℕ} (known : Fin k → Fin s → List α) (r : Fin (k*s)) :=
  let z : Fin k × Fin s := finProdFinEquiv.symm r
  known z.1 z.2

/-- Each old slot stays live or empty at its exact parallel site index. -/
theorem Realizes.parallel {α : Type*} {k s : ℕ} {X : Fin k → Type*} {row : ∀ j, X j ↪ Fin s}
    {body : ∀ j, X j → List α} {known : Fin k → Fin s → List α} (h : ∀ j, Realizes (row j) (body j) (known j)) :
    Realizes (parallelName row) (fun v => body v.1 v.2) (BoxRoster.parallel known) := by
  constructor
  · rintro ⟨j,v⟩
    change (fun z : Fin k × Fin s => known z.1 z.2) (finProdFinEquiv.symm (finProdFinEquiv (j,row j v))) = _
    rw [Equiv.symm_apply_apply]
    exact (h j).live v
  · intro i absent
    obtain ⟨⟨j,r⟩,rfl⟩ := finProdFinEquiv.surjective i
    change (fun z : Fin k × Fin s => known z.1 z.2) (finProdFinEquiv.symm (finProdFinEquiv (j,r))) = []
    rw [Equiv.symm_apply_apply]
    apply (h j).hole
    rintro ⟨v,rfl⟩
    exact absent ⟨⟨j,v⟩,rfl⟩

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (number : e.Entry → ℕ)

/-- The body fixed by each publicly named template. Its paid entry uses the
actual crossing identity's coefficient dictionary, for all profile counts. -/
noncomputable def template : TemplateSite e → List (List Factor)
  | .inl _ | .inr (.inl _) => []
  | .inr (.inr ⟨a,v⟩) => [[PaidBox.tableFactor e number a v]]

/-- Static descriptor rectangle after a complete seed population is installed. -/
noncomputable def sewn {s n : ℕ} (known : Fin s → List (List Factor)) (i : Fin (siteCapacity e s n)) :=
  match (finSumFinEquiv.symm i : Fin s ⊕ Fin (n*Fintype.card (TemplateSite e))) with
  | .inl r => known r
  | .inr t => template e number ((Fintype.equivFin _).symm (finProdFinEquiv.symm t).2)

/-- The native site roster after the fixed sequence of inner rectangles. At
each combining step the same predecessor array appears once per physical child. -/
noncomputable def steps {b k : ℕ} {V : ℕ → ℕ} (seeds : Fin b → ℕ)
    (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (seeds i))
    (base : Fin (V 0) → List (List Factor)) : (j : ℕ) → Fin (V j) → List (List Factor)
  | 0 => base
  | j+1 => if h : j<b then fun r =>
      let ix : Fin b := ⟨j,h⟩
      sewn (s := k*V j) (n := seeds ix) e number
        (parallel (k := k) (s := V j) (fun _ => steps seeds rect base j)) (Fin.cast (rect ix) r)
    else fun _ => []

variable [NeZero D] {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ} (p : Pack D P bits K)
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm) (names : A → ℕ) {s n ne np : ℕ}
    (oldSite : p.layout.Site ↪ Fin s) (seed : A ≃ Fin n) {ns : ℕ}
    (used : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edge : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- One actual physical combining step realizes the predetermined rectangle,
including all holes. No multiplicity or cable assignment enters its box roster. -/
theorem sewn_realizes (known : Fin s → List (List Factor)) (ho : Realizes oldSite (fun v => (old v).boxes) known) :
    let site := siteRows e p oldSite seed.toEmbedding
    Realizes site (fun v => (roundSites e p bin perm positive first q names number used edge port old cuts v).boxes)
      (sewn (n := n) e number known) := by
  intro site
  constructor
  · rintro (v|⟨a,t⟩)
    · have key : site (.inl v) = finSumFinEquiv (.inl (oldSite v)) := rfl
      simpa only [key,sewn,Equiv.symm_apply_apply,roundSites,Site.retain] using ho.live v
    · have key : site (.inr ⟨a,t⟩) = finSumFinEquiv (.inr (finProdFinEquiv (seed a,Fintype.equivFin _ t))) := rfl
      simp only [key,sewn,Equiv.symm_apply_apply]
      rcases t with ⟨⟩ | u | ⟨i,v⟩ <;> rfl
  · intro i hi
    obtain ⟨r,rfl⟩ := finSumFinEquiv.surjective i
    rcases r with r | z
    · rw [sewn,Equiv.symm_apply_apply]
      apply ho.hole
      rintro ⟨v,rfl⟩
      exact hi ⟨.inl v,rfl⟩
    · obtain ⟨⟨a,t⟩,rfl⟩ := finProdFinEquiv.surjective z
      obtain ⟨a,rfl⟩ := seed.surjective a
      obtain ⟨t,rfl⟩ := (Fintype.equivFin (TemplateSite e)).surjective t
      exact (hi ⟨.inr ⟨a,t⟩,rfl⟩).elim

end BoxRoster
end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankCellStatic

/-! # Static private-cell compiler premises for the actual sorted packet

The reports use the real little-endian count fields at the end of the
assignment. The record-count estimate counts one row per live incident
binding, independently of the number of generated guard nodes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing Shortening CellSparse CellAddresses InheritedBank DiagonalTallyCellReports
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0322 (ordered_sum_le site_load_le)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0332 (off)

variable {D s n p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n) (portID : P ↪ Fin p)
  (owner : Fin s → ℕ) (state : N.Site → Site)

private noncomputable abbrev load (c : ℕ) (ex : Bool) :=
  localRecords N ex (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad) (fun v => cell v = c)

/-- A public row contributes one entry before the guard is expanded. All final
physical incidence ties together contribute at most one more local record
count, even in a cell containing self-loops or empty cables. -/
theorem record_count_le (c : ℕ) (reports : List (List ℕ)) (ho : ∀ v, owner (siteID v) = cell v) :
    (directory owner N cell siteID edgeID portID state c reports).records.length ≤ 2*load N cell state c false := by
  let is := sites siteID owner c
  let rows (v : N.Site) := (state v).placedRows (off N cell siteID state v) (firstBox siteID owner state v) ++
    binding N cell siteID edgeID portID state v
  change (is.flatMap rows).length ≤ _
  rw [List.length_flatMap]
  apply ordered_sum_le N state false (fun v => cell v = c) is (sites_nodup _ _ _) (fun v hv =>
    (ho v).symm.trans (site_owner siteID owner hv)) (fun v => (rows v).length) 2
  intro v _
  let one := localRecords N false (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad) (fun u => u = v)
  have h1 : (state v).rows.length ≤ one := by
    apply le_trans ?_ (site_load_le N state v).1
    unfold Site.staticNodes Directory.recordNodes
    omega
  have h2 := tieRows_le N false (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad) (fun _ => True) v
  let equiv : Incident N v ≃ {z : N.Edge // True ∧ (N.src z = v ∨ N.dst z = v)} :=
    Equiv.subtypeEquivRight fun _ => ⟨fun h => ⟨trivial,h⟩,And.right⟩
  have cardEq : Fintype.card (Incident N v) + Fintype.card (Attached N v) = tieRows N (fun _ => True) v := by
    unfold tieRows
    apply congrArg₂ (· + ·) _ rfl
    convert! Fintype.card_congr equiv using 1
    congr! 2
  have ht : (binding N cell siteID edgeID portID state v).length ≤ one := by
    rw [binding,Placement.length_ties,cardEq]
    exact h2
  simp only [rows,List.length_append,Site.placedRows,List.length_map,two_mul]
  exact Nat.add_le_add h1 ht

/-- Report serialization contains exactly one fixed-width word per gadget. -/
theorem countFields_digits (base gadgets w : ℕ) :
    ((countFields base gadgets w).map List.length).sum = gadgets*w := by
  simp [countFields,List.map_ofFn,Function.comp_def]

/-- The actual compiler directory has its public, one-copy table, traversal
and list-length bounds at the paper's private-cell scales. -/
theorem compiler_static (c base gadgets digits M E : ℕ) (ho : ∀ v, owner (siteID v) = cell v)
    (schema : ∀ v, (state v).Schema) (hpub : load N cell state c false ≤ M) (hexp : load N cell state c true ≤ M)
    (hg : gadgets ≤ M+1) (hw : digits ≤ M+1) :
    let dir := directory owner N cell siteID edgeID portID state c (countFields base gadgets digits)
    dir.StaticBounds 1026 M ∧ Packet.storedMass dir ≤ 1026*(M+1)^2 ∧
      dir.records.length ≤ 4*(M+E+1)^3 ∧ dir.reportedCounts.length ≤ 4*(M+E+1)^3 ∧ dir.visitCount ≤ M := by
  intro dir
  obtain ⟨rec,box,store,visit⟩ := directory_load owner N cell siteID edgeID portID state c _ ho schema
  have len := record_count_le N cell siteID edgeID portID owner state c (countFields base gadgets digits) ho
  have square : M+1 ≤ (M+1)^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right (M+1) (Nat.succ_pos M)
  have hs : M ≤ 1026*(M+1)^2 := (Nat.le_succ M).trans (square.trans (Nat.le_mul_of_pos_left _ (by decide)))
  have hc : M+1 ≤ (M+E+1)^3 :=
    (show M+1 ≤ M+E+1 by omega).trans (Nat.le_self_pow (by decide) (M+E+1))
  have hreport : dir.reportedCounts.length = gadgets := countFields_length _ _ _
  have hdigits : dir.reportWidth = gadgets*digits := countFields_digits _ _ _
  refine ⟨⟨?_,?_,?_,?_⟩,store.trans (hpub.trans hs),?_,?_,visit.trans hexp⟩
  · have h := Nat.mul_le_mul_left 1026 hpub
    have t := Nat.mul_le_mul_left 1026 square
    change dir.recordMass ≤ 1026*load N cell state c false+1 at rec
    omega
  · exact box.trans ((Nat.add_le_add_right hpub _).trans (Nat.le_mul_of_pos_left _ (by decide)))
  · rw [hdigits]
    exact (Nat.mul_le_mul hg hw).trans (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by decide))
  · exact hreport.le.trans (hg.trans (Nat.le_mul_of_pos_left _ (by decide)))
  · exact len.trans ((Nat.mul_le_mul_left 2 hpub).trans (Nat.mul_le_mul (by decide) ((Nat.le_succ M).trans hc)))
  · exact hreport.le.trans (hg.trans (hc.trans (Nat.le_mul_of_pos_left _ (by decide))))

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalRoutingReturn

/-! # Routing and delivery arrays at the end of a native history evaluation

The table interpreter reads the reserved profile, computes the history
state once and runs the routing fields on those same wires. Its actual
output words therefore give the physical image at the allocated base.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA GeometryFrameEncoding VerifierNetwork Packing
open DiagonalResidueRAM RoutingOutputs CellAddressCircuit ParseBatchSort

variable {X Y Z V : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype V]
    {active reserve s m n C d k w J A o W : ℕ}

/-- Shared field and row computations appended once to the final history state. -/
noncomputable def terminalEmitter (F : Fields s m n C d k w Z) (hk : k ≤ w)
    (old : Fin J → Fin s) (ports : Fin A → Fin n) (rest : VerifierNetwork.Frame Z (Outputs o w))
    (source : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ V) Z) :=
  ((full F hk old ports rest).select Sum.inl).subst source

/-- A returning concrete geometry evaluation produces all physically addressed
routing outputs and preserves the ordinary frame and lower live inputs. -/
theorem GeometryReturn.routing_image
    (history : VerifierNetwork.Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ reserve)
    (F : Fields s m n C d k w Z) (hk : k ≤ w) (hw : w ≤ W)
    (old : Fin J → Fin s) (ports : Fin A → Fin n) (rest : VerifierNetwork.Frame Z (Outputs o w))
    (source : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ V) Z)
    (x : X → Bool) (word : Fin reserve → Bool)
    {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {bank after : Bank W} {mem result : Memory W}
    {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)} :
    let emit := terminalEmitter F hk old ports rest source
    let v := fun j => history.eval (Sum.elim x (readProfile order fit word)) (.inl j)
    let y := source.eval (Sum.elim (Sum.elim x word) v)
    GeometryReturn pub mac bank mem fresh dest clock (emittedWords history order fit emit x word) es after result →
      Runs pub mac GeometryAdvice.reconstruct bank mem es after result ∧ traceCost es ≤ clock ∧
      Image F old ports y dest (readings result) ∧
      (∀ i : Fin o, result (dest+m*3+RoutingOutputs.count m C J A+i.val) =
        DiagonalResidueRAM.word W (value fun j => rest.eval y (.inl (i,j)))) ∧
      ∀ a < fresh, result a = mem a := by
  intro emit v y run
  have raw (i : Fin (m*3+(RoutingOutputs.count m C J A+o))) : result (dest+i.val) =
      DiagonalResidueRAM.word W (value fun j => (full F hk old ports rest).eval y (.inl (i,j))) := by
    apply Fin.ext
    rw [word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) hw))]
    simpa only [emit,emittedWords,terminalEmitter,VerifierNetwork.Frame.subst_eval,VerifierNetwork.Frame.select_eval,
      v,y,readings] using run.words i
  obtain ⟨image,other⟩ := of_packed_words F hk hw old ports rest y dest result raw
  exact ⟨run.run,run.time,image,other,run.preserved⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRoutingSewn

/-! # Export of the genuine final sewn network from its measured public history

The static exterior rectangle supplies exactly four possible interval rows per
original grid block. Only occupied pieces have positive width. The original site
pins are fixed across histories, while their present owners come from the shared
history's output. No new guesses are introduced by the routing export.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddressCircuit CellAddressPhysical Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open RoutingISA GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM

variable {D s old n C d k w J o u W : ℕ} {σ γ : Type*} [Fintype σ] [Fintype γ]

/-- The native output represents the physical grouped and sewn network, with both
interior and exterior cables in the checked ordinal order and every free port in
team-major order. Only the previous (pre-sewing) sparse history is required. -/
theorem sewn_export_runs (p : Params) (hp : p.Valid) {A P₀ : Type} {bits : A → ℕ}
    (N : Network D A bits) (lane : P₀ ↪ Σ a, Fin (bits a))
    {phys : PublicPort p.R p.processors p.literal p.link ≃ P₀} (hosts : BlockHosts (FineView.layout N lane) phys p.g)
    (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin old) (portID : A ↪ Fin n)
    (F : Fields s old n C d k w σ) (source : Frame γ σ) (name : ℕ → ℕ → ℕ)
    (hostNames : ∀ (t : Fin (p.R+1)) i, i < p.sites → name t.val i = (F.sites (siteID (hosts.host (t,i)))).val)
    (groupFits : p.g < 2^w) (hk : k ≤ w) (width : w ≤ W) (oldPins : Fin J → Fin s)
    (rest : Frame (σ ⊕ Bool) (Outputs o w)) (pins : γ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (s0 : Bank W) (m0 : Memory W)
    (f : BroadcastFrame) (st : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (fit : f.Fits W (pub 0).val) (space : st.Fits f W (pub 0).val) :
    let M := finalLayout p hosts
    let B := fields F p name
    let hist := withSewnFields source
    let t := compile ((full B hk oldPins id rest).subst hist) pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let y := hist.eval input
    Represents N cell aux siteID edgeID portID F (source.eval input) →
    GeometryOutput.Placement pub l base start st.dense src t → PhysicalInput pub m0 f st L P l base start src t x →
    rest.eval y (.inr ()) = true →
      Represents M cell aux siteID (mergedEdges p hp edgeID) finProdFinEquiv.toEmbedding B y ∧
      ∃ es z mz, Runs pub mac reconstruct s0 m0 es z mz ∧
        traceCost es ≤ GeometryAdvice.cost W u t.size ((old+p.slots)*3+(count (old+p.slots) C J ((p.R+1)*p.sites)+o)) w ∧
        Image B oldPins id y l.dest (readings mz) ∧
        (∀ i : Fin o, mz (l.dest+(old+p.slots)*3+count (old+p.slots) C J ((p.R+1)*p.sites)+i.val) =
          word W (ParseBatchSort.value fun j => rest.eval y (.inl (i,j)))) ∧
        ∀ addr, addr < base → addr < start → addr < l.temp → addr < l.dest → addr < st.dense → mz addr = m0 addr := by
  intro M B hist t input y before place actual valid
  exact ⟨frame_represents p hp N lane hosts cell aux siteID edgeID portID F source input before name hostNames groupFits,
    history_export_runs B hk width oldPins id rest hist pins x pub mac s0 m0 f st L P l base start src fit space
      place actual valid⟩

/-- The same history is charged once when appended to the actual full export, with
all private-marker and original staging outputs. -/
theorem sewn_export_size {s old n C d k w J o L R : ℕ} (p : Params)
    (F : Fields s old n C d k w σ) (source : Frame γ σ) (name : ℕ → ℕ → ℕ) (hk : k ≤ w)
    (oldPins : Fin J → Fin s) (rest : Frame (σ ⊕ Bool) (Outputs o w))
    (rows : 1+CellAddressCircuit.count s (old+p.slots) ((p.R+1)*p.sites) C+J+((p.R+1)*p.sites) ≤ R)
    (widths : d ≤ L ∧ k ≤ L ∧ w ≤ L ∧ Nat.clog 2 R ≤ L) :
    let B := fields F p name
    ((full B hk oldPins id (withPrivateViews B oldPins rest)).subst (withSewnFields source)).size ≤
      source.size+2+rest.size+15000*R*(L+1)^3 := by
  intro B
  rw [Frame.subst_size]
  exact (Nat.add_le_add (withSewnFields_size source) (full_size_le B hk oldPins id rest rows widths)).trans (by omega)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACubeArenaFields

/-! # Length-only literal fields for the joint cube, routing and lookup allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

/-- Scalar installed at an absolute extended-frame position. The geometric
reconstruction fields, actual header and report-scan controls have their own
encoders and remain available through the caller's vector. -/
noncomputable def Layout.operand (l : Layout) : ℕ → Option ℕ
  | 47 => some (CubeConstants.idBase l.stop l.n l.b l.h l.K l.s)
  | 48 => some l.publicBase
  | 49 => some l.heads
  | 50 => some l.nodes
  | 51 => some l.demands
  | 52 => some l.cableMean
  | 53 => some l.dataMean
  | 56 => some l.alphabet
  | 57 => some l.widthBase
  | 58 => some l.ordinalBase
  | 62 => some l.powerBase
  | 72 => some l.hostDirectory
  | 74 => some l.header.d
  | 75 => some l.groupWeights
  | 76 => some l.teamTotals
  | 77 => some l.ownerBase
  | 78 => some l.vertexBase
  | 79 => some (l.stop+2)
  | 81 => some l.stop
  | 82 => some (l.stop+1)
  | 83 => some (argumentWidth l.n l.b l.h l.K l.s)
  | 84 => some (Fintype.card (Vertex (l.n+1)))
  | 85 => some l.pairBase
  | 86 => some l.pairStride
  | 88 => some l.singleBank
  | 91 => some l.pairDirectory
  | 93 => some (bankWidth l.n l.b l.h l.K l.s)
  | 94 => some (selectorWidth l.n l.K l.h)
  | _ => none

/-- Pack the address choices into the true 81-word literal extension. -/
noncomputable def Layout.extension {w : ℕ} (l : Layout) (old : Fin 81 → Word w) (j : Fin 81) : Word w :=
  (l.operand (31+j.val)).elim (old j) (TeamTapeInputEmit.word w)

/-- The actual memory left by the distributed literal copy and native unpacking
contains the intended operand, provided this particular scalar fits. -/
theorem Layout.read_operand {w : ℕ} (l : Layout) (old : Fin 81 → Word w)
    (m : ℕ → ℕ) (frame : ℕ) (resident : ∀ i : Fin 81, m (frame+31+i.val) = (l.extension old i).val)
    {k x : ℕ} (bounds : 31 ≤ k ∧ k ≤ 111) (operand : l.operand k=some x) (fit : x<2^w) :
    m (frame+k)=x := by
  let i : Fin 81 := ⟨k-31,by omega⟩
  have eq : 31+i.val=k := by dsimp [i]; omega
  have r := resident i
  rw [Nat.add_assoc,eq] at r
  simpa [extension,eq,operand,TeamTapeInputEmit.word,Nat.mod_eq_of_lt fit] using r

/-- Fields outside the joint cube allocation still come from their own
geometry, tally or host-task address vector. -/
theorem Layout.extension_other {w : ℕ} (l : Layout) (old : Fin 81 → Word w) (i : Fin 81)
    (h : l.operand (31+i.val)=none) : l.extension old i = old i := by
  simp [extension,h]

/-- Ordinary public operands controlling the actual contiguous routing table.
A native table starts at its true frame-12 pointer and computes its row count
before using these four address banks. -/
def Layout.bootOperand (l : Layout) (frame : ℕ) : ℕ → Option ℕ
  | 13 => some l.records
  | 14 => some 0
  | 17 => some (l.table frame 0).widths
  | 18 => some (l.table frame 0).offsets
  | 19 => some (l.table frame 0).used
  | 21 => some (l.table frame 0).ordinals
  | _ => none

/-- The six operand values are length-only, including when the emitted
descriptor count differs from the reserved row capacity. -/
theorem Layout.boot_table (l : Layout) (frame count : ℕ) :
    l.bootOperand frame 13=some (l.table frame count).records ∧
    l.bootOperand frame 14=some 0 ∧
    l.bootOperand frame 17=some (l.table frame count).widths ∧
    l.bootOperand frame 18=some (l.table frame count).offsets ∧
    l.bootOperand frame 19=some (l.table frame count).used ∧
    l.bootOperand frame 21=some (l.table frame count).ordinals := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATypedTaskWindows

/-! # Explicit length-only allocation of the task producer's output windows

Given a common ceiling on all inputs, use consecutive arenas for the global
three-word calls, compact seven-word task table, unpacked scratch, and retained
bursts. The choice depends on the public dimensions and the worst-case sizes.
Only populated words count toward the execution budget.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM

/-- Place all task-produced outputs after the last input address. -/
def Layout.windows (l : Layout) (limit scratchWidth burstWidth : ℕ) : Layout :=
  { l with
    calls := limit
    tasks := limit+3*l.cells
    scratch := limit+3*l.cells+7*l.cells
    bursts := limit+3*l.cells+7*l.cells+scratchWidth*l.cells
    scratchStride := scratchWidth
    burstStride := burstWidth }

/-- End of the final length-only arena. -/
def Layout.windowsEnd (l : Layout) (limit scratchWidth burstWidth : ℕ) : ℕ :=
  limit+3*l.cells+7*l.cells+scratchWidth*l.cells+burstWidth*l.cells

/-- All read-only geometry, compact extent and header addresses lie in the lower input area. -/
structure Layout.InputBounds (l : Layout) (mem : ℕ → ℕ) (limit : ℕ) : Prop where
  /-- The machine frame and the entire 28-word allocation header fit below the ceiling. -/
  frames : l.frame+112 ≤ limit ∧ l.control+28 ≤ limit
  /-- Actual data arrays fit below the ceiling, and do not use the mutable count word of the frame. -/
  arrays : l.banks+2*l.cells ≤ limit ∧ l.offsets+2*l.cables+l.cells ≤ limit ∧
    l.tails+l.cells ≤ limit ∧ l.sorted+2*l.padded ≤ limit
  /-- The physical arrays begin after the machine frame. -/
  afterFrame : l.frame+112 ≤ l.banks ∧ l.frame+112 ≤ l.offsets ∧ l.frame+112 ≤ l.tails ∧ l.frame+112 ≤ l.sorted
  /-- True first and stop markers are within the returned inverse sort. -/
  markers : l.cells ≤ l.stops ∧ l.stops+l.cells ≤ l.padded
  /-- Physical permutation ranks are bounded by the padded descriptor sort. -/
  ranks : ∀ c < l.cells, mem (l.sorted+l.padded+c) < l.padded ∧
    mem (l.sorted+l.padded+(l.stops+c)) < l.padded
  /-- The transmitted canonical inputs and measured report bits fit the same ceiling. -/
  extents : ∀ c < l.cells, l.owner mem c=l.team → mem (l.offsets+2*l.cables+c)+mem (l.tails+c) ≤ limit

/-- The explicit allocation satisfies every address calculation and memory separation
condition of the real native task producer. -/
theorem windows_room (l : Layout) (mem : ℕ → ℕ) (limit sw bw w : ℕ)
    (h : l.InputBounds mem limit) (word : l.windowsEnd limit sw bw < 2^w) :
    (l.windows limit sw bw).Room mem w := by
  let q := l.windows limit sw bw
  have e := h.extents
  obtain ⟨ff,fc⟩ := h.frames
  obtain ⟨ab,ae,at',as'⟩ := h.arrays
  unfold Layout.windowsEnd at word
  refine ⟨by dsimp [Layout.windows]; omega,by dsimp [Layout.windows]; omega,
    by dsimp [Layout.windows]; omega,by dsimp [Layout.windows]; omega,by dsimp [Layout.windows]; omega,
    by dsimp [Layout.windows]; omega,fun c hc own => (e c hc own).trans_lt (by omega),by dsimp [Layout.windows]; omega,
    by dsimp [Layout.windows]; omega,h.markers,h.ranks,by dsimp [Layout.windows]; omega,
    by dsimp [Layout.windows]; omega,?_,by dsimp [Layout.windows]; omega,by dsimp [Layout.windows]; omega⟩
  intro c hc a ha
  change c < l.cells at hc
  change l.inputAt c a at ha
  obtain ⟨lb,le,lt',ls⟩ := h.afterFrame
  have below : a < limit ∧ l.frame+90 < a := by
    rcases ha with h1|h1|h1|h1|h1|h1 <;> subst a <;> have := h.markers <;> omega
  change ¬((limit+3*l.cells ≤ a ∧ a < (limit+3*l.cells)+7*l.cells) ∨
    (∃ v < l.cells, a=limit+3*v) ∨ a=l.frame+90)
  rintro (ht|⟨v,hv,ha⟩|ha) <;> omega

/-- Within the explicit length-only windows the initializer fits, including arbitrary
true supplemental chunks, whenever each live source lies in the input area and its
actual output sizes obey the public stride bounds. -/
theorem windows_arenas (l : Layout) (mem : ℕ → ℕ) (limit sw bw w : ℕ) (tasks : ℕ → TypedBatch.Task)
    (starts : ∀ j < l.before mem l.cells,
      let c := globalCell l mem j
      (tasks j).callRow=limit+3*c ∧ (tasks j).cell.scratchBase=limit+3*l.cells+7*l.cells+sw*c ∧
      (tasks j).cell.burstBase=limit+3*l.cells+7*l.cells+sw*l.cells+bw*c)
    (desc : ∀ j < l.before mem l.cells, (tasks j).cell.descriptorBase+3*(tasks j).cell.chunks.length ≤ limit)
    (ext : ∀ j < l.before mem l.cells, (tasks j).cell.externalBase+(tasks j).cell.external.length ≤ limit)
    (src : ∀ j < l.before mem l.cells, ∀ u ∈ (tasks j).cell.chunks, u.endSource ≤ limit)
    (size : ∀ j < l.before mem l.cells, (tasks j).cell.payload.length ≤ sw ∧
      ((tasks j).cell.burst w).length ≤ bw) :
    (l.windows limit sw bw).Arenas mem w tasks := by
  let q := l.windows limit sw bw
  have before (i : ℕ) : q.before mem i=l.before mem i := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Layout.before,ih]; rfl
  have total : q.before mem q.cells=l.before mem l.cells := before l.cells
  have order (j : ℕ) (hj : j < l.before mem l.cells) : globalCell q mem j=globalCell l mem j := by
    obtain ⟨hc,own,rk⟩ := global_spec l mem hj
    have h := global_at q mem (c := globalCell l mem j) hc own
    rw [before,rk] at h
    exact h
  refine ⟨by dsimp [Layout.windows]; omega,by dsimp [Layout.windows]; omega,le_rfl,?_,?_,?_,?_,fun j hj => size j (total ▸ hj)⟩
  · intro j hj
    change _ = q.call (globalCell q mem j) ∧ _ = q.scratch+q.scratchStride*globalCell q mem j ∧
      _=q.bursts+q.burstStride*globalCell q mem j
    rw [order j (total ▸ hj)]
    exact starts j (total ▸ hj)
  · intro j hj; have d := desc j (total ▸ hj)
    exact ⟨d.trans (by dsimp [Layout.windows]; omega),Or.inl d⟩
  · intro j hj; have d := ext j (total ▸ hj)
    exact ⟨d.trans (by dsimp [Layout.windows]; omega),Or.inl d⟩
  · intro j hj u hu; have d := src j (total ▸ hj) u hu
    exact ⟨d.trans (by dsimp [Layout.windows]; omega),Or.inl d⟩

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACubeArenaPreserve

/-! # Reading the original cube tables after emitting and routing physical rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM Transmission Evaluator

/-- The actual cube allocation places the shared views before the opaque
cell inputs. Both lie above every word of the live scheduler and its sources. -/
theorem Layout.bank_bounds (a : Layout) (frame count w : ℕ) (pins : Pins.Layout)
    (rows : count ≤ a.maxRows) (input : pins.processors*pins.stride ≤ a.pairBase)
    (sub : pins.ibase+pins.count ≤ a.pairBase) (fit : a.stop ≤ 2^w) :
    a.pairBase+a.pairStride*a.header.d^2 ≤ a.cellBank ∧
    a.cellBank+a.cells*a.cellStride ≤ 2^w ∧
    (a.table frame count).readExtent pins ≤ a.pairBase := by
  have table := TableLayout.reserve_extent (frame := frame) (records := a.records)
    (R := a.teams) rows
  refine ⟨?_,fit,?_⟩
  · unfold Layout.cellBank
    rw [Nat.mul_comm]
  · change max ((a.table frame count).ordinals+count)
      (max (pins.processors*pins.stride) (pins.ibase+pins.count)) ≤ a.pairBase
    exact max_le table (max_le input sub)

/-- Both true native row writers preserve every earlier word except the
single frame field where they publish the evolving transmission count. -/
theorem emitted_before_records {w : ℕ} (emit : DataWriter.Layout) (pub : Arg → Word w) (m : Memory w)
    {g : BorderVNP.Cube.SharedRows.Layout} {after : ℕ → ℕ}
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) after)
    (frame : g.frame=(pub 0).val) (records : g.records=emit.output) (x : ℕ)
    (lo : x < emit.output) (field : x ≠ (pub 0).val+13) : after x = readings m x := by
  rw [shared.outside x (frame ▸ field) (Or.inl (by unfold BorderVNP.Cube.SharedRows.Layout.address; omega))]
  exact congrArg Fin.val (show DataWriter.publish emit pub m x = m x by
    rw [DataWriter.publish,Function.update_of_ne field,Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl lo)])

/-- Each actual selected transfer protects all words preceding the public
records, including in the shared-first physical allocation. -/
theorem routeRanges_before_records {w : ℕ} {tab : TableLayout} {pub : Arg → Word w} {mt : Memory w}
    (ordered : tab.Ordered) (ranges : RouteRanges tab pub mt) {x i : ℕ} (hx : x < tab.records)
    (hi : i < tab.count) : (tableRange tab mt i).protectsCell (directoryFrame pub mt 0) x := by
  intro mode hs reg hd
  obtain ⟨lo,fit⟩ := ranges.destinations i hi mode hs reg hd
  obtain ⟨_,rec,ws,off,use⟩ := ordered
  exact ⟨fit,Or.inl (by omega)⟩

/-- Preservation for an arbitrary real return of the four-stage native
program. The scheduler image and the sequence of writes are obtained
from the return itself. -/
theorem route_before_records {w : ℕ} (tab : TableLayout) (row : ℕ → TableRow) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (before : Memory w)
    (al : tab.Allocated w) (ordered : tab.Ordered) (rowFit : tab.RowsFit w row)
    (base : (pub 0).val=tab.frame) (fields : tab.frameFields (readings before))
    (records : tab.recordsMatch row (readings before)) (f : BroadcastFrame)
    (im : f.At (readings pub) (readings before)) (fit : f.Fits w (pub 0).val)
    (teams : f.teams=tab.teams) (cap : ∀ u v, f.header+
      Routing.legLoad al.teamCount (tab.widthMatrix row) u v+
      Routing.legLoad al.teamCount (tab.widthMatrix row) v u ≤ f.capacity)
    (safe : ∀ mt, tab.Image row (readings before) (readings mt) → RouteRanges tab pub mt)
    (z : Returns route pub mac s before) {x : ℕ} (hx : x < tab.records) :
    z.val.2.2 x = before x := by
  obtain ⟨h,hpub,_,rows,count,image,_,final,_⟩ := route_history_of_return tab row pub mac s before
    al ordered rowFit base fields records f im fit teams cap safe z
  have written := safe h.initial image
  rw [← final,h.output]
  apply (tableMemory_protected h.rows h.team h.pub h.initial _ h.count x ?_).trans
    (Fin.ext (image.before_records ordered hx))
  intro i hi
  rw [rows]
  change (tableRange tab h.initial i).protectsCell (directoryFrame h.pub h.initial 0) x
  rw [hpub]
  exact routeRanges_before_records ordered written hx (count ▸ hi)

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPaddingPublished

/-! # Recovering the native padding layout from the literal and computed frame words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA RoutingISA.CubeHeaderInstall VPVNP.BurstRAM Tally

/-- Inputs of the geometry allocation used by the genuine joint extension. -/
structure Bootstrap (w : ℕ) where
  /-- Base of the geometry allocation. -/
  fresh : ℕ
  /-- Encoded profile length. -/
  profile : ℕ
  /-- Number of emitted geometry gates. -/
  gates : ℕ
  /-- Number of gathered geometry outputs. -/
  outputs : ℕ
  /-- Encoding width of a geometry word. -/
  width : ℕ
  /-- Geometry stream offset and length. -/
  off : ℕ
  /-- Length of the geometry stream. -/
  ell : ℕ
  /-- Caller-supplied extension before the geometry and cube scalar overlays. -/
  old : Fin 81 → Word w

variable {w n d blocks b h K s : ℕ}

/-- The actual secondary header allocated by the geometry program. -/
def Bootstrap.stat (B : Bootstrap w) (d n blocks b h s : ℕ) :=
  geometryInputs B.fresh B.profile B.gates B.outputs B.width w d n blocks b h s

/-- The actual literal array decoded by the primary extension routine. -/
def Bootstrap.extension (B : Bootstrap w) (d n blocks b h s : ℕ) :=
  jointFields B.old B.fresh B.profile B.gates B.outputs B.width B.off B.ell d n blocks b h s

/-- Native table and bank layout in terms of the scalar geometry and placed allocations. -/
def Pointers.layout (P : Pointers) (frame team packet : ℕ) (axis : Fin (n+1)) (d blocks b h K s : ℕ) : Layout :=
  ⟨frame,d,d^(n+1),d^axis.val,P.owners,P.widths,P.triples,P.singles,packet,blocks,h*b,
    bankWidth n b h K s,selectorWidth n K h,team⟩

/-- Primary extension slots read by the padding routine. -/
def fixedFields : List ℕ := [56,57,59,61,62,63,77,88,91,93,94]

/-- Concrete readouts of the ordinary boot, joint literal array, decoded declaration and power install.
They may be transported to a later memory by agreement at their displayed addresses. -/
structure Published (P : Pointers) (B : Bootstrap w) (pub : Arg → Word w) (m : Memory w)
    (team : ℕ) (axis : Fin (n+1)) (d blocks b h K s : ℕ) : Prop where
  /-- The team number at primary word zero. -/
  core : readings m (readings pub 0) = team
  /-- The eleven literal words read by the verifier survive to its entry. -/
  extended : ∀ j : Fin 81, 31+j.val ∈ fixedFields → m ((pub 0).val+31+j.val) = B.extension d n blocks b h s j
  /-- The eight designated literal words in the caller's physical arena extension. -/
  literal : ∀ j : Fin 81, ∀ v, P.operand n d b h K s (31+j.val) = some v → (B.old j).val = v
  /-- Actual chosen coordinate in the returned dynamic declaration. -/
  axisWord : readings m ((B.stat d n blocks b h s).header+5) = axis.val
  /-- The two secondary words in the image returned by `prepare_after_geometry`. -/
  secondary : ∃ broadcast old, ∀ j ∈ [7,8],
    let stat := B.stat d n blocks b h s
    readings m (stat.header+j) = (stat.decoder broadcast).finalImage (stat.image n (selectorWidth n K h) old) (stat.header+j)
  /-- The selected power-table word from the complete native powers install. -/
  power : ∃ old, readings m (P.powers+axis.val) = CubePowers.image d P.powers (n+1) old (P.powers+axis.val)

/-- The numeric room supplied by the two genuine startup passes, including both loop bounds. -/
structure Bootstrap.Room (B : Bootstrap w) (P : Pointers) (pub : Arg → Word w) (d n blocks b h K s : ℕ) : Prop where
  /-- Verified secondary header allocation and primary frame extent. -/
  install : (B.stat d n blocks b h s).Fits w n (selectorWidth n K h) (readings pub 0)
  /-- Word for the geometry profile length. -/
  profile : B.profile < 2^w
  /-- Word for the actual block width. -/
  block : h*b < 2^w
  /-- Extent of the powers installation. -/
  powers : P.powers+(n+1) ≤ 2^w
  /-- The runtime pair counter including its last value. -/
  square : d^(n+1)*d^(n+1) < 2^w

/-- Reading the actual prepared frame gives precisely the physical layout, and all
addresses used by the fixed setup are representable. -/
theorem Published.decode {P : Pointers} {B : Bootstrap w} {pub : Arg → Word w} {m : Memory w}
    {team : ℕ} {axis : Fin (n+1)} (words : Published P B pub m team axis d blocks b h K s)
    (room : B.Room P pub d n blocks b h K s) :
    let stat := B.stat d n blocks b h s
    Layout.fromFrame (readings pub 0) (readings m) =
      P.layout (readings pub 0) team stat.packetBase axis d blocks b h K s ∧
    HeaderFits w (readings pub 0) (readings m) := by
  intro stat
  have take (f v : ℕ) (hh : P.operand n d b h K s f = some v) :=
    P.resident_at pub m B.old B.fresh B.profile B.gates B.outputs B.width B.off B.ell d n blocks b h K s
      (fun j eq => words.extended j (by rw [eq]; unfold Pointers.operand at hh; split at hh <;> simp_all [fixedFields]))
      words.literal hh
  have z := take 56 _ rfl
  have wi := take 57 _ rfl
  have po := take 62 _ rfl
  have ow := take 77 _ rfl
  have si := take 88 _ rfl
  have tr := take 91 _ rfl
  have bw := take 93 _ rfl
  have sw := take 94 _ rfl
  have scalar (k v : ℕ) (hk : k ∈ fixedFields)
      (chosen : CubeHeaderInstall.operand stat.header d (n+1) (h*b) blocks B.profile
        (Physical.declarationCap n d blocks b h s) k = some v) (fit : v < 2^w) :
      readings m ((pub 0).val+k) = v :=
    resident_operand_at pub m B.old B.fresh B.profile B.gates B.outputs B.width B.off B.ell d n blocks b h s
      (fun j eq => words.extended j (eq ▸ hk)) chosen fit
  have hd : readings m (readings pub 0+59) = d := by
    apply scalar 59 d (by decide) rfl
    have hs : d*d < 2^w := room.install.square
    by_cases zero : d=0
    · simp [zero]
    · exact (Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero zero)).trans_lt hs
  have head : readings m (readings pub 0+63) = stat.header := by
    apply scalar 63 stat.header (by decide) rfl
    have room' : stat.header+13+2*stat.entries+stat.a < 2^w := room.install.bank
    omega
  have block := scalar 61 (h*b) (by decide) rfl room.block
  obtain ⟨origin,old,store⟩ := words.secondary
  obtain ⟨hb,hp⟩ := secondary_banks stat n (selectorWidth n K h) origin old
  have blocksAt : readings m (stat.header+7) = blocks := (store 7 (by simp)).trans hb
  have packetAt : readings m (stat.header+8) = stat.packetBase := (store 8 (by simp)).trans hp
  obtain ⟨initial,pe⟩ := words.power
  have power : readings m (P.powers+axis.val) = d^axis.val := pe.trans (installed_power initial axis)
  change readings m (readings pub 0+61) = h*b at block
  have zz : readings m (readings pub 0+56) = d^(n+1) := z
  have pw : readings m (readings pub 0+62) = P.powers := po
  refine ⟨?_,?_⟩
  · dsimp only [Layout.fromFrame,Pointers.layout]
    rw [hd,zz,head,words.axisWord,pw,power,show readings m (readings pub 0+77)=P.owners from ow,
      show readings m (readings pub 0+57)=P.widths from wi,show readings m (readings pub 0+91)=P.triples from tr,
      show readings m (readings pub 0+88)=P.singles from si,blocksAt,packetAt,block,
      show readings m (readings pub 0+93)=bankWidth n b h K s from bw,
      show readings m (readings pub 0+94)=selectorWidth n K h from sw,words.core]
  · refine ⟨by have := room.install.primary; omega,?_,?_,by rw [zz]; exact room.square⟩
    · rw [head]; have bound := room.install.bank
      change stat.header+13+2*stat.entries+stat.a < 2^w at bound
      omega
    · rw [pw,head,words.axisWord]; exact (Nat.add_lt_add_left axis.isLt _).trans_le room.powers

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeWord

/-! # One fixed deck word for each selected cube field element

A deck entry encodes one binary count digit for every field element. Exactly one
digit is set. A sufficiently wide physical word is the complete compact packet,
including its terminator, so the same scalar routine used at cells can multiply
one actual selected cube entry in a single word read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeWord

open VPVNP BurstRAM RoutingISA FiniteScalarRounds FiniteScalarLibrary FieldProcessor
open scoped BigOperators Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0133 (frame_length)

variable {F : Type*} [Field F] [Fintype F]

/-- The single count digit of the selected field element. -/
noncomputable def indicator (v : F) : Index F → Fin 1 → Bool := fun i _ => decide (i = Fintype.equivFin F v)

/-- Integer stored in the common fixed cube table. It is independent of the
runtime RAM word width, number of packets, and batch size. -/
noncomputable def encode (v : F) : ℕ := TapeWord.value (CompactFrame.frameBits (stream F (indicator v)))

omit [Field F] in
/-- The fixed deck word uses no more than the framed single row of field IDs. -/
theorem encode_lt (v : F) : encode v < 2^(2*Fintype.card F+1) := by
  simpa only [encode,frame_length,stream_length,one_mul] using TapeWord.value_lt (CompactFrame.frameBits (stream F (indicator v)))

/-- The scalar product represented by the one count digit is the actual field value. -/
theorem indicator_value (v : F) :
    (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (List.ofFn (indicator v i))) = v := by
  rw [Finset.prod_eq_single (Fintype.equivFin F v)]
  · simp [indicator,List.ofFn_succ,FieldPowers.digits]
  · intro j _ ne
    simp [indicator,ne,List.ofFn_succ,FieldPowers.digits]
  · simp

omit [Field F] in
/-- A word fetched from the actual field deck is exactly the complete physical
packed argument expected by the private scalar routine. -/
theorem pack_eq {w : ℕ} (v : F) (word : Word w) (wide : 2*Fintype.card F<w) (read : word.val = encode v) :
    CompactFrame.pack w (stream F (indicator v)) = [word] := by
  let xs := stream F (indicator v)
  have hlen : xs.length=Fintype.card F := by simp only [xs,stream_length,one_mul]
  have hw : 0<w := by omega
  have len : (CompactFrame.pack w xs).length=1 := by
    rw [CompactFrame.length_pack,← CompactFrame.wordCount,CompactFrame.wordCount_terminator hw,hlen,Nat.div_eq_of_lt wide]
  obtain ⟨u,hu⟩ := List.length_eq_one_iff.mp len
  have hb := CompactFrame.inputBits_pack hw xs
  rw [hu] at hb
  have actual : TeamPrivateCall.inputBits [u] = wordBits u := by
    simp [TeamPrivateCall.inputBits,wordBits,LiveHeader.testBit_wordBits]
  rw [actual] at hb
  have vEq := congrArg TapeWord.value hb
  simp only [TapeWord.value_wordBits,TapeWord.value_append,TapeWord.value_zeros,Nat.mul_zero,Nat.add_zero] at vEq
  have eq : u=word := Fin.ext (vEq.trans read.symm)
  change CompactFrame.pack w xs = [word]
  rw [hu,eq]

variable {w m : ℕ} {Q : Type}

/-- At this physical one-word call the only admitted private script is empty.
The true terminal contributes exactly the field scalar, including zero. -/
theorem returned (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth)
    (old : FieldProcessor.Returns Q (Option Bool) F m 8) (v : F) (word : Word w) (event : TeamRAM.Event w)
    (wide : 2*Fintype.card F<w) (read : word.val = encode v) (words : event.old=[word]) (fuel : ℕ)
    (clock : 2*Fintype.card F<fuel) :
    (∀ bs, TeamSiteEvents.macros (combine F lib) fuel 1 [word] bs = if bs.isEmpty then some .plus else none) ∧
    FieldProcessor.returned (combine F lib 1) (returns F lib old 1) fuel event =
      if event.choices.isEmpty then some v else none := by
  have packet := pack_eq v word wide read
  have hw : 0<w := by omega
  have bound : 2*1*Fintype.card F < fuel := by simpa using clock
  constructor
  · intro bs
    rw [← packet]
    exact macro_one F lib (indicator v) hw fuel bound bs
  · rw [scalar_return F lib old (indicator v) hw event fuel (words.trans packet.symm) bound,indicator_value]

end FiniteEvaluator.CubeWord

end BorderVNP
end Computability
end OAI

end
