module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0152
public import OAI.Computability.QuantumFactoring.BitStackListCode
public import OAI.Computability.QuantumFactoring.BitStackSumInjection
public import OAI.Computability.BorderVNP.PlaneProof.S0155
public import OAI.Computability.QuantumFactoring.BitStackFrames
public import OAI.Computability.QuantumFactoring.BitStackComposition
public import OAI.Computability.BorderVNP.PlaneProof.S0154
public import OAI.Computability.BorderVNP.PlaneProof.S0102

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellDirectoryTyped

/-! # Internal typed representation for the fixed private packet translator

A canonical packet is decoded once from its public transport framing. Finite
stack procedures use tagged sums for constructors and self-delimiting pairs
and lists for their variable data. None of these internal tags are additional
public advice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Typed

open ExactQuantumFactoring.BitStackProgram

/-- Encodings of repeated scalar fields and Boolean table entries. -/
abbrev naturals := listCode Nat.bits
/-- Boolean table entry list encoding. -/
abbrev booleans := listCode Procedure.boolCode

/-- Internal triple for a port. -/
def portFields (p : Port) : ℕ × ℕ × ℕ := (p.base,p.copyStride,p.laneStride)

/-- Bit-stack tuple encoding of the physical port. -/
def port (p : Port) := prodCode Nat.bits (prodCode Nat.bits Nat.bits) (portFields p)

/-- Internal tuple for a profile route. -/
def routeFields (r : Route) : ℕ × ℕ × Port × Port := (r.term,r.lanes,r.original,r.compact)

/-- Bit-stack tuple encoding of a compact route. -/
def route (r : Route) := prodCode Nat.bits (prodCode Nat.bits (prodCode port port)) (routeFields r)

/-- Right-associated tagged union of the four private factor payloads. -/
abbrev FactorFields := (List ℕ × List Bool) ⊕ (List ℕ × List Bool) ⊕ (List ℕ × List ℕ) ⊕ (ℕ × Port)

/-- Tags for Boolean, sign, gadget, and unary-position factors, respectively. -/
def factorFields : Factor → FactorFields
  | .truth ws rs => .inl (ws,rs)
  | .sign ws rs => .inr (.inl (ws,rs))
  | .gadget ws rs => .inr (.inr (.inl (ws,rs)))
  | .unary i p => .inr (.inr (.inr (i,p)))

/-- Bit-stack encoding used for a private one-copy factor. -/
def factor (f : Factor) := sumCode (prodCode naturals booleans) (sumCode (prodCode naturals booleans)
  (sumCode (prodCode naturals naturals) (prodCode Nat.bits port))) (factorFields f)

/-- Right-associated tagged union of the four sparse public record payloads. -/
abbrev RecordFields := (ℕ × ℕ × Port) ⊕ (ℕ × ℕ × Port × Port) ⊕ (ℕ × ℕ × ℕ × ℕ) ⊕
  (ℕ × Port × ℕ × List ℕ × List Route)

/-- Tags for zero, equality, site-box, and profile records, respectively. -/
def recordFields : Record → RecordFields
  | .zero c l p => .inl (c,l,p)
  | .equal c l p q => .inr (.inl (c,l,p,q))
  | .box id base c stride => .inr (.inr (.inl (id,base,c,stride)))
  | .profile c p w h rs => .inr (.inr (.inr (c,p,w,h,rs)))

/-- Bit-stack encoding of an individual public sparse record. -/
def record (r : Record) := sumCode (prodCode Nat.bits (prodCode Nat.bits port))
  (sumCode (prodCode Nat.bits (prodCode Nat.bits (prodCode port port)))
    (sumCode (prodCode Nat.bits (prodCode Nat.bits (prodCode Nat.bits Nat.bits)))
      (prodCode Nat.bits (prodCode port (prodCode Nat.bits (prodCode naturals (listCode route))))))) (recordFields r)

/-- Typed encoding of the boxes, records and reported subtotal bit addresses. -/
def directory (D : Directory) := prodCode (listCode (listCode factor))
  (prodCode (listCode record) (listCode naturals)) (D.boxes,D.records,D.reportedCounts)

/-- Internal typed input for the physical private validator compiler. -/
def input : ℕ × Directory → List Bool := prodCode Nat.bits directory

end CellSparse.Packet.Typed

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellCQFCost

/-! # Input-specific execution time of private Boolean-stack subroutines

The polynomial bundled with a procedure bounds every input of the specified length.
For the cell compiler, composition is charged at the actual intermediate words and only
the selected branch is executed. These bounds refer to runs of the installed program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B : Type} {ea : A → List Bool} {eb : B → List Bool} {f g : A → B}

/-- A clean execution of a procedure on one particular encoded input. -/
abbrev Ticks (p : Procedure ea eb f) (a : A) (t : ℕ) : Prop :=
  Runs p.program (singletonStore p.input (ea a)) (singletonStore p.output (eb (f a))) t

private theorem exists_ticks (p : Procedure ea eb f) (a : A) : ∃ t, Ticks p a t := by
  obtain ⟨t,_,ht⟩ := p.runs a
  exact ⟨t,ht⟩

/-- Actual number of finite-program transitions on this specific input. -/
noncomputable def cost (p : Procedure ea eb f) (a : A) : ℕ := by
  classical
  exact Nat.find (exists_ticks p a)

/-- The input-specific clock always comes with a clean operational derivation. -/
theorem ticks_cost (p : Procedure ea eb f) (a : A) : Ticks p a (cost p a) := by
  classical
  exact Nat.find_spec (exists_ticks p a)

/-- Any derived operational run is an upper bound for the input-specific clock. -/
theorem cost_le_of_ticks (p : Procedure ea eb f) {a : A} {t : ℕ} (h : Ticks p a t) : cost p a ≤ t := by
  classical
  exact Nat.find_min' (exists_ticks p a) h

/-- The declared worst-case polynomial remains available for genuinely small primitive inputs. -/
theorem cost_le_bound (p : Procedure ea eb f) (a : A) : cost p a ≤ p.bound.eval (ea a).length := by
  obtain ⟨t,ht,run⟩ := p.runs a
  exact (cost_le_of_ticks p run).trans ht

/-- Reuse the identical finite program on a single specified argument. The polynomial
certificate is the constant true time of this input. This permits reusing checked wrapper
bounds locally while charging the actual length of every intermediate word. -/
noncomputable def atInput (p : Procedure ea eb f) (a : A) :
    Procedure (fun _ : Unit => ea a) (fun _ : Unit => eb (f a)) (id : Unit → Unit) where
  K := p.K
  finiteK := p.finiteK
  decideK := p.decideK
  input := p.input
  output := p.output
  program := p.program
  bound := Polynomial.C (cost p a)
  runs _ := ⟨cost p a, by simp, ticks_cost p a⟩

/-- Rewriting the denotation leaves the installed procedure and exact clock untouched. -/
@[simp] theorem cost_congrFun (p : Procedure ea eb f) (h : ∀ a, f a = g a) (a : A) :
    cost (p.congrFun h) a = cost p a := by
  apply le_antisymm
  · apply cost_le_of_ticks
    change Runs p.program _ (singletonStore p.output (eb (g a))) _
    rw [← h a]
    exact ticks_cost p a
  · apply cost_le_of_ticks
    have ht := ticks_cost (p.congrFun h) a
    change Runs p.program _ (singletonStore p.output (eb (g a))) _ at ht
    rwa [← h a] at ht

/-- The actual word produced by the first procedure is what the composition copies.
All other transition counts add. -/
theorem cost_comp {C : Type} {ec : C → List Bool} {g : B → C} (q : Procedure eb ec g)
    (p : Procedure ea eb f) (a : A) :
    cost (q.comp p) a ≤ cost q (f a) + (4*(eb (f a)).length+2) + cost p a := by
  have hp := (ticks_cost p a).relabel (joinLeft p.K q.K) (fun _ => [])
  have hq := (ticks_cost q (f a)).relabel (joinRight p.K q.K) (fun _ => [])
  simp only [overlay_singleton] at hp hq
  have move := moveWord_runs (K := p.K ⊕ (q.K ⊕ Unit)) (Sum.inl p.output) (Sum.inr (Sum.inl q.input))
    (Sum.inr (Sum.inr ())) (by simp) (by simp) (by simp) (eb (f a))
  exact cost_le_of_ticks (q.comp p) (Runs.seq hp (Runs.seq move hq))

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  Ticks
  cost
  ticks_cost
  cost_le_of_ticks
  cost_le_bound
  atInput
  cost_congrFun
  cost_comp)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicPopulationRows

/-! # Counting a batch of moved rows with one-hot relative-bin tags

The geometric move classifier emits a product tile and one flag per relative
bin. Each occupied row's flags select its binary bin ordinal once. The
following population circuit reuses the existing moved-row frame and its
unchanged active and width fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit ParseBatchCounts ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped BigOperators

variable {U σ : Type*} {B : Type} [Fintype U] [Fintype B] [Fintype σ] {q l r w D : ℕ}
    (flag : U → B → σ) (code : B ↪ Fin (2^r))

private noncomputable def digit (u : U) (j : Fin r) : Expr σ :=
  Expr.disjoin (Finset.univ.toList.map fun b =>
    if (numberWords r).symm (code b) j then .input (flag u b) else .const false)

omit [Fintype U] [Fintype σ] in
private theorem digit_size (u : U) (j : Fin r) : (digit flag code u j).size ≤ 2*Fintype.card B+1 := by
  apply (Expr.size_disjoin_le _ 1 ?_).trans
  · simp [Nat.mul_comm]
  · intro e he
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp he
    split <;> rfl

omit [Fintype U] [Fintype σ] in
private theorem digit_eval (x : σ → Bool) (u : U) (b : B)
    (h : ∀ c, x (flag u c) = true ↔ c = b) (j : Fin r) :
    (digit flag code u j).eval x = (numberWords r).symm (code b) j := by
  have single (c : B) :
      ((if (numberWords r).symm (code c) j then Expr.input (flag u c) else .const false).eval x = true) ↔
        (numberWords r).symm (code c) j = true ∧ c = b := by
    cases (numberWords r).symm (code c) j <;> simp [Expr.eval,h]
  apply Bool.eq_iff_iff.mpr
  simp [digit,Expr.eval_disjoin_true,single]

/-- Encode one-hot relative-bin tags independently for each named public row. -/
noncomputable def ordinals : Frame σ (U × Fin r) :=
  (Frame.initial id).step fun uj => digit flag code uj.1 uj.2

/-- The binary representation of a valid tag is the chosen numerical bin code. -/
theorem ordinals_eval (x : σ → Bool) (u : U) (b : B)
    (h : ∀ c, x (flag u c) = true ↔ c = b) (j : Fin r) :
    (ordinals flag code).eval x (u,j) = (numberWords r).symm (code b) j := by
  have hid : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
  rw [ordinals, Frame.step_eval, hid]
  exact digit_eval flag code x u b h j

/-- Binary tag computation is linear in row count, with a fixed finite-bin factor. -/
theorem ordinals_size : (ordinals flag code).size ≤ Fintype.card U*r*(2*Fintype.card B+1) := by
  simpa only [ordinals,Frame.initial_size,zero_add,Fintype.card_prod,Fintype.card_fin] using
    Frame.step_size_le (Frame.initial (id : σ → σ))
      (fun uj : U × Fin r => digit flag code uj.1 uj.2) _ (fun uj => digit_size flag code uj.1 uj.2)

variable (active : U → σ) (tile : U → ProductSlots q l → σ) (width : U → Fin w → σ)

private def codedPins : Pins U (σ ⊕ (U × Fin r)) (r+keyWidth q l) w :=
  tilePins (Sum.inl ∘ active) (fun u => Sum.inl ∘ tile u) (fun u j => .inr (u,j))
    (fun u => Sum.inl ∘ width u)

/-- Complete histogram from the moved tile and one-hot relative classifier. -/
noncomputable def fromRows : Frame σ (((Fin q → Deck l) × B) × Fin w) :=
  (frame (codedPins (r := r) active tile width) (tileBinCode q l code)).subst
    (ordinals flag code).withInput

/-- Work is linear in public rows and legal tile-bin pairs times a polynomial
in sort depth and binary widths. The tag lookup never scans the tiles. -/
theorem fromRows_size :
    let n := Fintype.card U + Fintype.card (Fin q → Deck l)*Fintype.card B
    (fromRows flag code active tile width).size ≤ Fintype.card U*r*(2*Fintype.card B+1) +
      2*(n+1)*laneCost (Nat.clog 2 n) (r+keyWidth q l) w := by
  intro n
  rw [fromRows,Frame.subst_size,Frame.withInput_size]
  exact Nat.add_le_add (ordinals_size flag code) (tileFrame_size _ _ _ _ _)

variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    (bin : N.Edge → Option ((Fin q → Deck l) × B)) (slot : N.Edge ↪ U)

/-- The one-hot batch computes the population used by every direction pool. It
requires no tag, geometric or width field to be meaningful on inactive rows. -/
theorem fromRows_count (x : σ → Bool)
    (enabled : ∀ e, x (active (slot e)) = (bin e).isSome)
    (empty : ∀ u, u ∉ Set.range slot → x (active u) = false)
    (tileWord : ∀ e a, bin e = some a → x ∘ tile (slot e) = productWires l a.1)
    (tag : ∀ e a, bin e = some a → ∀ c, x (flag (slot e) c) = true ↔ c = a.2)
    (widthWord : ∀ e a, bin e = some a → value (x ∘ width (slot e)) = N.width e)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : (Fin q → Deck l) × B) :
    value (fun j => (fromRows flag code active tile width).eval x (a,j)) = SeedIntervals.count N bin a := by
  simp only [fromRows,Frame.subst_eval]
  refine tileFrame_count N bin slot (Sum.inl ∘ active) (fun u => Sum.inl ∘ tile u)
    (fun u j => Sum.inr (u,j)) (fun u => Sum.inl ∘ width u) code
    ((ordinals flag code).withInput.eval x) ?_ ?_ ?_ ?_ ?_ fits a
  · simpa only [Function.comp_apply,Frame.withInput_eval_inl] using enabled
  · simpa only [Function.comp_apply,Frame.withInput_eval_inl] using empty
  · simpa only [Function.comp_def,Frame.withInput_eval_inl] using tileWord
  · intro e b hb
    funext j
    rw [Function.comp_apply, Frame.withInput_eval_inr, ordinals_eval flag code x (slot e) b.2 (tag e b hb)]
  · simpa only [Function.comp_def,Frame.withInput_eval_inl] using widthWord

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicEndpointDense

/-!
# Reading the sparse endpoint table in the densely numbered physical layout

Each physical cable queries the stable number of its original edge. Its dense
rank governs allocator order while the lookup table keeps the sparse public rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints

open Crossing Packing.Names ParseBatchSort

variable {D S E k w : ℕ} {P B : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (site : N.Site ↪ Fin S) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)

/-- Public sparse ID of each cable in the dense physical presentation. -/
noncomputable def densePublicRows : (denseLayout N rows).Edge ↪ Fin E :=
  (denseSlot N rows).symm.toEmbedding.trans rows

/-- Going through the dense layout preserves the original sparse query number. -/
theorem densePublicRows_slot (e : N.Edge) : densePublicRows N rows (denseSlot N rows e) = rows e :=
  congrArg rows ((denseSlot N rows).symm_apply_apply e)

/-- The occupied sparse public rows are exactly the same set after the dense relabeling. -/
theorem densePublicRows_range : Set.range (densePublicRows N rows) = Set.range rows := by
  ext i
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨(denseSlot N rows).symm v,rfl⟩
  · rintro ⟨v,rfl⟩
    exact ⟨denseSlot N rows v,densePublicRows_slot N rows v⟩

/-- The same physical input bits represent the dense layout with sparse queries, including
the inactive loops reserved at the same sites. This is the presentation used with
`Packing.Names.localRecords_denseLayout`. -/
theorem represents_denseLayout {x : Inputs B S E k w → Bool} (h : Represents N site rows dummy x) :
    Represents (denseLayout N rows) site (densePublicRows N rows) dummy x := by
  apply represents_of_rows
  · intro v
    obtain ⟨e,rfl⟩ := (denseSlot N rows).surjective v
    rw [densePublicRows_slot]
    have src : (denseLayout N rows).src (denseSlot N rows e) = N.src e := src_slot N _ _ e
    have dst : (denseLayout N rows).dst (denseSlot N rows e) = N.dst e := dst_slot N _ _ e
    have width : (denseLayout N rows).width (denseSlot N rows e) = N.width e := width_slot N _ _ e
    rw [src,dst,width]
    constructor
    · intro side
      cases side
      · exact (h.addresses (rows e) false).trans (congrArg (fun s => (site s).val) (dst_slot N rows dummy e))
      · exact (h.addresses (rows e) true).trans (congrArg (fun s => (site s).val) (src_slot N rows dummy e))
    · exact (h.widths (rows e)).trans (width_slot N rows dummy e)
  · intro i hi
    rw [densePublicRows_range] at hi
    have hole := unused_row N rows dummy i hi
    constructor
    · intro side
      cases side
      · exact (h.addresses i false).trans (congrArg (fun s => (site s).val) hole.2.1)
      · exact (h.addresses i true).trans (congrArg (fun s => (site s).val) hole.1)
    · exact (h.widths i).trans hole.2.2

end Shortening.PublicEndpoints

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankHeaderCapacity

/-! # Word magnitudes in a bounded seed-site bank

The per-tile estimate bounds every computed paid-box operand and every
origin/terminal header. Even when there are zero selector lanes, a matched
copy count fits because its seed also has a terminal with positive original
width. This uses the cap common to all physical tiles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing Crossing.Profile.Cell Shortening Shortening.CombiningStep Shortening.SeedIntervals
  Shortening.StaticRows BankCircuit Finset
open scoped Classical

private theorem slice_le {R : Type*} [Fintype R] (L : BankLayout R) (r : R) (c : SliceColumn) :
    sliceRead L r c ≤ Fintype.card R * L.stride := by
  let d := L.stride
  let rank := (Fintype.equivFin R r).val
  have hr : rank + 1 ≤ Fintype.card R := (Fintype.equivFin R r).isLt
  have hroom := Nat.mul_le_mul_right d hr
  rw [Nat.add_mul,Nat.one_mul] at hroom
  have hbits : active L r ≤ d :=
    single_le_sum (f := fun u => L.copies u * L.lanes u) (fun _ _ => Nat.zero_le _) (mem_univ r)
  cases c with
  | base => change rank*d+0 ≤ Fintype.card R*d; omega
  | padBase => change rank*d+active L r ≤ Fintype.card R*d; omega
  | padWidth => change d-active L r ≤ Fintype.card R*d; omega

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- The same uniform physical capacity bounds all numerical headers, including
both kinds of profile bank and all paid-site bases and multiplicities. -/
theorem header_le_of_tile_cap {T : Type*} (hm : 0 < m)
    (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : ∀ t, localRecords (output e p bin perm positive first q).layout true
      (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
      (fun v => tile v = t) ≤ M)
    (a : A) :
    let j := blocks p.layout bin perm m a
    let h := (q a).val
    (∀ i : Header D e.count, headerWord m (fun k => k.elim j h) i ≤ bound e * M) ∧
      ∀ (i : Fin e.count) (v : (e.net i).Site) (k : PaidBox.Operand (PaidBox.arity e i v)),
        PaidBox.header (PaidBox.widths (e.net i) v) (h i) k ≤ bound e * M := by
  let j := blocks p.layout bin perm m a
  let h := (q a).val
  let B := bound e * M
  have hsite (v : TemplateSite e) : sparse e v + volume e j h v ≤ B :=
    site_le e p bin perm positive first q tile prior payload M cap a v
  have hvol (v : TemplateSite e) : volume e j h v ≤ B := (Nat.le_add_left _ _).trans (hsite v)
  have hsum : ∑ i, h i = j := profileCounts_total e _ q a
  have hterm := hvol (.inr (.inl first))
  change Fintype.card (Unit ⊕ Unit ⊕ Fin e.count) * (terminalLayout j m h).stride ≤ B at hterm
  have hj : j ≤ B := by
    apply le_trans _ hterm
    rw [terminalStride _ _ _ hsum]
    have ha : 0 < Fintype.card (Unit ⊕ Unit ⊕ Fin e.count) := Fintype.card_pos
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_left _ ha)
  refine ⟨?_, ?_⟩
  · intro i
    rcases i with (_ | i) | ⟨(u | r),c⟩
    · exact hj
    · exact ((single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hsum).trans hj
    · rw [origin_word]
      exact (slice_le _ _ _).trans (hvol (.inl ()))
    · rw [terminal_word _ _ _ hsum]
      exact (slice_le _ _ _).trans hterm
  · intro i v k
    have h₁ := hsite (.inr (.inr ⟨i,v⟩))
    let d := PaidBox.arity e i v
    let b := Fintype.card (PaidBox.Bundle (e.net i) v)
    change d+1+b + h i * (1+2*d) ≤ B at h₁
    apply (PaidBox.header_le _ _ k).trans
    change h i + h i*d + d ≤ B
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (h i) 2] at h₁
    omega

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end
