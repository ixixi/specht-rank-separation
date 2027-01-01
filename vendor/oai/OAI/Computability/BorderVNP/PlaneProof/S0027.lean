module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0015
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.GroupWithZero.WithZero
public import OAI.Computability.BorderVNP.PlaneProof.S0003
public import OAI.Computability.BorderVNP.PlaneProof.S0016
public import Mathlib.Data.Fin.Embedding
public import OAI.Computability.BorderVNP.PlaneProof.S0004
public import Mathlib.GroupTheory.Index
public import OAI.Computability.BorderVNP.PlaneProof.S0017
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCellEntries

/-!
# Counting private factors without evaluating boundary parameters

The cell macro rejects a failed Boolean check. A passing assignment records
an exponent for each parameter and a multiplicity for each gadget position.
A zero-valued gadget position is still recorded. Its value is used only
when the aggregate residue matrix entry is read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing MvPolynomial
open scoped BigOperators Classical

/-- A rejected local assignment or two additive counter vectors. Multiplication
combines independently computed records and propagates failure. -/
abbrev Entry (Param Gadget : Type*) :=
  WithZero (Multiplicative ((Param →₀ ℕ) × (Gadget →₀ ℕ)))

variable {Param Gadget E : Type*} [CommSemiring E]

/-- Encode one passing local tally. -/
def passed (μ : Param →₀ ℕ) (δ : Gadget →₀ ℕ) : Entry Param Gadget :=
  (Multiplicative.ofAdd (μ, δ) : Multiplicative ((Param →₀ ℕ) × (Gadget →₀ ℕ)))

/-- Each used gadget position contributes one to its own counter, even if
the entry at that position is zero in the chosen field. -/
noncomputable def gadget (g : Gadget) : Entry Param Gadget := passed 0 (Finsupp.single g 1)

/-- Entry of the unary polynomial table on its supplied input bit. -/
noncomputable def unary (p : Param) (j : ℕ) (b : Bool) : Entry Param Gadget :=
  if b then passed (Finsupp.single p (2 ^ j)) 0 else 1

/-- Multiply entries after reconstructing the gadget coefficient. No
parameter need have a value in the field at the boundary. -/
noncomputable def interpret (value : Gadget → E) : Entry Param Gadget →*₀ MvPolynomial Param E :=
  WithZero.lift' {
    toFun := fun z => monomial z.toAdd.1 (z.toAdd.2.prod (fun g n => value g ^ n))
    map_one' := by change monomial 0 _ = _; simp
    map_mul' := by
      intro a b
      change monomial (a.toAdd.1 + b.toAdd.1)
        ((a.toAdd.2 + b.toAdd.2).prod (fun g n => value g ^ n)) = _
      rw [monomial_mul_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
        (fun _ _ _ => pow_add ..)] }

/-- Reading a passing tag recovers exactly the reconstructed formal monomial. -/
theorem interpret_passed (value : Gadget → E) (μ : Param →₀ ℕ) (δ : Gadget →₀ ℕ) :
    interpret value (passed μ δ) = monomial μ (δ.prod fun g n => value g ^ n) := rfl

/-- The tagged version of an original gadget table position. -/
theorem interpret_gadget (value : Gadget → E) (g : Gadget) :
    interpret (Param := Param) value (gadget g) = C (value g) := by
  rw [gadget, interpret_passed]
  simp

/-- The tagged version of an original polynomial unary table. -/
theorem interpret_unary (value : Gadget → E) (p : Param) (j : ℕ) (b : Bool) :
    interpret value (unary p j b) = if b then X p ^ (2 ^ j) else 1 := by
  cases b <;> simp [unary, interpret_passed, X_pow_eq_monomial]

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)

/-- Read and multiply all local tagged factors at their actual incidences. -/
noncomputable def assignmentEntry (tags : N.Tables (Entry Param Gadget))
    (inside : N.Assignment) (outside : Ports bits) : Entry Param Gadget :=
  ∏ v, N.read tags inside outside v

/-- The ordinary parameter-ring contraction is the sum of the interpreted
counter records of its complete bit assignments. -/
theorem value_eq_tag_sum (tags : N.Tables (Entry Param Gadget))
    (value : Gadget → E) (outside : Ports bits) :
    N.value (fun v a x => interpret value (tags v a x)) outside =
      ∑ z, interpret value (assignmentEntry N tags z outside) := by
  simp [Network.value, assignmentEntry, Network.read]

/-- Select the passing assignments by their Boolean tests. Rejected
assignments contribute zero, while a recorded scalar that evaluates to
zero still has a passing assignment with its full multiplicities. -/
theorem value_eq_passing_sum (tags : N.Tables (Entry Param Gadget))
    (value : Gadget → E) (outside : Ports bits) :
    N.value (fun v a x => interpret value (tags v a x)) outside =
      ∑ z ∈ Finset.univ.filter (fun z => assignmentEntry N tags z outside ≠ 0),
        interpret value (assignmentEntry N tags z outside) := by
  rw [value_eq_tag_sum]
  apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro z _ hz
  have hzero : assignmentEntry N tags z outside = 0 := by simpa using hz
  rw [hzero, map_zero]

variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]

/-- The tagged product read by one cell, with local wire variables supplied
once via the split of its private and public edge names. -/
noncomputable def cellEntry (cell : N.Site → Cell) (tags : N.Tables (Entry Param Gadget))
    (exterior : N.CrossingAssignment cell) (interior : ∀ c, N.InsideAssignment cell c)
    (x : Ports bits) (c : Cell) : Entry Param Gadget :=
  ∏ v : {v : N.Site // cell v = c},
    N.read tags ((N.cellAssignmentEquiv cell).symm (exterior, interior)) x v.val

/-- Multiplying the per-cell counter records recovers the complete assignment
record. No bit on an edge internal to one cell is counted in another. -/
theorem prod_cellEntry (cell : N.Site → Cell) (tags : N.Tables (Entry Param Gadget))
    (exterior : N.CrossingAssignment cell) (interior : ∀ c, N.InsideAssignment cell c)
    (x : Ports bits) :
    (∏ c, cellEntry N cell tags exterior interior x c) =
      assignmentEntry N tags ((N.cellAssignmentEquiv cell).symm (exterior, interior)) x := by
  exact Fintype.prod_fiberwise cell _

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingProfileValue

/-!
# Local tables and contraction of the physical histogram network

The origin checks the common selector. A terminal reads only its own
selector, its external bundle and its zero-length feeders. Inside a term
bank each site evaluates copies of its original local table on its
incident cable blocks. No internal site reads the selector.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A D j : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable {K : Type*}

/-- The center rejects unequal spokes, unused codes and the wrong histogram. -/
def originTest (first : P) (p : Fin A → ℕ) (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
    Prop := ∃ w, readSpokes first s = some w ∧ histogram w = p

/-- A terminal checks its own feeders in the order prescribed by its
selector. The external block for each copy is supplied on exactly one feeder. -/
def terminalTest {b : ℕ} (p : Fin A → ℕ) (s : Fin j → Fin (Nat.clog 2 A) → Fin 2)
    (f : ∀ a, Fin (p a) → Fin b → Bool) (x : Fin (j * b) → Bool) : Prop :=
  ∃ (w : Fin j → Fin A) (hp : histogram w = p),
    decode s = some w ∧ ∀ a i, f a i = blocks x (slots w a hp i)

variable (N : Fin A → Network D P bits)
variable (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)

section Tables

variable [CommMonoidWithZero K]

/-- Local tables of the profile layout. The incidence constraints in
`Network.Tables` enforce the locality of every lookup. -/
noncomputable def tables (j : ℕ) (p : Fin A → ℕ) (first : P) (T : ∀ a, (N a).Tables K) :
    (network N place hball j p).Tables K := by
  classical
  intro site y x
  rcases site with ⟨⟩ | u | ⟨a,v⟩
  · exact if originTest first p (fun u => spokeBlocks (y ⟨.inl u, Or.inl rfl⟩)) then 1 else 0
  · exact if terminalTest p (spokeBlocks (y ⟨.inl u, Or.inr rfl⟩))
      (fun a i => blocks (y ⟨.inr (.inl (a, u)), Or.inl rfl⟩) i) (x ⟨u, rfl⟩) then 1 else 0
  · exact ∏ i : Fin (p a), T a v
      (fun e => blocks (y ⟨.inr (.inr ⟨a, e.val⟩), e.property.imp
        (congrArg (fun z => Sum.inr (Sum.inr (Sigma.mk a z))))
        (congrArg (fun z => Sum.inr (Sum.inr (Sigma.mk a z))))⟩) i)
      (fun u => blocks (y ⟨.inr (.inl (a, u.val)),
        Or.inr (congrArg (fun z => Sum.inr (Sum.inr (Sigma.mk a z))) u.property)⟩) i)

/-- A multiplicative map preserving zero sends every local profile entry to the profile
entry of the mapped tables. The selectors and their zero-one guards agree on both sides. -/
theorem map_tables {L : Type*} [CommMonoidWithZero L] (j : ℕ) (p : Fin A → ℕ)
    (first : P) (T : ∀ a, (N a).Tables K) (f : K →*₀ L)
    (site : (network N place hball j p).Site) (y x) :
    f (tables N place hball j p first T site y x) =
      tables N place hball j p first (fun a v z e => f (T a v z e)) site y x := by
  classical
  rcases site with ⟨⟩ | u | ⟨a, v⟩ <;> dsimp only [tables]
  · split <;> simp_all
  · split <;> simp_all
  · exact map_prod f _ _

end Tables

variable [CommSemiring K]
variable (p : Fin A → ℕ) (first : P) (T : ∀ a, (N a).Tables K)
variable (x : Ports (fun u => j * bits u))

private noncomputable def weight (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2)
    (f : ∀ a, Fin (p a) → Ports bits) (z : ∀ a, Fin (p a) → (N a).Assignment) : K := by
  classical
  exact (if originTest first p s then 1 else 0) *
    ((∏ u, if terminalTest p (s u) (fun a i => f a i u) (x u) then 1 else 0) *
      ∏ a, ∏ i, ∏ v, (N a).read (T a) (z a i) (f a i) v)

private theorem localProduct (y : (network N place hball j p).Assignment) :
    (∏ site, (network N place hball j p).read (tables N place hball j p first T) y x site) =
      let u := assignmentEquiv N place hball j p y
      weight N p first T x u.1 u.2.1 u.2.2 := by
  classical
  let R := network N place hball j p
  let V := fun site : Unit ⊕ P ⊕ (Σ a, (N a).Site) => R.read (tables N place hball j p first T) y x site
  change ∏ site : Unit ⊕ P ⊕ (Σ a, (N a).Site), V site = _
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_sigma]
  dsimp only [weight]
  congr 2
  apply Finset.prod_congr rfl
  intro a _
  rw [← Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (v : (N a).Site) (i : Fin (p a)) =>
    (N a).read (T a) ((assignmentEquiv N place hball j p y).2.2 a i)
      ((assignmentEquiv N place hball j p y).2.1 a i) v)]
  rfl

omit [Fintype P] in
private theorem routed_iff (w : Fin j → Fin A) (hw : histogram w = p)
    (f : ∀ a, Fin (p a) → Ports bits) :
    (∀ u, terminalTest p ((broadcast (P := P) w) u) (fun a i => f a i u) (x u)) ↔
      f = fun a i => externalBlock x (slots w a hw i) := by
  constructor
  · intro h
    funext a i u
    obtain ⟨w', hwp, hc, hf⟩ := h u
    have hd := (decode_eq_some_iff ((broadcast (P := P) w) u) w).2 rfl
    have e := Option.some.inj (hc.symm.trans hd)
    subst w'
    exact hf a i
  · rintro rfl u
    exact ⟨w, hw, (decode_eq_some_iff _ _).2 rfl, fun _ _ => rfl⟩

open scoped Classical in
private theorem sum_feeders (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
    (∑ f : ∀ a, Fin (p a) → Ports bits, ∑ z : ∀ a, Fin (p a) → (N a).Assignment,
      weight N p first T x s f z) =
      (readSpokes first s).elim 0
        (bankContraction p (externalBlock x) (fun a input z => ∏ v, (N a).read (T a) z input v)) := by
  classical
  cases hs : readSpokes first s with
  | none =>
    have hn : ¬ originTest first p s := by rintro ⟨w, h, _⟩; simp [hs] at h
    simp [weight, hn]
  | some w =>
    by_cases hw : histogram w = p
    · have ho : originTest first p s := ⟨w, hs, hw⟩
      have hb : s = broadcast w := (readSpokes_eq_some_iff first _ _).1 hs
      subst s
      simp only [weight, ho, ite_true, one_mul, Fintype.prod_ite_zero, Finset.prod_const_one,
        routed_iff p x w hw, Option.elim_some, bankContraction, hw, dite_true]
      simp [ite_mul, Finset.sum_ite_irrel]
    · have hn : ¬ originTest first p s := by
        rintro ⟨w', hd, hwp⟩
        exact hw ((Option.some.inj (hs.symm.trans hd)) ▸ hwp)
      simp [weight, hn, bankContraction, hw]

/-- The physical histogram network computes the sum of the tensor products
of the original network values, over exactly the words of the specified
profile. Both the selector and internal bank assignments are summed in
`Network.value`. -/
theorem network_value :
    (network N place hball j p).value (tables N place hball j p first T) x =
      ∑ w : Fin j → Fin A with histogram w = p, ∏ i, (N (w i)).value (T (w i)) (externalBlock x i) := by
  classical
  unfold Network.value
  calc
    _ = ∑ y, weight N p first T x y.1 y.2.1 y.2.2 :=
      Fintype.sum_equiv (assignmentEquiv N place hball j p) _ _ (localProduct N place hball p first T x)
    _ = ∑ s, (readSpokes first s).elim 0
        (bankContraction p (externalBlock x) (fun a input z => ∏ v, (N a).read (T a) z input v)) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.sum_prod_type]
      exact sum_feeders N p first T x s
    _ = _ := profileContraction first p (externalBlock x) _

end Crossing.Profile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingShortening

/-!
# Turning a border identity into an exact network identity

The interpolation terms in Lemma 3.3 are disjoint unions of genuine networks.
A scalar is inserted at one local tensor. All external terminals retain their
positions, and the strict length comparison includes the cost of broadcasting
one copy of the integral selector to each terminal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter
open scoped BigOperators Classical
variable {D : ℕ} {P : Type} [Fintype P] [Nonempty P] {bits : P → ℕ} {K : Type*} [Field K]

/-- An exact sum of placed networks on the separate slots of a power of a tensor. -/
structure PowerNetworks (f : Ports bits → K) (place : P → EuclideanSpace ℝ (Fin D))
    (t : ℕ) where
  /-- Number of exact summands. -/
  count : ℕ
  /-- Topology, placement and widths of each summand. -/
  net : Fin count → Network D (Fin t × P) (fun ip => bits ip.2)
  /-- Field-valued local tables, including the interpolation scalars. -/
  table : ∀ a, (net a).Tables K
  placed : ∀ a, (net a).PlacedAt (fun ip => place ip.2)
  exact_sum : ∀ x : Ports (fun ip : Fin t × P => bits ip.2),
    (∏ i, f (fun p => x (i,p))) = ∑ a, (net a).value (table a) x

/-- The tensor-power expansion for fixed placed shapes can be implemented by
actual local networks. Every summand uses at most `t * w` wire length. -/
theorem network_power_interpolation {α : Type*} {L t : ℕ} (ht : 0 < t)
    (N : Fin L → Network D P bits) (T : ∀ _ : α, ∀ i, (N i).Tables K)
    {f : Ports bits → K} {place : P → EuclideanSpace ℝ (Fin D)} {w : ℝ}
    (hf : f ∈ imageClosure (Set.range fun z => ∑ i, (N i).value (T z i)))
    (hp : ∀ i, (N i).PlacedAt place) (hw : ∀ i, (N i).cost ≤ w) :
    ∃ e : PowerNetworks f place t, e.count ≤ (t+1) ^ Fintype.card (Ports bits) * L ^ t ∧
      ∀ a, (e.net a).cost ≤ t * w := by
  classical
  let term (z : α) (i : Fin L) := (N i).value (T z i)
  obtain ⟨b, hb, par, c, he⟩ := interpolate_network_sums term hf t
  let W := Fin b × (Fin t → Fin L)
  let idx := (Fintype.equivFin W).symm
  let net (a : W) := Network.parallel (fun j : Fin t => N (a.2 j))
  let T' (a : W) := Network.parallelTables (fun j : Fin t => N (a.2 j))
    (fun j => T (par a.1) (a.2 j))
  let first (a : W) : (net a).Site :=
    (net a).attach (⟨0, ht⟩, Classical.choice ‹Nonempty P›)
  let table (a : W) := (net a).scaleTable (first a) (c a.1) (T' a)
  have hterm (a : W) (x : Ports (fun ip : Fin t × P => bits ip.2)) :
      (net a).value (table a) x = c a.1 * ∏ j, term (par a.1) (a.2 j) (fun p => x (j,p)) := by
    rw [Network.value_scaleTable, Network.parallel_value]
  let e : PowerNetworks f place t := {
    count := Fintype.card W
    net := net ∘ idx
    table := fun a => table (idx a)
    placed := fun a => Network.parallel_placedAt _ (fun j => hp ((idx a).2 j))
    exact_sum := fun x => by
      change _ = ∑ a, (net (idx a)).value (table (idx a)) x
      rw [idx.sum_comp (fun a => (net a).value (table a) x)]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      exact he (fun j p => x (j,p)) }
  refine ⟨e, ?_, ?_⟩
  · change Fintype.card W ≤ _
    simp only [W, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    exact Nat.mul_le_mul_right _ (hb.trans (powersCount_le_polynomial _ _ Fintype.card_pos))
  · intro a
    change (Network.parallel _).cost ≤ _
    rw [Network.parallel_cost]
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t)))
      (fun j _ => hw ((idx a).2 j))

/-- If the per-copy budget (3.1) is strict, one positive power of the limiting
tensor has an exact sum whose genuine networks and rounded selector cost fit
strictly below the `2 * D * t * m` direct-wire length. -/
theorem network_power_strict_saving {α : Type*} {m L : ℕ} (hL : 0 < L)
    (N : Fin L → Network D P bits) (T : ∀ _ : α, ∀ i, (N i).Tables K)
    {f : Ports bits → K} {place : P → EuclideanSpace ℝ (Fin D)} {w : ℝ}
    (hf : f ∈ imageClosure (Set.range fun z => ∑ i, (N i).value (T z i)))
    (hp : ∀ i, (N i).PlacedAt place) (hw : ∀ i, (N i).cost ≤ w)
    (hsave : w + 2 * D * Real.logb 2 L < 2 * D * m) :
    ∃ t : ℕ, 0 < t ∧ ∃ e : PowerNetworks f place t,
      (∀ a, (e.net a).cost ≤ t * w) ∧
        (t : ℝ) * w + 2 * D * (Nat.clog 2 e.count : ℝ) < t * (2 * D * m) := by
  classical
  obtain ⟨t, ht, hbudget⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and
      (eventually_selector_strict_saving D m L (Fintype.card (Ports bits)) w hL hsave)).exists
  obtain ⟨e, hc, he⟩ := network_power_interpolation ht N T hf hp hw
  exact ⟨t, ht, e, he, hbudget e.count hc⟩

end Crossing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingJunctionSites

/-!
# Three-junction networks for the balanced crossing terms

There is one external site at each signed coordinate vector. The two factors
on the first side have separate junctions; the opposite side is a third
junction. The rank cable joins the first two and the padded state bridges
join their respective factors to the opposite side.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

variable {D p : ℕ}

/-- Physical position of an antipodal external port. The second coordinate records its sign. -/
noncomputable def antipodalPosition (port : Fin D × Bool) : EuclideanSpace ℝ (Fin D) :=
  if port.2 then -EuclideanSpace.single port.1 1 else EuclideanSpace.single port.1 1

private theorem norm_antipodalPosition (port : Fin D × Bool) : ‖antipodalPosition port‖ = 1 := by
  cases port with | mk i sign => cases sign <;> simp [antipodalPosition]

/-- The first cut factor is identified by `true`, its complement by `false`.
`moveLeft` selects which of the two is placed at `z`. The opposite junction is at the origin. -/
noncomputable def junctionNetwork (m R : ℕ) (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1) :
    Network D (Fin D × Bool) (fun _ ↦ m) where
  Site := (Fin D × Bool) ⊕ (Unit ⊕ Bool)
  Edge := (Fin D × Bool) ⊕ (Fin p ⊕ Unit)
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src
    | .inl port => .inl port
    | .inr (.inl _) => .inr (.inl ())
    | .inr (.inr ()) => .inr (.inr true)
  dst
    | .inl (i,sign) => if sign = negative i then .inr (.inr (decide (.inl i ∈ I))) else .inr (.inl ())
    | .inr (.inl j) => .inr (.inr (decide (.inr j ∈ I)))
    | .inr (.inr ()) => .inr (.inr false)
  width
    | .inl _ => m
    | .inr (.inl _) => m
    | .inr (.inr ()) => Nat.clog 2 R
  attach port := .inl port
  position
    | .inl port => antipodalPosition port
    | .inr (.inl ()) => 0
    | .inr (.inr side) => if side = moveLeft then z else 0
  in_ball site := by
    rcases site with port | ⟨⟨⟩ | side⟩
    · exact (norm_antipodalPosition port).le
    · simp
    · change ‖if side = moveLeft then z else 0‖ ≤ 1
      split <;> simp_all

/-- Each external port remains at its prescribed signed coordinate, independent of the split and move. -/
theorem junctionNetwork_placedAt (m R : ℕ) (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1) :
    (junctionNetwork m R negative I moveLeft z hz).PlacedAt antipodalPosition := fun _ ↦ rfl

end Crossing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGrid

/-! # Uniform directed neighbor cables in Proposition 7.2

On each allowed directed neighbor pair a single public cable carries a word of width
`H`. The local tables read the private subwords and pin every unused bit to zero at
both endpoints. Thus the directory and the public cable widths depend only on the host.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {Q : Type} [Fintype Q] (source target : Q → N.Site) (H : ℕ)

/-- The public directory has one equal-width cable for each directed host channel.
External ports and site positions keep the numbering of the cell network. -/
abbrev uniformGrid : Network D P bits where
  Site := N.Site
  Edge := Q
  finiteSite := N.finiteSite
  finiteEdge := inferInstance
  src := source
  dst := target
  width := fun _ => H
  attach := N.attach
  position := N.position
  in_ball := N.in_ball

/-- A private assignment of fine wires to public channels. Each fine wire uses a
channel with precisely its endpoints, and the full bit load fits on the public cable. -/
structure ChannelPacking where
  /-- Which public cable carries a fine wire. -/
  channel : N.Edge → Q
  /-- The fine source is the initial public endpoint. -/
  src_eq : ∀ e, source (channel e) = N.src e
  /-- The fine target is the terminal public endpoint. -/
  dst_eq : ∀ e, target (channel e) = N.dst e
  /-- A channel can accommodate all its bits, counting every wire at its own width. -/
  load_le : ∀ q, (∑ e : {e : N.Edge // channel e = q}, N.width e.val) ≤ H

variable {N source target H}

namespace ChannelPacking

variable (c : N.ChannelPacking source target H)

private abbrev WireBit := (e : N.Edge) × Fin (N.width e)
private abbrev FiberBit (q : Q) := {p : WireBit (N := N) // c.channel p.1 = q}

private def bitsEquiv (q : Q) : c.FiberBit q ≃
    ((e : {e : N.Edge // c.channel e = q}) × Fin (N.width e.val)) where
  toFun p := ⟨⟨p.val.1, p.property⟩, p.val.2⟩
  invFun p := ⟨⟨p.1.val, p.2⟩, p.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def slot (q : Q) : c.FiberBit q ↪ Fin H :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by
    rw [Fintype.card_congr (c.bitsEquiv q), Fintype.card_sigma]
    simpa using c.load_le q))

/-- Each original bit receives a distinct public address on its own directed channel. -/
noncomputable def address : ((e : N.Edge) × Fin (N.width e)) ↪ Q × Fin H :=
  ((Equiv.sigmaFiberEquiv (fun p : WireBit (N := N) => c.channel p.1)).symm.toEmbedding.trans
    (Function.Embedding.sigmaMap (Function.Embedding.refl Q) c.slot)).trans
      (Equiv.sigmaEquivProd Q (Fin H)).toEmbedding

/-- Fill used addresses from the private assignment, and all other addresses with zero. -/
noncomputable def pack (a : N.Assignment) : (N.uniformGrid source target H).Assignment :=
  fun q i => Function.extend c.address (fun p => a p.1 p.2) (fun _ => false) (q,i)

/-- Read every private wire word at its address on the assigned public cable. -/
noncomputable def unpack (z : (N.uniformGrid source target H).Assignment) : N.Assignment :=
  fun e i => z (c.channel e) (c.address ⟨e,i⟩).2

/-- Packing and then reading a private wire recovers its entire word. -/
theorem unpack_pack (a : N.Assignment) : c.unpack (c.pack a) = a := by
  funext e i
  exact c.address.injective.extend_apply (fun p => a p.1 p.2) (fun _ => false) ⟨e,i⟩

/-- The unused positions of this channel must carry zero. -/
def ZeroPad (q : Q) (word : Fin H → Bool) : Prop :=
  ∀ i, (q,i) ∉ Set.range c.address → word i = false

/-- A padded global assignment is precisely the packed version of its private words. -/
theorem zeroPad_iff (z : (N.uniformGrid source target H).Assignment) :
    (∀ q, c.ZeroPad q (z q)) ↔ z = c.pack (c.unpack z) := by
  constructor
  · intro hz
    funext q i
    by_cases h : (q,i) ∈ Set.range c.address
    · obtain ⟨p, hp⟩ := h
      change Function.uncurry z (q,i) = Function.extend c.address _ _ (q,i)
      rw [← hp, c.address.injective.extend_apply]
      rfl
    · exact (hz q i h).trans (Function.extend_apply' (f := c.address) (fun p => c.unpack z p.1 p.2) (fun _ => false) (q,i) h).symm
  · intro hz q i hi
    rw [show z q i = c.pack (c.unpack z) q i from congrFun (congrFun hz q) i]
    exact Function.extend_apply' (f := c.address) (fun p => c.unpack z p.1 p.2) (fun _ => false) (q,i) hi

variable {R : Type*} [CommSemiring R]

/-- At a cell each incident cable is checked for zero padding. The cell then evaluates
its original table on its incident subwords and its own external ports. -/
noncomputable def tables (table : N.Tables R) : (N.uniformGrid source target H).Tables R :=
  fun v a x =>
    if ∀ q : {q : Q // source q = v ∨ target q = v}, c.ZeroPad q.val (a q) then
      table v (fun e i => a ⟨c.channel e.val,
        e.property.imp ((c.src_eq e.val).trans) ((c.dst_eq e.val).trans)⟩ (c.address ⟨e.val,i⟩).2) x
    else 0

private theorem prod_tables (table : N.Tables R) (z : (N.uniformGrid source target H).Assignment)
    (x : Ports bits) :
    (∏ v, (N.uniformGrid source target H).read (c.tables table) z x v) =
      if ∀ q, c.ZeroPad q (z q) then ∏ v, N.read table (c.unpack z) x v else 0 := by
  classical
  by_cases h : ∀ q, c.ZeroPad q (z q)
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro v _
    exact ite_eq_left (fun q : {q : Q // source q = v ∨ target q = v} => h q.val)
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨q,hq⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ (source q))
    exact ite_eq_right (fun hall => hq (hall ⟨q, Or.inl rfl⟩))

/-- Bundling parallel fine wires into one padded cable per allowed directed neighbor
preserves every tensor entry, in particular over any polynomial semiring of private entries. -/
theorem value_uniformGrid (table : N.Tables R) (x : Ports bits) :
    (N.uniformGrid source target H).value (c.tables table) x = N.value table x := by
  classical
  unfold value
  simp_rw [c.prod_tables]
  rw [← Finset.sum_filter]
  have himg : Finset.univ.filter (fun z => ∀ q, c.ZeroPad q (z q)) =
      Finset.univ.image c.pack := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hz
      exact ⟨c.unpack z, ((c.zeroPad_iff z).mp hz).symm⟩
    · rintro ⟨a, rfl⟩
      exact (c.zeroPad_iff _).mpr (congrArg c.pack (c.unpack_pack a).symm)
  have inj : Function.Injective c.pack := fun a b hab =>
    (c.unpack_pack a).symm.trans ((congrArg c.unpack hab).trans (c.unpack_pack b))
  rw [himg, Finset.sum_image inj.injOn]
  simp_rw [c.unpack_pack]

end ChannelPacking

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochPlacement

/-!
# Placing a profiled crossing at the representative center

Scale the Euclidean gadget by half the segment length, embed its axes by
the signed factor directions and move the resulting product configuration
to the chosen center. Its ordinary and selector wires retain at least
the Euclidean saving after paying for a separate hook at each port.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

universe u

variable {I : Type*} [Fintype I] {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}

/-- Moving the standard point to the chosen center by a translation and
positive scaling in each upper half-plane. -/
noncomputable def shiftTo (center x : HyperbolicHost I) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => (center i).re +ᵥ
    ((⟨(center i).im, (center i).im_pos⟩ : {a : ℝ // 0 < a}) • (x i))

/-- Center shifts preserve the product metric exactly. -/
theorem shiftTo_isometry (center : HyperbolicHost I) : Isometry (shiftTo center) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [PiLp.dist_eq_sum (p := 2) (by norm_num), PiLp.dist_eq_sum (p := 2) (by norm_num)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show dist (shiftTo center x i) (shiftTo center y i) = dist (x i) (y i) from
    ((UpperHalfPlane.isometry_real_vadd (center i).re).comp
      (UpperHalfPlane.isometry_pos_mul ⟨(center i).im, (center i).im_pos⟩)).dist_eq _ _]

omit [Fintype I] in
/-- The origin of the translated tangent chart is the actual representative center. -/
theorem shiftTo_chart_zero (center : HyperbolicHost I) :
    shiftTo center (productChart 0) = center := by
  ext1 i
  apply UpperHalfPlane.ext_re_im
  · change ((center i).re +ᵥ ((⟨(center i).im, (center i).im_pos⟩ : {a : ℝ // 0 < a}) •
      tangentChart 0)).re = _
    simp [tangentChart, timeCoord, UpperHalfPlane.vadd_re, UpperHalfPlane.pos_real_re]
  · change ((center i).re +ᵥ ((⟨(center i).im, (center i).im_pos⟩ : {a : ℝ // 0 < a}) •
      tangentChart 0)).im = _
    simp [tangentChart, timeCoord, UpperHalfPlane.vadd_im, UpperHalfPlane.pos_real_im]

/-- The Euclidean gadget axes embed as the orthonormal signed factor permutations
of the representative tangent direction. -/
noncomputable def crossingAxes (u : Direction D ℂ) (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] Direction D ℂ := by
  let basis := EuclideanSpace.basisFun (Fin D) ℝ
  let f := basis.toBasis.constr ℝ (fun j => signedFlip j u)
  apply f.isometryOfOrthonormal (v := basis.toBasis) basis.orthonormal
  have h : f ∘ basis.toBasis = fun j => signedFlip j u :=
    funext fun j => basis.toBasis.constr_basis ℝ _ j
  rw [h]
  exact signedFlip_orthonormal u hu

/-- The image of a positive axis terminal is its prescribed direction. Negative
terminals follow by linearity of the embedding. -/
theorem crossingAxes_axis (u : Direction D ℂ) (hu : ‖u‖ = 1) (j : Fin D) :
    crossingAxes u hu (EuclideanSpace.single j 1) = signedFlip j u := by
  change (EuclideanSpace.basisFun (Fin D) ℝ).toBasis.constr ℝ (fun j => signedFlip j u)
      (EuclideanSpace.single j 1) = _
  rw [← EuclideanSpace.basisFun_apply]
  exact (EuclideanSpace.basisFun (Fin D) ℝ).toBasis.constr_basis ℝ _ j

/-- Actual weighted wire cost after placing all sites of one profile in the host. -/
noncomputable def placedCost {H : Type*} [PseudoMetricSpace H] (N : Crossing.Network D P bits)
    (place : N.Site → H) :
    ℝ := ∑ e : N.Edge, (N.width e : ℝ) * dist (place (N.src e)) (place (N.dst e))

/-- Actual hook cost, including a separate hook of the whole port width for
each displaced external terminal. -/
noncomputable def hookCost {H : Type*} [PseudoMetricSpace H] (N : Crossing.Network D P bits)
    (place : N.Site → H) (actual : P → H) : ℝ :=
  ∑ p, (bits p : ℝ) * dist (actual p) (place (N.attach p))

/-- A strict profile saving in the Euclidean unit ball survives uniform
rescaling, embedding into any product tangent plane, translation to any
representative center, and terminal displacements. This single radius works
for every number of copies and every term histogram of the identity. -/
theorem place_profile_saving {ν : ℝ} (hν : 0 < ν) :
    ∃ h > 0, ∀ s ∈ Set.Icc (0 : ℝ) h, ∀ {D : ℕ} {P : Type u} [Fintype P] {bits : P → ℕ}
      (N : Crossing.Network D P bits)
      (axes : EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] PiLp 2 (fun _ : I => ℂ))
      (center : HyperbolicHost I) (actual : P → HyperbolicHost I),
      let total := ∑ p, (bits p : ℝ)
      let place := fun v => shiftTo center (productChart (s • axes (N.position v)))
      let canonical := fun p => shiftTo center (productLine (axes (N.position (N.attach p))) s)
      N.cost ≤ (1 - ν) * total →
      (∀ p, dist (actual p) (canonical p) ≤ (ν / 4) * s) →
      placedCost N place + hookCost N place actual ≤ (1 - ν / 2) * s * total := by
  obtain ⟨h, hh, hhook⟩ := uniform_product_hooks (I := I) (show 0 < ν / 4 by positivity)
  refine ⟨h, hh, ?_⟩
  intro s hs D P inst bits N axes center actual total place canonical hc ha
  have hwire : placedCost N place ≤ s * N.cost := by
    unfold placedCost Crossing.Network.cost
    rw [mul_sum]
    apply sum_le_sum
    intro e _
    dsimp only [place]
    rw [(shiftTo_isometry center).dist_eq, mul_left_comm s]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply (productChart_dist_le _ _).trans_eq
    rw [dist_smul₀, axes.isometry.dist_eq, Real.norm_eq_abs, abs_of_nonneg hs.1]
  have hport : hookCost N place actual ≤ (ν / 2 * s) * total := by
    dsimp only [hookCost, total]
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    rw [mul_comm (ν / 2 * s)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hx := hhook s hs (axes (N.position (N.attach p)))
      (by simpa using N.in_ball (N.attach p))
    have hcan : dist (canonical p) (place (N.attach p)) ≤ ν / 4 * s := by
      dsimp only [canonical, place]
      rw [(shiftTo_isometry center).dist_eq, dist_comm]
      exact hx
    linarith only [dist_triangle (actual p) (canonical p) (place (N.attach p)), ha p, hcan]
  have hscaled := mul_le_mul_of_nonneg_left hc hs.1
  linarith only [hwire, hport, hscaled]

end Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzIndex

/-!
# Sizes of the congruence layers

For the quaternion group of §5.1, reduction to the first three imaginary
coefficients identifies the kernel between consecutive levels. From depth two
onwards it takes all values in the three-dimensional additive group over `ZMod 7`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- A norm-one quaternion as a unit, with inverse its conjugate. -/
def normUnit (x : Order) (h : norm x = 1) : Orderˣ :=
  ⟨x, star x, mul_star_eq_one x h, star_comm_self.eq.trans (mul_star_eq_one x h)⟩

/-- Inverse in the unit group agrees with quaternion conjugation at norm one. -/
theorem inverse_star (u : Orderˣ) (h : norm u = 1) :
    (↑u⁻¹ : Order) = star (u : Order) := by
  calc
    _ = (↑u⁻¹ : Order) * ((u : Order) * star (u : Order)) := by rw [mul_star_eq_one _ h, mul_one]
    _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]

/-- The norm-one principal congruence subgroup of level `7^d`. -/
def gamma (d : ℕ) : Subgroup Orderˣ where
  carrier := {u | norm u = 1 ∧ ∃ x, (u : Order) = atDepth d x}
  one_mem' := ⟨rfl, 0, by simp [atDepth]⟩
  mul_mem' := by
    rintro a b ⟨ha,x,hx⟩ ⟨hb,y,hy⟩
    exact ⟨by simp only [Units.val_mul,norm_mul,ha,hb,one_mul],
      _,by rw [Units.val_mul,hx,hy,depth_mul]⟩
  inv_mem' := by
    rintro a ⟨ha,x,hx⟩
    exact ⟨by rw [inverse_star a ha,norm_star,ha],
      star x,by rw [inverse_star a ha,hx,star_atDepth]⟩

/-- Conjugation by any integral unit preserves all principal norm-one congruence levels. -/
instance gammaNormal (d : ℕ) : (gamma d).Normal where
  conj_mem := by
    rintro x ⟨hx,y,hy⟩ g
    have hg : norm (g : Order) * norm (↑g⁻¹ : Order) = 1 := by
      rw [← norm_mul,Units.mul_inv]; rfl
    refine ⟨?_,(g : Order)*y*(↑g⁻¹ : Order),?_⟩
    · simp only [Units.val_mul,norm_mul,hx,mul_one,hg]
    · rw [Units.val_mul,Units.val_mul,hy]
      simp only [atDepth,mul_add,add_mul,mul_one,Units.mul_inv,mul_smul_comm,smul_mul_assoc]

/-- The deck group of the level-`7^d` cover over the first congruence level. -/
abbrev Deck (d : ℕ) := gamma 1 ⧸ (gamma d).subgroupOf (gamma 1)

/-- An integral coefficient is uniquely determined by its full congruence expansion. -/
theorem atDepth_inj (d : ℕ) : Function.Injective (atDepth d) := by
  intro x y h
  have hv : (7 : ℤ)^d • x = (7 : ℤ)^d • y := add_left_cancel h
  have hn : (7 : ℤ)^d ≠ 0 := pow_ne_zero d (by decide)
  ext
  all_goals
    first
    | exact mul_left_cancel₀ hn (congrArg QuaternionAlgebra.re hv)
    | exact mul_left_cancel₀ hn (congrArg QuaternionAlgebra.imI hv)
    | exact mul_left_cancel₀ hn (congrArg QuaternionAlgebra.imJ hv)
    | exact mul_left_cancel₀ hn (congrArg QuaternionAlgebra.imK hv)

/-- The full integral coefficient at depth `d`, before reduction modulo seven. -/
noncomputable def coefficient (d : ℕ) (x : gamma d) : Order := x.2.2.choose

/-- The first integral coefficient reconstructs the full element at its specified level. -/
theorem coefficient_spec (d : ℕ) (x : gamma d) :
    (x.val.val : Order) = atDepth d (coefficient d x) := x.2.2.choose_spec

/-- Exact coefficient of a product at equal depths. -/
theorem coeff_mul (d : ℕ) (x y : gamma d) : coefficient d (x*y) =
    coefficient d x + coefficient d y + (7 : ℤ)^d • (coefficient d x * coefficient d y) := by
  apply atDepth_inj
  rw [← depth_mul,← coefficient_spec,← coefficient_spec,← coefficient_spec]
  rfl

/-- The three imaginary coefficients modulo seven. -/
def residues : Order →+ (ZMod 7 × ZMod 7 × ZMod 7) where
  toFun x := (x.imI, x.imJ, x.imK)
  map_zero' := by simp
  map_add' x y := by ext <;> simp

/-- Multiples of seven vanish in each imaginary residue coordinate. -/
theorem residues_seven (x : Order) : residues ((7:ℤ) • x) = 0 := by
  change ((↑(7*x.imI) : ZMod 7), (↑(7*x.imJ) : ZMod 7), (↑(7*x.imK) : ZMod 7)) = (0,0,0)
  simp only [Int.cast_mul, Int.cast_ofNat, show (7 : ZMod 7) = 0 by decide, zero_mul]

/-- The imaginary residue vector respects the congruence relation modulo seven. -/
theorem residues_congr {x y : Order} (h : SevenEq x y) : residues x = residues y := by
  obtain ⟨u,rfl⟩ := h
  rw [map_add, residues_seven, add_zero]

/-- The homomorphism from a positive-depth group to its additive leading residues. -/
noncomputable def leading (d : ℕ) :
    gamma (d+1) →* Multiplicative (ZMod 7 × ZMod 7 × ZMod 7) where
  toFun x := Multiplicative.ofAdd (residues (coefficient (d+1) x))
  map_one' := by
    change residues (coefficient (d+1) 1) = 0
    have hc : coefficient (d+1) 1 = 0 := by
      apply atDepth_inj
      rw [← coefficient_spec]
      simp [atDepth]
    rw [hc,map_zero]
  map_mul' x y := by
    change residues (coefficient (d+1) (x*y)) =
      residues (coefficient (d+1) x) + residues (coefficient (d+1) y)
    rw [coeff_mul,map_add,map_add,pow_succ',← smul_smul,residues_seven,add_zero]

/-- The leading homomorphism is surjective at every depth at least two. -/
theorem leading_surj (d : ℕ) : Function.Surjective (leading (d+1)) := by
  rintro ⟨a,b,c⟩
  obtain ⟨x,hx,hr⟩ := imaginary_realized d ⟨a.val,a.val_lt⟩ ⟨b.val,b.val_lt⟩ ⟨c.val,c.val_lt⟩
  let g : gamma (d+2) := ⟨normUnit (atDepth (d+2) x) hx, hx, x, rfl⟩
  have he : coefficient (d+2) g = x :=
    atDepth_inj _ (coefficient_spec (d+2) g).symm
  refine ⟨g,?_⟩
  change residues (coefficient (d+2) g) = (a,b,c)
  rw [he,residues_congr hr]
  ext <;> simp [residues,basisI,basisJ,basisK]

/-- Increasing depth by one gives a subgroup of the preceding level. -/
theorem gamma_next (d : ℕ) : gamma (d+1) ≤ gamma d := by
  rintro x ⟨hx,y,hy⟩
  exact ⟨hx,(7:ℤ) • y, by rw [hy]; simp only [atDepth, smul_smul, pow_succ]⟩

/-- The next congruence level is the kernel of the leading coefficient homomorphism. -/
theorem leading_kernel (d : ℕ) :
    (leading d).ker = (gamma (d+2)).subgroupOf (gamma (d+1)) := by
  ext x
  let y := coefficient (d+1) x
  have hy : x.val.val = atDepth (d+1) y := coefficient_spec _ x
  change residues y = 0 ↔ norm x.val.val = 1 ∧ ∃ z, x.val.val = atDepth (d+2) z
  constructor
  · intro h
    have nr : norm (atDepth (d+1) y) = 1 := hy ▸ x.2.1
    have hr := leading_scalar_dvd d y nr
    have hi : 7 ∣ y.imI := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1 (congrArg Prod.fst h)
    have hj : 7 ∣ y.imJ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1 (congrArg (fun z => z.2.1) h)
    have hk : 7 ∣ y.imK := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1 (congrArg (fun z => z.2.2) h)
    obtain ⟨r,hr⟩ := hr
    obtain ⟨i,hi⟩ := hi
    obtain ⟨j,hj⟩ := hj
    obtain ⟨k,hk⟩ := hk
    let z : Order := ⟨r,i,j,k⟩
    have hz : y = (7 : ℤ) • z := QuaternionAlgebra.ext hr hi hj hk
    exact ⟨x.2.1,z,by rw [hy,hz]; simp only [atDepth,smul_smul,pow_succ]⟩
  · rintro ⟨_,z,hz⟩
    have he : y = (7:ℤ) • z := by
      apply atDepth_inj (d+1)
      rw [← hy,hz]
      simp only [atDepth,smul_smul,pow_succ]
    rw [he,residues_seven]

/-- Consecutive layers have index seven cubed once the lower depth is at least two. -/
theorem layer_relIndex (d : ℕ) : (gamma (d+3)).relIndex (gamma (d+2)) = 7^3 := by
  rw [Subgroup.relIndex, ← leading_kernel (d+1), Subgroup.index_eq_card]
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ (leading_surj d)).toEquiv]
  change Nat.card (ZMod 7 × ZMod 7 × ZMod 7) = _
  simp

/-- Number of deck addresses over the first congruence level. -/
noncomputable def tileCount (d : ℕ) : ℕ := (gamma d).relIndex (gamma 1)

/-- The group cardinal equals the number of congruence tile addresses. -/
theorem deck_card (d : ℕ) : Nat.card (Deck d) = tileCount d := rfl

/-- The first relative group has at least one and at most 343 elements. -/
theorem tileCount_two_bounds : 0 < tileCount 2 ∧ tileCount 2 ≤ 7^3 := by
  rw [tileCount, Subgroup.relIndex, ← leading_kernel 0, Subgroup.index_ker]
  refine ⟨Nat.card_pos, ?_⟩
  have h := Nat.card_le_card_of_injective (Subtype.val : (leading 0).range →
    Multiplicative (ZMod 7 × ZMod 7 × ZMod 7)) Subtype.val_injective
  change Nat.card (leading 0).range ≤ Nat.card (ZMod 7 × ZMod 7 × ZMod 7) at h
  simpa using h

/-- Every positive congruence level is contained in the base group. -/
theorem gamma_le_one (d : ℕ) : gamma (d+1) ≤ gamma 1 := by
  induction d with
  | zero => exact le_rfl
  | succ d h => exact (gamma_next _).trans h

/-- Exact multiplicative growth of the tile count in the stable range. -/
theorem tileCount_eq (d : ℕ) : tileCount (d+2) = (7^3)^d * tileCount 2 := by
  induction d with
  | zero => simp
  | succ d h =>
    have e := Subgroup.relIndex_mul_relIndex (gamma (d+3)) (gamma (d+2)) (gamma 1)
      (gamma_next (d+2)) (gamma_le_one (d+1))
    rw [layer_relIndex] at e
    change 7^3 * tileCount (d+2) = tileCount (d+3) at e
    rw [← e,h,pow_succ]
    ring

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverFrameOperator

/-!
# The Hecke operator on bounded continuous functions

The frame space is the right coset quotient, with its quotient topology.
The Hecke branches give a positive linear contraction on this space
and commute with its right translations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open BoundedContinuousFunction Set Finset
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (Γ : Subgroup G) (z : G)

private theorem coset_open : IsOpenMap (coset Γ) := by
  intro U hU
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  have heq : coset Γ ⁻¹' (coset Γ '' U) = ⋃ a : Γ, (fun g : G => (a:G) * g) '' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, mem_iUnion]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have ha := QuotientGroup.rightRel_apply.mp (Quotient.exact hxy)
      exact ⟨⟨x*y⁻¹, ha⟩, y, hy, by simp⟩
    · rintro ⟨a,y,hy,rfl⟩
      exact ⟨y,hy, Quotient.sound (QuotientGroup.rightRel_apply.mpr (by simp))⟩
  change IsOpen (coset Γ ⁻¹' (coset Γ '' U))
  rw [heq]
  exact isOpen_iUnion fun a => isOpenMap_mul_left _ _ hU

/-- The quotient map to the right cosets is continuous, open and surjective. -/
theorem coset_openQuotient : IsOpenQuotientMap (coset Γ) :=
  IsOpenQuotientMap.of_isOpenMap_isQuotientMap (coset_open Γ) isQuotientMap_quotient_mk'

/-- Right translations vary continuously in both the frame and the translating group element. -/
theorem rightMul_continuous :
    Continuous (Function.uncurry (fun (x : Cosets Γ) (g : G) => rightMul Γ g x)) := by
  apply ((coset_openQuotient Γ).prodMap IsOpenQuotientMap.id).isQuotientMap.continuous_iff.mpr
  exact (coset_openQuotient Γ).continuous.comp continuous_mul

/-- Small right translations fill neighborhoods of each frame. -/
theorem rightMul_openOrbit (x : Cosets Γ) : IsOpenMap (fun g => rightMul Γ g x) := by
  obtain ⟨a,rfl⟩ := (coset_openQuotient Γ).surjective x
  exact (coset_open Γ).comp (isOpenMap_mul_left a)

variable [Fintype (Cosets (intersection Γ z))]

private theorem continuous_average (f : Cosets Γ →ᵇ ℝ) : Continuous (average Γ z f) := by
  apply (coset_openQuotient Γ).isQuotientMap.continuous_iff.mpr
  change Continuous (fun x : G => _ * ∑ i, f (branch Γ z x i))
  apply continuous_const.mul
  apply continuous_finsetSum
  rintro ⟨a⟩ _
  exact f.continuous.comp ((coset_openQuotient Γ).continuous.comp
    (continuous_const.mul continuous_id))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem card_pos : (0:ℝ) < Fintype.card (Cosets (intersection Γ z)) := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  exact_mod_cast Fintype.card_pos

omit [IsTopologicalGroup G] in
private theorem sum_estimate (f : Cosets Γ →ᵇ ℝ) (x : G) :
    ‖average Γ z f (coset Γ x)‖ ≤ ‖f‖ := by
  have h := card_pos Γ z
  rw [average_coset, norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos h]
  calc
    _ ≤ _ * (∑ _i : Cosets (intersection Γ z), ‖f‖) :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun i _ => f.norm_coe_le_norm _))
        (by positivity)
    _ = _ := by simp [nsmul_eq_mul, inv_mul_cancel_left₀ h.ne']

/-- The finite Hecke average as a linear contraction on bounded continuous functions. -/
noncomputable def operator [CompactSpace (Cosets Γ)] :
    (Cosets Γ →ᵇ ℝ) →L[ℝ] (Cosets Γ →ᵇ ℝ) :=
  let L : (Cosets Γ →ᵇ ℝ) →ₗ[ℝ] (Cosets Γ →ᵇ ℝ) := {
    toFun := fun f => mkOfCompact ⟨average Γ z f, continuous_average Γ z f⟩
    map_add' := by
      intro f g
      ext ⟨x⟩
      change _ * (∑ i, (f + g) (branch Γ z x i)) = _ * (∑ i, f (branch Γ z x i)) +
        _ * (∑ i, g (branch Γ z x i))
      simp only [BoundedContinuousFunction.add_apply, sum_add_distrib, mul_add]
    map_smul' := by
      intro c f
      ext ⟨x⟩
      change _ * (∑ i, (c • f) (branch Γ z x i)) = c * (_ * ∑ i, f (branch Γ z x i))
      simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul, ← mul_sum]
      ring }
  L.mkContinuous 1 (by
    intro f
    rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg _)]
    rintro ⟨x⟩
    exact sum_estimate Γ z f x)

/-- Evaluation on an actual frame. -/
theorem operator_apply [CompactSpace (Cosets Γ)] (f : Cosets Γ →ᵇ ℝ) (x : Cosets Γ) :
    operator Γ z f x = average Γ z f x := rfl

/-- The sup norm contracts. -/
theorem operator_norm_le [CompactSpace (Cosets Γ)] (f : Cosets Γ →ᵇ ℝ) :
    ‖operator Γ z f‖ ≤ ‖f‖ := by
  rw [BoundedContinuousFunction.norm_le (norm_nonneg _)]
  rintro ⟨x⟩
  exact sum_estimate Γ z f x

/-- The branches commute with a common right translation of the frame. -/
theorem operator_translate [CompactSpace (Cosets Γ)] (g : G) (f : Cosets Γ →ᵇ ℝ) :
    operator Γ z (CoverFrameMixing.translate _ (rightMul_continuous Γ) g f) =
    CoverFrameMixing.translate _ (rightMul_continuous Γ) g (operator Γ z f) := by
  ext ⟨x⟩
  change _ * (∑ i, f (rightMul Γ g (branch Γ z x i))) = _ * (∑ i, f (branch Γ z (x*g) i))
  congr 1
  apply sum_congr rfl
  rintro ⟨a⟩ _
  change f (coset Γ (z*a*x*g)) = f (coset Γ (z*a*(x*g)))
  rw [mul_assoc]

/-- The Cesàro averages of the Hecke operator are relatively compact in the uniform norm. -/
theorem average_compact [CompactSpace (Cosets Γ)] (f : Cosets Γ →ᵇ ℝ) :
    IsCompact (closure (Set.range (CoverFrameMixing.mean (operator Γ z) f))) := by
  apply CoverFrameMixing.averages_compact _ (rightMul_continuous Γ) _ (rightMul_openOrbit Γ)
    (operator Γ z) (operator_norm_le Γ z) (operator_translate Γ z)
  rintro ⟨x⟩
  change coset Γ (x*1) = coset Γ x
  rw [mul_one]

end Hecke

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridPaths

/-! # Actual simple routes on the directed generator grid

Starting with a diameter bound in a symmetric generator alphabet, delete loops from the
chosen walks. Each endpoint translates the resulting simple path for its displacement to
the common intermediate tile. The ordered two-leg walk has precisely the visit bound used
in the probabilistic congestion argument.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CayleyPaths

open SimpleGraph
open scoped Classical
variable {G J : Type} [Group G] (step : J → G)
variable (invStep : ∀ j, ∃ k, step k = (step j)⁻¹)

/-- Cayley adjacency, dropping loops while keeping all nontrivial directed neighbor steps. -/
def graph : SimpleGraph G where
  Adj x y := x ≠ y ∧ ∃ j, x * step j = y
  symm := by
    constructor
    rintro x y ⟨hne,j,rfl⟩
    obtain ⟨k,hk⟩ := invStep j
    exact ⟨hne.symm,k,by simp [hk]⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A generator word determines an actual walk no longer than the word, even when a
generator acts trivially at this quotient level. -/
theorem word_walk (w : List J) (s : G) :
    ∃ p : (graph step invStep).Walk s (s * (w.map step).prod), p.length ≤ w.length := by
  induction w generalizing s with
  | nil => exact ⟨Walk.nil.copy rfl (by simp), by simp⟩
  | cons j w ih =>
    obtain ⟨p,hp⟩ := ih (s * step j)
    have last : s * step j * (w.map step).prod = s * ((j::w).map step).prod := by simp [mul_assoc]
    by_cases he : s = s * step j
    · exact ⟨p.copy he.symm last, by simpa using hp.trans (Nat.le_succ _)⟩
    · have ha : (graph step invStep).Adj s (s * step j) := ⟨he,j,rfl⟩
      exact ⟨(Walk.cons ha p).copy rfl last, by simpa using Nat.succ_le_succ hp⟩

/-- Choose simple paths from the identity for all displacements under a word-diameter bound. -/
theorem simple_paths (h : ℕ) (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    ∃ path : ∀ u : G, (graph step invStep).Path 1 u,
      ∀ u, ((path u).val).length ≤ h := by
  choose w hw hp using short
  choose p hl using fun u => word_walk step invStep (w u) 1
  let target (u : G) : 1 * ((w u).map step).prod = u := by simp [hp]
  refine ⟨fun u => ((p u).copy rfl (target u)).toPath, fun u => ?_⟩
  exact ((p u).copy rfl (target u)).length_bypass_le_length.trans
    ((Walk.length_copy ..).le.trans ((hl u).trans (hw u)))

/-- Left translation carries Cayley adjacency to adjacency with the same generator. -/
def translate (x : G) : graph step invStep →g graph step invStep where
  toFun y := x * y
  map_rel' := by
    rintro y z ⟨hne,j,he⟩
    exact ⟨fun hz => hne (mul_left_cancel hz),j,by simp [mul_assoc,he]⟩

variable (path : ∀ u : G, (graph step invStep).Path 1 u)

/-- Ordered left translate of the chosen simple displacement path. -/
def leg (x m : G) : (graph step invStep).Walk x m :=
  ((path (x⁻¹*m)).val.map (translate step invStep x)).copy (mul_one x) (mul_inv_cancel_left ..)

/-- The support of the chosen displacement path, as used by the mean congestion calculation. -/
noncomputable def sites (u : G) : Finset G := (path u).val.support.toFinset

/-- Simplicity of the translated leg identifies its ordered visit multiplicity with the
Boolean visit in the congestion bound. -/
theorem count_leg (x m g : G) :
    (leg step invStep path x m).support.count g = legVisit (sites step invStep path) x g m := by
  let p := path (x⁻¹*m)
  have hs : (leg step invStep path x m).support = p.val.support.map (fun s => x*s) := by
    simp [leg,p,translate]
  have hd := p.nodup_support.map (Equiv.mulLeft x).injective
  have hm : g ∈ p.val.support.map (fun s => x*s) ↔ x⁻¹*g ∈ p.val.support := by
    rw [List.mem_map]
    constructor
    · rintro ⟨s,hs,hg⟩
      simpa [← hg] using hs
    · exact fun h => ⟨_,h,mul_inv_cancel_left ..⟩
  rw [hs]
  unfold legVisit sites
  by_cases h : x⁻¹*g ∈ p.val.support
  · rw [ite_eq_left (List.mem_toFinset.mpr h)]
    exact List.count_eq_one_of_mem hd (hm.mpr h)
  · rw [ite_eq_right (fun hf => h (List.mem_toFinset.mp hf))]
    exact List.count_eq_zero.mpr (fun hh => h (hm.mp hh))

/-- Concatenate the first translated leg with the reverse of the second one. -/
def route (x y m : G) : (graph step invStep).Walk x y :=
  (leg step invStep path x m).append (leg step invStep path y m).reverse

/-- Counting the middle tile on both legs only enlarges the actual ordered visit count. -/
theorem count_route {W : Type*} (left right : W → G) (w : W) (m g : G) :
    (route step invStep path (left w) (right w) m).support.count g ≤
      routeVisit (sites step invStep path) left right w g m := by
  unfold route routeVisit
  rw [Walk.support_append, List.count_append, ← count_leg, ← count_leg]
  apply Nat.add_le_add_left
  rw [Walk.support_reverse, ← List.count_reverse (l := (leg step invStep path (right w) m).support)]
  exact List.Sublist.count_le g (List.tail_sublist _)

/-- The uniform translated routes with the specified endpoints can be fixed so their
actual ordered visits satisfy the simultaneous bound of Proposition 7.2. -/
theorem exists_walks [Fintype G] {W : Type*} [Fintype W] (left right : W → G) (k h : ℕ)
    (hleft : ∀ g, (Finset.univ.filter fun w => left w = g).card ≤ k)
    (hright : ∀ g, (Finset.univ.filter fun w => right w = g).card ≤ k)
    (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    ∃ walk : ∀ w, (graph step invStep).Walk (left w) (right w),
      ∀ g : G, (∑ w, ((walk w).support.count g : ℝ)) ≤
        8*k*(h+1) + Real.log (Fintype.card G) := by
  obtain ⟨p,hp⟩ := simple_paths step invStep h short
  have hs (u : G) : (sites step invStep p u).card ≤ h+1 := by
    rw [sites,List.toFinset_card_of_nodup (p u).nodup_support,(p u).val.length_support]
    exact Nat.succ_le_succ (hp u)
  obtain ⟨mid,hm⟩ := exists_low_congestion_routes (sites step invStep p) left right k (h+1) hleft hright hs
  refine ⟨fun e => route step invStep p (left e) (right e) (mid e), fun g => ?_⟩
  exact (Finset.sum_le_sum fun e _ => Nat.cast_le.mpr (count_route step invStep p left right e (mid e) g)).trans
    (by simpa using hm g)

end Packing.CayleyPaths

end BorderVNP
end Computability
end OAI

end
