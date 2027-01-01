module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0036
public import Mathlib.Data.Set.Finite.List
public import OAI.Computability.BorderVNP.PlaneProof.S0015
public import OAI.Computability.BorderVNP.PlaneProof.S0037
public import Mathlib.Order.Interval.Finset.Fin
public import OAI.Computability.BorderVNP.PlaneProof.S0027
public import OAI.Computability.BorderVNP.PlaneProof.S0003
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.Logic.Equiv.Fin.Basic
public import OAI.Computability.BorderVNP.PlaneProof.S0038
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.Countable
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.NumberTheory.Niven
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import OAI.Computability.BorderVNP.PlaneProof.S0016

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamContractionPaths

/-! # Finite signed path sums of the charged team RAM

The external instruction clock bounds the number of choice blocks. The private clock
bounds the length of each block, including branches inside bursts. These two bounds
make the accepting adaptive RAM paths finite without any finiteness assumption on
the semantic state space. The choice tape determines the event list even when distinct
branch choices give the same registers and sign.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP TeamRAM
open BurstRAM (Word)
open scoped BigOperators Classical

/-- The machine, initial state, and the actual consecutive word header. -/
structure MachineInput (w : ℕ) (S : Type*) where
  /-- Fixed semantic instruction table. -/
  program : S → Instr w S
  /-- Initial control and registers. -/
  start : S
  /-- Number of occupied input addresses. -/
  inputSize : ℕ
  /-- Initial data at those addresses. -/
  header : ℕ → Word w

/-- Independent resource bounds on a chronological trace. -/
structure Within {w : ℕ} (ticks burst privateClock : ℕ) (es : List (Event w)) : Prop where
  /-- Total charged ticks, one plus the burst length at each call. -/
  cost : RAMBuckets.cost (fun e => e.action.extra) es ≤ ticks
  /-- Maximum number of consecutive addressed words read by a private routine. -/
  length : ∀ e ∈ es, e.action.extra ≤ burst
  /-- Maximum number of binary transitions on any instruction's exact private tape. -/
  choices : ∀ e ∈ es, e.choices.length ≤ privateClock

variable {w : ℕ} {S : Type*}

/-- Genuine accepting paths, retaining the individual private branch strings.
Every old word comes from execution on the real mutable external memory. -/
abbrev NativePath (M : MachineInput w S) (ticks burst privateClock : ℕ) :=
  { es : List (Event w) // execute M.program M.start (RAMMemory.initialMemory M.inputSize M.header)
      (es.map Event.choices) = some es ∧ Within ticks burst privateClock es }

private abbrev Tapes (ticks clock : ℕ) :=
  { bs : List (List Bool) // bs.length ≤ ticks ∧ ∀ b ∈ bs, b.length ≤ clock }

private theorem tapesFinite (ticks clock : ℕ) : Finite (Tapes ticks clock) := by
  let Short := {b : List Bool // b.length ≤ clock}
  let : Finite Short := List.finite_length_le Bool clock
  let : Finite {bs : List Short // bs.length ≤ ticks} := List.finite_length_le Short ticks
  let code (bs : Tapes ticks clock) : {s : List Short // s.length ≤ ticks} :=
    ⟨bs.val.attachWith _ bs.property.2, List.length_attachWith.le.trans bs.property.1⟩
  apply Finite.of_injective code
  intro b c he
  apply Subtype.ext
  simpa [code,Short] using congrArg (fun s : {s : List Short // s.length ≤ ticks} => s.val.map Subtype.val) he

/-- Every accepted trace is uniquely indexed by its actual chronological choice blocks. -/
instance finiteNativePath (M : MachineInput w S) (ticks burst clock : ℕ) :
    Finite (NativePath M ticks burst clock) := by
  let := tapesFinite ticks clock
  let tape (p : NativePath M ticks burst clock) : Tapes ticks clock := ⟨p.val.map Event.choices, by
    constructor
    · rw [List.length_map]; have h := p.property.2.cost; rw [RAMBuckets.cost_eq_length_add_probes] at h; omega
    · intro b hb; obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb; exact p.property.2.choices e he⟩
  apply Finite.of_injective tape
  intro p q he
  apply Subtype.ext
  have ht : p.val.map Event.choices = q.val.map Event.choices := congrArg Subtype.val he
  have hx := p.property.1
  rw [ht,q.property.1] at hx
  exact Option.some.inj hx.symm

/-- The paper's weight on an accepting path, multiplying only the actual instruction signs. -/
def pathWeight (es : List (Event w)) : ℤ := (es.map (Sign.value ∘ Event.sign)).prod

/-- Signed value of the RAM on its true shared memory up to the charged cutoff. -/
noncomputable def nativeValue (M : MachineInput w S) (ticks burst privateClock : ℕ) : ℤ :=
  letI := Fintype.ofFinite (NativePath M ticks burst privateClock)
  ∑ p : NativePath M ticks burst privateClock, pathWeight p.val

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedProfiles

/-! # Adaptive epoch profiles and exterior contraction

Proposition 7.2 applies Lemma 6.1 to a tree of packs. A parent chooses profiles *after* its
children's profiles are known. The indexing below therefore keeps the dependent sum over those
choices. Its leaf count is the number of copies of the substituted network, and the final tensor
identity remains valid when its ports are attached to the original physical links and pins.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Crossing

/-- The actual free ports of a pack, retaining the copy number within each bottom bundle. -/
def PackPorts (P : Type) (b K : ℕ) : ℕ → Type
  | 0 => Fin b × P
  | t + 1 => Fin K × PackPorts P b K t

/-- Each copy retains the width of each of its original ports. -/
def packWidth {P : Type} (bits : P → ℕ) (b K : ℕ) : (t : ℕ) → PackPorts P b K t → ℕ
  | 0, p => bits p.2
  | t + 1, p => packWidth bits b K t p.2

instance {P : Type} [Fintype P] (b K : ℕ) (t : ℕ) : Fintype (PackPorts P b K t) := by
  induction t with
  | zero => exact inferInstanceAs (Fintype (Fin b × P))
  | succ t ih => exact inferInstanceAs (Fintype (Fin K × PackPorts P b K t))

/-- There are `b * K^t` original copies in the level-`t` pack. -/
theorem card_packPorts {P : Type} [Fintype P] (b K t : ℕ) :
    Fintype.card (PackPorts P b K t) = b * K^t * Fintype.card P := by
  induction t with
  | zero =>
    change Fintype.card (Fin b × P) = _
    rw [Fintype.card_prod, Fintype.card_fin, pow_zero, mul_one]
  | succ t ih =>
    change Fintype.card (Fin K × PackPorts P b K t) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ]; ring

/-- A network together with its actual local entries. -/
abbrev ValuedPack (R : Type*) (D : ℕ) {P : Type} (bits : P → ℕ) :=
  Shortening.Pack D P bits R

/-- Parallel composition of the networks, also combining their local tables. -/
def parallelPacks {R : Type*} {D K : ℕ} {P : Type} {bits : P → ℕ}
    (input : Fin K → ValuedPack R D bits) : ValuedPack R D (fun p : Fin K × P => bits p.2) :=
  ⟨Network.parallel (fun i => (input i).1), Network.parallelTables _ (fun i => (input i).2)⟩

/-- The original batch with every copy kept independent, prior to any shortening. -/
def unshortened {R : Type*} {D : ℕ} {P : Type} {bits : P → ℕ}
    (original : ValuedPack R D bits) (b K : ℕ) : (t : ℕ) → ValuedPack R D (packWidth bits b K t)
  | 0 => parallelPacks (fun _ : Fin b => original)
  | t+1 => parallelPacks (fun _ : Fin K => unshortened original b K t)

/-- Finite summands of a tensor identity, with separate indices retained for equal summands. -/
structure ProfileSum (A : Type*) where
  /-- A valid choice of all profiles producing this summand. -/
  Index : Type
  /-- Enumeration of the valid choices. -/
  finite : Fintype Index
  /-- Publicly selected network, including the boxes it retains. -/
  term : Index → A

attribute [instance] ProfileSum.finite

/-- Choose the children independently, then select a parent profile from the finite set for
those exact child packs. -/
def combineProfiles {A B : Type*} {K : ℕ} (input : Fin K → ProfileSum A)
    (epoch : (Fin K → A) → ProfileSum B) : ProfileSum B where
  Index := Σ c : ∀ i, (input i).Index, (epoch (fun i => (input i).term (c i))).Index
  finite := inferInstance
  term h := (epoch (fun i => (input i).term (h.1 i))).term h.2

/-- Build the dependent history index through every epoch, retaining the final pack at each leaf. -/
def packHistory {Pack : ℕ → Type*} {K : ℕ} (bottom : Pack 0)
    (epoch : ∀ t, (Fin K → Pack t) → ProfileSum (Pack (t + 1))) :
    (t : ℕ) → ProfileSum (Pack t)
  | 0 => ⟨PUnit, inferInstance, fun _ => bottom⟩
  | t+1 => combineProfiles (fun _ => packHistory bottom epoch t) (epoch t)

section Contraction

variable {R : Type*} [CommSemiring R] {P : Type} {bits : P → ℕ} {D b K : ℕ}
variable (original : ValuedPack R D bits)
variable (epoch : ∀ t, (Fin K → ValuedPack R D (packWidth bits b K t)) →
  ProfileSum (ValuedPack R D (packWidth bits b K (t+1))))

/-- Pointwise form of the one-epoch identity in Lemma 6.1. The profile enumeration can depend
on the public configuration of the child packs. -/
def ExactEpoch : Prop :=
  ∀ t input (x : Ports (packWidth bits b K (t+1))),
    (parallelPacks input).1.value (parallelPacks input).2 x =
      ∑ j, ((epoch t input).term j).1.value ((epoch t input).term j).2 x

/-- Index the actual outputs of a sequence of cable removals, insertions and grouped profile
replacements, retaining the original multiplicities. -/
noncomputable def replacementProfiles {p : ValuedPack R D bits} (H : Shortening.History p) :
    ProfileSum (ValuedPack R D bits) where
  Index := Fin H.outputs.length
  finite := inferInstance
  term := H.outputs.get

private theorem sumGet {A R : Type*} [AddCommMonoid R] (l : List A) (f : A → R) :
    (l.map f).sum = ∑ j : Fin l.length, f (l.get j) := by
  have h := congrArg (fun xs : List A => (xs.map f).sum) (List.ofFn_get (l := l)).symm
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using h

/-- A concrete cable-replacement history at every combined pack satisfies the one-epoch
identity, including cuts of previously introduced selector cables. -/
theorem exactEpoch_of_replacements
    (select : ∀ t (child : Fin K → ValuedPack R D (packWidth bits b K t)),
      Shortening.History (parallelPacks child)) :
    ExactEpoch (fun t child => replacementProfiles (select t child)) := by
  intro t child x
  let H := select t child
  change (parallelPacks child).tensor x = ∑ j : Fin H.outputs.length, (H.outputs.get j).tensor x
  exact (H.sum_outputs x).trans (sumGet H.outputs (fun q : ValuedPack R D (packWidth bits b K (t+1)) => q.tensor x))

/-- Summing over *valid adaptive profile histories* gives the original parallel tensor. -/
theorem value_packHistory (hid : ExactEpoch epoch) (t : ℕ) (x : Ports (packWidth bits b K t)) :
    let H := packHistory (unshortened original b K 0) epoch t
    (unshortened original b K t).1.value (unshortened original b K t).2 x =
      ∑ h, (H.term h).1.value (H.term h).2 x := by
  classical
  dsimp only
  induction t with
  | zero =>
    exact (Fintype.sum_unique (fun _ : PUnit => (unshortened original b K 0).1.value
      (unshortened original b K 0).2 x)).symm
  | succ t ih =>
    let H := packHistory (unshortened original b K 0) epoch t
    rw [show (unshortened original b K (t+1)).1.value (unshortened original b K (t+1)).2 x =
      ∏ i : Fin K, (unshortened original b K t).1.value (unshortened original b K t).2
        (fun p => x (i,p)) from Network.parallel_value (fun _ : Fin K => (unshortened original b K t).1)
          (fun _ : Fin K => (unshortened original b K t).2) x]
    trans ∏ i : Fin K, ∑ h : H.Index, (H.term h).1.value (H.term h).2 (fun p => x (i,p))
    · exact Finset.prod_congr rfl fun i _ => ih (fun p => x (i,p))
    rw [Fintype.prod_sum]
    change _ = ∑ h : Σ c : Fin K → H.Index, (epoch t (fun i => H.term (c i))).Index,
      ((epoch t (fun i => H.term (h.1 i))).term h.2).1.value
        ((epoch t (fun i => H.term (h.1 i))).term h.2).2 x
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro c _
    exact (Network.parallel_value (fun i => (H.term (c i)).1)
      (fun i => (H.term (c i)).2) x).symm.trans (hid t (fun i => H.term (c i)) x)

/-- The same sum identity holds after sewing on exterior links, pins or polynomial-valued
tables. Each exterior bit is summed only once. -/
theorem value_sew_packHistory [Fintype P] (hid : ExactEpoch epoch) (t : ℕ) {Q : Type*}
    {free : Q → ℕ} (outside : Network D (Q ⊕ PackPorts P b K t)
      (Sum.elim free (packWidth bits b K t))) (outer : outside.Tables R) (x : Ports free) :
    let source := unshortened original b K t
    let H := packHistory (unshortened original b K 0) epoch t
    (outside.sew source.1).value (outside.sewTables source.1 outer source.2) x =
      ∑ h, (outside.sew (H.term h).1).value (outside.sewTables (H.term h).1 outer (H.term h).2) x :=
  Network.value_sew_sum outside outer _ _ _ _ (value_packHistory original epoch hid t) x

end Contraction

end Packing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingProfileScan

/-!
# Reading a selector word in order

The occurrence ordinal used by each terminal is the prefix count for
that letter. One scan of the public alphabet counters produces all
ordinals and the final histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A j : ℕ}

/-- Count occurrences of a given term strictly before the scan position. -/
def prefixCount (w : Fin j → Fin A) (n : ℕ) (a : Fin A) : ℕ :=
  ((positions w a).filter (fun k => k.val < n)).card

/-- The histogram counters start at zero. -/
theorem prefixCount_zero (w : Fin j → Fin A) (a : Fin A) : prefixCount w 0 a = 0 := by
  simp [prefixCount]

/-- Reading one letter increments only its own counter. -/
theorem prefixCount_step (w : Fin j → Fin A) (i : Fin j) (a : Fin A) :
    prefixCount w (i.val + 1) a = prefixCount w i.val a + if w i = a then 1 else 0 := by
  by_cases h : w i = a
  · have hf : ((positions w a).filter (fun k => k.val < i.val + 1)) =
        insert i ((positions w a).filter (fun k => k.val < i.val)) := by
      ext k
      simp only [positions, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hk, hi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with ht | heq
        · exact Or.inr ⟨hk, ht⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hk, ht⟩)
        · exact ⟨h, Nat.lt_succ_self _⟩
        · exact ⟨hk, Nat.lt_succ_of_lt ht⟩
    unfold prefixCount
    rw [hf]
    simp [h]
  · have hf : ((positions w a).filter (fun k => k.val < i.val + 1)) =
        ((positions w a).filter (fun k => k.val < i.val)) := by
      ext k
      simp only [positions, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hk, hi⟩
        exact ⟨hk, lt_of_le_of_ne (Nat.lt_succ_iff.mp hi)
          (fun heq => h ((Fin.ext heq : k = i) ▸ hk))⟩
      · rintro ⟨hk, ht⟩
        exact ⟨hk, Nat.lt_succ_of_lt ht⟩
    unfold prefixCount
    rw [hf]
    simp [h]

/-- The final counters are the exact word histogram. -/
theorem prefixCount_end (w : Fin j → Fin A) (a : Fin A) :
    prefixCount w j a = histogram w a := by
  simp [prefixCount, histogram]

/-- The prefix count at a routed position is the ordinal of that term
copy. A terminal can therefore route the next input directly to its
counter's current position before performing the update. -/
theorem prefixCount_slot (w : Fin j → Fin A) {p : Fin A → ℕ} (hp : histogram w = p)
    (a : Fin A) (l : Fin (p a)) :
    prefixCount w (slots w a hp l).val.val a = l.val := by
  let e := slots w a hp
  let slot (i : Fin (p a)) : Fin j := (e i).val
  have hslot : Function.Injective slot := Subtype.val_injective.comp e.injective
  have himage : (Finset.Iio l).image slot =
      (positions w a).filter (fun i => i.val < (slot l).val) := by
    ext i
    constructor
    · intro hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨(e k).property, e.strictMono (Finset.mem_Iio.mp hk)⟩
    · intro hi
      obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hi
      let k := e.symm ⟨i, hmem⟩
      have he : e k = ⟨i, hmem⟩ := e.apply_symm_apply _
      refine Finset.mem_image.mpr ⟨k, Finset.mem_Iio.mpr (e.lt_iff_lt.mp ?_), congrArg Subtype.val he⟩
      rw [he]
      exact hlt
  calc
    _ = ((Finset.Iio l).image slot).card := congrArg Finset.card himage.symm
    _ = (Finset.Iio l).card := Finset.card_image_of_injective _ hslot
    _ = l.val := Fin.card_Iio l

end Crossing.Profile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingProfiles

/-!
# The shortening rule at every multiplicity

The single finite identity in Lemma 3.3 generates every profile required in
Definition 3.1. All histograms share the same positive saving fraction. The
underlying site and cable sets are independent of the number of copies.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.PaidIdentity

open scoped BigOperators
variable {D m : ℕ} {K : Type*} [Field K]

private theorem terminal_ball (port : Fin D × Bool) : ‖antipodalPosition port‖ ≤ 1 := by
  rcases port with ⟨i,b⟩
  cases b <;> simp [antipodalPosition]

/-- The concrete profile wiring rule of a paid identity. The topology has
one selector spoke per physical terminal, independent of the multiplicity. -/
noncomputable def profile (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ) :
    Network D (Fin D × Bool) (fun _ => j * m) :=
  Profile.network e.net antipodalPosition terminal_ball j p

/-- Local selector, routing, and original one-copy tables of the profile. -/
noncomputable def profileTables (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ)
    (first : Fin D × Bool) : (e.profile j p).Tables K :=
  Profile.tables e.net antipodalPosition terminal_ball j p first e.table

/-- Every profile is a network on the same physical antipodal terminals. -/
theorem profile_placedAt (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ) :
    (e.profile j p).PlacedAt antipodalPosition := Profile.network_placedAt e.net antipodalPosition terminal_ball j p

/-- Only the widths vary across histograms and multiplicities. -/
theorem profile_shape (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ) :
    (e.profile j p).Site = (Unit ⊕ (Fin D × Bool) ⊕ Σ a, (e.net a).Site) ∧
    (e.profile j p).Edge = ((Fin D × Bool) ⊕ (Fin e.count × (Fin D × Bool)) ⊕ Σ a, (e.net a).Edge) :=
  ⟨rfl, rfl⟩

/-- Each profile realizes the sum over all ordered words with that histogram. -/
theorem profile_value (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ)
    (first : Fin D × Bool) (x : Ports (fun _ : Fin D × Bool => j*m)) :
    (e.profile j p).value (e.profileTables j p first) x =
      ∑ word : Fin j → Fin e.count with Profile.histogram word = p,
        ∏ i, (e.net (word i)).value (e.table (word i)) (Profile.externalBlock x i) :=
  Profile.network_value e.net antipodalPosition terminal_ball p first e.table x

/-- Summing the profile contractions gives exactly the widened antipodal tensor. -/
theorem profile_sum (e : PaidIdentity K D m) (j : ℕ) (first : Fin D × Bool)
    (x : Ports (fun _ : Fin D × Bool => j*m)) :
    (∑ p ∈ Finset.univ.image (@Profile.histogram e.count j),
      (e.profile j p).value (e.profileTables j p first) x) = antipodalTensor K D (j*m) x := by
  classical
  simp_rw [e.profile_value]
  rw [Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi)]
  rw [antipodalTensor_bundle]
  simp_rw [e.identity, Fintype.prod_sum]
  rfl

/-- Definition 3.1's strict saving fraction is fixed before selecting either the
number of copies or a histogram. All selector and feeder cables are counted. -/
theorem profile_uniform_saving (e : PaidIdentity K D m) (hD : 0 < D) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ j (p : Fin e.count → ℕ), (∑ a, p a) = j →
      (e.profile j p).cost ≤ (1-ν) * (2*D*m*j) := by
  have hd : 0 < 2*(D:ℝ)*m := by positivity
  let ν := 1 - (e.cap + 2*D*(Nat.clog 2 e.count : ℝ)) / (2*D*m)
  refine ⟨ν, sub_pos.mpr ((div_lt_one hd).mpr e.strict), ?_⟩
  intro j p hp
  have h := Profile.network_cost_le e.net antipodalPosition terminal_ball e.placed j p hp e.cap e.cost_le
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat] at h
  calc
    _ ≤ j * (e.cap + (D:ℝ) * 2 * Nat.clog 2 e.count) := h
    _ = _ := by dsimp [ν]; field_simp; ring

end Crossing.PaidIdentity

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingDescent

/-!
# Scalar fields of a finite shortening identity

The local arrays of a fixed shortening use only finitely many constants.
The network identity is a finite collection of integral polynomial relations
in these entries. Thus it descends to their field of definition, and good
reductions of a number-field tuple preserve its original widths and sites.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.PaidIdentity

open MvPolynomial
open scoped Classical BigOperators

variable {D m : ℕ} {K : Type*} [Field K]

/-- A local table address, comprising a term, a site, and the visible bit words. -/
abbrev Entry (e : PaidIdentity K D m) :=
  Σ a : Fin e.count, Σ v : (e.net a).Site,
    (∀ c : {c : (e.net a).Edge // (e.net a).src c = v ∨ (e.net a).dst c = v},
      Fin ((e.net a).width c.val) → Bool) ×
    (∀ _ : {p : Fin D × Bool // (e.net a).attach p = v}, Fin m → Bool)

/-- Look up the old field entry at a local address. -/
def entry (e : PaidIdentity K D m) (i : e.Entry) : K :=
  e.table i.1 i.2.1 i.2.2.1 i.2.2.2

/-- Substitute indeterminates for all local table entries. -/
private noncomputable def symbols (e : PaidIdentity K D m) (a : Fin e.count) :
    (e.net a).Tables (MvPolynomial e.Entry ℤ) :=
  fun v y x => X ⟨a, v, y, x⟩

private theorem eval_symbols (e : PaidIdentity K D m) {L : Type*} [Field L]
    (y : e.Entry → L) (a : Fin e.count) (x : Ports (fun _ : Fin D × Bool => m)) :
    eval₂Hom (Int.castRingHom L) y ((e.net a).value (e.symbols a) x) =
      (e.net a).value (fun v c p => y ⟨a, v, c, p⟩) x := by
  simp only [Network.value, Network.read, symbols, map_sum, map_prod, eval₂Hom_X']

/-- Any tuple preserving the integral relations of the table entries gives an
exact shortening with the same placements, widths and selector cost. -/
noncomputable def specialize {L : Type*} [Field L] (e : PaidIdentity K D m) (y : e.Entry → L)
    (h : ∀ q : MvPolynomial e.Entry ℤ,
      eval₂Hom (Int.castRingHom K) e.entry q = 0 → eval₂Hom (Int.castRingHom L) y q = 0) :
    PaidIdentity L D m where
  count := e.count
  net := e.net
  table a v c p := y ⟨a, v, c, p⟩
  placed := e.placed
  cap := e.cap
  cost_le := e.cost_le
  strict := e.strict
  identity x := by
    let b : ℤ := if ∀ i : Fin D, x (i, false) = x (i, true) then 1 else 0
    have hbK : (Int.castRingHom K) b = antipodalTensor K D m x := by
      simp [b, antipodalTensor, apply_ite]
    have hbL : (Int.castRingHom L) b = antipodalTensor L D m x := by
      simp [b, antipodalTensor, apply_ite]
    let q := C b - ∑ a, (e.net a).value (e.symbols a) x
    have hq : eval₂Hom (Int.castRingHom K) e.entry q = 0 := by
      rw [show q = _ from rfl, map_sub, eval₂Hom_C, map_sum, hbK]
      simp_rw [e.eval_symbols]
      exact sub_eq_zero.mpr (e.identity x)
    have hr := h q hq
    rw [show q = _ from rfl, map_sub, eval₂Hom_C, map_sum, hbL] at hr
    simp_rw [e.eval_symbols] at hr
    exact sub_eq_zero.mp hr

/-- The field generated over the chosen base by the finitely many table entries. -/
noncomputable def entryField (k : Type*) [Field k] [Algebra k K] (e : PaidIdentity K D m) :
    IntermediateField k K := IntermediateField.adjoin k (Set.range e.entry)

/-- For an algebraic extension, the field of the local tables has finite degree. -/
theorem finite_entryField (k : Type*) [Field k] [Algebra k K] [Algebra.IsAlgebraic k K]
    (e : PaidIdentity K D m) : FiniteDimensional k (e.entryField k) :=
  IntermediateField.finiteDimensional_adjoin
    (fun z _ => Algebra.IsIntegral.isIntegral (R := k) z)

/-- The exact finite identity is already defined over its field of entries. -/
noncomputable def descend (k : Type*) [Field k] [Algebra k K] (e : PaidIdentity K D m) :
    PaidIdentity (e.entryField k) D m := by
  let y (i : e.Entry) : e.entryField k :=
    ⟨e.entry i, IntermediateField.subset_adjoin k _ (Set.mem_range_self i)⟩
  refine e.specialize y fun q hq => ?_
  apply Subtype.val_injective
  let f := (e.entryField k).subtype
  change f (eval₂Hom (Int.castRingHom _) y q) = f 0
  rw [map_zero, map_eval₂Hom]
  exact hq

/-- In positive characteristic all the shortening entries lie in one finite field. -/
theorem finiteField_identity (k : Type*) [Field k] [Finite k] [Algebra k K]
    [Algebra.IsAlgebraic k K] (e : PaidIdentity K D m) :
    Finite (e.entryField k) ∧ Nonempty (PaidIdentity (e.entryField k) D m) := by
  let := e.finite_entryField k
  exact ⟨Module.finite_of_finite k, ⟨e.descend k⟩⟩

universe u

/-- For a fixed characteristic-zero shortening, all but finitely many rational
primes admit an exact shortening on the same terminal dimensions over a finite
field whose degree is bounded independently of the prime. -/
theorem goodReduction {K : Type u} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (e : PaidIdentity K D m) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ B : ℕ, ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ d →
      ∃ (E : Type u) (_ : Field E) (_ : CharP E p) (_ : Finite E),
        Nat.card E ≤ p ^ B ∧ Nonempty (PaidIdentity E D m) := by
  let F := e.entryField ℚ
  let : FiniteDimensional ℚ F := e.finite_entryField ℚ
  let : NumberField F := {}
  let f := e.descend ℚ
  obtain ⟨d, hd, hr⟩ := Specialization.exists_good_reduction F f.entry ∅ (by simp)
  refine ⟨d, hd, Module.finrank ℚ F, ?_⟩
  intro p hp hpd
  obtain ⟨E, _, _, _, y, hcard, hrel, _⟩ := hr p hp hpd
  exact ⟨E, inferInstance, inferInstance, inferInstance, hcard, ⟨f.specialize y hrel⟩⟩

end Crossing.PaidIdentity

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenNetworkIntervals

/-!
# Splitting charged cables into consecutive intervals

A prefix cut introduces two cables with the same endpoints. The local tables
recover the old bit word in its original order. Such cuts can be iterated
before choosing the groups to match, without changing the tensor or the
charged length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (firstWidth : N.Edge → ℕ)

/-- Keep the prefix and suffix of each cable on separate parallel cables. -/
def intervals : Network D P bits where
  Site := N.Site
  Edge := N.Edge ⊕ N.Edge
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim N.src N.src
  dst := Sum.elim N.dst N.dst
  width := Sum.elim firstWidth fun e => N.width e - firstWidth e
  attach := N.attach
  position := N.position
  in_ball := N.in_ball

private def splitBit {a n : ℕ} (h : a ≤ n) : Fin n ≃ Fin a ⊕ Fin (n-a) :=
  (finCongr (Nat.add_sub_of_le h).symm).trans finSumFinEquiv.symm

variable {R : Type*}

/-- The new local tables concatenate the two intervals in their original order. -/
def intervalTables (h : ∀ e, firstWidth e ≤ N.width e) (table : N.Tables R) :
    (N.intervals firstWidth).Tables R := fun v a x =>
  table v (fun e k => Sum.elim (a ⟨.inl e.val, e.property⟩) (a ⟨.inr e.val, e.property⟩)
    (splitBit (h e.val) k)) x

private def intervalEquiv (h : ∀ e, firstWidth e ≤ N.width e) :
    (N.intervals firstWidth).Assignment ≃ N.Assignment where
  toFun a e k := Sum.elim (a (.inl e)) (a (.inr e)) (splitBit (h e) k)
  invFun a := fun
    | .inl e, k => a e ((splitBit (h e)).symm (.inl k))
    | .inr e, k => a e ((splitBit (h e)).symm (.inr k))
  left_inv a := by funext e k; cases e <;> simp only [Equiv.apply_symm_apply] <;> rfl
  right_inv a := by
    funext e k
    let split := splitBit (h e)
    have atPart (i : Fin (firstWidth e) ⊕ Fin (N.width e - firstWidth e)) :
        Sum.elim (fun z => a e (split.symm (.inl z))) (fun z => a e (split.symm (.inr z))) i =
          a e (split.symm i) := by cases i <;> rfl
    exact (atPart (split k)).trans (congrArg (a e) (split.symm_apply_apply k))

/-- The two intervals describe exactly one original cable assignment. -/
theorem value_intervals [CommSemiring R] (h : ∀ e, firstWidth e ≤ N.width e)
    (table : N.Tables R) (x : Ports bits) :
    (N.intervals firstWidth).value (N.intervalTables firstWidth h table) x = N.value table x := by
  unfold value
  exact Fintype.sum_equiv (N.intervalEquiv firstWidth h) _ _ fun _ => rfl

/-- Splitting widths preserves their total width-weighted length. -/
theorem cost_intervals (h : ∀ e, firstWidth e ≤ N.width e) :
    (N.intervals firstWidth).cost = N.cost := by
  unfold cost
  dsimp (config := { instances := true }) only [intervals]
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Sum.elim_inl, Sum.elim_inr, Nat.cast_sub (h e)]
  ring

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzMinkowski

/-!
# Minkowski reduction for the quaternion tiles

The integral quaternion basis has covolume 24 in row-major matrix coordinates.
Right multiplication by a special linear matrix preserves that covolume.
Minkowski's convex body theorem therefore puts a nonzero integral quaternion
translate inside a single bounded box independently of the translating matrix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix MeasureTheory MeasureTheory.Measure Set

/-- For every determinant-one matrix a nonzero integral quaternion translates into the cube
of radius three. This is the bounded-set assertion on page 15 of the manuscript. -/
theorem exists_bounded_translate (g : Mat) (hg : g.det = 1) :
    ∃ x : Order, x ≠ 0 ∧ ∀ i j, |(split x*g) i j| ≤ 3 := by
  classical
  let b := Pi.basisFun ℝ (Fin 4)
  let A := (rightMatrix g).toLin'
  let box := Icc (fun _ : Fin 4 => (-3 : ℝ)) (fun _ => 3)
  have hdet : A.det = 24 := by simp [A, LinearMap.det_toLin', det_rightMatrix,hg]
  have hD : volume (ZSpan.fundamentalDomain b) ≤ 1 := by
    calc
      _ ≤ volume (Icc (fun _ : Fin 4 => (0 : ℝ)) (fun _ => 1)) := by
        apply measure_mono
        intro v hv
        have h (i : Fin 4) : 0 ≤ v i ∧ v i < 1 := hv i
        exact ⟨fun i => (h i).1,fun i => (h i).2.le⟩
      _ = 1 := by simp [Real.volume_Icc_pi]
  have hbox : volume box = 1296 := by norm_num [box,Real.volume_Icc_pi,Fin.prod_univ_four]
  have hvol : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin 4 → ℝ) <
      volume (A ⁻¹' box) := by
    rw [Measure.addHaar_preimage_linearMap volume (hdet ▸ by norm_num),hdet,hbox]
    apply lt_of_le_of_lt (mul_le_mul_left hD _)
    rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
    norm_num [Module.finrank_pi, ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal]
  have hs : ∀ x ∈ A ⁻¹' box, -x ∈ A ⁻¹' box := by
    intro x hx
    change (fun _ : Fin 4 => (-3:ℝ)) ≤ A x ∧ A x ≤ (fun _ => 3) at hx
    change (fun _ : Fin 4 => (-3:ℝ)) ≤ A (-x) ∧ A (-x) ≤ (fun _ => 3)
    rw [map_neg]
    exact ⟨fun i => neg_le_neg (hx.2 i), fun i => by simpa using neg_le_neg (hx.1 i)⟩
  have hc : Convex ℝ (A ⁻¹' box) := (convex_Icc _ _).linear_preimage A
  have : Countable (Submodule.span ℤ (range b)).toAddSubgroup := by
    change Countable (Submodule.span ℤ (range b))
    infer_instance
  obtain ⟨v,hv,hin⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) hs hc hvol
  have hz (i : Fin 4) : ∃ z : ℤ, (z : ℝ) = v.val i :=
    ((Pi.basisFun ℝ (Fin 4)).mem_span_iff_repr_mem ℤ _).mp v.property i
  choose f hf using hz
  let x : Order := ⟨f 0,f 1,f 2,f 3⟩
  have he : ![(x.re:ℝ),x.imI,x.imJ,x.imK] = v.val := by
    funext i; fin_cases i <;> exact hf _
  refine ⟨x,?_,?_⟩
  · intro hx
    apply hv
    apply Subtype.ext
    rw [← he,hx]
    funext i; fin_cases i <;> simp
  · have hcoord := rightMatrix_coordinates g x
    rw [he] at hcoord
    change A v.val ∈ box at hin
    change (rightMatrix g).mulVec v.val ∈ box at hin
    rw [hcoord] at hin
    intro i j
    fin_cases i <;> fin_cases j
    · exact abs_le.mpr ⟨hin.1 0,hin.2 0⟩
    · exact abs_le.mpr ⟨hin.1 1,hin.2 1⟩
    · exact abs_le.mpr ⟨hin.1 2,hin.2 2⟩
    · exact abs_le.mpr ⟨hin.1 3,hin.2 3⟩

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverHeckeRotation

/-!
# The quaternion rotation in the frame correspondence

The norm-one quaternion `(-5+2k)/7` is a member of a diagonal conjugate of
the real rotation group. Niven's theorem rules out a rational rotation
angle, so any closed subgroup containing it contains the entire circle.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open Matrix Set Filter Real
open scoped Matrix Topology

/-- The real frame group before dividing out its central sign. -/
abbrev SL := SpecialLinearGroup (Fin 2) ℝ

/-- Rotations in the coordinates of the real splitting of the quaternion order. -/
noncomputable def rotation (t : ℝ) : SL :=
  ⟨!![cos t, √3 * sin t; -sin t / √3, cos t], by
    have h : √(3:ℝ) ≠ 0 := by positivity
    simp [det_fin_two]; field_simp; nlinarith [sin_sq_add_cos_sq t]⟩

/-- The elliptic generator of §5.2, given by its angle in the rotation group. -/
noncomputable def elliptic : SL := rotation (arccos (-5/7))

private theorem sqrt_three_sq : (√(3:ℝ))^2 = 3 := sq_sqrt (by norm_num)
private theorem sqrt_two_sq : (√(2:ℝ))^2 = 2 := sq_sqrt (by norm_num)

private theorem sin_angle : sin (arccos (-5/7)) = (2*√2) * √3 / 7 := by
  rw [sin_arccos]
  have h : 0 ≤ ((2*√(2:ℝ)) * √3 / 7) := by positivity
  apply (sq_eq_sq₀ (sqrt_nonneg _) h).mp
  rw [sq_sqrt (by norm_num)]
  ring_nf; rw [sqrt_two_sq, sqrt_three_sq]; norm_num

/-- Seven times the elliptic generator is exactly the integral matrix of `-5+2k`. -/
theorem elliptic_numerator : (7 : ℝ) • (elliptic : Mat) = split ⟨-5,0,0,2⟩ := by
  have h : √(3:ℝ) ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [elliptic, rotation, split, cos_arccos (by norm_num : (-1:ℝ) ≤ -5/7)
      (by norm_num : (-5:ℝ)/7 ≤ 1), sin_angle] <;>
    field_simp
  ring_nf
  exact sqrt_three_sq

/-- Angle addition is matrix multiplication. -/
theorem rotation_add (s t : ℝ) : rotation (s+t) = rotation s * rotation t := by
  have h : √(3:ℝ) ≠ 0 := by positivity
  apply Subtype.ext
  change (rotation (s+t) : Mat) = (rotation s : Mat) * (rotation t : Mat)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, cos_add, sin_add, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- Rotation through a full turn is the identity. -/
theorem rotation_two_pi : rotation (2*π) = 1 := by
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotation]

/-- Rotation through zero is the identity. -/
theorem rotation_zero : rotation 0 = 1 := by
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotation]

/-- Reversing the angle inverts the rotation. -/
theorem rotation_neg (t : ℝ) : rotation (-t) = (rotation t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← rotation_add, neg_add_cancel, rotation_zero]

/-- The frame rotation depends continuously on its real angle. -/
theorem continuous_rotation : Continuous rotation := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

private theorem irrational_angle : Irrational (arccos (-5/7) / (2*π)) := by
  rintro ⟨q,hq⟩
  have hx : cos (arccos (-5/7)) = -5/7 := cos_arccos (by norm_num) (by norm_num)
  have hy : arccos (-5/7) = ((2*q : ℚ):ℝ) * π := by
    push_cast
    rw [eq_div_iff (by positivity : (2*π:ℝ)≠0)] at hq
    linarith
  have nv := niven ⟨2*q,hy⟩ ⟨-5/7, by simpa using hx⟩
  rw [hx] at nv
  norm_num at nv

/-- Every closed subgroup of the real frame group containing the quaternion contains
all the rotations fixing its center. -/
theorem all_rotation_mem {H : Subgroup SL} (hclosed : IsClosed (H : Set SL))
    (hz : elliptic ∈ H) (t : ℝ) : rotation t ∈ H := by
  let angles : AddSubgroup ℝ :=
    { carrier := rotation ⁻¹' H
      zero_mem' := by change rotation 0 ∈ H; rw [rotation_zero]; exact H.one_mem
      add_mem' := fun {a b} ha hb => by
        change rotation (a+b) ∈ H; rw [rotation_add]; exact H.mul_mem ha hb
      neg_mem' := fun {a} ha => by change rotation (-a) ∈ H; rw [rotation_neg]; exact H.inv_mem ha }
  have hpair : AddSubgroup.closure {arccos (-5/7), 2*π} ≤ angles := by
    apply (AddSubgroup.closure_le _).mpr
    apply Set.pair_subset_iff.mpr
    refine ⟨hz, ?_⟩
    change rotation (2*π) ∈ H
    rw [rotation_two_pi]; exact H.one_mem
  have hd := (dense_addSubgroupClosure_pair_iff.mpr irrational_angle).mono hpair
  have ht := hd t
  change t ∈ closure (rotation ⁻¹' (H : Set SL)) at ht
  rwa [(hclosed.preimage continuous_rotation).closure_eq] at ht

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckTower

/-!
# Deck residues in the product cover

This specializes the finite-group histogram and deterministic-choice
calculation to the actual quaternion congruence quotients. In the stable
range, one product-tile residue has exactly `7^(3*q)` children.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- The deck group is finite by its faithful four-coordinate representation. -/
noncomputable instance deckFintype (l : ℕ) : Fintype (Deck l) := by
  let e := QuaternionAlgebra.equivProd (2 : ZMod (7^l)) 0 3
  let f (x : Deck l) := e (deckAddress l x).val
  have hi : Function.Injective f :=
    e.injective.comp (Units.val_injective.comp (deckAddress_injective l))
  let := Finite.of_injective f hi
  exact Fintype.ofFinite _

/-- Equality of product residue labels is decidable. -/
noncomputable instance deckDecidableEq (l : ℕ) : DecidableEq (Deck l) := Classical.decEq _

private theorem quotientMap_gamma_antitone {d l : ℕ} (h : d ≤ l) : gamma l ≤ gamma d := by
  induction l, h using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih => exact (gamma_next l).trans ih

/-- Reduction of a tile address to a shallower congruence cover. -/
def deckReduction {d l : ℕ} (h : d ≤ l) : Deck l →* Deck d :=
  QuotientGroup.map _ _ (MonoidHom.id _) (fun _ hx => quotientMap_gamma_antitone h hx)

/-- Every shallower tile has a lift to the deeper cover. -/
theorem deckReduction_surjective {d l : ℕ} (h : d ≤ l) :
    Function.Surjective (deckReduction h) :=
  QuotientGroup.map_surjective_of_surjective _ _ _ QuotientGroup.mk_surjective _

/-- Simultaneous reduction in all surface factors of the product host. -/
def productReduction (q : ℕ) {d l : ℕ} (h : d ≤ l) :
    (Fin q → Deck l) →* (Fin q → Deck d) :=
  MonoidHom.piMap (fun _ => deckReduction h)

/-- All product-tile residues lift independently in every factor. -/
theorem productReduction_surjective (q : ℕ) {d l : ℕ} (h : d ≤ l) :
    Function.Surjective (productReduction q h) :=
  Function.Surjective.piMap (fun _ => deckReduction_surjective h)

/-- The manuscript's conditional deck-translation identity for its actual
product cover, including its kernel-order denominator. -/
theorem deck_residue_correlation (q : ℕ) {d l : ℕ} (h : d ≤ l)
    (a b : (Fin q → Deck l) → ℚ) (c : Fin q → Deck d) :
    let π := productReduction q h
    CoverDeck.residueMean π (fun t => ∑ x, a (t*x)*b x) c =
      (∑ v, CoverDeck.histogram π a (c*v)*CoverDeck.histogram π b v) /
        (CoverDeck.fiber π 1).card :=
  CoverDeck.residueMean_correlation _ (productReduction_surjective q h) a b c

private theorem reduction_comp (q : ℕ) {e d l : ℕ} (he : e ≤ d) (hd : d ≤ l) :
    (productReduction q he) ∘ (productReduction q hd) = productReduction q (he.trans hd) := by
  funext x i
  change deckReduction he (deckReduction hd (x i)) = deckReduction (he.trans hd) (x i)
  obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective ((gamma l).subgroupOf (gamma 1)) (x i)
  rw [← ha]
  rfl

/-- The deterministic digit decision on p. 21 for the product tower: choosing
the first minimizing child in a supplied address ordering keeps the parent's
conditional expectation bound. -/
theorem choose_product_digit {B : Type*} [Fintype B] (q d l : ℕ) (hd : d+1 ≤ l)
    (prior candidate : B → (Fin q → Deck l) → ℚ) (mean : B → ℚ)
    (c : Fin q → Deck d) (children : List (Fin q → Deck (d+1)))
    (hchildren : ∀ v, v ∈ children ↔ productReduction q (Nat.le_succ d) v = c) :
    let π := productReduction q hd
    ∃ v, CoverDeck.chooseResidue (CoverDeck.conditionalScore π prior candidate mean) children =
        some v ∧ productReduction q (Nat.le_succ d) v = c ∧
      CoverDeck.residueMean π (CoverDeck.increment prior candidate mean) v ≤
        CoverDeck.residueMean (productReduction q ((Nat.le_succ d).trans hd))
          (CoverDeck.increment prior candidate mean) c := by
  have h := CoverDeck.chooseResidue_le_parent (productReduction q hd)
    (productReduction_surjective q hd) (productReduction q (Nat.le_succ d))
    (productReduction_surjective q (Nat.le_succ d)) prior candidate mean c children hchildren
  rwa [reduction_comp] at h

/-- From depth two onwards, every product residue has exactly the fixed
number of children stated in Lemma 5.3. -/
theorem product_children_card (q d : ℕ) (c : Fin q → Deck (d+2)) :
    (CoverDeck.fiber (productReduction q (show d+2 ≤ d+3 by omega)) c).card = 7^(3*q) := by
  let π := productReduction q (show d+2 ≤ d+3 by omega)
  have hs := productReduction_surjective q (show d+2 ≤ d+3 by omega)
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := π) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  change Finset.univ.card = ∑ v, (CoverDeck.fiber π v).card at hsum
  simp_rw [CoverDeck.fiber_card_eq_kernel π hs] at hsum
  simp only [Finset.card_univ,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Fintype.card_fun,
    Fintype.card_fin,← Nat.card_eq_fintype_card (α := Deck _),deck_card] at hsum
  have hg : tileCount (d+3) = (7^3)*tileCount (d+2) := by
    rw [tileCount_eq (d+1),tileCount_eq d,pow_succ]; ring
  rw [hg,mul_pow,← pow_mul] at hsum
  rw [CoverDeck.fiber_card_eq_kernel π hs c]
  have hp : 0 < tileCount (d+2)^q := by
    rw [tileCount_eq]; exact pow_pos (Nat.mul_pos (by positivity) tileCount_two_bounds.1) _
  exact Nat.mul_right_cancel hp ((mul_comm _ _).trans hsum.symm)

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckRouting

/-!
# Routing by tile addresses in the quaternion congruence covers

The symmetric set of generators consists of fixed lifts at depths one, two
and three, together with their inverses. To reach a given tile we correct its
residue one layer at a time. At all depths from two on, three quadratic-length
words, one per imaginary coordinate, suffice. This proves the cubic diameter
bound of Lemma 5.1 in the actual deck group.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- A fixed lift of a first-layer residue in the image of the leading map. -/
noncomputable def liftFirst (r : (leading 0).range) : gamma 1 :=
  ((leading 0).rangeRestrict_surjective r).choose

/-- A fixed lift of a residue at depth two or three. -/
noncomputable def liftBase (d : Fin 2) (r : Layer) : gamma (d.val+2) :=
  (leading_surj d.val (Multiplicative.ofAdd r)).choose

private noncomputable def seeds : Finset Orderˣ := by
  classical
  exact (Finset.univ.image (fun r => (liftFirst r).val)) ∪
    Finset.univ.image (fun p : Fin 2 × Layer => (liftBase p.1 p.2).val)

/-- A symmetric finite subset of the level-one quaternion group, independent
of the depth at which it will be used. -/
noncomputable def routingGenerators : Finset Orderˣ := by
  classical
  exact seeds ∪ seeds.image (·⁻¹)

/-- The routing alphabet is closed under reversing a step. -/
theorem routingGenerators_inv (s : Orderˣ) (hs : s ∈ routingGenerators) :
    s⁻¹ ∈ routingGenerators := by
  classical
  rcases Finset.mem_union.mp hs with h | h
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_union_left _ (by simpa using ht)

/-- Every routing letter acts on all levels of the congruence cover. -/
theorem routingGenerators_mem (s : Orderˣ) (hs : s ∈ routingGenerators) : s ∈ gamma 1 := by
  classical
  have base (t : Orderˣ) (ht : t ∈ seeds) : t ∈ gamma 1 := by
    rcases Finset.mem_union.mp ht with h | h
    · obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp h
      exact (liftFirst r).property
    · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
      exact gamma_le_one (p.1.val+1) (liftBase p.1 p.2).property
  rcases Finset.mem_union.mp hs with h | h
  · exact base _ h
  · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
    exact (gamma 1).inv_mem (base _ ht)

private theorem base_words (d : ℕ) (hd : d ≤ 1) (i : Fin 3) (t : ZMod 7) :
    ∃ x : gamma (d+2), x.val ∈ routingGenerators ∧ (leading (d+1) x).toAdd = axis i t := by
  classical
  let k : Fin 2 := ⟨d, by omega⟩
  let r := axis i t
  refine ⟨liftBase k r, Finset.mem_union_left _ (Finset.mem_union_right _ ?_), ?_⟩
  · exact Finset.mem_image.mpr ⟨(k,r), Finset.mem_univ _, rfl⟩
  · exact congrArg Multiplicative.toAdd (leading_surj d (.ofAdd r)).choose_spec

private theorem correct_first (g : gamma 1) :
    ∃ s : Orderˣ, HasWord routingGenerators 1 s ∧ s⁻¹*g.val ∈ gamma 2 := by
  classical
  let r := (leading 0).rangeRestrict g
  let s := liftFirst r
  have h : leading 0 s = leading 0 g :=
    congrArg Subtype.val ((leading 0).rangeRestrict_surjective r).choose_spec
  have hn := ((leading 0).eq_iff.mp h.symm)
  rw [leading_kernel] at hn
  refine ⟨s.val, HasWord.single (Finset.mem_union_left _ (Finset.mem_union_left _ ?_)), hn⟩
  exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩

private theorem correct_layer (d : ℕ) (g : gamma (d+2)) :
    ∃ x : gamma (d+2), HasWord routingGenerators (3*(d+1)^2) x.val ∧
      x.val⁻¹ * g.val ∈ gamma (d+3) := by
  let r := (leading (d+1) g).toAdd
  obtain ⟨a,ha,la⟩ := axis_word _ routingGenerators_inv base_words d 0 r.1
  obtain ⟨b,hb,lb⟩ := axis_word _ routingGenerators_inv base_words d 1 r.2.1
  obtain ⟨c,hc,lc⟩ := axis_word _ routingGenerators_inv base_words d 2 r.2.2
  refine ⟨a*b*c, ?_, ?_⟩
  · exact ((ha.mul hb).mul hc).mono (by omega)
  · have he : leading (d+1) g = leading (d+1) (a*b*c) := by
      apply Multiplicative.toAdd.injective
      simp only [(leading (d+1)).map_mul]
      change r = ((leading (d+1) a).toAdd + (leading (d+1) b).toAdd) +
        (leading (d+1) c).toAdd
      rw [la,lb,lc]
      simp [axis]
    have h := (leading (d+1)).eq_iff.mp he
    rw [leading_kernel] at h
    exact h

/-- Successive residue corrections produce a word whose product represents the
given element modulo `Γ(d+2)`, of length at most `1 + 3*d^3`. -/
theorem routing_word (d : ℕ) (g : gamma 1) :
    ∃ x : Orderˣ, HasWord routingGenerators (1+3*d^3) x ∧ x⁻¹*g.val ∈ gamma (d+2) := by
  induction d with
  | zero => simpa using correct_first g
  | succ d ih =>
    obtain ⟨x,hx,hr⟩ := ih
    let r : gamma (d+2) := ⟨x⁻¹*g.val,hr⟩
    obtain ⟨y,hy,hs⟩ := correct_layer d r
    have hb : 1 + 3*d^3 + 3*(d+1)^2 ≤ 1 + 3*(d+1)^3 := calc
      _ ≤ 1 + 3*d^3 + 3*(d+1)^2 + (6*d^2+3*d) := Nat.le_add_right ..
      _ = _ := by ring
    refine ⟨x*y.val, (hx.mul hy).mono hb, ?_⟩
    simpa only [mul_inv_rev,mul_assoc] using hs

private theorem lift_word (w : List Orderˣ) (hw : ∀ s ∈ w, s ∈ routingGenerators) :
    ∃ l : List (gamma 1), (∀ s ∈ l, s.val ∈ routingGenerators) ∧
      l.length = w.length ∧ l.prod.val = w.prod := by
  induction w with
  | nil => exact ⟨[], by simp, rfl, rfl⟩
  | cons s w ih =>
    have hs := hw s List.mem_cons_self
    obtain ⟨l,hl,ll,pl⟩ := ih fun t ht => hw _ (List.mem_cons_of_mem s ht)
    refine ⟨(⟨s, routingGenerators_mem s hs⟩ : gamma 1) :: l, ?_, by simp [ll], ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | h
      · exact hs
      · exact hl _ h
    · simp only [List.prod_cons, Subgroup.coe_mul,pl]

/-- Lemma 5.1, the diameter bound in the actual deck quotient. Starting at any
tile, right multiplication by at most `1 + 3*d^3` generators reaches any other
tile at level `d+2`. The same fixed symmetric alphabet serves every level. -/
theorem deck_diameter (d : ℕ) (start target : Deck (d+2)) :
    ∃ w : List (gamma 1), (∀ s ∈ w, s.val ∈ routingGenerators) ∧
      w.length ≤ 1+3*d^3 ∧ start * (w.prod : Deck (d+2)) = target := by
  let Q := QuotientGroup.mk' ((gamma (d+2)).subgroupOf (gamma 1))
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective ((gamma (d+2)).subgroupOf (gamma 1))
    (start⁻¹ * target)
  obtain ⟨x,⟨w,hw,lw,rfl⟩,h⟩ := routing_word d g
  obtain ⟨v,hv,lv,pv⟩ := lift_word w hw
  refine ⟨v,hv,lv ▸ lw,?_⟩
  have he : Q g = Q v.prod := by
    apply Q.eq_iff.mpr
    rw [QuotientGroup.ker_mk']
    change v.prod.val⁻¹*g.val ∈ gamma (d+2)
    rwa [pv]
  change start * Q v.prod = target
  rw [← he,hg,mul_inv_cancel_left]

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochSegments

/-!
# Oriented midpoint segments in the product host

Normalize each factor speed by the full product distance. The resulting
tangent vector has norm one by the product metric formula and yields both
original endpoints at times `±dist/2`. Factors of speed zero need no angular
choice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

variable {I : Type*} [Fintype I]

/-- A factor with scalar speed follows its unit direction at exactly that speed,
including when the speed is zero. -/
theorem factor_speed (u : ℂ) (hu : ‖u‖ = 1) {m : ℝ} (hm : 0 ≤ m) (t : ℝ) :
    tangentLine (unitDirection (m • u)) (t * ‖m • u‖) = tangentLine u (t*m) := by
  have hn : ‖m • u‖ = m := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hm,hu,mul_one]
  rw [hn]
  rcases eq_or_lt_of_le hm with h | h
  · simp [← h, tangentLine]
  · have hne : m • u ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact h)
    rw [unitDirection, ite_eq_right hne, hn, smul_smul, inv_mul_cancel₀ h.ne',one_smul]

/-- Every positive-length product segment admits exactly the oriented
midpoint presentation used by the motion and matching steps. -/
theorem exists_product_midpoint_line (a b : HyperbolicHost I) (hab : a ≠ b) :
    ∃ (c : HyperbolicHost I) (v : PiLp 2 fun _ : I => ℂ), ‖v‖ = 1 ∧
      shiftTo c (productLine v (-(dist a b / 2))) = a ∧
      shiftTo c (productLine v (dist a b / 2)) = b := by
  let R := dist a b
  have hR : 0 < R := dist_pos.mpr hab
  let d (i : I) := dist (a i) (b i)
  have hd (i : I) : 0 ≤ d i := dist_nonneg
  let speed (i : I) := d i / R
  have hs (i : I) : 0 ≤ speed i := div_nonneg (hd _) hR.le
  choose c u hu ha hb using (fun i => exists_factor_midpoint_line (a i) (b i))
  let v : PiLp 2 (fun _ : I => ℂ) := WithLp.toLp 2 fun i => speed i • u i
  have hnorm (i : I) : ‖v i‖ = speed i := by
    change ‖speed i • u i‖ = speed i
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hs i),hu,mul_one]
  have hscaled (i : I) : R/2 * speed i = d i/2 := by dsimp [speed]; field_simp
  refine ⟨WithLp.toLp 2 c, v, ?_, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [hnorm, speed, div_pow]
    rw [← Finset.sum_div, ← host_dist_sq a b, div_self (pow_ne_zero _ hR.ne'), one_pow]
  · ext1 i
    change shiftFactor (c i) (tangentLine (unitDirection (speed i • u i))
      (-(R/2) * ‖speed i • u i‖)) = a i
    rw [factor_speed _ (hu i) (hs i), neg_mul, hscaled]
    exact ha i
  · ext1 i
    change shiftFactor (c i) (tangentLine (unitDirection (speed i • u i))
      ((R/2) * ‖speed i • u i‖)) = b i
    rw [factor_speed _ (hu i) (hs i), hscaled]
    exact hb i

end Epoch

end BorderVNP
end Computability
end OAI

end
