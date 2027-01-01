module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0211
public import OAI.Computability.BorderVNP.PlaneProof.S0102
public import OAI.Computability.BorderVNP.PlaneProof.S0170
public import OAI.Computability.BorderVNP.PlaneProof.S0109
public import OAI.Computability.BorderVNP.PlaneProof.S0019
public import OAI.Computability.BorderVNP.PlaneProof.S0204
public import OAI.Computability.BorderVNP.PlaneProof.S0195
public import OAI.Computability.BorderVNP.PlaneProof.S0205

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedGridBatch

/-! # Placement of the polynomial query batch on the public congruence-cover grid

The ports are numbered in query-major order. The public cell list, neighbor cables,
widths, and port attachments depend on the integers in the batch and the host, while
the realized coefficient-query computation is retained in the private cell tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)

/-- The same fine tensor in the ambient dimension of the host. Physical cell
coordinates are supplied by the routing construction. -/
abbrev inDimension (D' : ℕ) : Network D' P bits where
  Site := N.Site
  Edge := N.Edge
  finiteSite := N.finiteSite
  finiteEdge := N.finiteEdge
  src := N.src
  dst := N.dst
  width := N.width
  attach := N.attach
  position _ := 0
  in_ball _ := by simp

end Crossing.Network

namespace Packing.DeckGrid

open BorderVNP.Cover BorderVNP.ParseBatch BorderVNP.ParseBatchVerifier
open VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork MvPolynomial
open scoped Classical

/-- The degree-three network budget from Lemma 2.3. -/
def batchVolume (m r : ℕ) := 180000000*(m*r)*(Nat.clog 2 (2*m*r)+3)^3

private theorem filterCardEq {α : Type*} (f g : Fintype α) {p q : α → Prop}
    (dp : DecidablePred p) (dq : DecidablePred q) (eq : ∀ a, p a ↔ q a) :
    (@Finset.filter α p dp (@Finset.univ α f)).card = (@Finset.filter α q dq (@Finset.univ α g)).card := by
  congr 1
  ext a
  simp [eq]

/-- Actual public layout for the polynomial batch on the product of congruence covers.
The `r*m` leaf ordinals are consecutive within each query. -/
noncomputable def batchGrid {D : ℕ} (q depth m r : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    Crossing.Network D (Fin r × Fin m) (fun _ => 1) :=
  GridPlacement.publicGrid position (step q (depth+2)) finProdFinEquiv order (fun _ => 1)
    (batchVolume m r) (q*(1+3*depth^3))

/-- The public grid of Proposition 7.2 computes the actual product of coefficient
queries of Lemma 2.3 over the integer parameter polynomial ring. All public wires use
the uniform width, including channels that carry no private bits. -/
theorem batch_tables {D m g s r : ℕ} (q depth : ℕ) (d : Fin m) (state : Fin g)
    (hm : m = d.val+1) (hg : g ≤ 2*m+s+1) (hr : (m+s+2)^24 ≤ r)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    ∃ table : (batchGrid q depth m r order position).Tables
      (MvPolynomial (GrammarLabel (Fin m × Bool) (Fin g) m) ℤ),
      ∀ x : Fin r → Fin m → Bool, (batchGrid q depth m r order position).value table
        (fun ij _ => x ij.1 ij.2) = ∏ i, labelQuery d state (x i) := by
  obtain ⟨trees,ht,hv,hd⟩ := batched_queries d state hm hg hr
  let L := queryLayout d trees
  let N := L.network.inDimension D
  have size : Fintype.card N.Site ≤ batchVolume m r :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hv)
  obtain ⟨t,hh⟩ := GridPlacement.public_tables position (step q (depth+2)) finProdFinEquiv
    order N L.distinct_input_leaves (inverse_letter q (depth+2)) size (fun _ => le_rfl)
    (fun v => by
      apply le_trans _ (hd v)
      have hu := L.internal_degree v
      exact le_trans (le_of_eq (congrArg₂ (· + ·)
        (filterCardEq _ _ _ _ fun _ => Iff.rfl) (filterCardEq _ _ _ _ fun _ => Iff.rfl)))
        (hu.trans (le_of_eq (filterCardEq _ _ _ _ fun _ => Iff.rfl))))
    (short_words q depth) (L.tables (BooleanLayout.factor (verifier d trees) unaryWeight))
  exact ⟨t,fun x => (hh (fun ij _ => x ij.1 ij.2)).trans (ht x)⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridSlots

/-! # The paper's padded block width for the live external slots

The prewired tensor exposes only literal, exterior-link and pin positions. Nevertheless
the block width is computed from the full processor-slot budget `r*n`. Embedding the
live ordinals as an initial segment leaves the unused positions empty. In particular
it introduces neither new graph vertices nor artificial external ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Packing
open scoped Classical
variable {D n : ℕ} {P G : Type} {bits : P → ℕ} [Group G] [Fintype G]
variable (N : Network D P bits) (input : P ≃ Fin n) (inject : Function.Injective N.attach)
variable (order : Fin (Fintype.card G) ≃ G) (slots : ℕ) (fit : n ≤ slots)

/-- Live leaves occupy the first `n` positions of the public slot space. The remaining
vertices retain their private internal numbering. -/
noncomputable def slotIndex : N.Site ↪ Fin slots ⊕ Fin (Fintype.card N.OtherSite) :=
  (N.siteOrder input inject).toEmbedding.trans
    ((Fin.castLEEmb fit).sumMap (Function.Embedding.refl _))

/-- Actual cell of each fine site using the paper's prescribed number of slots. -/
noncomputable def slotPlace (v : N.Site) : G :=
  order ((initialAddress (Fintype.card_pos (α := G)) slots (Fintype.card N.OtherSite)
    (N.slotIndex input inject slots fit v)).1)

/-- For every live port, the public slot address uses the full block width
`ceil(slots / card G)` and the original live ordinal. -/
theorem slotPlace_attach (p : P) :
    N.slotPlace input inject order slots fit (N.attach p) =
      order (leafSlot (Fintype.card_pos (α := G)) slots ((input p).castLE fit)).1 := by
  unfold slotPlace slotIndex
  simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,siteOrder_attach]
  rfl

end Crossing.Network

namespace Packing.GridPlacement

open Crossing Finset
open scoped Classical
variable {D n : ℕ} {P G J : Type} {bits : P → ℕ} [Group G] [Fintype G]
variable (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (step : J → G)
variable (input : P ≃ Fin n) (order : Fin (Fintype.card G) ≃ G)

/-- Public host with the exact paper block width, including empty positions at its end. -/
def publicGridSlots [Fintype J] (bits : P → ℕ) (slots : ℕ) (fit : n ≤ slots) (s h : ℕ) :
    Network D P bits where
  Site := G
  Edge := G × J
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src q := q.1
  dst q := q.1 * step q.2
  width _ := cableWidth G (endpointBudget slots s (Fintype.card G)) h
  attach p := order (leafSlot (Fintype.card_pos (α := G)) slots ((input p).castLE fit)).1
  position g := (position g).val
  in_ball g := (position g).property

variable (N : Network D P bits) (inject : Function.Injective N.attach) (slots : ℕ) (fit : n ≤ slots)

/-- A sparse initial segment of live leaves has exactly the same route guarantee as
the full initial slot layout. The vertex budget also bounds all nonleaf blocks. -/
theorem routed_public_slots (invStep : ∀ j, ∃ k, step k = (step j)⁻¹) {s h : ℕ}
    (hv : Fintype.card N.Site ≤ s)
    (degree : ∀ v, (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card ≤ 3)
    (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    Nonempty (Routed N (N.slotPlace input inject order slots fit) step invStep
      (endpointBudget slots s (Fintype.card G)) h) := by
  obtain ⟨p,hp⟩ := CayleyPaths.simple_paths step invStep h short
  let idx := N.slotIndex input inject slots fit
  have hd (v) : (univ.filter fun e => idx (N.src e) = v).card +
      (univ.filter fun e => idx (N.dst e) = v).card ≤ 3 := by
    by_cases used : v ∈ Set.range idx
    · obtain ⟨w,rfl⟩ := used
      simpa only [idx.injective.eq_iff] using degree w
    · have missing (w : N.Site) : idx w ≠ v := fun eq => used ⟨w,eq⟩
      simp [missing]
  have hs (u : G) : (CayleyPaths.sites step invStep p u).card ≤ h+1 := by
    rw [CayleyPaths.sites,List.toFinset_card_of_nodup (p u).nodup_support,(p u).val.length_support]
    exact Nat.succ_le_succ (hp u)
  obtain ⟨mid,hm⟩ := exists_initial_routing order (CayleyPaths.sites step invStep p)
    (fun e => idx (N.src e)) (fun e => idx (N.dst e)) hd hs
  let cell := N.slotPlace input inject order slots fit
  let left := cell ∘ N.src
  let right := cell ∘ N.dst
  refine ⟨fun e => CayleyPaths.route step invStep p (left e) (right e) (mid e),fun g => ?_⟩
  have hOther := (Fintype.card_le_of_injective (fun v : N.OtherSite => v.val) Subtype.val_injective).trans hv
  have hcap : 3*(blockWidth slots (Fintype.card G) + blockWidth (Fintype.card N.OtherSite) (Fintype.card G)) ≤
      endpointBudget slots s (Fintype.card G) := Nat.mul_le_mul_left _ (Nat.add_le_add_left
        ((gc_mul_ceilDiv (Fintype.card_pos (α := G))).monotone_l hOther) _)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_sum]
  apply (Finset.sum_le_sum fun e _ => Nat.cast_le.mpr (CayleyPaths.count_route step invStep p left right e (mid e) g)).trans
  apply (hm g).trans
  apply le_trans _ (real_bound_le_cableWidth G (endpointBudget slots s (Fintype.card G)) h)
  simp only [Nat.cast_add,Nat.cast_one]
  gcongr

/-- The final geometry, port directory and neighbor widths have precisely their
publicly prescribed values after all the choices of private paths. -/
theorem grid_eq_public_slots [Fintype J] (s h : ℕ) :
    N.cayleyGrid (N.slotPlace input inject order slots fit) position step
      (cableWidth G (endpointBudget slots s (Fintype.card G)) h) =
        publicGridSlots position step input order bits slots fit s h := by
  unfold Network.cayleyGrid Network.uniformGrid publicGridSlots
  congr 1
  funext p
  exact N.slotPlace_attach input inject order slots fit p

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridLocalBounds

/-! # Expanded private items per initial grid cell

The original box and its bounded-degree ends cost a constant per fine vertex apart
from its supplied private table description. Each additional routing visit contributes
at most five more expanded items. The public topology charges one descriptor per
directed cable end regardless of the private use of that channel.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Shortening Finset
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)

private theorem testedWidth_const {E : Type*} [Fintype E] (w : ℕ) (test : E → Prop) :
    testedWidth (fun _ : E => w) test = (univ.filter test).card * w := by
  unfold testedWidth
  rw [← sum_filter, sum_const,nsmul_eq_mul]
  rfl

private theorem testedWidth_le {E : Type*} [Fintype E] (w : E → ℕ) (test : E → Prop) (cap : ℕ)
    (hw : ∀ e, w e ≤ cap) :
    testedWidth w test ≤ (univ.filter test).card * cap := by
  rw [← testedWidth_const]
  apply sum_le_sum
  intro e _
  by_cases hh : test e <;> simp [hh,hw]

/-- A single fine site has at most three wire ends and one external bit port. Its
own box and the payload of its table are charged in the expanded count. -/
theorem fine_site_records [Fintype P] (degree : ∀ v, (univ.filter fun e => N.src e = v).card +
    (univ.filter fun e => N.dst e = v).card ≤ 3) (unit : ∀ e, N.width e ≤ 1)
    (external : ∀ p, bits p ≤ 1) (distinct : Function.Injective N.attach)
    (expanded : Bool) (payload : N.Site → ℕ) (v : N.Site) :
    localRecords N expanded (fun _ => 0) payload (· = v) ≤ 9 + payload v := by
  unfold localRecords
  have hcost {w : ℕ} (hw : w ≤ 1) : recordCost expanded w ≤ 2 := by
    cases expanded with
    | false => simp [recordCost]
    | true => simp [recordCost]; omega
  have hs := testedWidth_le (fun e => recordCost expanded (N.width e)) (fun e => N.src e = v) 2
    (fun e => hcost (unit e))
  have hd := testedWidth_le (fun e => recordCost expanded (N.width e)) (fun e => N.dst e = v) 2
    (fun e => hcost (unit e))
  have hp := testedWidth_le (fun p => recordCost expanded (bits p)) (fun p => N.attach p = v) 2
    (fun p => hcost (external p))
  have h1 : (univ.filter fun p => N.attach p = v).card ≤ 1 :=
    card_le_one.mpr fun _ ha _ hb => distinct ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hb : testedWidth (fun i => boxCost expanded 0 (payload i)) (· = v) ≤ 1+payload v := by
    simp [testedWidth,boxCost,recordCost]
    cases expanded <;> simp
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hb hs) hd) hp).trans
  have hv := degree v
  omega

/-- The leaf block and the evenly distributed internal sites bound the number of
actual original fine vertices in a cell. -/
theorem occupancy_initial {G : Type} [Group G] [Fintype G] {n : ℕ} (input : P ≃ Fin n)
    (distinct : Function.Injective N.attach) (order : Fin (Fintype.card G) ≃ G) (g : G) :
    (univ.filter fun v => N.initialPlace input distinct order v = g).card ≤
      blockWidth n (Fintype.card G) + blockWidth (Fintype.card N.OtherSite) (Fintype.card G) := by
  let ix := N.siteOrder input distinct
  let addr := initialAddress (Fintype.card_pos (α := G)) n (Fintype.card N.OtherSite)
  have he : (univ.filter fun v => N.initialPlace input distinct order v = g).card =
      (univ.filter fun v => (addr v).1 = order.symm g).card := by
    simp only [card_eq_sum_ones,sum_filter]
    rw [← ix.sum_comp (fun a => if (addr a).1 = order.symm g then (1:ℕ) else 0)]
    apply sum_congr rfl
    intro v _
    simp [Network.initialPlace,addr,ix,← Equiv.eq_symm_apply]
  exact he.trans_le (initial_occupancy (Fintype.card_pos (α := G)) n (Fintype.card N.OtherSite) _)

/-- With private table payloads of size at most `w`, the original records cost at most
`9+w` per fine site in the two blocks that were allocated to the cell. -/
theorem original_cell_records [Fintype P] {G : Type} [Group G] [Fintype G] {n : ℕ} (input : P ≃ Fin n)
    (distinct : Function.Injective N.attach) (order : Fin (Fintype.card G) ≃ G) (g : G)
    (degree : ∀ v, (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card ≤ 3)
    (unit : ∀ e, N.width e ≤ 1) (external : ∀ p, bits p ≤ 1)
    (expanded : Bool) (payload : N.Site → ℕ) {w : ℕ} (hw : ∀ v, payload v ≤ w) :
    localRecords N expanded (fun _ => 0) payload (fun v => N.initialPlace input distinct order v = g) ≤
      (blockWidth n (Fintype.card G) + blockWidth (Fintype.card N.OtherSite) (Fintype.card G))*(9+w) := by
  let S := univ.filter fun v => N.initialPlace input distinct order v = g
  have he : (fun v => N.initialPlace input distinct order v = g) = (fun v => id v ∈ S) := by
    funext v; simp [S]
  rw [he,localRecords_near]
  calc
    _ ≤ ∑ _v ∈ S, (9+w) := by
      apply sum_le_sum
      intro v _
      exact (fine_site_records N degree unit external distinct expanded payload v).trans
        (Nat.add_le_add_left (hw v) _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply Nat.mul_le_mul_right
      convert! occupancy_initial N input distinct order g using 2
      congr 2
      exact Subsingleton.elim _ _

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochRoundWires

/-!
# The rounded active wire set and its endpoint histogram

Filtering the physical cable list by the old charge and then by the final
rounding event gives exactly the active edges of the new site realization.
The two Boolean labels in the rounding estimate are the actual two ends.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Cover BorderVNP.Shortening BorderVNP.Crossing Finset
open scoped Classical

variable {I : Type} [Fintype I] {d D : ℕ} {P R : Type*} {bits : P → ℕ} {p : Pack D P bits R}

/-- The physical site at the indicated end of a cable. -/
def endAt (N : Network D P bits) (e : N.Edge) (b : Bool) : N.Site :=
  if b then N.dst e else N.src e

/-- Active physical cables in the last segment pack. -/
abbrev Wires (p : Pack D P bits R) (ch : p.layout.Edge → Bool) := {e // ch e = true}

private theorem sum_wires {E A : Type*} [Fintype E] [AddCommMonoid A] (ch : E → Bool) (f : E → A) :
    (∑ e : {e // ch e = true}, f e.val) = ∑ e, if ch e then f e else 0 := by
  classical
  let F (e : E) := if ch e then f e else 0
  have hy : (∑ e : {e // ch e = true}, F e.val) = ∑ e : {e // ch e = true}, f e.val :=
    sum_congr rfl (fun e _ => by simp [F,e.property])
  have hn : (∑ e : {e // ¬ch e = true}, F e.val) = 0 := sum_eq_zero (fun e _ => by simp [F,e.property])
  change _ = ∑ e, F e
  rw [← Fintype.sum_subtype_add_sum_subtype (p := fun e => ch e = true) F,hy,hn,add_zero]

/-- Actual weighted length is a sum over the physically charged cable subtype. -/
theorem length_as_sum {l : ℕ} (pos : p.layout.Site → SurfaceHost I l)
    (ch : p.layout.Edge → Bool) :
    (∑ e : Wires p ch, (p.layout.width e.val : ℝ)*dist (pos (p.layout.src e.val)) (pos (p.layout.dst e.val))) =
      chargedLength p.layout pos ch := sum_wires ch (fun e => (p.layout.width e : ℝ)*dist (pos (p.layout.src e)) (pos (p.layout.dst e)))

/-- Changing a rounded endpoint is exactly changing its tile address. -/
theorem failure_address (x y : SurfaceHost I (d+1)) :
    coordinateRoundingFailure d (fun k => x k) (fun k => y k) =
    if productAddress d x = productAddress d y then 0 else 1 := by
  classical
  unfold coordinateRoundingFailure
  congr 1
  apply propext
  constructor
  · intro h
    funext k
    have hk := congrArg (surfaceAddress d) (congrFun h k)
    simpa only [productAddress,surfaceAddress_roundedSite] using hk
  · intro h
    funext k
    exact congrArg (deckSite d) (congrFun h k)

variable {L : ℝ}

/-- The returned width and histogram are exactly those of the rounded site realization.
This also counts the source and destination separately for a directed cable. -/
theorem final_wire_identities (pos : p.layout.Site → SurfaceHost I (d+1)) (ch : p.layout.Edge → Bool)
    (s : SiteRoutes p I d L)
    (hs : ∀ v, reduceMove d (s.origin v) = productAddress d (pos v))
    (hc : ∀ e, s.active e ↔ ch e ∧ productAddress d (pos (p.layout.src e)) ≠ productAddress d (pos (p.layout.dst e))) :
    let keep (e : Wires p ch) := (p.layout.width e.val : ℝ)*coordinateRoundingFailure d
      (fun k => pos (p.layout.src e.val) k) (fun k => pos (p.layout.dst e.val) k)
    let ends (b : Wires p ch × Bool) (k : I) := surfaceAddress d
      (roundedSite d (pos (endAt p.layout b.1.val b.2) k))
    s.nonlocalWidth = ∑ e, keep e ∧ s.incidence = tileMass ends (fun b => keep b.1) := by
  classical
  let a (v : p.layout.Site) := productAddress d (pos v)
  let f (e : p.layout.Edge) := (p.layout.width e : ℝ) * coordinateRoundingFailure d
    (fun k => pos (p.layout.src e) k) (fun k => pos (p.layout.dst e) k)
  have hf (e : p.layout.Edge) : (if s.active e then (p.layout.width e : ℝ) else 0) =
      if ch e then f e else 0 := by
    dsimp [f]; rw [failure_address]
    split_ifs <;> simp_all
  constructor
  · change (∑ e, if s.active e then (p.layout.width e : ℝ) else 0) = ∑ e : Wires p ch, f e.val
    rw [sum_wires]; exact sum_congr rfl (fun e _ => hf e)
  · funext t
    simp only [SiteRoutes.incidence, SiteRoutes.sourceAddress, hs, tileMass, surfaceAddress_roundedSite,
      Fintype.sum_prod_type, Fintype.sum_bool, endAt, Bool.false_eq_true, ↓reduceIte, sum_add_distrib]
    have H (site : p.layout.Edge → p.layout.Site) :
        (∑ e : s.Active, if a (site e.val) = t then (p.layout.width e.val : ℝ) else 0) =
          ∑ e : Wires p ch, if a (site e.val) = t then f e.val else 0 := by
      rw [sum_wires s.active (fun e => if a (site e) = t then (p.layout.width e : ℝ) else 0),
        sum_wires ch (fun e => if a (site e) = t then f e else 0)]
      apply sum_congr rfl
      intro e _
      by_cases h : a (site e) = t
      · simpa only [h,ite_true] using hf e
      · simp [h]
    rw [add_comm]
    exact congrArg₂ (· + ·) (H p.layout.dst) (H p.layout.src)

/-- Physical midpoint population on the last segment pack, including its actual depth. -/
noncomputable def midpointMass {l : ℕ} (hl : 0 < l) (pos : p.layout.Site → SurfaceHost I l)
    (ch : p.layout.Edge → Bool) :=
  tileMass (fun e : Wires p ch => fun k => addressAt l hl
    (surfaceMidpoint (pos (p.layout.src e.val)) (pos (p.layout.dst e.val)) k)) (fun e => (p.layout.width e.val : ℝ))

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochPlacedVariance

/-!
# Variance controlled by the tracked concentration of each child pack

A catalog template can choose a different midpoint from the stored wire
record. Both lie within half the charged length of the same endpoint. This
allows the covering-fiber bound to use the stored midpoint concentration
on the input side, with a fixed enlargement of the neighborhood.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Cover Cover.Frame Crossing Epoch Framed Finset Hecke PackMotions
open scoped Classical BorderVNP.Epoch.Cube


variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    {I : Type} [Fintype I]

/-- The tile norm over exactly the active edge subtype is the physical pack
concentration, for any Boolean implementation of its positive charge mask. -/
theorem PlacedPack.active_midpoint_concentration {d : ℕ} (p : PlacedPack D P bits K I d)
    (active : p.pack.layout.Edge → Bool)
    (ha : ∀ c, active c = true ↔ p.charged c = true ∧ p.site (p.pack.layout.src c) ≠ p.site (p.pack.layout.dst c)) :
    tileConcentration (tileMass (fun c : {c : p.pack.layout.Edge // active c = true} =>
      fun i => addressAt (d+1) (by omega) (p.midpoint c.val i)) (fun c => (p.pack.layout.width c.val : ℝ))) =
    p.concentration := by
  classical
  have he (t : I → Deck (d+1)) :
      (∑ c : {c : p.pack.layout.Edge // active c = true},
        if productTileName d (p.midpoint c.val) = t then (p.pack.layout.width c.val : ℝ) else 0) =
      (testedWidth p.pack.layout.width (p.occupies t) : ℝ) := by
    let f (c : p.pack.layout.Edge) := if p.occupies t c then (p.pack.layout.width c : ℝ) else 0
    change _ = ((∑ c, if p.occupies t c then p.pack.layout.width c else 0 : ℕ) : ℝ)
    push_cast
    change _ = ∑ c, f c
    rw [← Fintype.sum_subtype_add_sum_subtype (fun c => active c = true) f]
    have hz : (∑ c : {c : p.pack.layout.Edge // ¬ active c = true}, f c.val) = 0 := by
      apply sum_eq_zero
      intro c _
      exact ite_eq_right (fun h => c.property ((ha c.val).mpr ⟨h.1,h.2.1⟩))
    rw [hz,add_zero]
    apply sum_congr rfl
    intro c _
    have hc := (ha c.val).mp c.property
    simp [f,PlacedPack.occupies,hc.1,hc.2]
  unfold tileConcentration PlacedPack.concentration CombiningStep.tileNorm
  congr 2
  apply congrArg binEnergy
  funext t
  exact he t

namespace PreparedBins

variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η)

/-- The catalog midpoint is within the half-length of the first actual
endpoint after quotient projection, independently of any choice of geodesic. -/
theorem Labels.midpoint_src_le {d : ℕ} (input : Fin copies → Pack D P bits K)
    (active : ∀ i, (input i).layout.Edge → Bool) (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) d)
    (L : Labels B input active sites) (w : Active input active) :
    dist (labelMidpoint (d := d) B input active L.kind L.lift w)
      (sites w.1 ((input w.1).layout.src w.2.val)) ≤ (L.kind w).val.radius := by
  let s := (L.kind w).val
  have zero : productLine s.direction 0 = productChart 0 := by
    ext1 i
    change tangentLine (unitDirection (s.direction i)) (0 * ‖s.direction i‖) = tangentChart 0
    simp [tangentLine]
  have hc : shiftTo s.center (productLine s.direction 0) = s.center := (congrArg (shiftTo s.center) zero).trans (shiftTo_chart_zero _)
  have hd : dist s.center s.ends.1 = s.radius := by
    change dist s.center (shiftTo s.center (productLine s.direction (-s.radius))) = _
    calc
      _ = dist (shiftTo s.center (productLine s.direction 0)) (shiftTo s.center (productLine s.direction (-s.radius))) :=
        congrArg (fun z => dist z _) hc.symm
      _ = _ := by rw [(shiftTo_isometry _).dist_eq, dist_productLine, zero_sub,neg_neg,abs_of_pos s.positive,s.unit,mul_one]
  rw [←L.src w]
  exact (productProjection_dist_le _ _ _).trans_eq (((translatePoint_isometry _).dist_eq _ _).trans hd)

private theorem square_refined_bound {T A : Type*} [Fintype T] [Fintype A]
    (f : A → ℝ) (g : T → ℝ) (v : ℝ) (hr : binEnergy f ≤ binEnergy g) (hg : tileConcentration g ≤ v) :
    (Fintype.card T : ℝ) * binEnergy f ≤ v^2 := by
  have h : Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy f) ≤ v :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) (Real.sqrt_nonneg _)).trans hg
  have hf : 0 ≤ binEnergy f := sum_nonneg fun _ _ => sq_nonneg _
  have hs := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h 2
  rwa [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt hf] at hs

set_option maxHeartbeats 1200000 in
/-- The exact single-pack radius bound in the motion selection uses the
concentration of any actual stored midpoints of the child. Its constant
precedes the cover level, the pack family, the labels and all samples. -/
theorem tracked_sample_energy (n : ℕ) :
    ∃ N : ℕ, ∀ d {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
      (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
      (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2+2*n))
      (L : Labels B input active sites)
      (tracked : Active input active → SurfaceHost (Cube D) (d+2+2*n)),
      (∀ w : Active input active, dist (tracked w) (sites w.1 ((input w.1).layout.src w.2.val)) ≤
        dist (sites w.1 ((input w.1).layout.src w.2.val)) (sites w.1 ((input w.1).layout.dst w.2.val))/2) →
      ∀ i (s : PackSample (lattice 1) elliptic (Cube D) (d+2) n),
      (Fintype.card (Cube D → Deck (d+2)) : ℝ) *
        binEnergy (fun a => (SeedIntervals.count (input i).layout (B.tag (d := d+2) (n := n) input active L.kind L.lift i s) a : ℝ)) ≤
      ((N:ℝ) * tileConcentration (tileMass (fun x : {x : (input i).layout.Edge // active i x = true} =>
        fun k => addressAt (d+2+2*n) (by omega) (tracked ⟨i,x⟩ k)) (fun x => ((input i).layout.width x.val : ℝ))))^2 := by
  classical
  obtain ⟨N,hN⟩ := sampleMove_nearby_tile_concentration (I := Cube D) (2*h) n
  refine ⟨N,?_⟩
  intro d copies P bits K input active sites L tracked ht i s
  let E := {x : (input i).layout.Edge // active i x = true}
  let mid (x : E) := labelMidpoint (d := d+2+2*n) B input active L.kind L.lift ⟨i,x⟩
  let weight (x : E) := ((input i).layout.width x.val : ℝ)
  let measure (x : E) := tracked ⟨i,x⟩
  have hd (x : E) : dist (measure x) (mid x) ≤ 2*h := by
    let w : Active input active := ⟨i,x⟩
    have hm := L.midpoint_src_le B input active sites w
    have hs := ht w
    rw [L.length w] at hs
    have hl := B.short (L.kind w).val (L.kind w).property
    have tr := dist_triangle (tracked w) (sites i ((input i).layout.src x.val)) (mid x)
    rw [dist_comm (sites i ((input i).layout.src x.val)) (mid x)] at tr
    linarith only [hm,hs,hl,tr]
  have HL := hN d s measure mid weight (fun _ => Nat.cast_nonneg _) hd
  have HR := tag_refines_midpoints (d := d) (n := n) B input active L.kind L.lift i s
  let tag := B.tag (d := d+2) (n := n) input active L.kind L.lift i s
  let mass := tileMass (fun x : E => productTileName (d+1) (sampleMove s (mid x))) weight
  exact square_refined_bound (fun a => (SeedIntervals.count (input i).layout tag a : ℝ)) mass _ HR HL

end PreparedBins

end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochRoundPlacedInitial

/-!
# Starting a physical epoch at the actual subdivided site pack

The initial midpoint of each charged subsegment is the projection of its
catalog frame center. Only positive-length segments enter the population
used by the combining step.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Shortening BorderVNP.Shortening.CombiningStep BorderVNP.Epoch BorderVNP.Crossing Finset
open scoped Classical

variable {D d : ℕ} {I P : Type} [Fintype I] {R : Type*} [CommSemiring R]
  {bits : P → ℕ} {L h : ℝ} {p : Pack D P bits R} (s : SiteRoutes p I d L)

/-- The physical input pack, with its true retained sites and translated catalog midpoints. -/
noncomputable def initialPlacedPack (hh : 0 < h) : PlacedPack D P bits R I d where
  pack := s.subdivided h
  site := s.physical h
  charged e := s.active e.1
  midpoint e := if he : s.active e.1 then productProjection (d+1)
    (translatePoint (s.origin (p.layout.src e.1)) (framedHop hh
      (s.step e.1 he,⟨e.2.val,s.hop_index he e.2⟩)).center)
    else surfaceMidpoint (s.physical h ((s.subdivided h).layout.src e)) (s.physical h ((s.subdivided h).layout.dst e))

private theorem pop_le (hh : 0 < h) (t : I → Deck (d+1)) :
    (testedWidth (s.initialPlacedPack hh).pack.layout.width ((s.initialPlacedPack hh).occupies t) : ℝ) ≤
      s.midpointBits hh t := by
  classical
  let F (e : p.layout.Edge) := if he : s.active e then
    ∑ j : Fin (hopCount L h), if s.segmentAddress hh ⟨e,he⟩ j = t then (p.layout.width e : ℝ) else 0 else 0
  have hF : (∑ e, F e) = s.midpointBits hh t := by
    rw [← Fintype.sum_subtype_add_sum_subtype (p := fun e => s.active e = true) F]
    have hn : (∑ e : {e // ¬ s.active e = true}, F e.val) = 0 :=
      sum_eq_zero (fun e _ => by simp [F,e.property])
    rw [hn,add_zero]
    apply sum_congr rfl
    intro e _
    simp [F,e.property]
  rw [← hF]
  unfold testedWidth
  push_cast
  change (∑ x : Σ e, Fin ((s.routes h).interior e + 1), if (s.initialPlacedPack hh).occupies t x then (p.layout.width x.1 : ℝ) else 0) ≤ _
  rw [Fintype.sum_sigma]
  apply sum_le_sum
  intro e _
  by_cases he : s.active e
  · have hn : (s.routes h).interior e + 1 = hopCount L h := by simp [routes,he,hopCount]
    simp only [F,he,reduceDIte]
    rw [← Equiv.sum_comp (finCongr hn) (fun j => if s.segmentAddress hh ⟨e,he⟩ j = t then (p.layout.width e : ℝ) else 0)]
    apply sum_le_sum
    intro j _
    by_cases ho : (s.initialPlacedPack hh).occupies t ⟨e,j⟩
    · have ht := ho.2.2
      change productTileName d (if hh' : s.active e then _ else _) = t at ht
      simp only [he,reduceDIte] at ht
      have haddr : s.segmentAddress hh ⟨e,he⟩ (finCongr hn j) = t := ht
      change (if (s.initialPlacedPack hh).occupies t ⟨e,j⟩ then (p.layout.width e : ℝ) else 0) ≤
        (if s.segmentAddress hh ⟨e,he⟩ (finCongr hn j) = t then (p.layout.width e : ℝ) else 0)
      simp only [ho,haddr,ite_true,le_refl]
    · simp [ho]
      split_ifs <;> positivity
  · simp only [F,he]
    have hn (j : Fin ((s.routes h).interior e + 1)) : ¬(s.initialPlacedPack hh).occupies t ⟨e,j⟩ :=
      fun hh' => he hh'.1
    simp [hn]

/-- Actual input coordinates for the recurrence. The input tensor is exactly the
site pack tensor. The initial concentration omits any geometrically coincident edge. -/
theorem initial_placed_bounds (hh : 0 < h) (hL : 0 ≤ L) {weight M : ℝ} (hw : 0 < weight)
    (hM : s.potential weight ≤ M) :
    (s.initialPlacedPack hh).pack.tensor = p.tensor ∧ (s.initialPlacedPack hh).length ≤ M*L ∧
    (s.initialPlacedPack hh).concentration ≤ M * (Fintype.card (Hop I L h) / weight) := by
  obtain ⟨hlen,hx⟩ := s.initial_for_recurrence hh hL hw hM
  refine ⟨s.tensor_subdivided h,hlen,le_trans ?_ hx⟩
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  exact sum_le_sum (fun t _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (s.pop_le hh t) 2)

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenCatalogProgram

/-!
# From finitely prepared stage templates to the concrete physical program

The stage's relative sites, length cutoff, word length, quotient depth
threshold and concentration constants are fixed before its fan-in or input
packs. Its operation acts on the actual child networks. The canonical
histogram outputs are stored directly, including their tracked midpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Cover Crossing Epoch CombiningStep PlacedStep
open scoped Classical

variable {D m k d : ℕ} {I P : Type} [Fintype I] {K : Type*} {bits : P → ℕ}

/-- The three geometric properties needed as inputs to the prepared
motion, signed-bin matching and concentration selection. -/
structure Catalog.PlacedAt (S : Finset (HyperbolicHost I)) (h : ℝ)
    (p : PlacedPack D P bits K I d) : Prop where
  /-- Every retained or inserted vertex is in a listed relative site class. -/
  sites : ∀ v, Catalog.relative d (p.site v) ∈ S
  /-- All charged cables satisfy the same fixed short scale. -/
  short : ∀ c, p.charged c = true → dist (p.site (p.pack.layout.src c)) (p.site (p.pack.layout.dst c)) ≤ 2*h
  /-- The tracked center of every active cable lies within half its endpoint distance of its source. -/
  midpoint : ∀ c, p.active c = true → dist (p.midpoint c) (p.site (p.pack.layout.src c)) ≤
    dist (p.site (p.pack.layout.src c)) (p.site (p.pack.layout.dst c)) / 2

variable [NeZero D] [Field K] {B : Type} [Fintype B] {child : Fin k → PlacedPack D P bits K I d} {out : ℕ}

/-- The successor catalog and unchanged short cap establish the full
preparation predicate on each actual output. Its tracked midpoint is
the quotient midpoint of these very endpoints. -/
theorem Catalog.PlacedAt.result (e : PaidIdentity K D m) (s : PlacedStep m B out child) (q : s.Index e)
    (next : Finset (HyperbolicHost I)) (h : ℝ)
    (hs : ∀ v, Catalog.relative out ((s.result e q).site v) ∈ next)
    (hl : ∀ c, (s.result e q).charged c = true →
      dist ((s.result e q).site ((s.result e q).pack.layout.src c))
        ((s.result e q).site ((s.result e q).pack.layout.dst c)) ≤ 2*h) :
    Catalog.PlacedAt next h (s.result e q) := by
  refine ⟨hs,hl,?_⟩
  intro c _
  let p := s.result e q
  exact (surfaceMidpoint_dist (p.site (p.pack.layout.src c)) (p.site (p.pack.layout.dst c))).1.le

namespace Adaptive

/-- A single uniform geometric preparation at a given finite catalog. Its
exact pack operation, both measured inputs and the next preparation are
available at every sufficiently deep quotient and every positive fan-in. -/
structure StageTemplate (e : PaidIdentity K D m) (I : Type) [Fintype I] (hCap hSaving ν : ℝ)
    (S : Finset (HyperbolicHost I)) where
  /-- Fixed relative addresses in one tile. -/
  Bin : Type
  /-- Enumeration of these addresses. -/
  [finite : Fintype Bin]
  /-- Relative-site catalog prepared for all possible joint output histograms. -/
  nextSites : Finset (HyperbolicHost I)
  /-- Chosen Hecke word length. -/
  word : ℕ
  /-- Lowest admissible output depth. -/
  floor : ℕ
  /-- Multiplier from minimum positive segment length. -/
  meanFactor : ℝ
  /-- Multiplier for the chosen independent whole-pack motions. -/
  motionFactor : ℝ
  /-- Both multipliers can be used in the stage calibration. -/
  nonneg : 0 ≤ meanFactor ∧ 0 ≤ motionFactor
  /-- Realize a geometric operation on these exact children, together with
  its measured motion data and closure on every attained histogram. -/
  run : ∀ (d : ℕ), floor ≤ d → ∀ {k : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K I (d+2*word)),
    (∀ i, Catalog.PlacedAt S hCap (child i)) →
    ∃ s : PlacedStep m Bin d child, Nonempty (Measurements s hk hSaving ν meanFactor motionFactor) ∧
      ∀ q : s.Index e, Catalog.PlacedAt nextSites hCap (s.result e q)

attribute [instance] StageTemplate.finite

variable {hCap hSaving ν : ℝ} {e : PaidIdentity K D m} {S : Finset (HyperbolicHost I)}

/-- Use a stage on the actual scheduled input level by transporting along
the exact integer depth equation. -/
theorem StageTemplate.atLevel (t : StageTemplate e I hCap hSaving ν S) {old next : ℕ}
    (hlevel : old = next+2*t.word) (hfloor : t.floor ≤ next) (hk : 0 < k)
    (child : Fin k → PlacedPack D P bits K I old) (hchild : ∀ i, Catalog.PlacedAt S hCap (child i)) :
    ∃ s : PlacedStep m t.Bin next child, Nonempty (Measurements s hk hSaving ν t.meanFactor t.motionFactor) ∧
      ∀ q : s.Index e, Catalog.PlacedAt t.nextSites hCap (s.result e q) := by
  subst old
  exact t.run next hfloor hk child hchild

/-- The finite chain of chosen stage preparations. -/
abbrev StagePath (b : ℕ) (e : PaidIdentity K D m) (I : Type) [Fintype I] (hCap hSaving ν : ℝ) :=
  PreparedPath b (StageTemplate e I hCap hSaving ν) (fun _ t => t.nextSites)

variable {b : ℕ} (path : StagePath b e I hCap hSaving ν)

/-- Install one measured program directly on the stage states selected by
the prepared path. Every successor is the original physical result of
its chosen step. All thresholds hold simultaneously for this schedule. -/
theorem StagePath.exists_program (terminal last : ℕ) (hk : 0 < k)
    (hf : ∀ i : Fin b, (path.pattern i).floor ≤ Levels.level (fun j => (path.pattern j).word) terminal last (i.val+1)) :
    let levels := Levels.level (fun i => (path.pattern i).word) terminal last
    let good := fun n (p : PlacedPack D (Port k P n) (width bits k n) K I (levels n)) =>
      Catalog.PlacedAt (path.catalog n) hCap p
    ∃ F : Program (B := fun i => (path.pattern i).Bin) e (fun n (p : Program.Prepared good n) => p.val),
      (∀ i c, Nonempty (Measurements (F.step i c) hk hSaving ν (path.pattern i).meanFactor
        (path.pattern i).motionFactor)) ∧
      ∀ i c q, (F.advance i c q).val = (F.step i c).result e q := by
  intro levels good
  have H (i : Fin b) (c : Fin k → Program.Prepared good i.val) :=
    (path.pattern i).atLevel (Levels.step_depth (fun j => (path.pattern j).word) terminal last i)
      (hf i) hk (fun j => (c j).val) (fun j => (c j).property)
  choose step measure closed using H
  have ok (i : Fin b) (c : Fin k → Program.Prepared good i.val) (q : (step i c).Index e) :
      good (i.val+1) ((step i c).result e q) := by
    change Catalog.PlacedAt (path.catalog (i.val+1)) hCap _
    rw [path.next i]
    exact closed i c q
  exact ⟨Program.ofClosed e good step ok,measure,fun _ _ _ => rfl⟩

end Adaptive
end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPreparedCatalog

/-!
# The finite successor catalog of the sampled physical children

The next relative site set depends on the word cutoff, the canonical seed
charts and the paid identity. It is valid for every input pack and every
attained joint histogram at every level. All output wires satisfy the same
short-wire cap used to construct the input charts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Hecke Epoch Framed Crossing PackMotions CombiningStep Packing
open scoped Classical

variable {D m d n k : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- The prepared bins determine the relative sites for the following round before
the level, fan-in, children or selector values are specified. -/
noncomputable def successorSites (n : ℕ) (e : PaidIdentity K D m) : Finset (HyperbolicHost (Cube D)) :=
  (publicPattern (fun t : B.types => t.val.radius) B.chart n).nextSites e S

variable (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
    (g : Placement (m := m) (parallelPacks fun i => (child i).pack)
      (jointBin (fun i => (child i).pack)
        (B.tag (d := d+1) (n := n) (fun i => (child i).pack) (fun i => (child i).active) L.kind L.lift) ω)
      (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart) (Cube D) (SurfaceHost (Cube D) (d+1)))

private theorem cast_projection {I : Type} {a l : ℕ} (hl : a = l) (x : HyperbolicHost I) :
    levelCast hl (productProjection a x) = productProjection l x := by cases hl; rfl

private theorem result_bounds {a l k : ℕ} {I : Type} [Fintype I] [inst : DecidableEq I] {A : Type} [Fintype A]
    (children : Fin k → PlacedPack D P bits K I l)
    (s : PlacedStep m A a children) (e : PaidIdentity K D m) (q : s.Index e)
    (next : Finset (HyperbolicHost I)) (cap : ℝ) :
    let p := parallelPacks (fun i => (children i).pack)
    let N := physical p s.bin s.perm e s.positive q
    let site := s.placed.postSites p s.bin s.perm e s.positive q
    (∀ v : N.Site, Catalog.relative a (site v) ∈ next) →
    (∀ c : N.Edge, postMask p s.bin s.perm e s.positive q c = true →
      dist (site (N.src c)) (site (N.dst c)) ≤ cap) →
    let out := s.result e q
    (∀ v, Catalog.relative a (out.site v) ∈ next) ∧
      ∀ c, out.charged c = true → dist (out.site (out.pack.layout.src c)) (out.site (out.pack.layout.dst c)) ≤ cap := by
  have he : inst = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
  subst inst
  intro p N site sites lens out
  dsimp only [out,PlacedStep.result,CombiningStep.output,seedOutput]
  dsimp only [site,N,p,physical,sewnProfile] at sites lens
  exact ⟨sites,lens⟩

set_option maxHeartbeats 1600000 in
/-- The finite catalog and fixed length cap of every physical output of the prepared step. -/
theorem result_catalog (e : PaidIdentity K D m)
    (sitesMem : ∀ i v, Catalog.relative (d+2*n) ((child i).site v) ∈ S)
    (hold : g.old = movedOld (fun i => (child i).pack) ω (childSites child))
    (hchart : g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart)
    (hproject : g.project = fun a => tileProject a.1) {ν : ℝ} (hν : ν ≤ 4)
    (fits : g.fits _ _ _ (fun _ => true) h ν) (q : (B.placedStep child L ω g).Index e) :
    let out := (B.placedStep child L ω g).result e q
    (∀ v, Catalog.relative d (out.site v) ∈ B.successorSites n e) ∧
    ∀ c, out.charged c = true → dist (out.site (out.pack.layout.src c)) (out.site (out.pack.layout.dst c)) ≤ 2*h := by
  intro out
  let input := fun i => (child i).pack
  let step := B.placedStep child L ω g
  let r := fun t : B.types => t.val.radius
  let pat := publicPattern r B.chart n
  choose lifts hlifts hmem using fun i => exists_catalog_site_lifts (d+2*n) S ((child i).site) (sitesMem i)
  have hl (i) (v : (child i).pack.layout.Site) :
      productProjection ((d+1)+2*n) (lifts i v) = childSites child i v := by
    change _ = levelCast (Nat.add_right_comm d (2*n) 1) ((child i).site v)
    rw [← hlifts i v,cast_projection]
  let pub := publicPlacementForBin r B.chart input (childSites child) ω step.bin S lifts hl hmem g hold hchart hproject
  have sites := Catalog.actual_sites e (parallelPacks input) step.bin step.perm step.positive d pat S g q
    pub.copyMotion pub.oldLift pub.oldDeck pub.oldType pub.moved pub.code pub.chartEq pub.deck pub.projects
  have short (c : (parallelPacks input).layout.Edge) (hc : (step.bin c).isSome = true) :
      dist (g.old ((parallelPacks input).layout.src c)) (g.old ((parallelPacks input).layout.dst c)) ≤ 2*h := by
    cases hb : step.bin c with
    | none => simp [hb] at hc
    | some a =>
      rw [g.bin_length c a hb]
      exact mul_le_mul_of_nonneg_left (fits.1 a).2 (by norm_num)
  exact result_bounds child step e q (pat.nextSites e S) (2*h) sites
    (preserved_wire_cap e (parallelPacks input) step.bin step.perm step.positive g hν fits short q)

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenRetainedLoad

/-!
# Retained records of moved child packs

A common sampled permutation, word tuple and deck translation move all sites
of each child. Its public records, prior boxes and expanded payload reach
only boundedly many source tiles per destination tile. Disjoint union adds
the resulting child costs, including separate external port intervals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Cover Cover.Frame Crossing Epoch Framed Hecke Packing Finset
open scoped Classical BorderVNP.Epoch.Cube

/-- Exact per-tile count of a disjoint parallel union, for any tile test on
its sites. Old boxes, both cable ends, and all external intervals are counted
in their own constituent. -/
theorem parallel_localRecords {D k : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {K : Type*}
    (input : Fin k → Pack D P bits K) (ex : Bool) (prior payload : ∀ i, (input i).layout.Site → ℕ)
    (test : ∀ i, (input i).layout.Site → Prop) :
    localRecords (parallelPacks input).layout ex (fun v => prior v.1 v.2) (fun v => payload v.1 v.2)
      (fun v => test v.1 v.2) = ∑ i, localRecords (input i).layout ex (prior i) (payload i) (test i) := by
  let box (v : Σ i, (input i).layout.Site) := if test v.1 v.2 then boxCost ex (prior v.1 v.2) (payload v.1 v.2) else 0
  let src (c : Σ i, (input i).layout.Edge) := if test c.1 ((input c.1).layout.src c.2) then
    recordCost ex ((input c.1).layout.width c.2) else 0
  let dst (c : Σ i, (input i).layout.Edge) := if test c.1 ((input c.1).layout.dst c.2) then
    recordCost ex ((input c.1).layout.width c.2) else 0
  let port (x : Fin k × P) := if test x.1 ((input x.1).layout.attach x.2) then recordCost ex (bits x.2) else 0
  change (∑ v, box v) + (∑ c, src c) + (∑ c, dst c) + (∑ x, port x) = _
  rw [Fintype.sum_sigma,Fintype.sum_sigma,Fintype.sum_sigma,Fintype.sum_prod_type]
  simp only [localRecords,testedWidth,sum_add_distrib]
  rfl

private theorem cast_local_cap {D l d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {K : Type*}
    {I : Type} [Fintype I] (p : PlacedPack D P bits K I d) (hl : d+1 = l) (hpos : 0 < l)
    (prior payload : p.pack.layout.Site → ℕ) (ex : Bool) (M : ℕ)
    (h : ∀ t, localRecords p.pack.layout ex prior payload (fun v => productTileName d (p.site v) = t) ≤ M) :
    ∀ t, localRecords p.pack.layout ex prior payload
      (fun v => (fun k => addressAt l hpos (levelCast hl (p.site v) k)) = t) ≤ M := by
  subst l; exact h

namespace PreparedBins

/-- Uniform per-tile cap after the selected motions of all children, before
splitting their cables. Both record modes use the very same physical motions,
with a linear factor in the number of children. -/
theorem moved_children_localRecords (D n : ℕ) :
    ∃ C : ℕ, ∀ d {k : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {K : Type*}
      (child : Fin k → PlacedPack D P bits K (Cube D) ((d+1)+2*n))
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+2) n)
      (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (ex : Bool) (M : ℕ),
      (∀ i t, localRecords (child i).pack.layout ex (prior i) (payload i)
        (fun v => productTileName ((d+1)+2*n) ((child i).site v) = t) ≤ M) →
      ∀ t, localRecords (parallelPacks fun i => (child i).pack).layout ex
        (fun v => prior v.1 v.2) (fun v => payload v.1 v.2)
        (fun v => productTileName (d+1) (movedOld (fun i => (child i).pack) ω
          (childSites (d := d+1) (n := n) child) v) = t) ≤ C*k*M := by
  obtain ⟨C,hC⟩ := final_round_record_bounds n (Cube D)
  refine ⟨C,?_⟩
  intro d k P _ bits K child ω prior payload ex M hc t
  let input := fun i => (child i).pack
  let x := childSites (d := d+1) (n := n) child
  let out (i : Fin k) (v : (input i).layout.Site) := productTileName (d+1) (sampleMove (ω i) (x i v)) = t
  have bound (i : Fin k) : localRecords (input i).layout ex (prior i) (payload i) (out i) ≤ C*M := by
    let s := ω i
    let g (j : Cube D) := gammaSL 1 (s.2.2 j).out * wordMatrix s.2.1 j
    let hg : ∀ j, Clears (g j) n := sample_clears s
    let y (v : (input i).layout.Site) : SurfaceHost (Cube D) (d+2+2*n) := WithLp.toLp 2 (fun j => x i v (s.1 j))
    have hold (u) : localRecords (input i).layout ex (prior i) (payload i)
        (fun v => (fun j => addressAt (d+2+2*n) (by omega) (y v j)) = u) ≤ M := by
      let a (v : (input i).layout.Site) (j : Cube D) := addressAt (d+2+2*n) (by omega) (x i v j)
      have test : (fun v => (fun j => a v (s.1 j)) = u) = fun v => a v = u ∘ s.1.symm := by
        funext v; apply propext
        constructor
        · intro he; funext j
          simpa [Function.comp_def] using congrFun he (s.1.symm j)
        · intro he; funext j
          simpa [Function.comp_def] using congrFun he (s.1 j)
      change localRecords _ _ _ _ (fun v => (fun j => a v (s.1 j)) = u) ≤ M
      rw [test]
      exact cast_local_cap (child i) (Nat.add_right_comm (d+1) (2*n) 1) (by omega) _ _ _ _ (hc i) _
    have H := hC d g hg (input i).layout y (prior i) (payload i) ex M hold t
    simp only [surfaceAddress_roundedSite] at H
    exact H
  calc
    _ = ∑ i, localRecords (input i).layout ex (prior i) (payload i) (out i) :=
      parallel_localRecords input ex prior payload out
    _ ≤ ∑ _i : Fin k, C*M := sum_le_sum fun i _ => bound i
    _ = _ := by simp [Nat.mul_left_comm,Nat.mul_assoc]

end PreparedBins

end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPublicReplay

/-! # Tagged replay of a prescribed public history

A tagged transition uses the profile index already chosen by the public
system. Its sum may be evaluated over a different field from the one that
was used to choose the layout. In particular, dense ordering of the incoming
cables can be incorporated into the transition itself.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Replay

open Crossing Shortening Adaptive Packing
open scoped BigOperators Classical

universe u

variable {k steps exp D : ℕ} {P Team Param Gadget E : Type}
    [Fintype Team] [Fintype Param] [Field E] {bits : P → ℕ}
    {A : ℕ → Type u} (S : System k steps A)
    (net : ∀ n, A n → Network D (Port k P n) (width bits k n))

/-- Enumerate the ordered batch of original team positions at this stage. -/
local instance publicReplayPortFinite {n : ℕ} : Fintype (Port k Team n) := batchFinite k Team n

/-- A transition on conditioned entries and power words over the chosen
public system. The result is stored on its actual successor layout. -/
def PublicTransition (Team Param Gadget : Type) [Fintype Team] [Fintype Param] (exp : ℕ) :=
  ∀ (n : ℕ) (hn : n < steps) (c : Fin k → A n),
    (∀ i, Tracked (Port k Team n) Param Gadget exp (net n (c i))) →
    (q : (S.choose n hn c).Index) →
      Tracked (Port k Team (n+1)) Param Gadget exp (net (n+1) ((S.choose n hn c).term q))

variable (move : PublicTransition S net Team Param Gadget exp)

/-- Tag the stored output using the original dependent sequence of public
profiles. Each leaf can have independently chosen private entries. -/
noncomputable def publicReplay :
    (n : ℕ) → (hn : n ≤ steps) → (a : Leaves k (A 0) n) →
      Inputs (net 0) Team Param Gadget exp n a →
      (q : (S.histories n hn a).Index) →
        Tracked (Port k Team n) Param Gadget exp (net n ((S.layer n).state ((S.histories n hn a).term q)))
  | 0, _, _, t, _ => t
  | n+1, hn, a, t, q =>
    let hj : n < steps := Nat.lt_of_succ_le hn
    let c := fun i : Fin k => (S.layer n).state ((S.histories n hj.le (a i)).term (q.1 i))
    move n hj c (fun i => publicReplay n hj.le (a i) (t i) (q.1 i)) q.2

/-- Exactness of the physical local transition after the scalar tables
have been interpreted in the chosen coefficient field. -/
def PublicTransition.Exact (values : Gadget → E) : Prop :=
  ∀ (n : ℕ) (hn : n < steps) (c : Fin k → A n)
    (tags : ∀ i, Tracked (Port k Team n) Param Gadget exp (net n (c i)))
    (x : Ports (width bits k (n+1))),
    (∏ i, ((tags i).valued values).tensor (fun p => x (i,p))) =
      ∑ q : (S.choose n hn c).Index, ((move n hn c tags q).valued values).tensor x

set_option maxHeartbeats 1800000 in
/-- The sum on the fixed public histories is the complete product of the
interpreted leaf tensors. All histories, including zero-weight terms, occur. -/
theorem sum_publicReplay (values : Gadget → E)
    (hmove : PublicTransition.Exact S net move values) (n : ℕ) (hn : n ≤ steps)
    (a : Leaves k (A 0) n) (t : Inputs (net 0) Team Param Gadget exp n a)
    (x : Ports (width bits k n)) :
    inputValue (net 0) values n a t x =
      ∑ q, ((publicReplay S net move n hn a t q).valued values).tensor x := by
  induction n with
  | zero => exact (Fintype.sum_unique (fun _ : PUnit => (t.valued values).tensor x)).symm
  | succ n ih =>
    let hj := Nat.lt_of_succ_le hn
    let H := fun j : Fin k => S.histories n hj.le (a j)
    let st := fun j (q : (H j).Index) => (S.layer n).state ((H j).term q)
    let tag := fun j (q : (H j).Index) => publicReplay S net move n hj.le (a j) (t j) q
    change (∏ j, inputValue _ values n (a j) (t j) (fun p => x (j,p))) = _
    trans ∏ j : Fin k, ∑ q : (H j).Index, ((tag j q).valued values).tensor (fun p => x (j,p))
    · apply Finset.prod_congr rfl
      intro j _
      exact ih hj.le (a j) (t j) (fun p => x (j,p))
    rw [Fintype.prod_sum]
    change _ = ∑ q : Σ c : ∀ j, (H j).Index, (S.choose n hj (fun j => st j (c j))).Index,
      ((publicReplay S net move (n+1) hn a t q).valued values).tensor x
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro c _
    exact hmove n hj (fun j => st j (c j)) (fun j => tag j (c j)) x

end Diagonal.CellEntries.Replay

end BorderVNP
end Computability
end OAI

end
