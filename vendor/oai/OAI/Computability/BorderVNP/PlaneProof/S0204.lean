module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0156
public import OAI.Computability.BorderVNP.PlaneProof.S0182
public import OAI.Computability.BorderVNP.PlaneProof.S0195
public import OAI.Computability.BorderVNP.PlaneProof.S0127
public import OAI.Computability.BorderVNP.PlaneProof.S0095
public import OAI.Computability.BorderVNP.PlaneProof.S0080
public import OAI.Computability.BorderVNP.PlaneProof.S0028
public import OAI.Computability.BorderVNP.PlaneProof.S0178
public import OAI.Computability.BorderVNP.PlaneProof.S0118
public import OAI.Computability.BorderVNP.PlaneProof.S0077
public import OAI.Computability.BorderVNP.PlaneProof.S0186
public import OAI.Computability.BorderVNP.PlaneProof.S0132
public import OAI.Computability.BorderVNP.PlaneProof.S0143
public import OAI.Computability.BorderVNP.PlaneProof.S0047

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteWideBootRun

/-! # Native installation of the finite-field extended frame at all batch sizes

The boot loader copies the true processor literal bits and installs their decoded
81-word suffix in frame slots 31 through 111. Both phases are deterministic, use
the same addressed memory as the team program, and take linear time in the
number of delivered bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteBoot

open GeometryAdvice RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalTallyBits

/-- Execute the multi-bit loader on the actual initialized frame. -/
theorem read_run {w : ℕ} (a : AdviceLayout) (f : BroadcastFrame) (words : ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (frame : f.At (readings pub) (readings m)) (layout : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (hc : 0 < a.count) (count : a.count = words*w)
    (space : (bootStripe a f words).Fits f w (pub 0).val) :
    ∃ es z, Runs pub mac readWideLiteralAdvice s m es z ((bootStripe a f words).image f.stride m a.count) ∧
      traceCost es ≤ setup.slots+a.count*(copyStripeBit.slots+1)+1 := by
  obtain ⟨es,t,first,ct,hone,hoff,hb,hd,hs,hn,hz⟩ := setup_run a f pub mac s m frame layout fit hc
    (by simpa only [count,bootStripe] using space.denseFit)
  obtain ⟨fs,z,last,ft⟩ := copyStripeLoop_runs (bootStripe a f words) f pub mac t m fit space
    hone hoff hb hd hs (hn.trans count) hz
  refine ⟨es++fs,z,?_,?_⟩
  · rw [count]; exact first.seq last
  · rw [show traceCost (es++fs) = traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    change traceCost fs ≤ (words*w)*(copyStripeBit.slots+1)+1 at ft
    rw [count]
    omega

/-- One fixed program loads the wide literal advice and decodes the extended frame. -/
def installFrame : Code := .seq readWideLiteralAdvice ExtendedFrame.install

/-- Dense source slots lie in the occupied part of the serialized field list. -/
private theorem suffixBits {w : ℕ} (a : AdviceLayout) (f : BroadcastFrame)
    (m : Memory w) (preamble : List (Word w)) (fields : Fin 81 → Word w)
    (count : a.count = (preamble.length+81)*w)
    (physical : ∀ i : Fin (serialized (preamble++List.ofFn fields)).length,
      (m ((bootStripe a f (preamble.length+81)).src f.stride i.val)).val =
        (serialized (preamble++List.ofFn fields))[i.val].toNat) :
    WordsAt ((bootStripe a f (preamble.length+81)).image f.stride m a.count)
      (a.dst+preamble.length*w) ((List.ofFn fields).map wordBits) := by
  apply DiagonalResidueRAM.wordsAt_of_flat
  intro i
  have hl : (serialized (preamble++List.ofFn fields)).length = a.count := by
    simp only [serialized_length,List.length_append,List.length_ofFn,count]
  have hs : (((List.ofFn fields).map wordBits).flatten.length) = 81*w :=
    by simpa only [serialized,List.length_ofFn] using serialized_length (List.ofFn fields)
  have hi : preamble.length*w+i.val < a.count := by have h := i.isLt.trans_eq hs; rw [count,Nat.add_mul]; omega
  let j : Fin (serialized (preamble++List.ofFn fields)).length := ⟨preamble.length*w+i.val,hl ▸ hi⟩
  have src := physical j
  rw [Nat.add_assoc]
  change ((bootStripe a f (preamble.length+81)).image f.stride m a.count
    ((bootStripe a f (preamble.length+81)).dense+(preamble.length*w+i.val))).val = _
  rw [Stripe.image_at m hi,src]
  have he : serialized (preamble++List.ofFn fields) = serialized preamble ++ serialized (List.ofFn fields) := by
    simp [serialized]
  dsimp only [j]
  simp only [he]
  rw [List.getElem_append_right (by rw [serialized_length]; omega)]
  apply congrArg Bool.toNat
  apply getElem_congr rfl
  rw [serialized_length,Nat.add_sub_cancel_left]

/-- Physical deterministic execution from frame 0–30, including the case of a
single processor. The input is the real literal stripe installed on the team. -/
theorem initialize_run {w : ℕ} {L : Pins.Layout} (a : AdviceLayout) (f : BroadcastFrame)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (preamble : List (Word w)) (fields : Fin 81 → Word w) (P : Pins.ProcessorFields L)
    (frame : f.At (readings pub) (readings m)) (pin : Pins.Frame L (readings pub) (readings m))
    (layout : a.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (loaded : ExtendedFrame.Loaded (readings pub) (readings m) a.dst preamble.length w)
    (count : a.count = (preamble.length+81)*w)
    (room : a.offset+width a.count f.processors ≤ f.literal)
    (space : ExtendedFrame.Fits w (pub 0).val a.dst preamble.length)
    (literal : ((bootStripe a f (preamble.length+81)).install P (serialized (preamble++List.ofFn fields))).ContainsInput m) :
    let dest := (bootStripe a f (preamble.length+81)).image f.stride m a.count
    ∃ es z, Runs pub mac installFrame s m es z (ExtendedFrame.installed dest (pub 0).val fields) ∧
      traceCost es ≤ setup.slots+a.count*(copyStripeBit.slots+1)+1 +
        (ExtendedFrame.setup.slots+8*81*(w+1)+8) ∧ ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus := by
  intro dest
  let stripe := bootStripe a f (preamble.length+81)
  have hpos : 0 < w := by
    cases w with
    | zero => have h := space.frameBound; simp at h
    | succ k => exact Nat.zero_lt_succ k
  have hc : 0 < a.count := count ▸ Nat.mul_pos (by omega) hpos
  have hs : stripe.Fits f w (pub 0).val := ⟨Nat.zero_lt_succ _,room,count ▸ capacity a.count f.processors fit.procs,
    space.separate,by simpa only [stripe,bootStripe,Nat.add_mul,Nat.add_assoc] using space.inputBound⟩
  obtain ⟨es,t,first,ct⟩ := read_run a f (preamble.length+81) pub mac s m frame layout fit hc count hs
  obtain ⟨_,teams,proc,lit,link,_,_⟩ := frame
  have procs := proc.symm.trans pin.processors
  have lits := lit.symm.trans pin.literal
  have str : f.stride = L.stride := by
    rw [BroadcastFrame.stride,Pins.Layout.stride,Pins.Layout.offset,teams.symm.trans pin.teams,lits,link.symm.trans pin.link]
    omega
  have physical (i : Fin (serialized (preamble++List.ofFn fields)).length) :
      (m (stripe.src f.stride i.val)).val = (serialized (preamble++List.ofFn fields))[i.val].toNat := by
    have cap := capacity a.count f.processors fit.procs
    have hx := stripe.installed_bit P _ m literal hs.positive (lits ▸ room)
      (by simpa only [serialized_length,List.length_append,List.length_ofFn,←count,←procs,stripe,bootStripe] using cap) i
    rw [str,hx]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Bool.toNat_le _) (Nat.one_lt_two_pow hpos.ne'))
  have words := suffixBits a f m preamble fields count physical
  have unchanged (i : ℕ) (hi : i ≤ 30) :
      frameField (readings pub) (readings dest) i = frameField (readings pub) (readings m) i := by
    change (stripe.image f.stride m a.count ((pub 0).val+i)).val = _
    rw [Stripe.image_outside m (Or.inl (by change (pub 0).val+i < a.dst; have := space.separate; omega))]
    rfl
  have hl : ExtendedFrame.Loaded (readings pub) (readings dest) a.dst preamble.length w :=
    ⟨(unchanged 28 (by decide)).trans loaded.1,(unchanged 29 (by decide)).trans loaded.2.1,
      (unchanged 30 (by decide)).trans loaded.2.2⟩
  obtain ⟨fs,z,last,ft, _unsigned⟩ := ExtendedFrame.install_run pub mac t dest a.dst preamble.length fields hl space words
  let run : Runs pub mac installFrame s m (es++fs) z (ExtendedFrame.installed dest (pub 0).val fields) := first.seq last
  exact ⟨es++fs,z,run,(show traceCost (es++fs)=traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..).trans_le
    (Nat.add_le_add ct ft),run.unsigned_events (by decide)⟩

end FiniteBoot

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalInitialGridRouted

/-! # The tagged grid chosen by the ordered route placement

The hidden variables belong to the routed fine network, including its inserted
equality boxes. Public vertex identifiers and channels are the Cayley placement
of Proposition 7.2, with its certified congestion width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Diagonal.CellEntries Shortening
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    {G J : Type} [Group G] [Fintype G] [Fintype J]
    {place : N.Site → G} {step : J → G} {invStep : ∀ j, ∃ k, step k = (step j)⁻¹} {k h : ℕ}
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (r : Routed N place step invStep k h) (unit : ∀ e, N.width e ≤ 1)

/-- A fine hidden assignment in each *actual routed* private box. -/
abbrev PrivateAssignments :=
  ∀ i, (N.subdivide (wireRoutes position r)).InsideAssignment (cell position r) i

/-- Channel numbering and the congestion certificate used by the placed grid. -/
noncomputable def routedPacking :
    ((N.subdivide (wireRoutes position r)).cellNetwork (cell position r) position).ChannelPacking
      (fun q : G × J => q.1) (fun q => q.1 * step q.2) (cableWidth G k h) :=
  (N.subdivide (wireRoutes position r)).cayleyPacking (cell position r) position step _
    (fun e => (WalkLayout.adjacent N (CayleyPaths.graph step invStep) place r.walk position e).2)
    (outgoing_le position r unit)

variable {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)} (sites : PowerSites Team Param Gadget b N tags)

/-- Each fixed private assignment gives one tagged grid table. -/
noncomputable def privateGridTags (tags : N.Tables (Entry Param Gadget)) (z : PrivateAssignments position r) :
    (N.cayleyGrid place position step (cableWidth G k h)).Tables (Entry Param Gadget) :=
  conditionedGridTags (cell position r) position (routedPacking position r unit)
    (N.subdivideTables (wireRoutes position r) tags) z

/-- The placement supplies the true coarse owners and fine selected bits. -/
noncomputable def privateGridWords (z : PrivateAssignments position r) :
    PowerWords Team Param Gadget b (N.cayleyGrid place position step (cableWidth G k h))
      (privateGridTags position r unit tags z) :=
  ((sites.subdivision (wireRoutes position r)).toWords).gridWords (cell position r) position z
    (routedPacking position r unit)

/-- The public owner of each original occurrence is precisely its selected placement cell. -/
theorem privateGridWords_site (z : PrivateAssignments position r) (w : PowerSlot Team Param b) :
    (privateGridWords position r unit sites z).site w = place (sites.site w) := rfl

variable [CommSemiring E] (values : Gadget → E)

omit [Fintype Param] in
private theorem interpret_subdivide (routes : N.WireRoutes) (v : (N.subdivide routes).Site) (a x) :
    interpret values (N.subdivideTables routes tags v a x) =
      N.subdivideTables routes (fun i z y => interpret values (tags i z y)) v a x := by
  rcases v with old | new
  · rfl
  · simp only [Network.subdivideTables]
    split <;> simp

omit [Fintype Param] in
/-- Summing the conditioned private tables on the real public grid recovers
the fine contraction, including every equality introduced along the private routes. -/
theorem sum_privateGrid_value (x : Ports bits) :
    (∑ z : PrivateAssignments position r, (N.cayleyGrid place position step (cableWidth G k h)).value
      (fun v a y => interpret values (privateGridTags position r unit tags z v a y)) x) =
      N.value (fun v a y => interpret values (tags v a y)) x := by
  have hs := sum_conditioned_grid_value (cell position r) position (routedPacking position r unit)
    (N.subdivideTables (wireRoutes position r) tags) values x
  simp_rw [interpret_subdivide] at hs
  exact hs.trans (N.value_subdivide (wireRoutes position r) _ x)

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridInitial

/-! # Ordered initial placement of the actual bit network

Each input leaf keeps its input ordinal. Other vertices cycle through the cells.
A tile thus sees only the incidences of its two bounded blocks, and the resulting
private routing realizes the public Cayley grid without changing its port numbering.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Packing BorderVNP.Packing.GridPlacement Finset
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)

/-- The physical fine sites other than the attached external leaves. -/
abbrev OtherSite := {v : N.Site // v ∉ Set.range N.attach}

/-- Number the distinct input leaves in the prescribed order and then the other sites. -/
noncomputable def siteOrder {n : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach) :
    N.Site ≃ Fin n ⊕ Fin (Fintype.card N.OtherSite) :=
  (Equiv.Set.sumCompl (Set.range N.attach)).symm.trans
    (((Equiv.ofInjective N.attach inject).symm.trans input).sumCongr (Fintype.equivFin _))

/-- The leaf numbering on each external port is exactly its specified public ordinal. -/
theorem siteOrder_attach {n : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach) (p : P) :
    N.siteOrder input inject (N.attach p) = Sum.inl (input p) := by
  simp [siteOrder,Equiv.Set.sumCompl_symm_apply_of_mem]

variable {G : Type} [Group G] [Fintype G]

/-- Public block placement for the fine sites after choosing the external and tile orders. -/
noncomputable def initialPlace {n : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach)
    (order : Fin (Fintype.card G) ≃ G) (v : N.Site) : G :=
  order ((initialAddress (Fintype.card_pos (α := G)) n (Fintype.card N.OtherSite)
    (N.siteOrder input inject v)).1)

/-- The public leaf slots are consecutive blocks in the given input order. -/
theorem initialPlace_attach {n : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach)
    (order : Fin (Fintype.card G) ≃ G) (p : P) :
    N.initialPlace input inject order (N.attach p) =
      order ((leafSlot (Fintype.card_pos (α := G)) n (input p)).1) := by
  rw [initialPlace,siteOrder_attach]; rfl

/-- Each endpoint multiplicity is at most three times the two block capacities at a tile. -/
noncomputable def initialLoad {n : ℕ} (_ : P ≃ Fin n) (G : Type) [Fintype G] :=
  3 * (blockWidth n (Fintype.card G) + blockWidth (Fintype.card N.OtherSite) (Fintype.card G))

/-- A bit network with distinct external leaves and internal degree at most three has
the required physical routing after the external leaf slots have been fixed. -/
theorem routed_initial {J : Type} (step : J → G) (invStep : ∀ j, ∃ k, step k = (step j)⁻¹)
    {n h : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach)
    (order : Fin (Fintype.card G) ≃ G)
    (degree : ∀ v, (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card ≤ 3)
    (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    Nonempty (Routed N (N.initialPlace input inject order) step invStep (N.initialLoad input G) h) := by
  obtain ⟨p,hp⟩ := CayleyPaths.simple_paths step invStep h short
  let idx := N.siteOrder input inject
  have hd (v) : (univ.filter fun e => idx (N.src e) = v).card +
      (univ.filter fun e => idx (N.dst e) = v).card ≤ 3 := by
    simpa only [← Equiv.eq_symm_apply] using degree (idx.symm v)
  have hs (u : G) : (CayleyPaths.sites step invStep p u).card ≤ h+1 := by
    rw [CayleyPaths.sites,List.toFinset_card_of_nodup (p u).nodup_support,(p u).val.length_support]
    exact Nat.succ_le_succ (hp u)
  obtain ⟨mid,hm⟩ := exists_initial_routing order (CayleyPaths.sites step invStep p)
    (fun e => idx (N.src e)) (fun e => idx (N.dst e)) hd hs
  let cell := N.initialPlace input inject order
  let left := cell ∘ N.src
  let right := cell ∘ N.dst
  refine ⟨fun e => CayleyPaths.route step invStep p (left e) (right e) (mid e), fun g => ?_⟩
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_sum]
  apply le_trans (Finset.sum_le_sum fun e _ => Nat.cast_le.mpr (CayleyPaths.count_route
    step invStep p left right e (mid e) g))
  apply (hm g).trans
  apply le_trans _ (real_bound_le_cableWidth G (N.initialLoad input G) h)
  simp only [initialLoad,Nat.cast_add,Nat.cast_one]
  rfl

end Crossing.Network

namespace ParseBatch.Layout

open Finset
open scoped Classical
variable {X W T : Type} [Fintype X] [Fintype W] [Fintype T] (L : Layout X W T)

/-- Distinct public input pins of the fanout network occupy distinct leaf sites. -/
theorem distinct_input_leaves : Function.Injective L.network.attach :=
  fun _ _ h => Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h))

/-- The sum of source and destination counts includes both ends of loops and is bounded
by the degree bound that also charges external pins. -/
theorem internal_degree (v : L.Site) :
    (univ.filter fun e => L.network.src e = v).card + (univ.filter fun e => L.network.dst e = v).card ≤
      (univ.filter fun e => L.incident e = v).card := by
  simp only [card_eq_sum_ones,sum_filter]
  change _ ≤ ∑ e : X ⊕ (L.Edge × Bool), if L.incident e = v then 1 else 0
  conv_rhs => rw [Fintype.sum_sum_type, Fintype.sum_prod_type_right (fun e : L.Edge × Bool => if L.incident (.inr e) = v then 1 else 0), Fintype.sum_bool]
  simp only [incident,Bool.false_eq_true,ite_false,ite_true]
  omega

end ParseBatch.Layout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalGroupedCopies

/-! # Independent private choices inside each repeated input tile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Tracked

open Crossing
open scoped Classical BigOperators

variable {D copies exp : ℕ} {Team Param Gadget P A H : Type}
    [Fintype Team] [Fintype Param] [Fintype H]
    {bits : P → ℕ} {N M : Network D P bits}

/-- Install named tables on a public directory proved to be the same network. -/
def castLayout (eqn : N = M) (t : Tracked Team Param Gadget exp N) :
    Tracked Team Param Gadget exp M := eqn ▸ t

/-- Installation through equality of the directory preserves all local reads. -/
theorem castLayout_tensor {E : Type*} [CommSemiring E] (eqn : N = M) (t : Tracked Team Param Gadget exp N)
    (values : Gadget → E) (x : Ports bits) :
    ((t.castLayout eqn).valued values).tensor x = (t.valued values).tensor x := by cases eqn; rfl

variable {N : Network D P (fun _ => 1)} (width : A → ℕ) (lane : P ↪ Σ a, Fin (width a)) (owner : A → N.Site)
    (aligned : ∀ p, owner (lane p).1 = N.attach p)
    (base : H → Tracked Team Param Gadget exp N)

/-- Each bottom copy has its own fine private assignment. The public directory
groups its lanes with all other copies belonging to the same physical tile. -/
noncomputable def groupedCopies (hidden : Fin copies → H) :
    Tracked (Fin copies × Team) Param Gadget exp (N.groupedRepeat width owner copies) :=
  let tags := fun i => (base (hidden i)).tags
  let pack : Tracked (Fin copies × Team) Param Gadget exp (N.repeatGrid copies) :=
    ⟨repeatedTags tags,PowerWords.repeated tags (fun i => (base (hidden i)).words)⟩
  pack.packExternal _ (Network.repeatLane width lane copies) owner (fun p => aligned p.2)

/-- Summation over the independent private bits inside one bundle gives the
product of the original single-copy contractions at the addressed lane words. -/
theorem sum_groupedCopies {E : Type*} [CommSemiring E] (values : Gadget → E)
    (x : Ports (fun a => copies*width a)) :
    (∑ z : Fin copies → H, ((groupedCopies width lane owner aligned base z).valued values).tensor x) =
      ∏ i : Fin copies, ∑ z : H, ((base z).valued values).tensor (fun p _ =>
        let a := Network.repeatLane width lane copies (i,p)
        x a.1 a.2) := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro z _
  exact value_repeatedTags (fun i => (base (z i)).tags) values
    (Network.readExternal _ (Network.repeatLane width lane copies) x)

end Diagonal.CellEntries.Tracked

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTaggedHistoryStorage

/-! # Saving tagged tables at adaptive shortening nodes

The public placement can renumber the occupied cable rows before the next
round reads them. The map on assignments records the actual bits at those
rows. It therefore transports arbitrary local tables, including both the
gadget counters and the selected unary power bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Packing
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- An actual renumbering of a layout. Vacant slots may be present in the
saved array, provided a word assignment on the saved rows is uniquely
determined by its bits on the occupied rows. -/
structure Storage (N M : Network D P bits) where
  /-- The physical host address of every original site. -/
  site : N.Site ≃ M.Site
  /-- The occupied saved row for every original cable. -/
  edge : N.Edge ↪ M.Edge
  src : ∀ e, M.src (edge e) = site (N.src e)
  dst : ∀ e, M.dst (edge e) = site (N.dst e)
  width : ∀ e, M.width (edge e) = N.width e
  attach : ∀ p, M.attach p = site (N.attach p)
  position : ∀ v, M.position (site v) = N.position v
  /-- The complete original cable words determined by the saved rows. -/
  assignment : M.Assignment ≃ N.Assignment
  bit : ∀ (a : M.Assignment) e j, assignment a e j = a (edge e) (Fin.cast (width e).symm j)

namespace Storage

variable {N M L : Network D P bits}

/-- A node that retains the just-computed pack at its original addresses. -/
def id (N : Network D P bits) : Storage N N where
  site := Equiv.refl _
  edge := Function.Embedding.refl _
  src _ := rfl
  dst _ := rfl
  width _ := rfl
  attach _ := rfl
  position _ := rfl
  assignment := Equiv.refl _
  bit _ _ _ := rfl

/-- A bijective renumbering of the physical vertices and edges. The
assignment equivalence is derived from the cable permutation and widths. -/
def renumber (vertices : N.Site ≃ M.Site) (cables : N.Edge ≃ M.Edge)
    (source : ∀ e, M.src (cables e) = vertices (N.src e))
    (target : ∀ e, M.dst (cables e) = vertices (N.dst e))
    (width : ∀ e, M.width (cables e) = N.width e)
    (ports : ∀ p, M.attach p = vertices (N.attach p))
    (placed : ∀ v, M.position (vertices v) = N.position v) : Storage N M where
  site := vertices
  edge := cables.toEmbedding
  src := source
  dst := target
  width := width
  attach := ports
  position := placed
  assignment := (Equiv.piCongrLeft (fun e => Fin (M.width e) → Bool) cables).symm.trans
    (Equiv.piCongrRight fun e => (finCongr (width e)).arrowCongr (Equiv.refl Bool))
  bit _ _ _ := rfl

/-- Two successive renumberings compose on sites, physical cable addresses,
and the binary words read there. -/
def trans (s : Storage N M) (t : Storage M L) : Storage N L where
  site := s.site.trans t.site
  edge := s.edge.trans t.edge
  src e := (t.src _).trans (congrArg t.site (s.src e))
  dst e := (t.dst _).trans (congrArg t.site (s.dst e))
  width e := (t.width _).trans (s.width e)
  attach p := (t.attach p).trans (congrArg t.site (s.attach p))
  position v := (t.position _).trans (s.position v)
  assignment := t.assignment.trans s.assignment
  bit a e j := (s.bit _ e j).trans (t.bit a _ _)

/-- Save real cables in designated public rows, with zero-width dummy loops
in any remaining slots. -/
noncomputable def rows (N : Network D P bits) {r : ℕ}
    (number : N.Edge ↪ Fin r) (dummy : Fin r → N.Site) :
    Storage N (Names.layout N number dummy) where
  site := Equiv.refl _
  edge := ⟨Names.slot N number, fun {e f} h => number.injective (Fin.ext <|
    (Names.cableName_slot N number dummy e).symm.trans <|
      (congrArg (SeedIntervals.cableName (Names.layout N number dummy)) h).trans
        (Names.cableName_slot N number dummy f))⟩
  src := Names.src_slot N number dummy
  dst := Names.dst_slot N number dummy
  width := Names.width_slot N number dummy
  attach _ := rfl
  position _ := rfl
  assignment := Names.assignmentEquiv N number dummy
  bit _ _ _ := rfl

/-- The actual dense presentation ordered by its stable public row numbers. -/
noncomputable def dense (N : Network D P bits) {r : ℕ} (number : N.Edge ↪ Fin r) :
    Storage N (Names.denseLayout N number) :=
  rows N (Names.denseRank N number).toEmbedding (fun i => N.src ((Names.denseRank N number).symm i))

/-- A dense save uses exactly the allocator's occupied edge address. -/
theorem dense_edge (N : Network D P bits) {r : ℕ} (number : N.Edge ↪ Fin r) (e : N.Edge) :
    (dense N number).edge e = Names.denseSlot N number e := rfl

variable (s : Storage N M)

/-- Relabel each local incidence by the actual stored edge. Both endpoints
continue to read the same bit position. -/
def tables {R : Type*} (T : N.Tables R) : M.Tables R := fun v z x =>
  T (s.site.symm v)
    (fun e j => z ⟨s.edge e.val, e.property.imp
      (fun h => (s.src e.val).trans ((congrArg s.site h).trans (s.site.apply_symm_apply v)))
      (fun h => (s.dst e.val).trans ((congrArg s.site h).trans (s.site.apply_symm_apply v)))⟩
      (Fin.cast (s.width e.val).symm j))
    (fun p => x ⟨p.val, (s.attach p.val).trans
      ((congrArg s.site p.property).trans (s.site.apply_symm_apply v))⟩)

/-- The generic local transport is the packed row reader used by the
physical layout. -/
theorem tables_rows {R : Type*} (N : Network D P bits) {r : ℕ}
    (number : N.Edge ↪ Fin r) (dummy : Fin r → N.Site) (T : N.Tables R) :
    (rows N number dummy).tables T = Names.tables N number dummy T := rfl

/-- Pointwise interpretation commutes with renumbering, for arbitrary local
entries and any interpretation function. -/
theorem tables_map {R S : Type*} (f : R → S) (T : N.Tables R) :
    s.tables (fun v z x => f (T v z x)) = fun v z x => f (s.tables T v z x) := rfl

/-- Restricting a complete stored assignment reads the original site on
the corresponding old assignment. -/
theorem read {R : Type*} (T : N.Tables R) (a : M.Assignment) (x : Ports bits) (v : M.Site) :
    M.read (s.tables T) a x v = N.read T (s.assignment a) x (s.site.symm v) := by
  unfold Network.read tables
  congr 1
  funext e j
  exact (s.bit a e.val j).symm

/-- Tensor preservation for *every* family of local tables, with the same
external ports and the exact finite sum over cable words. -/
theorem value {R : Type*} [CommSemiring R] (T : N.Tables R) (x : Ports bits) :
    M.value (s.tables T) x = N.value T x := by
  unfold Network.value
  refine Fintype.sum_equiv s.assignment _ _ fun a => ?_
  exact Fintype.prod_equiv s.site.symm _ _ fun v => s.read T a x v

/-- Reading a stored power bit uses the renumbered host of that same
original unary factor. -/
def words {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}
    {tags : N.Tables (Entry Param Gadget)} (w : PowerWords Team Param Gadget b N tags) :
    PowerWords Team Param Gadget b M (s.tables tags) where
  site i := s.site (w.site i)
  selected := s.tables w.selected
  located v _ _ i h := (congrArg s.site (w.located (s.site.symm v) _ _ i h)).trans
    (s.site.apply_symm_apply v)
  exact v _ _ := w.exact (s.site.symm v) _ _

/-- Renumbering the stored integer tags commutes with polynomial contraction
for all gadget values, including vanishing values. -/
theorem interpret_tensor {Param Gadget E : Type*} [Field E]
    (values : Gadget → E) (tags : N.Tables (Entry Param Gadget)) (x : Ports bits) :
    (interpretPack values ⟨M,s.tables tags⟩).tensor x = (interpretPack values ⟨N,tags⟩).tensor x :=
  s.value (fun v z p => interpret values (tags v z p)) x

section TrackedStorage

variable {P : Type} {bits : P → ℕ} {N M : Network D P bits} (s : Storage N M)
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}

/-- Store the conditioned factors and the original unary positions together
on precisely the same saved layout. -/
def tracked (t : Tracked Team Param Gadget b N) : Tracked Team Param Gadget b M :=
  ⟨s.tables t.tags, s.words t.words⟩

/-- Every interpretation of a stored conditioned pack gives the original
contraction for each exterior bit assignment. -/
theorem tracked_tensor {E : Type*} [CommSemiring E] (t : Tracked Team Param Gadget b N)
    (values : Gadget → E) (x : Ports bits) :
    ((s.tracked t).valued values).tensor x = (t.valued values).tensor x :=
  s.value (fun v z p => interpret values (t.tags v z p)) x

end TrackedStorage
end Storage

universe u

open Shortening.Adaptive

variable {m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type u} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}

/-- The explicit saved layout at every attained step of this adaptive program. -/
abbrev ProgramStorage (F : Adaptive.Program (B := B) e view) :=
  ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.step i c).Index e),
    Storage ((F.step i c).result e q).pack.layout (view (i.val+1) (F.advance i c q)).pack.layout

/-- Storing the direct result of every step needs only equality of the
physical layouts. All table and word preservation then follows from the
identity address map. -/
noncomputable def ProgramStorage.ofLayoutEq (F : Adaptive.Program (B := B) e view)
    (direct : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.step i c).Index e),
      ((F.step i c).result e q).pack.layout = (view (i.val+1) (F.advance i c q)).pack.layout) :
    ProgramStorage F :=
  fun i c q => (direct i c q) ▸ Storage.id _

/-- The concrete closed geometric recursion stores each newly sewn pack
itself, hence transports every tag and every power bit by the identity. -/
noncomputable def ProgramStorage.ofClosed (e : PaidIdentity K D m)
    (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (step : ∀ (i : Fin b) (c : Fin k → Adaptive.Program.Prepared good i.val),
      PlacedStep m (B i) (depth (i.val+1)) (fun j => (c j).val))
    (closed : ∀ (i : Fin b) (c : Fin k → Adaptive.Program.Prepared good i.val)
      (q : (step i c).Index e), good (i.val+1) ((step i c).result e q)) :
    ProgramStorage (Adaptive.Program.ofClosed e good step closed) :=
  fun _ _ _ => Storage.id _

/-- Store a node by its dense live row order. The witness uses the actual
sparse cable numbers chosen at that node and only requires identifying the
resulting layout with the successor's physical layout. -/
noncomputable def ProgramStorage.ofDense (F : Adaptive.Program (B := B) e view)
    (size : ∀ (i : Fin b) (c : Fin k → A i.val), (F.step i c).Index e → ℕ)
    (number : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.step i c).Index e),
      ((F.step i c).result e q).pack.layout.Edge ↪ Fin (size i c q))
    (saved : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.step i c).Index e),
      Names.denseLayout ((F.step i c).result e q).pack.layout (number i c q) =
        (view (i.val+1) (F.advance i c q)).pack.layout) : ProgramStorage F :=
  fun i c q => (saved i c q) ▸ Storage.dense _ (number i c q)

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzHopFrames

/-!
# The actual frames and modular table lookups of a subdivided cable

One real frame and one speed per factor recover both endpoints of each catalog
hop. Transporting these frames uses the same single quaternion motion throughout
a pack. The carries of a fixed catalog slot are computed by the checked modular
quaternion multiplication program at every level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix UpperHalfPlane BorderVNP.Epoch BorderVNP.Cover.Frame
open RationalHitting RationalHitting.StackLanguage

variable {I : Type*} [Fintype I] {L h : ℝ}

/-- The component speeds of a fixed oriented catalog segment. -/
noncomputable def templateSpeed (hh : 0 < h) (t : Hop I L h) (i : I) :=
  ‖(framedHop hh t).direction i‖

/-- The frame locating and orienting this segment in one factor. -/
noncomputable def templateFrame (hh : 0 < h) (t : Hop I L h) (i : I) : SL :=
  frameOfTangent ((framedHop hh t).center i) ((framedHop hh t).direction i)

/-- The fixed tuple of component speeds is normalized to product speed one. -/
theorem templateSpeed_unit (hh : 0 < h) (t : Hop I L h) : ∑ i, templateSpeed hh t i ^ 2 = 1 := by
  rw [show (∑ i, templateSpeed hh t i ^ 2) = ‖(framedHop hh t).direction‖^2 from
    (PiLp.norm_sq_eq_of_L2 _ _).symm,(framedHop hh t).unit,one_pow]

/-- The table's orientation and elapsed time reconstruct both actual segment endpoints. -/
theorem template_endpoints (hh : 0 < h) (t : Hop I L h) :
    framePoint (templateSpeed hh t) (templateFrame hh t) (-(hopLength h t.1/2)) = hopPosition t 0 ∧
    framePoint (templateSpeed hh t) (templateFrame hh t) (hopLength h t.1/2) = hopPosition t 1 := by
  constructor
  · exact (framePoint_ofTangent _ _ _).trans (framedHop hh t).first
  · exact (framePoint_ofTangent _ _ _).trans (framedHop hh t).last

/-- A whole-pack product motion sends the catalog frame tuple to the actual output
geodesic, including the selected factor permutation and the wire's initial tile. -/
theorem motion_template (hh : 0 < h) (t : Hop I L h) (k : ℝ) (b : I → gamma 1)
    {a : ℕ} (d : ℕ) (e : I ≃ I) {g : I → SL} (hg : ∀ i, Clears (g i) a) :
    productMotion d e hg (productProjection (d+2*a)
      (translatePoint b (framePoint (templateSpeed hh t) (templateFrame hh t) k))) =
      productProjection d (framePoint (templateSpeed hh t ∘ e)
        (fun i => g i * (gammaSL 1 (b (e i)) * templateFrame hh t (e i))) k) := by
  apply PiLp.ext
  intro i
  change projectPoint d (g i • (gammaSL 1 (b (e i)) •
    (templateFrame hh t (e i) • tangentLine 1 (k*templateSpeed hh t (e i))))) =
    projectPoint d ((g i * (gammaSL 1 (b (e i)) * templateFrame hh t (e i))) • _)
  rw [mul_smul,mul_smul]
  rfl

/-- For any fixed finite motion list, all relative frames of the resulting hops belong
to a single finite catalog, independently of depth, input tile and factor permutation. -/
theorem finite_moved_template_frames (hh : 0 < h) {a : ℕ} {M : Type*} [Finite M]
    (g : M → SL) (hg : ∀ m, Clears (g m) a) :
    ∃ S : Set SL, S.Finite ∧ ∀ (m : M) (t : Hop I L h) (i : I) (b : gamma 1),
      relativeFrame (g m * (gammaSL 1 b * templateFrame hh t i)) ∈ S := by
  obtain ⟨S,hS,he⟩ := finite_relative_catalog g hg
    (fun ti : Hop I L h × I => templateFrame hh ti.1 ti.2)
  exact ⟨S,hS,fun m t i b => he m (t,i) b⟩

/-- The actual tile name of a translated slot is obtained by one modular
quaternion product in each factor. -/
theorem hop_binaryAddress {t : Hop I L h} (f : ℝ) (d : ℕ) (b : I → gamma 1) (i : I) :
    binaryProduct (⟨7^(d+1),by positivity⟩,
      binaryCoords (d+1) (reduce (d+1) (b i).val.val),
      binaryCoords (d+1) (reduce (d+1) (hopCarry t f i).val.val)) =
    binaryCoords (d+1) (deckAddress (d+1) (productAddress d
      (productProjection (d+1) (translatePoint b (hopPosition t f))) i)).val := by
  rw [binaryProduct_correct,hopAddress]
  change _ = binaryCoords (d+1) (deckAddress (d+1) (reduceMove d b i * reduceMove d (hopCarry t f) i)).val
  rw [map_mul]; rfl

/-- The same single stack program computes a slot address in polynomially many bit steps
at every level; the slot displacement is one fixed entry of the catalog. -/
theorem hop_binary_steps (hh : 0 < h) :
    ∃ p : Procedure code code binaryProduct, ∀ (d : ℕ) (t : Hop I L h) (b : I → gamma 1)
      (i : I), ∃ n ≤ p.bound.eval (80*(d+2)), Eval p.program
        (single p.input (code ((⟨7^(d+1),by positivity⟩,
          binaryCoords (d+1) (reduce (d+1) (b i).val.val),
          binaryCoords (d+1) (reduce (d+1) (centerCarry hh t i).val.val)) : ProductInput)))
        (single p.output (code (binaryCoords (d+1) (deckAddress (d+1) (productAddress d
          (productProjection (d+1) (translatePoint b (framedHop hh t).center)) i)).val))) n := by
  obtain ⟨p,hp⟩ := binaryProduct_bit_steps
  refine ⟨p,?_⟩
  intro d t b i
  obtain ⟨n,hn,he⟩ := hp (d+1) (reduce (d+1) (b i).val.val) (reduce (d+1) (centerCarry hh t i).val.val)
  refine ⟨n,hn,?_⟩
  rw [centerAddress]
  change Eval _ _ (single p.output (code (binaryCoords (d+1)
    (deckAddress (d+1) (reduceMove d b i * reduceMove d (centerCarry hh t) i)).val))) n
  rw [map_mul]
  exact he

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPreparedLabels

/-!
# Actual catalog labels, moved cable placement and mean coverage

Every positive short charged cable with endpoints in the current finite
relative site catalog has a common lift of its two endpoints. A single
sample moves all sites of each original pack. On sufficiently deep levels
the canonical charts then fit the physical sorted slots, and their sampled
bin means cover at least half the actual combined charged length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Set Filter
open scoped Classical Topology

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) {copies d n : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
variable (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) d)

/-- The ordered relative segment and the integral tile lift of every actual active cable. -/
structure Labels where
  /-- The public index of the relative segment. -/
  kind : Active input active → B.types
  /-- One jointly chosen tile lift for both endpoints. -/
  lift : Active input active → Cube D → gamma 1
  src : ∀ w : Active input active, productProjection _ (translatePoint (lift w) (kind w).val.ends.1) =
    sites w.1 ((input w.1).layout.src w.2.val)
  dst : ∀ w : Active input active, productProjection _ (translatePoint (lift w) (kind w).val.ends.2) =
    sites w.1 ((input w.1).layout.dst w.2.val)
  length : ∀ w : Active input active,
    dist (sites w.1 ((input w.1).layout.src w.2.val)) (sites w.1 ((input w.1).layout.dst w.2.val)) =
      2*(kind w).val.radius

/-- The geometric catalog applies to every actual input pack in a combining step. -/
theorem exists_labels (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+1))
    (hc : ∀ i v, Catalog.relative d (sites i v) ∈ S)
    (hn : ∀ w : Active input active, sites w.1 ((input w.1).layout.src w.2.val) ≠
      sites w.1 ((input w.1).layout.dst w.2.val))
    (hs : ∀ w : Active input active, dist (sites w.1 ((input w.1).layout.src w.2.val))
      (sites w.1 ((input w.1).layout.dst w.2.val)) ≤ 2*h) : Nonempty (Labels B input active sites) := by
  have H (w : Active input active) := B.represents d _ _ (hc w.1 _) (hc w.1 _) (hn w) (hs w)
  choose t ht b hb using H
  exact ⟨⟨fun w => ⟨t w,ht w⟩, b,fun w => (hb w).1,fun w => (hb w).2.1,
    fun w => (hb w).2.2.symm.trans (t w).dist_ends⟩⟩

/-- The absolute address of a charted relative midpoint is its selected tile even on a seam. -/
theorem tileProject_address (t : Cube D → Deck (d+1)) (c : HyperbolicHost (Cube D))
    (hc : c ∈ relativeWindow (Cube D)) : productTileName d (tileProject t c) = t := by
  funext i
  change ((toBaseTile (gammaSL 1 (deckRep t i) • c i))⁻¹ : Deck (d+1)) = t i
  have he : toBaseTile (c i) = 1 := (existsUnique_mem_planeTile 0 (c i)).unique (toBaseTile_mem _)
    (by simpa using hc i)
  rw [toBaseTile_smul,he,one_mul,QuotientGroup.mk_inv,inv_inv]
  exact QuotientGroup.out_eq' _

/-- One test chart, indexed by the full relative type and its direction bin. -/
abbrev Bin := Σ t : B.types, Fin (B.chart t).bins

/-- Old segment length at each relative type. -/
def length (t : B.types) := 2*t.val.radius

/-- The tag function underlying the actual finite sample distribution. -/
noncomputable def tag (kind : Active input active → B.types) (b : Active input active → Cube D → gamma 1) :=
  sampledBin (depth := d) (n := n) input active
    (fun w => speed (kind w).val) (fun w x => (⟨kind w,(B.chart (kind w)).code x⟩ : B.Bin))
    (fun w => sourceFrame (kind w).val (b w)) (fun w => movedCarry (kind w).val (b w))

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochMotionEnergy

/-!
# Concentration of physical wire midpoints under one sampled pack motion

The move acts on the entire set of midpoints. Its tile fibers are uniformly
bounded by the covering degree and local path lifting. The simultaneous
factor permutation and deck posttranslation are included in the estimate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover Cover.Frame Epoch Hecke Finset
open scoped Classical

variable {I E : Type} [Fintype I] [Fintype E]

/-- Moving a distribution of records across a bijective renaming of tiles
preserves its concentration exactly. -/
theorem relabel_tile_concentration {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (e : S ≃ T) (a : E → S) (w : E → ℝ) :
    tileConcentration (tileMass (fun i => e (a i)) w) = tileConcentration (tileMass a w) := by
  classical
  have he (s : S) : tileMass (fun i => e (a i)) w (e s) = tileMass a w s := by simp [tileMass]
  unfold tileConcentration binEnergy
  rw [← Fintype.card_congr e, ← e.sum_comp (fun t => (tileMass (fun i => e (a i)) w t)^2)]
  simp_rw [he]

set_option maxHeartbeats 1200000 in
/-- Midpoint tile concentration of any single sampled motion, including its
component permutation and integral deck shifts. The multiplier depends on
the word depth and dimension, uniformly over all cover levels and inputs. -/
theorem sampleMove_nearby_tile_concentration (ρ : ℝ) (n : ℕ) :
    ∃ N : ℕ, ∀ d (s : PackSample (lattice 1) elliptic I (d+2) n)
      {E : Type} [Fintype E] (measured mid : E → SurfaceHost I (d+2+2*n)) (w : E → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, dist (measured i) (mid i) ≤ ρ) →
      tileConcentration (tileMass (fun i => productTileName (d+1) (sampleMove s (mid i))) w) ≤
        (N : ℝ) * tileConcentration (tileMass (fun i k => addressAt (d+2+2*n) (by omega) (measured i k)) w) := by
  classical
  obtain ⟨N,hN⟩ := rounding_load_bounds ρ n (Fintype.card I)
  refine ⟨N,?_⟩
  intro d s E _ measured mid w hw hdist
  let ι := (Fintype.equivFin I).symm
  let j := ι.trans s.1
  let before (i : E) (k : I) := addressAt (d+2+2*n) (by omega) (measured i k)
  let after (i : E) := productTileName (d+1) (sampleMove s (mid i))
  let center (i : E) (k : Fin (Fintype.card I)) := measured i (j k)
  let out := ι.symm.arrowCongr (Equiv.refl (Deck (d+2)))
  let inp := j.symm.arrowCongr (Equiv.refl (Deck (d+2+2*n)))
  let g (k : Fin (Fintype.card I)) := gammaSL 1 (s.2.2 (ι k)).out * wordMatrix s.2.1 (ι k)
  have hg (k) : Clears (g k) n := sample_clears s (ι k)
  have H := (hN d g hg w (fun z : E × Unit => w z.1) hw (fun z => ⟨hw z.1,le_rfl⟩)
    center (fun z k => mid z.1 (j k)) (fun z k => (PiLp.dist_apply_le _ _ (j k)).trans (hdist z.1))).2
  have H' : tileConcentration (tileMass (fun z : E × Unit => out (after z.1)) (fun z => w z.1)) ≤
      (N:ℝ) * Fintype.card Unit * tileConcentration (tileMass (fun i => inp (before i)) w) := H
  have hunit : tileMass (fun z : E × Unit => out (after z.1)) (fun z => w z.1) = tileMass (fun i => out (after i)) w := by
    funext t
    simp [tileMass,Fintype.sum_prod_type]
  rw [hunit] at H'
  calc
    _ = tileConcentration (tileMass (fun i => out (after i)) w) := (relabel_tile_concentration out after w).symm
    _ ≤ (N:ℝ) * Fintype.card Unit * tileConcentration (tileMass (fun i => inp (before i)) w) := H'
    _ = (N:ℝ) * tileConcentration (tileMass before w) := by
      simp only [Fintype.card_unique,Nat.cast_one,mul_one]
      exact congrArg ((N:ℝ) * ·) (relabel_tile_concentration inp before w)

/-- In particular this controls the concentration of the very same chosen
source midpoint before and after its pack motion. -/
theorem sampleMove_tile_concentration (n : ℕ) :
    ∃ N : ℕ, ∀ d (s : PackSample (lattice 1) elliptic I (d+2) n)
      {E : Type} [Fintype E] (mid : E → SurfaceHost I (d+2+2*n)) (w : E → ℝ), (∀ i, 0 ≤ w i) →
      tileConcentration (tileMass (fun i => productTileName (d+1) (sampleMove s (mid i))) w) ≤
        (N : ℝ) * tileConcentration (tileMass (fun i k => addressAt (d+2+2*n) (by omega) (mid i k)) w) := by
  obtain ⟨N,hN⟩ := sampleMove_nearby_tile_concentration (I := I) 0 n
  exact ⟨N,fun d s _ _ mid w hw => hN d s mid mid w hw (fun i => by simp)⟩

end Shortening.Framed

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenStageSchedule

/-!
# Preparing a finite chain of catalogs and choosing all quotient levels

The data of the next stage may depend on the current finite relative
catalog. The entire chain is fixed before the fan-in and initial packs.
Each chosen Hecke word length causes a drop of twice that length, including
the final motion back to sites. A single lower threshold on the initial
level guarantees every individual stage threshold and bounds all intermediate
product tile counts by the original count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Cover Finset
open scoped Classical

universe u v

/-- Successive relative catalogs and the fixed preparation selected at
each of the finitely many rounds. -/
structure PreparedPath (b : ℕ) {S : Type u} (Step : S → Type v) (advance : ∀ s, Step s → S) where
  /-- The catalog at the input of each stage and at the final output. -/
  catalog : ℕ → S
  /-- The single fixed preparation for every attained branch at this stage. -/
  pattern : ∀ i : Fin b, Step (catalog i.val)
  /-- The successor catalog is exactly the one prepared by this step. -/
  next : ∀ i : Fin b, catalog (i.val+1) = advance (catalog i.val) (pattern i)

/-- Independent per-catalog existence selects a whole finite path before
any of the actual packs, levels, or profile choices are supplied. -/
theorem exists_prepared_path {S : Type u} (Step : S → Type v) (advance : ∀ s, Step s → S)
    (prepare : ∀ s, Nonempty (Step s)) (b : ℕ) (initial : S) :
    ∃ path : PreparedPath b Step advance, path.catalog 0 = initial := by
  let select := fun s => (prepare s).some
  let catalog (n : ℕ) : S := Nat.rec initial (fun _ s => advance s (select s)) n
  exact ⟨⟨catalog,fun i => select (catalog i.val),fun _ => rfl⟩,rfl⟩

namespace Levels

variable {b : ℕ} (word : Fin b → ℕ)

/-- Remaining intermediate cover drop at the input of stage j. -/
def remaining (j : ℕ) : ℕ := ∑ i : Fin b, if j ≤ i.val then 2*word i else 0

/-- Passing one prepared stage removes exactly its chosen twice-word-length drop. -/
theorem remaining_step (i : Fin b) : remaining word i.val = remaining word (i.val+1) + 2*word i := by
  unfold remaining
  calc
    _ = ∑ j : Fin b, ((if i.val+1 ≤ j.val then 2*word j else 0) + (if i = j then 2*word i else 0)) := by
      apply sum_congr rfl
      intro j _
      by_cases hij : i = j
      · subst j; simp
      · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
        by_cases h : i.val ≤ j.val
        · simp [h,hij,show i.val+1 ≤ j.val by omega]
        · simp [h,hij,show ¬ i.val+1 ≤ j.val by omega]
    _ = _ := by rw [sum_add_distrib]; simp

/-- Intermediate depth indexed by the final rounded depth and the last
motion's word length. Surface packs use the quotient at one plus this depth. -/
def level (terminal last j : ℕ) : ℕ := terminal + 2*last + remaining word j

/-- Exact depth difference in the index used by PlacedPack. -/
theorem step_depth (terminal last : ℕ) (i : Fin b) :
    level word terminal last i.val = level word terminal last (i.val+1) + 2*word i := by
  unfold level
  rw [remaining_step]
  omega

/-- The exact input-output quotient equation for each finite stage. -/
theorem step (terminal last : ℕ) (i : Fin b) :
    level word terminal last i.val + 1 = (level word terminal last (i.val+1) + 1) + 2*word i := by
  unfold level
  rw [remaining_step]
  omega

/-- After all intermediate stages, precisely the final rounding drop remains. -/
theorem finish (terminal last : ℕ) : level word terminal last b = terminal + 2*last := by
  simp [level,remaining,show ∀ i : Fin b, ¬ b ≤ i.val from fun i => Nat.not_le.mpr i.isLt]

/-- Total drop, fixed by the preparation and including the final site motion. -/
def totalDrop (last : ℕ) : ℕ := 2*last + ∑ i, 2*word i

/-- At the initial pack the scheduled depth is the final depth plus the entire drop. -/
theorem start (terminal last : ℕ) : level word terminal last 0 = terminal + totalDrop word last := by
  simp [level,totalDrop,remaining,Nat.add_assoc]

/-- Every output level is at least the final rounded level. -/
theorem terminal_le (terminal last j : ℕ) : terminal ≤ level word terminal last j := by
  unfold level; omega

/-- Every intermediate level is at most the starting level. -/
theorem le_start (terminal last j : ℕ) : level word terminal last j ≤ level word terminal last 0 := by
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i _
  simp only [Nat.zero_le,ite_true]
  split_ifs <;> omega

/-- The product quotient at each output level is a surjective image of the
starting one, so the same V controls the additive tile loss everywhere. -/
theorem tiles_le_start (I : Type*) [Fintype I] (terminal last j : ℕ) :
    Fintype.card (I → Deck (level word terminal last j + 1)) ≤
      Fintype.card (I → Deck (level word terminal last 0 + 1)) := by
  let hl := Nat.succ_le_succ (le_start word terminal last j)
  let f := fun (x : I → Deck (level word terminal last 0 + 1)) i => deckReduction hl (x i)
  exact Fintype.card_le_of_surjective f (Function.Surjective.piMap (fun _ => deckReduction_surjective hl))

/-- Given the starting level, one explicit threshold enforces all the chosen
output-depth floors and the final rounding floor at once. -/
theorem of_start (last lastFloor : ℕ) (floor : Fin b → ℕ) {high : ℕ}
    (hhigh : totalDrop word last + (lastFloor + ∑ i, floor i) ≤ high) :
    let terminal := high - totalDrop word last
    level word terminal last 0 = high ∧ lastFloor ≤ terminal ∧
    ∀ i : Fin b, floor i ≤ level word terminal last (i.val+1) := by
  intro terminal
  have hl : lastFloor + ∑ i, floor i ≤ terminal := by dsimp [terminal]; omega
  refine ⟨by rw [start]; dsimp [terminal]; omega,by omega,?_⟩
  intro i
  have hi : floor i ≤ ∑ i, floor i := single_le_sum (f := floor) (fun i _ => Nat.zero_le _) (mem_univ _)
  exact (show floor i ≤ terminal by omega).trans (terminal_le word _ _ _)

end Levels
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end
