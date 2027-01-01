module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0111
public import OAI.Computability.BorderVNP.PlaneProof.S0257
public import OAI.Computability.BorderVNP.PlaneProof.S0218
public import OAI.Computability.BorderVNP.PlaneProof.S0255
public import OAI.Computability.BorderVNP.PlaneProof.S0164
public import OAI.Computability.BorderVNP.PlaneProof.S0259
public import OAI.Computability.BorderVNP.PlaneProof.S0211
public import OAI.Computability.BorderVNP.PlaneProof.S0186
public import OAI.Computability.BorderVNP.PlaneProof.S0123
public import OAI.Computability.BorderVNP.PlaneProof.S0219
public import OAI.Computability.BorderVNP.PlaneProof.S0242
public import OAI.Computability.BorderVNP.PlaneProof.S0260
public import OAI.Computability.BorderVNP.PlaneProof.S0227
public import OAI.Computability.BorderVNP.PlaneProof.S0241
public import OAI.Computability.BorderVNP.PlaneProof.S0155
public import OAI.Computability.BorderVNP.PlaneProof.S0195
public import OAI.Computability.BorderVNP.PlaneProof.S0229

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicSubdivisionRows

/-!
# Physical row embeddings at epoch boundaries

The sparse rectangles from the capacity recurrence contain the actual sites
and cables. Subdivision preserves all original site IDs and reserves a fixed
range of equality-site and hop numbers for each prior cable, including holes.
Rounding and flattening the external port list leave the same ID maps available.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Epoch Cover Crossing CombiningStep PublicEndpoints PublicParallel Adaptive Packing
open scoped Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ}

/-- Concrete embeddings of the physical layout into a pair of reserved row arrays. -/
structure Rows (s : Shape) (N : Network D P bits) where
  /-- Stable site row. -/
  site : N.Site ↪ Fin s.sites
  /-- Stable cable row, including space for unused IDs. -/
  edge : N.Edge ↪ Fin s.edges

/-- An ordered run of at most `limit` pieces of each physical edge is stored
in the rectangle for that edge's public ID. -/
private def stripe {E : Type*} {n limit : ℕ} (row : E ↪ Fin n)
    (length : E → ℕ) (fits : ∀ e, length e ≤ limit) :
    (Σ e, Fin (length e)) ↪ Fin (limit*n) where
  toFun z := Fin.cast (Nat.mul_comm n limit) (flat (row z.1) (Fin.castLE (fits z.1) z.2))
  inj' := by
    rintro ⟨e,i⟩ ⟨f,j⟩ he
    have h := finProdFinEquiv.injective (Fin.cast_injective _ he)
    obtain rfl : e=f := row.injective (congrArg Prod.fst h)
    obtain rfl : i=j := Fin.ext (congrArg (fun v => v.2.val) h)
    rfl

namespace Rows

variable {s : Shape} {N : Network D P bits}

/-- Embed an actual wire subdivision at the precise capacities of the public
recurrence. Source and destination sides of an old cable use the same stripe. -/
def subdivide (old : Rows s N) (r : Network.WireRoutes N) (extra : ℕ)
    (fits : ∀ e, r.interior e ≤ extra) : Rows (s.subdivide extra) (N.subdivide r) where
  site := (old.site.sumMap (stripe old.edge r.interior fits)).trans finSumFinEquiv.toEmbedding
  edge := stripe old.edge (fun e => r.interior e+1) (fun e => Nat.succ_le_succ (fits e))

/-- Retained sites keep their exact integer ID under subdivision. -/
theorem subdivide_old (old : Rows s N) (r : Network.WireRoutes N) (extra : ℕ)
    (fits : ∀ e, r.interior e ≤ extra) (v : N.Site) :
    ((old.subdivide r extra fits).site (.inl v)).val = (old.site v).val := rfl

/-- The `j`th equality site of a real cable is in its fixed reserved stripe. -/
theorem subdivide_inner (old : Rows s N) (r : Network.WireRoutes N) (extra : ℕ)
    (fits : ∀ e, r.interior e ≤ extra) (e : N.Edge) (j : Fin (r.interior e)) :
    ((old.subdivide r extra fits).site (.inr ⟨e,j⟩)).val =
      s.sites + (j.val + extra*(old.edge e).val) := rfl

/-- Hop zero is reserved even for an inactive cable with no inserted sites. -/
theorem subdivide_hop (old : Rows s N) (r : Network.WireRoutes N) (extra : ℕ)
    (fits : ∀ e, r.interior e ≤ extra) (e : N.Edge) (j : Fin (r.interior e+1)) :
    ((old.subdivide r extra fits).edge ⟨e,j⟩).val =
      j.val + (extra+1)*(old.edge e).val := rfl

/-- The route compiler needs at most the fixed number of equality sites from
the move catalog. This includes inactive and zero-width cables. -/
theorem route_interior_le {I : Type*} [Fintype I] {K : Type*} {d : ℕ} {L : ℝ}
    {p : Pack D P bits K} (s : SiteRoutes p I d L) (h : ℝ) (e : p.layout.Edge) :
    (s.routes h).interior e ≤ ⌈L/h⌉₊ := by
  simp [SiteRoutes.routes]
  split <;> omega

/-- Actual equality-subdivided input pack of the new epoch, on these same
reserved site and cable rectangles. -/
noncomputable def siteRoutes {I : Type*} [Fintype I] {K : Type*} [CommSemiring K] {d : ℕ} {L : ℝ}
    {p : Pack D P bits K} (old : Rows s p.layout) (r : SiteRoutes p I d L) (h : ℝ) :
    Rows (s.subdivide ⌈L/h⌉₊) (r.subdivided h).layout :=
  old.subdivide (r.routes h) _ (route_interior_le r h)

/-- Port flattening at a rounded epoch boundary preserves the exact layout
numbers, including the physical row of every original private box. -/
def flatten {k b : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    {p : Pack D (Port k P b) (width bits k b) K} (old : Rows s p.layout) :
    Rows s (flattenPack b p).layout := ⟨old.site,old.edge⟩

/-- Dense physical ranking changes the allocator order but keeps its sparse
query IDs and its entire site table. -/
noncomputable def dense (old : Rows s N) : Rows s (Names.denseLayout N old.edge) :=
  ⟨old.site,densePublicRows N old.edge⟩

/-- Each child has an entire reserved rectangle in the genuine parallel pack. -/
def parallel {fan : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} {p : Fin fan → Pack D P bits K}
    (child : ∀ i, Rows s (p i).layout) : Rows (s.parallel fan) (parallelPacks p).layout :=
  ⟨parallelName (fun i => (child i).site),parallelName (fun i => (child i).edge)⟩

/-- Complete sparse output row embedding at an actual shortening histogram. -/
noncomputable def sew [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (p : Pack D P bits K) {A : Type} [Fintype A] (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (hist : Counts e p bin perm) (first : Fin D × Bool) (old : Rows s p.layout)
    {seeds : ℕ} (seed : A ↪ Fin seeds) :
    Rows (s.sew e seeds) (output e p bin perm positive first hist).layout :=
  ⟨StaticRows.siteRows e p old.site seed,StaticRows.outputRows e p bin perm positive first hist old.edge seed⟩

/-- Counts of physical rows never exceed either reserved rectangle. -/
theorem cards (r : Rows s N) : Fintype.card N.Site ≤ s.sites ∧ Fintype.card N.Edge ≤ s.edges := by
  exact ⟨(Fintype.card_le_of_injective _ r.site.injective).trans_eq (Fintype.card_fin _),
    (Fintype.card_le_of_injective _ r.edge.injective).trans_eq (Fintype.card_fin _)⟩

end Rows
end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridSelectedRead

/-! # Actual selected bits through conditioned initial grid boxes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PowerWords

open Crossing
open scoped Classical
variable {D b : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)} (words : PowerWords Team Param Gadget b N tags)
variable {Cell Q : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Q]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

/-- At a surviving physical cell, each selected bit is read from the original fine
owner, on the unpacked public subwords and this exact hidden private assignment. -/
theorem grid_selected_eq (v : Cell) (a x) (slot : PowerSlot Team Param b)
    (hp : conditionedGridTags cell position packing tags hidden v a x ≠ 0) :
    (words.gridWords cell position hidden packing).selected v a x slot =
      unpackFactor packing (words.hosted cell position hidden) v a x slot := by
  have ok : padOK packing v a x := by
    by_contra h
    exact hp (by simp [conditionedGridTags,paddedFactor,h])
  have alive : unpackFactor packing (conditionedCellTags cell position tags hidden) v a x ≠ 0 := by
    simpa only [conditionedGridTags,paddedFactor,ite_eq_left ok] using hp
  unfold gridWords paddedWords
  simp only [ite_eq_left ok]
  unfold unpackFactor at alive ⊢
  simp only [cellWords,ite_eq_left alive]

/-- At its actual fine owner, a surviving public cell reads the individual slot's
selected bit, with no summation over other unary occurrences in the cell. -/
theorem grid_owner_selected (slot : PowerSlot Team Param b)
    (a : {q : Q // src q = cell (words.site slot) ∨ dst q = cell (words.site slot)} → Fin H → Bool)
    (x : ∀ p : {p : P // cell (N.attach p) = cell (words.site slot)}, Fin (bits p.val) → Bool)
    (hp : conditionedGridTags cell position packing tags hidden (cell (words.site slot)) a x ≠ 0) :
    (words.gridWords cell position hidden packing).selected (cell (words.site slot)) a x slot =
      fineFactor cell words.selected (cell (words.site slot)) (hidden _) ⟨words.site slot,rfl⟩
        (fun e i => a ⟨packing.channel e.val, e.property.imp
          ((packing.src_eq e.val).trans) ((packing.dst_eq e.val).trans)⟩ (packing.address ⟨e.val,i⟩).2) x slot := by
  rw [grid_selected_eq words cell position hidden packing _ _ _ _ hp]
  simp only [unpackFactor,hosted,dite_true]

/-- The shared bottom bundle preserves the independently chosen physical word of
each copy, including false uses at a passing site. -/
theorem repeat_selected_eq {copies : ℕ} {tags' : Fin copies → N.Tables (Entry Param Gadget)}
    (parts : ∀ i, PowerWords Team Param Gadget b N (tags' i)) (v : N.Site) (a x)
    (slot : PowerSlot (Fin copies × Team) Param b) (hp : repeatedTags tags' v a x ≠ 0) :
    (repeated tags' parts).selected v a x slot =
      gridSlice slot.1.1 (parts slot.1.1).selected v a x (slot.1.2,slot.2) := by
  simp only [repeated,ite_eq_right hp]

end Diagonal.CellEntries.PowerWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryRectangles

/-! # Charging nested Boolean epochs at their real sparse site and cable rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Shortening.PublicCapacity Shortening.Adaptive Packing TeamScales Filter VPVNP.VerifierNetwork

variable {D m k b : ℕ} {K : Type*} [Field K] (paid : PaidIdentity K D m)

/-- The measured per-row work of a public node on its actual site/cable rectangle. -/
def rowWork (C V L exp : ℕ) (s : Shape) : ℕ := C * s.volume V * L^exp

/-- The actual gate and count-field bounds on the bottom, both boundaries of every
epoch, and every combined child tuple. They use the specified seed numbers at
each level and include the raw joined children in the inner node's rectangle. -/
structure RectangleWork {T : ℕ} {σ : Type} [Fintype σ] {O : ℕ → Type} {W G : ℕ → ℕ → Type}
    [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
    (extra V L C exp : ℕ) (seeds : ℕ → ℕ → ℕ) (init : Shape) (f : Frame σ (O 0))
    (inner : ∀ t, t<T → Steps k b (W t) (G t))
    (pre : ∀ t, t<T → Frame (Fin (k^b) × O t) (Fin (k^b) × W t 0))
    (post : ∀ t, t<T → Frame ((Fin (k^b) × O t) ⊕ W t b) (O (t+1))) : Prop where
  /-- Fixed bottom bundle geometry. -/
  leaf : f.size+1 ≤ rowWork C V L exp init
  /-- Input subdivision reads this epoch's original site pack. -/
  start : ∀ t ht, (pre t ht).size ≤ rowWork C V L exp (epochRows paid k b extra seeds init t)
  /-- The seam motion uses the final sewn directory at this epoch. -/
  finish : ∀ t ht, (post t ht).size ≤ rowWork C V L exp (epochRows paid k b extra seeds init (t+1))
  /-- The actual gate count and literal count-field size of every internal round. -/
  round : ∀ t (ht : t<T) j (hj : j<b),
    let old := epochRows paid k b extra seeds init t
    let sub := (combineRows paid k (seeds t) (old.subdivide extra) j).parallel k
    (inner t ht j hj).size + (2*k+4) ≤ rowWork C V L exp sub ∧ Fintype.card (G t j) ≤ rowWork C V L exp sub

set_option maxHeartbeats 900000 in
/-- The entire realized rectangular epoch traversal, including its actual guess bank,
fits below exponent 0.92. The only size assumptions refer to individual public frames
and fields on the actual rectangles. The factor for reserved seeds and bands follows
from the concrete allocation recurrence. -/
theorem eventually_rectangular_history_92 {α τ : ℝ} (extra bins C exp Q : ℕ)
    (hα : α < 1/1000) (hτ : 0<τ) (hτ' : τ<α/100) (hk : 0<k)
    (hteams : τ*Real.logb 2 (k^b : ℕ) ≤ α)
    (growth : τ*Real.logb 2 (Shortening.PublicCapacity.epochFactor paid k b extra bins) ≤ α/10) :
    ∃ ω : ℝ, 0<ω ∧ ∀ A : ℝ, 0≤A → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let T := epochs τ n
      ∀ (V : ℕ) (seeds : ℕ → ℕ → ℕ) (init : Shape),
        (∀ t j, seeds t j ≤ V*bins) → (init.volume V:ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) →
      ∀ (σ : Type) [Fintype σ] (O : ℕ → Type) (W G : ℕ → ℕ → Type)
        [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
        (f : Frame σ (O 0)) (inner : ∀ t, t<T → Steps k b (W t) (G t))
        (pre : ∀ t, t<T → Frame (Fin (k^b) × O t) (Fin (k^b) × W t 0))
        (post : ∀ t, t<T → Frame ((Fin (k^b) × O t) ⊕ W t b) (O (t+1))),
        RectangleWork paid extra V (logWidth r n) C exp seeds init f inner pre post →
        ((Q*(compile (nestedSteps inner pre post) T le_rfl (repeatLeaf (k^b) f T)).size +
          Fintype.card (Slot (k^b) (fun t => Slot k (G t) b) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ) := by
  let g := Shortening.PublicCapacity.epochFactor paid k b extra bins
  have hg : 1≤g := epochFactor_pos paid hk b extra bins
  obtain ⟨ω,hω,work⟩ := eventually_nested_history_92 b exp Q hα hτ hτ' hk hteams
    (by exact_mod_cast hg : 1≤(g:ℝ)) growth
  refine ⟨ω,hω,fun A hA => ?_⟩
  filter_upwards [work (C*A) (by positivity), eventually_ge_atTop 1] with n hwork hn
  intro r hr hr' T V seeds init hseeds hinit σ _ O W G _ _ _ f inner pre post measured
  let L := logWidth r n
  let vol := g^T * init.volume V
  let M := C*vol*L^exp
  have hboundary (t : ℕ) (ht : t≤T) : (epochRows paid k b extra seeds init t).volume V ≤ vol :=
    (epochRows_le paid hk b extra V bins seeds hseeds init t).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hg ht))
  have hrow {s : Shape} (cap : s.volume V ≤ vol) : rowWork C V L exp s ≤ M :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)
  have hw : (1:ℝ) ≤ width n α := by
    have hα0 : 0≤α := by linarith
    have hnat : 1 ≤ width n α := Nat.le_floor (by simpa using Real.one_le_rpow (by exact_mod_cast hn : 1≤(n:ℝ)) hα0)
    exact_mod_cast hnat
  have cap : (M:ℝ) ≤ C*A*(r*(n:ℝ)^(9/10:ℝ))*((g:ℝ)^T*width n α)*(logWidth r n:ℝ)^exp := by
    dsimp [M,vol,L]
    push_cast
    calc
      _ ≤ (C:ℝ)*((g:ℝ)^T*(A*(r*(n:ℝ)^(9/10:ℝ))))*(logWidth r n:ℝ)^exp := by gcongr
      _ ≤ (C:ℝ)*((g:ℝ)^T*(A*(r*(n:ℝ)^(9/10:ℝ))))*(width n α:ℝ)*(logWidth r n:ℝ)^exp := by
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hw) (by positivity)
      _ = _ := by ring
  apply hwork r hr hr' M cap σ O W G f inner pre post
  · exact measured.leaf.trans (hrow (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0<g))))
  · intro t ht
    exact ⟨(measured.start t ht).trans (hrow (hboundary t ht.le)),
      (measured.finish t ht).trans (hrow (hboundary (t+1) ht))⟩
  · intro t ht j hj
    exact (measured.round t ht j hj).1.trans (hrow (joinedRows_le paid hk b extra V bins seeds hseeds init ht hj))
  · intro t ht j hj
    exact (measured.round t ht j hj).2.trans (hrow (joinedRows_le paid hk b extra V bins seeds hseeds init ht hj))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicSelectorWord

/-!
# One public word for geometric counts and the conditional-choice scores

The charge comparisons square populations and multiply by the product-cover
volume. A fixed multiple of the common processor address width accommodates
these scores as well as the stable site and edge pointers. Its sorting pad
only enters the physical circuit size through its logarithm.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open TeamScales Cover.AddressCircuit

/-- The expanded per-tile record bound supplies the selector's maximum
candidate-cell count, including all currently uncharged physical cables. -/
theorem selector_count_bound {D : ℕ} {P Tile : Type*} [Fintype P] [Fintype Tile] {bits : P → ℕ}
    (N : Crossing.Network D P bits) (tile : N.Site → Tile) (prior payload : N.Site → ℕ) (cap n r : ℕ)
    (hc : ∀ t, localRecords N true prior payload (fun v => tile v=t) ≤ cap)
    (hv : Fintype.card Tile ≤ 2*n*r) (hl : cap ≤ 2*n*r) :
    (∑ e, N.width e) ≤ (2*n*r)^2 :=
  (totalWidth_le_records N tile prior payload cap hc).trans (by simpa [sq] using Nat.mul_le_mul hv hl)

/-- Numerical range of the actual candidate comparator, including its sorting
pad and the stable-row names passed through its public front end. -/
theorem selector_word_ranges (n r vol P fan H rows sites : ℕ)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hvol : vol ≤ 2*n*r) (hp : P ≤ 2*n*r)
    (hk : fan ≤ 2*n*r) (hc : H ≤ (2*n*r)^2) (he : rows ≤ 2*n*r) (hv : sites ≤ 2*n*r) :
    let W := 60*logWidth r n
    let T := 2^W
    P < T ∧ H < T ∧ packRunWidth vol P fan H ≤ W ∧ rows ≤ T ∧ sites ≤ T ∧
      W ≤ Nat.clog 2 (T+1) ∧ Nat.clog 2 (T+vol+2)+1 ≤ W+3 := by
  intro W T
  let U := 2*n*r
  let L := logWidth r n
  have hU : 2 ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul hn hr]
  have hu1 : 1 ≤ U := by omega
  have usq : U ≤ U^2 := by simpa [sq] using Nat.le_mul_of_pos_right U (by omega : 0 < U)
  have sCap : vol+P+fan+H+2 ≤ U^5 := by
    have five : 5 ≤ U^3 := (by decide : 5 ≤ (2:ℕ)^3).trans (Nat.pow_le_pow_left hU _)
    calc
      _ ≤ 5*U^2 := by change H ≤ U^2 at hc; omega
      _ ≤ U^3*U^2 := Nat.mul_le_mul_right _ five
      _ = _ := (pow_add U 3 2).symm
  have base : U ≤ 2^L := by
    rw [show L = Nat.clog 2 U from public_logWidth n r]
    exact Nat.le_pow_clog (by decide) _
  have logarithm : Nat.clog 2 (vol+P+fan+H+2) ≤ 5*L := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm,pow_mul]
    exact sCap.trans (Nat.pow_le_pow_left base _)
  have pack : packWidth vol P fan H ≤ W :=
    (packWidth_le _ _ _ _).trans (by change 12*_ ≤ 60*L; omega)
  obtain ⟨pf,hf,run⟩ := packWidth_fits vol P fan H
  have lift : 2^packWidth vol P fan H ≤ T := Nat.pow_le_pow_right (by decide) pack
  have ulim : U ≤ T := base.trans (Nat.pow_le_pow_right (by decide) (by change L ≤ 60*L; omega))
  have pad : W ≤ Nat.clog 2 (T+1) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (Nat.lt_succ_self T) |>.le
  have depth : Nat.clog 2 (T+vol+2) ≤ W+2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    change T+vol+2 ≤ T*4
    omega
  exact ⟨pf.trans_le lift,hf.trans_le lift,run.trans pack,he.trans ulim,hv.trans ulim,pad,by omega⟩

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicParallelStage

/-!
# Feeding independently compiled successor packs into the next stage

All child outputs are constructed once on the shared input. The merge adds
the rectangle offsets to their endpoint words. Its joined table supplies the
actual fields required by the next round's catalog reader. The stable names
also remain valid for the densely ranked layout used by the interval allocator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open PublicSegments PublicEndpoints PublicRelative Crossing Packing Packing.Names Epoch Catalog Cover
open PreparedBins PackMotions
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

universe u
variable {B X : Type*} [Fintype B] [Fintype X] {copies V E w : ℕ}

/-- Compile the parallel child frames and the pointer-offset circuit with one
copy of each child gate list. The semantics preserve every input bit of the
merge, including opaque site data outside the geometric field selection. -/
theorem children_frames (child : Fin copies → Frame X (Raw B V E w w)) :
    ∃ (merge : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w))
      (out : Frame X (Raw B (copies*V) (copies*E) w w)),
      MergeRows merge ∧ out.size ≤ 2 + (∑ i, (child i).size) + copies*E*600*(w+1)^2 ∧
      ∀ x, out.eval x = merge.eval (fun z => (child z.1).eval x z.2) := by
  obtain ⟨merge,hsize,hread⟩ := merge_frames B copies V E w
  obtain ⟨f,hs,he⟩ := exists_parallelFrames child
  let bank := f.select (fun j : Fin copies × Raw B V E w w => ⟨j.1,j.2⟩)
  refine ⟨merge,merge.subst bank,hread,?_,?_⟩
  · simp only [bank,Frame.subst_size,Frame.select_size]
    omega
  · intro x
    have hbank : bank.eval x = fun z => (child z.1).eval x z.2 := by
      funext j; simp only [bank,Frame.select_eval,he]
    funext j
    rw [Frame.subst_eval,hbank]

variable {D q lev : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} {P : Type} {bits : P → ℕ} {R : Type u}

/-- The next catalog's reader now applies to the actual parallel pack,
without any new assumption on the combined stable pointer or site arrays. -/
theorem reconstruct_children (catalog : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (input : Fin copies → Pack D P bits R) (sites : ∀ i, (input i).layout.Site ↪ Fin V)
    (rows : ∀ i, (input i).layout.Edge ↪ Fin E) (dummy : ∀ i, Fin E → (input i).layout.Site)
    (pos : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (lev+1))
    (field : FieldBit (↥S) (Cube D) (lev+1) → B) (mask : ∀ i, (input i).layout.Edge → Bool)
    (x : Fin copies → Raw B V E w w → Bool)
    (child : ∀ i, SegmentReady S (input i).layout (sites i) (rows i) (dummy i) (pos i) field (mask i) (x i))
    (fit : copies*V ≤ 2^w) {merge : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w)}
    (ready : MergeRows merge) {reader : Frame (Raw B (copies*V) (copies*E) w w)
      (Classified B (↥catalog.types) (copies*V) (copies*E) w w)}
    (recovers : Reconstructs.{_,u} catalog enum (Nat.zero_lt_succ lev) field reader)
    (short : ∀ i e, mask i e = true → dist (pos i ((input i).layout.src e)) (pos i ((input i).layout.dst e)) ≤ 2*h) :
    let y := merge.eval (fun z => x z.1 z.2)
    ∃ L : Labels catalog input (positiveMask input pos mask) pos,
      PhysicalReads catalog enum (Nat.zero_lt_succ lev) field input (positiveMask input pos mask)
        pos L (parallelName rows) (reader.eval y) := by
  intro y
  have g := merge_ready input sites rows dummy pos field mask x child fit ready
  exact recovers input pos (fun i => (child i).valid) mask (parallelName sites) (parallelName rows)
    (parallelDummy dummy) y g.names g.payload g.charge short

variable {N : Network D P bits} {sites : N.Site ↪ Fin V} {rows : N.Edge ↪ Fin E} {dummy : Fin E → N.Site}
variable {pos : N.Site → SurfaceHost (Cube D) (lev+1)} {field : FieldBit (↥S) (Cube D) (lev+1) → B}
variable {mask : N.Edge → Bool} {x : Raw B V E w w → Bool}

omit [Fintype B] in
/-- Dense allocator order keeps the same public source bits, widths, geometry
and charge bits. A physically occupied edge is still read at its sparse ID. -/
theorem dense_ready (g : SegmentReady S N sites rows dummy pos field mask x) :
    SegmentReady S (denseLayout N rows) sites (densePublicRows N rows) dummy pos field
      (fun i => mask ((denseSlot N rows).symm i)) x := by
  refine ⟨g.valid,represents_denseLayout N sites rows dummy g.names,g.payload,?_,?_⟩
  · intro e
    exact g.charge ((denseSlot N rows).symm e)
  · intro i hi
    exact g.hole i ((densePublicRows_range N rows) ▸ hi)

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicDirectoryStage

/-! # Physical pre-cable stage before the checked round serializer

The physical segment labels are selected once by the old endpoint join. Every
selected pack motion uses those same labels. The pre-cable stage retains the
ordinary old table and its independent occupied bits for the interval serializer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDirectory

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke PublicPopulation
open PublicSegments PublicEndpoints DirectoryCircuit StaticRows SeedIntervals
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Independent old occupancy plus its full raw table, alongside the motion and classified cable fields. -/
abbrev Source (Data T M : Type*) (q l copies V E w : ℕ) :=
  (Fin E ⊕ Raw Data V E w w) ⊕ (Motion M q l copies ⊕ Classified Data T V E w w)

variable {Data T M : Type*} {q l copies V E w : ℕ}

/-- Saved occupancy wire from the prior cable directory, independent of width and charge. -/
def occupied (i : Fin E) : Source Data T M q l copies V E w := .inl (.inl i)

/-- Saved input array supplying all endpoint pointers, widths and hole sites. -/
def oldField (i : PublicEndpoints.Inputs Data V E w w) : Source Data T M q l copies V E w :=
  .inl (.inr (.inr i))

private noncomputable def liftKeys {L R : Type*} [Fintype L] [Fintype R] {rows k : ℕ}
    (keys : Frame R (R ⊕ Fin rows × Fin k)) : Frame (L ⊕ R) ((L ⊕ R) ⊕ Fin rows × Fin k) :=
  ((keys.select Sum.inr).subst (Frame.initial Sum.inr)).withInput

private theorem liftKeys_value {L R : Type*} [Fintype L] [Fintype R] {rows k : ℕ}
    (keys : Frame R (R ⊕ Fin rows × Fin k)) (saved : L → Bool) (y : R → Bool) (u : Fin rows × Fin k) :
    (liftKeys keys).eval (Sum.elim saved y) (.inr u) = keys.eval y (.inr u) := by
  have hr : (Frame.initial (Sum.inr : R → L ⊕ R)).eval (Sum.elim saved y) = y := funext fun _ => by simp
  simp [liftKeys,hr]

variable {D m n : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (enum : Fin q ≃ Cube D) [Fintype M] [DecidableEq M]
    (perm : M → Equiv.Perm (Cube D)) (word : M → ProductSample (lattice 1) elliptic (Cube D) n)

omit [NeZero D] in
/-- The stage emits an actual `DirectoryCircuit.Ready` input for the disjoint union.
The original occupied flags are used at all rows, even when their widths are zero.
The room bound is global and independent of the motion, seed, and histogram choices. -/
theorem preCable_frames :
    ∃ C p : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (w copies V E : ℕ) {Data : Type*} [Fintype Data]
      (home : Fin E → Fin copies) (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data),
      let Src := Source Data (↥B.types) M q (d+2*n) copies V E w
      let pins := jointPins (V := V) (k := w) (w := w) B enum home field (M := M)
      let r := Nat.clog 2 (Fintype.card B.Bin)
      let k := r+keyWidth q (d+2*n)
      ∃ f : Frame Src (Table Src E k),
        f.size ≤ 1+E*(C*(d+1)^p) + E*r*(2*Fintype.card B.Bin+1)+1 ∧
        (∀ x j, f.eval x (.inl (.inl j)) = x j) ∧
        ∀ {P : Type} {bits : P → ℕ} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites)
          (oldSite : (parallelPacks input).layout.Site ↪ Fin V) (slot : (parallelPacks input).layout.Edge ↪ Fin E)
          (oldDummy : Fin E → (parallelPacks input).layout.Site) {nSeeds : ℕ}
          (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin nSeeds)
          (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*n)),
          (∀ c, home (slot c) = c.1) → ∀ (occ : Fin E → Bool) (raw : Raw Data V E w w → Bool)
            (y : Classified Data (↥B.types) V E w w → Bool),
          (∀ u, occ u = true ↔ u ∈ Set.range slot) →
          PublicEndpoints.Represents (parallelPacks input).layout oldSite slot oldDummy (raw ∘ Sum.inr) →
          PhysicalReads B enum (by omega) field input active sites L slot y →
          ∀ sizeBound, (∑ c, (parallelPacks input).layout.width c) ≤ sizeBound →
          Nat.clog 2 (widthMultiplier e*sizeBound+1) ≤ w →
          let run := f.eval (Sum.elim (Sum.elim occ raw) (Sum.elim (motionWires enum pick shift) y))
          Ready e (populationPins (Sum.inr ∘ pins.live) oldField) (columns occupied oldField)
            (addressCode enum (binCode B.Bin)) seed (parallelPacks input)
            (jointTags B perm word input active sites L pick shift) (fun _ => true) oldSite slot
            (nextDummy e (parallelPacks input) slot oldDummy seed) run := by
  obtain ⟨C,p,make⟩ := jointAddress_frames B enum perm word
  refine ⟨C,p,?_⟩
  intro d hd w copies V E Data instData home field Src pins r k
  obtain ⟨keys,hs,saved,rep⟩ := make d hd w copies pins
  let full : Frame Src (Src ⊕ Fin E × Fin k) := liftKeys keys
  refine ⟨withOrientation full,?_,?_,?_⟩
  · apply (withOrientation_size full).trans
    simpa only [full,liftKeys,Frame.withInput_size,Frame.subst_size,Frame.select_size,
      Frame.initial_size,zero_add,Fintype.card_fin] using Nat.add_le_add_right hs 1
  · intro x j
    simp [withOrientation,full,liftKeys]
  · intro P bits input active sites L oldSite slot oldDummy nSeeds seed pick shift owner occ raw y present names phys S₀ total wordFit run
    let z := Sum.elim (motionWires enum pick shift) y
    let left := Sum.elim occ raw
    let x : Src → Bool := Sum.elim left z
    let bin := jointTags B perm word input active sites L pick shift
    have reads := jointReads_of_physical B enum home field input active sites L slot owner y hd phys pick shift
    have hx := rep input active sites L slot pick shift z reads
    have pass (j : Src) : full.eval x (.inl j) = x j := Frame.withInput_eval_inl _ _ _
    have lift (u) : full.eval x (.inr u) = keys.eval z (.inr u) := liftKeys_value keys left z u
    have read (j) : full.eval x (.inl (.inr j)) = keys.eval z (.inl j) := (pass _).trans (saved z j).symm
    have pop : PublicPopulation.Represents (addressedPins (Sum.inr ∘ pins.live) (fun u => Sum.inr ∘ pins.width u))
        (parallelPacks input).layout bin slot (addressCode enum (binCode B.Bin)) (full.eval x) := by
      refine ⟨?_,?_,?_,?_⟩
      · intro c
        exact (read _).trans (hx.active c)
      · intro u hu
        exact (read _).trans (hx.absent u hu)
      · intro c b hb
        simpa only [addressedPins,Function.comp_def,lift] using hx.address c b hb
      · intro c b hb
        simpa only [addressedPins,Function.comp_def,read] using hx.width c b hb
    exact ready_of_keys e (parallelPacks input) oldSite slot oldDummy bin seed (addressCode enum (binCode B.Bin))
      full (Sum.inr ∘ pins.live) (fun u => Sum.inr ∘ pins.width u) occupied oldField x pass present names pop total wordFit

end Shortening.PublicDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicDenseSiteReads

/-!
# The site preparation reads for the actual stable-order allocator

Sorting cable numbers changes neither a child site's pack, nor its point.
The same canonical motion and seed table therefore give its full physical
placement contract at the input of the checked dense-order successor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Cover Cover.Frame Cover.AddressCircuit Hecke Epoch Catalog Framed Crossing CombiningStep Packing PackMotions
open PreparedBins PublicSegments BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

/-- Select a stored field at an equal circuit depth. This transports just its
wire name, so the same field is read for every branch of the physical stage. -/
def fieldAtLevel {Site I Data : Type*} {a b : ℕ} (h : a=b) (f : FieldBit Site I a → Data) :
    FieldBit Site I b → Data := h ▸ f

/-- The serialized predecessor table supplies the two raw-site obligations
of both the dense site mover and the classifier, even when the physical
depth and the circuit depth are expressed differently. -/
theorem SegmentReady.fields_atLevel {D V E w lev z : ℕ} {S : Finset (HyperbolicHost (Cube D))}
    {Data P : Type*} {bits : P → ℕ} {N : Network D P bits} {site : N.Site ↪ Fin V} {row : N.Edge ↪ Fin E}
    {dummy : Fin E → N.Site} {pos : N.Site → SurfaceHost (Cube D) (lev+1)}
    {field : FieldBit (↥S) (Cube D) (lev+1) → Data} {mask : N.Edge → Bool} {x : Raw Data V E w w → Bool}
    (ready : SegmentReady S N site row dummy pos field mask x) (level : lev+1=z) :
    ∃ valid : ∀ v, relativeAt z (by omega) (levelCast level (pos v)) ∈ S,
      ∀ v j, x (.inr (.inl (site v,fieldAtLevel level field j))) =
        siteAtBits (by omega) (levelCast level (pos v)) (valid v) j := by
  cases level
  exact ⟨ready.valid,ready.payload⟩

variable {D n t m q copies d lev V E k w seeds : ℕ} [NeZero D]
    {P : Type} {bits : P → ℕ} {K : Type*}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*n)) (s : Stage t B.Bin lev child)
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) n)
    (sitesMem : ∀ i v, relative (lev+2*n) ((child i).site v) ∈ S)
    (hold : s.placed.old = movedOld (fun i => (child i).pack) ω (childSites child))
    (hchart : s.placed.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart)
    (hproject : s.placed.project = fun a => tileProject a.1)

private theorem dense_lift (v : s.input.layout.Site) :
    productProjection (lev+2*n+1) ((B.densePublicPlacement child s ω sitesMem hold hchart hproject).oldLift v) =
      (child v.1).site v.2 :=
  (Classical.choose_spec (exists_catalog_site_lifts (lev+2*n) S ((child v.1).site) (sitesMem v.1))).1 v.2

private theorem projLevel {I : Type} {a b : ℕ} (h : a=b) (x : HyperbolicHost I) :
    productProjection b x = levelCast h (productProjection a x) := by cases h; rfl

/-- Identify the physical seed table with the circuit seed table, whose
level expression may be written differently. -/
def seedLevel {D a b : ℕ} {A : Type} (level : a=b) :
    ((Cube D → Deck a) × A) ≃ ((Cube D → Deck b) × A) := level ▸ Equiv.refl _

private theorem seedLevel_tile {D a b : ℕ} {A : Type} (level : a=b) (s : (Cube D → Deck a) × A) (i : Cube D) :
    (seedLevel level s).1 i = deckCast level (s.1 i) := by cases level; rfl

private theorem seedLevel_bin {D a b : ℕ} {A : Type} (level : a=b) (s : (Cube D → Deck a) × A) :
    (seedLevel level s).2 = s.2 := by cases level; rfl

private theorem deckCast_rep {a b : ℕ} (h : a=b) (x : Deck a) : deckCast h x = (x.out : Deck b) := by
  cases h
  exact (QuotientGroup.out_eq' x).symm

set_option maxHeartbeats 1800000 in
/-- The raw site fields of the actual children and their shared selected
motions realize the stable-order placement, including every empty seed and
without constraining the payload of unused site IDs. -/
theorem dense_preFields_reads (enum : Fin q ≃ Cube D)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)
    (hd : 1 ≤ d) (level : lev+1 = d+2*n) (home : Fin V → Fin copies) (old : s.input.layout.Site ↪ Fin V)
    (owner : ∀ v, home (old v) = v.1) (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin seeds)
    {Data : Type*} (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data) (raw : Raw Data V E k w → Bool)
    (valid : ∀ v : s.input.layout.Site, relativeAt (d+2*n+2*n) (by omega)
      (levelCast (by omega) ((child v.1).site v.2)) ∈ S)
    (payload : ∀ (v : s.input.layout.Site) j, raw (.inr (.inl (old v,field j))) =
      siteAtBits (by omega) (levelCast (by omega) ((child v.1).site v.2)) (valid v) j) :
    let pat := sitePattern (n := n) B
    let physicalSeed := (seedLevel level).trans seed
    let radius := fun t : B.types => t.val.radius
    let pub := B.densePublicPlacement child s ω sitesMem hold hchart hproject
    let x := Sum.elim (motionWires enum (fun i => sampledChoice index (ω i))
      (fun i j => deckCast level ((ω i).2.2 j))) raw
    PlacementReads s.input s.label s.perm enum pat S home s.placed pub old physicalSeed.toEmbedding
      (preFields enum pat (candidateIndex B index) field seed (seedCode radius B.chart n) Prod.fst x) := by
  intro pat physicalSeed radius pub x
  let castSeed := seedLevel (D := D) (A := B.Bin) level
  let oldLevel : lev+2*n+1 = d+2*n+2*n := by omega
  have proj (v : s.input.layout.Site) : productProjection (d+2*n+2*n) (pub.oldLift v) =
      levelCast oldLevel ((child v.1).site v.2) := by
    rw [projLevel oldLevel,dense_lift B child s ω sitesMem hold hchart hproject]
  let code := fun a : (Cube D → Deck (lev+1)) × B.Bin => seedCode radius B.chart n (castSeed a)
  let tile := fun a : (Cube D → Deck (lev+1)) × B.Bin => (castSeed a).1
  have site := preFields_reads enum pat s.input s.label s.perm home s.placed pub old physicalSeed
    (candidateIndex B index) field (fun i => sampledChoice index (ω i)) (fun i j => deckCast level ((ω i).2.2 j))
    code tile raw (by change 0 < d+2*n+2*n; omega)
    (fun v => levelCast oldLevel ((child v.1).site v.2)) valid proj payload
    (fun v => by rw [owner]; exact congrArg (publicMoveCode radius B.chart n) (index.apply_symm_apply _))
    (fun v i => by rw [owner]; exact deckCast_rep level ((ω v.1).2.2 i))
    (fun a => congrArg (Fintype.equivFin _) (seedLevel_bin level a))
    (fun a i => (seedLevel_tile level a i).trans (deckCast_rep level (a.1 i)))
  have eq : preFields enum pat (candidateIndex B index) field physicalSeed code tile x =
      preFields enum pat (candidateIndex B index) field seed (seedCode radius B.chart n) Prod.fst x := by
    funext j
    rcases j with ⟨a,b|b⟩ | ⟨a,b|⟨c,b⟩⟩ | ⟨i,j⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · change seedBits enum pat physicalSeed code tile i j = seedBits enum pat seed (seedCode radius B.chart n) Prod.fst i j
      have selected : castSeed (physicalSeed.symm i) = seed.symm i := castSeed.apply_symm_apply _
      rcases j with b | ⟨i,j⟩
      · change decide (b=seedCode radius B.chart n (castSeed (physicalSeed.symm _))) = _
        rw [selected]; rfl
      · change deckWires _ ((castSeed (physicalSeed.symm _)).1 (enum i)) j = _
        rw [selected]; rfl
  exact eq ▸ site

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancyMerge

/-! # Merging the independent cable presence column

Each child occupies one public rectangle. Its presence column follows the same
permutation as its cable rows, while the existing merge translates its pointers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open PublicSegments Crossing
open VPVNP.VerifierNetwork (Frame)

variable {B X : Type*} [Fintype B] [Fintype X] {copies V E w : ℕ}

/-- One Boolean frame for presence and the existing merged table. Presence is direct wiring. -/
noncomputable def occupiedMerge
    (merge : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w)) :
    Frame (Fin copies × (Fin E ⊕ Raw B V E w w)) (Fin (copies*E) ⊕ Raw B (copies*V) (copies*E) w w) :=
  let child : Frame (Fin copies × (Fin E ⊕ Raw B V E w w)) (Fin copies × Raw B V E w w) :=
    Frame.initial fun z => (z.1,.inr z.2)
  (merge.subst child).withInput.select (Sum.elim (fun j =>
    let z := finProdFinEquiv.symm j
    Sum.inl (z.1,Sum.inl z.2)) Sum.inr)

/-- The merged table uses no extra gates for the presence column. -/
theorem occupiedMerge_size
    (merge : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w)) :
    (occupiedMerge merge).size = merge.size := by
  simp [occupiedMerge]

variable (merge : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w))
variable (x : Fin copies × (Fin E ⊕ Raw B V E w w) → Bool)

/-- The merged segment table is precisely the ordinary merger applied to the child tables. -/
theorem occupiedMerge_raw :
    (occupiedMerge merge).eval x ∘ Sum.inr = merge.eval (fun z => x (z.1,.inr z.2)) := by
  funext j
  simp only [Function.comp_apply,occupiedMerge,Frame.select_eval,Sum.elim_inr,Frame.withInput_eval_inr,Frame.subst_eval]
  apply congrArg (fun t => merge.eval t j)
  funext z
  exact Frame.initial_eval _ _ _

/-- Reading the presence column at a flat row reads the corresponding child bit. -/
theorem occupiedMerge_flag (i : Fin copies) (r : Fin E) :
    (occupiedMerge merge).eval x (.inl (flat i r)) = x (i,.inl r) := by
  simp only [occupiedMerge,Frame.select_eval,Sum.elim_inl,unflat_flat,Frame.withInput_eval_inl]

/-- The global presence bit holds exactly on the stable names of the parallel layout. -/
theorem occupiedMerge_occupied {Edge : Fin copies → Type*} (rows : ∀ i, Edge i ↪ Fin E)
    (present : ∀ i r, x (i,.inl r) = true ↔ r ∈ Set.range (rows i))
    (j : Fin (copies*E)) :
    (occupiedMerge merge).eval x (.inl j) = true ↔ j ∈ Set.range (parallelName rows) := by
  obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [show finProdFinEquiv (i,r) = flat i r from rfl,occupiedMerge_flag,present,parallelName_mem]

/-- Build every occupied child once before applying the merged directory reader.
The budget includes the shared pointer-offset circuit and no additional occupancy gates. -/
theorem occupied_children_frames (child : Fin copies → Frame X (Fin E ⊕ Raw B V E w w)) :
    ∃ (g : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w))
      (out : Frame X (Fin (copies*E) ⊕ Raw B (copies*V) (copies*E) w w)),
      MergeRows g ∧ out.size ≤ 2 + (∑ i, (child i).size) + copies*E*600*(w+1)^2 ∧
      ∀ y, out.eval y = (occupiedMerge g).eval (fun z => (child z.1).eval y z.2) := by
  obtain ⟨g,hg,hr⟩ := merge_frames B copies V E w
  obtain ⟨f,hf,he⟩ := exists_parallelFrames child
  let bank := f.select (fun j : Fin copies × (Fin E ⊕ Raw B V E w w) => ⟨j.1,j.2⟩)
  refine ⟨g,(occupiedMerge g).subst bank,hr,?_,?_⟩
  · simp only [Frame.subst_size,occupiedMerge_size,bank,Frame.select_size]
    omega
  · intro y
    have hbank : bank.eval y = fun z => (child z.1).eval y z.2 := by
      funext z
      simp only [bank,Frame.select_eval,he]
    funext j
    rw [Frame.subst_eval,hbank]

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicTraceMotion

/-!
# Recovering the shared forward motions from the concentration circuit

Each score trace reports one candidate and its pullback tile. The physical
site and histogram stages share the same inverse, computed once per pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Cover Cover.Frame Cover.AddressCircuit Epoch PublicSegments Hecke PreparedBins
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Compile the forward translation bank for all packs, using exactly the
one-hot motion and pullback key emitted by the concentration trace. -/
theorem traceMotion_frames :
    ∃ C e : ℕ, ∀ {D q : ℕ} (enum : Fin q ≃ Cube D) (B : Type) [Fintype B]
      (l m w copies : ℕ),
      ∃ f : Frame (PackTracePins B q l m w copies) (Motion (Fin m) q l copies),
        f.size ≤ 1+copies*(1+q*C*(l+1)^e) ∧
        ∀ (x : PackTracePins B q l m w copies → Bool) (pick : Fin copies → Fin m)
          (pull : Fin copies → Fin q → Deck l),
          (∀ i j, x (.inr (i,.inl j)) = true ↔ j = pick i) →
          (∀ i j, x (.inr (i,.inr j)) = keyWord q l (pull i) j) →
          f.eval x = motionWires enum pick (fun i => (pull i ∘ enum.symm)⁻¹) := by
  obtain ⟨C,e,make⟩ := inverseKey_frames
  refine ⟨C,e,?_⟩
  intro D q enum B inst l m w copies
  let Src := PackTracePins B q l m w copies
  obtain ⟨inv,hs,he⟩ := make q l
  let pins (i : Fin copies) : Frame Src (Fin (keyWidth q l)) :=
    Frame.initial (fun j => .inr (i,.inr j))
  let each (i : Fin copies) := inv.subst (pins i)
  obtain ⟨all,hall,out⟩ := Crossing.exists_parallelFrames
    (out := fun _ : Fin copies => ProductSlots q l) each
  let route : Motion (Fin m) q l copies → Src ⊕ (Σ _ : Fin copies, ProductSlots q l)
    | (i,.inl j) => .inl (.inr (i,.inl j))
    | (i,.inr j) => .inr ⟨i,j⟩
  refine ⟨all.withInput.select route,?_,?_⟩
  · have hsum : all.size ≤ 1+copies*inv.size := by simpa [each,pins] using hall
    exact hsum.trans (Nat.add_le_add_left (Nat.mul_le_mul_left copies hs) 1)
  · intro x pick pull flag key
    have hkey (i : Fin copies) : (pins i).eval x = keyWord q l (pull i) := by
      funext j; simpa only [pins,Frame.initial_eval] using key i j
    funext z
    rcases z with ⟨i,j|⟨c,j⟩⟩
    · simp only [Frame.select_eval,route,Frame.withInput_eval_inl,motionWires,Sum.elim_inl]
      exact Bool.eq_iff_iff.mpr ((flag i j).trans decide_eq_true_iff.symm)
    · simp only [Frame.select_eval,route,Frame.withInput_eval_inr,out,each,Frame.subst_eval,hkey,he,
        motionWires,Sum.elim_inr,productWires,Pi.inv_apply,Function.comp_apply,Equiv.symm_apply_apply]

set_option maxHeartbeats 900000 in
/-- The selector indices and forward translations obtained from a physical
concentration witness coincide with the candidate and shifts consumed by
the canonical site pattern. -/
theorem deckSample_motionWires {D q l l' n m copies : ℕ} (enum : Fin q ≃ Cube D)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)
    (level : l=l') (pick : Fin copies → Fin m) (pull : Fin copies → Fin q → Deck l) :
    let ω := fun i => deckSample enum index (pick i,pull i)
    motionWires enum (fun i => sampledChoice index (ω i))
      (fun i j => deckCast level ((ω i).2.2 j)) =
      motionWires enum pick (fun i j => deckCast level ((pull i ∘ enum.symm)⁻¹ j)) := by
  cases level
  dsimp only
  have h (i : Fin copies) : sampledChoice index (deckSample enum index (pick i,pull i)) = pick i :=
    index.symm_apply_apply (pick i)
  simp_rw [h]
  rfl

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenCalibratedPhysicalWidth

/-!
# Compiled physical sample traces at an externally supplied word width

Predecessor and successor records can share one public word width across
the full epoch. Every width that accommodates the count bank and scores
yields the calibrated physical trace, with explicit gate costs at that width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PreparedBins PackMotions PublicPopulation Hecke
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D n N : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- The actual cable histogram and the same selector that realizes the calibrated
constant compose with one tile-volume factor per child. The physical trace
decodes the bits of this composite on each admissible classified input. -/
theorem classifiedTraceAtWidth_frames (compiled : CompiledAt.{u} B n N) :
    ∃ P A p C e : ℕ, 0 < P ∧ ∀ (d r k : ℕ) (_ : 0 < d) (_ : 1 ≤ r) (_ : d+1 = r+2*n) (hk : 0 < k)
      {Data : Type*} [Fintype Data] (sites rows nameWidth H w : ℕ) (home : Fin rows → Fin k)
      (field : FieldBit (↥S) (Cube D) (d+1+2*n) → Data),
      let vol := Fintype.card (Cube D → Deck (d+1))
      P < 2^w → H < 2^w → packRunWidth vol P k H ≤ w →
      ∃ (table : Frame (Classified Data (↥B.types) sites rows nameWidth w) (B.SelectionTables n (d+1) w k))
        (selector : Frame (B.SelectionTables n (d+1) w k) (B.SelectionPins n (d+1) w k)),
        (∀ T, rows ≤ T → w ≤ Nat.clog 2 (T+1) →
          (selector.subst table).size ≤ 1+(rows+k*(vol+1))*A*(Nat.clog 2 (T+vol+2)+1)^p +
            (1+k*(vol*C*(d+1+w+1)^e))) ∧
        ∀ {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
          (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child)),
          (∀ i a, (child i).active a = true → dist ((child i).midpoint a) ((child i).site ((child i).pack.layout.src a)) ≤
            dist ((child i).site ((child i).pack.layout.src a)) ((child i).site ((child i).pack.layout.dst a))/2) →
          ∀ (slot : (parallelPacks (fun i => (child i).pack)).layout.Edge ↪ Fin rows) (_ : ∀ a, home (slot a) = a.1)
            (x : Classified Data (↥B.types) sites rows nameWidth w → Bool),
            PhysicalReads B (factorEnum D) (by omega) field (fun i => (child i).pack) (fun i => (child i).active)
              (childSites child) L slot x →
            (∀ i, (∑ a, (child i).pack.layout.width a) ≤ H) →
            B.PhysicalTrace child L selector (table.eval x) hk N ∧
              (selector.subst table).eval x = selector.eval (table.eval x) := by
  obtain ⟨A,p,tables⟩ := classifiedTablesAtWidth B (factorEnum D) (candidateEnum D n)
  obtain ⟨P,C,e,hP,make⟩ := compiled
  refine ⟨P,A,p,C,e,hP,?_⟩
  intro d r k hd hr level hk Data instData sites rows nameWidth H w home field vol den hH width
  obtain ⟨table,hs,reads⟩ := tables r (d+1) hr level w k sites rows nameWidth home field
  obtain ⟨selector,ht,run⟩ := make d k w hd hk den
  refine ⟨table,selector,?_,?_⟩
  · intro T hrows hw
    rw [Frame.subst_size]
    exact Nat.add_le_add (hs T hrows hw) ht
  · intro Port bits K child L midpoint slot owner x input cap
    obtain ⟨hz,hcount⟩ := reads (fun i => (child i).pack) (fun i => (child i).active) (childSites child)
      L slot owner x input H hH cap
    exact ⟨run child L midpoint (table.eval x) H hz hcount width,funext (Frame.subst_eval selector table x)⟩

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridFineCapacity

/-! # Public per-copy capacity for the initial site's private bank

Each guessed internal or supplied crossing wire has at least one real endpoint at
the cell. A supplied external bit has its own attached vertex. Their combined compact
length is at most three times the number of retained trivalent vertices. Public block
capacities and the fixed route congestion bound therefore suffice for every copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing CellAddresses Finset
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] (N : Network D P (fun _ => 1))
variable {C : Type} (cell : N.Site → C) (c : C)

private abbrev Endpoint := P ⊕ N.Edge × Bool

private def endpoint : Endpoint N → N.Site :=
  Sum.elim N.attach (fun eb => if eb.2 then N.dst eb.1 else N.src eb.1)

private noncomputable def endpointAt :
    N.InsideEdge cell c ⊕ Supplied N cell c → {e : Endpoint N // cell (endpoint N e) = c}
  | .inl e => ⟨.inr (e.val,false),e.property.1⟩
  | .inr (.inl e) =>
    if hs : cell (N.src e.val.val) = c then ⟨.inr (e.val.val,false),hs⟩
    else ⟨.inr (e.val.val,true),e.property.resolve_left hs⟩
  | .inr (.inr p) => ⟨.inl p.val,p.property⟩

omit [Fintype P] in
private theorem endpointAt_inj : Function.Injective (endpointAt N cell c) := by
  let key : Endpoint N → P ⊕ N.Edge := Sum.elim Sum.inl (fun e => Sum.inr e.1)
  have hk (z : N.InsideEdge cell c ⊕ Supplied N cell c) :
      key (endpointAt N cell c z).val = (match z with
        | .inl e => .inr e.val
        | .inr (.inl e) => .inr e.val.val
        | .inr (.inr p) => .inl p.val) := by
    rcases z with z | (z | z)
    · rfl
    · by_cases hs : cell (N.src z.val.val) = c <;> simp [endpointAt,hs,key]
    · rfl
  rintro (a | (a | a)) (b | (b | b)) h <;> have he := congrArg (key ∘ Subtype.val) h <;>
    simp only [Function.comp_apply,hk,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq] at he ⊢
  · exact Subtype.ext he
  · exact False.elim (b.val.property (he ▸ a.property.1.trans a.property.2.symm))
  · exact False.elim (a.val.property (he.symm ▸ b.property.1.trans b.property.2.symm))
  · exact Subtype.ext (Subtype.ext he)
  · exact Subtype.ext he

/-- The fine cell bank stores each guessed and supplied bit at most once per actual
incident endpoint. Thus every trivalent routed cell fits into three words per fine site. -/
theorem stride_le_sites (tri : N.Trivalent) :
    GridBoxes.stride N cell c ≤ 3 * Fintype.card {v : N.Site // cell v = c} := by
  let S := univ.filter fun v => cell v = c
  have hu (p : Supplied N cell c) : suppliedWidth N cell c p = 1 := by
    rcases p with e | p
    · exact tri.1 _
    · rfl
  have hsize : GridBoxes.stride N cell c = Fintype.card (N.InsideEdge cell c ⊕ Supplied N cell c) := by
    simp only [GridBoxes.stride,guessedSize,suppliedSize,tri.1,hu,sum_const,card_univ,nsmul_eq_mul,
      mul_one,Fintype.card_sum,Nat.cast_id]
  rw [hsize]
  apply (Fintype.card_le_of_injective _ (endpointAt_inj N cell c)).trans
  have hf := sum_card_fiberwise_eq_card_filter (univ : Finset (Endpoint N)) S (endpoint N)
  simp only [S,mem_filter,mem_univ,true_and] at hf
  rw [Fintype.card_subtype,← hf]
  have hdeg (v : N.Site) : (univ.filter fun e => endpoint N e = v).card ≤ 3 := tri.2 v
  calc
    _ ≤ ∑ _v ∈ S, 3 := sum_le_sum fun v _ => hdeg v
    _ = _ := by simp [S,Fintype.card_subtype,Nat.mul_comm]

variable {G J : Type} [Group G] [Fintype G] {step : J → G} {invStep : ∀ j, ∃ i, step i = (step j)⁻¹}
    {n : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach)
    (order : Fin (Fintype.card G) ≃ G) (slots : ℕ) (fit : n ≤ slots) {s h : ℕ}
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (r : Routed N (N.slotPlace input inject order slots fit) step invStep
      (endpointBudget slots s (Fintype.card G)) h)

/-- Uniform public upper bound on the number of actual retained vertices, also an
upper bound on the number of named unary positions in this one-copy cell. -/
def siteCapacity (V slots s h : ℕ) := blockWidth slots V + blockWidth s V +
  (8*(endpointBudget slots s V)*(h+1) + Nat.clog 2 V)

omit [Fintype P] in
/-- Ordered initial placement and all private route choices meet the same integral cap. -/
theorem routed_capacity (hv : Fintype.card N.Site ≤ s) (g : G) :
    Fintype.card {v : (N.subdivide (wireRoutes position r)).Site // GridPlacement.cell position r v = g} ≤
      siteCapacity (Fintype.card G) slots s h := by
  rw [routed_site_count]
  apply Nat.add_le_add (occupancy_slots N input inject order slots fit hv g) (r.visits g)

/-- The complete live per-copy bank fits in this public capacity before private staging
or reported-use suffixes are attached. -/
theorem routed_stride (tri : N.Trivalent) (hv : Fintype.card N.Site ≤ s) (g : G) :
    GridBoxes.stride (N.subdivide (wireRoutes position r)) (GridPlacement.cell position r) g ≤
      3*siteCapacity (Fintype.card G) slots s h :=
  (stride_le_sites _ _ g (N.trivalent_subdivide tri _)).trans (Nat.mul_le_mul_left 3
    (routed_capacity N input inject order slots fit position r hv g))

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end
