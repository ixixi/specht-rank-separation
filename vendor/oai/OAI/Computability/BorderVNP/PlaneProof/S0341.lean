module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0331
public import OAI.Computability.BorderVNP.PlaneProof.S0257
public import OAI.Computability.BorderVNP.PlaneProof.S0298
public import OAI.Computability.BorderVNP.PlaneProof.S0272
public import OAI.Computability.BorderVNP.PlaneProof.S0332
public import OAI.Computability.BorderVNP.PlaneProof.S0229
public import OAI.Computability.BorderVNP.PlaneProof.S0127
public import OAI.Computability.BorderVNP.PlaneProof.S0145
public import OAI.Computability.BorderVNP.PlaneProof.S0313
public import OAI.Computability.BorderVNP.PlaneProof.S0256
public import OAI.Computability.BorderVNP.PlaneProof.S0016
public import OAI.Computability.BorderVNP.PlaneProof.S0311
public import OAI.Computability.BorderVNP.PlaneProof.S0250

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedExtent

/-! # Exact staged site extent from the live endpoints

The virtual scan groups incoming bits by their actual site row and the binary
addition includes its old private work. A hole receives zero from both inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork Word
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0292 (virtual_rep)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0150 (literals capacity)
open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- No live endpoints touch a row outside the image of the physical site table.
The virtual scan returns a zero incidence sum there. -/
theorem incoming_hole {x : σ → Bool} (h : Views.EndpointData N F siteID edgeID portID x)
    (fit : ∀ v, incoming N v < 2^w) (i : Fin s) (hi : i ∉ Set.range siteID) :
    value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j)) = 0 := by
  have hv := CellAddressViews.marker_value N siteID (fun _ => 0) siteID edgeID portID (Views.fields F)
    (virtual_rep N F siteID edgeID portID h) (capacity N siteID fit) i 2
  have outside (v : N.Site) : siteID v ≠ i := fun he => hi ⟨v,he⟩
  let : IsEmpty (N.InsideEdge siteID i) := ⟨fun z => outside _ z.property.1⟩
  let : IsEmpty (Supplied N siteID i) := ⟨fun z => by
    rcases z with e | p
    · exact e.property.elim (outside _) (outside _)
    · exact outside _ p.property⟩
  simpa [Views.frame,guessedSize,siteSize,suppliedSize] using hv

variable (work : Frame σ (Fin s × Fin w))

private noncomputable def operands : Frame σ (Fin s × Bool × Fin w) :=
  (parallelFrame work (Views.frame F)).select fun z =>
    if z.2.1 then .inr (.inr (.inr (2,z.1)),z.2.2) else .inl (z.1,z.2.2)

/-- Fixed arithmetic circuit producing every work-plus-incoming width at once.
Endpoint pins suffice to determine the incidence area before any staging
columns or owning cells have been assigned. -/
theorem exists_extent : ∃ f : Frame σ (Fin s × Fin w),
    f.size ≤ work.size + (Views.frame F).size + 1 + s*3*(100*(w+1)^2) ∧
    ∀ x i, let a := value (fun j => work.eval x (i,j))
      let b := value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j))
      a+b < 2^w → value (fun j => f.eval x (i,j)) = a+b := by
  let expr : WidthExpr Bool := .binary .add (.field false) (.field true)
  obtain ⟨f,hs,hf⟩ := exists_words (operands F work) id (fun _ => expr)
  refine ⟨f,?_,?_⟩
  · simpa [operands,expr,WidthExpr.nodes] using hs
  · intro x i a b fit
    let args := fun t => value (fun j => (operands F work).eval x (i,t,j))
    have ha : args false = a := by simp [args,a,operands]
    have hb : args true = b := by simp [args,b,operands]
    have hev : expr.eval args = a+b := by simp [expr,WidthExpr.eval,Op.apply,ha,hb]
    rw [← hev]
    apply hf x i
    exact ⟨value_lt _,value_lt _,(show expr.eval args < 2^w from hev.trans_lt fit)⟩

/-- The incidence scan and extent addition produce a hole-free row image of
the full current site bank, including self-loops and external ports. -/
theorem extent_covers {x : σ → Bool} (rep : Views.EndpointData N F siteID edgeID portID x)
    (state : N.Site → Site) (hin : ∀ v, (state v).incoming = incoming N v)
    (old : Covers siteID (fun v => (state v).work) work x) (room : ∀ v, (state v).size < 2^w)
    (f : Frame σ (Fin s × Fin w))
    (hf : ∀ i, let a := value (fun j => work.eval x (i,j))
      let b := value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j))
      a+b < 2^w → value (fun j => f.eval x (i,j)) = a+b) :
    Covers siteID (fun v => (state v).size) f x := by
  have fit (v : N.Site) : incoming N v < 2^w := by
    rw [← hin v]
    exact (Nat.le_add_left _ _).trans_lt (room v)
  constructor
  · intro v
    have h := hf (siteID v)
    dsimp only at h
    rw [old.live,Views.input_size N F siteID edgeID portID rep fit,← hin v] at h
    exact h (room v)
  · intro i hi
    have h := hf i
    dsimp only at h
    rw [old.hole i hi,incoming_hole N F siteID edgeID portID rep fit i hi,Nat.zero_add] at h
    exact h (Nat.two_pow_pos _)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkRouting

/-! # Routing previous extents and birth words to their permanent site rows

The full old rectangle is reused verbatim. The new part contains one template
per public seed name. Vacant seed slots read a common zero gate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows ParseBatchSort VPVNP.VerifierNetwork BankJoint
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0199 (zero zero_size false_word)
open scoped Classical

variable {σ B : Type*} {A : Type} [Fintype σ] [Fintype A] [Fintype B] {s n w : ℕ}

/-- Pad a publicly named source table to its full rectangle. Every missing
row uses the same zero gate, independently of its number of pins. -/
noncomputable def pad (name : A ↪ Fin n) (f : Frame σ (A × B)) : Frame σ (Fin n × B) :=
  (parallelFrame f zero).select fun z =>
    if h : z.1 ∈ Set.range name then .inl (h.choose,z.2) else .inr ()

theorem pad_size (name : A ↪ Fin n) (f : Frame σ (A × B)) : (pad name f).size ≤ f.size+1 := by
  simpa [pad] using Nat.add_le_add_left (zero_size (σ := σ)) f.size

theorem pad_live (name : A ↪ Fin n) (f : Frame σ (A × B)) (x : σ → Bool) (a : A) (j : B) :
    (pad name f).eval x (name a,j) = f.eval x (a,j) := by
  have h : name a ∈ Set.range name := ⟨a,rfl⟩
  simp only [pad,Frame.select_eval,dite_eq_left h,parallelFrame_eval_inl,name.injective h.choose_spec]

theorem pad_hole (name : A ↪ Fin n) (f : Frame σ (A × B)) (x : σ → Bool) (i : Fin n)
    (hi : i ∉ Set.range name) (j : B) : (pad name f).eval x (i,j) = false := by
  simp only [pad,Frame.select_eval,dite_eq_right hi,parallelFrame_eval_inr,zero,Frame.step_eval,StatementCircuit.Expr.eval]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable (seed : A ↪ Fin n) (old : Frame σ (Fin s × Fin w))
variable (birth : Frame σ ((A × TemplateSite e) × Fin w))

private noncomputable def seeded := pad seed (birth.select fun z : A × TemplateSite e × Fin w => ((z.1,z.2.1),z.2.2))

/-- Concatenate the old extents and the actual birth work in precisely the
same row order as the physical sewn network. -/
noncomputable def route : Frame σ (Fin (siteCapacity e s n) × Fin w) :=
  (parallelFrame old (seeded e seed birth)).select fun z =>
    match finSumFinEquiv.symm z.1 with
    | .inl i => .inl (i,z.2)
    | .inr r =>
      let h := finProdFinEquiv.symm r
      .inr (h.1,(Fintype.equivFin (TemplateSite e)).symm h.2,z.2)

theorem route_size : (route e seed old birth).size ≤ old.size+birth.size+1 := by
  have h := pad_size seed (birth.select fun z : A × TemplateSite e × Fin w => ((z.1,z.2.1),z.2.2))
  simp only [Frame.select_size] at h
  simp only [route,Frame.select_size,parallelFrame_size,seeded]
  omega

theorem route_old (x : σ → Bool) (v : Fin s) (j : Fin w) :
    (route e seed old birth).eval x (finSumFinEquiv (.inl v),j) = old.eval x (v,j) := by
  simp [route]

theorem route_birth (x : σ → Bool) (a : A) (v : TemplateSite e) (j : Fin w) :
    (route e seed old birth).eval x (siteSlot e s (seed a) v,j) = birth.eval x ((a,v),j) := by
  simp only [route,siteSlot,Frame.select_eval,Equiv.symm_apply_apply,parallelFrame_eval_inr,seeded,pad_live]

/-- For any sparse set of old sites, the routed words cover the same live
rows as the physical site names. -/
theorem route_covers {P : Type} {bits : P → ℕ} (p : Pack D P bits K) (siteID : p.layout.Site ↪ Fin s)
    (x : σ → Bool) (prev : p.layout.Site → ℕ) (fresh : A → TemplateSite e → ℕ)
    (hp : Covers siteID prev old x)
    (hf : ∀ a v, value (fun j => birth.eval x ((a,v),j)) = fresh a v) :
    Covers (siteRows e p siteID seed) (Sum.elim prev fun z => fresh z.1 z.2) (route e seed old birth) x := by
  constructor
  · rintro (v | ⟨a,v⟩)
    · change value (fun j => (route e seed old birth).eval x (finSumFinEquiv (.inl (siteID v)),j)) = prev v
      simpa only [route_old] using hp.live v
    · change value (fun j => (route e seed old birth).eval x (siteSlot e s (seed a) v,j)) = fresh a v
      simpa only [route_birth] using hf a v
  · intro i hi
    obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective i
    cases u with
    | inl i =>
      have hv : i ∉ Set.range siteID := by rintro ⟨v,rfl⟩; exact hi ⟨.inl v,rfl⟩
      simpa only [route_old] using hp.hole i hv
    | inr r =>
      obtain ⟨⟨a,k⟩,rfl⟩ := finProdFinEquiv.surjective r
      obtain ⟨v,rfl⟩ := (Fintype.equivFin (TemplateSite e)).surjective k
      have ha : a ∉ Set.range seed := by rintro ⟨b,rfl⟩; exact hi ⟨.inr ⟨b,v⟩,rfl⟩
      simpa only [route,Frame.select_eval,Equiv.symm_apply_apply,parallelFrame_eval_inr,seeded,
        pad_hole _ _ _ _ ha] using false_word (w := w)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkParallel

/-! # Concatenating child work rows at a normalized sewing node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Shortening.PublicParallel ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {σ : Type*} [Fintype σ] {w : ℕ}
variable {fan V : ℕ}

/-- Concatenate the site words at the input of the next normalized stage.
The preceding frame has already shared all child computations. -/
noncomputable def parallelRows (children : Frame σ (Fin fan × Fin V × Fin w)) : Frame σ (Fin (fan*V) × Fin w) :=
  children.select fun z => let i := finProdFinEquiv.symm z.1; (i.1,i.2,z.2)

/-- Holes in the parallel row numbering come from the corresponding child
rectangle. All other entries retain the exact previous extent. -/
theorem parallel_covers {X : Fin fan → Type*} (names : ∀ i, X i ↪ Fin V) (amount : ∀ i, X i → ℕ)
    (children : Frame σ (Fin fan × Fin V × Fin w)) (x : σ → Bool)
    (h : ∀ i, Covers (names i) (amount i) (children.select fun z => (i,z)) x) :
    Covers (parallelName names) (fun z => amount z.1 z.2) (parallelRows children) x := by
  have atRow (i : Fin fan) (r : Fin V) (j : Fin w) :
      (parallelRows children).eval x (flat i r,j) = children.eval x (i,r,j) := by
    simp only [parallelRows,Frame.select_eval,unflat_flat]
  constructor
  · rintro ⟨i,v⟩
    change value (fun j => (parallelRows children).eval x (flat i (names i v),j)) = amount i v
    simpa only [atRow,Frame.select_eval] using (h i).live v
  · intro i hi
    obtain ⟨⟨a,r⟩,rfl⟩ := finProdFinEquiv.surjective i
    have hr : r ∉ Set.range (names a) := fun he => hi ((parallelName_mem names a r).mpr he)
    change value (fun j => (parallelRows children).eval x (flat a r,j)) = 0
    simpa only [atRow,Frame.select_eval] using (h a).hole r hr

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankRoundModels

/-! # Exact local contraction for every installed site of a combining round

The public interval order determines the list of inherited equality checks.
Permuting that list preserves all observations and thus every weight, while
the profile and paid birth programs directly realize the new physical factors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open InheritedProfile CellSparse
open scoped Classical

/-- Retaining the same cut rows in a different enumeration preserves every signed observation. -/
theorem Site.retain_observe_perm (s : Site) (n : ℕ) {a b : List Slice}
    (h : a.Perm b) (bank : ℕ → Bool) : (s.retain n a).observe bank = (s.retain n b).observe bank := by
  simp only [Site.observe_retain]
  congr 1
  exact propext (forall_congr' fun _ => imp_congr_left h.mem_iff)

/-- The contraction therefore survives reordering the newly emitted intrinsic interval list. -/
theorem Site.retain_value_perm {R : Type*} [AddCommMonoid R] (s : Site) (n : ℕ) {a b : List Slice}
    (h : a.Perm b) (weight : List (Bool × Option ℕ) → R) (input : Fin n → Bool) :
    (s.retain n a).value weight input = (s.retain n b).value weight input := by
  change (∑ g : Fin (s.work+s.incoming) → Bool, ((s.retain n a).observe (bits g input)).elim 0 weight) =
    ∑ g : Fin (s.work+s.incoming) → Bool, ((s.retain n b).observe (bits g input)).elim 0 weight
  exact Finset.sum_congr rfl fun g _ => congrArg (fun o => Option.elim o 0 weight) (s.retain_observe_perm n h (bits g input))

variable {D m ne ns np oe : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] [Fintype S] {bits : P → ℕ} (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (binName : S → ℕ) (position : e.Entry → ℕ) (oldID : p.layout.Edge ↪ Fin oe)
    (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)
    (hin : ∀ v, (old v).incoming = incoming p.layout v) (loc : ∀ v, (old v).Local)
    (sorted : ∀ v, (cuts v).Perm (layerCuts e p bin perm binName positive first q v oldID edgeID portID))

local notation3 "G₀" => (output e p bin perm positive first q).layout
local notation3 "installed₀" => roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts
local notation3 "size₀" => roundSites_incoming e p bin perm positive first q binName position siteID edgeID portID old cuts

include hin loc sorted in
/-- All installed sparse state is local to its finite work and input extents. -/
theorem roundSites_local (v : (G₀).Site) : (installed₀ v).Local := by
  change SiteShape e p S at v
  rcases v with v | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · exact (old v).local_retain (loc v) (cuts v) _
      ((Layer.covers_perm (sorted v) (layer_covers e p bin perm binName positive first q v oldID edgeID portID)).castOld (hin v))
  · exact origin_local e p bin perm positive first q a siteID edgeID portID
  · exact terminal_local e p bin perm positive first q a siteID edgeID portID binName t
  · exact PaidSite.physical_local e p bin perm positive first q a i v edgeID portID position

variable (values : ℕ → K) (paid : ∀ i, values (position i) = e.entry i)
    (models : ∀ v, (old v).Models p.layout oldID portID v (hin v) (fieldWeight values) p.table)

include loc sorted paid models in
/-- Every retained and newly created site's actual program realizes exactly its
field-valued local factor after the full sum over its private auxiliary bits. -/
theorem roundSites_models (v : (G₀).Site) :
    (installed₀ v).Models G₀ edgeID portID v (size₀ v) (fieldWeight values) (output e p bin perm positive first q).table := by
  change SiteShape e p S at v
  rcases v with v | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · intro z x
    exact ((old v).retain_value_perm (incoming G₀ (.inl v)) (sorted v) (fieldWeight values) _).trans
      (retained_models e p bin perm binName positive first q v oldID edgeID portID (old v) (hin v) (loc v)
        (fieldWeight values) (models v) z x)
  · exact origin_models e p bin perm positive first q a siteID edgeID portID (fieldWeight values) (by simp [fieldWeight])
  · exact terminal_models e p bin perm positive first q a siteID edgeID portID binName t (fieldWeight values) (by simp [fieldWeight])
  · exact PaidSite.models_birth e p bin perm positive first q a i v edgeID portID position values paid

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistorySiteModelRows

/-! # Cable and port names carried by the private-program replay

Each state has the physical row names read by its successor. The child's
rectangular cable index is the one sorted by the public stage, and the
attained successor carries the sparse row IDs of the stage's second save.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Packing Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {I P K : Type} [Fintype I] [Fintype P] [Field K]
  {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (directory : F.SiteRows)

/-- Actual capacity and sparse row witnesses of a coherent private-site traversal. -/
structure SiteModelRows where
  /-- Rectangular cable capacity at each level of the saved program. -/
  capacity : ℕ → ℕ
  /-- Cable identifiers actually used in each attained state. -/
  edges : ∀ n (x : A n), (view n x).pack.layout.Edge ↪ Fin (capacity n)
  /-- The parallel rectangle has one block for every selected child. -/
  inputCap : ∀ i c, (F.stage i c).rowCount = k*capacity i.val
  /-- Public cable slots are the same parallel block-and-row indices as in the child models. -/
  inputRows : ∀ i c z, ((F.stage i c).slot z).val = (parallelName (fun j => edges i.val (c j)) z).val
  /-- The destination's rectangular capacity agrees with the dense-save receipt. -/
  savedCap : ∀ i c q, capacity (i.val+1) = store.capacity i c q
  /-- Public IDs on the saved state are the actual occupied sparse result cable IDs. -/
  savedRows : ∀ i c q, HEq (edges (i.val+1) (F.advance i c q))
    (CutCircuit.denseRows ((F.stage i c).result e q).pack.layout (store.number i c q))
  /-- Exterior port rows have the parallel copy-block capacity. -/
  portCap : ∀ i : Fin b, directory.nPort (i.val+1) = k*directory.nPort i.val
  /-- Each copy has its original exterior ports at the actual offset assigned to that copy. -/
  portRows : ∀ (i : Fin b) u, (directory.ports (i.val+1) u).val =
    (Inherited.Parallel.portRows k (directory.ports i.val) u).val

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedSeedPacket

/-! # Compiled immutable seed packets with physical resource bounds

The public finite gate list first computes intrinsic addresses from the real
pointer and width registers. It then serializes the origin, terminal and paid
records. Every intermediate arithmetic fit follows from the common tile cap
and one binary word-width bound chosen before the geometry and histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
open Inherited BankSite BankJoint ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (first : Fin D × Bool) (hm : 0 < m) {S : Type} [Fintype S] {n s k u C d h w : ℕ}
    (seed : S ↪ Fin n) {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w σ)
    (counts : Frame σ (S × Option (Fin e.count) × Fin w))

include hm in
/-- A single bounded gate list emits every intrinsic seed packet, using the
real histogram and cell pointer/width columns on every admissible input. -/
theorem exists_seedPackets :
    ∃ f : Frame σ (S × Output e first × Fin w),
      f.size ≤ counts.size+(Views.frame F).size+6+Fintype.card S *
        ((adjustNodes e + BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2)) ∧
      ∀ {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
        (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (q : Counts e p bin perm)
        (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k) (portID : P ↪ Fin u),
        let G := (output e p bin perm positive first q).layout
        let site := siteRows e p oldSite seed
        let edge := outputRows e p bin perm positive first q oldEdge seed
        ∀ (cell : G.Site → Fin C) (aux : G.Site → ℕ) (x : σ → Bool), Represents G cell aux site edge portID F x →
          (∀ a i, value (fun j => counts.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val) →
          ∀ (prior payload : p.layout.Site → ℕ) (M : ℕ),
          (∀ c, localRecords G true (Sum.elim prior (fun _ => 0))
            (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
            (fun v => cell v = c) ≤ M) →
          addressCoefficient e first * (BankCharges.bound e * M + M + 1) < 2^w →
          ∀ a (z : Output e first),
            value (fun j => f.eval x (a,z,j)) =
              (Packet.fieldList Packet.record (emitted e first (relativeRaw e p bin perm positive first q a edge portID) z.1))[z.2.val]?.getD 0 := by
  obtain ⟨source,hs,he⟩ := exists_relativeRawFrame e seed F counts
  obtain ⟨f,hf,run⟩ := exists_packetFrame e first w source
  refine ⟨f,?_,?_⟩
  · simp only [Nat.add_mul,Nat.mul_add] at hf ⊢
    omega
  · intro P _ bits p bin perm positive q oldSite oldEdge portID G site edge cell aux x rep hcount prior payload M cap room a z
    let U := BankCharges.bound e*M+M
    have hpos : 0 < addressCoefficient e first := by unfold addressCoefficient; omega
    have hU : U < 2^w := (Nat.lt_succ_self U).trans_le (Nat.le_mul_of_pos_left _ hpos) |>.trans room
    have hi : ∀ v, incoming G v < 2^w := fun v =>
      (incoming_le_cap e p bin perm positive first q cell prior payload M cap v).trans_lt ((Nat.le_add_left _ _).trans_lt hU)
    have hv := he p bin perm positive first q oldSite oldEdge portID cell aux x rep hi a (hcount a)
      (fun v => (seed_slab_le e p bin perm positive first q cell prior payload M cap a v).trans_lt hU)
    let raw := relativeRaw e p bin perm positive first q a edge portID
    have wordRoom : addressCoefficient e first * (max (BankCharges.bound e*M) U+1) < 2^w := by
      rwa [max_eq_right (Nat.le_add_right _ _)]
    obtain ⟨hfit,words⟩ := fits_physical e first p bin perm positive q hm cell prior payload M cap a raw (fun _ => rfl)
      (relative_location_le e p bin perm positive first q cell prior payload M cap edge portID a) wordRoom
    have h := run x a
    dsimp only at h
    rw [funext hv] at h
    exact h hfit z (words z)

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedHookQuery

/-! # Batch lookup of matched block counts at immutable hook destinations

Every hook candidate uses its dynamic successor destination pointer. The
table keys are the stable seed-terminal site rows, and every lookup reads
the one multiplicity word of its owning seed. One sort/scan serves all rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open InheritedProfile BankSite BankJoint ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

/-- One possible terminal hook per old cable, direction, and source/destination end. -/
abbrev Row (old D : ℕ) := Fin old × Fin D × Bool

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n old sites np C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))

/-- The actual reserved successor edge row at the selected end of a matched band. -/
def candidate (r : Row old D) : Fin (edgeCapacity e old n) :=
  bandCandidate e n (if r.2.2 then 0 else 1) r.1 (some (r.2.1,true))

/-- Public destination-site key of an inserted terminal. -/
noncomputable def terminalIndex : S × (Fin D × Bool) ↪ Fin (2^d) where
  toFun t := F.sites (siteSlot e sites (seed t.1) (.inr (.inl t.2)))
  inj' := by
    rintro ⟨a,u⟩ ⟨b,v⟩ eqn
    have h := F.sites.injective eqn
    have h' := finProdFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective h))
    exact Prod.ext (seed.injective (congrArg Prod.fst h'))
      (Sum.inl.inj (Sum.inr.inj ((Fintype.equivFin (TemplateSite e)).injective (congrArg Prod.snd h'))))

private abbrev Input := σ ⊕ (S × Option (Fin e.count) × Fin w)

private def table (t : S × (Fin D × Bool)) (j : Fin w) : Expr (Input (σ := σ) (S := S) e (w := w)) :=
  .input (.inr (t.1,none,j))

private def query (r : Row old D) (j : Fin d) : Expr (Input (σ := σ) (S := S) e (w := w)) :=
  .input (.inl (F.ptr (.inl (.inr (candidate e (n := n) r))) j))

/-- A single fixed weighted lookup network serves the entire array of hook candidates. -/
noncomputable def matched : Frame σ (Row old D × Fin w) :=
  (PackedLookup.lookup (PackedHistogram.layout (S × (Fin D × Bool)) (Row old D))
    (terminalIndex e seed F) (table (σ := σ) (S := S) e) (query (S := S) e F)).subst counts.withInput

/-- The lookup cost is quasilinear in terminal/candidate count and polynomial in word lengths. -/
theorem matched_size :
    (matched e seed F counts).size ≤ counts.size + PackedDeckScore.queryCost
      (PackedDeckScore.batchBits (S × (Fin D × Bool)) (Row old D)) d w := by
  rw [matched,Frame.subst_size,Frame.withInput_size]
  apply Nat.add_le_add_left
  simpa only [PackedLookup.lookup,PackedDeckScore.queryCost,PackedDeckScore.batchBits,Nat.mul_one] using
    PackedHistogram.queries_size (PackedHistogram.layout (S × (Fin D × Bool)) (Row old D))
      (fun t => PackedHistogram.fixed ((terminalIndex e seed F) t)) (table (σ := σ) (S := S) e)
      (query (S := S) e F) 1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)

/-- Bitwise lookup at any legal stable terminal pointer. -/
theorem matched_value (x : σ → Bool) (r : Row old D) (t : S × (Fin D × Bool))
    (h : value (x ∘ F.ptr (.inl (.inr (candidate e (n := n) r)))) = (terminalIndex e seed F t).val) :
    value (fun j => (matched e seed F counts).eval x (r,j)) =
      value (fun j => counts.eval x (t.1,none,j)) := by
  let y := counts.withInput.eval x
  have hx : wordValue y (query (S := S) e F r) = (terminalIndex e seed F t).val := by
    simpa [wordValue,query,StatementCircuit.Expr.eval,y,Function.comp_def] using h
  have hv := PackedLookup.lookup_value (PackedHistogram.layout (S × (Fin D × Bool)) (Row old D))
    (terminalIndex e seed F) (table (σ := σ) (S := S) e) (query (S := S) e F) y r t hx
  simpa [matched,wordValue,y,table,StatementCircuit.Expr.eval,Function.comp_def] using hv

variable [NeZero D] {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (oldSite : p.layout.Site ↪ Fin sites) (oldEdge : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (cell : (G e p bin perm positive first q).Site → Fin C) (aux : (G e p bin perm positive first q).Site → ℕ)

omit [Fintype P] in
/-- The public candidate read by this circuit is the exact sewn hook row, even on an empty band. -/
theorem candidate_hook (a : S) (i : Fin D) (z : {z : p.layout.Edge // bin z = some (perm i a)}) (src : Bool) :
    candidate e (n := n) (oldEdge z.val,i,src) =
      outputRows e p bin perm positive first q oldEdge seed (seedHook e p bin perm a i z src) := by
  let c := (prefixEdge p.layout bin perm m a i z).val
  let u := (partition p.layout bin perm m).includeEdge a c
  have hc := hook_candidate e p bin perm oldEdge seed u
  cases src
  · exact hc.2.symm
  · exact hc.1.symm

omit [Fintype P] in
/-- True terminal and matched count read from the actual physical hook's destination pointer. -/
theorem matched_hook {x : σ → Bool} (rep : Represents (G e p bin perm positive first q) cell aux
    (siteRows e p oldSite seed) (outputRows e p bin perm positive first q oldEdge seed) portID F x)
    (a : S) (i : Fin D) (z : {z : p.layout.Edge // bin z = some (perm i a)}) (src : Bool) :
    let t := (i,if src then positive z.val else !(positive z.val))
    let r : Row old D := (oldEdge z.val,i,src)
    value (x ∘ F.ptr (.inl (.inr (candidate e (n := n) r)))) = (terminalIndex e seed F (a,t)).val ∧
      value (fun j => (matched e seed F counts).eval x (r,j)) =
        value (fun j => counts.eval x (a,none,j)) := by
  intro t r
  have hh := (hook_fields e p bin perm positive first q (fun _ => 0) a i z src).2.1
  have h := rep.dst (seedHook e p bin perm a i z src)
  rw [hh,← candidate_hook e seed p bin perm positive first q oldEdge] at h
  refine ⟨h,matched_value e seed F counts x r (a,t) h⟩

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSubdivisionRelay

/-! # Intrinsic private program of an inserted subdivision relay

An interior site reads only the two physical words on its predecessor and successor
hops. Its sole sparse record equates their lanes at the intrinsic incidence addresses.
A successful relay has one work assignment and contributes the empty observation list.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing CellSparse
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0248 (bits_right)

variable {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (routes : N.WireRoutes)
local notation "G" => N.subdivide routes
variable (edgeID : (N.subdivide routes).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (j : (e : N.Edge) × Fin (routes.interior e))

/-- Incoming hop at an interior subdivision site. -/
def leftHop : Incident G (.inr j) := ⟨⟨j.1,j.2.castSucc⟩,.inr (by simp [Network.subdivide])⟩

/-- Outgoing hop at the same subdivision site. -/
def rightHop : Incident G (.inr j) := ⟨⟨j.1,j.2.succ⟩,.inl (by simp [Network.subdivide])⟩

private noncomputable def first := wireStart G edgeID portID (.inr j) (leftHop N routes j)
private noncomputable def second := wireStart G edgeID portID (.inr j) (rightHop N routes j)

/-- Single compressed equality row for all bits of both adjacent hop words. -/
noncomputable def relayRecord : Record :=
  .equal 1 (N.width j.1) ⟨first N routes edgeID portID j,0,1⟩ ⟨second N routes edgeID portID j,0,1⟩

/-- Relay at birth, with no work or opaque tables and one compressed equality command. -/
noncomputable def relaySite : Site :=
  ⟨0,incoming G (.inr j),[],[[relayRecord N routes edgeID portID j]]⟩

/-- Complete intrinsic lineage of a subdivision relay, prior to any further retention. -/
noncomputable def relayLineage : Site.Lineage (incoming G (.inr j)) :=
  Site.Lineage.start (relaySite N routes edgeID portID j) rfl

/-- One public row, zero private boxes, and zero work slots per inserted site. -/
theorem relay_counts :
    (relayLineage N routes edgeID portID j).program.rows.length = 1 ∧
    (relayLineage N routes edgeID portID j).program.boxes.length = 0 ∧
    (relayLineage N routes edgeID portID j).program.work = 0 := by exact ⟨rfl,rfl,rfl⟩

/-- The finite scalar bank passes exactly when the two addressed hop words agree. -/
theorem relay_valid (bank : ℕ → Bool) :
    (relayRecord N routes edgeID portID j).Valid [] bank ↔
      ∀ k : Fin (N.width j.1),
        bank (wireStart G edgeID portID (.inr j) (leftHop N routes j)+k.val) =
        bank (wireStart G edgeID portID (.inr j) (rightHop N routes j)+k.val) := by
  simp only [relayRecord,Record.Valid,equalValid,Port.atBit,mul_zero,add_zero,mul_one,first,second]
  exact ⟨fun h k => h 0 (by decide) k.val k.isLt,fun h _ _ k hk => h ⟨k,hk⟩⟩

/-- A successful equality check contributes the empty observation. -/
theorem relay_observe (bank : ℕ → Bool) :
    (relaySite N routes edgeID portID j).observe bank =
      if (relayRecord N routes edgeID portID j).Valid [] bank then some [] else none := by
  rw [InheritedProfile.observe_empty_boxes _ rfl]
  simp [relaySite,Site.rows]

/-- Every accessed lane lies inside the intrinsic relay bank. -/
theorem relay_local : (relaySite N routes edgeID portID j).Local := by
  intro f g agree
  have hf := wireEnd_le G edgeID portID (.inr j) (leftHop N routes j)
  have hs := wireEnd_le G edgeID portID (.inr j) (rightHop N routes j)
  change first N routes edgeID portID j + N.width j.1 ≤ incoming G (.inr j) at hf
  change second N routes edgeID portID j + N.width j.1 ≤ incoming G (.inr j) at hs
  have eqn : (relayRecord N routes edgeID portID j).Valid [] f ↔ (relayRecord N routes edgeID portID j).Valid [] g := by
    rw [relay_valid,relay_valid]
    apply forall_congr'
    intro k
    have a : f (first N routes edgeID portID j+k.val) = g (first N routes edgeID portID j+k.val) := by
      apply agree; change _ < 0+incoming G (.inr j); have := k.isLt; omega
    have b : f (second N routes edgeID portID j+k.val) = g (second N routes edgeID portID j+k.val) := by
      apply agree; change _ < 0+incoming G (.inr j); have := k.isLt; omega
    exact (congrArg₂ (·=·) a b).to_iff
  rw [relay_observe,relay_observe,propext eqn]

variable (z : ∀ h : Incident (N.subdivide routes) (.inr j), Fin ((N.subdivide routes).width h.val) → Bool)
variable (x : ∀ p : Attached (N.subdivide routes) (.inr j), Fin (bits p.val) → Bool)

/-- Intrinsic word validity coincides with the old tensor's exact physical equality
factor, with all zero-width cases included. -/
theorem relay_valid_inputs (work : Fin 0 → Bool) :
    (relayRecord N routes edgeID portID j).Valid []
        (Inherited.bits work (inputWords G edgeID portID (.inr j) z x)) ↔
      z (leftHop N routes j) = z (rightHop N routes j) := by
  let input := inputWords G edgeID portID (.inr j) z x
  have reads (h : Incident G (.inr j)) (k : Fin ((N.subdivide routes).width h.val)) :
      Inherited.bits work input (wireStart G edgeID portID (.inr j) h+k.val) = z h k := by
    let ord := sourceOrder G edgeID portID (.inr j) (.inl ⟨h,k⟩)
    rw [←wireOrdinal G edgeID portID (.inr j) h k]
    have a : Inherited.bits work input ord.val = input ord := by simpa only [zero_add] using bits_right work input ord
    exact a.trans (inputWords_wire G edgeID portID (.inr j) z x h k)
  rw [relay_valid]
  constructor
  · intro good
    funext k
    exact (reads (leftHop N routes j) k).symm.trans ((good k).trans (reads (rightHop N routes j) k))
  · intro same k
    exact (reads (leftHop N routes j) k).trans ((congrFun same k).trans (reads (rightHop N routes j) k).symm)

/-- Each successful observation fiber is inhabited precisely for the empty sequence
on equal physical hops. Its work type has exactly one element. -/
theorem relay_fiber_nonempty (obs : List (Bool × Option ℕ)) :
    Nonempty ((relaySite N routes edgeID portID j).Fiber (inputWords G edgeID portID (.inr j) z x) obs) ↔
      z (leftHop N routes j) = z (rightHop N routes j) ∧ obs = [] := by
  constructor
  · rintro ⟨g⟩
    have hg := g.property
    rw [relay_observe] at hg
    split at hg
    · exact ⟨(relay_valid_inputs N routes edgeID portID j z x g.val).mp (by assumption),(Option.some.inj hg).symm⟩
    · contradiction
  · rintro ⟨he,rfl⟩
    refine ⟨⟨fun i => Fin.elim0 i,?_⟩⟩
    rw [relay_observe]
    apply ite_eq_left
    exact (relay_valid_inputs N routes edgeID portID j z x _).mpr he

/-- The native relay table equals the physical subdivision table, for arbitrary
original entries and any weight assigning one to the empty observation. -/
theorem relay_models {R : Type*} [AddCommMonoid R] [One R] (weight : List (Bool × Option ℕ) → R)
    (one : weight [] = 1) (table : N.Tables R) :
    (relaySite N routes edgeID portID j).Models G edgeID portID (.inr j) rfl weight
      (N.subdivideTables routes table) := by
  intro a p
  let input := inputWords G edgeID portID (.inr j) a p
  have term (g : Fin 0 → Bool) : ((relaySite N routes edgeID portID j).observe (Inherited.bits g input)).elim 0 weight =
      if a (leftHop N routes j) = a (rightHop N routes j) then (1 : R) else 0 := by
    rw [relay_observe]
    change (if (relayRecord N routes edgeID portID j).Valid [] (Inherited.bits g (inputWords G edgeID portID (.inr j) a p))
        then some [] else none).elim 0 weight = _
    rw [propext (relay_valid_inputs N routes edgeID portID j a p g)]
    split <;> simp [one]
  change (∑ g : Fin 0 → Bool, ((relaySite N routes edgeID portID j).observe (Inherited.bits g input)).elim 0 weight) = _
  rw [Fintype.sum_unique]
  exact term _

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankCoupledReplay

/-! # Coupled replay of site programs and their numerical record fields

Each physical program and its bank record use the same child tuple, public
histogram ordinal and destination cable ordering. A relation on the program
and its own two scalar fields therefore propagates at every physical host.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Epoch.Round Diagonal.ExternalSew
open scoped Classical
attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {I P K : Type} [Fintype I] [Fintype P] [Field K]
  {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- Put each flat input occurrence's two fields at its own sites in the parallel leaf network. -/
noncomputable def parallelLeafData (view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)) :
    ∀ (n : ℕ) (flat : Fin (k^n) → A 0) (_data : ∀ j, RecordData (view 0 (flat j)).pack.layout),
    RecordData (parallelLeaves (fun a => (view 0 a).pack) n (leavesEquiv k _ n flat)).layout
  | 0, _, data => data 0
  | n+1, flat, data =>
    let sub (j : Fin k) := parallelLeafData view n (fun x => flat (copyIndex k n (j,x))) (fun x => data (copyIndex k n (j,x)))
    ⟨fun v => (sub v.1).prior v.2,fun v => (sub v.1).payload v.2⟩

omit [NeZero D] [Field K] in
private theorem carry_related {Q : Type} {widths : Q → ℕ} {d E : ℕ} {fin fin' : Fintype Q}
    (p saved : PlacedPack D Q widths K I d) (edge : p.pack.layout.Edge ↪ Fin E) (h : saved = p.dense edge)
    (old : @Site.Programs D Q fin widths p.pack.layout) (data : RecordData p.pack.layout)
    (R : Site → ℕ → ℕ → Prop) (good : ∀ v, R (old v).program (data.prior v) (data.payload v)) :
    let pr := carryPrivatePrograms p saved edge h (fin' := fin') old
    let fields := transferData h.symm ⟨data.prior,data.payload⟩
    ∀ v, R (pr v).program (fields.prior v) (fields.payload v) := by subst saved; exact good

variable (R : ℕ → Site → ℕ → ℕ → Prop)

/-- A relation between the newly installed program and the fields on that same site
survives the program's actual second dense save. -/
theorem savePrivatePrograms_bankRelation (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
    (data : ∀ j, RecordData (view i.val (c j)).pack.layout)
    (good : ∀ v, let s := F.stage i c
      let pr := s.privatePrograms e q old (rows.sites i c q) (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number
      let fields := s.bankRecordData e q data
      R (i.val+1) (pr v).program (fields.prior v) (fields.payload v)) :
    let pr := F.savePrivatePrograms store rows number i c q old
    let fields := F.saveBankData store i c q data
    ∀ v, R (i.val+1) (pr v).program (fields.prior v) (fields.payload v) := by
  exact carry_related _ _ _ (store.stored i c q) _ _ _ good

set_option maxHeartbeats 2000000 in
/-- Follow the literal program and numerical record recursions on the original flat
history ordinal. The relation may depend on both scalar fields of each physical site. -/
theorem replayPrivatePrograms_bankRelation
    (step : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
      (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
      (data : ∀ j, RecordData (view i.val (c j)).pack.layout),
      (∀ j v, R i.val (old j v).program ((data j).prior v) ((data j).payload v)) →
      ∀ v, let s := F.stage i c
           let pr := s.privatePrograms e q old (rows.sites i c q) (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number
           let fields := s.bankRecordData e q data
           R (i.val+1) (pr v).program (fields.prior v) (fields.payload v))
    (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (data : ∀ j, RecordData (view 0 (flat j)).pack.layout)
    (initial : Site.Programs (parallelLeaves (fun a => (view 0 a).pack) n (leavesEquiv k _ n flat)).layout)
    (base : ∀ v, let fields := parallelLeafData view n flat data
      R 0 (initial v).program (fields.prior v) (fields.payload v)) (q : F.FlatHist n hn flat) :
    let pr := F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat) initial q
    let fields := F.replayBankRecords store n hn flat data q
    ∀ v, R n (pr v).program (fields.prior v) (fields.payload v) := by
  induction n with
  | zero =>
    intro pr fields v
    change R 0 (initial v).program ((data 0).prior v) ((data 0).payload v)
    exact base v
  | succ n ih =>
    let i : Fin b := ⟨n,Nat.lt_of_succ_le hn⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let a (j : Fin k) := leavesEquiv k _ n (sub j)
    let c (j : Fin k) := RowTrace.state F.system n (by omega) (a j) (q.1 j)
    let networks := fun j : Fin k => (parallelLeaves (fun a => (view 0 a).pack) n (a j)).layout
    let src (j : Fin k) (v : (networks j).Site) := (initial ⟨j,v⟩).castWidth
      ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq networks j v))
    let subData (j : Fin k) (x : Fin (k^n)) := data (copyIndex k n (j,x))
    let old (j : Fin k) := F.replayPrivatePrograms store rows number n (by omega) (a j) (src j) (q.1 j)
    let fields (j : Fin k) := F.replayBankRecords store n (by omega) (sub j) (subData j) (q.1 j)
    have good (j : Fin k) (v) : R n (old j v).program ((fields j).prior v) ((fields j).payload v) :=
      ih (by omega) (sub j) (subData j) (src j) (fun u => base ⟨j,u⟩) (q.1 j) v
    exact F.savePrivatePrograms_bankRelation store rows number R i c q.2 old fields (step i c q.2 old fields good)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankPublicCell

/-! # Public geometry load of the true final sorted site packet

Only public row words, guards, and the references to one-copy boxes are
charged in this pass. A private bottom truth table can be large while its
box contributes a single public reference. The final incidence bindings
add one fixed public equality for each live incident word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing Shortening CellSparse InheritedBank Finset
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0267 (equalityCosts)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0332 (off)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0272 (recordWordLength guardShift)

variable {D s n p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n) (portID : P ↪ Fin p)
  (owner : Fin s → ℕ) (state : N.Site → Site)

/-- The public row and box-reference load used by the stable geometry frame. -/
noncomputable def publicLoad (c : ℕ) :=
  localRecords N false (fun v => (state v).publicNodes) (fun _ => 0) (fun v => cell v = c)

private noncomputable abbrev singleton (v : N.Site) :=
  localRecords N false (fun u => (state u).publicNodes) (fun _ => 0) (fun u => u = v)

private theorem group (c : ℕ) (ho : ∀ v, owner (siteID v) = cell v) (f : N.Site → ℕ) (C : ℕ)
    (one : ∀ v, f v ≤ C*singleton N state v) :
    ((sites siteID owner c).map f).sum ≤ C*publicLoad N cell state c := by
  let near := univ.filter fun v => cell v = c
  have h : (fun v => cell v = c) = (fun u => id u ∈ near) := by funext v; apply propext; simp [near]
  rw [publicLoad,h,localRecords_near,mul_sum,← List.sum_toFinset _ (sites_nodup siteID owner c)]
  apply (sum_le_sum (fun v _ => one v)).trans
  exact sum_le_sum_of_subset (fun v hv => by simpa [near] using (ho v).symm.trans (site_owner siteID owner (List.mem_toFinset.mp hv)))

private theorem site_le (v : N.Site) : (state v).publicNodes ≤ singleton N state v := by
  simp [singleton,localRecords,testedWidth,boxCost,recordCost]
  omega

/-- The public row-order cost of the final bindings uses the sparse structural
tile count, even if a previously supplied private factor table is much larger. -/
theorem binding_count_public (v : N.Site) :
    (binding N cell siteID edgeID portID state v).length ≤ singleton N state v := by
  rw [binding,Placement.length_ties]
  apply le_trans ?_ (tieRows_le N false (fun u => (state u).publicNodes) (fun _ => 0) (fun _ => True) v)
  unfold tieRows
  apply Nat.add_le_add_right
  let eq : Incident N v ≃ {z : N.Edge // True ∧ (N.src z = v ∨ N.dst z = v)} :=
    Equiv.subtypeEquivRight fun _ => ⟨fun h => ⟨trivial,h⟩,And.right⟩
  convert! (Fintype.card_congr eq).le using 1
  congr! 2

/-- The actual final public wiring word sequence, its guard syntax, and all
stored-box *references* have linear size in the public-only physical load. -/
theorem directory_public_load (c : ℕ) (reports : List (List ℕ)) (ho : ∀ v, owner (siteID v) = cell v) :
    let dir := directory owner N cell siteID edgeID portID state c reports
    let M := publicLoad N cell state c
    (Packet.fieldList Packet.record dir.records).length ≤ 10*M+1 ∧
      dir.recordMass ≤ 1026*M+1 ∧ dir.boxes.length ≤ M := by
  intro dir M
  let is := sites siteID owner c
  let extra := binding N cell siteID edgeID portID state
  let rs (v : N.Site) := (state v).placedRows (off N cell siteID state v) (firstBox siteID owner state v) ++ extra v
  have each (v : N.Site) :
      ((rs v).flatMap Packet.record).length ≤ 10*singleton N state v ∧
      Directory.recordNodes (rs v) ≤ 1026*singleton N state v ∧ (state v).boxes.length ≤ singleton N state v := by
    let s := state v
    let placed := s.placedRows (off N cell siteID state v) (firstBox siteID owner state v)
    have words : (placed.flatMap Packet.record).length = (s.rows.flatMap Packet.record).length := by
      simp [placed,Site.placedRows,List.length_flatMap,Function.comp_def,recordWordLength]
    have guards : Directory.recordNodes placed = Directory.recordNodes s.rows := by
      simp only [placed,Site.placedRows,Directory.recordNodes,List.length_map,List.map_map,Function.comp_def,
        Record.rebaseBox_guardMassBound,guardShift]
    have h := equalityCosts (extra v) (by
      intro r hr; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr; exact ⟨_,_,_,_,rfl⟩)
    have links : (extra v).length ≤ singleton N state v := binding_count_public N cell siteID edgeID portID state v
    have ht := site_le N state v
    change (Packet.fieldList Packet.record s.rows).length + Directory.recordNodes s.rows + s.boxes.length ≤ _ at ht
    simp only [Packet.fieldList,List.length_cons] at ht
    change ((placed++extra v).flatMap Packet.record).length ≤ _ ∧ Directory.recordNodes (placed++extra v) ≤ _ ∧ s.boxes.length ≤ _
    rw [List.flatMap_append,List.length_append,words,h.1,Directory.recordNodes_append,guards,h.2]
    omega
  have words := group N cell siteID owner state c ho _ 10 (fun v => (each v).1)
  have guards := group N cell siteID owner state c ho _ 1026 (fun v => (each v).2.1)
  have boxes : (is.map (fun v => (state v).boxes.length)).sum ≤ M := by
    simpa only [one_mul] using group N cell siteID owner state c ho _ 1 (fun v => by simpa only [one_mul] using (each v).2.2)
  have records : dir.records = is.flatMap rs := rfl
  refine ⟨?_,(Directory.mergeSites_recordMass is _ rs reports).le.trans (Nat.add_le_add_right guards _),?_⟩
  · simp only [Packet.fieldList,List.length_cons,records,List.flatMap_assoc,List.length_flatMap]
    exact Nat.succ_le_succ (by simpa only [List.length_flatMap] using words)
  · change (is.flatMap fun v => (state v).boxes).length ≤ M
    exact (List.length_flatMap ..).le.trans boxes

/-- A site's marked geometry word tape occupies exactly its stored public
record word count, prior to final relocation. -/
theorem markedWords_le_public (s : Site) : s.markedWords.length ≤ s.publicNodes := by
  have h (r : Record) : (marked r).length = (Packet.record r).length := by
    have eq := congrArg List.length (marked_move 0 0 r)
    rw [List.length_map,recordWordLength] at eq
    exact eq
  have lengths : s.markedWords.length = (s.rows.flatMap Packet.record).length := by
    simp [Site.markedWords,List.length_flatMap,h]
  rw [lengths]
  have size := s.packetRows_le_publicNodes
  simp only [Packet.fieldList,List.length_cons] at size
  omega

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end
