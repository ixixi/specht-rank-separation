module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0301
public import OAI.Computability.BorderVNP.PlaneProof.S0302
public import OAI.Computability.BorderVNP.PlaneProof.S0150
public import OAI.Computability.BorderVNP.PlaneProof.S0272

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedGridAlive

/-! # Exact survival criterion for private Boolean and unary seed-grid factors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Diagonal.CellEntries ParseBatch VPVNP.BooleanTranscript
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}

/-- The Boolean gate check of a sparse verifier factor. A polynomial unary
contributes a monomial on either physical bit. -/
def Rule.base {v : N.Site} : Rule N v → (CellBox.Lane N v → Bool) → Bool
  | .truth f, read => f read
  | .unary _ _, _ => true

/-- Report consistency of a sparse factor, separated from the ordinary gate test. -/
def Rule.reportOK {v : N.Site} : Rule N v → (CellBox.Lane N v → Bool) → (Port → Bool) → Bool
  | .truth _, _, _ => true
  | .unary l p, read, use => read l == use p

/-- A physical sparse check passes precisely when the gate and report tests pass. -/
theorem Rule.passes_iff {v : N.Site} (r : Rule N v) (read use) :
    r.passes read use = true ↔ r.base read = true ∧ r.reportOK read use = true := by
  cases r <;> simp [Rule.passes,Rule.base,Rule.reportOK]

/-- The verifier's tagged polynomial entry survives exactly the original Boolean
base test. A selected or unselected parameter unary always survives. -/
theorem verifier_alive {X W Param Gadget : Type} [Fintype X] [Fintype W] [Fintype Param] {s b : ℕ}
    (c : Circuit (X ⊕ W) s) (weighted : Param × Fin b → W) (report : Param × Fin b → Port)
    (v : (BooleanLayout.layout c weighted).Site) (read : CellBox.Lane (BooleanLayout.layout c weighted).network v → Bool) :
    CellBox.localRow (BooleanLayout.layout c weighted).network (BooleanLayout.powerTags (Gadget := Gadget) c weighted) v read ≠ 0 ↔
      (verifierRule c weighted BooleanLayout.powerWeight report v).base read = true := by
  by_cases h : ∃ j, BooleanLayout.weightSite c weighted j = v
  · simp only [CellBox.localRow,BooleanLayout.powerTags,verifierRule,h,dite_true,Rule.base]
    unfold unary
    split <;> simp [passed]
  · simp only [CellBox.localRow,BooleanLayout.powerTags,verifierRule,h,dite_false,Rule.base]
    split <;> simp_all

variable {Param Gadget : Type*} (routes : N.WireRoutes)
    (tags : N.Tables (Entry Param Gadget)) (rules : ∀ v, Rule N v)

/-- Replacing each edge by equality hops preserves the base survival test and
gives the physical equality test at every newly inserted vertex. -/
theorem routed_alive (h : ∀ v read, CellBox.localRow N tags v read ≠ 0 ↔ (rules v).base read = true)
    (v : (N.subdivide routes).Site) (read : CellBox.Lane (N.subdivide routes) v → Bool) :
    CellBox.localRow (N.subdivide routes) (N.subdivideTables routes tags) v read ≠ 0 ↔
      (routedRule N routes rules v).base read = true := by
  rcases v with old | hop
  · rw [routed_local_row N routes tags old read,h]
    cases hr : rules old <;> simp [routedRule,hr,Rule.base]
  · dsimp only [CellBox.localRow,Network.subdivideTables,routedRule,Rule.base]
    rw [decide_eq_true_eq,← funext_iff]
    split <;> simp_all <;> assumption

/-- Pointwise truth tables for the gates alone and for their auxiliary report comparisons. -/
def baseTable : N.Tables Bool := fun v a x => (rules v).base (readLane v a x)

/-- Report comparison on the original physically selected bit, independent of the
Boolean part of a verifier site's check. -/
def reportTable (use : Port → Bool) : N.Tables Bool := fun v a x => (rules v).reportOK (readLane v a x) use

variable {Cell Q : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Q]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

/-- Read a fine factor inside a specified cell of the padded grid, on the chosen
private words and the genuinely supplied external cable subwords. -/
noncomputable def cellRead {A : Type*} (table : N.Tables A) (c : Cell) (v : {v : N.Site // cell v = c})
    (a : {q : Q // src q = c ∨ dst q = c} → Fin H → Bool)
    (x : ∀ p : {p : P // cell (N.attach p) = c}, Fin (bits p.val) → Bool) : A :=
  fineFactor cell table c (hidden c) v (fun e i => publicWords cell position packing c a x (.inl e) i) x

/-- On a chosen hidden assignment, the grid tag survives exactly when padding is
zero and every Boolean base guard in the cell passes. -/
theorem cell_alive (h : ∀ v read, CellBox.localRow N tags v read ≠ 0 ↔ (rules v).base read = true) (c a x) :
    conditionedGridTags cell position packing tags hidden c a x ≠ 0 ↔
      padOK packing c a x ∧ ∀ v, cellRead cell position hidden packing (baseTable rules) c v a x = true := by
  by_cases hp : padOK packing c a x
  · simp only [conditionedGridTags,paddedFactor,hp,ite_true,true_and,unpackFactor,conditionedCellTags]
    rw [Finset.prod_ne_zero_iff]
    simp only [Finset.mem_univ,true_implies]
    apply forall_congr'
    intro v
    exact h v.val (readLane v.val _ _)
  · simp [conditionedGridTags,paddedFactor,hp]

omit [Fintype Q] in
/-- When all live report comparisons agree with their designated unary bit,
the full sparse checks coincide exactly with the gate tests. -/
theorem cell_checks (use : Port → Bool) (c a x)
    (h : ∀ v, cellRead cell position hidden packing (reportTable rules use) c v a x = true) :
    (∀ v, cellRead cell position hidden packing (guard rules use) c v a x = true) ↔
      ∀ v, cellRead cell position hidden packing (baseTable rules) c v a x = true := by
  apply forall_congr'
  intro v
  exact (Rule.passes_iff (rules v.val) _ use).trans (and_iff_left (h v))

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewFieldImage

/-! # Physical field representation after exterior sewing and free-port grouping -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit Packing.CellAddressPhysical ParseBatchSort RoutingISA
open scoped Classical

/-- Site and internal-cable columns of a sparse pack, independent of how its
external slots are grouped or subsequently sewn. -/
structure CoreColumns {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
    {σ : Type*} (F : Fields s m n C d k w σ) (x : σ → Bool) : Prop where
  /-- Original site placement words. -/
  owner : ∀ v, value (x ∘ F.owner (siteID v)) = (F.cells (cell v)).val
  /-- Old source pointers. -/
  src : ∀ e, value (x ∘ F.ptr (.inl (.inl (edgeID e)))) = (F.sites (siteID (N.src e))).val
  /-- Old destination pointers. -/
  dst : ∀ e, value (x ∘ F.ptr (.inl (.inr (edgeID e)))) = (F.sites (siteID (N.dst e))).val
  /-- Cable width register in each occupied row. -/
  edge : ∀ e, value (x ∘ F.edgeWidth (edgeID e)) = N.width e
  /-- Staging width at each site. -/
  stage : ∀ v, value (x ∘ F.auxWidth (siteID v)) = aux v
  /-- No cable lanes in a vacant old row. -/
  edgeHole : ∀ i ∉ Set.range edgeID, value (x ∘ F.edgeWidth i) = 0
  /-- No staging words in an absent site row. -/
  stageHole : ∀ i ∉ Set.range siteID, value (x ∘ F.auxWidth i) = 0

/-- A previously verified placement supplies all the surviving sparse columns. -/
theorem CoreColumns.of_represents {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ}
    {N : Network D P bits} {cell : N.Site → Fin C} {aux : N.Site → ℕ} {siteID : N.Site ↪ Fin s}
    {edgeID : N.Edge ↪ Fin m} {portID : P ↪ Fin n} {σ : Type*} {F : Fields s m n C d k w σ}
    {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x) :
    CoreColumns N cell aux siteID edgeID F x :=
  ⟨h.owner,h.src,h.dst,h.edge,h.stage,h.edgeHole,h.stageHole⟩

/-- The actual layout underlying `BlockHosts.grouped`, with one free block per
team and site and the union of old and true exterior cables. -/
noncomputable abbrev finalLayout {D : ℕ} (p : Params) {P : Type} {N : Network D P (fun _ => 1)}
    {phys : PublicPort p.R p.processors p.literal p.link ≃ P} (h : BlockHosts N phys p.g) :=
  h.bundle.layout.packExternal (fun _ : FreeBlock p.R p.sites => p.g) h.groupOwner

private theorem input_value {σ : Type*} [Fintype σ] (x : σ → Bool) {b : ℕ} (pins : Fin b → σ) :
    value ((constants σ).eval x ∘ (fun j => .inl (pins j))) = value (x ∘ pins) := by
  rw [constants_eval]; rfl

/-- Exact sparse field representation of the sewn terminal pack. Old branch-dependent
columns are read from the incoming frame. The exterior row names depend only on the
retained original block hosts; the same site and edge ordinal maps can feed the prefix
scan, the cable triples and the cell evaluator. -/
theorem sewn_represents {D s old n C d k w : ℕ} (p : Params) (hp : p.Valid)
    {P : Type} {N : Network D P (fun _ => 1)} {phys : PublicPort p.R p.processors p.literal p.link ≃ P}
    (h : BlockHosts N phys p.g) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin old)
    {σ : Type*} [Fintype σ] (F : Fields s old n C d k w σ) (x : σ → Bool)
    (core : CoreColumns N cell aux siteID edgeID F x) (name : ℕ → ℕ → ℕ)
    (host : ∀ (u : Fin (p.R+1)) i, i < p.sites → name u.val i = (F.sites (siteID (h.host (u,i)))).val)
    (word : p.g < 2^w) :
    Packing.CellAddressPhysical.Represents (finalLayout p h) cell aux siteID (mergedEdges p hp edgeID)
      finProdFinEquiv.toEmbedding (fields F p name) ((constants σ).eval x) := by
  have bound (c : p.Wires) (side : Bool) :=
    fieldBlock_lt p.literal (2*p.literal+p.R*p.link) p.link p.g p.sites hp.block
      (show p.literal+p.R*p.link ≤ 2*p.literal+p.R*p.link by omega) hp.room c side
  have keyLow (c : p.Wires) : name c.1.1.val.1.val c.2.val.1 =
      (F.sites (siteID (h.bundle.endpoint c false))).val :=
    host c.1.1.val.1 c.2.val.1 (bound c false)
  have keyHigh (c : p.Wires) : name c.1.1.val.2.val c.2.val.2 =
      (F.sites (siteID (h.bundle.endpoint c true))).val :=
    host c.1.1.val.2 c.2.val.2 (bound c true)
  constructor
  · intro v; exact (input_value x _).trans (core.owner v)
  · rintro (e|c)
    · change value ((constants σ).eval x ∘ (fields F p name).ptr (.inl (.inl (finSumFinEquiv (.inl (edgeID e)))))) = (F.sites (siteID (N.src e))).val
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inl]
      exact (input_value x _).trans (core.src e)
    · change value ((constants σ).eval x ∘ (fields F p name).ptr (.inl (.inl (finSumFinEquiv (.inr (p.ordinal hp c)))))) = (F.sites (siteID (h.bundle.endpoint c false))).val
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inr,(p.ordinal_fields hp name c).1,keyLow]
      exact constPins_value x d _ (F.sites _).isLt
  · rintro (e|c)
    · change value ((constants σ).eval x ∘ (fields F p name).ptr (.inl (.inr (finSumFinEquiv (.inl (edgeID e)))))) = (F.sites (siteID (N.dst e))).val
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inl]
      exact (input_value x _).trans (core.dst e)
    · change value ((constants σ).eval x ∘ (fields F p name).ptr (.inl (.inr (finSumFinEquiv (.inr (p.ordinal hp c)))))) = (F.sites (siteID (h.bundle.endpoint c true))).val
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inr,(p.ordinal_fields hp name c).2.1,keyHigh]
      exact constPins_value x d _ (F.sites _).isLt
  · intro a
    change value ((constants σ).eval x ∘ (fields F p name).ptr (.inr (finProdFinEquiv a))) =
      (F.sites (siteID (h.groupOwner a))).val
    simp only [fields,Equiv.symm_apply_apply,host a.1 a.2.val a.2.isLt]
    exact constPins_value x d _ (F.sites _).isLt
  · rintro (e|c)
    · change value ((constants σ).eval x ∘ (fields F p name).edgeWidth (finSumFinEquiv (.inl (edgeID e)))) = N.width e
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inl]
      exact (input_value x _).trans (core.edge e)
    · change value ((constants σ).eval x ∘ (fields F p name).edgeWidth (finSumFinEquiv (.inr (p.ordinal hp c)))) = cableWidth c
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inr,(p.ordinal_fields hp name c).2.2]
      exact constPins_value x w _ ((pieceWidth_le _ _ hp.block c).trans_lt word)
  · intro v; exact (input_value x _).trans (core.stage v)
  · intro _; exact constPins_value x _ _ word
  · intro i hole
    have inactive := merged_hole p hp edgeID i hole
    rcases key : (finSumFinEquiv.symm i : Fin old ⊕ Fin p.slots) with j|j
    · simp only [key] at inactive
      simp only [fields,key,Sum.elim_inl,input_value]
      exact core.edgeHole j inactive
    · simp only [key] at inactive
      simp only [fields,key,Sum.elim_inr,p.width_unused hp j inactive]
      exact constPins_value x _ _ (Nat.two_pow_pos _)
  · intro i hole; exact (input_value x _).trans (core.stageHole i hole)
  · intro i hole; exact (hole ⟨finProdFinEquiv.symm i,finProdFinEquiv.apply_symm_apply i⟩).elim

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedBirthRaw

/-! # Intrinsic raw words shared by all new seed sites

The site-local packet starts with its own work region. Every named physical
source follows that region at its virtual-cell incidence address. Paid sites
reserve their two complete one-copy staging blocks, and origin and terminal
sites reserve their padded profile banks. All box IDs are local to the new site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell Inherited BankSite BankJoint BankCircuit CellSparse
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The multiplicity word which allocates the work at a particular fixed seed site. -/
def workCount : TemplateSite e → Option (Fin e.count)
  | .inl _ | .inr (.inl _) => none
  | .inr (.inr ⟨a,_⟩) => some a

/-- Fixed number of work bits per occurrence at a new physical site. -/
noncomputable def workScale : TemplateSite e → ℕ
  | .inl _ => Fintype.card (Fin D × Bool)*(Fintype.card (Fin D × Bool)*Nat.clog 2 e.count)
  | .inr (.inl _) => Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count + 2*m)
  | .inr (.inr ⟨a,v⟩) => 2 * PaidBox.arity e a v

/-- Actual immutable site's local work length at the accepted multiplicities. -/
noncomputable def intrinsicWork (j : ℕ) (p : Fin e.count → ℕ) (v : TemplateSite e) : ℕ :=
  workScale e v * (workCount e v).elim j p

/-- Intrinsic work agrees with the whole padded bank at both profile site kinds. -/
theorem work_profile (j : ℕ) (p : Fin e.count → ℕ) (hp : ∑ i,p i = j) (r : Unit ⊕ (Fin D × Bool)) :
    intrinsicWork e j p (profileNode e r) = BankCharges.volume e j p (profileNode e r) := by
  rcases r with ⟨⟩ | t
  · simp only [intrinsicWork,workScale,workCount,profileNode,BankCharges.volume,Option.elim,originStride]
    ac_rfl
  · simp only [intrinsicWork,workScale,workCount,profileNode,BankCharges.volume,Option.elim,terminalStride j m p hp]
    ac_rfl

variable [NeZero D] {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (a : S) {ne np : ℕ} (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation3 "G₀" => G e p bin perm positive first q
local notation3 "j₀" => blocks p.layout bin perm m a

/-- The two possible endpoint starts in the immutable new incidence array. -/
noncomputable def newEnd (z : TemplateEdge e) (src : Bool) : ℕ :=
  let u : (G₀).Edge := .inr (.inr ⟨a,z⟩)
  if src then wireStart G₀ edgeID portID ((G₀).src u) ⟨u,.inl rfl⟩
  else wireStart G₀ edgeID portID ((G₀).dst u) ⟨u,.inr rfl⟩

/-- Complete immutable operands for the shared origin/terminal/paid packet emitters. -/
noncomputable def relativeRaw : Raw e → ℕ
  | .inl i => i.elim j₀ (q a).val
  | .inr ⟨_,none⟩ | .inr ⟨_,some none⟩ => 0
  | .inr ⟨v,some (some r)⟩ => (reference e v r).elim 0 fun u =>
    intrinsicWork e j₀ (q a).val v + newEnd e p bin perm positive first q a edgeID portID u.1 u.2

/-- A real physical input uses the immutable work prefix and the true stable endpoint start. -/
theorem relative_raw_ref (v : TemplateSite e) (r : Bases e v) (u : TemplateEdge e) (src : Bool)
    (h : reference e v r = some (u,src)) :
    relativeRaw e p bin perm positive first q a edgeID portID (.inr ⟨v,some (some r)⟩) =
      intrinsicWork e j₀ (q a).val v + newEnd e p bin perm positive first q a edgeID portID u src := by
  simp [relativeRaw,h]

variable {ns : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)

/-- On the origin or terminal's own prepared pins, the intrinsic raw operand
vector is precisely the one used by its proved birth state. -/
theorem relative_profile_words (r : Unit ⊕ (Fin D × Bool)) :
    let v := profileNode e r
    let trueRaw := raw e p bin perm positive first q a siteID edgeID portID
    let rel := relativeRaw e p bin perm positive first q a edgeID portID
    ∀ i : Operands e v, word e rel (pin e v i) = word e trueRaw (pin e v i) := by
  intro v trueRaw rel
  have hoff : trueRaw (.inr ⟨v,none⟩) = 0 := profile_start e p bin perm positive first q a siteID r
  have href (b : Bases e v) : rel (.inr ⟨v,some (some b)⟩) = trueRaw (.inr ⟨v,some (some b)⟩) := by
    cases hr : reference e v b with
    | none => simp [rel,trueRaw,relativeRaw,raw,physicalRaw,hr]
    | some pair =>
      obtain ⟨u,src⟩ := pair
      let z : (G₀).Edge := .inr (.inr ⟨a,u⟩)
      let endSite := incidentSite G₀ z src
      let fine := seedSite e p bin perm positive first q a v
      have hsite : endSite = fine := reference_site e p bin perm positive first q a v b u src hr
      have hn : ∀ z : Incident G₀ endSite, (G₀).src z.val ≠ (G₀).dst z.val :=
        hsite.symm ▸ profile_noLoop e p bin perm positive first q a r
      have hh := singleton_wire G₀ endSite (workAt e p bin perm positive first q) edgeID portID hn (incidentWire G₀ z src)
      have workeq : intrinsicWork e j₀ (q a).val v = workAt e p bin perm positive first q endSite :=
        (work_profile e j₀ (q a).val (profileCounts_total e _ q a) r).trans
          (congrArg (workAt e p bin perm positive first q) hsite).symm
      simp only [rel,trueRaw,raw,physicalRaw,relativeRaw,hr,Option.elim_some]
      change intrinsicWork e j₀ (q a).val v + newEnd e p bin perm positive first q a edgeID portID u src =
        cableBase G₀ id (workAt e p bin perm positive first q) edgeID portID z src
      rw [workeq]
      apply Eq.trans _ hh.symm
      cases src <;> rfl
  rcases r with ⟨⟩ | t <;> intro i <;> rcases i with _ | h | b
  all_goals first | exact hoff.symm | rfl | exact href _

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRetainedWork

/-! # Private choices through successive retained site programs

Each cut appends the old incidence array to the private work. Along an arbitrary
sequence of cuts the original choices keep their numerical addresses, and every
complete list of observed signs and entries has the same fiber at its birth site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep
open scoped Classical

/-- The successive installed interval programs on the route of an old site. -/
inductive Site.Retention : Site → Site → Type
  | refl (s : Site) : Site.Retention s s
  | layer {a s : Site} (prev : Site.Retention a s) {n : ℕ}
      (cuts : List Slice) (read : Fin s.incoming → Fin n) (cover : Covers s.incoming n cuts read) :
      Site.Retention a (s.retain n cuts)
  | forced {a s : Site} (prev : Site.Retention a s) {n : ℕ} (read : Fin s.incoming → Option (Fin n)) :
      Site.Retention a (SewnField.stage s n (SewnField.intervals read))

namespace Site.Retention

variable {a s t : Site}

/-- Join a history of prior cuts to the cuts of the next epoch. -/
def trans (p : a.Retention s) : {t : Site} → s.Retention t → a.Retention t
  | _, .refl _ => p
  | _, .layer q cuts read cover => .layer (p.trans q) cuts read cover
  | _, .forced q read => .forced (p.trans q) read

/-- Read the original incidence lanes from the actual terminal input. -/
def readInput : {s : Site} → a.Retention s → (Fin s.incoming → Bool) → (Fin a.incoming → Bool)
  | _, .refl _, x => x
  | _, .layer p _ read _, x => p.readInput (x ∘ read)
  | _, .forced p read, x => p.readInput (SewnField.oldInput _ read x)

/-- Write precisely the forced incidence suffix for each successive cut. -/
def complete : {s : Site} → a.Retention s → (Fin s.incoming → Bool) → (Fin a.work → Bool) → (Fin s.work → Bool)
  | _, .refl _, _, g => g
  | _, .layer p _ read _, x, g => Fin.append (p.complete (x ∘ read) g) (x ∘ read)
  | _, .forced p read, x, g =>
    let old := SewnField.oldInput _ read x
    Fin.append (p.complete old g) old

/-- The entire original work area is allocated at every later cut. -/
theorem work_le (p : a.Retention s) : a.work ≤ s.work := by
  induction p with
  | refl => rfl
  | layer p cuts read cover ih => exact ih.trans (Nat.le_add_right ..)
  | forced p read ih => exact ih.trans (Nat.le_add_right ..)

/-- Every original private bit, including each independent bottom wire choice,
is still stored at exactly its birth address. -/
theorem complete_prefix (p : a.Retention s) (x : Fin s.incoming → Bool)
    (g : Fin a.work → Bool) (j : Fin a.work) :
    p.complete x g (j.castLE p.work_le) = g j := by
  induction p with
  | refl => rfl
  | layer q cuts read cover ih =>
    exact (Fin.append_left (q.complete (x ∘ read) g) (x ∘ read) (j.castLE q.work_le)).trans (ih _)
  | forced q read ih =>
    let old := SewnField.oldInput _ read x
    exact (Fin.append_left (q.complete old g) old (j.castLE q.work_le)).trans (ih _)

/-- The inherited program remains local on its whole allocated bank. -/
theorem locality (p : a.Retention s) (loc : a.Local) : s.Local := by
  induction p with
  | refl => exact loc
  | layer p cuts read cover ih => exact Site.local_retain _ ih cuts read cover
  | forced p read ih => exact SewnField.stage_local _ ih _ read (SewnField.intervals_cover read)

/-- Complete observation fibers along a history of genuine physical interval tests. -/
noncomputable def fiberEquiv : {s : Site} → (p : a.Retention s) → (loc : a.Local) → (x : Fin s.incoming → Bool) →
    (obs : List (Bool × Option ℕ)) → a.Fiber (p.readInput x) obs ≃ s.Fiber x obs
  | _, .refl _, _, _, _ => Equiv.refl _
  | _, .layer q cuts read cover, loc, x, obs => (q.fiberEquiv loc (x ∘ read) obs).trans
      (retainFiberEquiv _ (q.locality loc) cuts read cover x obs)
  | _, .forced q read, loc, x, obs => (q.fiberEquiv loc (SewnField.oldInput _ read x) obs).trans
      (SewnField.stageFiberEquiv _ (q.locality loc) read x obs)

/-- The fiber equivalence acts on the actual physical tape by suffix installation. -/
theorem fiberEquiv_val (p : a.Retention s) (loc : a.Local) (x : Fin s.incoming → Bool)
    (obs : List (Bool × Option ℕ)) (g : a.Fiber (p.readInput x) obs) :
    (p.fiberEquiv loc x obs g).val = p.complete x g.val := by
  induction p with
  | refl => rfl
  | layer p cuts read cover ih =>
    exact congrArg (fun f => Fin.append f (x ∘ read)) (ih _ _)
  | forced p read ih =>
    exact congrArg (fun f => Fin.append f (SewnField.oldInput _ read x)) (ih _ _)

/-- An arbitrary accepted terminal tape contains the unique completion of its birth
private work, even when multiple birth assignments give the same observations. -/
theorem observe_iff (p : a.Retention s) (loc : a.Local) (x : Fin s.incoming → Bool)
    (obs : List (Bool × Option ℕ)) (raw : Fin s.work → Bool) :
    s.observe (bits raw x) = some obs ↔
      ∃ g : Fin a.work → Bool, a.observe (bits g (p.readInput x)) = some obs ∧ p.complete x g = raw := by
  constructor
  · intro h
    let u : s.Fiber x obs := ⟨raw,h⟩
    let v := (p.fiberEquiv loc x obs).symm u
    exact ⟨v.val,v.property,(p.fiberEquiv_val loc x obs v).symm.trans
      (congrArg Subtype.val ((p.fiberEquiv loc x obs).apply_symm_apply u))⟩
  · rintro ⟨g,h,rfl⟩
    let v : a.Fiber (p.readInput x) obs := ⟨g,h⟩
    exact (congrArg (fun z => s.observe (bits z x)) (p.fiberEquiv_val loc x obs v).symm).trans
      (p.fiberEquiv loc x obs v).property

end Site.Retention

variable {D m old next np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (binName : A → ℕ)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (v : p.layout.Site) (edgeID : p.layout.Edge ↪ Fin old)
    (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next) (portID : P ↪ Fin np)

local notation3 "cut" => Layer.orderedCuts p edgeID portID v e bin perm binName positive first q nextID

/-- Append the actual stable-order interval program of a selected physical sewing step. -/
noncomputable def orderedRetention {birth s : Site} (past : birth.Retention s)
    (size : s.incoming = incoming p.layout v) :
    birth.Retention (s.retain (incoming (output e p bin perm positive first q).layout (.inl v)) cut) :=
  .layer past cut (layerRead e p bin perm positive first q v edgeID nextID portID ∘ Fin.cast size)
    ((Layer.ordered_covers p edgeID portID v e bin perm binName positive first q nextID).castOld size)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end
