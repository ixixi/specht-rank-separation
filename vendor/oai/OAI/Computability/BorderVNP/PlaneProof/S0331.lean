module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs, updated imports and qualified an ambiguous reference. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0321
public import OAI.Computability.BorderVNP.PlaneProof.S0311
public import OAI.Computability.BorderVNP.PlaneProof.S0269
public import OAI.Computability.BorderVNP.PlaneProof.S0193
public import OAI.Computability.BorderVNP.PlaneProof.S0292
public import OAI.Computability.BorderVNP.PlaneProof.S0154
public import OAI.Computability.BorderVNP.PlaneProof.S0312
public import OAI.Computability.BorderVNP.PlaneProof.S0319
public import OAI.Computability.BorderVNP.PlaneProof.S0266
public import OAI.Computability.BorderVNP.PlaneProof.S0076
public import OAI.Computability.BorderVNP.PlaneProof.S0098
public import OAI.Computability.BorderVNP.PlaneProof.S0104
public import OAI.Computability.BorderVNP.PlaneProof.S0170

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedBottomBoxCharges

/-! # The size of the complete original private grid box

Each fine site contributes one original factor. Relocation, zero padding and
report staging occupy linear space in the reserved copy slab. The one-copy
private packet is serialized only once. The visit count multiplies by the
number of actual copies.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing Inherited CellSparse
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)
variable (copies capFine stride : ℕ) (box : List Factor)
local notation "s" => bornWith N edges ports v copies capFine stride box

/-- Only the public box reference creates a factor-sweep block. -/
theorem bornWith_blocks : (s).directory.blocks = [⟨0,copies,stride,box⟩] := by
  simp only [Site.directory,Site.rows,bornWith,List.reverse_singleton,List.flatten_cons,List.flatten_nil,
    List.append_nil,List.singleton_append,Directory.blocks,List.filterMap_cons,List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero,Option.getD_some]
  congr 1
  apply List.filterMap_eq_nil_iff.mpr
  intro r hr
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
  rfl

/-- Every copy causes one visit to each factor, including all padding tests. -/
theorem bornWith_visits : (s).directory.visitCount = copies*box.length := by
  simp [Directory.visitCount,bornWith_blocks]

/-- One one-copy factor table and its header are stored for the whole bundle. -/
theorem bornWith_storedMass : Packet.storedMass (s).directory = 1+(box.map Factor.staticMass).sum := by
  simp [Packet.storedMass,Site.directory,bornWith]

/-- Exact sweep syntax mass of the sole repeat block. -/
theorem bornWith_boxMass : (s).directory.boxMass =
    5+box.length+(box.map (fun f => 10000*f.staticMass)).sum := by
  simp [Directory.boxMass,bornWith_blocks,sweepMass]
  omega

/-- The box reference and each real cable or port equality consume constant public syntax. -/
theorem bornWith_recordMass : (s).directory.recordMass = 1+1025*(1+Fintype.card (Row N v)) := by
  have hr : (ties N edges ports v copies capFine stride).map Record.guardMassBound =
      List.replicate (Fintype.card (Row N v)) 1024 := by
    simp [ties,List.map_map,Function.comp_def,tie,Record.guardMassBound]
  simp [Directory.recordMass,Site.directory,Site.rows,bornWith,Record.guardMassBound,hr,Nat.mul_add,Nat.mul_comm]
  omega

end Packing.BottomRepeat

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports BottomRepeat Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)
variable (capFine capReport : ℕ)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "sz" => bottomStride (capFine+incoming G v) capReport
local notation "box" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID
  groupID v rules capFine capReport
local notation "sites" => Fintype.card {u : N.Site // cell u = v}
local notation "s" => born N cell position pack width owner lane aligned siteID edgeID portID channelID
  groupID v rules

include channelID groupID in
omit [Fintype P] in
private theorem channelVolume :
    Fintype.card {q : Q // src q = v ∨ dst q = v} * H ≤ incoming G v := by
  let tag (l : GridPadding.LocalLane (N := N.cellNetwork cell position) (src := src) (dst := dst) (H := H) v) :
      InputLane G v := .inl ⟨l.1,l.2⟩
  have hinj : Function.Injective tag := by
    rintro ⟨q,i⟩ ⟨r,k⟩ e
    dsimp only [tag] at e
    cases Sum.inl.inj e
    rfl
  have h := Fintype.card_le_of_injective _ ((sourceOrder G channelID groupID v).injective.comp hinj)
  simpa only [GridPadding.LocalLane,Fintype.card_prod,Fintype.card_fin] using h

/-- Every fine site, including a selected source, occupies one factor. The
additional private rows fit within the copy capacity and its incident words. -/
theorem stored_length_le (hf : GridBoxes.stride N cell v ≤ capFine) :
    (box).length ≤ sites+sz := by
  have hp := (GridPadding.factors_length_le pack v
    (channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v capFine)).trans
    (channelVolume N cell position width owner channelID groupID v)
  simp only [stored,wiring,List.length_append,stage_length,factors,List.length_map,siteList_length,
    fineTies,List.length_ofFn,fineZeros,List.length_range,reportZeros,bottomStride]
  change guessedSize N cell v + suppliedSize N cell v ≤ capFine at hf
  unfold GridBoxes.stride
  omega

private theorem stage_truth (next : ℕ) (rows : List Factor)
    (h : ∀ f ∈ rows, (∃ ws rs, f = .truth ws rs) ∨ ∃ i t, f = .unary i t) :
    ∀ f ∈ stage next rows, ∃ ws rs, f = .truth ws rs := by
  induction rows generalizing next with
  | nil => simp [stage]
  | cons f fs ih =>
    obtain ⟨hf,hs⟩ := List.forall_mem_cons.mp h
    rcases hf with ⟨ws,rs,rfl⟩ | ⟨i,t,rfl⟩
    · exact List.forall_mem_cons.mpr ⟨⟨ws,rs,rfl⟩,ih _ hs⟩
    · exact List.forall_mem_cons.mpr ⟨⟨_,_,rfl⟩,ih _ hs⟩

/-- Even the originally weighted source is represented here by a relative
Boolean comparison against its separately reported use bit. -/
theorem stored_truth : ∀ f ∈ box, ∃ ws rs, f = .truth ws rs := by
  simp only [stored,wiring,List.forall_mem_append]
  refine ⟨⟨stage_truth _ _ ?_,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩
  · intro f hf
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
    cases h : rules u
    · exact Or.inl ⟨_,_,rfl⟩
    · exact Or.inr ⟨_,_,rfl⟩
  · intro f hf; obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hf; exact ⟨_,_,rfl⟩
  all_goals intro f hf; obtain ⟨k,_,rfl⟩ := List.mem_map.mp hf; exact ⟨_,_,rfl⟩

private theorem bound_sum {α : Type} (xs : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ B*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := h x List.mem_cons_self
    have ht := ih fun a ha => h a (.tail _ ha)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

/-- Actual one-copy storage mass, expanded visit count, and private sweep mass,
charged to the same trivalent fine sites and their true work stride. -/
theorem born_charges (copies : ℕ) (hf : GridBoxes.stride N cell v ≤ capFine)
    (degree : ∀ u, Fintype.card (CellBox.Lane N u) ≤ 3) :
    let site := s copies capFine capReport
    Packet.storedMass site.directory ≤ 1+81*(sites+sz) ∧
      site.directory.boxMass ≤ 5+810001*(sites+sz) ∧ site.directory.visitCount ≤ copies*(sites+sz) := by
  have htable := born_tableBound N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules copies capFine capReport degree
  have hl := stored_length_le N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules capFine capReport hf
  have hmass (f) (h : f ∈ box) : f.staticMass ≤ 81 := by
    have ht := htable box List.mem_cons_self f h
    obtain ⟨ws,rs,rfl⟩ := stored_truth N cell position pack width owner lane aligned siteID edgeID
      portID channelID groupID v rules capFine capReport f h
    exact Nat.mul_le_mul (Nat.succ_le_succ ht.1) (Nat.succ_le_succ ht.2)
  have h1 := bound_sum box Factor.staticMass 81 hmass
  have h2 := bound_sum box (fun f => 10000*f.staticMass) 810000
    (fun f h => Nat.mul_le_mul_left 10000 (hmass f h))
  dsimp only
  change Packet.storedMass (bornWith G channelID groupID v copies capFine sz box).directory ≤ _ ∧ _
  rw [bornWith_storedMass]
  refine ⟨by omega,?_,?_⟩
  · change (bornWith G channelID groupID v copies capFine sz box).directory.boxMass ≤ _
    rw [bornWith_boxMass]
    omega
  · exact (bornWith_visits G channelID groupID v copies capFine sz box).le.trans (Nat.mul_le_mul_left _ hl)

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridTrueReports

/-! # Recovering the unique live seed reports from the actual physical unary wires -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse BottomReports Diagonal.CellEntries
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits} (rules : ∀ v, Rule N v)

/-- Read the underlying selected wire at every unary site, before any claims are supplied. -/
def sourceBit : N.Tables Bool := fun v a x => match rules v with
  | .truth _ => false
  | .unary l _ => readLane v a x l

variable {Cell Q : Type} [Fintype Cell] [DecidableEq Cell]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

/-- A cell's genuine report assignment reads each claimed source name at its
actual physical vertex. Absent source names are assigned false. -/
noncomputable def trueReports (c : Cell) (a : {q : Q // src q = c ∨ dst q = c} → Fin H → Bool)
    (x : ∀ p : {p : P // cell (N.attach p) = c}, Fin (bits p.val) → Bool) (p : Port) : Bool :=
  if hp : ∃ v : {v : N.Site // cell v = c}, ruleTag (rules v.val) = some p then
    cellRead cell position hidden packing (sourceBit rules) c hp.choose a x else false

variable (unique : ∀ v w p, ruleTag (rules v) = some p → ruleTag (rules w) = some p → v = w)
include unique

/-- Each named live factor gets its own actual physical source bit. -/
theorem trueReports_at (c : Cell) (v : {v : N.Site // cell v = c}) (a x p) (hv : ruleTag (rules v.val) = some p) :
    trueReports rules cell position hidden packing c a x p =
      cellRead cell position hidden packing (sourceBit rules) c v a x := by
  have hp : ∃ u : {v : N.Site // cell v = c}, ruleTag (rules u.val) = some p := ⟨v,hv⟩
  have he : hp.choose = v := Subtype.ext (unique _ _ p hp.choose_spec hv)
  rw [trueReports,dite_eq_left hp,he]

/-- The physically recovered report function passes all actual report comparisons
in its cell, even on private assignments that fail ordinary Boolean checks. -/
theorem trueReports_correct (c : Cell) (v : {v : N.Site // cell v = c}) (a x) :
    cellRead cell position hidden packing
      (reportTable rules (trueReports rules cell position hidden packing c a x)) c v a x = true := by
  change (rules v.val).reportOK _ (trueReports rules cell position hidden packing c a x) = true
  cases hv : rules v.val with
  | truth f => rfl
  | unary l p =>
    rw [Rule.reportOK,trueReports_at rules cell position hidden packing unique c v a x p (by rw [hv]; rfl)]
    unfold cellRead fineFactor sourceBit
    rw [hv]
    exact beq_self_eq_true _

/-- Any assignment passing the comparisons agrees with the physically recovered
reports on every genuinely present source label, without a nonzero-tag hypothesis. -/
theorem trueReports_unique (c : Cell) (v : {v : N.Site // cell v = c}) (a x p)
    (hv : ruleTag (rules v.val) = some p) (use : Port → Bool)
    (ok : cellRead cell position hidden packing (reportTable rules use) c v a x = true) :
    use p = trueReports rules cell position hidden packing c a x p := by
  rw [trueReports_at rules cell position hidden packing unique c v a x p hv]
  change (rules v.val).reportOK _ use = true at ok
  cases hr : rules v.val with
  | truth => simp [hr,ruleTag] at hv
  | unary l p' =>
    have he : p' = p := by simpa only [hr,ruleTag,Option.some.injEq] using hv
    subst p
    rw [hr,Rule.reportOK] at ok
    unfold cellRead fineFactor sourceBit
    rw [hr]
    exact (eq_of_beq ok).symm

end Packing.GridBoxes

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse BottomReports GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type} (report : WeightSites n g r d → Port)

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance trueReportDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

private theorem original_ruleTag {v : (wiredFine G d D W.trees).Site} {p : Port}
    (h : ruleTag (W.originalRule report v) = some p) :
    ∃ j, BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) j = v ∧ report j = p := by
  unfold originalRule verifierRule at h
  split at h
  · rename_i hj
    exact ⟨hj.choose,hj.choose_spec,Option.some.inj h⟩
  · cases h

/-- The named unary slots of the prewired sparse verifier remain unique after
subdivision, with exactly one physical old vertex per published source name. -/
theorem routed_ruleTag_iff (v : (W.routedFine position).Site) (p : Port) :
    ruleTag (W.routedRules position report v) = some p ↔
      ∃ j, W.routedPowerSite position j = v ∧ report j = p := by
  rw [routedRules,routed_tag]
  rcases v with v | hop
  · constructor
    · intro h
      obtain ⟨j,hv,hp⟩ := W.original_ruleTag report h
      exact ⟨j,congrArg Sum.inl hv,hp⟩
    · rintro ⟨j,hv,rfl⟩
      obtain rfl := Sum.inl.inj hv
      have hn : ∃ k, BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) k =
          BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) j := ⟨j,rfl⟩
      have he := (BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d)).injective hn.choose_spec
      simp only [Sum.elim_inl,originalRule,verifierRule,dite_eq_left hn,Rule.inDimension,ruleTag,he]
  · simp [routedPowerSite]

/-- On each hidden and public bit assignment the actual seed's survival is exactly
zero padding and all sparse checks, with the report function computed from its
fine wires and no externally supplied report-correctness hypothesis. -/
theorem seed_alive_trueReports (inject : Function.Injective report) (z : W.Hidden position) (c a x) :
    let uses := trueReports (W.routedRules position report) (cell position W.route) position z
      (routedPacking position W.route (fun _ => le_rfl)) c a x
    W.seedTags (Gadget := Gadget) position z c a x ≠ 0 ↔
      padOK (routedPacking position W.route (fun _ => le_rfl)) c a x ∧
      ∀ v, cellRead (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
        (guard (W.routedRules position report) uses) c v a x = true := by
  intro uses
  apply W.seed_alive_checked position report z uses c a x
  intro v
  apply trueReports_correct
  intro i k p hi hk
  obtain ⟨j,hj,hjp⟩ := (W.routed_ruleTag_iff position report i p).mp hi
  obtain ⟨l,hl,hlp⟩ := (W.routed_ruleTag_iff position report k p).mp hk
  exact hj.symm.trans ((congrArg (W.routedPowerSite position) (inject (hjp.trans hlp.symm))).trans hl)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryGeometryPaths

/-! # Chronological returns of the real pin and profile prefix

On an invalid broadcast the whole prefix has no return. For a valid broadcast every pin choice
has exactly one continuation through the geometry evaluator, with the stated words and time.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA GeometryAdvice DiagonalResidueRAM
open RoutingISA.Evaluator

variable {w k o : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w} {mem : Memory w}

/-- The complete prefix on the evaluation branch after the common header is selected. -/
def pinGeometry : Code := .seq preparePins reconstruct

private theorem GeometryReturn.eq_return {fresh dest clock : ℕ} {out : Fin o → ℕ} {es after result}
    (h : GeometryReturn pub mac bank mem fresh dest clock out es after result)
    (y : Returns reconstruct pub mac bank mem) : y.val = (es,after,result) := by
  have he : y.val.1 = es := ((h.unique _ _).mp y.property.execute).1
  obtain ⟨_,hr,hm⟩ := y.property.eq_of_shared_events h.run (tail := []) (tail' := []) (by simpa using he)
  exact Prod.ext he (Prod.ext hr hm)

/-- Complete chronological equivalence through the pin-preparation and geometry stages, with
bit choices preserved and the unchanged-lower-memory property measured relative to the pin
memory for the same real private choice. -/
theorem pinGeometry_paths (pins : (Fin k → Bool) ≃ Pins.Return pub mac bank mem)
    (ok : Prop) (fresh dest pinTime clock : ℕ) (out : Fin o → ℕ)
    (steps : ∀ g, let h := pins g
      h.val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost h.val.1 ≤ pinTime ∧
      ((∃ es choices, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,h.val.2.1⟩ h.val.2.2 choices = some es) ↔ ok) ∧
      (ok → ∃ es after result, GeometryReturn pub mac h.val.2.1 h.val.2.2 fresh dest clock out es after result)) :
    (Nonempty (Returns pinGeometry pub mac bank mem) ↔ ok) ∧
      (ok → ∃ E : (Fin k → Bool) ≃ Returns pinGeometry pub mac bank mem, ∀ g,
        (E g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost (E g).val.1 ≤ pinTime+clock ∧
        signedWeight (E g).val.1 = 1 ∧ (∀ i, readings (E g).val.2.2 (dest+i.val) = out i) ∧
        ∀ a < fresh, (E g).val.2.2 a = (pins g).val.2.2 a) := by
  classical
  let split := seqReturnEquiv preparePins reconstruct pub mac bank mem
  have accepted (y : Returns pinGeometry pub mac bank mem) : ok := by
    let z := split.symm y
    let g := pins.symm z.1
    have eq : pins g = z.1 := pins.apply_symm_apply _
    have test := (steps g).2.2.1
    rw [eq] at test
    exact test.mp ⟨z.2.val.1,_,z.2.property.execute⟩
  have build (pass : ok) : ∃ E : (Fin k → Bool) ≃ Returns pinGeometry pub mac bank mem, ∀ g,
        (E g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost (E g).val.1 ≤ pinTime+clock ∧
        signedWeight (E g).val.1 = 1 ∧ (∀ i, readings (E g).val.2.2 (dest+i.val) = out i) ∧
        ∀ a < fresh, (E g).val.2.2 a = (pins g).val.2.2 a := by
    choose es b m h using fun g => (steps g).2.2.2 pass
    let extend (g : Fin k → Bool) : Returns pinGeometry pub mac bank mem :=
      split ⟨pins g,⟨(es g,b g,m g),(h g).run⟩⟩
    have inj : Function.Injective extend := by
      intro g j eq
      apply pins.injective
      exact congrArg Sigma.fst (split.injective eq)
    have sur : Function.Surjective extend := by
      intro y
      obtain ⟨⟨p,y'⟩,rfl⟩ := split.surjective y
      obtain ⟨g,rfl⟩ := pins.surjective p
      exact ⟨g,congrArg (fun u => split ⟨pins g,u⟩) (Subtype.ext ((h g).eq_return y').symm)⟩
    refine ⟨Equiv.ofBijective extend ⟨inj,sur⟩,fun g => ?_⟩
    have effect := (h g).effects
    have pp := Pins.preparePins_positive (pins g).property
    have plus : signedWeight (pins g).val.1 = 1 := by
      apply List.prod_eq_one
      simp only [List.mem_map]
      rintro _ ⟨a,ha,rfl⟩; simp [pp a ha,TeamRAM.Sign.value]
    change ((pins g).val.1++es g).flatMap TeamRAM.Event.choices = _ ∧ traceCost ((pins g).val.1++es g) ≤ _ ∧
      signedWeight ((pins g).val.1++es g) = 1 ∧ _
    rw [List.flatMap_append,(steps g).1,effect.2.2,List.append_nil,show traceCost ((pins g).val.1++es g) = _ from VPVNP.RAMBuckets.cost_append ..]
    refine ⟨rfl,Nat.add_le_add (steps g).2.1 (h g).time,?_,(h g).words,(h g).preserved⟩
    simpa only [signedWeight,List.map_append,List.prod_append,one_mul] using congrArg₂ (·*·) plus effect.2.1
  exact ⟨⟨fun ⟨y⟩ => accepted y,fun pass => ⟨(build pass).choose (fun _ => false)⟩⟩,build⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkWords

/-! # Arithmetic words for the permanent per-site private areas

Fixed gate frames evaluate one expression per named row from shared input
columns. Birth sites read their accepted multiplicities. Work and current
incidence are kept as distinct fields until the next retention step.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening.StaticRows InheritedProfile ParseBatchSort VPVNP.VerifierNetwork Word
open scoped Classical

variable {A B I σ : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype σ] {w : ℕ}

/-- Read a fixed arithmetic expression at each requested source row, sharing
the circuit that produced all the input words. -/
theorem exists_words (source : Frame σ (A × I × Fin w)) (row : B → A) (expr : B → WidthExpr I) :
    ∃ f : Frame σ (B × Fin w), f.size ≤ source.size + 1 + (∑ b, (expr b).nodes) * (100*(w+1)^2) ∧
      ∀ x b, let args := fun i => value (fun j => source.eval x (row b,i,j))
        (expr b).Fits w args → value (fun j => f.eval x (b,j)) = (expr b).eval args := by
  let leaf (b : B) := ((expr b).frame w).subst (Frame.initial (fun i : I × Fin w => (row b,i)))
  obtain ⟨joint,hs,he⟩ := exists_parallelFrames leaf
  let pick (i : B × Fin w) : Σ _ : B, Fin w := ⟨i.1,i.2⟩
  refine ⟨(joint.select pick).subst source,?_,?_⟩
  · have hsum := Finset.sum_le_sum (s := Finset.univ) fun b _ =>
      show (leaf b).size ≤ (expr b).nodes * (100*(w+1)^2) by
        simpa only [leaf,Frame.subst_size,Frame.initial_size,zero_add] using (expr b).frame_size w
    rw [← Finset.sum_mul] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    omega
  · intro x b args h
    let bits := fun i : I × Fin w => source.eval x (row b,i)
    have hb : (fun j => ((joint.select pick).subst source).eval x (b,j)) = ((expr b).frame w).eval bits := by
      funext j
      simp [pick,he,leaf,bits]
      congr 1
      funext i
      simp
    rw [hb]
    exact (expr b).frame_value w bits h

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- One complete template's arithmetic cost is fixed by the crossing identity. -/
noncomputable def birthNodes := ∑ v : TemplateSite e, (PoolCircuit.scaleExpr (workCount e v) (workScale e v)).nodes

/-- The immutable origin, terminal and paid work fields are computed directly
from the branch's matched count and selected histogram. -/
theorem exists_birth (counts : Frame σ (A × Option (Fin e.count) × Fin w)) :
    ∃ f : Frame σ ((A × TemplateSite e) × Fin w), f.size ≤ counts.size + 1 +
      Fintype.card A * birthNodes e * (100*(w+1)^2) ∧
      ∀ x a v, let cnt := fun i => value (fun j => counts.eval x (a,i,j))
        intrinsicWork e (cnt none) (cnt ∘ some) v < 2^w →
        value (fun j => f.eval x ((a,v),j)) = intrinsicWork e (cnt none) (cnt ∘ some) v := by
  let expr (z : A × TemplateSite e) := PoolCircuit.scaleExpr (workCount e z.2) (workScale e z.2)
  obtain ⟨f,hs,hf⟩ := exists_words counts Prod.fst expr
  refine ⟨f,?_,?_⟩
  · simpa only [expr,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,birthNodes] using hs
  · intro x a v cnt fit
    have eval : (expr (a,v)).eval cnt = intrinsicWork e (cnt none) (cnt ∘ some) v := by
      simp only [expr,PoolCircuit.scale_eval,intrinsicWork]
      cases workCount e v <;> rfl
    rw [← eval] at fit ⊢
    apply hf x (a,v)
    apply PoolCircuit.scale_fits w cnt (workCount e v) (workScale e v) (value_lt _)
    simpa only [expr,PoolCircuit.scale_eval] using fit

/-- A frame covers a live word in each genuine row and produces zero at
every unused slot of the same fixed rectangle. -/
structure Covers {V : Type*} {s : ℕ} (id : V ↪ Fin s) (n : V → ℕ) (f : Frame σ (Fin s × Fin w))
    (x : σ → Bool) : Prop where
  live : ∀ v, value (fun j => f.eval x (id v,j)) = n v
  hole : ∀ i, i ∉ Set.range id → value (fun j => f.eval x (i,j)) = 0

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalEndpointFields

/-! # Physical endpoint fields at an intermediate stored history node

The incidence scan reads cable names and widths directly from the current
assigned rows. Port attachment numbers and widths are fixed by the public
tree rectangle. No staging widths or physical cell labels are inputs to
the scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Shortening.PublicEndpoints Packing.CellAddressCircuit Packing.Inherited.Views
open Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0154 (storedSite_occupied)
open scoped Classical

variable {D V E n k w : ℕ} {P B σ : Type*} {bits : P → ℕ} [Fintype σ]
variable (vf : V ≤ 2^k) (read : Inputs B V E k w → σ) (host width : Fin n → ℕ)

/-- Aliases to the emitted cable rows, with constant bits for the stable
external attachment pointers. Singleton-site incidence ignores the owner
and staging-width selectors. -/
def endpointFields : Fields V E n 1 k 0 w (σ ⊕ Bool) where
  sites := Fin.castLEEmb vf
  cells := Fin.castLEEmb (by decide)
  owner _ _ := .inr false
  ptr
    | .inl (.inl i),j => .inl (read (.inr (i,.inr (true,j))))
    | .inl (.inr i),j => .inl (read (.inr (i,.inr (false,j))))
    | .inr i,j => .inr ((host i).testBit (k-1-j.val))
  edgeWidth i j := .inl (read (.inr (i,.inl j)))
  auxWidth _ _ := .inr false
  portWidth i j := .inr ((width i).testBit (w-1-j.val))

/-- Endpoint readiness is inherited from the true public rows, independently
of any auxiliary-width invariant. -/
theorem named_endpoints (N : Network D P bits) (site : N.Site ↪ Fin V) (edge : N.Edge ↪ Fin E)
    (dummy : Fin E → N.Site) (port : P ↪ Fin n) (x : σ → Bool)
    (names : Shortening.PublicEndpoints.Represents N site edge dummy (x ∘ read))
    (addr : ∀ p, host (port p) = (site (N.attach p)).val)
    (sizes : ∀ p, width (port p) = bits p) (fits : ∀ i, width i < 2^w)
    (holes : ∀ i ∉ Set.range port, width i = 0) :
    EndpointData N (endpointFields vf read host width) site edge port ((constants σ).eval x) := by
  have location (e : N.Edge) (side : Bool) :
      value (fun j => x (read (.inr (edge e,.inr (side,j))))) =
        (site (if side then N.src e else N.dst e)).val :=
    (names.addresses _ _).trans (congrArg Fin.val (storedSite_occupied ..))
  constructor
  · intro e
    simpa [endpointFields,Function.comp_def,constants_eval] using location e true
  · intro e
    simpa [endpointFields,Function.comp_def,constants_eval] using location e false
  · intro p
    simp only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inr,id_eq,
      ParseRecords.bigValue_testBit,Fin.castLEEmb_apply,Fin.val_castLE]
    rw [addr,Nat.mod_eq_of_lt ((site (N.attach p)).isLt.trans_le vf)]
  · intro e
    simpa only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inl] using
      (names.widths (edge e)).trans (Packing.Names.width_slot N edge dummy e)
  · intro p
    simp only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inr,id_eq,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (fits _),sizes]
  · intro i hi
    simpa only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inl] using
      (names.widths i).trans (Packing.Names.unused_row N edge dummy i hi).2.2
  · intro i hi
    simp only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inr,id_eq,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (fits i),holes i hi]

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryPrivateSites

/-! # Private site tapes on the selected normalized history

Parallel composition and cable sorting keep each site's private work in place.
Sewing appends the sorted physical intervals at each old site and installs the
origin, terminal and paid programs at the newly created sites. Following the
actual child indices therefore keeps a complete observation fiber from each
site's birth to its saved terminal tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

/-- A current site program, its intrinsic program at birth and its installed interval history. -/
structure Site.Lineage (inc : ℕ) where
  /-- Intrinsic bottom, origin, terminal or paid program. -/
  birth : Site
  /-- Current executable private program. -/
  program : Site
  /-- True successive interval installs from birth to this state. -/
  retention : birth.Retention program
  /-- All physical incidence words have their actual current extent. -/
  size : program.incoming = inc

/-- Start at the site's intrinsic program with its independent private choices. -/
def Site.Lineage.start (s : Site) {inc : ℕ} (h : s.incoming = inc) : Site.Lineage inc := ⟨s,s,.refl s,h⟩

/-- Reindex the incidence width while leaving the full private program and its history in place. -/
def Site.Lineage.castWidth {m n : ℕ} (s : Site.Lineage m) (h : m = n) : Site.Lineage n :=
  ⟨s.birth,s.program,s.retention,s.size.trans h⟩

open Crossing

/-- Actual installed private programs at every host of a network. -/
noncomputable abbrev Site.Programs {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits) :=
  (v : N.Site) → Site.Lineage (Inherited.incoming N v)

/-- Reindex the synthesized finite-port instance at a recursive boundary. -/
theorem incoming_instances {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (v : N.Site)
    {f g : Fintype P} : @Inherited.incoming D P f bits N v = @Inherited.incoming D P g bits N v :=
  congrArg (fun i => @Inherited.incoming D P i bits N v) (Subsingleton.elim f g)

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Shortening.CombiningStep
open Diagonal.ExternalSew Diagonal.CellEntries Epoch.Round
open scoped Classical

attribute [local instance] portFintype
set_option maxHeartbeats 1600000

variable {D m k d d' : ℕ} [NeZero D] {P I K B : Type} [Fintype P] [Fintype I] [Fintype B] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (e : PaidIdentity K D m) (s : Stage m B d' child) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : (Fin k × P) ↪ Fin np)
    (seedName : ((I → Deck (d'+1)) × B) → ℕ) (position : e.Entry → ℕ)

namespace Stage

private noncomputable abbrev oldEdge := CutCircuit.denseRows (raw child).layout s.slot
private noncomputable abbrev cuts (v : s.input.layout.Site) :=
  Layer.orderedCuts s.input (oldEdge s) portID v e s.label s.perm seedName s.orient (0,false) q edgeID

/-- The complete bank installed at all actual retained and newly born sites on this histogram. -/
noncomputable def privatePrograms : Site.Programs (s.result e q).pack.layout := by
  let previous : s.input.layout.Site → Site := fun v => (old v.1 v.2).program
  let actual := roundSites e s.input s.label s.perm s.orient (0,false) q seedName position
    siteID edgeID portID previous (cuts e s q edgeID portID seedName)
  intro v
  rcases v with v | fresh
  · let prior := old v.1 v.2
    have size := prior.size.trans (s.input_incoming v.1 v.2).symm
    exact ⟨prior.birth,actual (.inl v),
      orderedRetention e s.input s.label s.perm seedName s.orient (0,false) q v (oldEdge s) edgeID portID prior.retention size,rfl⟩
  · exact Site.Lineage.start (actual (.inr fresh))
      (roundSites_incoming e s.input s.label s.perm s.orient (0,false) q seedName position
        siteID edgeID portID previous _ (.inr fresh))

/-- Old work and the original program follow the genuine retained host of the public stage. -/
theorem privatePrograms_birth (v : (raw child).layout.Site) :
    (s.privatePrograms e q old siteID edgeID portID seedName position
      ((normalizedStage e s q).site v)).birth = (old v.1 v.2).birth := rfl

end Stage

section Storage

variable {E : ℕ} {Q : Type} {widths : Q → ℕ} (p saved : PlacedPack D Q widths K I d)
    (edges : p.pack.layout.Edge ↪ Fin E) (stored : saved = p.dense edges)

/-- The actual second cable sort and the equality transporting it to the saved state. -/
noncomputable def privateStorage : Storage p.pack.layout saved.pack.layout := by
  rw [stored]
  exact Storage.dense _ edges

/-- Transport all installed programs through the second cable sort. Finiteness instances
for the same nested ports may be synthesized differently on the two sides. -/
noncomputable def carryPrivatePrograms {fin fin' : Fintype Q}
    (old : @Site.Programs D Q fin widths p.pack.layout) : @Site.Programs D Q fin' widths saved.pack.layout := by
  subst saved
  letI := fin
  exact fun v => (old v).castWidth ((dense_incoming p.pack.layout edges v).symm.trans (incoming_instances _ _))

omit [NeZero D] [Field K] in
/-- The site's birth program is carried by the very same saved host as the exterior ancestry. -/
theorem carryPrivatePrograms_birth {fin fin' : Fintype Q}
    (old : @Site.Programs D Q fin widths p.pack.layout) (v : p.pack.layout.Site) :
    (carryPrivatePrograms p saved edges stored (fin' := fin') old
      ((privateStorage p saved edges stored).site v)).birth = (old v).birth := by
  subst saved
  rfl

end Storage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {Bin : Fin rounds → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : Program (B := Bin) e view) (store : F.SaveNames)

/-- The site, port and seed rows of the actual public serializer on each selected output.
Its cable directory comes from the very same dense save as the state transition. -/
structure SiteRows where
  /-- Number of public site rows on this output. -/
  nSite : ∀ i (c : Fin k → A i.val), (F.stage i c).Index e → ℕ
  /-- Site injection emitted on that histogram. -/
  sites : ∀ i c (q : (F.stage i c).Index e), ((F.stage i c).result e q).pack.layout.Site ↪ Fin (nSite i c q)
  /-- Width of the current nested port directory. -/
  nPort : ℕ → ℕ
  /-- Rows of the actual current ports. -/
  ports : ∀ i, Port k P i ↪ Fin (nPort i)
  /-- Seed names used in this round's stable interval row order. -/
  seeds : ∀ i : Fin rounds, ((I → Deck (depth (i.val+1)+1)) × Bin i) → ℕ

variable (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- Carry the entire selected sewn site program through the actual dense cable save. -/
noncomputable def savePrivatePrograms (i : Fin rounds) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout) :
    Site.Programs (view (i.val+1) (F.advance i c q)).pack.layout := by
  let st := F.stage i c
  let next := st.privatePrograms e q old (rows.sites i c q) (store.number i c q)
    (rows.ports (i.val+1)) (rows.seeds i) number
  exact carryPrivatePrograms (st.result e q) _ (store.number i c q) (store.stored i c q) next

/-- Host transport at the second dense save in the attained history. -/
noncomputable def siteStorage : DenseReplay.Saved F := fun i c q =>
  privateStorage ((F.stage i c).result e q) _ (store.number i c q) (store.stored i c q)

/-- The private birth program and exterior port lineage follow the same concrete saved host. -/
theorem savePrivatePrograms_birth (i : Fin rounds) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout) (v : (raw (fun j => view i.val (c j))).layout.Site) :
    (F.savePrivatePrograms store rows number i c q old
      ((F.siteStorage store i c q).site ((normalizedStage e (F.stage i c) q).site v))).birth =
      (old v.1 v.2).birth :=
  (carryPrivatePrograms_birth _ _ _ _ _ _).trans
    ((F.stage i c).privatePrograms_birth e q old _ _ _ _ _ v)

/-- Full private programs, including all earlier work tapes, on every attained saved histogram. -/
noncomputable def replayPrivatePrograms :
    (n : ℕ) → (hn : n ≤ rounds) → (a : Leaves k (A 0) n) →
    (initial : ∀ v : (parallelLeaves (fun x => (view 0 x).pack) n a).layout.Site, Site.Lineage
      (incoming (parallelLeaves (fun x => (view 0 x).pack) n a).layout v)) →
    (q : (F.system.histories n hn a).Index) →
    Site.Programs (view n (RowTrace.state F.system n hn a q)).pack.layout
  | 0, _, _, initial, _ => fun v => (initial v).castWidth (incoming_instances _ _)
  | n+1, hn, a, initial, q => by
    let hl := Nat.lt_of_succ_le hn
    let i : Fin rounds := ⟨n,hl⟩
    let c := fun j : Fin k => RowTrace.state F.system n hl.le (a j) (q.1 j)
    let children := fun j : Fin k => (parallelLeaves (fun x => (view 0 x).pack) n (a j)).layout
    let old (j : Fin k) := replayPrivatePrograms n hl.le (a j) (fun v =>
      (initial ⟨j,v⟩).castWidth ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq children j v))) (q.1 j)
    exact F.savePrivatePrograms store rows number i c q.2 old

/-- Every original private bank has exactly its original birth program at the actual
saved host of this full selected histogram. Newly inserted sites do not disturb its prefix. -/
theorem replayPrivatePrograms_birth (n : ℕ) (hn : n ≤ rounds) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (q : (F.system.histories n hn a).Index)
    (v : (parallelLeaves (fun x => (view 0 x).pack) n a).layout.Site) :
    (F.replayPrivatePrograms store rows number n hn a initial q
      ((normalizedAncestry F (F.siteStorage store) n hn a q).site v)).birth = (initial v).birth := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let i : Fin rounds := ⟨n,hl⟩
    let c := fun j : Fin k => RowTrace.state F.system n hl.le (a j) (q.1 j)
    let children := fun j : Fin k => (parallelLeaves (fun x => (view 0 x).pack) n (a j)).layout
    let src (j : Fin k) (w : (children j).Site) := (initial ⟨j,w⟩).castWidth
      ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq children j w))
    let old := fun j : Fin k => F.replayPrivatePrograms store rows number n hl.le (a j) (src j) (q.1 j)
    let here := (normalizedAncestry F (F.siteStorage store) n hl.le (a v.1) (q.1 v.1)).site v.2
    exact (F.savePrivatePrograms_birth store rows number i c q.2 old ⟨v.1,here⟩).trans
      (ih hl.le (a v.1) (src v.1) (q.1 v.1) v.2)

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedProfileValue

/-! # Summing the intrinsic work at newly born profile sites

The physical wire assignment is independent of the work guess. Exactly its
canonical padded work vector can contribute, with one empty observation list
when the field factor is one. Thus each native site realizes its original
physical origin or terminal table on all incident cable and exterior inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell Inherited BankSite CellSparse
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0248 (bits_left bits_right)
open scoped Classical

private theorem value_unique {R : Type*} [AddCommMonoid R] (s : Site) (weight : List (Bool × Option ℕ) → R)
    (input : Fin s.incoming → Bool) (target : Fin s.work → Bool) (good : Prop) [Decidable good]
    (h : ∀ g, s.observe (bits g input) = if g = target ∧ good then some [] else none) :
    s.value weight input = if good then weight [] else 0 := by
  unfold Site.value
  simp_rw [h]
  rw [Finset.sum_eq_single target]
  · by_cases hg : good <;> simp [hg]
  · intro x _ hx
    simp [hx]
  · simp

private noncomputable def exterior {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (v : N.Site)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) : Ports bits :=
  fun u => if h : N.attach u = v then x ⟨u,h⟩ else fun _ => false

private theorem read_inputs {D ne np : ℕ} {P : Type} {R : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (v : N.Site) (aux : N.Site → ℕ)
    (noloop : ∀ z : Incident N v, N.src z.val ≠ N.dst z.val) (g : Fin (aux v) → Bool)
    (z : ∀ c : Incident N v, Fin (N.width c.val) → Bool)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) (table : N.Tables R) :
    let bank := Inherited.bits g (inputWords N edgeID portID v z x)
    N.read table ((cellView N aux bank).wires edgeID portID v) (exterior N v x) v = table v z x := by
  intro bank
  apply congrArg₂ (table v)
  · funext c k
    exact (view_cable N v aux edgeID portID noloop bank c k).trans
      ((bits_right g _ _).trans (inputWords_wire N edgeID portID v z x c k))
  · funext u
    exact dite_eq_left u.property

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm) (a : S)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation3 "G₀" => G e p bin perm positive first q
local notation3 "j₀" => blocks p.layout bin perm m a
local notation3 "v₀" => seedSite e p bin perm positive first q a
local notation3 "work₀" => workAt e p bin perm positive first q
local notation3 "orig₀" => originSite e p bin perm positive first q a siteID edgeID portID
local notation3 "pack₀" => output e p bin perm positive first q

variable {R : Type*} [AddCommMonoid R] (weight : List (Bool × Option ℕ) → R) (ext : Ports bits)

/-- The sum over all origin work vectors contributes one empty observation exactly
when the sewn factor is one. -/
theorem origin_value (input : Fin ((orig₀).incoming) → Bool) :
    let v := v₀ (.inl ())
    let y := (cellView G₀ work₀ (Inherited.bits (fun _ : Fin ((orig₀).work) => false) input)).wires edgeID portID v
    (orig₀).value weight input = if (G₀).read (pack₀).table y ext v = 1 then weight [] else 0 := by
  intro v y
  apply value_unique (target := originWork e p bin perm positive first q a siteID edgeID portID y)
  intro g
  let b := Inherited.bits g input
  have hw : (cellView G₀ work₀ b).wires edgeID portID v = y :=
    view_wires_eq G₀ v work₀ edgeID portID (profile_noLoop e p bin perm positive first q a (.inl ()))
      b _ (fun i => (bits_right g input i).trans (bits_right (fun _ => false) input i).symm)
  have h := origin_observe e p bin perm positive first q a siteID edgeID portID ext b
  dsimp only at h
  rw [hw,show (fun k : Fin ((orig₀).work) => b k.val) = g from funext (bits_left g input)] at h
  exact h

/-- With unit weight on the empty observation, the native origin realizes the true
field-valued site table for every assignment to its incident wires and ports. -/
theorem origin_models (weight : List (Bool × Option ℕ) → K) (hone : weight [] = 1) :
    (orig₀).Models G₀ edgeID portID (v₀ (.inl ())) rfl weight (pack₀).table := by
  intro z x
  let v := v₀ (.inl ())
  let input := inputWords G₀ edgeID portID v z x
  let b := Inherited.bits (fun _ : Fin ((orig₀).work) => false) input
  let y := (cellView G₀ work₀ b).wires edgeID portID v
  let ext := exterior G₀ v x
  have ht := read_inputs G₀ edgeID portID v work₀ (profile_noLoop e p bin perm positive first q a (.inl ()))
    (fun _ => false) z x (pack₀).table
  change (orig₀).value weight input = _
  rw [← ht]
  change (orig₀).value weight input = (G₀).read (pack₀).table y ext v
  have h := origin_value e p bin perm positive first q a siteID edgeID portID weight ext input
  apply h.trans
  change (if (G₀).read (pack₀).table y ext (.inr ⟨a,.inl ()⟩) = 1 then weight [] else 0) = (G₀).read (pack₀).table y ext (.inr ⟨a,.inl ()⟩)
  rw [hone,origin_factor e p bin perm positive first q a y ext]
  split_ifs <;> simp_all

variable (binName : S → ℕ)
local notation3 "term₀" => terminalSite e p bin perm positive first q a siteID edgeID portID binName

/-- The terminal sums exactly one private work assignment for a valid selector,
feeder and gathered word, including empty hooks and zero term multiplicities. -/
theorem terminal_value (t : Fin D × Bool) (input : Fin ((term₀ t).incoming) → Bool) :
    let v := v₀ (.inr (.inl t))
    let y := (cellView G₀ work₀ (Inherited.bits (fun _ : Fin ((term₀ t).work) => false) input)).wires edgeID portID v
    (term₀ t).value weight input = if (G₀).read (pack₀).table y ext v = 1 then weight [] else 0 := by
  intro v y
  apply value_unique (target := terminalWork e p bin perm positive first q a siteID edgeID portID binName t y)
  intro g
  let b := Inherited.bits g input
  have hw : (cellView G₀ work₀ b).wires edgeID portID v = y :=
    view_wires_eq G₀ v work₀ edgeID portID (profile_noLoop e p bin perm positive first q a (.inr t))
      b _ (fun i => (bits_right g input i).trans (bits_right (fun _ => false) input i).symm)
  have h := terminal_observe e p bin perm positive first q a siteID edgeID portID ext b binName t
  dsimp only at h
  rw [hw,show (fun k : Fin ((term₀ t).work) => b k.val) = g from funext (bits_left g input)] at h
  exact h

/-- The native terminal with all actual clipped hook rows realizes its sewn table
in the original field, preserving every physical external and cable assignment. -/
theorem terminal_models (t : Fin D × Bool) (weight : List (Bool × Option ℕ) → K) (hone : weight [] = 1) :
    (term₀ t).Models G₀ edgeID portID (v₀ (.inr (.inl t))) rfl weight (pack₀).table := by
  intro z x
  let v := v₀ (.inr (.inl t))
  let input := inputWords G₀ edgeID portID v z x
  let b := Inherited.bits (fun _ : Fin ((term₀ t).work) => false) input
  let y := (cellView G₀ work₀ b).wires edgeID portID v
  let ext := exterior G₀ v x
  have ht := read_inputs G₀ edgeID portID v work₀ (profile_noLoop e p bin perm positive first q a (.inr t))
    (fun _ => false) z x (pack₀).table
  change (term₀ t).value weight input = _
  rw [← ht]
  change (term₀ t).value weight input = (G₀).read (pack₀).table y ext v
  have h := terminal_value e p bin perm positive first q a siteID edgeID portID weight ext binName t input
  apply h.trans
  change (if (G₀).read (pack₀).table y ext (.inr ⟨a,.inr (.inl t)⟩) = 1 then weight [] else 0) = (G₀).read (pack₀).table y ext (.inr ⟨a,.inr (.inl t)⟩)
  rw [hone,terminal_factor e p bin perm positive first q a y ext t]
  split_ifs <;> simp_all

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedSeedCapacity

/-! # Intrinsic seed locations fit in the selected physical tile budget

The incident area of one site is bounded by its tile's expanded records.
The two copied paid banks or padded profile work prefix is bounded by the
same record budget times the frozen seed multiplier. Together they bound
all input addresses of the intrinsic packet compiler.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
open Inherited BankSite BankJoint CellAddresses
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0170 (localRecords_mono)

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Intrinsic seed work is covered by the full expanded physical charge. -/
theorem intrinsic_work_le (j : ℕ) (h : Fin e.count → ℕ) (total : ∑ i,h i = j) (v : TemplateSite e) :
    intrinsicWork e j h v ≤ BankCharges.volume e j h v := by
  rcases v with ⟨⟩ | t | ⟨i,v⟩
  · exact (work_profile e j h total (.inl ())).le
  · exact (work_profile e j h total (.inr t)).le
  · rw [PaidSite.raw_work]
    change h i*PaidBox.arity e i v + h i*PaidBox.arity e i v ≤ h i*(1+2*PaidBox.arity e i v)
    ring_nf
    omega

variable [NeZero D] {P S : Type} [Fintype P] [Fintype S] {bits : P → ℕ} (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm)
local notation3 "G₀" => (output e p bin perm positive first q).layout

variable {T : Type*} (tile : (output e p bin perm positive first q).layout.Site → T)
    (prior payload : p.layout.Site → ℕ) (M : ℕ)
    (cap : ∀ t, localRecords (output e p bin perm positive first q).layout true
      (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
      (fun v => tile v = t) ≤ M)

include cap in
/-- Every virtual-cell incidence bank is bounded by the actual physical tile cap. -/
theorem incoming_le_cap (v : (G₀).Site) : incoming G₀ v ≤ M := by
  let prev : (G₀).Site → ℕ := Sum.elim prior (fun _ => 0)
  let pay : (G₀).Site → ℕ := Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)
  have h := wireCapacity_le G₀ id v prev pay
  exact h.trans ((localRecords_mono G₀ true prev pay (fun u hu => congrArg tile (show u = v from hu))).trans (cap (tile v)))

include cap in
/-- Full work and physical input slab, including loops, fit the chosen word budget. -/
theorem seed_slab_le (a : S) (v : TemplateSite e) :
    intrinsicWork e (blocks p.layout bin perm m a) (q a).val v +
      incoming G₀ (seedSite e p bin perm positive first q a v) ≤ BankCharges.bound e*M+M := by
  have hw := BankCharges.site_le e p bin perm positive first q tile prior payload M cap a v
  exact Nat.add_le_add ((intrinsic_work_le e _ _ (profileCounts_total e _ q a) v).trans ((Nat.le_add_left _ _).trans hw))
    (incoming_le_cap e p bin perm positive first q tile prior payload M cap _)

variable {ne np : ℕ} (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)

include cap in
/-- Each actual intrinsic location field of the frozen public seed encoder fits that same slab bound. -/
theorem relative_location_le (a : S) (z : Σ v : TemplateSite e, Location e v) :
    relativeRaw e p bin perm positive first q a edgeID portID (.inr z) ≤ BankCharges.bound e*M+M := by
  rcases z with ⟨v,(_ | _ | r)⟩
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · cases hr : reference e v r with
    | none => simp [relativeRaw,hr]
    | some pair =>
      obtain ⟨u,side⟩ := pair
      rw [relative_raw_ref e p bin perm positive first q a edgeID portID v r u side hr]
      have hv := reference_site e p bin perm positive first q a v r u side hr
      apply (Nat.add_le_add_left _ _).trans (seed_slab_le e p bin perm positive first q tile prior payload M cap a v)
      cases side
      · exact (Nat.le_add_right _ _).trans ((wireEnd_le G₀ edgeID portID _ ⟨.inr (.inr ⟨a,u⟩),.inr rfl⟩).trans_eq (congrArg (incoming G₀) hv))
      · exact (Nat.le_add_right _ _).trans ((wireEnd_le G₀ edgeID portID _ ⟨.inr (.inr ⟨a,u⟩),.inl rfl⟩).trans_eq (congrArg (incoming G₀) hv))

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end
