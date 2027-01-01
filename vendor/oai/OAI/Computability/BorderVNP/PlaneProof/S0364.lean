module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0243
public import OAI.Computability.BorderVNP.PlaneProof.S0345
public import OAI.Computability.BorderVNP.PlaneProof.S0351
public import OAI.Computability.BorderVNP.PlaneProof.S0325
public import OAI.Computability.BorderVNP.PlaneProof.S0354
public import OAI.Computability.BorderVNP.PlaneProof.S0283
public import OAI.Computability.BorderVNP.PlaneProof.S0355
public import OAI.Computability.BorderVNP.PlaneProof.S0293
public import OAI.Computability.BorderVNP.PlaneProof.S0266
public import OAI.Computability.BorderVNP.PlaneProof.S0350
public import OAI.Computability.BorderVNP.PlaneProof.S0342
public import OAI.Computability.BorderVNP.PlaneProof.S0301
public import OAI.Computability.BorderVNP.PlaneProof.S0230
public import OAI.Computability.BorderVNP.PlaneProof.S0349
public import OAI.Computability.BorderVNP.PlaneProof.S0353
public import OAI.Computability.BorderVNP.PlaneProof.S0220

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFinalCellObservationTail

/-! # The original signed observation list is independent of the guessed report tail -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open CellSparse CellAddresses Crossing
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0345 (region sizes off off_fits read_prefix tie_read rows_observations)

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
    (portID : P ↪ Fin np) (state : N.Site → Site)
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c (sizes N state)) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool)

private theorem site_checked (merged : List (List Factor)) (base : N.Site → ℕ)
    (v : {v : N.Site // cell v=c}) (bank : ℕ → Bool) :
    (⟨merged,siteRows N cell c siteID edgeID portID state base v,[]⟩ : Directory).guardedObservations bank =
      if ∀ r ∈ ties N cell c siteID edgeID portID state v, r.Valid merged bank then
        (state v.val).placedObserve merged (off N cell c siteID state v) (base v.val) bank else none := by
  rw [Directory.guardedObservations,rows_observations]
  unfold Site.placedObserve
  simp only [siteRows,List.forall_mem_append,Site.placedDirectory]
  split_ifs <;> simp_all
  symm
  apply ite_eq_right
  intro hg
  exfalso
  have hn : ¬ ∀ r ∈ (state v.val).placedRows (off N cell c siteID state v) (base v.val), r.Valid merged bank := by
    push Not
    assumption
  exact hn hg

/-- The original ordered signed/gadget observations and all site checks
persist across *any* trailing binary reports, even malformed ones. -/
theorem checked_site_tail (merged : List (List Factor)) (base : N.Site → ℕ)
    (hs : ∀ v, (state v).incoming=incoming N v) (v : {v : N.Site // cell v=c})
    (locality : (state v.val).Local) (fit : ∀ r ∈ (state v.val).rows, r.BoxRefFits (state v.val).boxes.length)
    (span : base v.val+(state v.val).boxes.length ≤ merged.length)
    (get : ∀ j < (state v.val).boxes.length, merged.getD (base v.val+j) [] = (state v.val).boxes.getD j [])
    (relative : (state v.val).RelativeBoxes) (tail : List Bool) :
    let dir := (⟨merged,siteRows N cell c siteID edgeID portID state base v,[]⟩ : Directory)
    let pre := region N cell c state g a x
    dir.guardedObservations (lookup (pre++tail)) = dir.guardedObservations (lookup pre) := by
  dsimp only
  let pre := region N cell c state g a x
  let shift := off N cell c siteID state v
  have ht : (∀ r ∈ ties N cell c siteID edgeID portID state v, r.Valid merged (lookup (pre++tail))) ↔
      ∀ r ∈ ties N cell c siteID edgeID portID state v, r.Valid merged (lookup pre) := by
    simp only [ties,List.forall_mem_map]
    exact forall_congr' fun r => imp_congr_right fun _ =>
      tie_read N cell c siteID edgeID portID state hs g a x v r merged tail
  rw [site_checked,site_checked]
  apply if_congr ht _ rfl
  rw [(state v.val).placed_observe merged shift (base v.val) fit span get (relative.reachable shift),
      (state v.val).placed_observe merged shift (base v.val) fit span get (relative.reachable shift)]
  apply locality
  intro j hj
  exact read_prefix N cell c state g a x tail _ ((Nat.add_lt_add_left hj shift).trans_le (off_fits N cell c siteID state v))

end Packing.Inherited.Placement

namespace Packing.Inherited.FinalCell

open CellSparse CellAddresses Crossing BankBoxOrdinal
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0097 (entries before_length split_table)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0332 (slot_live off)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0345 (region)

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → ℕ) (c : ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
    (portID : P ↪ Fin np) (owner : Fin ns → ℕ) (state : N.Site → Site)

omit [Fintype P] in
private theorem firstBox_span {v : N.Site} (hv : v ∈ sites siteID owner c) :
    firstBox siteID owner state v + (state v).boxes.length ≤
      ((sites siteID owner c).flatMap fun u => (state u).boxes).length := by
  let bs := slots siteID fun u => (state u).boxes
  rw [← sorted_fragments siteID owner (fun u => (state u).boxes) c,← site_owner siteID owner hv]
  change _ ≤ (table owner bs (owner (siteID v))).length
  rw [split_table,List.length_append,List.length_append,before_length]
  have live : bs (siteID v) = (state v).boxes := slot_live siteID _ v
  rw [live]
  exact Nat.add_le_add_left (Nat.le_add_right _ _) _

/-- All passing site wiring and actual gadget row identities are fixed before
the all-team report guesses. The proof uses the selected stable box ordinals
and the true finite region occupied by every retained site and endpoint. -/
theorem guarded_tail (reports : List (List ℕ)) (ho : ∀ v, owner (siteID v)=cell v)
    (hin : ∀ v, (state v).incoming=incoming N v) (schema : ∀ v, (state v).Schema)
    (locality : ∀ v, (state v).Local) (relative : ∀ v, (state v).RelativeBoxes)
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c (fun v => (state v).size)) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) (tail : List Bool) :
    let dir := directory owner N cell siteID edgeID portID state c reports
    let pre := region N cell c state g a x
    dir.guardedObservations (lookup (pre++tail)) = dir.guardedObservations (lookup pre) := by
  dsimp only
  let live := sites siteID owner c
  let merged := live.flatMap fun v => (state v).boxes
  let base := firstBox siteID owner state
  let rs := fun v => (state v).placedRows (off N cell siteID state v) (base v) ++ binding N cell siteID edgeID portID state v
  apply Directory.flatMap_guarded_congr live merged rs
  intro v hv
  have eq := (ho v).symm.trans (site_owner siteID owner hv)
  let vv : {v : N.Site // cell v=c} := ⟨v,eq⟩
  have h := Placement.checked_site_tail N cell c siteID edgeID portID state g a x merged base hin vv
    (locality v) (fun r hr => (schema v r hr).1) (firstBox_span N c siteID owner state hv)
    (fun _ hi => box_get siteID owner state hv _ hi) (relative v) tail
  subst c
  exact h

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistorySewnTagModels

/-! # Tagged observation fibers after exterior sewing

At a retained vertex each old incidence lane has a physical source in the
new edge and port directories, or is clamped to zero. Appending these checks
to its lineage retains the same birth work and complete tagged entry for
every local assignment of the sewn network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical

variable {D ae ap be bp : ℕ} {A P U Free Cable : Type}
    [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (progs : Site.Programs N)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "read₀" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port

/-- The same vertex and birth program, with the physical sewn incidence
bank appended by the zero and copy interval records. -/
noncomputable def sewnPrograms : Site.Programs out := fun v =>
  let s := progs v
  let read := read₀ v ∘ Fin.cast s.size
  ⟨s.birth,stage s.program (incoming out v) (intervals read),.forced s.retention read,rfl⟩

/-- The complete tag at every sewn input has the predecessor's ordered
observations and scalar-ID multiplicities under the same birth predicate. -/
theorem sewnTagModels {Param Gadget : Type*} (tags : N.Tables (Entry Param Gadget))
    (number : Gadget ↪ ℕ) (pred : N.Site → (ℕ → Bool) → Prop)
    (model : Site.Programs.TagModels N oldEdge oldPort progs tags number pred) :
    Site.Programs.TagModels out edge port
      (sewnPrograms N lane B gw freeLane owner aligned oldEdge oldPort edge port progs)
      (B.layout.externalTables gw freeLane owner aligned (B.tables (FineView.tables N lane tags))) number pred := by
  intro v z x
  obtain ⟨physical,table⟩ := sewnRead_table N lane B gw freeLane owner aligned oldEdge oldPort edge port tags v z x
  let s := progs v
  let read := read₀ v ∘ Fin.cast s.size
  let input := inputWords out edge port v z x
  change Nonempty (Site.TagRead s.birth (s.retention.readInput (oldInput s.program read input))
    (fun g => pred v (Site.Programs.extendWork g)) _ number)
  rw [table]
  exact (congrArg (fun w => Nonempty (Site.TagRead s.birth (s.retention.readInput w)
    (fun g => pred v (Site.Programs.extendWork g)) _ number))
    (funext fun k => physical (Fin.cast s.size k))).mpr (model v _ _)

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalStageTagModels

/-! # Complete pointwise tagged models of a physically normalized crossing stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Diagonal.CellEntries

/-- Equal numerical sparse edge names give exactly the same physical input
and tagged work predicate, even when the capacity is presented differently. -/
theorem TagModel.numbered {D m n np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Param Gadget : Type*}
    (N : Network D P bits) (old : N.Edge ↪ Fin m) (new : N.Edge ↪ Fin n) (ports : P ↪ Fin np) (v : N.Site)
    (p : Lineage (Inherited.incoming N v)) (compatible : (Fin p.birth.work → Bool) → Prop)
    (t : N.Tables (Entry Param Gadget)) (number : Gadget ↪ ℕ) (cap : n=m) (rows : ∀ z, (new z).val=(old z).val)
    (model : TagModel N old ports v p compatible t number) : TagModel N new ports v p compatible t number := by
  subst n
  obtain rfl : new=old := DFunLike.ext _ _ fun z => Fin.ext (rows z)
  exact model

/-- Pointwise equivalent predicates select identical original private work. -/
theorem TagModel.congrPred {D m np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Param Gadget : Type*}
    {N : Network D P bits} {rows : N.Edge ↪ Fin m} {ports : P ↪ Fin np} {v : N.Site}
    {p : Lineage (Inherited.incoming N v)} {pred next : (Fin p.birth.work → Bool) → Prop}
    {tags : N.Tables (Entry Param Gadget)} {number : Gadget ↪ ℕ}
    (old : TagModel N rows ports v p pred tags number) (eq : ∀ g, pred g ↔ next g) :
    TagModel N rows ports v p next tags number :=
  (funext fun g => propext (eq g)) ▸ old

end Packing.Inherited.Site.Lineage

namespace Diagonal.CellEntries.DenseReplay

open Cover Crossing Shortening Adaptive PublicParallel Packing Packing.Inherited PackedHistoryCircuit.Normalized
open Diagonal.ExternalSew Site.Programs
open scoped Classical

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable {D m k d next exp : ℕ} [NeZero D] {P I K B E : Type} [Fintype P] [Fintype I] [Fintype B]
    [Field K] [Field E] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    {Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    (s : Stage m B next child) (input : ∀ j, Tracked Team Param Gadget exp (child j).pack.layout)
    (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np cap : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (seed : ((I → Deck (next+1)) × B) → ℕ) (rows : ∀ j, (child j).pack.layout.Edge ↪ Fin cap)
    (hcap : s.rowCount=k*cap) (hslot : ∀ z, (s.slot z).val = (parallelName rows z).val)
    (pred : ∀ j, (child j).pack.layout.Site → (ℕ → Bool) → Prop)
    (models : ∀ j, TagModels (child j).pack.layout (rows j) port (old j) (input j).tags num (pred j))

local notation3 "ports" => Parallel.portRows k port
local notation3 "tagged" => (fun j : Fin k => (⟨(child j).pack.layout,(input j).tags⟩ : Pack D P bits (Entry Param Gadget)))
local notation3 "before" => CutCircuit.denseRows (raw child).layout s.slot

omit [Field K] in
include hcap hslot models in
/-- The physically ordered input carries the old birth program at each
child vertex, with the same prescribed independent choices. -/
theorem ordered_tagModel (i : Fin k) (v : (child i).pack.layout.Site) :
    Site.Lineage.TagModel s.input.layout before ports ⟨i,v⟩ ((old i v).castWidth (s.input_incoming i v).symm)
      (fun g => pred i v (extendWork g)) (ordered s input).tags num := by
  let p := old i v
  let parallel := parallelPacks tagged
  let t := p.castWidth (Parallel.incoming_eq (fun j => (child j).pack.layout) i v).symm
  let test := fun (g : Fin p.birth.work → Bool) => pred i v (extendWork g)
  have h := Site.Lineage.TagModel.parallel tagged rows port i v p test num (models i v)
  have atRows := Site.Lineage.TagModel.numbered parallel.layout (parallelName rows) s.slot ports ⟨i,v⟩ t test parallel.table
    num hcap hslot h
  exact Site.Lineage.TagModel.dense parallel s.slot ports ⟨i,v⟩ t test num atRows

include hcap hslot models in
/-- The entire actual stage, before the second dense save, preserves the
pointwise signed observation fiber on the specialized tags. Only retained
old sites carry independent bottom-work predicates. -/
theorem stage_tagModels :
    TagModels (s.result e q).pack.layout edgeID ports
      (s.privatePrograms e q old siteID edgeID ports seed (num ∘ pos)) (stageOutput s input e y hy pos q).tags num
      (carryPred (normalizedStage e s q).site (fun v => pred v.1 v.2)) := by
  intro v
  rcases v with v | ⟨a,v⟩
  · let prior := (old v.1 v.2).castWidth (s.input_incoming v.1 v.2).symm
    have hm := ordered_tagModel s input num old port rows hcap hslot pred models v.1 v.2
    have src := Site.Lineage.TagModel.orderedLayer e y hy s.input s.label s.perm seed s.orient (0,false) q v before
      edgeID ports prior (fun g => pred v.1 v.2 (extendWork g)) (ordered s input).tags pos num hm
    exact Site.Lineage.TagModel.congrPred src (fun g =>
      (carryPred_old (normalizedStage e s q).site (fun u => pred u.1 u.2) v (extendWork g)).symm)
  · have src := stage_birth_tagModel s input e y hy pos num q old siteID edgeID ports seed a v
    exact Site.Lineage.TagModel.congrPred src (fun g => ⟨fun _ =>
      carryPred_new (normalizedStage e s q).site _ (fun _ eq => Sum.inl_ne_inr eq) (extendWork g),fun _ => True.intro⟩)

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFlattenTagModels

/-! # Physical birth-tag predicates on the terminal flattened copy and port order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Programs

open Crossing Shortening Shortening.Adaptive Diagonal.CellEntries Diagonal.ExternalSew
open PackedHistoryCircuit.Normalized
open scoped Classical

variable {k D M np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Param Gadget : Type}
    (b : ℕ) [Fintype (Port k P b)] (p : Pack D (Port k P b) (width bits k b) (Entry Param Gadget))
    (rows : p.layout.Edge ↪ Fin M) (port : Port k P b ↪ Fin np) (progs : Site.Programs p.layout)
    (number : Gadget ↪ ℕ) (pred : p.layout.Site → (ℕ → Bool) → Prop)

/-- Flattening the labels of a tagged pack preserves every original
private-work predicate and tagged observation, on the exact final
copy-major physical port rows. -/
theorem TagModels.flatten (old : TagModels p.layout rows port progs p.table number pred) :
    let L := flattenPack b p
    TagModels L.layout rows (Flat.portRows b port)
      (fun v => (progs v).castWidth (Flat.incoming_eq b p v).symm) L.table number pred := by
  intro L v z x
  let prog := progs v
  have each (i : Fin prog.program.incoming) := flat_inputWords b p rows port v z x (Fin.cast prog.size i)
  exact (congrArg (fun w => Nonempty (Site.TagRead prog.birth (prog.retention.readInput w)
    (fun g => pred v (extendWork g)) (L.table v z x) number)) (funext each)).mpr (old v _ _)

/-- Reindexing the original predicate by an equivalence is ordinary
function composition with its inverse on the original site. -/
theorem carryPred_equiv {A B : Type*} (e : A ≃ B) (p : B → (ℕ → Bool) → Prop) :
    carryPred e.symm.toEmbedding p = p ∘ e := by
  funext a w
  have h := carryPred_old e.symm.toEmbedding p (e a) w
  exact propext (by simpa only [Equiv.toEmbedding_apply,Equiv.symm_apply_apply,Function.comp_apply] using h)

variable {m steps : ℕ} [NeZero D] {I K : Type} [Fintype I] [Field K]
    {A : ℕ → Type*} {B : Fin steps → Type} [∀ j, Fintype (B j)] {depth : ℕ → ℕ} {e : PaidIdentity K D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : PackedHistoryCircuit.Normalized.Program (B := B) e view) (save : DenseReplay.Saved F)
    (flat : Fin (k^steps) → A 0) (q : (F.system.histories steps le_rfl (leavesEquiv k _ steps flat)).Index)

omit [Fintype P] in
/-- The nested carried predicate on a terminal histogram is exactly the
one carried by the genuine retained-site injection from the flat leaf
array. This equality also covers nonoriginal sites. -/
theorem carryPred_normalizedHosts
    (pred : (parallelPacks fun i => (view 0 (flat i)).pack).layout.Site → (ℕ → Bool) → Prop) :
    carryPred (normalizedAncestry F save steps le_rfl (leavesEquiv k _ steps flat) q).site
      (pred ∘ originalNames (fun z => (view 0 z).pack) steps flat) =
    carryPred (normalizedHosts F save flat q).site pred := by
  let orig := originalNames (fun z => (view 0 z).pack) steps flat
  let kept := (normalizedAncestry F save steps le_rfl (leavesEquiv k _ steps flat) q).site
  change carryPred kept (pred ∘ orig) = carryPred (orig.symm.toEmbedding.trans kept) pred
  rw [←carryPred_equiv orig pred,carryPred_trans]

end Packing.Inherited.Site.Programs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCompilerFields

/-! # Shape and scalar bounds of an installed one-copy site table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing

/-- Both the fixed template shapes and the two numeric scales of the actual
one-copy tables are present in the final compiler input. -/
def Site.CompilerFields {D m : ℕ} {K : Type*} [Field K] (s : Site) (e : PaidIdentity K D m) (V U : ℕ) : Prop :=
  s.CompilerRows e ∧ s.SplitFields V U

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRoutedBirthCompilerRows

/-! # Compiler row bounds for the routed fine verifier at birth

Both original Boolean vertices and equality relays obey the same trivalence
bound. Staging and padding then give the initial row bounds for the concrete
box whose rules read the wired witness and its designated report positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse GridBoxes Inherited Shortening
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val) (copies capFine capReport : ℕ)
variable {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m)

/-- Trivalence supplies the full initial invariant of the actual stored site.
Its range includes the padding, staged unary checks and report sources. -/
theorem born_compilerRows (tri : N.Trivalent) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
      v rules copies capFine capReport).CompilerRows e := by
  obtain ⟨hs,hr⟩ := born_schema_rowBound N cell position pack width owner lane aligned
    siteID edgeID portID channelID groupID v rules copies capFine capReport
  apply Site.CompilerRows.of_initial e hs hr
  exact born_tableBound N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
    v rules copies capFine capReport (fun u => (N.lane_count_le tri.1 u).trans (tri.2 u))

end Packing.BottomGridBank

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction Shortening
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Equality of deck positions used by the wired verifier's path subdivision. -/
noncomputable local instance routedCompilerDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

/-- The input to the concrete bottom box remains trivalent at every site
after subdivision along the paths of the chosen verifier witness. -/
theorem routedFine_trivalent : (W.routedFine position).Trivalent :=
  (wiredFine G d D W.trees).trivalent_subdivide
    (BooleanLayout.trivalent (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d))
    (wireRoutes position W.route)

variable {C Q A : Type} [Fintype C] [Fintype Q] [Fintype A] {H : ℕ} {src dst : Q → C}
variable (N : Network D (Fin r × Fin (publicWidth G)) (fun _ => 1))
    (atSite : N.Site → C) (pos : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (pack : (N.cellNetwork atSite pos).ChannelPacking src dst H)
    (width : A → ℕ) (owner : A → C) (lane : (Fin r × Fin (publicWidth G)) ↪ (a : A) × Fin (width a))
    (aligned : ∀ p, owner (lane p).1 = atSite (N.attach p))
    {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa)
    (v : C) (rules : ∀ u : {u : N.Site // atSite u = v}, Rule N u.val)
    {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m)

/-- A bottom bank on the true routed verifier obeys the fixed compiler bounds
for every chosen cell, rule list, and multiplicity. The network parameter lets
callers use the definitionally identical network in their physical layout. -/
theorem seedBorn_compilerRows (hN : N = W.routedFine position) (copies capFine capReport : ℕ) :
    (BottomGridBank.born N atSite pos pack width owner lane aligned siteID edgeID portID
      channelID groupID v rules copies capFine capReport).CompilerRows e :=
  BottomGridBank.born_compilerRows N atSite pos pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules copies capFine capReport e (hN.symm ▸ W.routedFine_trivalent position)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSubdivisionCompilerRows

/-! # Compiler row bounds after physical cable subdivision

Retaining an old site adds only equality rows. Each newly born interior site
has one equality row and empty box storage. Hence subdividing the actual cables
preserves the two fixed template bounds independently of the hop count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing CellSparse Shortening
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide routes).Edge ↪ Fin n)
    (portID : P ↪ Fin np) {K : Type*} [Field K] {k : ℕ} (e : PaidIdentity K D k)

/-- The original program keeps its one-copy tables and gains only bounded
equality rows when its physical incidence words move to the selected hops. -/
theorem originalProgram_compilerRows (v : N.Site) (s : Site) (h : s.CompilerRows e) :
    (originalProgram N routes v oldID newID portID s).CompilerRows e :=
  ⟨s.schema_retain h.1 _ _,s.rowBound_retain h.2.1 (by omega) _ _,h.2.2.retain _ _⟩

/-- A newly inserted relay has exactly one equality row, including on a
zero-width cable, and its one-copy table list is empty. -/
theorem relaySite_compilerRows (j : (a : N.Edge) × Fin (routes.interior a)) :
    (relaySite N routes newID portID j).CompilerRows e := by
  apply Site.CompilerRows.of_initial
  · intro r hr
    change r ∈ [relayRecord N routes newID portID j] at hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨trivial,trivial⟩
  · intro r hr
    change r ∈ [relayRecord N routes newID portID j] at hr
    obtain rfl := List.mem_singleton.mp hr
    exact Nat.le_refl 9
  · intro fs hs
    exact False.elim (List.not_mem_nil hs)

/-- The actual subdivided program at every physical site satisfies the same
invariant as the program on the original cable network. -/
theorem subdividePrivatePrograms_compilerRows (prior : Site.Programs N)
    (h : ∀ v, (prior v).program.CompilerRows e) (z : (N.subdivide routes).Site) :
    (subdividePrivatePrograms N routes oldID newID portID prior z).program.CompilerRows e := by
  cases z with
  | inl v => exact originalProgram_compilerRows N routes oldID newID portID e v _ (h v)
  | inr j => exact relaySite_compilerRows N routes newID portID e j

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalReportLedger

/-! # The complete emitted report and cube descriptor list has the physical path tally

A private cell checks its own reported digit addresses while the scanner uses
absolute RAM addresses. The two operands are compared only by their coordinate
and natural value. The proof also permits repeated, equal cube IDs and zero
unary increments at different true report positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open Crossing Diagonal Diagonal.CellEntries DiagonalTallyMaterialize DiagonalTallyCellReports
open scoped BigOperators Classical

variable {l : ReportLayout} {n d blocks b h K s D B T : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] {N : Network D P bits} {cell : N.Site → Cell}
variable (tags : N.Tables (Entry (Fin l.parameters) (Fin l.gadgets)))
    (pos : Packet n d blocks → TableEntry n b h K s → Fin l.gadgets)
    (words : PowerWords (Fin T) (Fin l.parameters) (Fin l.gadgets) B N tags)
    (label : Cell → Label (n+1) d) (team : Fin d → Fin T)
    (a : Path N cell n d blocks b h K s) (t : Fin T)
    (o : Orders tags words label team a t)
    (uses : PowerSlot (Fin T) (Fin l.parameters) B → UseRead)
    (cells : ∀ c : Cell, CellRead {v : N.Site // cell v = c} l.gadgets)
    (packets : Packet n d blocks × Vertex (n+1) → PacketRead)
    (reports : Cell → ReportCell l)

/-- The actual compact team-cell enumeration used by its native report writer. -/
noncomputable abbrev teamReports := List.ofFn fun j => reports (o.cells j).val

omit [DecidableEq Cell] [Fintype Cell] in
/-- Every checked physical count row has the same arithmetic content as the
relative digit words of the merged private checker. -/
theorem reportCountPairs (c : Cell)
    (fields : (cells c).directory.reportedCounts =
      countFields ((reports c).privateWires+(reports c).supplied) l.gadgets l.countWidth)
    (data : ∀ g j, (reports c).counts g j =
      (cells c).bank ((reports c).privateWires+(reports c).supplied+g.val*l.countWidth+j.val))
    (q : ReportCursor) :
    (reports c).countPairs = List.ofFn fun g => ((cells c).operand l.parameters g).pair := by
  apply congrArg List.ofFn
  funext g
  let f := (reports c).countFrame q
  exact (f.count_pair g ((reports c).counts g)).symm.trans
    ((countPair_siteSum (reports c) (cells c) fields data g q).trans ((cells c).operand_pair l.parameters g).symm)

omit [Fintype Cell] [DecidableEq Cell] in
/-- The true native chronological descriptor list can be used directly in
the allocated natural tally theorem. Its reported count fields are forced by the
passing private directory, its unary slots are identified once each in the physical
sidecars and its last words are the actual routed packet lookups. -/
theorem emittedPairs_perm (q : ReportCursor) (cube : Fin o.nVertex → Operand)
    (source : UseOccurrence (teamReports tags words label team a t o reports) ≃
      {i // routedPowerOwner tags words label team a i = t})
    (align : ∀ u, let i := (source u).val
      occurrencePair (teamReports tags words label team a t o reports) u =
        (i.2.1.val,if (uses i).bit then 2^i.2.2.val else 0))
    (fields : ∀ c, (cells c).directory.reportedCounts =
      countFields ((reports c).privateWires+(reports c).supplied) l.gadgets l.countWidth)
    (data : ∀ c g j, (reports c).counts g j =
      (cells c).bank ((reports c).privateWires+(reports c).supplied+g.val*l.countWidth+j.val))
    (lookup : ∀ j, (cube j).pair = (l.parameters+(pathPacketID pos a (o.vertices j).val).val,1)) :
    ((cellOperands (teamReports tags words label team a t o reports) q ++ List.ofFn cube).map Operand.pair).Perm
      ((operands tags pos words label team a t o uses cells packets).map Operand.pair) := by
  let cs := teamReports tags words label team a t o reports
  let val := fun i : {i // routedPowerOwner tags words label team a i = t} =>
    (i.val.2.1.val,if (uses i.val).bit then 2^i.val.2.2.val else 0)
  have hu := usePairs_perm cs source o.uses val align
  have hc : cs.flatMap ReportCell.countPairs =
      (List.ofFn fun j => List.ofFn fun g => ((cells (o.cells j).val).operand l.parameters g).pair).flatten := by
    rw [List.flatMap_def,List.map_ofFn]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext j
    exact reportCountPairs cells reports _ (fields _) (data _) q
  have hp : (List.ofFn cube).map Operand.pair =
      List.ofFn fun j => (l.parameters+(pathPacketID pos a (o.vertices j).val).val,1) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext lookup)
  rw [List.map_append,hp,operands]
  simp only [List.map_append,List.map_flatten,List.map_ofFn,Function.comp_def,unaryOperand_pair,packetOperand_pair]
  apply List.Perm.append_right
  apply (cellOperands_pairs_perm cs q).trans
  rw [hc]
  exact hu.append_right _

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFragmentLanes

/-! # Bit positions of live fragment rows in the final supplied bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.Directory Packing.CellAddresses
open scoped Classical

variable {R r w link V g entries desc : ℕ}

/-- Final cell and supplied-bank displacement of a lane of the original grouped word. -/
def laneAddress (lp : ℕ → ℕ × ℕ) (a : Σ _ : FreeBlock R V, Fin g) : ℕ × ℕ :=
  let place := lp (a.1.1.val*V+a.1.2.val)
  (place.1,place.2+a.2.val)

/-- Every bit in a positive live row is the placed lane of the original processor
and field that the row names. The field bit is exactly the source offset plus the
position within the emitted slice. -/
theorem live_row_lane (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (lp : ℕ → ℕ × ℕ) (t : Fin (R+1)) (p : Fin r) (f : Fin 2) (k : ℕ)
    (off : Fin ((freeDirectory R r w link V g entries desc).liveRow lp t p f k).width) :
    let row := (freeDirectory R r w link V g entries desc).liveRow lp t p f k
    ∃ j : Fin w, row.offset+off.val = j.val ∧
      (row.cell,row.slot+off.val) = laneAddress lp (freeLane hg room (fromField t p f j)) := by
  intro row
  let start := p.val*(2*w+R*link)+f.val*(w+R*link)
  let sl := slice start w g k
  let pos := sl.1+off.val
  let d := freeDirectory R r w link V g entries desc
  have hstart : p.val*d.stride + f.val*(d.literal+(d.teams-1)*d.link) = start := by
    simp [d,start,freeDirectory,Layout.stride]
  have hwidth : row.width = sl.2 := by
    change (slice _ w g k).2 = sl.2
    rw [hstart]
  have hl := (mem_slice_iff start w g k pos).mp
    ⟨Nat.le_add_right ..,Nat.add_lt_add_left (off.isLt.trans_eq hwidth) _⟩
  let j : Fin w := ⟨pos-start,by omega⟩
  have hj : freeFieldOrdinal p f j R link = pos := by
    change start+(pos-start) = pos
    exact Nat.add_sub_of_le hl.1
  have hdiv : pos/g = start/g+k :=
    (Nat.div_eq_iff hg).mpr ⟨hl.2.2.1,by have := hl.2.2.2; omega⟩
  have ha := freeLane_field hg room t p f j
  let a := freeLane hg room (fromField t p f j)
  change a.1.1 = t ∧ a.1.2.val = freeFieldOrdinal p f j R link/g ∧
    a.2.val = freeFieldOrdinal p f j R link%g at ha
  rw [hj,hdiv] at ha
  have hmod := Nat.div_add_mod' pos g
  rw [hdiv] at hmod
  have hleft : start ≤ sl.1 := le_max_left ..
  have hblock : (start/g+k)*g ≤ sl.1 := le_max_right ..
  refine ⟨j,?_,?_⟩
  · change (slice _ w g k).1-_+off.val = pos-start
    rw [hstart]
    change sl.1-start+off.val = pos-start
    dsimp only [pos]
    omega
  · change ((lp (t.val*V+(_/g+k))).1,(lp (t.val*V+(_/g+k))).2 +
      ((slice _ w g k).1-(_/g+k)*g) + off.val) =
      ((lp (a.1.1.val*V+a.1.2.val)).1,(lp (a.1.1.val*V+a.1.2.val)).2+a.2.val)
    rw [hstart,ha.1,ha.2.1,ha.2.2]
    change (_, _ + (sl.1-(start/g+k)*g) + off.val) = (_, _ + pos%g)
    congr 1
    dsimp only [pos] at hmod ⊢
    omega

variable {D C m n : ℕ} (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)

/-- The whole grouped word fits before the end of the actual compact supplied bank. -/
theorem live_base_fits {lp : ℕ → ℕ × ℕ} (place : LivePlacement N cell edgeID portID lp)
    (supplied : ℕ → ℕ) (counts : ∀ c : Fin C, supplied c.val = suppliedSize N cell c) (a : FreeBlock R V) :
    let dest := lp (a.1.val*V+a.2.val)
    dest.2+g ≤ supplied dest.1 := by
  intro dest
  have h := place a
  let c := cell (N.attach a)
  change lp _ = (c.val,_) at h
  change (lp _).2+g ≤ supplied (lp _).1
  rw [h,counts]
  apply (CellSlabs.end_le_capacity (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (.inr ⟨a,rfl⟩)).trans_eq
  exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)

/-- Distinct original team/site/lane indices stay distinct in the compact
supplied bank, including co-located words from different teams. -/
theorem laneAddress_injective {lp : ℕ → ℕ × ℕ} (place : LivePlacement N cell edgeID portID lp) :
    Function.Injective (laneAddress (R := R) (V := V) (g := g) lp) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  change ((lp (a.1.val*V+a.2.val)).1,(lp (a.1.val*V+a.2.val)).2+i.val) =
    ((lp (b.1.val*V+b.2.val)).1,(lp (b.1.val*V+b.2.val)).2+j.val) at h
  have placed (p : FreeBlock R V) (c : Fin C) (hc : cell (N.attach p) = c) :
      lp (p.1.val*V+p.2.val) = (c.val,CellSlabs.start (suppliedRow N cell c edgeID portID)
        (suppliedWidth N cell c) (.inr ⟨p,hc⟩)) := by
    subst c
    exact place p
  have hh := congrArg Prod.fst h
  rw [place a,place b] at hh
  let c := cell (N.attach a)
  have hc : cell (N.attach b) = c := (Fin.ext hh).symm
  let x : Supplied N cell c := .inr ⟨a,rfl⟩
  let y : Supplied N cell c := .inr ⟨b,hc⟩
  rw [placed a c rfl,placed b c hc] at h
  have hoff := congrArg Prod.snd h
  let ord := CellSlabs.ordinal (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
  have eq : ord ⟨x,i⟩ = ord ⟨y,j⟩ := Fin.ext hoff
  have same := ord.injective eq
  have hw := congrArg Sigma.fst same
  have hab : a = b := congrArg Subtype.val (Sum.inr.inj hw)
  have hij := congrArg (fun z : Σ u, Fin (suppliedWidth N cell c u) => z.2.val) same
  subst b
  exact congrArg (Sigma.mk a) (Fin.ext hij)

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalHistoryRows

/-! # The route directory of the actual accepted outer history

The transcript checked by the public geometry circuit fixes the stored
terminal state. Its flattened network, sparse row embeddings and reduced
site origins are therefore read at those very wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicCapacity Shortening.PreparedBins
open BorderVNP.Epoch BorderVNP.Epoch.Round Packing VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {P : Type} [Fintype P] {bits : P → ℕ} {start T w : ℕ} {shape : ℕ → Shape} {budget : ℕ → ℕ}
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {iw : ℕ → ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start}

local notation "Bgood" => Boundary.Good (S:=S) (start:=start) (shape:=shape) (w:=w) (bits:=bits) budget
local notation "G" => Guess S start iw
variable (M : Machine deep (Boundary.Good (S:=S) (start:=start) (shape:=shape) (w:=w) (bits:=bits) budget) V iw) (leaf : Admissible (Boundary.Good (S:=S) (start:=start) (shape:=shape) (w:=w) (bits:=bits) budget) 0)
    {σ : Type} [Fintype σ] (bottom : Frame σ (Boundary.Pins S start shape w 0))
    (x : σ → Bool) (base : bottom.eval x = leaf.val.words)
local notation "leaves" => repeatLeaf (fan S) leaf T
local notation "tree" => repeatLeaf (fan S) bottom T

include base in
/-- The exact output and guard of the outer compiled circuit at an arbitrary
assigned profile. Its finite index is the true native dependent history. -/
theorem checked_words (g : Slot (fan S) G T → Bool) :
    (flag M.steps T le_rfl tree x g = true ↔ ∃ q, g = encode M.codec T le_rfl leaves q) ∧
    ∀ q, g = encode M.codec T le_rfl leaves q →
      output M.steps T le_rfl tree x g = (state (S:=M.system) T le_rfl leaves q).val.words := by
  have rep (n : ℕ) : LeafState (represents (good := Bgood)) x n (repeatLeaf (fan S) leaf n)
      (repeatLeaf (fan S) bottom n) := by
    induction n with
    | zero => exact base
    | succ n ih => exact fun _ => ih
  exact semantics M.codec (represents (good := Bgood)) M.steps M.correct T le_rfl leaves tree x (rep T) g

include base in
/-- Reading the flattened physical directory at the geometry-circuit output
for this native histogram, including true zero-width edges and empty rows. -/
theorem checked_routes (q : (M.system.histories T le_rfl leaves).Index) (g : Slot (fan S) G T → Bool)
    (selected : g = encode M.codec T le_rfl leaves q) :
    let s := (state (S:=M.system) T le_rfl leaves q).val
    flag M.steps T le_rfl tree x g = true ∧
      RouteRows.Ready (factorEnum D) (flattenPack T s.pack) s.route.flatten s.rows.flatten s.dummy
        (output M.steps T le_rfl tree x g) := by
  intro s
  have check := checked_words M leaf bottom x base g
  refine ⟨check.1.mpr ⟨q,selected⟩,?_⟩
  rw [check.2 q selected]
  exact (state (S:=M.system) T le_rfl leaves q).property.ready.flatten

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAFragmentControlRoom

/-! # Machine word bounds for the fragment writer's control table -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace RoutingISA.FragmentArena

/-- Each fragment control fits the machine word when the complete allocation
does. A positive cell count provides a reserved window of at least one stride. -/
theorem Layout.controls_fit (l : Layout) {w : ℕ} (old : ℕ → ℕ) (room : l.limit < 2^w)
    (cells : 0 < l.cells) (oldFit : ∀ j < 37, old j < 2^w) (j : ℕ) (hj : j < 37) :
    l.controls old j < 2^w := by
  have stride := Nat.le_mul_of_pos_left l.stride cells
  simp only [limit, counts, external, cursors, triples, pairs, quads] at room
  unfold controls
  split <;> first
    | exact oldFit j hj
    | omega
    | simp only [counts, external, cursors, triples, pairs, quads]
      omega

end RoutingISA.FragmentArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBundleHeaderFit

/-! # Word fit from the true capacity of each physical receive bank

Only descriptions placed in the same cell enter its stride bound. The fixed-stride
allocator supplies the remaining global address room.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open RoutingISA

variable (banks : CellBanks.Layout) (l : PrivatePlacement.Layout) {w : ℕ}
variable (bankFit : banks.Fits w) (before placed mid : ℕ → ℕ)

include bankFit

private theorem bank_end (c : Fin banks.cells) : banks.bank c.val+banks.stride < 2^w := by
  have step := Nat.mul_le_mul_right banks.stride (show c.val+1 ≤ banks.cells from c.isLt)
  rw [Nat.add_mul,one_mul] at step
  have hb := bankFit.bankRoom
  unfold CellBanks.Layout.bank
  omega

/-- The common configuration word fits whenever the reserved gap fits one stride. -/
theorem bankConfig_fits (gap : ℕ) (capacity : gap ≤ banks.stride) (c : Fin banks.cells) :
    banks.bank c.val+gap < 2^w :=
  (Nat.add_le_add_left capacity _).trans_lt (bank_end banks bankFit c)

/-- The absolute metadata slot in the actual post-allocation RAM is bounded by
the end of its owner's stride. This proves the per-header address premise of
`SectionSpec.of_cellBanks` from the native placement's own per-cell census. -/
theorem bankHeader_fits (layoutFit : l.Fits w before) (cells : l.cells = banks.cells)
    (run : l.Image before l.entries placed)
    (keep : ∀ i : Fin l.entries, mid (l.raw+2*i.val) = placed (l.raw+2*i.val) ∧
      mid (l.raw+2*i.val+1) = placed (l.raw+2*i.val+1))
    (apart : l.raw+2*l.entries ≤ banks.dest ∨ banks.dest+2*banks.cells ≤ l.raw)
    (capacity : ∀ c : Fin banks.cells, before (l.supplied+c.val)+l.gap+
      PrivatePlacement.prefixCounts (l.owner before) l.desc l.entries c.val ≤ banks.stride)
    (i : Fin l.entries) (copies base fine incoming cap : ℕ) :
    (rawHeader (banks.written mid banks.cells) l.raw banks.dest i.val copies base fine incoming cap).siteSlot <
      2^w := by
  have hi := i.isLt
  let c : Fin banks.cells := ⟨l.owner before i.val,cells ▸ layoutFit.owners i.val hi⟩
  have hc := capacity c
  have endRoom := bank_end banks bankFit c
  have hpre : PrivatePlacement.prefixCounts (l.owner before) l.desc i.val c.val ≤
      PrivatePlacement.prefixCounts (l.owner before) l.desc l.entries c.val :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hi.le)
  let mem := banks.written mid banks.cells
  have owner : mem (l.raw+2*i.val) = c.val :=
    (banks.written_outside mid banks.cells _ (by omega)).trans ((keep i).1.trans (run.owner_eq layoutFit hi))
  have slot : mem (l.raw+2*i.val+1) = before (l.supplied+c.val)+l.gap+
      PrivatePlacement.prefixCounts (l.owner before) l.desc i.val c.val :=
    (banks.written_outside mid banks.cells _ (by omega)).trans ((keep i).2.trans (run.slots i.val hi))
  change mem (banks.dest+2*mem (l.raw+2*i.val)+1)+mem (l.raw+2*i.val+1) < _
  rw [owner,slot,show mem (banks.dest+2*c.val+1) = banks.bank c.val from (banks.written_at mid c.isLt).2]
  omega

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFragmentLiveOrder

/-! # Chronological order of positive public literal and pin pieces

The native directory numbers team, processor, field, and site step in
that order. Within one team every nonempty intersection ends before the
next one starts in the original processor bit string. In the final cell,
the same team's tile ordinals index the actual attached supplied ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.Directory
open scoped Classical

private theorem pair_lt {n a b a' b' : ℕ} (hb' : b' < n) (h : n*a+b < n*a'+b') :
    a < a' ∨ a = a' ∧ b < b' := by
  have ha : a ≤ a' := by
    by_contra! ha
    have hm := Nat.mul_le_mul_left n (show a'+1 ≤ a from ha)
    rw [Nat.mul_succ] at hm
    omega
  rcases lt_or_eq_of_le ha with hlt | rfl
  · exact .inl hlt
  · exact .inr ⟨rfl,by omega⟩

/-- The raw chronological index compares exactly the source team, processor,
field and intersection step. -/
theorem live_index_order (d : Layout) {a a' : Fin d.teams} {p p' : Fin d.processors}
    {f f' : Fin d.fields} {k k' : Fin (d.literal/d.block+2)}
    (h : d.liveIndex a p f k < d.liveIndex a' p' f' k') :
    a < a' ∨ a = a' ∧ (p < p' ∨ p = p' ∧ (f < f' ∨ f = f' ∧ k < k')) := by
  unfold Layout.liveIndex at h
  simp only [Nat.add_assoc] at h
  obtain h₁ | ⟨e₁,hk⟩ := pair_lt k'.isLt (Nat.lt_of_add_lt_add_left h)
  · obtain h₂ | ⟨e₂,hf⟩ := pair_lt f'.isLt h₁
    · obtain ha | ⟨ea,hp⟩ := pair_lt p'.isLt h₂
      · exact .inl ha
      · exact .inr ⟨Fin.ext ea,.inl hp⟩
    · have ep : a = a' ∧ p = p' := by
        have eqv : finProdFinEquiv (a,p) = finProdFinEquiv (a',p') := Fin.ext (by
          change p.val+d.processors*a.val = p'.val+d.processors*a'.val
          omega)
        exact Prod.mk.inj (finProdFinEquiv.injective eqv)
      exact .inr ⟨ep.1,.inr ⟨ep.2,.inl hf⟩⟩
  · have ee : finProdFinEquiv (finProdFinEquiv (a,p),f) = finProdFinEquiv (finProdFinEquiv (a',p'),f') := by
      apply Fin.ext
      change f.val+d.fields*(p.val+d.processors*a.val) = f'.val+d.fields*(p'.val+d.processors*a'.val)
      simpa only [Nat.add_comm] using e₁
    have eqv := Prod.mk.inj (finProdFinEquiv.injective ee)
    have ep := Prod.mk.inj (finProdFinEquiv.injective eqv.1)
    exact .inr ⟨ep.1,.inr ⟨ep.2,.inr ⟨eqv.2,hk⟩⟩⟩

/-- The true source bit interval starts at the physical processor's first or
second live field and is clipped by the corresponding tile boundaries. -/
def fieldStart (r w R link : ℕ) (p : Fin r) (f : Fin 2) := p.val*(2*w+R*link)+f.val*(w+R*link)

/-- A positive clipped slice lies in both the source field and the selected tile. -/
theorem slice_bounds {a w g k : ℕ} (pos : 0 < (slice a w g k).2) :
    a ≤ (slice a w g k).1 ∧ (slice a w g k).1+(slice a w g k).2 ≤ a+w ∧
    (a/g+k)*g ≤ (slice a w g k).1 ∧ (slice a w g k).1+(slice a w g k).2 ≤ (a/g+k+1)*g := by
  dsimp only [slice] at pos ⊢
  rw [Nat.succ_mul]
  omega

/-- Both live fields end by the boundary of their processor row. -/
theorem field_end {r w R link : ℕ} (p : Fin r) (f : Fin 2) :
    fieldStart r w R link p f + w ≤ (p.val+1)*(2*w+R*link) := by
  fin_cases f <;> simp [fieldStart,Nat.succ_mul] <;> omega

/-- The lengths of true LP intersections are nonoverlapping in processor-bit
order for each team, even across adjacent fields or partial tiles. -/
theorem live_slice_order {R r w link V g entries desc : ℕ}
    {a a' : Fin (R+1)} {p p' : Fin r} {f f' : Fin 2} {k k' : Fin (w/g+2)}
    (h : (freeDirectory R r w link V g entries desc).liveIndex a p f k <
      (freeDirectory R r w link V g entries desc).liveIndex a' p' f' k')
    (first : 0 < (slice (fieldStart r w R link p f) w g k).2)
    (second : 0 < (slice (fieldStart r w R link p' f') w g k').2) :
    let x := slice (fieldStart r w R link p f) w g k
    let y := slice (fieldStart r w R link p' f') w g k'
    a < a' ∨ a = a' ∧ x.1+x.2 ≤ y.1 := by
  obtain ha | ⟨ha,hp | ⟨hp,hf | ⟨hf,hk⟩⟩⟩ := live_index_order _ h
  · exact .inl ha
  · refine .inr ⟨ha,?_⟩
    have e := (slice_bounds first).2.1.trans (field_end p f)
    have gap := Nat.mul_le_mul_right (2*w+R*link) (show p.val+1 ≤ p'.val from hp)
    exact e.trans (gap.trans ((Nat.le_add_right ..).trans (slice_bounds second).1))
  · subst p'
    have h0 : f = 0 := Fin.ext (by have := f'.isLt; change f.val < f'.val at hf; omega)
    have h1 : f' = 1 := Fin.ext (by have := f'.isLt; change f.val < f'.val at hf; omega)
    subst f
    subst f'
    have gap : fieldStart r w R link p 0+w ≤ fieldStart r w R link p 1 := by simp [fieldStart]
    exact .inr ⟨ha,(slice_bounds first).2.1.trans (gap.trans (slice_bounds second).1)⟩
  · subst p'
    subst f'
    let start := fieldStart r w R link p f
    have gap : (start/g+k.val+1)*g ≤ (start/g+k'.val)*g := by
      apply Nat.mul_le_mul_right
      change k.val < k'.val at hk
      omega
    exact .inr ⟨ha,(slice_bounds first).2.2.2.trans (gap.trans (slice_bounds second).2.2.1)⟩

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end
