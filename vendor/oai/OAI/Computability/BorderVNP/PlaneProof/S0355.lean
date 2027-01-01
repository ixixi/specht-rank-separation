module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0345
public import OAI.Computability.BorderVNP.PlaneProof.S0346
public import OAI.Computability.BorderVNP.PlaneProof.S0336
public import OAI.Computability.BorderVNP.PlaneProof.S0226
public import OAI.Computability.BorderVNP.PlaneProof.S0282
public import OAI.Computability.BorderVNP.PlaneProof.S0090
public import OAI.Computability.BorderVNP.PlaneProof.S0202
public import OAI.Computability.BorderVNP.PlaneProof.S0203
public import OAI.Computability.BorderVNP.PlaneProof.S0304
public import OAI.Computability.BorderVNP.PlaneProof.S0316
public import OAI.Computability.BorderVNP.PlaneProof.S0344

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalStageBirthTags

/-! # Pointwise tags of the actual newly installed private programs at a dense stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseReplay

open Cover Crossing Shortening Adaptive CombiningStep StaticRows Packing Packing.Inherited PackedHistoryCircuit.Normalized
open Packing.InheritedProfile Packing.BankSite
open scoped Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

variable {D m k d next exp : ℕ} [NeZero D] {P I K B E : Type} [Fintype P] [Fintype I] [Fintype B]
    [Field K] [Field E] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    {Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    (s : Stage m B next child) (input : ∀ j, Tracked Team Param Gadget exp (child j).pack.layout)
    (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : (Fin k × P) ↪ Fin np)
    (seedName : ((I → Deck (next+1)) × B) → ℕ)

local notation3 "G₀" => (s.result e q).pack.layout
local notation3 "tags₀" => (stageOutput s input e y hy pos q).tags
local notation3 (prettyPrint := false) "programs₀" => s.privatePrograms e q old siteID edgeID portID seedName (num ∘ pos)

/-- All three kinds of fresh sites have their true sparse observation fiber on the
same sorted stage and histogram as the specialized tagged history. -/
theorem stage_birth_tagModel (a : (I → Deck (next+1)) × B) (v : TemplateSite e) :
    Site.Lineage.TagModel G₀ edgeID portID (.inr ⟨a,v⟩) (programs₀ (.inr ⟨a,v⟩))
      (fun _ => True) tags₀ num := by
  rcases v with ⟨⟩ | t | ⟨i,v⟩
  · intro z x
    let aux := workAt e s.input s.label s.perm s.orient (0,false) q
    let site := originSite e s.input s.label s.perm s.orient (0,false) q a siteID edgeID portID
    apply guard_tag_read G₀ (.inr ⟨a,.inl ()⟩) aux edgeID portID site rfl rfl
      (profile_noLoop e s.input s.label s.perm s.orient (0,false) q a (.inl ()))
      (s.result e q).pack.table (originWork e s.input s.label s.perm s.orient (0,false) q a siteID edgeID portID)
      (origin_observe e s.input s.label s.perm s.orient (0,false) q a siteID edgeID portID) z x _ num
    exact guard_agrees _
  · intro z x
    let aux := workAt e s.input s.label s.perm s.orient (0,false) q
    let site := terminalSite e s.input s.label s.perm s.orient (0,false) q a siteID edgeID portID seedName t
    apply guard_tag_read G₀ (.inr ⟨a,.inr (.inl t)⟩) aux edgeID portID site rfl rfl
      (profile_noLoop e s.input s.label s.perm s.orient (0,false) q a (.inr t))
      (s.result e q).pack.table (terminalWork e s.input s.label s.perm s.orient (0,false) q a siteID edgeID portID seedName t)
      (fun ext bank => terminal_observe e s.input s.label s.perm s.orient (0,false) q a siteID edgeID portID ext bank seedName t)
      z x _ num
    exact guard_agrees _
  · intro z x
    let src : Pack D (Fin k × P) (fun p => bits p.2) (Entry Param Gadget) :=
      ⟨s.input.layout,(ordered s input).tags⟩
    exact PaidSite.tag_read e src s.input.table s.label s.perm s.orient (0,false) q pos num a i v edgeID portID z x

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTagReadRetained

/-! # Pointwise tagged birth reads through a true retained crossing site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals Diagonal.CellEntries MvPolynomial
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0277 (extendWires extendPorts)
open scoped Classical

variable {D m ne nf np : ℕ} [NeZero D] {K E : Type} [Field K] [Field E] {Param Gadget : Type}
    (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      eval₂Hom (Int.castRingHom E) y f = 0)
    {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (name : A → ℕ)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (v : p.layout.Site) (oldID : p.layout.Edge ↪ Fin ne)
    (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin nf) (ports : P ↪ Fin np)

local notation3 "net" => (output e p bin perm positive first q).layout
local notation3 "cuts" => Layer.orderedCuts p oldID ports v e bin perm name positive first q nextID

/-- The lineage physically retained by the interval allocator, with its
birth checker and the real stable order of clipped cable and port words. -/
noncomputable def orderedLayer (s : Lineage (Inherited.incoming p.layout v)) :
    Lineage (Inherited.incoming net (.inl v)) :=
  ⟨s.birth,s.program.retain (Inherited.incoming net (.inl v)) cuts,
    orderedRetention e p bin perm name positive first q v oldID nextID ports s.retention s.size,rfl⟩

set_option maxHeartbeats 1500000 in
/-- Retaining a site preserves the exact birth work and occurrence counts
on every locally supplied successor cable and port word. The reference-field
layout is used also when the newly inserted factors are specialized to a
different characteristic. -/
theorem TagModel.orderedLayer (s : Lineage (Inherited.incoming p.layout v))
    (compatible : (Fin s.birth.work → Bool) → Prop) (tags : p.layout.Tables (Entry Param Gadget))
    (pos : e.Entry → Gadget) (number : Gadget ↪ ℕ)
    (old : TagModel p.layout oldID ports v s compatible tags number) :
    TagModel net nextID ports (.inl v) (orderedLayer e p bin perm name positive first q v oldID nextID ports s)
      compatible (roundTags ⟨p.layout,tags⟩ bin perm (e.specialize y hy) pos positive first q).table number := by
  intro z x
  let v' : (net).Site := .inl v
  let wires := extendWires net v' z
  let exterior := extendPorts net v' x
  have hz : (fun u : Incident net v' => wires u.val) = z := by
    funext u j
    exact dite_eq_left u.property
  have hx : (fun u : Attached net v' => exterior u.val) = x := by
    funext u j
    exact dite_eq_left u.property
  let source := oldWireWords e p bin perm positive first q wires v
  let outside := oldPortWords p exterior v
  have inputs := layerRead_inputs e p bin perm positive first q v oldID nextID ports wires exterior
  have tag := old_tagged_read e p bin perm positive first q tags pos wires exterior v
  change (roundTags ⟨p.layout,tags⟩ bin perm (e.specialize y hy) pos positive first q).table v'
    (fun u => wires u.val) (fun u => exterior u.val) = tags v source outside at tag
  change inputWords net nextID ports v' (fun u => wires u.val) (fun u => exterior u.val) ∘
    layerRead e p bin perm positive first q v oldID nextID ports = inputWords p.layout oldID ports v source outside at inputs
  rw [hz,hx] at inputs
  have localTag := (congrArg₂ (fun (a : ∀ u : Incident net v', Fin ((net).width u.val) → Bool)
    (b : ∀ u : Attached net v', Fin (bits u.val) → Bool) =>
      (roundTags ⟨p.layout,tags⟩ bin perm (e.specialize y hy) pos positive first q).table v' a b) hz hx).symm.trans tag
  have full := congrArg (fun word => s.retention.readInput (word ∘ Fin.cast s.size)) inputs
  exact (congrArg₂ (fun w t => Nonempty (TagRead s.birth w compatible t number)) full localTag).mpr (old source outside)

end Packing.Inherited.Site.Lineage

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFreeCell

/-! # Cell-local argument addresses for the delivered grouped free bank

The sparse geometry emitter gives each real grouped port its current
cell and supplied offset. The subsequent private placement pass keeps
these live rows. Therefore the fine box's ordinary cell-macro port
lookup reads precisely that receiver address for every private choice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Packing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical
open Packing.RoutingOutputs RoutingISA RoutingISA.Transmission
open VPVNP.BurstRAM
open scoped Classical

variable {D R V g C m n : ℕ} (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)

/-- Actual live argument offsets in the compact per-cell supplied block. -/
def LivePlacement (lp : ℕ → ℕ × ℕ) : Prop := ∀ a : FreeBlock R V,
  let c := cell (N.attach a)
  lp (a.1.val*V+a.2.val) = (c.val,CellSlabs.start (suppliedRow N cell c edgeID portID)
    (suppliedWidth N cell c) (.inr ⟨a,rfl⟩))

variable {s d k w J : ℕ} (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    {σ : Type} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}

/-- The emitted live offsets and their physical owners still agree with the
same sewn network after the genuine private-placement pass. -/
theorem live_placement_of_image (net : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (old : Fin J → N.Site) (head origin desc gap : ℕ) (before after : ℕ → ℕ)
    (image : Image F (siteID ∘ old) (portID ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout head origin m C J desc gap).Image before J after) :
    LivePlacement N cell edgeID portID (Directory.ISA.placement after (bases origin m C J).livePairs) := by
  let base := (bases origin m C J).livePairs
  let l := privateLayout head origin m C J desc gap
  have keep (addr : ℕ) (ha : base ≤ addr) : after addr = before addr := by
    apply run.outside
    · intro j hj
      dsimp only [base,bases] at ha
      dsimp only [privateLayout,bases]
      omega
    · right
      dsimp only [base,bases] at ha
      dsimp only [PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied,privateLayout,bases]
      omega
  intro a
  let z := a.1.val*V+a.2.val
  have hpos : (finProdFinEquiv a).val = z := by
    dsimp [z,finProdFinEquiv]
    ac_rfl
  have h := (image.placed N cell aux siteID edgeID portID F net code fit old finProdFinEquiv.symm origin before).2.2.2
    (finProdFinEquiv a)
  let result (p : FreeBlock R V) := ((cell (N.attach p)).val,CellSlabs.start
    (suppliedRow N cell (cell (N.attach p)) edgeID portID) (suppliedWidth N cell (cell (N.attach p)))
    (.inr ⟨p,rfl⟩))
  change Directory.ISA.placement before base (finProdFinEquiv a).val =
    result (finProdFinEquiv.symm (finProdFinEquiv a)) at h
  rw [Equiv.symm_apply_apply,hpos] at h
  refine Eq.trans ?_ h
  apply Prod.ext
  · exact keep _ (Nat.le_add_right ..)
  · exact keep _ (by change base ≤ base+z*2+1; omega)

variable {W : ℕ} (H : Fin (R+1) → TeamHistory W) (owner : ℕ → Fin (R+1)) (origin stride : ℕ)

/-- Full supplied vector at the physical RAM base of one receiving cell. -/
def nativeSupplied (c : Fin C) : Fin (suppliedSize N cell c) → Bool :=
  fun j => decide (((H (owner c.val)).history.val.2.2 (origin+c.val*stride+j.val)).val = 1)

private theorem port_start {P U : Type} [Fintype P] {sizes : P → ℕ} (N : Network D P sizes)
    (cell : N.Site → U) (c : U) (ei : N.Edge ↪ Fin m) (pi : P ↪ Fin n)
    (v : {v : N.Site // cell v = c}) (p : {p : P // N.attach p = v.val}) (j : Fin (sizes p.val))
    (f : Fintype (Supplied N cell c)) :
    (port N cell c ei pi v p j).val = @CellSlabs.start _ f (suppliedRow N cell c ei pi)
      (suppliedWidth N cell c) (.inr ⟨p.val,(congrArg cell p.property).trans v.property⟩)+j.val := by
  dsimp only [port,suppliedOrdinal,CellSlabs.ordinal,Equiv.ofBijective,Equiv.coe_fn_mk,CellSlabs.start]
  change _ + j.val = _ + j.val
  apply congrArg (· + j.val)
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro a _
  rfl

set_option maxHeartbeats 700000 in
/-- The cell's actual sparse argument lookup agrees with its grouped
receiver buffer for all internal choices, staged box values and lanes. -/
theorem cell_reads_received (lp : ℕ → ℕ × ℕ) (placement : LivePlacement N cell edgeID portID lp)
    (c : Fin C) (inside : Fin (guessedSize N cell c) → Bool) (stage : Fin (siteSize N cell c aux) → Bool)
    (v : {v : N.Site // cell v = c}) (p : {p : FreeBlock R V // N.attach p = v.val}) (j : Fin g) :
    CellSparse.lookup (bank N cell c aux inside stage (nativeSupplied N cell H owner origin stride c))
        (portBase N cell c edgeID portID aux v p+j.val) = receivedBank lp owner origin stride H p.val j := by
  have placed (a : FreeBlock R V) (c : Fin C) (hc : cell (N.attach a) = c) :
      lp (a.1.val*V+a.2.val) = (c.val,CellSlabs.start (suppliedRow N cell c edgeID portID)
        (suppliedWidth N cell c) (.inr ⟨a,hc⟩)) := by
    subst c
    exact placement a
  have hc := (congrArg cell p.property).trans v.property
  rw [port_at]
  unfold receivedBank receivedWord nativeSupplied
  rw [placed p.val c hc]
  have hv : (port N cell c edgeID portID v p j).val =
      CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (.inr ⟨p.val,hc⟩)+j.val := by
    exact port_start N cell c edgeID portID v p j _
  let observe (a : ℕ) := decide (((H (owner c.val)).history.val.2.2 a).val = 1)
  apply congrArg observe
  rw [hv]
  simp only [Nat.add_assoc]

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedNativeDemandIntervals

/-! # Physical directed interval reads on the same history-only packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Diagonal Diagonal.CellEntries BorderVNP.Cube Cube.Physical Cube.NativeIntervals
open scoped Classical

/-- Every sparse chooser return aligned to these cable addresses uses the
history's fixed increasing enumeration, even across empty address slots. -/
theorem cableOrder_eq_of_aligned {D C ne : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (ord : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)))
    (row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin ne) (aligned : ∀ e, row (ord e) = edge e.val) :
    ord = cableOrder N cell edge := by
  let occupied := Finset.univ.map ((Function.Embedding.subtype (fun e : N.Edge => cell (N.src e) ≠ cell (N.dst e))).trans edge)
  have size : occupied.card = Fintype.card (N.CrossingEdge cell) := by simp [occupied]
  have unique (o : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)))
      (s : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin ne) (agree : ∀ e, s (o e) = edge e.val) :
      s = occupied.orderEmbOfFin size := by
    apply Finset.orderEmbOfFin_unique' size
    intro i
    obtain ⟨e,rfl⟩ := o.surjective i
    rw [agree]
    exact Finset.mem_map.mpr ⟨e,Finset.mem_univ _,rfl⟩
  obtain ⟨r,stored⟩ := cableOrder_stored N cell edge
  have same : row = r := (unique ord row aligned).trans (unique _ r stored).symm
  subst r
  exact Equiv.ext fun e => row.injective ((aligned e).trans (stored e).symm)

variable {D C np r : ℕ} {P Team K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (l : NativeIntervals.Layout)
    (edge : N.Edge ↪ Fin l.count) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (bounds : dir.DestinationBounds)
    (cube : FixedCube K) (teams : Fin (r+1) ≃ Team) {d : ℕ} (hd : 0<d) {volume : ℝ} {cap : ℕ}

local notation "list" => rows N cell edge port dir old live gap
local notation "recv" => receiver N cell edge port dir old live gap bounds
local notation3 (prettyPrint := false) "cost" => fun i : Fin (list).length => (list)[i.val].width
variable (budget : PackedLabelBudget N cell (receiver N cell edge port dir old live gap bounds)
    (fun i : Fin (rows N cell edge port dir old live gap).length => (rows N cell edge port dir old live gap)[i.val].width)
    volume cap (d^(cube.pred+1)))
local notation3 (prettyPrint := false) "packet₀" => packet N cell edge port dir old live gap bounds cube teams hd budget

/-- Both physical end labels and the exact offset stored by the prefix scan
are the address of the very packet used in the signed expansion. -/
theorem packet_interval {before mem : ℕ → ℕ} (ord : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)))
    (row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin l.count) (aligned : ∀ e, row (ord e) = edge e.val)
    (code : Fin C ↪ ℕ) (enc : Label (cube.pred+1) d ↪ Fin l.alphabet)
    (physical : PhysicalRows N cell l before ord row code (meanPackedLabel N cell recv cost (List.finRange C) cube.pred d hd) enc)
    (image : l.Image before l.count mem) (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let s := (packet₀).slot ⟨e,j⟩
    l.key before (edge e.val) = pairCode enc s.1 ∧ s.2.val = mem (l.ordinals+(edge e.val).val)+j.val := by
  obtain rfl := (cableOrder_eq_of_aligned N cell edge ord row aligned).symm
  rw [←aligned e]
  exact PhysicalRows.meanPackedSlot recv cost (List.finRange C) (List.nodup_finRange _) (by ext; simp)
    hd cube.block_pos budget physical image e j

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedNativeDemandImage

/-! # The geometry invocation installs the fixed signed packet's balancing inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Shortening CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA VPVNP.BurstRAM
open BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

variable {D s n d k w : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}

/-- The actual placement and publication leave the chooser reading the
fixed history's exact incoming rows, physical cell numbers and sparse cable IDs. -/
theorem published_placement {W : ℕ} (l : LabelIndex.Layout) (N : Network D P bits)
    (cell : N.Site → Fin l.cells) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin l.cableCount) (portID : P ↪ Fin n)
    (F : Fields s l.cableCount n l.cells d k w σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (hk : k ≤ w) (wFit : w ≤ W) (cells : 0 < l.cells)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (width : ∀ p, bits (live p) = dir.block) (bounds : dir.DestinationBounds)
    (head gap : ℕ) (before : ℕ → ℕ) (mid : Memory W) :
    let q := privateLayout head l.cables l.cableCount l.cells dir.entries dir.description gap
    let list := rows N cell edgeID portID dir old live gap
    let recv := receiver N cell edgeID portID dir old live gap bounds
    let mem := readings (Directory.ISA.publish mid head l.deliveries list)
    Image F (siteID ∘ old) (portID ∘ live ∘ finProdFinEquiv.symm) x l.cables before →
    q.Image before dir.entries (readings mid) → q.Fits W before →
    list.length = l.deliveryCount → head+9 < l.cables → head+9 < l.deliveries →
    (l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*l.deliveryCount ≤ l.cables) →
    (∀ i : Fin list.length, ∀ b ∈ list[i.val].words, b < 2^W) →
    ∃ (ep : Endpoints l mem) (dataOrd : Fin list.length ≃ Fin l.deliveryCount),
      RowPlacement (networkRows N cell recv (fun i => list[i.val].width)) (fromTables l mem ep)
        (Equiv.refl _) ((CableTriples.wireOrd N cell edgeID).sumMap dataOrd.toEmbedding) := by
  intro q list recv mem img run room count first second clear rawFit
  let ptr := bases l.cables l.cableCount l.cells dir.entries
  let published := dir.directory (Directory.ISA.placement (readings mid) ptr.privatePairs)
    (Directory.ISA.placement (readings mid) ptr.livePairs)
  have eq : list = published := rows_eq_native N cell edgeID portID dir old live gap aux siteID F x head l.cables
    before (readings mid) net code fit bounds width img run room
  let wordsFit (rs : List Directory.Row) := ∀ i : Fin rs.length, ∀ b ∈ rs[i.val].words, b < 2^W
  let image (rs : List Directory.Row) := ∃ r : Fin rs.length → Fin l.cells, (∀ i, (r i).val = rs[i.val].cell) ∧
    ∃ (ep : Endpoints l (readings (Directory.ISA.publish mid head l.deliveries rs)))
      (dataOrd : Fin rs.length ≃ Fin l.deliveryCount), RowPlacement (networkRows N cell r (fun i => rs[i.val].width))
        (fromTables l _ ep) (Equiv.refl _) ((CableTriples.wireOrd N cell edgeID).sumMap dataOrd.toEmbedding)
  have result : image published := after_private_placement l N cell aux siteID edgeID portID F x net code fit hk wFit cells
    dir old live width bounds head gap before mid img run room ((congrArg List.length eq).symm.trans count)
    first second clear ((congrArg wordsFit eq).mp rawFit)
  obtain ⟨r,atRow,ep,ord,models⟩ := (congrArg image eq).mpr result
  have same : r = recv := funext fun i => Fin.ext ((atRow i).trans (receiver_val N cell edgeID portID dir old live gap bounds i).symm)
  exact ⟨ep,ord,same ▸ models⟩


section Chooser

open Diagonal Diagonal.CellEntries

variable {ne np r : ℕ} {K Team : Type} [Field K]
    (l : LabelIndex.Layout) (N : Network D P bits) (cell : N.Site → Fin l.cells)
    (edge : N.Edge ↪ Fin l.cableCount) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (bounds : dir.DestinationBounds) (cube : FixedCube K) (team : Fin (r+1) ≃ Team)
    {d : ℕ} (hd : 0 < d) {volume : ℝ} {cap : ℕ}
local notation "list" => rows N cell edge port dir old live gap
local notation3 (prettyPrint := false) "widths" => fun i : Fin (list).length => (list)[i.val].width
local notation "recv" => receiver N cell edge port dir old live gap bounds

/-- Any chooser pass on the true published row image writes exactly the label
of the fixed signed packet at each physical cell address. -/
theorem packet_label_stored (budget : PackedLabelBudget N cell recv widths volume cap (d^(cube.pred+1)))
    {before : ℕ → ℕ} (ep : Endpoints l before) {dataOrd : Fin (list).length ≃ Fin l.deliveryCount}
    (placed : RowPlacement (networkRows N cell recv widths) (fromTables l before ep) (Equiv.refl _)
      ((CableTriples.wireOrd N cell edge).sumMap dataOrd.toEmbedding))
    {w : ℕ} (mem : Memory w) (lab : ℕ)
    (written : ∀ c : Fin l.cells, (mem (lab+c.val)).val = (tableCodes l before ep (d^(cube.pred+1)-1) c).val)
    (c : Fin l.cells) :
    memoryLabel mem lab (Equiv.refl _) cube.pred d hd c =
      (packet N cell edge port dir old live gap bounds cube team hd budget).label c := by
  have read := decoded_tableCodes N cell recv widths l before ep (Equiv.refl _) placed cube.pred d hd c
  have code : Fin.ofNat (d^(cube.pred+1)-1+1) (mem (lab+c.val)).val =
      tableCodes l before ep (d^(cube.pred+1)-1) c := by
    apply Fin.ext
    rw [Fin.val_ofNat,written,Nat.mod_eq_of_lt (Fin.isLt _)]
  change decodeProduct cube.pred d hd _ = meanPackedLabel N cell recv widths (List.finRange l.cells) cube.pred d hd c
  rw [show Fin.ofNat (d^(cube.pred+1)-1+1) (mem (lab+((Equiv.refl (Fin l.cells)) c).val)).val =
    tableCodes l before ep (d^(cube.pred+1)-1) c from code]
  simpa using read

end Chooser
end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBundleHeaderCableTransport

/-! # Transport of the sorted report headers to the allocated cable rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open CellAddressCircuit VPVNP.VerifierNetwork

variable {σ : Type*} [Fintype σ] {s m m' n C d k w J : ℕ}
    {F : Fields s m n C d k w σ}

/-- Reindexing the sparse cable rows preserves the full frame of original
report headers, including every operand supplied to the stable sorter. -/
theorem geometryHeaders_castCables (he : m = m') (old : Fin J → Fin s) (desc : ℕ)
    (cfg : Frame σ (Config C w)) (shape : Fin J → Shape) :
    geometryHeaders (F.castRect rfl he) old desc cfg shape = geometryHeaders F old desc cfg shape := by
  subst m'
  rfl

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end
