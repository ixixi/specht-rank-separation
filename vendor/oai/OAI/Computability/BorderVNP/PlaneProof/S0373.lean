module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0360
public import OAI.Computability.BorderVNP.PlaneProof.S0293
public import OAI.Computability.BorderVNP.PlaneProof.S0346
public import OAI.Computability.BorderVNP.PlaneProof.S0359
public import OAI.Computability.BorderVNP.PlaneProof.S0096
public import OAI.Computability.BorderVNP.PlaneProof.S0364
public import OAI.Computability.BorderVNP.PlaneProof.S0333
public import OAI.Computability.BorderVNP.PlaneProof.S0331
public import OAI.Computability.BorderVNP.PlaneProof.S0230

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryPrivatePlacement

/-! # The next native placement pass on each actual profile return

Use the physical return of the guarded history, its copied header and its 28 emitted
control words to run the private-placement instructions. The input consists of the real
cable triples, cell counts, private slots and live pairs from that return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA RoutingISA.Evaluator Crossing GeometryFrameEncoding
open Packing Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport

variable {K s m n C d k b W a o guesses time origin : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {S Z : Type*} [Fintype S] [Fintype Z]

set_option maxRecDepth 3500 in
/-- Every actual accepted history prefix runs the following native private-slot pass with
its certified linear charge. The indirect gap is read from the geometry output's eighth
control and the other dimensions from the actual retained public frame. -/
theorem profile_private_placement (D : Directory.Layout) (N : Network K P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : CellAddressCircuit.Fields s m n C d k b (S ⊕ Bool)) (source : VerifierNetwork.Frame Z S) (input : Z → Bool)
    (rep : CellAddressPhysical.Represents N cell aux siteID edgeID portID F ((withSewnFields source).eval input))
    (ids : ∀ c, (F.cells c).val = c.val) (wireFit : ∀ c,
      CellAddresses.guessedSize N cell c+CellAddresses.siteSize N cell c aux+CellAddresses.suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (width : b ≤ W) (original : Fin D.entries → N.Site) (live : Fin a → P)
    (controls : Fin 28 → Fin (2^b)) (rest : VerifierNetwork.Frame (S ⊕ Bool) (Outputs o b))
    (body : Code) (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (mem : Memory W) (ok : Prop)
    (prior : (Fin guesses → Bool) → Memory W → Prop) :
    let head := (pub 0).val
    let words := fun i => ParseBatchSort.value (fun j => (controlEmitter F hk (siteID ∘ original) (portID ∘ live)
      rest source controls).eval input (i,j))
    let resident := fun guess after => prior guess after ∧ Header head origin m C D.entries (readings after) ∧
      readings after (head+92) = controlsBase origin m C D.entries a ∧ DirectoryHeader D head after
    let gap := (controls 8).val
    let l := privateLayout head origin m C D.entries D.description gap
    ProfilePaths body guesses pub mac bank mem ok time origin words resident →
    head+92 < 2^W → controlsBase origin m C D.entries a+8 < 2^W →
    (∀ c, CellAddresses.suppliedSize N cell c+gap+D.entries*D.description < 2^W) →
    ∀ v : Returns body pub mac bank mem,
      BoundedRun pub mac PrivatePlacement.program v.val.2.1 v.val.2.2
        (PrivatePlacement.setup.slots+(D.entries*15+1)) (fun z => l.Image (readings v.val.2.2) D.entries z.mem) := by
  intro head words resident gap l paths frameRoom controlRoom bankRoom v
  obtain ⟨E,effects⟩ := paths.outputs (paths.passes.mp ⟨v⟩)
  obtain ⟨g,rfl⟩ := E.surjective v
  let h := E g
  obtain ⟨_,header,ptr,fields⟩ := paths.memory h g (effects g).1
  obtain ⟨img,_,controlWords⟩ := profile_controls F hk (siteID ∘ original) (portID ∘ live) rest source controls input
    origin h.val.2.2 width (effects g).2.2.2
  have address : (bases origin m C D.entries).livePairs < 2^W := by dsimp only [controlsBase] at controlRoom; omega
  have fits : readings h.val.2.2 (head+92)+8 < 2^W := ptr ▸ controlRoom
  have readGap : readings h.val.2.2 (readings h.val.2.2 (head+92)+8) = gap := ptr ▸ controlWords 8
  exact img.private_run N cell aux siteID edgeID portID F rep ids wireFit original live pub mac h.val.2.1 h.val.2.2
    origin D.description gap header fields.entries fields.description readGap frameRoom fits address bankRoom

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkFlat

/-! # Readback on the row-major input tuple of a compiled epoch

The entire shared inner gate tree sees the canonical histogram bit tuple.
Its private programs are precisely those in the actual flattened private
replay; the per-child width witnesses follow the same copy ordinals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Diagonal.ExternalSew Diagonal.CellEntries
open Epoch.Round VPVNP.VerifierNetwork
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0096 (leafFrames)
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 1500000

variable {D m k b : ℕ} [NeZero D] {K I P : Type} [Field K] [Fintype I] [Fintype P] {bits : P → ℕ}
variable {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ} {e : PaidIdentity K D m}
variable {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
variable (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)
variable {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
variable (codec : Codec F.system G) (step : Steps k b W G) (read : PrivateOutput view W)

omit [NeZero D] [Field K] in
private theorem flat_leaves {σ : Type} [Fintype σ] (x : σ → Bool) (n : ℕ)
    (flat : Fin (k^n) → A 0) (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (f : Fin (k^n) → Frame σ (W 0)) (hr : ∀ i, read 0 (flat i) (pr i) ((f i).eval x)) :
    PrivateLeaves read x n (leavesEquiv k _ n flat) (nestedPrivatePrograms (fun z => (view 0 z).pack) n flat pr)
      (leavesEquiv k _ n f) := by
  induction n with
  | zero =>
    dsimp only [PrivateLeaves,nestedPrivatePrograms]
    change read 0 (flat 0) _ ((f 0).eval x)
    refine (congrArg (fun s => read 0 (flat 0) s ((f 0).eval x)) ?_).mpr (hr 0)
    funext v
    rfl
  | succ n ih =>
    intro j
    let sub := fun i => flat (copyIndex k n (j,i))
    let prior := fun i => pr (copyIndex k n (j,i))
    let nested := nestedPrivatePrograms (fun z => (view 0 z).pack) (n+1) flat pr
    have eq : privateChild (leavesEquiv k _ (n+1) flat) nested j =
        nestedPrivatePrograms (fun z => (view 0 z).pack) n sub prior := subInitial_nested view n flat pr j
    change PrivateLeaves read x n (leavesEquiv k _ n sub) (privateChild (leavesEquiv k _ (n+1) flat) nested j) _
    rw [eq]
    exact ih sub prior (fun i => f (copyIndex k n (j,i))) (fun i => hr _)

/-- The flat physical gate list on the encoded local histograms has the
readback property of the exact recursively saved private programs. -/
theorem private_flat_output
    (next : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
      (pr : ∀ j, Site.Programs (view i.val (c j)).pack.layout) (y : Fin k → W i.val → Bool),
      (∀ j, read i.val (c j) (pr j) (y j)) →
      read (i.val+1) (F.advance i c q) (F.savePrivatePrograms store rows number i c q pr)
        (fun z => (step i.val i.isLt).eval (Sum.elim (fun t => y t.1 t.2) (codec.word i.val i.isLt c q)) (.inl z)))
    (flat : Fin (k^b) → A 0) (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (y : Fin (k^b) × W 0 → Bool) (leaf : ∀ i, read 0 (flat i) (pr i) (fun z => y (i,z))) (q : F.Hist flat) :
    let nested := nestedPrivatePrograms (fun z => (view 0 z).pack) b flat pr
    let root := F.replayPrivatePrograms store rows number b le_rfl (leavesEquiv k _ b flat) nested q
    read b ((flatChoice F.system flat).term q) root
      (fun z => (flatEpoch step).eval (Sum.elim y (flatWord codec flat q)) (.inl z)) := by
  intro nested root
  let leafF (i : Fin (k^b)) : Frame (Fin (k^b) × W 0) (W 0) := Frame.initial fun z => (i,z)
  have readF (i) : (leafF i).eval y = fun z => y (i,z) := funext (Frame.initial_eval _ _)
  have hl := flat_leaves read y b flat pr leafF (fun i => (readF i).symm ▸ leaf i)
  exact F.private_output store rows number codec step read y next b le_rfl (leavesEquiv k _ b flat)
    nested (leavesEquiv k _ b leafF) hl q

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalHistoryFields

/-! # Routing fields on the selected public profile of the enriched machine

The terminal geometry pass reads the verified history once. It appends the
finite cell-catalog lookup and the auxiliary-size pass on the same saved
word vector. Stable grouped exterior pointers are fixed by the original
bottom rows' rectangular offsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicCapacity Shortening.PreparedBins
open BorderVNP.Epoch BorderVNP.Epoch.Round Packing VPVNP.VerifierNetwork TerminalCells Packing.Inherited.WorkWords
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {tiles pw start T w C b : ℕ} {shape : ℕ → Shape} {budget : ℕ → ℕ}
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {iw : ℕ → ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start}

local notation "Bgood" => Boundary.Good (S:=S) (start:=start) (shape:=shape) (w:=w) (bits:=fun _ : Fin tiles => pw) budget
local notation "G" => Guess S start iw
local notation "W" => Boundary.Pins S start shape w T
variable (M : Machine deep (Boundary.Good (S:=S) (start:=start) (shape:=shape) (w:=w) (bits:=fun _ : Fin tiles => pw) budget) V iw) (leaf : Admissible (Boundary.Good (S:=S) (start:=start) (shape:=shape) (w:=w) (bits:=fun _ : Fin tiles => pw) budget) 0)
    {σ : Type} [Fintype σ] (bottom : Frame σ (Boundary.Pins S start shape w 0))
    (x : σ → Bool) (base : bottom.eval x = leaf.val.words)
local notation "leaves" => repeatLeaf (fan S) leaf T
local notation "tree" => repeatLeaf (fan S) bottom T
variable {τ : Type} [Fintype τ]
local notation "Γ" => τ ⊕ Boundary.Pins S start shape w T
local notation "routePins" => Frame.initial (Sum.inr : W → Γ)

include base in
/-- At every native accepted profile, this single fixed frame emits the true
pre-sewing physical fields on the history's own terminal layout. The two
side inputs describe the retained original names and the exact cumulative
staging widths in that same stored history. -/
theorem checked_fields (number : (Cube D → Deck (depth S start T+1)) ≃ Fin C)
    (vf : (shape T).sites ≤ 2^w) (cf : C ≤ 2^b) (width : pw < 2^w)
    (offset : Fin ((fan S)^T) → ℕ) (raw : τ → Bool) (aux : Frame Γ (Fin (shape T).sites × Fin w))
    (q : (M.system.histories T le_rfl leaves).Index) (g : Slot (fan S) G T → Bool)
    (selected : g = encode M.codec T le_rfl leaves q) :
    let s := (state (S:=M.system) T le_rfl leaves q).val
    let N := flattenPack T s.pack
    let y := Sum.elim raw (output M.steps T le_rfl tree x g)
    let F := TerminalCells.fields (Move:=allowedMoves (Cube D) S.budget) (q:=Fintype.card (Cube D))
      (d:=depth S start T) (E:=(shape T).edges) vf cf (groupRow (tiles:=tiles) offset) (fun _ => pw)
    let f := boundFrame (factorEnum D) number cf routePins aux
    (∀ z : Fin ((fan S)^T) × Fin tiles, offset z.1+z.2.val = (s.rows.site (N.layout.attach z)).val) →
    ∀ size : N.layout.Site → ℕ, Covers s.rows.site size aux y →
      flag M.steps T le_rfl tree x g = true ∧
      Packing.CellAddressPhysical.Represents N.layout (fun v => number (reduceMove (depth S start T) (s.route.origin v)))
        size s.rows.site s.rows.edge finProdFinEquiv.toEmbedding F (f.eval y) := by
  intro s N y F f host size covered
  have h := checked_routes M leaf bottom x base q g selected
  have eq : (routePins).eval y = output M.steps T le_rfl tree x g := by funext i; simp [y]
  refine ⟨h.1,route_represents (factorEnum D) number N s.route.flatten s.rows.flatten s.dummy
    finProdFinEquiv.toEmbedding vf cf (groupRow offset) (fun _ => pw)
    (fun z => (groupRow_pair offset z).trans (host z)) (fun _ => rfl) (fun _ => width) ?_
    routePins aux y (eq.symm ▸ h.2) size covered.live covered.hole⟩
  exact fun i hi => (hi ⟨finProdFinEquiv.symm i,finProdFinEquiv.apply_symm_apply i⟩).elim

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalChronologicalUseRead

/-! # Addressing a numbered power slot at its actual native report occurrence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open DiagonalTallyCellReports DiagonalTallyMaterialize
open scoped Classical

variable {l : ReportLayout}

/-- The physical cursor before this cell and bundle, including all preceding
count fields and listed copies. All four addresses are the ones used by the
native unary operand writer. -/
def occurrenceRead (reports : List (ReportCell l)) (start : ReportCursor) (u : UseOccurrence reports) : UseRead :=
  let cell := reports[u.1]
  let bundle := cell.bundles[u.2.1]
  let q := (reports.take u.1.val).foldl (fun q c => c.after q) start
  let earlier := cell.bundles.take u.2.1.val
  let atBundle := earlier.foldl ReportCursor.afterBundle (q.afterCounts l)
  let atBit := cell.external+cell.supplied+l.gadgets*l.countWidth+(earlier.map ReportBundle.useCount).sum
  let param := atBundle.packed+3*(u.2.2.val/bundle.header.copies)+1
  ⟨param,param+1,atBundle.refs+u.2.2.val,atBit+u.2.2.val,bundle.uses u.2.2⟩

/-- A zero increment at a real report position is equivalent to a false use
bit, since every binary place has positive weight. -/
theorem occurrenceRead_bit {reports : List (ReportCell l)} (start : ReportCursor) (u : UseOccurrence reports)
    (param place : ℕ) (active : Bool)
    (pair : occurrencePair reports u = (param,if active then 2^place else 0)) :
    (occurrenceRead reports start u).bit = active := by
  have value := congrArg Prod.snd pair
  let b := reports[u.1].bundles[u.2.1]
  change (if b.uses u.2.2 then 2^(b.source u.2.2).place else 0) =
    (if active then 2^place else 0) at value
  change b.uses u.2.2=active
  cases h : b.uses u.2.2 <;> cases active <;> simp_all
  exact (Nat.ne_of_lt (Nat.two_pow_pos place)) value

variable {Team Slot : Type*} (owner : Slot → Team) (reports : Team → List (ReportCell l))
    (cursor : Team → ReportCursor) (source : ∀ t,UseOccurrence (reports t) ≃ {i : Slot // owner i=t})

/-- Decode each slot in the report list of the processor that currently owns
its physical site. This retains the actual bit pointer even when that bit is zero. -/
noncomputable def ownedOccurrenceRead (i : Slot) : UseRead :=
  occurrenceRead (reports (owner i)) (cursor (owner i)) ((source (owner i)).symm ⟨i,rfl⟩)

/-- Agreement at each emitted position supplies the native use bit for every
mathematical slot, through the inverse of its actual owning report directory. -/
theorem ownedOccurrenceRead_bit (param place : Slot → ℕ) (active : Slot → Bool)
    (aligned : ∀ t u, let i := (source t u).val
      occurrencePair (reports t) u = (param i,if active i then 2^(place i) else 0))
    (i : Slot) : (ownedOccurrenceRead owner reports cursor source i).bit = active i := by
  let u := (source (owner i)).symm ⟨i,rfl⟩
  have pair := aligned (owner i) u
  dsimp only at pair
  rw [show (source (owner i) u).val=i by exact congrArg Subtype.val ((source (owner i)).apply_symm_apply _)] at pair
  exact occurrenceRead_bit _ u _ _ _ pair

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSparseArgumentControls

/-! # The sparse external-argument directory in the geometry output

The 28 existing control words are followed by nine physical controls for grouping
the live external fragments and preparing the compact cell arguments. The remaining
packet words begin at offset 37. All constant controls share the same two Boolean wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA GeometryFrameEncoding DiagonalResidueRAM ParseBatchSort
open Packing Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport

variable {S Z : Type*} [Fintype S] [Fintype Z]
variable {s m n C d k w W J A o : ℕ}

/-- Read the original controls and the nine sparse-argument words from the same
successful native geometry return. No fresh runtime initialization of the extensions
is required. -/
theorem sparse_argument_controls (F : CellAddressCircuit.Fields s m n C d k w (S ⊕ Bool)) (hk : k ≤ w)
    (old : Fin J → Fin s) (ports : Fin A → Fin n) (rest : Frame (S ⊕ Bool) (Outputs o w))
    (source : Frame Z S) (controls : Fin 28 → Fin (2^w)) (extra : Fin 9 → Fin (2^w)) (input : Z → Bool)
    (origin : ℕ) (mem : Memory W) (width : w ≤ W) :
    let emit := controlEmitter F hk old ports (withControls extra rest) source controls
    (∀ i, readings mem (origin+i.val) = value (fun j => emit.eval input (i,j))) →
      (∀ i : Fin 28, readings mem (controlsBase origin m C J A+i.val) = (controls i).val) ∧
      (∀ i : Fin 9, readings mem (controlsBase origin m C J A+28+i.val) = (extra i).val) ∧
      ∀ i : Fin o, readings mem (controlsBase origin m C J A+37+i.val) =
        value (fun j => rest.eval ((withSewnFields source).eval input) (.inl (i,j))) := by
  intro emit out
  obtain ⟨_,raw,base⟩ := profile_controls F hk old ports (withControls extra rest) source controls input origin mem width out
  refine ⟨base,?_,?_⟩
  · intro i
    have part := raw (Fin.natAdd (C+(J+C)) (Fin.natAdd 28 (i.castAdd o)))
    simp only [withPrivateViews,GeometryOutput.prepend_rest,withControls_rest,withControls_first,
      Fin.val_natAdd,Fin.val_castAdd,control_value] at part
    have addr : controlsBase origin m C J A+28+i.val =
        origin+m*3+count m C J A+(C+(J+C)+(28+i.val)) := by dsimp [controlsBase,bases,count]; omega
    rw [addr]
    exact (congrArg Fin.val part).trans (word_val _ _ ((extra i).isLt.trans_le
      (Nat.pow_le_pow_right (by decide : 0<2) width)))
  · intro i
    have part := raw (Fin.natAdd (C+(J+C)) (Fin.natAdd 28 (Fin.natAdd 9 i)))
    simp only [withPrivateViews,GeometryOutput.prepend_rest,withControls_rest,Fin.val_natAdd] at part
    have addr : controlsBase origin m C J A+37+i.val =
        origin+m*3+count m C J A+(C+(J+C)+(28+(9+i.val))) := by dsimp [controlsBase,bases,count]; omega
    rw [addr]
    exact (congrArg Fin.val part).trans (word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide) width)))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFragmentPlacedOrder

/-! # Live-fragment order after placement at the actual final cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.Directory
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0029 (end_le_start)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0062 (quotient)

variable {D C m R r w link V g entries desc : ℕ}
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m)
    (lp : ℕ → ℕ × ℕ) (placement : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)

local notation "dir" => freeDirectory R r w link V g entries desc
local notation "ord" => finProdFinEquiv.toEmbedding

/-- The dense base of an actual free word when viewed inside its receiving cell. -/
noncomputable def portStart (c : Fin C) (a : FreeBlock R V) (atCell : cell (N.attach a) = c) :=
  CellSlabs.start (suppliedRow N cell c edgeID ord) (suppliedWidth N cell c) (.inr ⟨a,atCell⟩)

include placement in
theorem placed_at (c : Fin C) (a : FreeBlock R V) (atCell : cell (N.attach a) = c) :
    lp (a.1.val*V+a.2.val) = (c.val,portStart N cell edgeID c a atCell) := by
  subst c
  exact placement a

/-- Two distinct surviving free words in the same cell have disjoint
ordered intervals in the actual external slab. -/
theorem port_before {c : Fin C} {a b : FreeBlock R V} (ha : cell (N.attach a) = c)
    (hb : cell (N.attach b) = c) (order : (finProdFinEquiv a).val < (finProdFinEquiv b).val) :
    portStart N cell edgeID c a ha+g ≤ portStart N cell edgeID c b hb := by
  let left : Supplied N cell c := .inr ⟨a,ha⟩
  let right : Supplied N cell c := .inr ⟨b,hb⟩
  have ids : suppliedRow N cell c edgeID ord left < suppliedRow N cell c edgeID ord right := by
    change (m+m)+(finProdFinEquiv a).val < (m+m)+(finProdFinEquiv b).val
    omega
  exact end_le_start (suppliedRow N cell c edgeID ord) (suppliedWidth N cell c) ids

include placement in
/-- Relate the actual directory record to the original team's physical tile,
including both the clipped extent and the dense supplied start in its final cell. -/
theorem located_live (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (supplied base : ℕ → ℕ) (u : Fin (R+1)) (p : Fin r) (f : Fin 2) (k : Fin (w/g+2))
    {q : Quad} (h : live supplied base ((dir).liveRow lp u p f k) = some q) :
    let a := fieldStart r w R link p f
    let sl := slice a w g k
    ∃ site : Fin V, site.val = sl.1/g ∧ q.cell = (cell (N.attach (u,site))).val ∧
      q.start = portStart N cell edgeID _ (u,site) rfl + sl.1%g ∧ q.width = sl.2 ∧
      0 < sl.2 ∧ sl.1%g+sl.2 ≤ g := by
  let a := fieldStart r w R link p f
  let sl := slice a w g k
  let j := a/g+k.val
  have code : (dir).liveRow lp u p f k =
      ⟨u,p,f,sl.1-a,(lp (u.val*V+j)).1,(lp (u.val*V+j)).2+(sl.1-j*g),sl.2⟩ := by
    simp [Layout.liveRow,Layout.stride,freeDirectory,fieldStart,sl,j,a]
  rw [code] at h
  unfold live at h
  split at h
  next yes =>
    have pos : 0 < sl.2 := yes.2
    have hh := slice_bounds (a := a) (k := k.val) pos
    have left : j*g ≤ sl.1 := hh.2.2.1
    have right : sl.1+sl.2 ≤ j*g+g := by simpa [j,Nat.succ_mul] using hh.2.2.2
    have block : sl.1/g = j := quotient hg left (by omega)
    have index : j < V := by
      have e := (slice_bounds (a := a) (k := k.val) pos).2.1.trans (field_end p f)
      have cap := (Nat.mul_le_mul_right (2*w+R*link) p.isLt).trans room
      have last : sl.1+sl.2 ≤ V*g := e.trans cap
      have : j*g < V*g := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    let site : Fin V := ⟨j,index⟩
    have address := placement (u,site)
    have x : sl.1-j*g = sl.1%g := by
      have hx := Nat.mod_add_div sl.1 g
      rw [block,Nat.mul_comm g j] at hx
      omega
    have spanRoom : sl.1%g+sl.2 ≤ g := by
      have hx := Nat.mod_add_div sl.1 g
      rw [block,Nat.mul_comm g j] at hx
      omega
    obtain rfl := Option.some.inj h
    exact ⟨site,block.symm,congrArg Prod.fst address,by rw [congrArg Prod.snd address,x]; rfl,
      rfl,pos,spanRoom⟩
  next no => simp at h

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end
