module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0370
public import OAI.Computability.BorderVNP.PlaneProof.S0148
public import OAI.Computability.BorderVNP.PlaneProof.S0117
public import OAI.Computability.BorderVNP.PlaneProof.S0104
public import OAI.Computability.BorderVNP.PlaneProof.S0360
public import OAI.Computability.BorderVNP.PlaneProof.S0283
public import OAI.Computability.BorderVNP.PlaneProof.S0272
public import OAI.Computability.BorderVNP.PlaneProof.S0366
public import OAI.Computability.BorderVNP.PlaneProof.S0273
public import OAI.Computability.BorderVNP.PlaneProof.S0368
public import OAI.Computability.BorderVNP.PlaneProof.S0302
public import OAI.Computability.BorderVNP.PlaneProof.S0358
public import OAI.Computability.BorderVNP.PlaneProof.S0354
public import OAI.Computability.BorderVNP.PlaneProof.S0371
public import OAI.Computability.BorderVNP.PlaneProof.S0362
public import OAI.Computability.BorderVNP.PlaneProof.S0332
public import OAI.Computability.BorderVNP.PlaneProof.S0367
public import OAI.Computability.BorderVNP.PlaneProof.S0352

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubePost

/-! # The cube evaluator on the actual memory left by the cell routines

The cell argument writer, signed validators, and finite scalar packer preserve
the allocated input regions of the cube lookup. In particular, the bounds for
dynamic recipe addresses and resolved input references hold in the final
memory, where the next native instructions execute.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TypedTaskBuilder BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit

variable {F : Type*} [Fintype F] {n b h K s w N : ℕ}
variable {pub : Arg → Word w} {mem : Memory w}
variable (X : Cells.Inputs F) {codec : Cells.Codec} (hc : Cells.Prepared X pub mem N codec)

namespace CubePacket

variable (P : Inputs n b h K s F)

include hc in
/-- Transport the protected live frame, triple stream and owned packet banks once
the scalar/recipe deck has been located in the actual post-cell memory. -/
private theorem post_of_tables (original : Prepared P pub mem)
    (tripleRange : X.layout.SourceRange P.frame.triples (3*P.frame.count))
    (bankRange : ∀ i, X.layout.SourceRange (P.visits i).base (bankWidth n b h K s))
    (recipes : P.frame.recipeAt (readings (X.post mem)) n b h K s)
    (zero : ((X.post mem) P.frame.zeroAddr).val=0) (one : ((X.post mem) P.frame.oneAddr).val=1)
    (deck : ∀ k < 2^argumentWidth n b h K s, ((X.post mem) (P.table+k)).val =
      idTable (selectorOrder n K h) (vertexOrder _) (fun e => CubeWord.encode (P.entry e)) k) :
    Prepared P pub (X.post mem) := by
  apply transfer_of_tables P original _ (fun j hj => Cells.post_source X hc tripleRange hj)
    (fun i j hj => Cells.post_source X hc (bankRange i) hj) recipes zero one deck
  intro j hj
  apply Cells.post_frame X hc
  simp [frameWords] at hj
  omega

/-- A scalar deck may use separate allocated intervals for its two literals,
fixed recipe table and finite-field value table. -/
structure Sources (l : Layout) : Prop where
  /-- Memory word containing literal zero. -/
  zero : l.SourceRange P.frame.zeroAddr 1
  /-- Memory word containing literal one. -/
  one : l.SourceRange P.frame.oneAddr 1
  /-- Row-major fixed address recipes. -/
  recipes : l.SourceRange P.frame.recipes (CubeConstants.recipes n b h K s).length
  /-- Scalar table indexed by the generated bits. -/
  values : l.SourceRange P.table (2^argumentWidth n b h K s)
  /-- The runtime triples of all owned vertices. -/
  triples : l.SourceRange P.frame.triples (3*P.frame.count)
  /-- Physical selector, demand and incident supply words for each owned visit. -/
  banks : ∀ i, l.SourceRange (P.visits i).base (bankWidth n b h K s)

include hc in
/-- The original cube inputs survive the entire cell stage on their allocated
intervals, including every computed address read by the native lookup. -/
theorem Prepared.post (original : Prepared P pub mem) (sources : Sources P X.layout) :
    Prepared P pub (X.post mem) := by
  apply original.transfer P
  intro a h
  cases h with
  | frame j needed =>
    apply Cells.post_frame X hc
    simp [frameWords] at needed
    omega
  | zero => exact Cells.post_source X hc sources.zero (i:=0) (by decide)
  | one => exact Cells.post_source X hc sources.one (i:=0) (by decide)
  | recipe j bound => exact Cells.post_source X hc sources.recipes bound
  | value j bound => exact Cells.post_source X hc sources.values bound
  | triple j bound => exact Cells.post_source X hc sources.triples bound
  | bank i j bound => exact Cells.post_source X hc (sources.banks i) bound

end CubePacket

namespace CubeDeck

variable (table : TableEntry n b h K s → F) (f : Frame) (fresh : ℕ)
variable (visits : Fin f.count → Visit n b h K s) (dst demand : ℕ)

local notation "packet" => inputs table f fresh visits dst demand
local notation "stop" => CubeConstants.arenaEnd fresh (entry table)

include hc in
/-- For the assembled native initializer there is just one common protected deck.
The runtime triples and the routed packet bits each remain in their original
source regions when the succeeding evaluator reads them. -/
theorem prepared_post (original : CubePacket.Prepared packet pub mem)
    (deckRange : X.layout.SourceRange fresh (stop-fresh))
    (tripleRange : X.layout.SourceRange f.triples (3*f.count))
    (bankRange : ∀ i, X.layout.SourceRange (visits i).base (bankWidth n b h K s)) :
    CubePacket.Prepared packet pub (X.post mem) := by
  have deck : At table f fresh (readings mem) := ⟨original.recipe,original.deck,original.zero,original.one⟩
  have retained := At.preserve table f fresh deck f (mem':=readings (X.post mem)) (fun a lo hi => by
    have eq : fresh+(a-fresh)=a := by omega
    have word := Cells.post_source X hc deckRange (i:=a-fresh) (by omega)
    rw [eq] at word
    exact congrArg Fin.val word)
  exact CubePacket.post_of_tables X hc packet original tripleRange bankRange retained.recipe retained.zero retained.one retained.words

end CubeDeck
end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyCallReadback

/-! # Post-private-call readback of the cube and sparse tally words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem row_memory {s m es t mt} (run : Runs pub mac body s m es t mt) : mt=m := by
  obtain ⟨u,mu,_,_,_,owner,rest⟩ := Runs.seq_iff.mp run
  obtain ⟨v,mv,_,_,_,test,advance⟩ := Runs.seq_iff.mp rest
  have beginning := owner.memory_eq_of_storeFree (by decide)
  have end_ := advance.memory_eq_of_storeFree (by decide)
  obtain ⟨_,_,branch⟩ := eq_split test
  by_cases own : u 3=u 8
  · rw [ite_eq_left own] at branch
    obtain ⟨_,_,_,_,_,args,privateCall⟩ := Runs.seq_iff.mp branch
    exact end_.trans ((private_iff.mp privateCall).2.2.1.trans ((args.memory_eq_of_storeFree (by decide)).trans beginning))
  · rw [ite_eq_right own] at branch
    exact end_.trans ((branch.memory_eq_of_storeFree (by decide)).trans beginning)

/-- The private routine reads its burst interval. No successful cell dispatch path
writes the shared memory, including when a machine-word cursor happens to wrap. -/
theorem memory_after_owned_calls {s m es t mt} (run : Runs pub mac callOwnedCells s m es t mt) : mt=m := by
  obtain ⟨_,mu,_,_,_,prepare,loop⟩ := Runs.seq_iff.mp run
  have start : mu=m := prepare.memory_eq_of_storeFree (by decide)
  exact (loop.while_invariant 6 5 body (fun _ mm => mm=m)
    (fun held _ row => (row_memory row).trans held) rfl start).1

end RoutingISA.CellDispatch

namespace FiniteEvaluator.CubePacket

open VPVNP.BurstRAM RoutingISA

variable {n b h K s w : ℕ} {F : Type*} {P : Inputs n b h K s F}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank t : Bank w} {mem mt : Memory w} {es : List (TeamRAM.Event w)}

/-- The prepared real lookup frame, deck, owned vertex triples and local packet
banks survive all possible private choices and signs of the owned cell calls. -/
theorem Prepared.after_owned_calls [Fintype F] (prepared : Prepared P pub mem)
    (calls : Runs pub mac callOwnedCells bank mem es t mt) : Prepared P pub mt :=
  (CellDispatch.memory_after_owned_calls calls) ▸ prepared

/-- Each read word after the calls retains the value proved by the actual pre-call
prefix, independently of which cell paths returned. -/
theorem readAt_after_owned_calls {orig : Memory w} (reads : ∀ a,ReadAt P pub a → mem a=orig a)
    (calls : Runs pub mac callOwnedCells bank mem es t mt) : ∀ a,ReadAt P pub a → mt a=orig a :=
  (CellDispatch.memory_after_owned_calls calls) ▸ reads

end FiniteEvaluator.CubePacket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRetainedControlReturn

/-! # Physical length-only controls of the retained packet emitter

The actual geometry decoder returns all control words at their numbered
positions before the packet. Changing the values of these controls leaves
the size of the serialized gate table fixed even when an additional public
history is required for the private packet.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM RoutingISA GeometryFrameEncoding DiagonalResidueRAM
open Packing Packing.CellAddressCircuit Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport
open BinPackingGames.Foundations.Complexity.CookLevin
openGroupedPrivate OAI.Computability.VPVNP.VerifierMachineSplice (spliceCore)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0351 (compile_gates subst_gates prepend_gates)

variable {X Y V Z H : Type*} [Fintype X] [Fintype Y] [Fintype V] [Fintype Z] [Fintype H]
variable {s m n C d k w J P o W active reserve v : ℕ}
variable (B : Fields s m n C d k w (Z ⊕ Bool)) (hk : k≤w) (old : Fin J → Fin s) (ports : Fin P → Fin n)
    (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w)) (src : Frame ((X ⊕ Fin reserve) ⊕ V) Z)
    (keep : Frame ((X ⊕ Fin reserve) ⊕ V) H)
    (hist : Frame (X ⊕ Y) (V ⊕ Unit)) (ord : Y ≃ Fin active) (fit : active≤reserve) (x : X → Bool)

local notation3 "emit" ctrl => emitter B hk old ports (privateControls B old ctrl packet) (withSewnFields src) keep

/-- Arbitrary shared terminal staging can forward the two constant wires.
The stored word uses those actual wire values at the caller's branch. -/
theorem controls_return_of_pins (sewn : Frame ((X ⊕ Fin reserve) ⊕ V) (Z ⊕ Bool))
    (controls : Fin v → Fin (2^w)) (word : Fin reserve → Bool) (hw : w≤W)
    (constants : ∀ b, sewn.eval (branch hist ord fit x word) (.inr b) = b)
    {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {start after : Bank W} {mem result : Memory W}
    {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
    (run : GeometryReturn pub mac start mem fresh dest clock (emittedWords hist ord fit
      (emitter B hk old ports (privateControls B old controls packet) sewn keep) x word) es after result) :
    ∀ i : Fin v, readings result (controlsBase dest m C J P+i.val) = (controls i).val := by
  let y := branch hist ord fit x word
  obtain ⟨_,raw⟩ := routing_return B hk old ports (privateControls B old controls packet) sewn keep
    hist ord fit x word hw run
  intro i
  have atWord := raw (Fin.natAdd (C+(J+C)) (i.castAdd o))
  simp only [privateControls,GeometryOutput.prepend_rest,joinedControls_first,controlWords,Frame.initial_eval,
    constants,Fin.val_natAdd,Fin.val_castAdd,ParseBatchCounts.value_encode] at atWord
  have addr : controlsBase dest m C J P+i.val = dest+m*3+RoutingOutputs.count m C J P+(C+(J+C)+i.val) := by
    dsimp only [controlsBase,bases,RoutingOutputs.count]; omega
  rw [addr]
  exact (congrArg Fin.val atWord).trans (word_val _ _ ((controls i).isLt.trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) hw)))

/-- All controls read by the task, sparse fragment, and report stages come
from the same retained public execution as the packet and cable arrays. -/
theorem controls_return (controls : Fin v → Fin (2^w)) (word : Fin reserve → Bool) (hw : w≤W)
    {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {start after : Bank W} {mem result : Memory W}
    {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
    (run : GeometryReturn pub mac start mem fresh dest clock
      (emittedWords hist ord fit (emit controls) x word) es after result) :
    ∀ i : Fin v, readings result (controlsBase dest m C J P+i.val) = (controls i).val := by
  let y := branch hist ord fit x word
  obtain ⟨_,raw⟩ := routing_return B hk old ports (privateControls B old controls packet) (withSewnFields src) keep
    hist ord fit x word hw run
  apply controls_at B src y old controls (atExtra packet (keep.eval y)) dest result hw
  intro i
  simpa only [privateControls_eval] using raw i

/-- Absolute task addresses may be computed using an all-zero provisional
control vector and then embedded at the actual values. The compiled native
gate count, hence the geometry allocation, agrees exactly. -/
theorem geometryTable_size_controlWords (sewn : Frame ((X ⊕ Fin reserve) ⊕ V) (Z ⊕ Bool)) (a b : Fin v → Fin (2^w)) :
    let rows := fun ctrl => emitter B hk old ports (privateControls B old ctrl packet) sewn keep
    (geometryTable hist ord fit (rows a) x).size=(geometryTable hist ord fit (rows b) x).size := by
  intro rows
  have same : (rows a).core.fragment.gates=(rows b).core.fragment.gates := by
    apply subst_gates
    change (GeometryOutput.prepend (lift (CableTriples.frame B hk le_rfl))
      (GeometryOutput.prepend (lift (tail B hk old ports)) (privateControls B old a packet))).core.fragment.gates = _
    apply prepend_gates
    apply prepend_gates
    apply prepend_gates
    rfl
  apply compile_gates
  apply subst_gates
  simp only [Crossing.parallelFrame,JointScalar.parallel,Frame.select,Frame.withInput,Frame.subst,
    spliceCore,CircuitBatch.Fragment.append,Frame.initial,CircuitBatch.Frame.initial,CircuitBatch.Fragment.empty,
    List.map_nil,List.append_nil,same]

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteSewnFieldDirectory

/-! # Actual executable field directories at the exterior-sewn terminal

The inherited original and paid programs read the old lanes reconstructed
by maximal sparse interval records. The new directory realizes the complete
fine view, interval sewing, and free-port grouping on every assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew FiniteDiagonal
open scoped Classical

variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    {be bp : ℕ} (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp)
    {F : Type*} [Field F] {T : N.Tables F} (S : FieldSiteDirectory N T) (loc : ∀ v, (S.site v).Local)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "source" => sewnRead N lane B gw freeLane owner aligned S.edgeID S.portID edge port

/-- Original site's private source numbering pulled back through its true
incoming-width equality. -/
noncomputable def programRead (v : N.Site) (k : Fin (S.site v).incoming) : Option (Fin (incoming out v)) :=
  source v (Fin.cast (S.incoming v) k)

local notation "read₀" => programRead N lane B gw freeLane owner aligned edge port S

/-- The current terminal program retains every original box and scalar
visit and appends the real zero/equality interval constraints for sewing. -/
noncomputable def sewnSite (v : N.Site) : Site :=
  stage (S.site v) (incoming out v) (intervals (read₀ v))

local notation "site₀" => sewnSite N lane B gw freeLane owner aligned edge port S

include loc in
/-- At every final site, all physical staged reads lie within its own full bank. -/
theorem sewnSite_local (v : N.Site) : (site₀ v).Local :=
  stage_local (S.site v) (loc v) _ _ (intervals_cover (read₀ v))

include loc in
/-- Every actual final site's executable scalar value equals the fine-view
table with its partner wires sewn and remaining port slots grouped. -/
theorem sewnSite_models (v : N.Site) :
    (site₀ v).Models out edge port v rfl (fieldWeight S.values)
      (B.layout.externalTables gw freeLane owner aligned (B.tables (FineView.tables N lane T))) := by
  intro z x
  let input := inputWords out edge port v z x
  have reads := sewnRead_table N lane B gw freeLane owner aligned S.edgeID S.portID edge port T v z x
  obtain ⟨physical,table⟩ := reads
  change (stage (S.site v) (incoming out v) (intervals (read₀ v))).value (fieldWeight S.values) input = _
  rw [stage_value (S.site v) (loc v) _ _ (intervals_cover (read₀ v)),table]
  refine Eq.trans ?_ (S.models v _ _)
  apply congrArg ((S.site v).value (fieldWeight S.values))
  exact funext (fun k => physical (Fin.cast (S.incoming v) k))

/-- The field raw-assignment expansion's actual exterior-sewn directory,
using the true new named sparse edge and port rows. -/
noncomputable def sewnDirectory : FieldSiteDirectory out
    (B.layout.externalTables gw freeLane owner aligned (B.tables (FineView.tables N lane T))) where
  edgeCapacity := be
  portCapacity := bp
  edgeID := edge
  portID := port
  site := site₀
  values := S.values
  incoming _ := rfl
  models := sewnSite_models N lane B gw freeLane owner aligned edge port S loc

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteCandidateSewHosts

/-! # Retained exterior-interval hosts for an arbitrary finite-field candidate

The channel padding of the bottom grid uses the volume of the proposed
trivalent network, including its actual prewiring overhead. Its public
input rows and attachment to the retained grid tiles agree with the shared
processor-slot layout independently of that channel capacity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch FiniteDiagonal
open scoped BigOperators Classical BorderVNP.Epoch.Cube

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (volume : ℕ)
    (installed : bottom.val.pack.layout = (FinitePrewire.fieldGrid G axes gridDepth order position volume).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)


/-- The stored cable endpoints on a genuine selected terminal with the
finite candidate's own original channel capacity. -/
noncomputable def fieldBlockHosts (q : (packHistory bottom M.epoch T).Index) :
    let terminal := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
    let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos
      ((fan S)^T) copies count
    BlockHosts (R := R) (r := r) (w := G.program.length+t) (link := link)
      (FineView.layout terminal lane) (Equiv.refl (PublicPort R r (G.program.length+t) link))
      (GridHosts.inputBlockWidth r n axes gridDepth) := by
  intro terminal lane
  let groups := (fan S)^T
  let g := GridHosts.inputBlockWidth r n axes gridDepth
  let ret := (Retains.parallel fun _ : Fin groups => Retains.ofEq installed.symm).trans
    (enrichedOuterHosts M bottom q)
  refine ⟨fun z => ret.site ⟨(GridHosts.teamBlocks groups copies count z.1).1,
    GridHosts.baseHost (S := Fin axes → Deck (gridDepth+2)) order z.2⟩,?_⟩
  intro p
  change terminal.attach (lane p).1 = _
  rw [ret.attach]
  have hp : rawBlock (w := G.program.length+t) (link := link) g p =
      (p.1,(teamOrdinal p).val / g) := by
    rw [teamOrdinal_val]
    rfl
  rw [hp]
  exact congrArg ret.site (GridHosts.grouped_attach G axes gridDepth order position groups copies count p)

/-- The true sewn finite candidate terminal, using its own physical interval hosts. -/
noncomputable abbrev fieldSewnLayout (q : (packHistory bottom M.epoch T).Index) :
    Network D (FreeBlock R (GridHosts.tileCount axes gridDepth)) (fun _ => GridHosts.inputBlockWidth r n axes gridDepth) :=
  let h := fieldBlockHosts G axes gridDepth order position count M bottom volume installed q
  h.bundle.freeGroups h.groupOwner

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryTaskMarkers

/-! # The actual two physical task-marker indices in a site-major packet sort -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open ParseBatchSort VPVNP.VerifierNetwork

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C q k w : ℕ}

/-- The ordered template's second sort contains one start and one stop
marker for every cell, separated by the three physical words per chunk.
Both original indices and their returned positions fit the descriptor bank. -/
theorem Template.descriptorMarkerRanks (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (pad : s < 2^q) (dest H : ℕ) (x : σ → Bool) (wide : 2^T.chunkDepth ≤ 2^w) (mem : ℕ → ℕ)
    (output : ∀ i : Fin (Total T.publicDepth T.chunkDepth), mem (dest+i.val) =
      value (fun j => (T.orderedFrame up anchors baseOwner pin pad dest H).eval x (.inl (i,j)))) :
    let padded := 2^T.chunkDepth
    let rank := descriptorBank dest T.publicDepth+padded
    let stops := C+3*T.chunkLabels.length
    (C ≤ stops ∧ stops+C ≤ padded) ∧
      ∀ c < C, mem (rank+c) < padded ∧ mem (rank+(stops+c)) < padded := by
  intro padded rank stops
  obtain ⟨π,inverse⟩ := descriptorInverse_of_output _ _ x dest mem wide output
  have cap := T.sort_rooms.2.1
  rw [Schema.coords_length] at cap
  refine ⟨⟨Nat.le_add_right ..,cap⟩,fun i hi => ?_⟩
  let c : Fin C := ⟨i,hi⟩
  let start := Markers.start T.sort_rooms.2.1 c
  let stop := Markers.stop T.sort_rooms.2.1 c
  have atStart := (inverse start).trans_lt (π.symm start).isLt
  have atStop := (inverse stop).trans_lt (π.symm stop).isLt
  exact ⟨atStart,by simpa only [stop,Markers.stop,Schema.coords_length] using atStop⟩

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankPrivateSubdivisionScalars

/-! # Scalar words in the installed subdivision programs

The new endpoint fields address intervals in the extended site bank.
A relay stores the two intrinsic hop addresses and their common width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing CellSparse
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m)
    (newID : (N.subdivide routes).Edge ↪ Fin n) (portID : P ↪ Fin np)
local notation "G" => N.subdivide routes

private theorem relay_scalarBound (j : (e : N.Edge) × Fin (routes.interior e)) :
    (relaySite N routes newID portID j).ScalarBound (max 1 (relaySite N routes newID portID j).size) := by
  intro a ha
  obtain ⟨r,hr,ha⟩ := List.mem_flatMap.mp ha
  have eqn : r = relayRecord N routes newID portID j := by simpa [relaySite,Site.rows] using hr
  subst r
  let left := wireStart G newID portID (.inr j) (leftHop N routes j)
  let right := wireStart G newID portID (.inr j) (rightHop N routes j)
  let inc := incoming G (.inr j)
  have hl : left + N.width j.1 ≤ inc := wireEnd_le G newID portID (.inr j) (leftHop N routes j)
  have hr : right + N.width j.1 ≤ inc := wireEnd_le G newID portID (.inr j) (rightHop N routes j)
  change a ∈ [(Kind.plain,1),(.plain,1),(.plain,N.width j.1),(.bitAddress,left),
    (.plain,0),(.plain,1),(.bitAddress,right),(.plain,0),(.plain,1)] at ha
  change a.2 ≤ max 1 (0+inc)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

/-- Retention bounds each new scalar by the extended size. At a relay the width and both
hop bases fit in its current incidence bank, also for zero-width words. -/
theorem subdividePrivatePrograms_scalarBound (old : Site.Programs N) (U : ℕ)
    (bound : ∀ v, (old v).program.ScalarBound (max U (max 1 (old v).program.size))) (z : (G).Site) :
    let s := (subdividePrivatePrograms N routes oldID newID portID old z).program
    s.ScalarBound (max U (max 1 s.size)) := by
  dsimp only
  cases z with
  | inl v =>
    let s := (old v).program
    let inc := incoming G (.inl v)
    let fits := covers N routes v oldID newID portID
    have h := s.scalarBound_retain (n := inc) (bound v)
      (fun p hp => (fits.oldFit p hp).trans (old v).size.symm.le) fits.newFit
    intro a ha
    have val := h a ha
    change a.2 ≤ max (max U (max 1 s.size)) (max 1 (s.size+inc)) at val
    change a.2 ≤ max U (max 1 (s.size+inc))
    omega
  | inr j =>
    intro a ha
    exact (relay_scalarBound N routes newID portID j a ha).trans (le_max_right ..)

end Packing.Inherited.Subdivision

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Cover Crossing BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Subdivision Diagonal.ExternalSew PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem same_scalarBound {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N M : Network D P bits}
    (eqn : N = M) (old : Site.Programs N) (U : ℕ)
    (bound : ∀ v, (old v).program.ScalarBound (max U (max 1 (old v).program.size))) (v : M.Site) :
    let s := (samePrivatePrograms eqn old v).program
    s.ScalarBound (max U (max 1 s.size)) := by
  subst M
  exact bound v

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T}
    {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

set_option maxHeartbeats 1600000 in
/-- The scalar invariant follows the actual child rows, subdivision and saved network of
this enriched epoch, with the full current site extent at each installed leaf program. -/
theorem installedPrivatePrograms_scalarBound (U : ℕ)
    (bound : ∀ i v, (old i v).program.ScalarBound (max U (max 1 (old i v).program.size)))
    (i : Fin (fan S)) (v : (E.view 0 ((E.run c).flat i)).pack.layout.Site) :
    let s := (E.installedPrivatePrograms rows c old i v).program
    s.ScalarBound (max U (max 1 s.size)) := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  let changed := changePrivateInstance (fin' := portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0))
    a.pack.layout prior
  have cap (u) : (changed u).program.ScalarBound (max U (max 1 (changed u).program.size)) :=
    same_scalarBound orig (old i) U (bound i) u
  let installed := subdividePrivatePrograms a.pack.layout (a.routes.routes S.radius)
    raw.edge new.edge (rows.ports 0) changed
  exact same_scalarBound saved installed U
    (subdividePrivatePrograms_scalarBound a.pack.layout (a.routes.routes S.radius)
      raw.edge new.edge (rows.ports 0) changed U cap) v

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridSeedNativeNames

/-! # The real prewired seed's named bits in the native report bank

The immutable body and positions come from the routed witness. Each emitted
row reads its own selected wire on the chosen hidden assignment. The report
function that makes the seed tensor survive is therefore the same function
read by the private checker at the real cell's use cursor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))
/-- Equality on the real deck cells used in the hidden grid assignment. -/
noncomputable local instance nativeNamesDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "S₀" => seedSiteCapacity n r q depth
local notation "orig₀" => 3*S₀+incoming (W.seedGrouped position) c
local notation "rows₀" => W.nativeFactors position code siteID edgeID portID c
local notation "body₀" => W.seedStored position code siteID edgeID portID channelID groupID c
local notation "rules₀" => W.routedRules position (sidecarReport code)
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)

/-- The scanner's six public fields for this real initial grid box. -/
noncomputable def seedUseHeader (slot base copies : ℕ) : BundleHeader :=
  ⟨slot,copies,base,bottomStride orig₀ S₀,S₀,orig₀⟩

variable (slot base copies : ℕ)
local notation "h₀" => W.seedUseHeader position c slot base copies

/-- The typed bundle whose body and source positions are precisely the
complete one-copy packet transmitted for the original routed witness. -/
noncomputable abbrev seedUseBundle (bank : ℕ → Bool) : ReportBundle :=
  physicalBundle h₀ body₀ rows₀ bank

local notation "b₀" => W.seedUseBundle position code siteID edgeID portID channelID groupID c slot base copies

/-- Typed native use count of this witness equals the actual sidecar count
times the true local bundle multiplicity. -/
theorem seedUseBundle_count (bank : ℕ → Bool) :
    (b₀ bank).useCount = count rows₀*copies := by
  change (positions orig₀ rows₀).length*copies = _
  rw [positions_length]

private theorem unique_report :
    ∀ u v p, ruleTag ((rules₀) u) = some p → ruleTag ((rules₀) v) = some p → u = v := by
  intro u v p hu hv
  obtain ⟨j,hj,hpj⟩ := (W.routed_ruleTag_iff position (sidecarReport code) u p).mp hu
  obtain ⟨k,hk,hpk⟩ := (W.routed_ruleTag_iff position (sidecarReport code) v p).mp hv
  have hjk := sidecarReport_injective code (hpj.trans hpk.symm)
  exact hj.symm.trans ((congrArg (W.routedPowerSite position) hjk).trans hk)

set_option maxHeartbeats 1000000 in
/-- A true typed operand reads the actual selected fine wire of the uniquely
decoded parameter and exponent, even if that bit is false. -/
theorem seedUseBundle_at (z : W.Hidden position) (a x) (bank : ℕ → Bool) (i : Fin copies)
    (r : Fin (W.seedPositions position code siteID edgeID portID c).length)
    (aligned : ∀ k, bank (base+i.val*(h₀).stride+k.val) = physicalBits (cell position W.route) position z
      pack₀ edgeID portID c a x k) :
    (b₀ bank).uses (finProdFinEquiv (r,i)) = trueReports rules₀ (cell position W.route) position z
      pack₀ c a x (sidecarReport code (W.sidecarEquiv position code siteID edgeID portID c orig₀ r).val) := by
  let rank : Fin (sidecar orig₀ rows₀).length := ⟨r.val,by simpa [seedPositions,sidecarPositions,positions] using r.isLt⟩
  have read := physicalBundle_trueReport rules₀ (cell position W.route) position z pack₀ siteID edgeID portID
    c (unique_report W position code) h₀ body₀ bank i rank a x aligned
  apply read.trans
  exact congrArg _ (W.sidecar_tag_at position code siteID edgeID portID c orig₀ rank)

set_option maxHeartbeats 1000000 in
/-- The emitted native tally operand increments precisely its decoded parameter
by the correct exponent-place value on selection, and by zero otherwise. -/
theorem seedUseBundle_operand_pair (z : W.Hidden position) (a x) (bank : ℕ → Bool) (i : Fin copies)
    (r : Fin (W.seedPositions position code siteID edgeID portID c).length) (cursor : ReportCursor) (external : ℕ)
    (aligned : ∀ k, bank (base+i.val*(h₀).stride+k.val) = physicalBits (cell position W.route) position z
      pack₀ edgeID portID c a x k) :
    let j := (W.sidecarEquiv position code siteID edgeID portID c orig₀ r).val
    ((b₀ bank).operand cursor external (finProdFinEquiv (r,i))).pair =
      (code j.1, if trueReports rules₀ (cell position W.route) position z pack₀ c a x (sidecarReport code j)
        then 2^j.2.val else 0) := by
  intro j
  have fields := W.sidecarEquiv_fields position code siteID edgeID portID c orig₀ r
  have source := physicalBundle_source h₀ body₀ rows₀ bank r i
  have hp : ((b₀ bank).source (finProdFinEquiv (r,i))).parameter = code j.1 :=
    (congrArg TallySidecar.Position.parameter source).trans fields.1
  have he : ((b₀ bank).source (finProdFinEquiv (r,i))).place = j.2.val :=
    (congrArg TallySidecar.Position.place source).trans fields.2.1
  have pair (b : ReportBundle) (k : Fin b.useCount) : (b.operand cursor external k).pair =
      ((b.source k).parameter, if b.uses k then 2^(b.source k).place else 0) :=
    DiagonalTallyMaterialize.unaryOperand_pair _ _ _ _ _ _ _
  apply (pair (b₀ bank) (finProdFinEquiv (r,i))).trans
  rw [hp,he,W.seedUseBundle_at position code siteID edgeID portID channelID groupID c slot base copies z a x bank i r aligned]

set_option maxHeartbeats 1000000 in
/-- The W-specific true report function satisfies the private checker's
recursive name condition on the actual cell tape, following the count words
and all earlier bundles. -/
theorem seedUseBundle_namedAt (z : W.Hidden position) (a x) (bank : ℕ → Bool) (i : Fin copies)
    (aligned : ∀ k, bank (base+i.val*(h₀).stride+k.val) = physicalBits (cell position W.route) position z
      pack₀ edgeID portID c a x k) {l : ReportLayout} (out : ReportCell l) (before after : List ReportBundle)
    (bundleOrder : out.bundles = before++(b₀ bank)::after)
    (tailAt : ∀ k < out.bits.length, bank (out.privateWires+out.supplied+k) = (out.bits[k]?).getD false) :
    NamedAt bank (trueReports rules₀ (cell position W.route) position z pack₀ c a x)
      copies i.val (out.privateWires+out.supplied+l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum)
      (sidecar orig₀ rows₀) := by
  have unique := W.sidecar_tags_nodup position code siteID edgeID portID c orig₀
  have bound := namedAt_report_tape out before after h₀ body₀ rows₀ bank bundleOrder unique i tailAt
  apply (namedAt_iff ..).mpr
  intro j
  have hb := (namedAt_iff ..).mp bound j
  apply hb.trans
  apply (bundleUse_row h₀ body₀ rows₀ bank i unique j).trans
  exact physicalBundle_trueReport rules₀ (cell position W.route) position z pack₀ siteID edgeID portID
    c (unique_report W position code) h₀ body₀ bank i j a x aligned

set_option maxHeartbeats 1000000 in
/-- The tag of a real prewired seed term survives exactly when its physical
padding and every fine check pass with the actual native selected-wire uses. -/
theorem seed_alive_native {Gadget : Type} (z : W.Hidden position) (a x) (bank : ℕ → Bool) (i : Fin copies)
    (aligned : ∀ k, bank (base+i.val*(h₀).stride+k.val) = physicalBits (cell position W.route) position z
      pack₀ edgeID portID c a x k) :
    W.seedTags (Gadget := Gadget) position z c a x ≠ 0 ↔ padOK pack₀ c a x ∧
      ∀ u,cellRead (cell position W.route) position z pack₀ (guard rules₀ (bundleUse h₀ body₀ rows₀ bank i)) c u a x = true := by
  have uses := bundleUse_trueReports rules₀ (cell position W.route) position z pack₀ siteID edgeID portID
    c (unique_report W position code) h₀ body₀ bank i
    (W.sidecar_tags_nodup position code siteID edgeID portID c orig₀) a x aligned
  rw [uses]
  exact W.seed_alive_trueReports position (sidecarReport code) (sidecarReport_injective code) z c a x

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomRetainedCorePass

/-! # Recovering the original bottom checks in the true final merged cell

The original site's box stays in its table through every retention. At final
placement its real box row moves to the stable merged ordinal and true physical
work prefix. A passing merged observation therefore checks both the original
unary stages and the private zero suffix for every represented copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing CellSparse Inherited CellAddresses BottomGridBank
open scoped Classical

/-- The actual birth site of a report bundle, including the full private box
and the public row that visits all its copies. -/
structure Bundle.Birth (b : Bundle) (s : Site) : Prop where
  /-- Private input, incidence and padding rows are all stored once. -/
  boxes : ∃ wiring : List Factor, s.boxes = [stage b.header.orig b.factors ++ wiring ++
    reportZeros b.header.orig (count b.factors) b.header.cap]
  /-- The compact birth row points at its sole local box. -/
  row : Record.box 0 0 b.header.copies b.header.stride ∈ s.rows
  /-- All old copies occupy the birth site's actual work prefix. -/
  work : b.header.copies*b.header.stride = s.work
  /-- Each reserved original work region ends with its report stage. -/
  stride : b.header.stride = bottomStride b.header.orig b.header.cap
  /-- The private one-copy original source list fits the reserved report region. -/
  capacity : count b.factors ≤ b.header.cap

private theorem oldRows {birth s : Site} (ret : birth.Retention s) : ∀ r ∈ birth.rows, r ∈ s.rows := by
  induction ret with
  | refl => exact fun _ h => h
  | layer prev cuts read cover ih =>
    intro r hr
    rw [Site.retain_rows]
    exact List.mem_append_left _ (ih r hr)
  | forced prev read ih =>
    intro r hr
    rw [SewnField.stage_rows]
    exact List.mem_append_left _ (ih r hr)

variable {D n m p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin n) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin p)
    (owner : Fin n → ℕ) (state : N.Site → Site) (v : N.Site) (reports : List (List ℕ))
local notation3 "aux" => fun z => (state z).size
local notation3 "offset" => siteBase N cell (cell v) siteID aux ⟨v,rfl⟩
local notation3 "id₀" => FinalCell.firstBox siteID owner state v
local notation3 "dir₀" => FinalCell.directory owner N cell siteID edgeID portID state (cell v) reports

/-- The passed original core of a genuinely retained bottom site is certified
by its actual box in the final directory. No supplemental-use equality has
been used to obtain the original-stage or padding observations. -/
theorem Bundle.corePass_of_retained (b : Bundle) (birth : Site) (matchBirth : b.Birth birth)
    (ret : birth.Retention (state v)) (owned : v ∈ FinalCell.sites siteID owner (cell v))
    (whereAt : b.header.boxBase = offset) (pre : List Bool)
    (room : guessedSize N cell (cell v)+siteSize N cell (cell v) aux ≤ pre.length)
    {os : List (Bool × Option ℕ)} (pass : (dir₀).guardedObservations (lookup pre) = some os) : b.CorePass pre := by
  obtain ⟨wiring,table⟩ := matchBirth.boxes
  have priorTable := (retention_boxes ret).trans table
  have zeroIdx : 0 < (state v).boxes.length := by simp [priorTable]
  have lookupBox := FinalCell.box_get siteID owner state owned 0 zeroIdx
  rw [Nat.add_zero,priorTable] at lookupBox
  have tableAt : (dir₀).boxes.getD id₀ [] =
      stage b.header.orig b.factors ++ wiring ++ reportZeros b.header.orig (count b.factors) b.header.cap :=
    lookupBox
  have row : Record.box id₀ b.header.boxBase b.header.copies b.header.stride ∈ (dir₀).records := by
    refine List.mem_flatMap.mpr ⟨v,owned,List.mem_append_left _ ?_⟩
    refine List.mem_map.mpr ⟨Record.box 0 0 b.header.copies b.header.stride,
      oldRows ret _ matchBirth.row,?_⟩
    simp only [Record.shift,Record.rebaseBox,Nat.add_zero]
    rw [whereAt]
  have span : b.header.boxBase+b.header.copies*b.header.stride ≤ pre.length := by
    rw [whereAt,matchBirth.work]
    exact (Nat.add_le_add_left (ret.work_le.trans (Nat.le_add_right _ _)) _).trans
      ((siteBase_fits N cell (cell v) siteID aux ⟨v,rfl⟩).trans room)
  apply b.corePass_of_guarded pre pass id₀ row _ _ matchBirth.stride matchBirth.capacity span
  · intro f hf
    rw [tableAt]
    exact List.mem_append_left _ (List.mem_append_left _ hf)
  · intro f hf
    rw [tableAt]
    exact List.mem_append_right _ hf

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSeedInstalledCaps

/-! # Transport of the real birth fields to an installed grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Cover Crossing Diagonal.CellEntries TeamContraction GridPlacement Shortening Shortening.Adaptive
open Diagonal.ExternalSew GridBoxes BottomReports BottomGridBank Inherited Epoch Epoch.Round PhysicalEpochs
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Use the same decision for product-deck equality in the routed grid and its incidence tests. -/
noncomputable local instance seedInstallDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "H₀" => seedChannelWidth n r q depth
local notation "deg" => Fintype.card (Direction q)
local notation "K₀" => seedBoxCapacity n r q depth deg

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {ns ne np qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa)


variable (copies dB : ℕ)
local notation "N₀" => seedBundle G q depth order position copies

local notation "fields" => W.seedFields position code siteID edgeID portID channelID groupID copies dB

variable {K : Type*} {p : Pack D (Fin (GridHosts.tileCount q depth)) (fun _ => copies*GridHosts.inputBlockWidth r n q depth) K}

/-- The true initialized fields on a pack whose installed physical layout is
the published grouped wired grid. -/
noncomputable def installedSeedFields (installed : p.layout = N₀) (expanded : Bool) : RecordData p.layout :=
  cast (congrArg RecordData installed.symm) (fields expanded)

/-- A stored input may use any equivalent numbering of the chosen deck
coordinates. Transport the real private birth fields to this physical
layout before propagating the geometric caps. -/
theorem installedSeed_cap {I : Type} [Fintype I] {lev : ℕ} {L : ℝ}
    (installed : p.layout = N₀) (route : SiteRoutes p I lev L)
    (coord : (Fin q → Deck (depth+2)) ≃ (I → Deck (lev+1)))
    (origins : ∀ v, reduceMove lev (route.origin v) = coord (cast (congrArg Crossing.Network.Site installed) v)) :
    SiteCap route (W.installedSeedFields position code siteID edgeID portID channelID groupID copies dB installed false)
      false (seedPublicBase deg) ∧
    SiteCap route (W.installedSeedFields position code siteID edgeID portID channelID groupID copies dB installed true)
      true (baseMass deg K₀ H₀ copies dB) := by
  cases p with
  | mk layout table =>
    change layout = N₀ at installed
    subst layout
    have test (c : I → Deck (lev+1)) :
        (fun v => reduceMove lev (route.origin v) = c) = (fun v => v=coord.symm c) := by
      funext v; rw [origins]; exact propext coord.eq_symm_apply.symm
    constructor
    · intro c; rw [test c]
      exact (W.seedFields_cell position code siteID edgeID portID channelID groupID copies dB _).1
    · intro c; rw [test c]
      exact (W.seedFields_cell position code siteID edgeID portID channelID groupID copies dB _).2

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionReverseSend

/-! # Every actual hop of a returned nonlocal data row carries the forced input bit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0293 (sendingData)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0183 (hop_relay)

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {ib hb sb : Fin (R+1) → ℕ}
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "Delivery" => ReturnedDelivery G pin ext L D pp lp owner origin stride H PL

/-- A returning sender's actual comparison forces the originally programmed literal
or prepared substitute on the precisely identified exterior hop. The argument is
an arbitrary hop with the scheduled endpoints and ordinal, as needed to invert
`TableLayout.recordBitsEquiv` on all exterior positions. -/
theorem ReturnedDelivery.remote_data_hop (f : Delivery) (guess : Fin (R+1) → ℕ → Bool)
    {u v : Fin (R+1)} (p : Hop L.three L.width u v) (sub : Pins.SubstitutionAt (PL u) (guess u) (H u).initial)
    (i : Fin (D.directory pp lp).length) (j : Fin (D.directory pp lp)[i.val].width)
    (first : (f.row i).first = u.val) (second : (f.row i).second = p.1.val)
    (ord : p.2.val = f.table.ordinal f.row i+j.val) :
    (L.exteriorEquiv ext).hop u v p = G.dataBit guess (D.directory pp lp)[i.val] j.val := by
  let raw := (D.directory pp lp)[i.val]
  let a := (H u).rows i
  have reach := i.isLt.trans_le (f.placed u).count
  obtain ⟨_,ha,hpeer,_,ho⟩ := tableRange_fields (f.image u) f.allocated (f.records u) (i.isLt.trans_le f.prefixCount)
  rw [← f.ranges u] at ha hpeer ho
  have srcTeam : a.teamA.val = u.val := ha.trans first
  have dstTeam : a.teamB.val = p.1.val := hpeer.trans second
  have own : (H u).team = a.teamA := Fin.ext ((f.bank u).team.trans srcTeam.symm)
  obtain ⟨ne,relay⟩ := hop_relay p
  have remote : a.teamA ≠ a.teamB := fun h => ne (Fin.ext (srcTeam.symm.trans ((congrArg Fin.val h).trans dstTeam)))
  have sel : a.selected (H u).team = some (some .sendData) :=
    own ▸ sendingData f.word ((f.placed u).columns.kind i) remote
  have hj : j.val < a.width.val := ((f.placed u).columns.width i).symm ▸ j.isLt
  have checked := (H u).word.property i reach sel j hj
  let A := (f.bank u).before (f.placed u) reach.le
  have args : A.pub = (H u).pub := (f.bank u).args
  have offset : a.ordinal.val+j.val = p.2.val := (congrArg (·+j.val) ho).trans ord.symm
  have own0 : frameField (readings A.pub) (readings A.mem) 0 = u.val := A.schedule.frame.1
  have num : frameField (readings A.pub) (readings A.mem) 1 = R+1 := A.schedule.frame.2.1
  have addr : a.senderAddress (H u).pub A.mem j = routedAddress (readings A.pub) (readings A.mem) u v p.1
      (p.2.val/(R+1-2)) := by
    calc _ = a.senderAddress A.pub A.mem j := congrArg (fun x => a.senderAddress x A.mem j) args.symm
         _ = _ := by simp only [Range.senderAddress,own0,num,dstTeam,offset,endpointRelay_eq L.three ne,relay]
  change A.mem (a.source.val+j.val) = A.mem (a.senderAddress (H u).pub A.mem j.val) at checked
  rw [addr] at checked
  have physical := A.read_source_hop f.word p
  have source : a.source.val = raw.sourceBase (PL u) := (f.placed u).sources.source i
  have hteam : raw.team = u.val := ((f.placed u).sources.team i).symm.trans srcTeam
  have low := D.source_below pp lp (List.getElem_mem i.isLt) f.positive j.isLt (PL u) (f.dimensions u).1 (f.dimensions u).2
    (f.table.readExtent (PL u)) (f.table.readExtent_bounds _).2.1 (f.table.readExtent_bounds _).2.2
  obtain ⟨hp,hbit⟩ := D.populated_source_bounds pp lp (List.getElem_mem i.isLt) f.positive j.isLt
  have pc : D.processors = r := (f.dimensions u).1
  have lc : D.literal = G.program.length+t := (f.dimensions u).2
  have bit := G.read_dataBit guess u pin ext (ib u) (hb u) (sb u) (H u).initial (f.loaded u) sub raw hteam
    (pc ▸ hp) j (lc ▸ hbit)
  have initial : A.mem (a.source.val+j.val) = (H u).initial (raw.sourceBase (PL u)+j.val) := by
    rw [source]; exact (f.placed u).before_low reach.le low
  have compare := (congrArg Fin.val checked).symm.trans (congrArg Fin.val (initial.trans bit))
  rw [Fin.val_ofNat,Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le (Nat.one_lt_pow f.word.ne' (by decide : 1<2)))] at compare
  exact (show Function.Injective Bool.toNat by decide) (physical.symm.trans compare)

/-- Either endpoint of any data descriptor forces the same concrete input bit.
The reversed leg follows from the successful native relay comparison. -/
theorem ReturnedDelivery.data_pair_value (f : Delivery) (guess : Fin (R+1) → ℕ → Bool)
    (sub : ∀ u, Pins.SubstitutionAt (PL u) (guess u) (H u).initial)
    {u v : Fin (R+1)} (p : Hop L.three L.width u v)
    (i : Fin (D.directory pp lp).length) (j : Fin (D.directory pp lp)[i.val].width)
    (ends : (f.row i).first = u.val ∧ (f.row i).second = p.1.val ∨
      (f.row i).first = p.1.val ∧ (f.row i).second = u.val)
    (ord : p.2.val = f.table.ordinal f.row i+j.val) :
    (L.exteriorEquiv ext).hop u v p = G.dataBit guess (D.directory pp lp)[i.val] j.val := by
  rcases ends with ⟨first,second⟩ | ⟨first,second⟩
  · exact f.remote_data_hop guess p (sub u) i j first second ord
  · exact (((f.relay v).relay_hop_iff f.word p).mp (f.checked u v p)).trans
      (f.remote_data_hop guess (otherHop L.three L.width p) (sub p.1) i j first second ord)

end TeamContraction

end BorderVNP
end Computability
end OAI

end
