module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0354
public import OAI.Computability.BorderVNP.PlaneProof.S0304
public import OAI.Computability.BorderVNP.PlaneProof.S0387
public import OAI.Computability.BorderVNP.PlaneProof.S0310
public import OAI.Computability.BorderVNP.PlaneProof.S0416B
public import OAI.Computability.BorderVNP.PlaneProof.S0417B
public import OAI.Computability.BorderVNP.PlaneProof.S0367
public import OAI.Computability.BorderVNP.PlaneProof.S0381
public import OAI.Computability.BorderVNP.PlaneProof.S0380

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalReportSourcePrefix

/-! # The use cursor of every bundle in its actual sorted reporting cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open Packing.BottomReports Packing.BundleDirectory

private theorem tape_append (tape : ℕ → Bool) (p : ℕ) (left right : List ReportBundle) :
    tapeBundles tape p (left++right) =
      tapeBundles tape p left ++ tapeBundles tape (p+(left.map ReportBundle.useCount).sum) right := by
  induction left generalizing p with
  | nil => simp [tapeBundles]
  | cons h t ih => simp only [List.cons_append,tapeBundles,ih,List.map_cons,List.sum_cons,Nat.add_assoc]

/-- The actual use bits of an original bundle in its physical cell start
after the expanded use counts of exactly the earlier source ordinals in
that cell. This split works for all assignments to the report tape. -/
theorem source_use_prefix {J C : ℕ} (home : Fin J → Fin C) (bundle : Fin J → Bundle)
    (body : Fin J → List CellSparse.Factor) (native : Fin J → ℕ → Bool)
    (j : Fin J) (c : ℕ) (placed : (home j).val=c) (rs : List ReportBundle)
    (stored : rs=(sourceRows home c).map (fun i =>
      physicalBundle (bundle i).header (body i) (bundle i).factors (native i)))
    (tape : ℕ → Bool) (p : ℕ) :
    let source := fun i => physicalBundle (bundle i).header (body i) (bundle i).factors (native i)
    ∃ pre post : List (Fin J), sourceRows home c = pre++j::post ∧
      let offset := p+(pre.map (fun i => (bundle i).useBits)).sum
      tapeBundles tape p rs =
        tapeBundles tape p (pre.map source) ++ (source j).withTape tape offset ::
          tapeBundles tape (offset+(bundle j).useBits) (post.map source) := by
  intro source
  obtain ⟨pre,post,split⟩ := List.append_of_mem (mem_sourceRows.mpr placed)
  refine ⟨pre,post,split,?_⟩
  rw [stored,split,List.map_append,tape_append]
  simp only [List.map_cons,tapeBundles,List.map_map,Function.comp_def,source,physicalBundle,
    ReportBundle.useCount,positions_length,Bundle.useBits]

end DiagonalTallyCellReports.ReportDirectory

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

/-- The reported positions in a received one-copy seed are the original
weighted factors, with one use bit for each of its exact copies. The values
guessed in the native bank affect only the bit values. -/
@[simp] theorem seedUseBundle_useBits (slot base copies : ℕ) (bank : ℕ → Bool) :
    (W.seedUseBundle position code siteID edgeID portID channelID groupID c slot base copies bank).useCount =
      (W.seedCoreBundle position code siteID edgeID portID c slot base copies).useBits := by
  simp only [seedUseBundle,physicalBundle,ReportBundle.useCount,Bundle.useBits,positions_length]

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalNativeWidth

/-! # Reading terminal program widths from the native profile broadcast

The terminal address exporter accepts the raw reserved broadcast and the
geometry columns. The work and extent projections read the same active
broadcast positions as the geometry guard. The projection introduces no gates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open PackedHistoryCircuit PackedHistoryCircuit.Normalized
open Packing.Inherited.WorkWords VPVNP.VerifierNetwork
open scoped Classical

variable {X G Geo : Type} [Fintype X] [Fintype G] [Fintype Geo] {V w active reserve : ℕ}
    (hist : Frame (X ⊕ G) (WithWidths Geo V w ⊕ Unit)) (ord : G ≃ Fin active) (fit : active ≤ reserve)
local notation "Γ" => (X ⊕ Fin reserve) ⊕ Geo

/-- Project the chosen terminal width column and attach the reserved native
broadcast wires of each active chronological profile slot. -/
noncomputable def broadcastColumn (extent : Bool) : Frame Γ (Fin V × Fin w) :=
  (hist.select (fun j => .inl (.inr (j.1,extent,j.2)))).subst
    (Frame.initial (fun z => .inl (z.elim Sum.inl fun g => .inr ((ord g).castLE fit))))

@[simp] theorem broadcastColumn_size (extent : Bool) : (broadcastColumn hist ord fit extent).size = hist.size := by
  simp [broadcastColumn]

/-- The auxiliary input's numerical words are exactly the selected true
history values, regardless of the separate route outputs. -/
theorem broadcastColumn_read (extent : Bool) (x : X → Bool) (word : Fin reserve → Bool) (route : Geo → Bool) :
    (broadcastColumn hist ord fit extent).eval (Sum.elim (Sum.elim x word) route) =
      (assignedColumn extent).eval (fun j => hist.eval (Sum.elim x (readProfile ord fit word)) (.inl j)) := by
  have plug : (Frame.initial (fun z : X ⊕ G => (Sum.inl (z.elim Sum.inl fun g => .inr ((ord g).castLE fit)) : Γ))).eval
      (Sum.elim (Sum.elim x word) route) = Sum.elim x (readProfile ord fit word) := by
    funext z; cases z <;> simp [readProfile]
  funext j
  simp only [broadcastColumn,Frame.subst_eval,plug,Frame.select_eval,assignedColumn,Frame.initial_eval]

/-- Both occupied rows and vacant slots are preserved on the actual decoded
chronological histogram. -/
theorem broadcastColumn_covers {U : Type*} (id : U ↪ Fin V) (size : U → ℕ) (extent : Bool)
    (x : X → Bool) (word : Fin reserve → Bool) (route : Geo → Bool) {g : G → Bool}
    (native : readProfile ord fit word = g)
    (read : Covers id size (assignedColumn extent) (fun j => hist.eval (Sum.elim x g) (.inl j))) :
    Covers id size (broadcastColumn hist ord fit extent) (Sum.elim (Sum.elim x word) route) := by
  constructor
  · intro u
    simpa only [broadcastColumn_read,native] using read.live u
  · intro i hi
    simpa only [broadcastColumn_read,native] using read.hole i hi

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalCompiledExport

/-! # Native geometry export of the selected outer machine above the true wired grid

The original immutable description and exterior pointers are computed by
the public schedule. The accepted histogram supplies the dynamic terminal
routes, and its attached grouped ports identify all final cable endpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicCapacity Shortening.PreparedBins
open BorderVNP.Epoch BorderVNP.Epoch.Round Packing TeamContraction
open Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts Diagonal.ExternalSew.RowTrace
open EnrichedOuter EnrichedOuter.Boundary TerminalCells Inherited.WorkWords
open VPVNP VPVNP.BurstRAM VPVNP.VerifierNetwork RoutingISA GeometryFrameEncoding DiagonalResidueRAM
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n d copies w T : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (compiled : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) =>
      copies*inputBlockWidth r n (Fintype.card (Cube D)) d) deep budget cap w)
    (leaf : Admissible (Good (S:=S) (start:=d+1) (shape:=boundaryShape S (d+1)) (w:=w)
      (bits:=fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => copies*inputBlockWidth r n (Fintype.card (Cube D)) d)
      budget) 0)
    {X : Type} [Fintype X] (base : VerifierNetwork.Frame X (Boundary.Pins S (d+1) (boundary S (d+1)) w 0)) (x : X → Bool)
    (baseValue : base.eval x = leaf.val.words)
    (grid : ∀ i, (leaf.val.rows.site (leaf.val.pack.layout.attach i)).val = i.val)
    {b C active reserve native o : ℕ}

local notation "tileN" => tileCount (Fintype.card (Cube D)) d
local notation "block" => inputBlockWidth r n (Fintype.card (Cube D)) d
local notation "sh" => boundaryShape S (d+1) T
local notation "leaves" => repeatLeaf (fan S) leaf T
local notation "guess" => Slot (fan S) (Machine.Guess S (d+1) (fun _ _ => w)) T
local notation "off" => flatOffset (compiledOffset S (d+1)) T
local notation "Γ" => (X ⊕ Fin reserve) ⊕ Pins S (d+1) (boundaryShape S (d+1)) w T
local notation "Z" => Wires (allowedMoves (Cube D) S.budget) (Fintype.card (Cube D))
    (EnrichedOuter.depth S (d+1) T) (Shape.sites (boundaryShape S (d+1) T)) (Shape.edges (boundaryShape S (d+1) T)) w b

include baseValue grid in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
/-- All native row outputs for the true selected grid branch, with fixed
source IDs and no separate field-correctness or endpoint oracle. -/
theorem compiled_grid_export (count : (fan S)^T*copies = R+1)
    (number : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin C)
    (positive : 0<(sh).sites) (vf : (sh).sites ≤ 2^w) (cf : C ≤ 2^b)
    (blockPos : 0<block) (blockSmall : block≤link) (pw : copies*block<2^w) (hb : b≤w) (hw : w≤native)
    (ord : guess ≃ Fin active) (fits : active ≤ reserve) (word : Fin reserve → Bool)
    (aux : VerifierNetwork.Frame Γ (Fin (sh).sites × Fin w)) (rest : VerifierNetwork.Frame (Z ⊕ Bool) (Outputs o w))
    (q : (compiled.machine.system.histories T le_rfl leaves).Index)
    (selected : readProfile ord fits word = encode compiled.machine.codec T le_rfl leaves q)
    {pub : Arg → Word native} {mac : TeamOpcode.Macros native 8} {bank after : Bank native}
    {mem result : Memory native} {fresh dest clock : ℕ} {es : List (TeamRAM.Event native)} :
    let s := (state (S:=compiled.machine.system) T le_rfl leaves q).val
    let N := (flattenPack T s.pack).layout
    let host := attachedHosts G Fintype.card_pos count N
    let p : FieldExport.Params := ⟨R,r,G.program.length+t,link,block,tileN⟩
    let hp : p.Valid := ⟨blockPos,blockSmall,gridRoom G Fintype.card_pos⟩
    let original := originalPins (tiles:=tileN) positive off
    let F := TerminalCells.fields (Move:=allowedMoves (Cube D) S.budget) (q:=Fintype.card (Cube D))
      (d:=EnrichedOuter.depth S (d+1) T) (E:=(sh).edges) vf cf (groupRow (tiles:=tileN) off) (fun _ => copies*block)
    let B := FieldExport.fields F p (attachedName off copies)
    let src := FieldExport.withSewnFields (boundFrame (factorEnum D) number cf (VerifierNetwork.Frame.initial Sum.inr) aux)
    let hist := compile compiled.machine.steps T le_rfl (repeatLeaf (fan S) base T)
    let y := Sum.elim (Sum.elim x word) (fun j => hist.eval (Sum.elim x (readProfile ord fits word)) (.inl j))
    let emit := terminalEmitter B hb original id rest src
    ∀ size : N.Site → ℕ, Covers s.rows.site size aux y →
    GeometryReturn pub mac bank mem fresh dest clock (emittedWords hist ord fits emit x word) es after result →
      (∀ z : Fin ((fan S)^T) × Fin tileN, original (finProdFinEquiv z) = s.rows.site (N.attach z)) ∧
      CellAddressPhysical.Represents (FieldExport.finalLayout p host)
        (fun v => number (reduceMove (EnrichedOuter.depth S (d+1) T) (s.route.origin v))) size s.rows.site
        (FieldExport.mergedEdges p hp s.rows.edge) finProdFinEquiv.toEmbedding B (src.eval y) ∧
      RoutingISA.Runs pub mac GeometryAdvice.reconstruct bank mem es after result ∧ traceCost es ≤ clock ∧
      RoutingOutputs.Image B original id (src.eval y) dest (readings result) ∧
      (∀ i : Fin o, result (dest+((sh).edges+p.slots)*3+
        RoutingOutputs.count ((sh).edges+p.slots) C ((fan S)^T*tileN) ((R+1)*tileN)+i.val) =
        DiagonalResidueRAM.word native (ParseBatchSort.value fun j => rest.eval (src.eval y) (.inl (i,j)))) ∧
      ∀ a < fresh, result a = mem a := by
  intro s N host p hp original F B src hist y emit size covers run
  have named (z : Fin ((fan S)^T) × Fin tileN) : (s.rows.site (N.attach z)).val = off z.1+z.2.val :=
    compiledRepeated_gridRow compiled leaf grid T le_rfl q z
  have orig (z : Fin ((fan S)^T) × Fin tileN) : original (finProdFinEquiv z) = s.rows.site (N.attach z) :=
    originalPin_value positive off z _ (named z).symm
  have labels := attached_name G Fintype.card_pos count N s.rows.site off named
  have copiesPos : 0<copies := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at count; omega)
  have blockFit : block < 2^w := (Nat.le_mul_of_pos_left _ copiesPos).trans_lt pw
  exact ⟨orig,Machine.checked_sewn_image compiled.machine leaf base x baseValue number vf cf pw hb hw ord fits word
    off aux q selected p hp blockFit (groupedLane G tileN Fintype.card_pos ((fan S)^T) copies count)
    (attachedName off copies) original rest (fun z => (named z).symm) size covers host
    (fun u i hi => (labels u i hi).trans (by rfl)) run⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalBottomSeedLaneRead

/-! # Recovering original fine input bits from the actual retained public input

The supplied region at a bottom site reads copy-major cable slices and the
grouped lane of every attached fine port. The transport from the canonical
public grid to the routed verifier preserves these individual coordinates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PowerInput

open Crossing

/-- Transport of a full input along an equality of layouts preserves the
assignment and the exterior values, up to their induced type equalities. -/
theorem cast_coordinates {D : ℕ} {P : Type} {bits : P → ℕ} {N M : Network D P bits}
    (h : N=M) (a : PowerInput M) :
    HEq (Eq.mpr (congrArg PowerInput h) a).edges a.edges ∧
      (Eq.mpr (congrArg PowerInput h) a).ports = a.ports := by
  subst M
  exact ⟨HEq.rfl,rfl⟩

end Diagonal.CellEntries.PowerInput

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse CellAddresses BottomGridBank BottomReports Inherited GridBoxes
open GridPlacement Cover TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar Diagonal.CellEntries Diagonal.ExternalSew
open scoped Classical
set_option maxHeartbeats 1800000

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The equality used by the routed seed's actual deck-grid table. -/
noncomputable local instance birthGridEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "Tile₀" => (Fin q → Deck (depth+2))
local notation "tiles" => GridHosts.tileCount q depth
local notation "lane₀" => GridHosts.wiredLane G tiles Fintype.card_pos
local notation "width₀" => (fun _ : Fin tiles => GridHosts.inputBlockWidth r n q depth)
local notation "net₀" => W.routedFine position
local notation "owner₀" => cell position W.route
local notation "packing₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "grouped₀" => W.seedGrouped position
local notation "wired₀" => wiredGrid G q depth order position

variable {copies : ℕ} (a : PowerInput ((wiredGrid G q depth order position).groupedRepeat
      (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) => GridHosts.inputBlockWidth r n q depth) order copies)) (i : Fin copies)

/-- The true bottom-copy pullback gives the indicated slice of every old grid cable. -/
theorem seedCopyInput_edge (e : (W.seedGrid position).Edge) (j : Fin ((W.seedGrid position).width e)) :
    (W.seedCopyInput position a i).edges e j = a.edges e (finProdFinEquiv (i,j)) := by
  let old := PowerInput.groupedCopy (N := wired₀) width₀ lane₀ order i a
  have he : (W.seedCopyInput position a i).edges = old.edges :=
    eq_of_heq (PowerInput.cast_coordinates (W.seedGrid_eq position) old).1
  exact congrFun (congrFun he e) j

/-- The old fine exterior port recovers its numbered bit in the original
processor's grouped word, inside the selected copy. -/
theorem seedCopyInput_port (p : Fin r × Fin (publicWidth G)) (j : Fin 1) :
    (W.seedCopyInput position a i).ports p j =
      a.ports (lane₀ p).1 (finProdFinEquiv (i,(lane₀ p).2)) := by
  let old := PowerInput.groupedCopy (N := wired₀) width₀ lane₀ order i a
  exact congrFun (congrFun (PowerInput.cast_coordinates (W.seedGrid_eq position) old).2 p) j

variable {ne np qe qa : ℕ} (edges : (W.routedFine position).Edge ↪ Fin ne) (ports : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe) (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

/-- The native compact fine-supply vector, read from its original repeated
public site input, equals all of the true fine verifier's exposed wires and ports. -/
theorem seedCopyInput_fine :
    scalarFine net₀ owner₀ position packing₀ width₀ order lane₀ (W.seedLane_aligned position)
      edges ports channels groups c copies
      (inputWords (BottomRepeat.wide grouped₀ copies) channels groups c (fun e => a.edges e.val) (fun p => a.ports p.val)) i =
    (suppliedWords net₀ owner₀ c edges ports).symm (publicWords owner₀ position packing₀ c
      (fun e => (W.seedCopyInput position a i).edges e.val) (fun p => (W.seedCopyInput position a i).ports p.val)) := by
  have h := copy_supplied_pull net₀ owner₀ position packing₀ width₀ order lane₀ (W.seedLane_aligned position)
    edges ports channels groups c copies i (fun e => a.edges e.val) (fun p => a.ports p.val)
  refine h.trans (congrArg (suppliedWords net₀ owner₀ c edges ports).symm ?_)
  apply congrArg₂ (publicWords owner₀ position packing₀ c)
  · funext e j
    exact (W.seedCopyInput_edge position a i e.val j).symm
  · funext p j
    exact (W.seedCopyInput_port position a i p.val j).symm

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end
