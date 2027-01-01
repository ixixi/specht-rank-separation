module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0436
public import OAI.Computability.BorderVNP.PlaneProof.S0483B
public import OAI.Computability.BorderVNP.PlaneProof.S0472
public import OAI.Computability.BorderVNP.PlaneProof.S0455B
public import OAI.Computability.BorderVNP.PlaneProof.S0442
public import OAI.Computability.BorderVNP.PlaneProof.S0410B
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part10
public import OAI.Computability.BorderVNP.PlaneProof.S0484
public import OAI.Computability.BorderVNP.PlaneProof.S0396
public import OAI.Computability.BorderVNP.PlaneProof.S0439
public import OAI.Computability.BorderVNP.PlaneProof.S0429
public import OAI.Computability.BorderVNP.PlaneProof.S0423B
public import OAI.Computability.BorderVNP.PlaneProof.S0480B
public import OAI.Computability.BorderVNP.PlaneProof.S0364
public import OAI.Computability.BorderVNP.PlaneProof.S0430B
public import OAI.Computability.BorderVNP.PlaneProof.S0479
public import OAI.Computability.BorderVNP.PlaneProof.S0439B
public import OAI.Computability.BorderVNP.PlaneProof.S0445B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNativeImage

/-! # Complete record readback on the genuine selected, measured inner node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.DirectoryCircuit Packing.CellAddressCircuit
open Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000

private theorem keepPins_image {I R B V : Type} {fi : Fintype I} {w : ℕ} {f₁ f₂ : Fintype (Pins R B w)}
    {raw : @Frame I (Pins R B w) fi f₁} {schema : Schema R B} {x : I → Bool} {key : V ↪ ℕ} {program : V → Site}
    (image : schema.Image (@Frame.eval I _ fi f₁ raw x) key program) :
    schema.Image (@Frame.eval I _ fi f₂ (keepPins raw (fun z => z)) x) key program := by
  rw [keepPins_eval]
  exact image

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (S : Format) (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
local notation3 (prettyPrint := false) "A" i => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
  (path.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "geo" j => path.StatePins last high V E w j
local notation3 (prettyPrint := false) "ww" j => WithWidths (geo j) (V j) w
local notation3 (prettyPrint := false) "child" => S.Output (geo i.val) (V i.val) w w
local notation3 (prettyPrint := false) "input" => ((Fin k × child) ⊕ Words (A i) e.count w)
local notation3 (prettyPrint := false) "O" => r.operands i
local notation3 (prettyPrint := false) "ctx" => Shared.Context input (O).Pin (ww (i.val+1)) (k*E i.val) w
local notation3 (prettyPrint := false) "oldHeader" => header.nested k V i.val
local notation3 (prettyPrint := false) "nextHeader" => (oldHeader).parallel k (V i.val)
variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (edgeRect : ∀ j : Fin b,E (j.val+1)=edgeCapacity e (k*E j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)
variable (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)
    (y : Fin k → S.Output (path.StatePins last high V E w i.val) (V i.val) w w → Bool) (next : Frame
      ((Fin k × S.Output (path.StatePins last high V E w i.val) (V i.val) w w) ⊕
        Words (ProgramSchemas.Seeds path last high i) e.count w)
      (WithWidths (path.StatePins last high V E w (i.val+1)) (V (i.val+1)) w ⊕ Unit))
    (names : ∀ j : Fin b, ProgramSchemas.Seeds path last high j → ℕ) (position : e.Entry → ℕ)
    (bound : ℕ → ℕ) (previous : ∀ j, Read header leaf bound i.val S (c j) (old j) (y j))
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "p" => raw (fun j => (c j).val.placed)
local notation3 (prettyPrint := false) "site" => parallelName (fun j => (c j).val.names.sites)
local notation3 (prettyPrint := false) "slot" => (st).slot.trans (finCongr (r.installed i c).capacity).toEmbedding
local notation3 (prettyPrint := false) "port" => Parallel.nestedPorts k leaf (i.val+1)
local notation3 (prettyPrint := false) "words" => (fun z : Fin k × geo i.val => (c z.1).val.words z.2)
local notation3 (prettyPrint := false) "basePin" => geoPin (path := path) (last := last) (high := high)
  (V := V) (E := E) (w := w) (k := k) i S

local notation3 (prettyPrint := false) "a₀" => assignment r i S c q y
local notation3 (prettyPrint := false) "x" => (sourceWith r i S next).eval a₀
local notation3 (prettyPrint := false) "current" => r.program.advance i c q
local notation3 (prettyPrint := false) "pr" => r.program.savePrivatePrograms r.saveNames (r.privateSiteRows leaf names)
  position i c q old
local notation3 (prettyPrint := false) "result" => nodeWith r i S header leaf rect edgeRect fits hm next
local notation3 (prettyPrint := false) "format₁" => ProgramSchemas.innerRound path last high k E np w i S
local notation3 (prettyPrint := false) "sID" => siteRows e (st).input site (r.directorySeed i).toEmbedding
local notation3 (prettyPrint := false) "geom" => (nodes i).eval (Sum.elim words (NamedReceipt.word (st) (r.fits i c) q)) ∘ Sum.inl
local notation3 (prettyPrint := false) "factor" => (path.pattern i).record
local notation3 (prettyPrint := false) "T" => bound i.val
local notation3 (prettyPrint := false) "M" => InheritedBank.loadMultiplier e*factor*k*T
local notation3 (prettyPrint := false) "U" => (measured_population_cap (I := Cube D) (B := (path.pattern i).bins.Bin) e H).choose*(factor*k*T)

attribute [local irreducible] FrozenTape.Node.frame FrozenTape.Node.schema keepPins selectedPass carryFrame
  VPVNP.VerifierNetwork.Frame.eval roundSites siteRows

include previous in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The returned program's full sparse tape is installed on its physical site
names, together with the checked geometry, private widths and exact child bank
histories. The shared masked source and the emitted records are actual gates. -/
theorem readWith (base : (PortTable.mk np leaf header).Widths bits w) (positive : 0<T)
    (room : HookTape.sourceRoom e (0,false) M U < 2^w)
    (returned : WidthRead header leaf bound (i.val+1) current pr (next.eval a₀ ∘ Sum.inl)) :
    Read header leaf bound (i.val+1) format₁ current pr ((result).eval a₀ ∘ Sum.inl) := by
  have projections : ((result).eval a₀ ∘ Sum.inl) ∘ Sum.inl = next.eval a₀ ∘ Sum.inl :=
    funext (Shared.install_widths (O) basePin next (emit r i S header leaf rect edgeRect fits hm) a₀)
  constructor
  · rw [projections]
    exact returned
  have read := selected_image r i S header leaf c q old y next bound previous
  obtain ⟨perm,dummy,ready⟩ := r.frozen_ready i c Shared.selected x read
  have incoming := old_endpoints r i S header leaf rect fits c q old y next bound previous base
  have gotCounts := count_words r i S header leaf hm c q old y next bound previous
  have childPin (j : Fin k) (z : ww i.val) : x (Shared.input (.inl (j,.inl z))) = y j (.inl z) :=
    Shared.source_input (O) basePin next a₀ (.inl (j,.inl z))
  have childProof (j : Fin k) : WidthRead header leaf bound i.val (c j) (old j)
      (x ∘ (fun z : ww i.val => Shared.input (.inl (j,.inl z)))) := by
    rw [show (x ∘ (fun z : ww i.val => Shared.input (.inl (j,.inl z)))) = y j ∘ Sum.inl from funext (childPin j)]
    exact (previous j).widths
  obtain ⟨_,hw,he,hi⟩ := frozen_node_widths i c old header leaf bound x
    (fun j z => Shared.input (.inl (j,.inl z))) childProof
  have ends := new_endpoints r i S header leaf rect edgeRect fits c q old y next names position bound previous base returned
  have used := new_occupied r i S header leaf edgeRect c q old y next names position bound returned
  let fit₁ : siteCapacity e (k*V i.val) (Fintype.card (A i)) ≤ 2^w := (rect i).symm.le.trans (fits i)
  let fit₀ : V i.val ≤ 2^w := (Nat.le_mul_of_pos_left _ hk).trans
    (rawFit e (rect i) (fits i))
  let tapePin := fun z : Fin k × FrozenTape.Pins S.Rows S.Payload w => (Shared.input (.inl (z.1,.inr z.2)) : ctx)
  have childTape (j : Fin k) : S.schema.Image (fun z => x (tapePin (j,z))) ((c j).val.names.sites.trans Fin.valEmbedding)
      (fun v => (old j v).program) := by
    rw [show (fun z => x (tapePin (j,z))) = y j ∘ Sum.inr from funext fun z =>
      Shared.source_input (O) basePin next a₀ (.inl (j,.inr z))]
    exact (previous j).tape
  have carryOk := r.carried_tape i c q S.schema fit₀ fit₁ tapePin x old childTape
  have keys := site_keys r i S header rect edgeRect fits c
  have oldKeys : (sID).trans ((Fin.castLEEmb fit₁).trans Fin.valEmbedding) = (sID).trans Fin.valEmbedding :=
    DFunLike.ext _ _ fun _ => rfl
  rw [oldKeys,← keys] at carryOk
  let pass := operands r i S hm
  have clip : InheritedHook.ComputesCuts (m := m) (mapPins Shared.selected (O).pop) (O).code (st).perm pass.cut :=
    perm.symm ▸ pass.clips
  have hp (u) : portUsed (k := k) i leaf u = true ↔ u ∈ Set.range port := decide_eq_true_iff
  let selectedStage : Stage m (path.pattern i).bins.Bin (path.asPath.depth last high (i.val+1))
      (fun j => (c j).val.placed) := st
  have image := selectedStage.frozen_node_fixed (rows := k*E i.val) (sites := k*V i.val) (n := Fintype.card (A i))
    (np := Parallel.nestedCapacity k np (i.val+1)) e q (fun j => (old j).bankFields) (S.schema.parallel k) (r.installed i c).capacity
    (mapPins Shared.selected (O).pop) (mapColumns Shared.selected (O).col) (O).code (r.directorySeed i)
    site port dummy (oldFields r i S header rect fits) (newFields r i S header rect edgeRect fits)
    Shared.literal pass.counts pass.cut (carry r i S rect fits) (oldWord r i S false) (oldWord r i S true)
    (portUsed (k := k) i leaf) (newOccupied r i S edgeRect) (fun z => (old z.1 z.2).program) (names i) position
    hm H hk (r.installed i c).measure.some x (Shared.source_literal (O) basePin next a₀) ready clip incoming ends
    used gotCounts carryOk hw he hi (fun _ => Nat.le_add_right _ _) hp (r.installed i c).records positive
    (fun j => (previous j).widths.capacity) le_rfl le_rfl room
  dsimp only [selectedStage] at image
  rw [keys] at image
  dsimp only [pass,mapColumns] at image
  have final := r.fixed_installed_tape i c q leaf names position old (format₁).schema ((emit r i S header leaf rect edgeRect fits hm).eval x)
    (rect i) (edgeRect i) (by
      unfold emit
      apply keepPins_image
      have schemaEq : (format₁).schema = FrozenTape.Node.schema e (0,false) («A» := A i)
          (S.schema.parallel k) (k*E i.val) (Parallel.nestedCapacity k np (i.val+1)) w := by
        dsimp only [ProgramSchemas.innerRound,Format.round,Format.ofSchema,ProgramSchemas.Seeds]
        exact congrArg (fun ft : Fintype (A i) => @FrozenTape.Node.schema D m K _ e (0,false) (A i) ft _ _
          (S.schema.parallel k) (k*E i.val) (Parallel.nestedCapacity k np (i.val+1)) w) (Subsingleton.elim _ _)
      rw [schemaEq]
      dsimp only [SourcePath.namedView,SourcePath.NamedRun.resultCableRows]
      exact FrozenTape.Node.image_enumeration (l := (operands r i S hm).counts) (r := (operands r i S hm).counts) HEq.rfl image)
  have out : ((result).eval a₀ ∘ Sum.inl) ∘ Sum.inr = (emit r i S header leaf rect edgeRect fits hm).eval x :=
    funext (Shared.install_tape (O) basePin next (emit r i S header leaf rect edgeRect fits hm) a₀)
  rw [out]
  exact final

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenSignedOperandBounds

/-! # Actual record operands of every attained signed cell, including its final incidence bindings -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar EnrichedOuter TeamScales
open Inherited InheritedBank CellAddresses
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies header Q : ℕ} (plan : SeedPlan S n r d T copies header Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {key : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation3 (prettyPrint := false) "leaf" => plan.frozenLeaf G order position W tag sites edges ports table x
local notation3 (prettyPrint := false) "geometry" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "seed" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geometry

local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation "K₀" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "B₀" => initialMass (D:=D) n r d copies header
local notation "key₀" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation "scale₀" => S.publicProgramFactor^T * B₀
local notation "coeff" => (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
local notation "cap₀" => 15*scale₀
local notation "scalar₀" => max (max (max 2 (max copies K₀)) (coeff*(scale₀+1))) (max 1 cap₀)
local notation "B" => boundaryShape S (d+1) T

variable (seeds : ∀ h, ∀ i : Fin S.rounds,
    ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ) {ap C : ℕ} (oldPort : (Fin ((fan S)^T) × Fin (GridHosts.tileCount (Fintype.card (Cube D)) d)) ↪ Fin ap)
    {R t₁ pins₁ ell inner₁ : ℕ} {Wire : Type}
    (G₁ : Wiring R r t₁ pins₁ ell inner₁ n Wire)
    (count : (fan S)^T*copies=R+1)
    (hp : (fieldSewParams G₁ (Fintype.card (Cube D)) d).Valid)
    (code : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin C)
    (hm : 0 < m)

local notation3 (prettyPrint := false) "rows" => plan.compiled.privateSiteRows key₀ seeds
local notation3 (prettyPrint := false) "old" q => (M).terminalPrivatePrograms rows number leaf seed q

include hm in
/-- Every local numeric operand in each original attainable branch's installed
records fits the scalar bound, even on teams where the final route revisits a
cell. The term in padded sites charges the greatest relocated box ordinal. -/
theorem frozen_signed_packet_fields
    (installed : (leaf).val.pack.layout = (wiredGrid G₁ axes d order position).groupedRepeat
      (fun _ : Fin tiles => GridHosts.inputBlockWidth r n axes d) order copies)
    (q : (packHistory leaf (M).epoch T).Index) (dir : Directory.Layout) (room : 0<(B).sites) :
    let actual := ((packHistory leaf (M).epoch T).term q).val
    let net := enrichedSewnLayout G₁ axes d order position count M leaf installed q
    let final := enrichedSewnPrograms G₁ axes d order position count M leaf installed oldPort hp q (old q)
    let loc := fun v => code (reduceMove (EnrichedOuter.depth S (d+1) T) (actual.route.origin v))
    let phys := fun v => (final v).program
    let edge := FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp actual.rows.edge
    (∀ c, guessedSize net loc c+siteSize net loc c (fun v => (phys v).size)+suppliedSize net loc c ≤ cap₀) ∧
      ∀ (owner : Fin (B).sites → ℕ), (∀ v, owner (actual.rows.site v)=(loc v).val) →
        ∀ (c : Fin C) reports, ∀ rec ∈ (FinalCell.directory owner net (fun v => (loc v).val) actual.rows.site
          edge finProdFinEquiv.toEmbedding phys c.val reports).records,
          CellSparse.Packet.RecordFields rec (max cap₀ (B).sites+scalar₀+1) := by
  intro actual net final loc phys edge
  have bank := plan.frozenLeaf_bankCap G order position W tag sites edges ports table x
  have capacity := enrichedSewn_address_capacity G₁ axes d order position count M leaf installed oldPort hp q
    rows number seed code B₀ bank
  have born := (EnrichedOuter.Boundary.wiredSeedStatePrograms_bounds S W position tag sites edges ports copies table geometry 0).2.2
  have scalars (v : net.Site) := plan.compiled.terminalPrivatePrograms_localScalars_of_extent key₀ seeds number leaf
    seed hm B₀ (max 2 (max copies K₀)) bank born q v
  have staged (v : net.Site) : (phys v).ScalarBound scalar₀ := by
    have here : (phys v).ScalarBound (max (max (max 2 (max copies K₀)) (coeff*(scale₀+1)))
        (max 1 (phys v).size)) :=
      SewnField.sewnPrograms_scalarBound _ _ _ _ _ _ _ _ _ _ _ (old q) v (scalars v)
    intro a ha
    exact (here a ha).trans (max_le_max le_rfl (max_le_max le_rfl (capacity.2 v)))
  refine ⟨capacity.1,?_⟩
  intro owner owners c reports rec occurrence
  let publicDir := {dir with sites := tiles, entries := (fan S)^T*tiles}
  have cnt := scheduledBoxes_count publicDir (S:=S) (start:=d+1) (T:=T) rfl number room
  have boxes : (∑ i, (FinalCell.slots actual.rows.site (fun v => (phys v).boxes) i).length) ≤ (B).sites := by
    apply le_trans _ cnt
    apply Finset.sum_le_sum
    intro i _
    have slot := plan.frozen_signed_boxes_resolved G order position W tag sites edges ports table x rows number q dir room i
    exact le_of_eq ((congrArg List.length slot).symm.trans (List.length_map ..))
  have out := FinalCell.packet_recordFields net (fun v => (loc v).val) actual.rows.site edge finProdFinEquiv.toEmbedding
    owner phys owners (fun v => (final v).size) staged boxes c.val reports rec occurrence
  have stack : FinalCell.countBase net (fun v => (loc v).val) phys c.val ≤ cap₀ := by
    let previous := (flattenPack T actual.pack).layout
    let prior := old q
    let test := fun v : previous.Site => (loc v).val = c.val
    have same : test = (fun v : previous.Site => reduceMove (EnrichedOuter.depth S (d+1) T) (actual.route.origin v) = code.symm c) := by
      funext v
      exact propext (Fin.val_inj.trans code.eq_symm_apply.symm)
    have raw := (M).terminalPrivatePrograms_bankCap rows number leaf seed true B₀ bank q
    have mass : localRecords previous true prior.bankFields.prior prior.bankFields.payload test ≤ scale₀ := by
      rw [same]
      exact (Nat.le_add_left _ 1).trans (raw (code.symm c))
    exact (enrichedSewn_region_capacity G₁ axes d order position count M leaf installed oldPort hp q prior
      (fun v => (loc v).val) c.val).trans (Nat.mul_le_mul_left 15 mass)
  exact out.mono (Nat.add_le_add_right (Nat.add_le_add_right (max_le_max stack le_rfl) _) 1)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedControlWordRoom

/-! # Word bounds for all controls of the installed signed task -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace RoutingISA.SignedTaskArena

open DiagonalTallyAllocation

/-- The two starts and the two strides printed by the typed task builder fit
in the area below the post-task buffers whenever a receiving cell exists. -/
private theorem taskWindowBounds (t : Layout) (cells : 0 < t.cube.cells) :
    let a := t.tasks 0 0 0 0
    a.scratch ≤ t.after.start ∧ a.bursts ≤ t.after.start ∧
      a.scratchStride ≤ t.after.start ∧ a.burstStride ≤ t.after.start := by
  have scratch := Nat.le_mul_of_pos_right t.p.scratchStride cells
  have burst := Nat.le_mul_of_pos_right t.p.burstStride cells
  dsimp only [Layout.tasks,TypedTaskBuilder.Layout.windows,Layout.after,TypedTaskBuilder.Layout.windowsEnd]
  omega

/-- The physical end of the residue reader covers even unused post-task buffers. -/
private theorem postRoom (t : Layout) (w u v k : ℕ) : t.after.localBase ≤ t.endAddress w u v k := by
  dsimp only [Layout.endAddress,Layout.entry,DiagonalResidueRAM.gateBase,Layout.valuation,Layout.tallyBits]
  omega

/-- The cell bank and its actual per-cell stride both lie below the reserved
report and typed-task regions. -/
private theorem bankBounds (t : Layout) (cells : 0 < t.cube.cells) :
    t.cube.cellBank ≤ t.before.start ∧ t.cube.cellStride ≤ t.before.start := by
  have stop : t.cube.stop ≤ CubeConstants.arenaEnd t.cube.stop t.id := by
    unfold CubeConstants.arenaEnd CubeConstants.idBase
    omega
  have hi := stop.trans t.constants_le_before
  change t.cube.cellBank+t.cube.cells*t.cube.cellStride ≤ t.before.start at hi
  have h := Nat.le_mul_of_pos_left t.cube.cellStride cells
  omega

/-- All 37 published control words fit the physical machine word. Addresses of
the task, report and fragment banks, and the strides they reserve, are bounded
by the installed reader endpoint. Only the external sort and scanner scalars
require their own width bounds. -/
theorem Layout.controls_word_of_scalars (t : Layout) {w u v k : ℕ}
    (endFits : t.endAddress w u v k < 2^w) (cells : 0 < t.cube.cells)
    (reportCells : 0 < t.p.report.cells) (count : t.p.report.countWidth ≤ w)
    (sorted : t.p.sorted < 2^w) (padded : t.p.padded < 2^w) (stops : t.p.stops < 2^w)
    (payload : t.p.bundlePayload < 2^w) (inverse : t.p.bundleInverse < 2^w)
    (gap : t.p.privateGap < 2^w) (site : t.p.siteWidth < 2^w) (body : t.p.bodyCap < 2^w)
    (i : Fin 37) : t.controls i.val < 2^w := by
  have pre := (t.before_limit_le_endAddress w u v k).trans_lt endFits
  have post := (postRoom t w u v k).trans_lt endFits
  have preStart : t.before.start < 2^w := by
    rw [t.before.footprint] at pre
    omega
  have postStart : t.after.start < 2^w := by
    rw [AfterTasks.localBase,t.after.footprint] at post
    omega
  obtain ⟨scratch,bursts,scratchStride,burstStride⟩ := taskWindowBounds t cells
  obtain ⟨bank,stride⟩ := bankBounds t cells
  unfold Layout.controls
  apply t.fragments.controls_fit _ preStart cells _ i.val i.isLt
  apply t.after.controls_fit reportCells count site body post
  apply t.before.controls_fit t.after rfl reportCells pre post
  intro j _
  split
  all_goals first
    | assumption
    | exact scratch.trans_lt postStart
    | exact bursts.trans_lt postStart
    | exact scratchStride.trans_lt postStart
    | exact burstStride.trans_lt postStart
    | exact bank.trans_lt preStart
    | exact stride.trans_lt preStart
    | exact Nat.two_pow_pos w

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockFinish

/-! # The post-call window on an actual returning signed trace

The tally of one team can return on a noncanonical global guess. The
trace bound uses only this team's checked row, obtained by inverting its
own run. This gives the same uniform finish window prior to proving global
agreement of the common fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM DiagonalTallyRAM DiagonalTallyMaterialize DiagonalTallyCellReports
open BorderVNP.Cube BorderVNP.Cube.Tally

variable {w n b h K s : ℕ}

/-- Physical inputs to the selected-ID writer at the actual private-call return. -/
structure IDInputs (pub : Arg → Word w) (m : Memory w) (id : TableEntry n b h K s → ℕ)
    (f : DiagonalTallyPacketEmit.Frame) (v : Fin f.count → DiagonalTallyPacketEmit.Visit n b h K s)
    (table dst : ℕ) : Prop where
  resident : f.resident (readings pub) (readings m)
  fit : f.Fits (readings m) w (pub 0).val
  recipe : f.recipeAt (readings m) n b h K s
  triples : ∀ i, (v i).tripleAt (readings m) (f.triples+3*i.val)
  banks : ∀ i, VertexAt m (v i).base (v i).selector (v i).vertex (v i).ends (v i).supply
  zero : (m f.zeroAddr).val=0
  one : (m f.oneAddr).val=1
  below : ∀ i, ∀ r ∈ Cube.Tally.recipe (v i).selector (v i).vertex b s,
    r.address (v i).base f.zeroAddr f.oneAddr < f.descriptors
  tableWord : (m ((pub 0).val+47)).val=table
  dstWord : (m ((pub 0).val+71)).val=dst
  deck : ∀ k < 2^argumentWidth n b h K s,
    (m (table+k)).val=idTable (selectorOrder n K h) (vertexOrder _) id k
  tableRoom : table+2^argumentWidth n b h K s ≤ f.descriptors
  apart : f.refs+f.count*f.width ≤ dst
  dstRoom : dst+f.count < 2^w

private theorem aligned_cost (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    {s m es t mt} (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (ready : AlignedAllocationInput a pub m os xs p) (run : Runs pub mac alignedAllocateAndEvaluate s m es t mt) :
    traceCost es ≤ alignTallies.slots+allocateTallies.slots+a.work w os := by
  have matchRow := alignedAllocateAndEvaluate_sound a pub mac s m os xs p ready run
  obtain ⟨e₀,r₀,m₀,align,c₀,image,_⟩ := alignTallies_runs pub mac s m _ _ ready.seed.2.1 ready.seed.2.2.1
    (by have := ready.frameFit; omega) (Nat.le_add_left _ _)
  change readings m₀ = Function.update (readings m) ((pub 0).val+34) (a.fresh+2*a.count-2*a.count) at image
  rw [Nat.add_sub_cancel] at image
  have input := ready.after_align image
  obtain ⟨e₁,r₁,m₁,alloc,c₁,mem,dir,frame,ptr⟩ := allocateTallies_runs a pub mac r₀ m₀ p input.seed input.fit input.frameFit
  have source := a.source_after_allocation pub m₀ m₁ os xs p input.fit mem dir frame ptr input.operands input.operandsDisjoint
    input.broadcastDisjoint input.count input.coords input.sums input.raw input.number input.lengths
  obtain ⟨e₂,r₂,m₂,ev,c₂,_,_⟩ := evaluateTallies_runs a pub mac r₁ m₁ os xs p source matchRow
  have assembled : Runs pub mac alignedAllocateAndEvaluate s m (e₀++(e₁++e₂)) r₂ m₂ := align.seq (alloc.seq ev)
  obtain ⟨eq,_,_⟩ := run.unique_of_deterministic (by decide) assembled
  rw [eq]
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at c₀ c₁ c₂ ⊢
  omega

/-- The ID lookup, cube suffix and aligned tallies incur the explicit
post-call allowance. The source following the suffix is the real native
memory image. No cost or successful global row equality is assumed. -/
theorem finish_traceCost (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (id : TableEntry n b h K s → ℕ) (f : DiagonalTallyPacketEmit.Frame)
    (visits : Fin f.count → DiagonalTallyPacketEmit.Visit n b h K s) (table dst demand : ℕ)
    (a : Arena) {l : ReportLayout} (cells : List (ReportCell l)) (q : ReportCursor)
    (sf : DiagonalTallyCubeSuffix.Frame) (same : sf.count=f.count)
    (trueAddr : ℕ) (ids : Fin sf.count → ℕ) (xs : List (List Bool)) (ptr pubWords powers : ℕ)
    (countFields : cells.length*(l.gadgets+l.gadgets*l.countWidth) ≤ pubWords) (use : teamWeighted cells ≤ powers)
    (s₀ : Bank w) (m : Memory w) (load : IDInputs pub m id f visits table dst)
    (suffix : ∀ mu : Memory w, (∀ i : Fin f.count,(mu (dst+i.val)).val=id ((visits i).entry demand)) →
      (∀ j,j<f.descriptors ∨ dst+f.count≤j → mu j=m j) → sf.resident (pub 0).val (readings mu))
    (dirRoom : (pub 0).val+95<2^w) (rowRoom : sf.start+5*sf.count<2^w) (idRoom : sf.ids+sf.count<2^w)
    (ready : ∀ mu mv : Memory w, (∀ i : Fin f.count,(mu (dst+i.val)).val=id ((visits i).entry demand)) →
      (∀ j,j<f.descriptors ∨ dst+f.count≤j → mu j=m j) →
      readings mv=sf.image (pub 0).val (readings mu) →
      AlignedAllocationInput a pub mv (cellOperands cells q++sf.packetOperands (pub 0).val trueAddr ids) xs ptr)
    {es t mt} (run : Runs pub mac (finishExpansion signedOccurrences) s₀ m es t mt) :
    traceCost es ≤ packetIDTicks f.count f.width+
      (64*(pubWords+powers+f.count)+512*(a.teams+1)*(a.dim+1)*(w+1)) := by
  obtain ⟨_,_,es₀,es₁,rfl,rOcc,rComp⟩ := Runs.seq_iff.mp run
  obtain ⟨u,mu,ei,er,rfl,rID,rNext⟩ := Runs.seq_iff.mp rOcc
  obtain ⟨v,mv,esf,ea,rfl,rSuffix,rAlign⟩ := Runs.seq_iff.mp rNext
  obtain ⟨ys,uy,my,found,bid,values,keep,_⟩ := DiagonalTallyPacketEmit.producePacketIDs_runs_separated pub mac s₀ m
    f visits id table dst demand load.resident load.fit load.recipe load.triples load.banks load.zero load.one
    load.below load.tableWord load.dstWord load.deck load.tableRoom load.apart load.dstRoom
  obtain ⟨he,hu,hm⟩ := found.unique_of_deterministic (by decide) rID
  subst ys
  subst uy
  subst my
  obtain ⟨zs,vz,mz,store,bsuf,image,_⟩ := DiagonalTallyCubeSuffix.appendCubeOperands_runs sf pub mac u mu
    (suffix mu values keep) dirRoom rowRoom idRoom
  obtain ⟨hz,hv,hmem⟩ := store.unique_of_deterministic (by decide) rSuffix
  subst zs
  subst vz
  subst mz
  have source := ready mu mv values keep image
  have joined := alignedAllocateAndEvaluate_iff_finish.mpr (rAlign.seq rComp)
  have ba := aligned_cost a pub mac _ _ ptr source joined
  have sparse := alignedWork_le a cells q sf.count
    (fun i => packetOperand sf.parameters (sf.ids+i.val) sf.zeroAddr ((pub 0).val+82) trueAddr (ids i))
    (fun _ => rfl) pubWords powers w countFields use source.count.symm source.fit.width
  change _ ≤ 64*(pubWords+powers+sf.count)+512*(a.teams+1)*(a.dim+1)*(w+1) at sparse
  have c := ba.trans sparse
  rw [same] at c bsuf
  unfold packetIDTicks
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at bid bsuf c ⊢
  omega

/-- The explicit native finish charge is at most its length-only phase
allowance when the reported vertex count comes from the owned row traversal. -/
theorem finish_window {n b h K s width pubWords powers vertices units teams dim w : ℕ}
    (positive : 1 ≤ units)
    (visited : vertices ≤ TeamRowClock.physicalCoefficient n b h K s*units) :
    packetIDTicks vertices width+(64*(pubWords+powers+vertices)+512*(teams+1)*(dim+1)*(w+1)) ≤
      cubeCoefficient n b h K s width*units+
        64*(pubWords+powers+TeamRowClock.physicalCoefficient n b h K s*units)+512*(teams+1)*(dim+1)*(w+1) := by
  have q := packetID_window n b h K s width vertices units positive visited
  omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end
