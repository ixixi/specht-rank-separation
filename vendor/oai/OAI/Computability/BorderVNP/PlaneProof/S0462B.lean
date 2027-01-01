module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0455B
public import OAI.Computability.BorderVNP.PlaneProof.S0282
public import OAI.Computability.BorderVNP.PlaneProof.S0283
public import OAI.Computability.BorderVNP.PlaneProof.S0451
public import OAI.Computability.BorderVNP.PlaneProof.S0131
public import OAI.Computability.BorderVNP.PlaneProof.S0456
public import OAI.Computability.BorderVNP.PlaneProof.S0417B
public import OAI.Computability.BorderVNP.PlaneProof.S0410B
public import OAI.Computability.BorderVNP.PlaneProof.S0435B
public import OAI.Computability.BorderVNP.PlaneProof.S0254

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeRoutePackedDemands

/-! # One ordered compacted demand list from the actual private and live geometry on every team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA
open scoped Classical

/-- Genuine geometry images of the same packed network yield one common list of data demands.
The selected memories and the locations of their placement tables may vary by team. Only
positive-width records contribute to the physical list. -/
theorem packed_exterior_directory {K s m n C d k b W : ℕ} {T : Type*} (ref : T) {P : Type*} [Fintype P] {bits : P → ℕ}
    {σ : Type*} [Fintype σ] (D : Directory.Layout) (N : Network K P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : T → Fields s m n C d k b σ) (x : T → σ → Bool)
    (net : ∀ u, Represents N cell aux siteID edgeID portID (F u) (x u))
    (ids : ∀ u c, ((F u).cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (original : Fin D.entries → N.Site) (live : (Fin D.teams × Fin D.sites) ↪ P)
    (width : ∀ t, bits (live t)=D.block) (bounds : D.DestinationBounds)
    (head origin : T → ℕ) (gap : ℕ) (before after : T → ℕ → ℕ)
    (geometry : ∀ u, Image (F u) (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) (x u) (origin u) (before u))
    (placed : ∀ u, (privateLayout (head u) (origin u) m C D.entries D.description gap).Image (before u) D.entries (after u))
    (room : ∀ u, (privateLayout (head u) (origin u) m C D.entries D.description gap).Fits W (before u)) :
    let pp := fun u => Directory.ISA.placement (after u) (bases (origin u) m C D.entries).privatePairs
    let lp := fun u => Directory.ISA.placement (after u) (bases (origin u) m C D.entries).livePairs
    ∀ u, D.directory (pp u) (lp u) = D.directory (pp ref) (lp ref) := by
  intro pp lp u
  let place (t : T) := (geometry t).networkPlacement N cell aux siteID edgeID portID
    (F t) (net t) (ids t) fit D original live width (head t) (origin t) gap (before t) (after t) (placed t) (room t)
  exact (place u).directory_eq (place ref) (fun _ => rfl) bounds

/-- Reading the canonical directory from team zero. -/
theorem packed_common_directory {R K s m n C d k b W : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {σ : Type*} [Fintype σ] (D : Directory.Layout) (N : Network K P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fin (R+1) → Fields s m n C d k b σ) (x : Fin (R+1) → σ → Bool)
    (net : ∀ u, Represents N cell aux siteID edgeID portID (F u) (x u))
    (ids : ∀ u c, ((F u).cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (original : Fin D.entries → N.Site) (live : (Fin D.teams × Fin D.sites) ↪ P)
    (width : ∀ t, bits (live t)=D.block) (bounds : D.DestinationBounds)
    (head origin : Fin (R+1) → ℕ) (gap : ℕ) (before after : Fin (R+1) → ℕ → ℕ)
    (geometry : ∀ u, Image (F u) (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) (x u) (origin u) (before u))
    (placed : ∀ u, (privateLayout (head u) (origin u) m C D.entries D.description gap).Image (before u) D.entries (after u))
    (room : ∀ u, (privateLayout (head u) (origin u) m C D.entries D.description gap).Fits W (before u)) :
    let pp := fun u => Directory.ISA.placement (after u) (bases (origin u) m C D.entries).privatePairs
    let lp := fun u => Directory.ISA.placement (after u) (bases (origin u) m C D.entries).livePairs
    ∀ u, D.directory (pp u) (lp u) = D.directory (pp 0) (lp 0) :=
  packed_exterior_directory 0 D N cell aux siteID edgeID portID F x net ids fit original live width bounds
    head origin gap before after geometry placed room

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeReaderClock

/-! # The true lead-reader clock on the selected Fourier chart -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator
open scoped Classical BigOperators
variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
variable {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
variable [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E] {teams r multBits tally W pin : ℕ}
local notation "h" => pairedTableParameters (k+1) s
local notation "query" => Board.Physical h pin tally (G.Entry ⊕ ι)
local notation "guess" reader => Guess (Fin h) (ChosenReader.gridRank reader) (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)

/-- Actual gate, word, query and binary-guess counts bound both native staging and the subsequent
matrix reader. The charged team-number guard costs six more ordinary instructions. -/
theorem ChosenReader.stagedTicks_le (reader : ChosenReader chart teams r multBits tally W pin) :
    prepareTicks (Fintype.card query) reader.gates W + ticks reader.gates (Fintype.card (guess reader)) ≤ reader.charge := by
  let x : ReaderSizes := ⟨h,adviceGateBudget (2*(k+1)) k s,Fintype.card (G.Entry ⊕ ι),multBits,pin,tally,
    Module.finrank (ZMod R.p) chart.E,reader.gridRank,W,R.p,R.p^reader.power,chart.pinRadius teams r,
    (R.p^reader.power-1)*chart.degreeSum,reader.gridCard⟩
  have hp : Fintype.card query = x.publicBits := by simp [Board.Physical,ReaderSizes.publicBits,x]
  have hg : Fintype.card (guess reader) = x.guessBits := by
    simp [ReaderSizes.guessBits,ResidueEntryBudget.guessWidth,x]
  let B := x.publicBits + x.guessBits + reader.gates + W
  have ht := staged_ticks_le (B := B) (u := Fintype.card query) (v := Fintype.card (guess reader))
    (k := reader.gates) (w := W) (by dsimp [B]; omega) (by dsimp [B]; omega)
    (by dsimp [B]; omega) (by dsimp [B]; omega)
  change _ ≤ x.stagedCharge reader.gates
  apply ht.trans
  dsimp only [ReaderSizes.stagedCharge,B]
  change _ ≤ _ + 128*(x.publicBits+x.guessBits+reader.gates+W+1)^2
  omega

/-- All returning true lead-reader traces fit this chart's advertised reader charge. For a
nonlead team only the guard runs. On the lead team the circuit and every query word are read
from the delivered packet, pin and serialized exponent addresses. -/
theorem ChosenReader.leadTicks_le (reader : ChosenReader chart teams r multBits tally W pin)
    (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (mem : Memory W)
    (base start dense row col totals : ℕ) (extension : Fin 81 → Word W)
    (fit : mem (pub 0).val = 0 →
      DiagonalResidueRAM.Layout base start dense (sourceAddress row col totals ∘ (Fintype.equivFin query).symm)
        (Fintype.card (guess reader)) reader.gates W ∧
      (pub 0).val+30 < 2^W ∧ packFrame pub mem dense start (6+3*reader.gates+Fintype.card query) ∧
      DiagonalTallyBits.WordsAt mem dense ((reader.nativePacket base start row col totals extension).entry.map wordBits) ∧
      ∃ x : Fin (Fintype.card query) → Bool, ∀ i,
        mem (sourceAddress row col totals ((Fintype.equivFin query).symm i)) = wordBit W (x i))
    (z : Returns leadEntry pub mac bank mem) : traceCost z.val.1 ≤ 7+reader.charge := by
  by_cases team : mem (pub 0).val = 0
  · obtain ⟨layout,room,frame,payload,x,values⟩ := fit team
    let circuit := typedCircuit query (guess reader) reader.circuit
    obtain ⟨_,_,_,cost,_⟩ := lead_zero_ticks pub mac bank mem base start dense
      (sourceAddress row col totals ∘ (Fintype.equivFin query).symm) circuit x layout room frame payload values team z.property
    rw [cost]
    have ht := reader.stagedTicks_le
    omega
  · have ht := (lead_other_ticks team z.property).1
    omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReturningOperands

/-! # Extracting the local sum bound from the aligned tally evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyScatter DiagonalTallyMaterialize
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0239 (supplied_ptr_bound)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0216 (supplied_fits)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0252 (supplied_unchanged)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0183 (resident_congr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0108 (recordsAt_congr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0157 (seq_tail)

/-- The actual operand descriptors and the genuine returning bytecode imply the
natural sum bound at every local coordinate. The supplied common claims and the
values of the verified polynomial are immaterial for this implication. -/
theorem Arena.guards_of_evaluate {w : ℕ} (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (p : ℕ)
    (fit : a.Fits w (pub 0).val) (resident : a.frame.resident pub m) (ptr : (m ((pub 0).val+44)).val=p)
    (source : supplied m a.fresh p os) (count : os.length=a.count) {es t mt}
    (run : Runs pub mac evaluateTallies s m es t mt) :
    (∀ o ∈ os, o.pair.1<a.dim) ∧ ∀ c<a.dim, a.localRow os c<2^w := by
  have room : a.fresh+2*a.count<2^w := fit.frameFit.2.2.1
  have lo := fit.dir
  have pi : p<2^w := ptr ▸ (m ((pub 0).val+44)).isLt
  have frame : frameAt pub m p a.fresh os.length := ⟨ptr,resident.2.2.1,resident.2.2.2.1.trans count.symm⟩
  obtain ⟨_,v,material,_,_,_⟩ := materialize_runs pub mac s m os p a.fresh a.fresh frame source le_rfl
    (by omega) (supplied_ptr_bound m _ _ os source pi (by omega)) (count ▸ room)
  have stored := resident_congr a.frame pub m (storeAll m a.fresh os) resident
    (fun j _ hj => storeAll_before m a.fresh j os (by omega))
  obtain ⟨_,u,clearRun,_⟩ := clear_runs pub mac v (storeAll m a.fresh os) a.frame stored fit.frameFit
  let initial := a.initialized m os
  have init := resident_congr a.frame pub m initial resident (fun j _ hj => a.initialized_before m os j (by omega))
  obtain ⟨_,rest⟩ := seq_tail (material.seq clearRun) (by decide) run
  obtain ⟨_,_,_,_,_,stages,_⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,z,setup,_,loaded⟩ := scatterSetup_runs pub mac initial u a.frame init fit.frameFit
  obtain ⟨_,other⟩ := seq_tail setup (by decide) stages
  obtain ⟨_,_,_,_,_,scatter,_⟩ := Runs.seq_iff.mp other
  have physical := storeAll_recordsAt m a.fresh os (supplied_fits m _ p os source)
  have recs : RecordsAt initial a.fresh (os.map Operand.pair) := recordsAt_congr _ initial _ _ physical (by
    intro j _ hj
    simp only [List.length_map,count] at hj
    have before : j<a.frame.localBase := hj
    simp [initial,Arena.initialized,cleared,Nat.not_le_of_lt before])
  obtain ⟨coords,accepted⟩ := scatter_return_guards (os.map Operand.pair) loaded
    (by simp only [List.length_map,count,Arena.frame]) (fun i _ => Or.inr (Nat.le_add_right _ i)) recs scatter
  refine ⟨fun o mem => coords o.pair (List.mem_map.mpr ⟨o,mem,rfl⟩),?_⟩
  intro c _
  exact (Nat.le_add_left _ _).trans_lt (accepted (a.frame.localBase+c))

/-- On the aligned post-operand state, the actual guard supplies every local
counter bound without any information about the other teams' private choices. -/
theorem Arena.guards_of_aligned {w : ℕ} (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (p : ℕ)
    (seed : a.alignedSeed pub m p) (fit : a.Fits w (pub 0).val) (frame : (pub 0).val+101<2^w)
    (ops : supplied m a.fresh p os)
    (sep : ∀ j, operandReads p os j → outsidePointers (pub 0).val j ∧ j≠(pub 0).val+34)
    (count : os.length=a.count) {es t mt}
    (run : Runs pub mac alignedAllocateAndEvaluate s m es t mt) :
    (∀ o ∈ os, o.pair.1<a.dim) ∧ ∀ c<a.dim, a.localRow os c<2^w := by
  obtain ⟨_,u,mu,align,_,image,_⟩ := alignTallies_runs pub mac s m _ _ seed.2.1 seed.2.2.1
    (by omega) (Nat.le_add_left _ _)
  change readings mu=Function.update (readings m) ((pub 0).val+34) (a.fresh+2*a.count-2*a.count) at image
  rw [Nat.add_sub_cancel] at image
  obtain ⟨_,rest⟩ := seq_tail align (by decide) run
  obtain ⟨_,q,mq,alloc,_,written,dir,_,ptr⟩ := allocateTallies_runs a pub mac u mu p
    (a.seed_after_align pub m mu p seed image) fit frame
  obtain ⟨_,ev⟩ := seq_tail alloc (by decide) rest
  refine a.guards_of_evaluate pub mac q mq os p fit dir ptr ?_ count ev
  apply supplied_unchanged m mq p a.fresh os ops
  intro j hj
  have away := sep j hj
  apply Fin.ext
  change readings mq j=readings m j
  rw [written,a.installed_outside _ _ _ _ away.1,image,Function.update_of_ne away.2]

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedSewnProgramLoad

/-! # The private sorted cell load on the selected signed exterior wiring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch Inherited Inherited.WorkWords PhysicalEpochs CellAddresses
open BorderVNP.Epoch.Round
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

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
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)
    {np : ℕ} (oldPort : (Fin ((fan S)^T) × Fin (GridHosts.tileCount axes gridDepth)) ↪ Fin np)
    (hp : (fieldSewParams G axes gridDepth).Valid) (q : (packHistory bottom M.epoch T).Index)

local notation "state" => Subtype.val (ProfileSum.term (packHistory bottom (Machine.epoch M) T) q)
local notation "network" => Pack.layout (flattenPack T (EnrichedOuter.State.pack state))
local notation "sewn" => enrichedSewnLayout G axes gridDepth order position count M bottom installed q
local notation "adapt" => enrichedSewnPrograms G axes gridDepth order position count M bottom installed oldPort hp q

local notation "tiles" => GridHosts.tileCount axes gridDepth
local notation "block" => GridHosts.inputBlockWidth r n axes gridDepth

/-- All immutable row words, guard nodes, factor visits, private work and the
new sewn incidences in this region fit in a fixed multiple of the original
pre-sew region. The fixed multiple includes the new interval guards. -/
theorem enrichedSewn_programLoad (short : block ≤ link) (old : Site.Programs network)
    (test : (network).Site → Prop) :
    let pr := adapt old
    localRecords sewn true pr.fullFields.prior pr.fullFields.payload test ≤
      1042*localRecords network true old.fullFields.prior old.fullFields.payload test := by
  intro pr
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  let room := GridHosts.gridRoom G (show 0 < tiles from Fintype.card_pos)
  let lane := GridHosts.groupedLane G tiles Fintype.card_pos ((fan S)^T) copies count
  let data : RecordData (state).pack.layout := ⟨old.fullFields.prior,old.fullFields.payload⟩
  have stage := SewnField.sewnPrograms_region network lane h.bundle (fun _ : FreeBlock R tiles => block)
    (freeLane hp.block room) h.groupOwner (h.groupAligned hp.block room) (state).rows.edge oldPort
    (FieldExport.mergedEdges (fieldSewParams G axes gridDepth) hp (state).rows.edge) finProdFinEquiv.toEmbedding old test
  have geom := enrichedSewn_records G axes gridDepth order position count M bottom installed hp.block short q true data test
  have inc := region_amount_le network old.fullFields.prior old.fullFields.payload (incoming network)
    (fun v => wireCapacity_le network id v _ _) test
  change localRecords sewn true pr.fullFields.prior pr.fullFields.payload test ≤
    localRecords sewn true old.fullFields.prior old.fullFields.payload test+1035*testedWidth (incoming network) test at stage
  change localRecords sewn true old.fullFields.prior old.fullFields.payload test ≤
    7*localRecords network true old.fullFields.prior old.fullFields.payload test at geom
  exact stage.trans ((Nat.add_le_add geom (Nat.mul_le_mul_left 1035 inc)).trans_eq (by ring))

/-- Both pre- and post-expansion local quantities of the selected cell are
charged against the same propagated mass as the actual signed seed. -/
theorem enrichedSewn_programTile {C : Type} (code : (Epoch.Cube D → Deck (depth S start T+1)) ≃ C)
    (rows : ∀ t ht, (M t ht).F.SiteRows) (number : e.Entry → ℕ) (base : Site.Programs bottom.val.pack.layout)
    (B : ℕ) (cap : SiteCap bottom.val.route base.fullFields true B) (short : block ≤ link)
    (c : C) (ex : Bool) :
    let cell := fun v => code (reduceMove (depth S start T) ((state).route.origin v))
    let pr := adapt (M.terminalPrivatePrograms rows number bottom base q)
    localRecords sewn ex pr.fullFields.prior pr.fullFields.payload (fun v => cell v=c) ≤
      1042*(S.publicProgramFactor^T*B) := by
  intro cell pr
  let old := M.terminalPrivatePrograms rows number bottom base q
  have before := M.terminalPrivatePrograms_fullCap rows number bottom base true B cap q
  have tile : localRecords network true old.fullFields.prior old.fullFields.payload (fun v => cell v=c) ≤
      S.publicProgramFactor^T*B := by
    have eq : (fun v : (network).Site => cell v=c) = fun v => reduceMove (depth S start T) ((state).route.origin v)=code.symm c := by
      funext v
      exact propext code.eq_symm_apply.symm
    rw [eq]
    exact (Nat.le_add_left _ 1).trans (before (code.symm c))
  exact (localRecords_le_true sewn ex pr.fullFields.prior pr.fullFields.payload _).trans
    ((enrichedSewn_programLoad G axes gridDepth order position count M bottom installed oldPort hp q short old _).trans
      (Nat.mul_le_mul_left 1042 tile))

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeCellScalarRead

/-! # Scalar identifiers counted on a returning assigned signed path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries CellSparse
open scoped Classical

variable {D ns ne np C : ℕ} {P J Param Gadget : Type} [Fintype P]
    {bits' : P → ℕ} (N : Network D P bits') (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    {n d blocks b h K s : ℕ} {Team : Type}
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits')
    {H U : ℕ} (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U) (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N edgeID portID state (tags z) (scalar.toEmbedding.trans Fin.valEmbedding) (carryPred host (birthPredicate slabs mult z)))
    (q : Routed (b:=b) (s:=s) owners) (c : Fin C)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

local notation3 (prettyPrint := false) "number" => scalar.toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "supply" => pathSupply N cell edgeID portID owners slot ports
local notation3 (prettyPrint := false) "size" => placedSize N state
local notation3 (prettyPrint := false) "whereAt" => (fun (_ : Routed (b:=b) (s:=s) owners) j => retainedLocation N state host slabs mult birthWidth j)
local notation3 (prettyPrint := false) "z" => extractBottom N cell siteID size owners slabs mult whereAt q raw
local notation3 (prettyPrint := false) "g" => privateWires N cell size c (raw c)
local notation3 (prettyPrint := false) "a" => privateStaging N cell size c (raw c)
local notation3 (prettyPrint := false) "here" => tagReadAt N cell edgeID portID state host slabs mult owners supply number tags model z q c g
local notation3 (prettyPrint := false) "entry" => (fun v : {v : N.Site // cell v=c} =>
  tags z v.val (localWire N cell edgeID portID owners supply q c g v) (localPort N cell edgeID portID owners supply q c v))

variable (owner : Fin ns → ℕ) (ho : ∀ v,owner (siteID v)=(cell v).val)
    (birthLocal : ∀ v, (state v).birth.Local) (schema : ∀ v, (state v).program.Schema)
    (relative : ∀ v,(state v).program.RelativeBoxes)
local notation3 (prettyPrint := false) "chunks" => fun v : {v : N.Site // cell v=c} => (here v).observations
local notation3 (prettyPrint := false) "current" => rawPath N cell edgeID state owners q raw
local notation3 (prettyPrint := false) "ntags" => numberTables param scalar (tags z)

include ho birthLocal schema relative in
/-- A genuine guarded return supplies both the site order of the native scalar
reports and their exact frequency at each number in the mathematical tagged table.
The private wire and both supplied endpoint words are read from this same routed path. -/
theorem scalarRows_of_guarded (reports : List (List ℕ)) (out : List (Bool × Option ℕ))
    (guarded : (FinalCell.directory owner N (fun v => (cell v).val) siteID edgeID portID
      (fun v => (state v).program) c.val reports).guardedObservations
      (lookup (bank N cell c size g a (supply q c))) = some out) :
    (List.ofFn (NativeLedger.cellSiteOrder cell siteID owner ho c)).flatMap chunks = out ∧
      ∀ (v : {v : N.Site // cell v=c}) (j : Fin U), ((chunks v).filterMap Prod.snd).count j.val =
        (counters (ntags v.val (pathEdges slot current v.val) (fun t => ports t.val))).2 j := by
  obtain ⟨flat,nz,_⟩ := (tagged_native_cell_guard N cell siteID edgeID portID state host slabs mult birthWidth
    owners supply number tags model q c raw owner reports ho birthLocal schema relative out).mp guarded
  refine ⟨(NativeLedger.cellSiteOrder_flatMap cell siteID owner ho c chunks).trans flat,?_⟩
  intro v j
  have freq := (here v).count (nz v) (scalar.symm j)
  have eq : number (scalar.symm j) = j.val := congrArg Fin.val (scalar.apply_symm_apply j)
  rw [eq] at freq
  have same := congrArg₂ (tags z v.val) (localWire_path N cell edgeID portID state owners slot ports q raw c v)
    (localPort_path N cell edgeID portID owners slot ports q c v)
  change _ = (counters (numberEntry param scalar (tags z v.val (pathEdges slot current v.val)
    (fun t => ports t.val)))).2 j
  rw [counters_numberEntry,Finsupp.mapDomain_equiv_apply]
  exact freq.trans (congrArg (fun u => (counters u).2 (scalar.symm j)) same)

open DiagonalTallyCellReports
variable (l : ReportLayout)

include ho birthLocal schema relative in
/-- A canonical cell return gives all three per-cell inputs to the signed
finish: the sorted scalar observations, the source count directory, and the
actual reported bits read back by the public writer. -/
theorem returned_scalar_read {w n₀ : ℕ} (src : AssignedCell l) (pass : src.Passing w n₀)
    (report : ReportCell l) (canonical : report.bits=src.spelling) (refs : Fin l.gadgets → ℕ)
    (param : Param ≃ Fin l.parameters) (gadget : Gadget ≃ Fin l.gadgets)
    (ok : ∀ witness, TagModels N edgeID portID state (tags witness) (gadget.toEmbedding.trans Fin.valEmbedding)
      (carryPred host (birthPredicate slabs mult witness)))
    (old : src.initial=FinalCell.directory owner N (fun v => (cell v).val) siteID edgeID portID
      (fun v => (state v).program) c.val src.initial.reportedCounts)
    (initial : src.pre=bank N cell c size g a (supply q c))
    (prefixSize : report.privateWires+report.supplied=src.privateWires+src.boundary.length) :
    ∃ read : NativeLedger.CellRead {v : N.Site // cell v=c} l.gadgets,
      read.directory=src.initial ∧ read.bank=lookup (src.pre++report.bits) ∧
      read.directory.reportedCounts=countFields (report.privateWires+report.supplied) l.gadgets l.countWidth ∧
      (∀ gid j, report.counts gid j=read.bank (report.privateWires+report.supplied+gid.val*l.countWidth+j.val)) ∧
      ∀ v j, ((read.observed v).filterMap Prod.snd).count j.val=
        (counters ((numberTables param gadget (tags z)) v.val (pathEdges slot current v.val)
          (fun t => ports t.val))).2 j := by
  let obs := fun v : {v : N.Site // cell v=c} => (tagReadAt N cell edgeID portID state host slabs mult owners supply
    (gadget.toEmbedding.trans Fin.valEmbedding) tags ok z q c g v).observations
  have guard := pass.seen []
  simp only [List.append_nil] at guard
  rw [initial] at guard
  have native := congrArg (fun dir : Directory => dir.guardedObservations (lookup (bank N cell c size g a (supply q c)))) old
  have facts := scalarRows_of_guarded N cell siteID edgeID portID state host slabs mult birthWidth owners slot ports
    param gadget tags ok q c raw owner ho birthLocal schema relative src.initial.reportedCounts src.observations
    (native.symm.trans guard)
  have parts := (NativeLedger.cellSiteOrder_flatMap cell siteID owner ho c obs).symm.trans facts.1
  let read := NativeLedger.returnedCellRead cell siteID owner ho c src pass report canonical obs parts refs
  have h := NativeLedger.returnedCellRead_fields cell siteID owner ho c src pass report canonical obs parts refs prefixSize
  exact ⟨read,rfl,rfl,h.1,h.2,facts.2⟩

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end
