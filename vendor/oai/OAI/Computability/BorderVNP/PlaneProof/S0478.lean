module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0440B
public import OAI.Computability.BorderVNP.PlaneProof.S0471
public import OAI.Computability.BorderVNP.PlaneProof.S0468
public import OAI.Computability.BorderVNP.PlaneProof.S0469B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedCanonicalPrefix

/-! # The honest public group prefix at the rounded physical epoch parameters -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open VPVNP.BurstRAM Crossing Physical MeanChoice LabelIndex TeamScales Filter
open RoutingISA RoutingISA.LocalRow RoutingISA.CubeHeaderInstall TeamContraction.JointHeader Tally

universe u v t

/-- The actual canonical seven-stage preparation returns at every sufficiently
large epoch. Its selected memory is reached by real label and cable-interval
code. Its final memory contains the physical chosen coordinate, all true
subtotals, and the actual greedy owners computed from the populated deliveries. -/
theorem PacketFormat.eventually_canonical_groupPrefix {F : Type u} [Field F] {n : ℕ} {η α ξ : ℝ}
    (p : PacketFormat F n η) (hη : 0 < η) (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (hα : 0 < α) (hξ : ξ < α/3) (hgap : 8*α*(n+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ {netDim : ℕ} {P : Type v} {bits : P → ℕ} {Cell : Type}
      [Fintype Cell] [DecidableEq Cell] {A : Type t} [Fintype A] (r R w d blocks : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
      (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs slotWidth off ell : ℕ)
      (G : List Bool) (claims : List (List Bool)) (pad cells cables maxRows cellStride : ℕ)
      (select : Packet n d blocks → Selector n p.K p.h) (reg : Bank w)
      (producer : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (before : Memory w) (dest : ℕ)
      (N : Network netDim P bits) (cell : N.Site → Cell) (recv : A → Cell) (size : A → ℕ) (M : ℕ),
      let X := exterior ξ r k
      let frame := (pub 0).val
      let stat := geometryInputs fresh G.length gates outputs slotWidth w d n blocks p.b p.h p.s
      let a : CubeArena.Layout := ⟨stat,n,p.b,p.h,p.K,p.s,cells,cables,maxRows,R+1,cellStride⟩
      let m := Packing.Directory.ISA.publish before frame dest (producer.directory pp lp)
      let dir := LabelIndex.layout frame (readings m)
      let decl := broadcast p.b p.s select
      let raw := TeamContraction.JointHeader.padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
      let ext := jointFields (a.extension old) fresh G.length gates outputs slotWidth off ell d n blocks p.b p.h p.s
      let i := chosen p.b p.s select
      let wl := weightLayout a frame i.val
      let tl := teamLayout a R
      let clock := (labelPrefixCost frame (readings m)+publicBootCost a f.dst) +
        (minimumCost n+(ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1)))
      ∀ (fit : LabelPrefixFits frame w (readings m)) (cellNum : Cell ≃ Fin dir.cells)
        (edgeOrd : N.CrossingEdge cell ↪ Fin dir.cableCount) (dataOrd : A ↪ Fin dir.deliveryCount),
        RowPlacement (networkRows N cell recv size) (fromTables dir (readings m) fit.endpoints) cellNum
          (edgeOrd.sumMap dataOrd) → PackedLabelBudget N cell recv size ((X*(R+1) : ℕ) : ℝ) M (d^(n+1)) →
        producer.teams = R+1 → producer.processors = r → producer.literal = literal α k →
        0 < producer.fields → 0 < producer.block → producer.fields ≤ 2 →
        producer.entries*producer.description ≤ producer.teams*producer.processors*(producer.literal/2) →
        dir.deliveries = dest → dir.deliveryCount = (producer.directory pp lp).length → frame+9 < dest →
        (∀ j : Fin (producer.directory pp lp).length, ∀ t ∈ (producer.directory pp lp)[j.val].words, t < 2^w) →
        1 ≤ r → (R+1 : ℝ) ≤ (k : ℝ)^(2*α) → d = alphabet α k →
        blocks = blocksFor (X*(R+1) : ℕ) (p.h*p.b) (d^(n+1)) →
        BootPins pub f ext raw m → frame+112 ≤ stat.header → f.dst+raw.length ≤ stat.header →
        0 < d → 0 < blocks → 0 < bankWidth n p.b p.h p.K p.s → a.stop < 2^w →
        readings m (frame+11) = cells → f.teams = R+1 → (old 0).val = X →
        1000000 < 2^w → 1000000*X*(R+1) < 2^w →
        ∃ es mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg m es mid selected ∧
          traceCost es ≤ labelPrefixCost frame (readings m) ∧
          let input := powerHeaderImage a f.dst (readings selected)
          let groupNo := fun g : Fin d => (TeamNative.owner R (wl.weight input) g.val).val
          (∑ j ∈ Finset.range d, wl.weight input j) < 2^w ∧ capacities wl tl X input ∧
          BoundedRun pub mac (groupPrefix n (selectorWidth n p.K p.h)) reg m clock (fun z =>
            ScheduleResult wl tl input z.mem ∧ a.ScannerWords frame f.team i.val groupNo (readings pub) z.mem
              (subtotals itemRow (crossCount p.b p.s select) i) ∧ ∀ x < stat.header, z.mem x = readings m x) := by
  filter_upwards [p.eventually_directory_capacity hη fixed hα hξ hgap] with k caps
  intro netDim P bits Cell _ _ A _ r R w d blocks pub mac f old fresh gates outputs slotWidth off ell G claims pad cells cables maxRows
    cellStride select reg producer pp lp before dest N cell recv size M X frame stat a m dir decl raw ext i wl tl
    clock fit cellNum edgeOrd dataOrd place labelBudget teams proc lit fields block f2 tails pd count floor fitted
    hr hR groups bCount pins primary extent positive bpos stride high cellCount processors budget million scaled
  have valid := broadcast_passes_minimum p.b p.s select
  have ix : readCode (n+1) decl.1 = i.val := by simp [decl,i,broadcast,readCode,writeCode]
  let D : LengthDeclaration n d := (i,fun u j => readCode _ (decl.2 u j))
  have passes : passesLengths p.b p.s select D := by
    apply (passesLengths_iff ..).mpr
    simp [D,decl,i,broadcast,readCode,writeCode]
  obtain ⟨es,mid,selected,ran,ticks,here,low,next⟩ := groupPrefix_of_arena pub f a old fresh gates outputs
    slotWidth off ell mac reg m G claims pad decl R X pins rfl primary extent positive bpos stride high fit
    cellCount processors rfl budget million scaled
  refine ⟨es,mid,selected,ran,ticks,?_⟩
  intro input groupNo
  have check := publicBoot_pinned a old fresh gates outputs slotWidth off ell mac mid G claims pad decl here
    rfl primary extent positive bpos stride high
  obtain ⟨_,bootReg,bootMem,_,_,decoded⟩ := check.complete valid.1
  have mem : readings bootMem = input := decoded.1
  have labelFit : a.alphabet < 2^w := by
    have hd : d ≤ d*d := Nat.le_mul_of_pos_right _ positive
    have growth := Nat.pow_le_pow_left hd (n+1)
    have enough : (d*d)^(n+1) ≤ (d*d)^(n+1)*2*blocks*bankWidth n p.b p.h p.K p.s := by
      calc _ ≤ _*2 := by omega
           _ ≤ _*blocks := Nat.le_mul_of_pos_right _ bpos
           _ ≤ _*bankWidth n p.b p.h p.K p.s := Nat.le_mul_of_pos_right _ stride
    have pk : d^(n+1) ≤ a.packetEnd := growth.trans (enough.trans (Nat.le_add_left ..))
    have b := arenaExtents a
    have si : a.packetEnd+8+a.h ≤ a.powerBase := b.2.1
    change d^(n+1) < 2^w
    omega
  have data := groupImage_pinned pub mac f a old fresh G.length gates outputs slotWidth off ell reg m pins ran fit high
    labelFit cellCount positive i decl (.ofWords bootReg bootMem) decoded
  have preEq : readings (Packing.Directory.ISA.publish before frame dir.deliveries (producer.directory pp lp)) = readings m := by
    rw [pd]
  have selectedCount : readings selected (frame+11) = cells := by
    have base : stat.header ≤ a.publicBase := header_le_publicBase a
    exact (low _ (by omega)).trans cellCount
  have mkFrame (mass : (∑ j ∈ Finset.range wl.groups, wl.weight (readings bootMem) j) < 2^w) :
      CheckedFrame wl tl (readings bootMem) w X := by
    have h := checkedFrame_of_pins pub f a old fresh gates outputs slotWidth off ell mac mid selected G claims pad decl
      R X here rfl primary extent selectedCount processors rfl budget positive bpos stride high million scaled valid.1
    rw [mem] at mass ⊢
    rw [ix] at h
    exact h mass
  have general := @caps netDim P bits Cell _ _ A _ r w wl tl blocks dir producer pp lp frame before N cell recv size cellNum edgeOrd dataOrd M D select
    pub mac bootReg bootMem
  dsimp only at general
  rw [preEq] at general
  have budgetRoom := budgetFits_of_arena a w frame R X rfl primary high million scaled
  have calcCap := general fit.endpoints cellCount.symm positive place labelBudget teams proc lit fields block f2 tails count
    (pd ▸ floor) fitted hr hR groups bCount passes (mem ▸ data) rfl budgetRoom mkFrame
  rw [mem] at calcCap
  refine ⟨calcCap.1,calcCap.2,?_⟩
  have execute := next (fun _ => by rw [ix]; exact calcCap.1)
  rw [ix] at execute
  apply (execute.complete ⟨valid.1,valid.2,calcCap.2⟩).mono le_rfl
  rintro z ⟨scheduled,words,rest⟩
  refine ⟨scheduled,?_,rest⟩
  have wraw : a.ScannerWords frame f.team (readCode (n+1) decl.1) groupNo (readings pub) z.mem
      (fun u j => readCode (a.header.cap+1) (decl.2 u j)) := ix ▸ words
  exact CubeArena.Layout.ScannerWords.of_canonicalBroadcast a select decl rfl rfl wraw

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedPairCapacity

/-! # True selected cable-bin capacity before native reports and task publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pins link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation3 (prettyPrint := false) "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation3 (prettyPrint := false) "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "C" => plan.compiled
local notation3 (prettyPrint := false) "mass" => initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "budget" => boundaryBudget S mass
local notation3 (prettyPrint := false) "word₀" => 60*logWidth r (k+1)
local notation3 (prettyPrint := false) "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local notation3 (prettyPrint := false) "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation3 (prettyPrint := false) "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "baseProg" => Boundary.wiredSeedStatePrograms S W position code sites edges ports copies table words
local notation3 (prettyPrint := false) "source" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf rfl
local notation3 (prettyPrint := false) "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "rows" => (C).privateSiteRows key seeds
local notation3 (prettyPrint := false) "oldPorts" => privatePorts S key
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
local notation3 (prettyPrint := false) "lastProgs" => (C).machine.terminalPrivatePrograms rows (num ∘ pos) leaf baseProg q
local notation3 (prettyPrint := false) "programs" => enrichedSewnPrograms G₁ axes d order position count M leaf rfl (Flat.portRows T (oldPorts T))
  hp q lastProgs
local notation3 (prettyPrint := false) "slabs" => fun j : Fin ((fan S)^T) × (Fin axes → Deck (d+2)) => W.seedSlab position code sites edges ports j.2
local notation3 (prettyPrint := false) "hidden" => W.bottomChoicesEquiv position edges slabs (fun _ => rfl)

open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ)

local notation3 (prettyPrint := false) "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local notation3 (prettyPrint := false) "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((lastState).route.origin v))
local notation3 (prettyPrint := false) "edge" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local notation3 (prettyPrint := false) "port" => (finProdFinEquiv.toEmbedding : FreeBlock R tiles ↪ Fin ((R+1)*tiles))
local notation3 (prettyPrint := false) "original" => originalDescriptionRows M leaf q deliveries rfl order
local notation3 (prettyPrint := false) "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local notation3 (prettyPrint := false) "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q
local notation3 (prettyPrint := false) "allRows" => calibrated G₀ lit order position W code sites edges ports table words good
local notation3 (prettyPrint := false) "rowBudget" => (allRows).choose_spec q number edge port gap
local notation3 (prettyPrint := false) "demandRows" => RoutingOutputs.NativeDemands.rows net cell edge port deliveries original live gap
local notation3 (prettyPrint := false) "recv" => RoutingOutputs.NativeDemands.receiver net cell edge port deliveries original live gap (allRows).choose
local notation3 (prettyPrint := false) "weight" => fun z : Fin (demandRows).length => (demandRows)[z.val].width

local notation3 (prettyPrint := false) "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

open BorderVNP.Cube.Physical in
/-- Each original ordered pair of product labels fits its physical block
reservation on the selected network, in the actual signed cable order. -/
theorem signedCore_pairCapacity :
    ∀ pair, load (cablePair (cableOrder net (B).cell (B).edgeID) (crossSrc net (B).cell)
      (crossDst net (B).cell) (packed).label) (crossWidth net (B).cell ∘ (cableOrder net (B).cell (B).edgeID).symm) pair
      ≤ (packed).blocks*(cube.h*cube.b) := by
  intro pair
  exact load_le_blocks (cableOrder net cell edge) (crossSrc net cell) (crossDst net cell) (crossWidth net cell)
    _ (fun e => e.property) (Nat.cast_nonneg _) cube.block_pos (pow_pos hd _)
    (meanPackedLoads net cell recv weight (List.finRange cells) (List.nodup_finRange cells) (by ext; simp)
      cube.pred _ hd (rowBudget)).1 pair

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
