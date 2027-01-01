module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0487B
public import OAI.Computability.BorderVNP.PlaneProof.S0363
public import OAI.Computability.BorderVNP.PlaneProof.S0488
public import OAI.Computability.BorderVNP.PlaneProof.S0433
public import OAI.Computability.BorderVNP.PlaneProof.S0488B
public import OAI.Computability.BorderVNP.PlaneProof.S0237
public import OAI.Computability.BorderVNP.PlaneProof.S0486
public import OAI.Computability.BorderVNP.PlaneProof.S0406

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorMergedHostScore

/-! # The post-splice native host product at the routed physical cell inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.Inherited FiniteDiagonal FiniteDiagonal.CellTrace BorderVNP.Cube BorderVNP.Cube.Physical
open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket.Supplement TeamRAM
open scoped Classical BigOperators

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (bank : Ports bits) (z : V.Public R)
  (u : Fin (R+1)) (digits : ℕ) (rows : List Reports.Row)
  (order : Fin rows.length ≃ {c : L.Cell // V.cellOwner R z c = u})
  {Orig : Type} {w : ℕ} (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (owned : ℕ → Batch.Owned Orig)
  (supplied : ℕ → List Bool) (claim : ℕ → Fin (Fintype.card F) → Fin digits → Bool)

private noncomputable abbrev X := Reports.inputs l raw owned supplied (fun _ => digits) claim
local notation "site₀" i => rowSite V R z u rows order i
local notation "input₀" i => rowInput V R bank z u rows order i

/-- The true placed typed input and the merged validator coincide, from the
original sparse geometry fields, the delivered boundary order and the
same scalar report stream that the checker and scalar macro share. -/
theorem placed_validator {i : Fin rows.length}
    (geometry : (owned i.val).placed.directory = Placement.packet N L.cell (order i).val
      V.siteID S.edgeID S.portID S.site (Reports.fields (site₀ i).size (Fintype.card F) digits))
    (work : (owned i.val).placed.privateWires=(site₀ i).work)
    (external : (owned i.val).placed.external=supplied i.val++FiniteScalarRounds.stream F (claim i.val))
    (delivered : supplied i.val=List.ofFn (input₀ i)) :
    TypedBatch.cellInput (owned i.val).placed = validator (site₀ i) digits (input₀ i) (claim i.val) := by
  rw [← report_directory N L.cell (order i).val V.siteID S.edgeID S.portID S.site] at geometry
  unfold TypedBatch.cellInput validator
  rw [geometry,work,external,delivered]
  rfl

/-- Each actual native owned-row contribution is the physical merged row
score on its true public endpoints and chronological field-report matrix. -/
theorem hostFactor_rowScore (pub : Arg → Word w) (m : Memory w) (published : readings m=l.published raw)
    (apart : Reports.MetaOutside l (l.before raw l.cells) owned) {n : ℕ}
    (ready : Cells.Prepared (X digits l raw owned supplied claim) pub
      (Batch.written m (fun j => (owned j).cell) (l.before raw l.cells)) n)
    (count : l.before raw l.cells=rows.length)
    (geometry : ∀ i : Fin rows.length, (owned i.val).placed.directory = Placement.packet N L.cell (order i).val
      V.siteID S.edgeID S.portID S.site (Reports.fields (site₀ i).size (Fintype.card F) digits))
    (work : ∀ i : Fin rows.length, (owned i.val).placed.privateWires=(site₀ i).work)
    (delivered : ∀ i : Fin rows.length, supplied i.val=List.ofFn (input₀ i)) :
    (X digits l raw owned supplied claim).hostFactor pub
      (Batch.written m (fun j => (owned j).cell) (l.before raw l.cells)) =
      ∏ i : Fin rows.length, rowScore V R bank z u digits rows order i (claim i.val) := by
  rw [Reports.hostFactor_after_splice _ _ _ _ _ _ _ _ published apart ready]
  have cast : (∏ i : Fin (l.before raw l.cells), ((TypedBatch.cellInput (owned i.val).placed).weight : F) *
      reportScalar digits (claim i.val)) = ∏ i : Fin rows.length, ((TypedBatch.cellInput (owned i.val).placed).weight : F) *
      reportScalar digits (claim i.val) :=
    (finCongr count).prod_comp (fun i => ((TypedBatch.cellInput (owned i.val).placed).weight : F) * reportScalar digits (claim i.val))
  rw [cast]
  apply Finset.prod_congr rfl
  intro i _
  have data := ready.bank i.val (i.isLt.trans_eq count.symm)
  have hv := placed_validator V R bank z u digits rows order owned supplied claim (geometry i) (work i) data (delivered i)
  rw [hv]
  rfl

end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalSignedClaim

/-! # Inverting an arbitrary common claim at the physical signed native tail -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA
open scoped BigOperators Classical

variable {n d blocks b h K s D B T H U w : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry (Fin H) (Fin U)))
    (x : Ports bits) (pos : Packet n d blocks → TableEntry n b h K s → Fin U)
    (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
    (label : Cell → Label (n+1) d) (team : Fin d → Fin T) (a : Path N cell n d blocks b h K s) (t : Fin T)
    (o : Orders tags words label team a t) (uses : PowerSlot (Fin T) (Fin H) B → UseRead)
    (cells : ∀ c : Cell, CellRead {v : N.Site // cell v=c} U)
    (packets : Packet n d blocks × Vertex (n+1) → PacketRead)

/-- On an arbitrary returning selected-operand prefix, the checked cell and packet
observations recover the actual local row of the physical path. The common tape can
still contain any claimed bits. This provides the concrete allocator inputs for the
all-team inversion of the common broadcast. -/
theorem signedClaim_source (post : AfterTasks) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (state bank : Bank w) (mem selected : Memory w) (es : List (TeamRAM.Event w))
    (raw width : ℕ) (os : List Operand) (xs : List (List Bool))
    (prepared : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      state mem es bank selected)
    (seed : SelectedSeed post pub mem raw (H+U) T t.val width)
    (kept : ∀ k,k<post.start → k≠(pub 0).val+35 → selected k=mem k)
    (frame : (pub 0).val+101<post.start) (rawLo : (pub 0).val+45 ≤ raw) (rawHi : raw+T*(H+U)*width ≤ post.start)
    (room : post.localBase+(H+U)+T*(H+U)+(H+U)+(H+U)+1+(H+U)*w<2^w)
    (teamsFit : T<2^w) (widthFit : width ≤ w) (wpos : 0<w)
    (suppliedRows : supplied selected post.fresh post.descriptors os) (count : (selected ((pub 0).val+35)).val=os.length)
    (capacity : os.length ≤ post.bound.operands)
    (sep : ∀ k,operandReads post.descriptors os k → outsidePointers (pub 0).val k ∧ k≠(pub 0).val+34)
    (rawBits : DiagonalTallyBits.WordsAt mem raw xs) (size : xs.length=T*(H+U)) (widths : ∀ v∈xs,v.length=width)
    (perm : (os.map Operand.pair).Perm ((operands tags pos words label team a t o uses cells packets).map Operand.pair))
    (useBit : ∀ i,(uses i).bit=words.localUse (pathEdges slot a) (fun _ p => x p.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v=c}) g, (((cells c).observed v).filterMap Prod.snd).count g.val=
      (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g)
    (bounded : ∀ j,physicalRow slot tags x pos words label team a t j<2^w)
    {fs u mu} (returned : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      state mem fs u mu) :
    let ar := post.arenaFor os.length raw (H+U) T t.val width
    AlignedAllocationInput ar pub mu os xs post.descriptors ∧
      ∀ c : Fin (H+U), ar.localRow os c.val=physicalRow slot tags x pos words label team a t c := by
  intro ar
  obtain ⟨_,_,same⟩ := returned.unique_of_deterministic (by decide) prepared
  rw [same]
  have actual (c : Fin (H+U)) : ar.localRow os c.val=physicalRow slot tags x pos words label team a t c :=
    (increment_pair_perm perm ar.frame.localBase c.val).trans
      (increment_eq_row slot tags x pos words label team a t o uses cells packets ar.frame.localBase c useBit siteID)
  refine ⟨seed.alignedInput post pub mem selected raw (H+U) T t.val width os xs kept frame rawLo rawHi room t.isLt
    teamsFit widthFit wpos suppliedRows count capacity sep ?_ (fun c hc => (actual ⟨c,hc⟩) ▸ bounded ⟨c,hc⟩) rawBits size widths,actual⟩
  intro op hm
  obtain ⟨other,ho,eq⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map.mpr ⟨op,hm,rfl⟩))
  rw [←eq]
  exact operands_coordinates tags pos words label team a t o uses cells packets other ho

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalEnrichedRealization

/-! # Realization on the common tape used by the native program and the parsed verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Branch Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ProcessorSlots ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube
open RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator VPVNP.BurstRAM ResidueBox ResidueIndex ResiduePins
open scoped BigOperators Classical

universe u

variable {D m start T : ℕ} [NeZero D] {K₀ K : Type} [Field K₀] [Field K] {e : PaidIdentity K D m}
    (cube : FixedCube K₀) (φ : K₀ →+* K) {S : Normalized.SiteSchedule e}
    {shape : ℕ → Shape} {Word₀ : ℕ → Type} [∀ t, Fintype (Word₀ t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w₀ : ℕ → ℕ → ℕ}
    {R r link k axes gridDepth a regs w ec width s copies mult tally pin cd q : ℕ}
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    {C : CommonField e (φ ∘ cube.table) q k s ord} (chart : AdvisedBranch C)
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    (reader : ChosenReader chart (R+1) r mult tally w pin)

local notation "h" => pairedTableParameters (k+1) s
local notation "Raw" => Fin ((h+2)*pin) → Bool
local notation "Idx" => Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin h) (chart.pinRadius (R+1) r)
local notation "codec" => boxPinCodec h reader.rankFits reader.boxFits

variable (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word₀ j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w₀) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2000000

/-- Row-major original team indices of the wired bottom network. -/
noncomputable local instance columnBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable (packet : ∀ hist, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cube.pred cd cube.b cube.h cube.copies (network p fit position free count M bottom installed hist))
    (bank : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))

local notation "G" => SewnTape.wiring p fit free ((h+2)*pin)
local notation "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "Y" => (chart.gadgets ∘ Sum.inl)
local notation "Paths" => assignedPath (Gadget := scalarIDs) (cs := cube.width) p fit W position free count M bottom installed Y chart.preserves_paid
  Sum.inl hg packet Sum.inr bank
local notation "Terms" => assigned (Gadget := scalarIDs) (cs := cube.width) p fit W position free count M bottom installed Y chart.preserves_paid
  Sum.inl hg packet Sum.inr bank ord

/-- Combine the true numbered expansion and the accepted wired execution on exactly
the same pins, literal data, sorter, public history and private assignments. The
producer of a live column must supply its returning physical path bijections. -/
noncomputable def realizationOfWiredRuns
    (delivered : ∀ (raw : Raw) z, let lane := freeLane hg (gridRoom G Fintype.card_pos) z
      bank raw lane.1 lane.2 = freeBits G raw z)
    (id : TableEntry cube.pred cube.b cube.h cube.copies cube.width → ℕ) (gen : Fragment IO)
    (args : Fin (R+1) → UnitAddresses) (mac : TeamOpcode.Macros w 8)
    (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w) (limit burst : ℕ)
    (modes : ∀ j : Idx, signedContraction (G).slot ((codec).encode j) =
      (if (codec).encode j = (codec).encode reader.star then 1 else 0) +
        ∑ ext, ∏ u, positiveMaskedNativeValue G (signedBody id) mac pub reg args
          ((codec).encode j) limit burst ((k+1)^25) ext u)
    (reject : ∀ (j : Idx) ext, ¬ PositiveExterior G args ((codec).encode j) w ext →
      (∏ u, positiveMaskedNativeValue G (signedBody id) mac pub reg args
        ((codec).encode j) limit burst ((k+1)^25) ext u) = 0)
    (runs : ∀ j : Idx, reader.WiredPinExecution id gen G args mac pub reg limit burst Paths Terms j)
    (bounds : ∀ (raw : Raw) (a : Paths raw), let z := Terms raw a
      Fits (chart.pinRadius (R+1) r) (parameterShift z.exponents) ∧
      (∀ i, z.exponents i < 2^tally) ∧ (∀ g, ∑ u, z.counts u g < 2^mult) ∧ (∀ g, ∑ u, z.counts u g < 2^tally)) :
    reader.Realization (TeamContraction.cutWidth (k+1)+a) link (Wires.innerWidth r regs w ec width)
      (Wires.Edge r regs w ec width) where
  wiring := G
  Path i := Paths ((codec).encode i)
  pathFinite _ := inferInstance
  assigned i := Terms ((codec).encode i)
  expansion i := numbered_expansion (Gadget := scalarIDs) (cs := cube.width) p fit W position free count M bottom installed Y chart.preserves_paid
    Sum.inl hg packet Sum.inr _root_.id bank ord chart.gadgets (fun _ => rfl) (cube.chart_valid φ chart)
    ((codec).encode i) (delivered ((codec).encode i))
  column j := (runs j).column (modes j) (reject j) bounds

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedSourceWindows

/-! # The measured signed source on the selected physical team and grid parameters -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch Packing PackedHistoryCircuit.Normalized TeamScales
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock BorderVNP.Cube
open scoped Classical

variable {F : Type} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}

/-- The genuine source emitter includes the two sorted packet sections after the
routing and control columns. Bounding its interpreter therefore pays their full
word widths, even when most entries are padding. The finish scan may process a
different number of report words on this history. -/
theorem signed_emitted_and_report_words {p d gates pins cables route cells original controls field w reportWords : ℕ}
    {budget : ℝ} (width : 1≤w) (bits : 1≤field)
    (finish : (w+1)*reportWords≤⌈budget⌉₊) :
    let output := cables*3+(route+((cells+(original+cells))+(controls+CellPacketGeometry.Total p d)))
    (GeometryAdviceRate.ticks gates pins output field w : ℝ) ≤ budget →
    (w+1)*max (2^p+2^d) reportWords ≤ ⌈budget⌉₊ ∧ output ≤ ⌈budget⌉₊ := by
  intro output geometry
  have cost : GeometryAdviceRate.ticks gates pins output field w ≤ ⌈budget⌉₊ := by
    exact_mod_cast geometry.trans (Nat.le_ceil budget)
  have columns : CellPacketGeometry.Total p d ≤ output :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))
  obtain ⟨words,out⟩ := geometrySubarrays_le (k:=gates) (u:=pins) width bits columns
  refine ⟨?_,out.trans cost⟩
  rcases le_total (2^p+2^d) reportWords with h | h
  · simpa only [max_eq_right h] using finish
  · simpa only [max_eq_left h] using words.trans cost

/-- At the chosen grid depth, actual team count, physical word width and stretched
batch, the measured source charges fit the very windows used by the positive
continuation. The public report field can have the sparse scanner's actual size.
The threshold precedes the substituted pin, every public receipt and all reader data. -/
theorem JointSchedule.eventually_signed_source_windows (b : JointSchedule s (E+1) d Q A B j)
    (degree bits rowFactor fixed emitted H : ℕ) (exponent : E+2 ≤ degree) :
    ∀ᶠ n : ℕ in atTop,
    let r := stretch b.ρ n
    let R := b.physical.teamsPred n+1
    let w := b.physical.word n
    let ξ := (s.τ:ℝ)/5
    let V := CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) r n)
    let M := max ((epochGrowth S extra)^epochs s.τ n) R
    let Z := Routing.labelCount a s.α n
    let X := exterior ξ r n
    let P := RoutingISA.Evaluator.publicWork a s.α r n R
    let windows := s.signedWindows degree (512*(a+bits+1)) fixed emitted H n r
    ∀ (words k pins outputs field entries cells bundles core powers rectangle reader : ℕ)
        (l : LabelIndex.Layout) (mem : ℕ → ℕ) (weights : GroupWeights.Layout) (teams : TeamNative.Layout)
        (header : HeaderDecode.Layout),
      let geo := GeometryAdviceRate.ticks k pins outputs field w
      let costs := phaseCharges core geo fixed R V entries cells bundles
        (descriptorTicks l mem (Z-1) a weights teams) (declarationTicks header (a-1) bits) l.cableCount (Z^2+X+1)
        emitted H w words powers X rectangle reader
      1+l.cells+l.cableCount+l.deliveryCount ≤ rowFactor*(V+1)*(M+1) → l.labels=Z → 1≤Z →
      weights.cells=l.cells → teams.groups=weights.groups → teams.r+1≤weights.groups → weights.groups≤l.labels →
      header.d=weights.groups → header.a=a → header.cw≤w → header.rw≤w →
      (w+1)*words≤⌈P⌉₊ → outputs≤⌈P⌉₊ → (geo:ℝ)≤P → entries≤R*V → cells≤outputs → bundles≤outputs →
      powers≤r*logWidth r n → rectangle+reader≤r →
      core≤2048*(X+(R+1)^3+(l.deliveryCount+weights.groups.choose 2)+r+1) →
      costs.core≤windows.core ∧ costs.before≤windows.before ∧ costs.argumentsCalls≤windows.argumentsCalls ∧
        costs.finish≤windows.finish ∧ costs.reader≤windows.reader := by
  have hα : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have hτ : 0 ≤ (s.τ:ℝ) := by exact_mod_cast s.tau_pos.le
  have phases := eventually_measuredSourceWindows hα hτ (by linarith [s.tau_small,s.alpha_small] : (s.τ:ℝ)/5 ≤ 1)
    a degree bits rowFactor 1 fixed emitted H s.alpha_cube s.alpha_small.le (by omega) (epochGrowth S extra)
    (epochCopies S) (epochGrowth_bounds S extra).1 (epochCopies_pos S) s.growth.le s.copy_rate
  filter_upwards [phases,b.eventually_lengths 0,eventually_ge_atTop 1] with n all lengths pos
  intro r R w ξ V M Z X P windows words k pins outputs field entries cells bundles core powers rectangle reader
    l mem weights teams header geo costs rows labels alphabet cellsEq groups team groupCount dEq axes cw rw wordCharge
    out paid privateRows cellFit bundlesFit powerFit readerFit coreFit
  have same := (b.sizes pos).1
  have rr : 1 ≤ r := stretch_one ..
  have rM : R ≤ max ((epochGrowth S extra)^epochs s.τ n) (TeamScales.teams s.α s.τ (epochCopies S) n) :=
    same.le.trans (le_max_right ..)
  have cap : (V:ℝ) ≤ (1:ℕ)*r*(n:ℝ)^(9/10:ℝ) := by
    simpa only [Nat.cast_one,one_mul] using lengths.cover.2.2.2.1
  have wordFit : w ≤ logWidth r n^degree := Nat.pow_le_pow_right (GeometryAdviceRate.indexWidths rr pos).1 exponent
  have actual := all r R V (Z-1) w words k pins outputs field entries cells bundles core powers rectangle reader
    l mem weights teams header rr (Nat.succ_pos _) rM cap (by simpa only [←same] using rows) labels (by omega)
    cellsEq groups team groupCount dEq axes cw rw wordFit wordCharge out paid privateRows cellFit bundlesFit powerFit readerFit coreFit
  change _ ≤ (uniformWindows r R X _ _ _ fixed emitted H).core ∧ _ at actual
  simpa only [costs,windows,EpochScales.signedWindows,←same] using actual

end Diagonal

end BorderVNP
end Computability
end OAI

end
