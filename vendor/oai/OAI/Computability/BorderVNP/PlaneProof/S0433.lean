module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0426
public import OAI.Computability.BorderVNP.PlaneProof.S0235
public import OAI.Computability.BorderVNP.PlaneProof.S0228
public import OAI.Computability.BorderVNP.PlaneProof.S0209
public import OAI.Computability.BorderVNP.PlaneProof.S0349
public import OAI.Computability.BorderVNP.PlaneProof.S0149
public import OAI.Computability.BorderVNP.PlaneProof.S0140
public import OAI.Computability.BorderVNP.PlaneProof.S0307
public import OAI.Computability.BorderVNP.PlaneProof.S0130
public import OAI.Computability.BorderVNP.PlaneProof.S0176
public import OAI.Computability.BorderVNP.PlaneProof.S0184
public import OAI.Computability.BorderVNP.PlaneProof.S0167
public import OAI.Computability.BorderVNP.PlaneProof.S0286
public import OAI.Computability.BorderVNP.PlaneProof.S0232
public import OAI.Computability.BorderVNP.PlaneProof.S0201
public import OAI.Computability.BorderVNP.PlaneProof.S0150
public import OAI.Computability.BorderVNP.PlaneProof.S0264
public import OAI.Computability.BorderVNP.PlaneProof.S0299
public import OAI.Computability.BorderVNP.PlaneProof.S0319
public import OAI.Computability.BorderVNP.PlaneProof.S0310
public import OAI.Computability.BorderVNP.PlaneProof.S0289
public import OAI.Computability.BorderVNP.PlaneProof.S0278
public import OAI.Computability.BorderVNP.PlaneProof.S0279
public import OAI.Computability.BorderVNP.PlaneProof.S0296
public import OAI.Computability.BorderVNP.PlaneProof.S0252
public import OAI.Computability.BorderVNP.PlaneProof.S0406B
public import OAI.Computability.BorderVNP.PlaneProof.S0426B
public import OAI.Computability.BorderVNP.PlaneProof.S0413B
public import OAI.Computability.BorderVNP.PlaneProof.S0367
public import OAI.Computability.BorderVNP.PlaneProof.S0392
public import OAI.Computability.BorderVNP.PlaneProof.S0427
public import OAI.Computability.BorderVNP.PlaneProof.S0309
public import OAI.Computability.BorderVNP.PlaneProof.S0237

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyAlignedEvaluation

/-! # Complete fixed-address evaluation on the actual sparse operand count -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyMaterialize
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0252 (supplied_unchanged)

/-- Align the runtime record interval, initialize the fixed-address sums, and compute the
entire residue query at the length-only address installed in the entry-reader frame. -/
def alignedAllocateAndEvaluate : Code := .seq alignTallies allocateAndEvaluate

/-- Every operand still lies before a later fresh record boundary. -/
theorem supplied_mono {w : ℕ} (m : Memory w) {lo hi : ℕ} (hle : lo ≤ hi) (p : ℕ) (os : List Operand)
    (input : supplied m lo p os) : supplied m hi p os := by
  induction os generalizing p with
  | nil => trivial
  | cons o os ih =>
    obtain ⟨word,before,res,fit,tail⟩ := input
    exact ⟨word.trans hle,⟨before.1.trans_le hle,before.2.1.trans_le hle,before.2.2.1.trans hle,
      fun j hj => (before.2.2.2 j hj).trans_le hle⟩,res,fit,ih _ tail⟩

/-- The same genuine sparse input and broadcast produce the exact common query bits,
with the additional alignment update touching only the dedicated frame pointer. -/
theorem alignedAllocateAndEvaluate_natural_runs {w : ℕ} (a : Arena) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (os : List Operand)
    (p : ℕ) (rows : Fin a.teams → Fin a.dim → ℕ)
    (seed : a.alignedSeed pub m p) (fit : a.Fits w (pub 0).val) (hdir : (pub 0).val+101<2^w)
    (ops : supplied m a.fresh p os)
    (opSep : ∀ q, operandReads p os q → outsidePointers (pub 0).val q ∧ q≠(pub 0).val+34)
    (rawSep : ∀ q, a.raw≤q → q<a.raw+(a.teams*a.dim)*a.width → outsidePointers (pub 0).val q ∧ q≠(pub 0).val+34)
    (count : os.length=a.count) (coords : ∀ o∈os,o.pair.1<a.dim)
    (bits : DiagonalTallyBits.WordsAt m a.raw (DiagonalTallyRAM.broadcast a.width rows))
    (localCounts : ∀ c, a.localRow os c.val=rows ⟨a.team,fit.team⟩ c)
    (rowFit : ∀ i c,rows i c<2^a.width) (sumFit : ∀ c, ∑ i, rows i c<2^w) :
    ∃ es t m', Runs pub mac alignedAllocateAndEvaluate s m es t m' ∧
      traceCost es ≤ alignTallies.slots+allocateTallies.slots+a.work w os ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin a.dim, ∀ j<w, m' ((a.bitFrame w).dst+(c.val*w+j))=
        word w (((∑ i,rows i c).testBit j).toNat) := by
  obtain ⟨a₀,u,mu,r₀,c₀,img,trace₀⟩ := alignTallies_runs pub mac s m _ _ seed.2.1 seed.2.2.1
    (by omega) (Nat.le_add_left _ _)
  change readings mu=Function.update (readings m) ((pub 0).val+34) (a.fresh+2*a.count-2*a.count) at img
  rw [Nat.add_sub_cancel] at img
  have keep (j : ℕ) (hn : j≠(pub 0).val+34) : mu j=m j := by
    apply Fin.ext
    change readings mu j=readings m j
    rw [img,Function.update_of_ne hn]
  have raw' : DiagonalTallyBits.WordsAt mu a.raw (DiagonalTallyRAM.broadcast a.width rows) :=
    DiagonalTallyBits.words_congr m mu a.raw a.width _ bits (by
      intro b hb
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hb
      exact length_wordBits _) (by
      intro j hj hi
      simp only [broadcast,List.length_ofFn] at hi
      exact keep _ (rawSep _ hj hi).2)
  have ops' := supplied_unchanged m mu p a.fresh os ops (fun j hj => keep j (opSep j hj).2)
  obtain ⟨b,t,mt,r₁,c₁,tr₁,data⟩ := allocateAndEvaluate_natural_runs a pub mac u mu os p rows
    (a.seed_after_align pub m mu p seed img) fit hdir ops' (fun j hj => (opSep j hj).1)
    (fun j hj hi => (rawSep j hj hi).1) count coords raw' localCounts rowFit sumFit
  refine ⟨_,t,mt,r₀.seq r₁,?_,?_,data⟩
  · rw [show traceCost (a₀++b)=traceCost a₀+traceCost b from VPVNP.RAMBuckets.cost_append ..,Nat.add_assoc]
    exact Nat.add_le_add c₀ c₁
  · intro e he
    exact (List.mem_append.mp he).elim (trace₀ e) (tr₁ e)

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedAssembly

/-!
# Signed evaluation using the public rows, routed bits and owned cell tasks

The public part computes its labels from the actual delivered rows, installs
and decodes the true broadcast declaration, checks its least coordinate and
its load budget, and constructs all destination banks and routed lists.
The local part checks the real packet and singleton padding, writes the
original cable ends to the host cells, prepares their compact private tasks,
and reads only the accepted report and packet bits into the residue tally.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

/-- Reconstruct the publicly encoded epoch and determine each private
description's concrete slot in its final receiving cell. -/
def epochPlacement : Code := .seq GeometryAdvice.reconstruct PrivatePlacement.program

/-- Complete public group scheduling, followed by the physical literal and
shared-range output tables consumed by `route`. The selector code width
and dimension are fixed parameters of the cube identity. -/
def scheduleGroups (n selectorBits : ℕ) : Code := .block [
  LabelIndex.directoryProgram, NativeIntervals.prepare, CubePowers.install,
  CubeHeaderInstall.install n selectorBits, HeaderDecode.program, CubeLengths.minimum,
  GroupWeights.checkedSchedule, CellBanks.install, PairDirectory.directory,
  Transmission.DataWriter.program, SharedRows.program]

/-- The native preparation before the last seven-word typed initializer. Every
true exterior, report, bucket and supplemental task operand is established here. -/
noncomputable def signedInputPrefix {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    (ownedGroups : Code) : List Code := [
  CubeConstants.install id, ownedGroups, Padding.verify, HostScatter.program, Packing.BundleDirectory.program,
  CellControlRows.program, DiagonalTallyCellReports.prepareCellReports, FragmentRows.program,
  FragmentBucket.program, TypedTaskBuilder.program, CellPacket.Supplement.Batch.entry,
  SparseExterior.prepare]

/-- Install the physical sparse inputs and publish the compact typed bursts for the
private calls. -/
noncomputable def signedInputs {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    (ownedGroups : Code) : Code := .block (signedInputPrefix id ownedGroups ++ [TypedBatch.entry])

/-- The typed initializer starts from exactly the state produced by the fragment,
supplement and sparse exterior writers. The split preserves every actual event. -/
theorem signedInputs_split {w n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) (ownedGroups : Code)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank mem es z mz} :
    Runs pub mac (signedInputs id ownedGroups) bank mem es z mz ↔
      Runs pub mac (.seq (.block (signedInputPrefix id ownedGroups)) TypedBatch.entry) bank mem es z mz :=
  Runs.block_append_iff (a := signedInputPrefix id ownedGroups) (b := [TypedBatch.entry])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

/-- After the private calls, derive the actual cube position IDs, append
those increments, align the counters at a length-only address, allocate
the counter arrays, materialize all occurrences
and initialize the fresh counters. `evaluate` next runs the fixed tally
aggregation and invokes the matrix entry reader on team zero. -/
def signedOccurrences : Code := .block [
  DiagonalTallyPacketEmit.producePacketIDs, DiagonalTallyCubeSuffix.appendCubeOperands,
  DiagonalTallyRAM.alignTallies, DiagonalTallyRAM.allocateTallies, DiagonalTallyRAM.prepareTallies]

/-- Assemble the signed evaluator from its fixed cube format and the code
scanning assigned packet and singleton blocks on each owned group. -/
noncomputable def signedAssembly {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    (ownedGroups : Code) : Code :=
  assemble ExtendedFrame.install epochPlacement (scheduleGroups n (selectorWidth n K h))
    (signedInputs id ownedGroups) signedOccurrences

private theorem header_returns (n bits : ℕ) : (CubeHeaderInstall.install n bits).withoutAccept = true := by
  have rep (op : VPVNP.BurstRAM.PrivateRAM.BinaryOp) (x y : Reg) (k : ℕ) :
      (CubeHeaderInstall.repeatOp op x y k).withoutAccept = true := by
    induction k <;> simp [CubeHeaderInstall.repeatOp,Code.withoutAccept, *]
  simp only [CubeHeaderInstall.install,CubeHeaderInstall.volumeCode,Code.withoutAccept,
    rep,show CubeHeaderInstall.setup.withoutAccept = true by decide,
    show HeaderInstall.width.withoutAccept = true by decide,
    show CubeHeaderInstall.nextWidth.withoutAccept = true by decide,
    show (Packing.Directory.ISA.pushWords CubeHeaderInstall.columns).withoutAccept = true by decide,Bool.and_self]

/-- The entire schedule returns to its caller on each admitted group table. -/
theorem scheduleGroups_returns (n bits : ℕ) : (scheduleGroups n bits).withoutAccept=true := by
  simp only [scheduleGroups,Code.block,Code.withoutAccept,header_returns,
    show LabelIndex.directoryProgram.withoutAccept=true by decide,
    show NativeIntervals.prepare.withoutAccept=true by decide,show CubePowers.install.withoutAccept=true by decide,
    show HeaderDecode.program.withoutAccept=true by decide,show CubeLengths.minimum.withoutAccept=true by decide,
    show GroupWeights.checkedSchedule.withoutAccept=true by decide,show CellBanks.install.withoutAccept=true by decide,
    show PairDirectory.directory.withoutAccept=true by decide,show Transmission.DataWriter.program.withoutAccept=true by decide,
    show SharedRows.program.withoutAccept=true by decide,Bool.and_self]

/-- The compact cell inputs and their reported counts are prepared before private dispatch. -/
theorem signedInputs_returns {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) {ownedGroups : Code}
  (hg : ownedGroups.withoutAccept = true) : (signedInputs id ownedGroups).withoutAccept=true := by
  simp only [signedInputs,signedInputPrefix,List.cons_append,List.nil_append,Code.block,Code.withoutAccept,(CubeConstants.install_unsigned id).2,hg,
    show Packing.BundleDirectory.program.withoutAccept=true by decide,
    show DiagonalTallyCellReports.prepareCellReports.withoutAccept=true by decide,
    show Padding.verify.withoutAccept=true by decide,show HostScatter.program.withoutAccept=true by decide,
    show CellControlRows.program.withoutAccept=true by decide,show TypedTaskBuilder.program.withoutAccept=true by decide,
    show CellPacket.Supplement.Batch.entry.withoutAccept=true by decide,show TypedBatch.entry.withoutAccept=true by decide,
    show FragmentRows.program.withoutAccept=true by decide,show FragmentBucket.program.withoutAccept=true by decide,
    show SparseExterior.prepare.withoutAccept=true by decide,
    Bool.and_self]

/-- The native table accepts at its final instruction exactly when all the
linked scans return normally on the actual memory and choice tape. -/
theorem signedAssembly_execute_iff {w n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {ownedGroups : Code}
    (hg : ownedGroups.withoutAccept=true) {bank : Bank w} {m bits es} :
    let c := signedAssembly id ownedGroups
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,bank⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros c bank m es t mt) ∧ es.map TeamRAM.Event.choices = bits := by
  exact execute_iff (by decide) (by decide) (scheduleGroups_returns ..) (signedInputs_returns id hg) (by decide)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalEnrichedReaderBounds

/-! # Numerical residue-reader bounds for the actual public program's assigned paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u v

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 850000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance readerBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type}
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

open TeamScales Branch ResidueBox ResidueIndex BorderVNP.Cube.Physical Epoch.Round
attribute [local instance] portFintype

/-- On each genuine assigned term of (11.2), every input to the chosen
residue entry lies in its physical field. The start and packet hypotheses
are precisely the measured loads of this installed profile. The uniform
length threshold is supplied by `JointSchedule.eventually_reader_tally_inputs`. -/
theorem assigned_reader_bounds {F₀ : Type*} [Field F₀] (cube : FixedCube F₀)
    {extra E₀ d Q A B j : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{v} scales (E₀+1) d Q A B j)
    (room : ReaderTallyInputsAt cube b (k+1))
    (batchEq : r = stretch b.ρ (k+1)) (candidateEq : s = stretch b.σ (k+1))
    (teamsEq : R = b.physical.teamsPred (k+1)) (cubeEq : cn = cube.pred)
    (alphabetEq : cd = BorderVNP.Cube.alphabet scales.α (k+1))
    (fields : Epoch.Round.RecordData bottom.val.pack.layout) {B₀ : ℕ}
    (cover : (CoverScale.sites (Epoch.Cube D) start : ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+B₀ ≤ TeamScales.width (k+1) (1/2:ℝ)) (seedCap : PhysicalEpochs.SiteCap bottom.val.route fields true B₀)
    (time : T ≤ epochs scales.τ (k+1))
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (i : Pin)
    (u : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i)
    (occupied : ℝ) (occupied_le : occupied ≤ ((R+1)*exterior ((scales.τ:ℝ)/5) r (k+1):ℕ))
    (packed : (packet u.1).blocks = blocksFor occupied (cube.h*cube.b) (cd^(cn+1)))
    (degree : ℕ) :
    let t := assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i u
    Fits (radius (batchDegree (R+1) (pairedTableParameters (k+1) s) r k) degree) (parameterShift t.exponents) ∧
    (∀ l, t.exponents l < 2^b.physical.tally (k+1)) ∧
    (∀ g, (∑ team, t.counts team g) < 2^b.physical.multBits (k+1)) ∧
    (∀ g, (∑ team, t.counts team g) < 2^b.physical.tally (k+1)) := by
  subst r s R cn cd
  intro t
  let payload := ∑ v, (M.historyFields bottom fields T u.1).payload v
  have measured := M.historyFields_total_payload_at_scale bottom fields scales
    (Nat.succ_pos k) (stretch_one b.ρ (k+1)) cover small seedCap T time u.1
  apply room k rfl occupied occupied_le Gadget degree t payload measured
  intro g
  have h := assigned_counts_bound p fit W position free count M bottom installed y hy pos hg
    packet cubePos bank fields ord i u g
  exact packed ▸ h

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistorySeedExecution

/-! # Accepted physical histories of the actual repeated verifier grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Shortening.Adaptive BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Packing.PhysicalEpochs
open Packing.DeckGrid Diagonal Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork EnrichedOuter TeamScales
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams t pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r t pins link inner n Edge)

local notation "axes" => Fintype.card (Cube D)
local notation "degree" => Fintype.card (Direction axes)
local notation "W" => 60*logWidth r n
local notation "tileWidth" => GridHosts.inputBlockWidth r n axes d
local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "budget" => boundaryBudget S mass
local notation "cap" => seedBoxCapacity n r axes d degree
local notation "dB" => seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
local notation "outerPins" => Boundary.Pins S (d+1) (boundaryShape S (d+1)) W
local notation "proc" => Compiled.machine (SeedPlan.compiled plan)

variable (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (σ : Type) [Fintype σ]

set_option maxHeartbeats 1200000 in
/-- A single seed initializer and a single sparse history circuit work
simultaneously for every private verifier, row assignment and coefficient
table. Their accepted profile words are in bijection with the genuine
physical branches, with exactly the assigned terminal words and tensor sum. -/
theorem execute :
    ∃ f : Frame σ (outerPins 0), f.size≤2 ∧
      ((Q*(compile (proc).steps T le_rfl (repeatLeaf (fan S) f T)).size+
        Fintype.card (Slot (fan S) (Machine.Guess S (d+1) (fun _ _ => W)) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ) ∧
      ∀ {g : ℕ} {len : Fin n} {state : Fin g} (privateInput : WiredWitness G len D axes d order state)
        (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
        (siteID : (privateInput.routedFine position).Site ↪ Fin ns)
        (edgeID : (privateInput.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
        (table : (seedBundle G axes d order position copies).Tables K) (x : σ → Bool),
        let a := Boundary.seedState S G d order position copies table (f.eval x)
        let fields := Boundary.seedBirthFields privateInput position tag siteID edgeID portID copies dB
        ∃ h : Boundary.Good budget 0 a,
          let leaf : Admissible (Boundary.Good (S:=S) (start:=d+1) (w:=W) (shape:=boundaryShape S (d+1))
              (bits:=fun _ : Fin (GridHosts.tileCount axes d) => copies*tileWidth) budget) 0 := ⟨a,h⟩
          let history := packHistory leaf (proc).epoch T
          SiteCap a.route (fields false) false (seedPublicBase degree) ∧ SiteCap a.route (fields true) true mass ∧
          (∃ code : history.Index ≃ {y : Slot (fan S) (Machine.Guess S (d+1) (fun _ _ => W)) T → Bool //
              flag (proc).steps T le_rfl (repeatLeaf (fan S) f T) x y = true},
            ∀ q, output (proc).steps T le_rfl (repeatLeaf (fan S) f T) x (code q).val = (history.term q).val.words) ∧
          ∀ y, (parallelPacks (fun _ : Fin ((fan S)^T) => a.pack)).tensor y =
            ∑ q, (flattenPack T (history.term q).val.pack).tensor y := by
  have hmass : mass ≤ 1+budget 0 := by rw [boundary_zero]; omega
  obtain ⟨f,cost,prepare⟩ := Boundary.exists_seed_birth_frame (d:=d) (G:=G) (order:=order) (w:=W)
    S position copies dB σ plan.fits plan.small budget hmass
  refine ⟨f,cost,plan.within f cost,?_⟩
  intro g len state privateInput tag ns ne np siteID edgeID portID table x a fields
  obtain ⟨ready,sparse,expanded⟩ := prepare privateInput tag siteID edgeID portID table x
  refine ⟨ready,?_⟩
  intro leaf history
  have initial : f.eval x = leaf.val.words := rfl
  let rep := Machine.represents (good := Boundary.Good (S:=S) (start:=d+1) (w:=W) (shape:=boundaryShape S (d+1))
    (bits:=fun _ : Fin (GridHosts.tileCount axes d) => copies*tileWidth) budget)
  let code := acceptedOuterBounded (proc).epoch (fun _ _ => True) (proc).closed ⟨leaf,trivial⟩ (proc).profileCodec
    rep (proc).steps (proc).profileCorrect f x initial
  refine ⟨sparse,expanded,⟨code,?_⟩,fun y => (proc).repeated_tensor leaf T le_rfl y⟩
  intro q
  exact acceptedOuterBounded_state (proc).epoch (fun _ _ => True) (proc).closed ⟨leaf,trivial⟩ (proc).profileCodec
    rep (proc).steps (proc).profileCorrect f x initial q

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGroupedPortFrame

/-! # The literal bit frame of the grouped exterior-port header

The two static words of each argument slot share the same two Boolean
constant gates. The wire count depends on the number of grouped tile
arguments, even when a group holds many private block copies.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule PackedHistoryCircuit.Normalized.EnrichedOuter
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {np w D : ℕ} {σ : Type*} [Fintype σ] (p : Ports np)

/-- Two fixed public word columns, selected from the common pair of constants. -/
noncomputable def Ports.frame (p : Ports np) (w : ℕ) (σ : Type*) [Fintype σ] :
    Frame σ (Fin np × Bool × Fin w) :=
  (constants σ).select fun z => constPins w (if z.2.1 then p.width z.1 else p.host z.1) z.2.2

/-- The whole rectangular port header shares two Boolean gates. -/
theorem Ports.frame_size : (p.frame w σ).size ≤ 2 := by
  rw [Ports.frame,Frame.select_size]
  exact constants_size σ

/-- Every fitted literal word evaluates to its designated natural number. -/
theorem Ports.frame_word (x : σ → Bool) (i : Fin np) (size : Bool)
    (fits : (if size then p.width i else p.host i) < 2^w) :
    value (fun j => (p.frame w σ).eval x (i,size,j)) = (if size then p.width i else p.host i) := by
  simp only [Ports.frame,Frame.select_eval]
  exact constPins_value x w _ fits

variable {P : Type} {bits : P → ℕ} (N : Network D P bits) {V : ℕ}
    (sites : N.Site ↪ Fin V) (id : P ↪ Fin np) (reads : p.Reads N sites id)
    (vf : V ≤ 2^w) (wf : ∀ i, p.width i < 2^w) (x : σ → Bool)

include reads vf wf in
/-- The executable bit frame represents the true occupied physical rows and
zero width at each unused argument slot. -/
theorem Ports.frame_reads :
    (∀ a, value (fun j => (p.frame w σ).eval x (id a,false,j)) = (sites (N.attach a)).val) ∧
    (∀ a, value (fun j => (p.frame w σ).eval x (id a,true,j)) = bits a) ∧
    ∀ i ∉ Set.range id, value (fun j => (p.frame w σ).eval x (i,true,j)) = 0 := by
  refine ⟨fun a => ?_,fun a => (p.frame_word x (id a) true (wf _)).trans (reads.size a),
    fun i hi => (p.frame_word x i true (wf i)).trans (reads.hole i hi)⟩
  have fit : p.host (id a) < 2^w := (reads.attach a) ▸ (sites (N.attach a)).isLt.trans_le vf
  exact (p.frame_word x (id a) false fit).trans (reads.attach a)

/-- Tile-indexed exterior bank of the physical grouped grid. -/
def grouped (tiles extent : ℕ) : Ports tiles := ⟨Fin.val,fun _ => extent⟩

/-- Every base row is occupied by its own tile argument. -/
theorem grouped_widths (tiles extent : ℕ) (fit : extent < 2^w) :
    (PortTable.mk tiles (Function.Embedding.refl _) (grouped tiles extent)).Widths (fun _ => extent) w :=
  ⟨fun _ => rfl,fun i hi => (hi ⟨i,rfl⟩).elim,fun _ => fit⟩

variable {m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : PackedHistoryCircuit.Normalized.SiteSchedule e)
    {n r d copies T headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
local notation "axes" => Fintype.card (Cube D)
local notation "tileN" => GridHosts.tileCount axes d
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "word" => 60*TeamScales.logWidth r n

include plan in
/-- The accepted seed plan pays the actual grouped argument width. -/
theorem seed_widths :
    (PortTable.mk tileN (Function.Embedding.refl _) (grouped tileN extent)).Widths (fun _ => extent) word :=
  grouped_widths tileN extent ((Nat.mul_le_mul_left copies (DeckGrid.seed_capacity_le n r axes d).1).trans_lt plan.small)

/-- Every wire in the two-word frame is indexed by a grouped port slot and
one word bit. At every intermediate stage these slots fit its site rectangle. -/
theorem grouped_frame_card (t j : ℕ) :
    let rows := Parallel.nestedCapacity S.fanIn (portCapacity S (GridHosts.tileCount axes d) t) j
    Fintype.card (Fin rows × Bool × Fin w) = 2*rows*w ∧ rows ≤ (before S (d+1) t j).sites := by
  intro rows
  constructor
  · simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; ac_rfl
  · have size : GridHosts.tileCount axes d = CoverScale.sites (Cube D) (d+1) := by
      simp only [GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
    rw [show rows = S.fanIn^j*((fan S)^t*GridHosts.tileCount axes d) from path_count S t j,size]
    exact (FrozenTape.ports_fit S (d+1)).2 t j

/-- The published selector ranges bound the site pointer at every attained
intermediate stage, including the last dense save. -/
theorem path_sites_fit {r n start t : ℕ} {den cut : Fin S.rounds → ℕ}
    (ranges : ∀ i : Fin S.rounds, Ranges S r n start t i (den i) (cut i))
    (j : ℕ) (hj : j ≤ S.rounds) : (before S start t j).sites ≤ 2^(60*TeamScales.logWidth r n) := by
  by_cases hi : j < S.rounds
  · exact (Nat.le_mul_of_pos_left _ S.positiveFanIn).trans ((ranges ⟨j,hi⟩).words.2.2.2.1)
  · obtain rfl : j = S.rounds := by omega
    exact (boundary_fits (S := S) ranges).2

open TeamContraction EnrichedOuter.Boundary

variable {R time pins link inner : ℕ} {Edge : Type} (G : Wiring R r time pins link inner n Edge)


/-- The real physical seed uses its own tile ordinal for every grouped
attachment, for every installed private table and initializer assignment. -/
theorem seed_header_reads
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (table : (DeckGrid.seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*TeamScales.logWidth r n) 0 → Bool) :
    let a := seedState S G d order position copies table words
    (grouped tileN extent).Reads a.pack.layout a.rows.site (Function.Embedding.refl _) := by
  intro a
  exact ⟨fun z => ((seedState_rows S G d order position copies table words).1 z).symm,
    fun _ => rfl,fun i hi => (hi ⟨i,rfl⟩).elim⟩

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenVirtualStage

/-! # Real normalized-stage record and public endpoint inputs for the virtual source

Each selected normalized combining stage obtains its expanded singleton cap from
the children's true geometric record-factor certificate. Its public predecessor
receipt supplies the old bins and widths, and its successor endpoint directory
supplies the actual fixed virtual-site pointers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Packing Packing.Inherited Packing.InheritedHook Packing.InheritedBank Packing.DirectoryCircuit
open CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork Epoch Epoch.Round
open scoped Classical

variable {D m k d d' sites n np C pbits kbits bbits w : ℕ} [NeZero D]
variable {I P K Bin : Type} [Fintype I] [Fintype P] [Fintype Bin] [Field K] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
variable (q : s.Index e) (data : ∀ i, RecordData (child i).pack.layout)
private abbrev Seed (I Bin : Type) (d' : ℕ) := (I → Deck (d'+1)) × Bin
variable {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin s.rowCount) σ bbits w) (col : Columns σ s.rowCount D w)
variable (code : Seed I Bin d' ↪ Fin (2^bbits)) (seed : Seed I Bin d' ≃ Fin n)
variable (oldSite : (raw child).layout.Site ↪ Fin sites) (portID : Fin k × P ↪ Fin np)
variable (dummy : Fin (edgeCapacity e s.rowCount n) → SiteShape e s.input (Seed I Bin d'))
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e s.rowCount n) np C pbits kbits w σ)
variable (literal : Bool → σ) (counts : Frame σ (Seed I Bin d' × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e s.rowCount n) → σ)
local notation3 "sID" => siteRows e s.input oldSite seed.toEmbedding
local notation3 "eID" => outputRows e s.input s.label s.perm s.orient (0,false) q
  (CutCircuit.denseRows (raw child).layout s.slot) seed.toEmbedding
local notation3 "G₀" => (s.result e q).pack.layout

/-- The true per-stage certificate and old child bounds give the whole singleton-cell
source receipt. All current owner and auxiliary-width fields use only two literal pins. -/
theorem frozenVirtualSourceData (x : σ → Bool) (lit : ∀ b,x (literal b) = b)
    (old : Ready e pop col code seed (raw child) s.bin s.positive oldSite s.slot dummy x)
    (ends : Views.EndpointData G₀ F sID eID portID x) (enabled : ∀ r,x (occupied r) = true ↔ r ∈ Set.range eID)
    (hist : ∀ a i,value (fun j => counts.eval x (a,i,j)) = i.elim (s.matched a) (q a).val)
    {factor T B : ℕ} (cert : s.RecordFactor e factor) (hT : 0 < T)
    (childCap : ∀ i,RecordsWithin (child i) (data i) true T)
    (pool : ∀ a,count s.input.layout s.label a ≤ B)
    (room : HookTape.sourceRoom e (0,false) (loadMultiplier e*factor*k*T) B < 2^w) :
    HookTape.SourceData pop code s.perm e seed.toEmbedding (Views.literalFields F literal) counts occupied
      (raw child) s.slot s.bin s.positive (0,false) q oldSite portID sID (fun _ => 0) x
      (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2) (loadMultiplier e*factor*k*T) B := by
  have cap := s.bankRecordData_within e q data cert true T hT childCap
  refine HookTape.virtualSourceData pop code s.perm e seed.toEmbedding F literal counts occupied
    (raw child) s.slot s.bin s.positive (0,false) q oldSite portID
    (fun v => productAddress d' ((s.result e q).site v)) x lit _ _ _ B old.population old.widths ?_
    ends enabled hist ?_ room
  · intro a
    exact (CutCircuit.dense_count (raw child).layout s.slot s.bin a).symm.le.trans (pool a)
  · intro t
    exact (Nat.le_add_left _ 1).trans (cap t)

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end
