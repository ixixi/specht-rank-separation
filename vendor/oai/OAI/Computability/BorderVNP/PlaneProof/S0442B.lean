module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0410B
public import OAI.Computability.BorderVNP.PlaneProof.S0433
public import OAI.Computability.BorderVNP.PlaneProof.S0436B
public import OAI.Computability.BorderVNP.PlaneProof.S0321
public import OAI.Computability.BorderVNP.PlaneProof.S0424B
public import OAI.Computability.BorderVNP.PlaneProof.S0232
public import OAI.Computability.BorderVNP.PlaneProof.S0434

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalEnrichedNativeRowBounds

/-! # Native tally and multiplicity widths for the actual enriched arithmetic term -/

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
noncomputable local instance nativeBoundsBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type}
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

open TeamScales Branch ResidueBox ResidueIndex BorderVNP.Cube.Physical Epoch.Round
attribute [local instance] portFintype


/-- The shared tally field can represent all current-owner rows and their
totals for this genuine assigned history. The dense multiplicity field at
each physical scalar ID stores the very same sum with its smaller width. -/
theorem native_reader_bounds {F₀ : Type*} [Field F₀] (cube : FixedCube F₀)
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
    {U : ℕ} (scalar : Gadget ≃ Fin U) (degree : ℕ) :
    let t := assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i u
    let rows := nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i u
    Fits (radius (batchDegree (R+1) (pairedTableParameters (k+1) s) r k) degree) (parameterShift t.exponents) ∧
      (∀ team j, rows team j < 2^b.physical.tally (k+1)) ∧
      (∀ j, (∑ team, rows team j) < 2^b.physical.tally (k+1)) ∧
      (∀ g : Fin U, (∑ team, rows team (Fin.natAdd (pairedTableParameters (k+1) s) g)) <
        2^b.physical.multBits (k+1)) := by
  intro t rows
  obtain ⟨fit₀,param,gmult,gcount⟩ := assigned_reader_bounds p fit W position free count M bottom installed y hy pos hg
    packet cubePos bank cube scales b room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small seedCap
    time ord i u occupied occupied_le packed degree
  let t' := t.numberScalars scalar
  have eq (j : Fin (pairedTableParameters (k+1) s + U)) :
      (∑ team, rows team j) = ∑ team, DiagonalTallyRAM.tallyRow t' team j :=
    sum_nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i u j
  have sumFits (j : Fin (pairedTableParameters (k+1) s + U)) :
      (∑ team, rows team j) < 2^b.physical.tally (k+1) := by
    refine Fin.addCases (fun p => ?_) (fun g => ?_) j
    · exact ((eq (Fin.castAdd U p)).trans (DiagonalTallyRAM.tallyRow_parameter t' p)).le.trans_lt (param p)
    · exact ((eq (Fin.natAdd (pairedTableParameters (k+1) s) g)).trans (DiagonalTallyRAM.tallyRow_gadget t' g)).le.trans_lt
        (gcount (scalar.symm g))
  refine ⟨fit₀,fun team j => ?_,sumFits,fun g => ?_⟩
  · exact (Finset.single_le_sum (fun j _ => Nat.zero_le (rows j _)) (Finset.mem_univ team)).trans_lt (sumFits j)
  · exact ((eq (Fin.natAdd (pairedTableParameters (k+1) s) g)).trans (DiagonalTallyRAM.tallyRow_gadget t' g)).le.trans_lt
      (gmult (scalar.symm g))

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPassingSeedSource

/-! # The reported suffix after an original birth bank

An original site's private work and incidence words occupy its full intrinsic
extent. The operand scan reads the separately emitted report suffix after that
extent. Appending those report reads preserves the original site's observations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

/-- Read the original private and incidence words up to the site's intrinsic
extent, then read the physical report tape starting at its actual address. -/
def birthReportBank (extent report : ℕ) (original physical : ℕ → Bool) (k : ℕ) : Bool :=
  if k < extent then original k else physical (report+(k-extent))

/-- Every real original work and incidence position is kept verbatim. -/
theorem birthReportBank_before {extent k : ℕ} (report : ℕ) (original physical : ℕ → Bool) (hk : k<extent) :
    birthReportBank extent report original physical k = original k := ite_eq_left hk

/-- Every true supplemental position reads its offset in the final physical report. -/
theorem birthReportBank_after (extent report : ℕ) (original physical : ℕ → Bool) (k : ℕ) :
    birthReportBank extent report original physical (extent+k) = physical (report+k) := by
  simp only [birthReportBank,not_lt_of_ge (Nat.le_add_right extent k),ite_false,Nat.add_sub_cancel_left]

end Packing.DeckGrid.WiredWitness

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse CellAddresses BottomGridBank BottomReports Inherited GridBoxes
open GridPlacement Cover TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar Diagonal.CellEntries Diagonal.ExternalSew
open DiagonalTallyCellReports
open scoped Classical
set_option maxHeartbeats 1600000

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)

/-- The native bottom grid uses decidable equality of its physical deck vertices. -/
noncomputable local instance overlaySeedDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "Tile₀" => (Fin q → Deck (depth+2))
local notation "tiles" => GridHosts.tileCount q depth
local notation "lane₀" => GridHosts.wiredLane G tiles Fintype.card_pos
local notation "width₀" => (fun _ : Fin tiles => GridHosts.inputBlockWidth r n q depth)
local notation "net₀" => W.routedFine position
local notation "owner₀" => cell position W.route
local notation "packing₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "grouped₀" => W.seedGrouped position
local notation "wired₀" => wiredGrid G q depth order position
local notation "h₀" => seedChannelWidth n r q depth
variable {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin np) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2)) {copies : ℕ}
    (physicalBank : ℕ → Bool) (slot base : ℕ) (z : Fin copies → W.Hidden position)
local notation "slab" => W.seedSlab position code sites edges ports c
local notation "wide₀" => BottomRepeat.wide grouped₀ copies
local notation "fs" => W.nativeFactors position code sites edges ports c
local notation "pr" => W.seedBorn position code sites edges ports channels groups c
local notation "cap₀" => seedSiteCapacity n r q depth


variable {l : ReportLayout} (out : ReportCell l) (before after : List ReportBundle)
    (boxes : List (List Factor)) (original : ℕ → Bool)

private abbrev realCursor {l : ReportLayout} (out : ReportCell l) (before : List ReportBundle) :=
  out.privateWires+out.supplied+l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum

/-- Construct the complete reported seed source from its actual original local
bank and the physical cell tape. The native birth test runs before the report
region and the report offsets are supplied by the cell's preceding bundles. -/
noncomputable def PassingSeedSource.ofBirth
    (sequence : out.bundles = before ++ W.seedUseBundle position code sites edges ports channels groups c slot base copies physicalBank :: after)
    (tape : ∀ k < out.bits.length, physicalBank (out.privateWires+out.supplied+k) = (out.bits[k]?).getD false)
    (window : ∀ (i : Fin copies) (j : Fin (slab).stride), physicalBank (base+i.val*(slab).stride+j.val) = original (i.val*(slab).stride+j.val))
    (guesses : ∀ (i : Fin copies) (j : Fin (slab).guessed), original (i.val*(slab).stride+j.val) =
      ((guessedWords net₀ owner₀ c edges).symm (z i c)) j)
    (seen : ((pr copies).observe original).isSome = true)
    (valid : ∀ row ∈ reportRows base (slab).orig cap₀ copies (realCursor out before) fs, row.Valid boxes physicalBank) :
    W.PassingSeedSource position code sites edges ports channels groups c physicalBank slot base z l := by
  let site := pr copies
  let report := realCursor out before
  let bank := birthReportBank site.size report original physicalBank
  have localSite : site.Local := BottomGridBank.born_local net₀ owner₀ position packing₀ width₀ order lane₀
    (W.seedLane_aligned position) sites edges ports channels groups c
    (fun v => W.routedRules position (sidecarReport code) v.val) (3*cap₀) cap₀ copies
    (W.seed_stride_le position c) ((slab).reportFits)
  have hw : site.work = copies*(slab).stride := rfl
  have workBound (i : Fin copies) (j : Fin (slab).stride) : i.val*(slab).stride+j.val < site.size := by
    have h := Nat.add_lt_add_left j.isLt (i.val*(slab).stride)
    have next := Nat.mul_le_mul_right (slab).stride i.isLt
    rw [Nat.succ_mul] at next
    exact (h.trans_le (next.trans hw.symm.le)).trans_le (Nat.le_add_right site.work site.incoming)
  refine ⟨bank,site.size,boxes,out,before,after,sequence,tape,?_,?_,?_,?_,valid⟩
  · intro i j
    exact (window i j).trans (birthReportBank_before report original physicalBank (workBound i j)).symm
  · intro i j
    change birthReportBank site.size report original physicalBank (site.size+j.val*copies+i.val) =
      physicalBank (report+j.val*copies+i.val)
    simpa only [Nat.add_assoc] using birthReportBank_after site.size report original physicalBank (j.val*copies+i.val)
  · intro i j
    have within : j.val < (slab).stride := by
      have fit := (slab).fineFits
      have bound := j.isLt
      simp only [Slab.stride,Slab.orig,bottomStride]
      omega
    exact (birthReportBank_before report original physicalBank (workBound i ⟨j.val,within⟩)).trans (guesses i j)
  · have same : site.observe bank = site.observe original :=
      localSite _ _ fun j hj => birthReportBank_before report original physicalBank hj
    exact (congrArg Option.isSome same).trans seen

/-- Each original incidence suffix position in the spliced bank still gives the
true original read, even when the adjacent report has arbitrary Boolean values. -/
theorem birthReportBank_input (report : ℕ) (original physical : ℕ → Bool)
    (j : Fin (incoming wide₀ c)) :
    birthReportBank (pr copies).size report original physical (copies*(slab).stride+j.val) =
      original (copies*(slab).stride+j.val) :=
  birthReportBank_before report original physical (Nat.add_lt_add_left j.isLt _)

/-- Passing observations and row checks on the original local bank, before the
physical cell's report suffix is attached. -/
structure SeedBirthReceipt (copies base : ℕ) (layout : Slab) (birth : Site) (factors : List Factor)
    (bundle : ReportBundle) (physicalBank : ℕ → Bool) (guess : Fin copies → Fin layout.guessed → Bool)
    (l : ReportLayout) (original : ℕ → Bool) where
  /-- Actual local box rows on which the supplemental validity check runs. -/
  boxes : List (List Factor)
  /-- Physical cell report containing this original bundle. -/
  out : ReportCell l
  /-- Other bundles preceding this original bundle in the actual cell. -/
  before : List ReportBundle
  /-- Other bundles following this original bundle in the actual cell. -/
  after : List ReportBundle
  /-- The reported cell carries the exact source and both chronological neighbors. -/
  sequence : out.bundles = before ++ bundle :: after
  /-- All physically emitted suffix bits occupy their reported address. -/
  tape : ∀ k < out.bits.length, physicalBank (out.privateWires+out.supplied+k) = (out.bits[k]?).getD false
  /-- The source's actual work window is the offset-zero birth region for each copy. -/
  window : ∀ (i : Fin copies) (j : Fin layout.stride), physicalBank (base+i.val*layout.stride+j.val) = original (i.val*layout.stride+j.val)
  /-- The original guessed words encode the chosen hidden assignment. -/
  guesses : ∀ (i : Fin copies) (j : Fin layout.guessed), original (i.val*layout.stride+j.val) =
    guess i j
  /-- The actual original birth observations pass. -/
  seen : (birth.observe original).isSome = true
  /-- All rebased marked operand rows agree with their checked physical box entries. -/
  rows : ∀ row ∈ reportRows base layout.orig layout.capReport copies
    (out.privateWires+out.supplied+l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum) factors,
    row.Valid boxes physicalBank

/-- The concrete physical checks for this named wired site, indexed by its
actual original work and incidence bank. -/
noncomputable abbrev CheckedBirthData (l : ReportLayout) (original : ℕ → Bool) :=
  SeedBirthReceipt copies base (slab) (pr copies) fs
    (W.seedUseBundle position code sites edges ports channels groups c slot base copies physicalBank)
    physicalBank (fun i => (guessedWords net₀ owner₀ c edges).symm (z i c)) l original

namespace CheckedBirthData

variable {W position code sites edges ports channels groups c physicalBank slot base z original}
variable (data : W.CheckedBirthData position code sites edges ports channels groups c physicalBank slot base z l original)

/-- Append the actual physical report words to these already checked original
birth inputs and retain the observed physical row sequence. -/
noncomputable def passingSource : W.PassingSeedSource position code sites edges ports channels groups c physicalBank slot base z l :=
  PassingSeedSource.ofBirth W position code sites edges ports channels groups c physicalBank slot base z
    data.out data.before data.after data.boxes original data.sequence data.tape data.window data.guesses data.seen data.rows

/-- The source produced from the physical receipt preserves every original
typed incidence coordinate. -/
theorem passingSource_input (j : Fin (incoming wide₀ c)) :
    data.passingSource.birthBank (copies*(slab).stride+j.val) = original (copies*(slab).stride+j.val) :=
  birthReportBank_input W position code sites edges ports channels groups c (realCursor data.out data.before) original physicalBank j

end CheckedBirthData

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeSeedPathUse

/-! # The power slot read by a chronological operand of the native cube evaluator

The stable owner-cell directory identifies each occurrence with a particular
leaf, copy, grammar parameter and bit. Its physical site can therefore use
the incident words reconstructed specifically for that slot.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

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

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance reportPowerTeams {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j


open Inherited BorderVNP.Cube.Physical DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open GridPlacement CellSparse GridBoxes BottomReports
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

variable (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position)
    {cn cd blocks cb ch ck cs : ℕ} {Cell : Type} [DecidableEq Cell]
    {cell : (network p fit position free count M bottom installed q).Site → Cell}
    (slot : LiveBit (network p fit position free count M bottom installed q) cell ↪ Slot cn cd blocks (ch*cb))
    (path : Physical.Path (network p fit position free count M bottom installed q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))

variable {N : ℕ} (origin : Fin N ≃ Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2)))
    (code : PairedParameters k s ↪ ℕ)
    {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : (Fin r × Fin (publicWidth (tapeTemplate p fit pins))) ↪ Fin np)
    (channels : ((Fin axes → Deck (gridDepth+2)) × Direction axes) ↪ Fin qe)
    (groups : Fin (tileCount axes gridDepth) ↪ Fin qa)
    (boxSlot offset : Fin N → ℕ) (physical : Fin N → ℕ → Bool)

attribute [local instance] WiredWitness.reportDeckEq

local notation "fan₀" => EnrichedOuter.fan S
local notation "Weight" => WeightSites (k+1) _ r (Fin.last k)
local notation "start₀" => W.retainedReportStart position origin
local notation "bundle₀" => W.retainedBundle (copies := copies) position origin code sites edges ports channels groups boxSlot offset physical
local notation "mark₀" => W.reportMark position origin code sites edges ports start₀ bundle₀ (fun _ => rfl)
local notation "tag₀" => tags p fit W position free count M bottom installed y hy pos hg q z
local notation "seed₀" => pathSeedInput p fit W position free count M bottom installed y hy pos hg q z slot path bank

/-- The nested team coordinate for a reported copy uses its original row-major
leaf and batch. The current processing team can own a different group of sites. -/
def reportPathSlot (fan depth : ℕ) {copies exp : ℕ} {Param : Type} (leaf : Fin (fan^depth))
    (i : Fin copies) (j : Param × Fin exp) : PowerSlot (Port fan (Fin copies × Unit) depth) Param exp :=
  ((portEquiv fan (Fin copies × Unit) depth).symm (leaf,i,()),j)

private theorem source_pathUse (j : Fin N) (h : Fin (bundle₀ j).positions.length) (i : Fin copies) :
    let u := W.sidecarEquiv position code sites edges ports (origin j).2 (start₀ j) h
    let w0 := reportPathSlot fan₀ T (origin j).1 i u.val
    let seed := seed₀ w0
    (∀ t : Fin copies, (W.seedGrid position).read (W.seedTags (Gadget := Gadget) position (z (origin j).1 t))
      (seed t).edges (seed t).ports (origin j).2 ≠ 0) →
    (∀ lane, physical j (offset j+i.val*(W.seedUseHeader position (origin j).2 (boxSlot j) (offset j) copies).stride+lane.val) =
      physicalBits (GridPlacement.cell position W.route) position (z (origin j).1 i)
        (routedPacking position W.route (fun _ => le_rfl)) edges ports (origin j).2
        (fun e => (seed i).edges e.val) (fun f => (seed i).ports f.val) lane) →
    (bundle₀ j).uses (finProdFinEquiv (h,i)) =
      (tag₀).words.localUse (pathEdges slot path) (fun _ f => bank f.val) w0.1 w0.2.1 w0.2.2 := by
  intro u w0 seed alive physicalBitsAt
  let ix := portEquiv fan₀ (Fin copies × Unit) T
  have idx : ix w0.1 = ((origin j).1,i,()) := ix.apply_symm_apply _
  have ownerAt : (W.seedWords (Gadget := Gadget) position (z (origin j).1 i)).site ((),u.val) = (origin j).2 := u.property
  have aliveAt : ∀ t : Fin copies, (W.seedGrid position).read (W.seedTags (Gadget := Gadget) position (z (ix w0.1).1 t))
      (seed t).edges (seed t).ports ((W.seedWords (Gadget := Gadget) position (z (ix w0.1).1 (ix w0.1).2.1)).site
        ((ix w0.1).2.2,w0.2)) ≠ 0 := by
    rw [idx]
    exact fun t => (congrArg (fun c => (W.seedGrid position).read
      (W.seedTags (Gadget := Gadget) position (z (origin j).1 t)) (seed t).edges (seed t).ports c) ownerAt).trans_ne (alive t)
  have selected := W.seedUseBundle_selected position code sites edges ports channels groups (origin j).2 (boxSlot j) (offset j)
    copies (z (origin j).1 i) (fun e => (seed i).edges e.val) (fun f => (seed i).ports f.val) (physical j) i h physicalBitsAt (alive i)
  have seen := path_localUse_seed p fit W position free count M bottom installed y hy pos hg q z slot path bank w0 aliveAt
  change _ = (W.seedGrid position).read (W.seedWords (Gadget := Gadget) position (z (ix w0.1).1 (ix w0.1).2.1)).selected
    (seed (ix w0.1).2.1).edges (seed (ix w0.1).2.1).ports ((W.seedWords (Gadget := Gadget) position
      (z (ix w0.1).1 (ix w0.1).2.1)).site ((ix w0.1).2.2,w0.2)) ((ix w0.1).2.2,w0.2) at seen
  rw [idx] at seen
  change _ = (W.seedGrid position).read (W.seedWords (Gadget := Gadget) position (z (origin j).1 i)).selected
    (seed i).edges (seed i).ports ((W.seedWords (Gadget := Gadget) position (z (origin j).1 i)).site ((),u.val)) ((),u.val) at seen
  rw [ownerAt] at seen
  exact selected.trans seen.symm

variable {C : ℕ} (owner : Fin N → Fin C) (team : Fin C → ℕ) (current : ℕ)
    {l : ReportLayout} (reports : List (ReportCell l)) (cells : Fin reports.length ≃ {c : Fin C // team c = current})
    (grouped : ∀ i : Fin reports.length, reports[i].bundles =
      (BundleDirectory.sourceRows owner (cells i).val.val).map
        (W.retainedBundle (copies := copies) position origin code sites edges ports channels groups boxSlot offset physical))
local notation "wide₀" => BottomRepeat.wide (W.seedGrouped position) copies
local notation "bundleInput₀" => pathBundleInput p fit W position free count M bottom installed y hy pos hg q z slot path bank
local notation "source₀" => W.reportUseEquiv position origin code sites edges ports start₀ bundle₀ (fun _ => rfl)
  owner team current reports cells grouped (fun _ => rfl)

/-- A native source's incidence suffix agrees on every lane with the input
recovered for this occurrence at its retained physical site. -/
def SourceBirthSuffix (j : Fin N) (h : Fin (bundle₀ j).positions.length) (i : Fin copies)
    (source : W.PassingSeedSource position code sites edges ports channels groups (origin j).2
      (physical j) (boxSlot j) (offset j) (z (origin j).1) l) : Prop :=
  let c := (origin j).2
  let u := W.sidecarEquiv position code sites edges ports c (start₀ j) h
  let a := bundleInput₀ (reportPathSlot fan₀ T (origin j).1 i u.val)
  let slab := W.seedSlab position code sites edges ports c
  ∀ f : Fin (incoming wide₀ c), source.birthBank (copies*slab.stride+f.val) =
    inputWords wide₀ channels groups c (fun e => a.edges e.val) (fun t => a.ports t.val) f

include grouped in
set_option maxHeartbeats 2200000 in
/-- The chronological ledger operand at a passing routed site records precisely
the parameter and binary weight read by the sewn cube path at its original slot.
The incidence suffix may be reconstructed separately for every occurrence. -/
theorem occurrencePair_pathUse (observed : ∀ (j : Fin N) (h : Fin (bundle₀ j).positions.length) (i : Fin copies),
    ∃ source : W.PassingSeedSource position code sites edges ports channels groups (origin j).2
      (physical j) (boxSlot j) (offset j) (z (origin j).1) l,
      SourceBirthSuffix p fit W position free count M bottom installed y hy pos hg q z slot path bank
        origin code sites edges ports channels groups boxSlot offset physical j h i source)
    (u : UseOccurrence reports) :
    let a := source₀ u
    let w0 := reportPathSlot fan₀ T a.2.val.1 a.1 a.2.val.2
    occurrencePair reports u = (code a.2.val.2.1, if (tag₀).words.localUse (pathEdges slot path)
      (fun _ f => bank f.val) w0.1 w0.2.1 w0.2.2 then 2^a.2.val.2.2.val else 0) := by
  let value (i : Fin copies) (v : Fin (fan₀^T) × (PairedParameters k s × Fin (Nat.clog 2 (r*(2*k+1)+1)))) :=
    let w0 := reportPathSlot fan₀ T v.1 i v.2
    (tag₀).words.localUse (pathEdges slot path) (fun _ f => bank f.val) w0.1 w0.2.1 w0.2.2
  have each (j : Fin N) (h : Fin (bundle₀ j).positions.length) (i : Fin copies) :
      (bundle₀ j).uses (finProdFinEquiv (h,i)) = value i (mark₀ j h).val := by
    let c := (origin j).2
    let source := W.sidecarEquiv position code sites edges ports c (start₀ j) h
    let w0 := reportPathSlot fan₀ T (origin j).1 i source.val
    let a := bundleInput₀ w0
    obtain ⟨checked,hs⟩ := observed j h i
    have passed := W.seedPassingCopy (Gadget := Gadget) position code sites edges ports channels groups c a
      (physical j) (boxSlot j) (offset j) (z (origin j).1) checked hs
    exact source_pathUse p fit W position free count M bottom installed y hy pos hg q z slot path bank origin code sites
      edges ports channels groups boxSlot offset physical j h i (fun t => (passed t).2) (passed i).1
  have chosen := ownedUse_bit reports owner team current cells bundle₀ grouped (W.weightRow position origin) (fun _ => rfl)
    mark₀ value each u
  have fields := W.reportUse_fields position origin code sites edges ports start₀ bundle₀ (fun _ => rfl) owner team current
    reports cells grouped (fun _ => rfl) u
  intro a w0
  change occurrencePair reports u = (code a.2.val.2.1, if value a.1 a.2.val then 2^a.2.val.2.2.val else 0)
  exact congrArg₂ Prod.mk fields.1
    (congrArg₂ (fun (b : Bool) (j : ℕ) => if b then 2^j else 0) chosen fields.2)

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates

/-! # Native greedy owners on the registered planner coordinates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube Cube.Physical

/-- The actual greedy owner remains the owner of the declared packet when
the emitter layout and its receiving cells are reindexed together. -/
theorem Layout.greedyOwner_reindex {T : Type*} [Fintype T] {R : ℕ} {physical planner : Layout}
    (same : physical=planner)
    (label : Fin physical.cube.cells → Cube.Label (physical.cube.n+1) physical.cube.header.d)
    (recv : T → Fin physical.cube.cells) (widths : T → ℕ)
    {owner : (Cube.Packet planner.cube.n planner.cube.header.d planner.cube.header.blocks →
        Cube.Selector planner.cube.n planner.cube.K planner.cube.h) → Fin planner.cube.header.d → Fin (R+1)}
    (auth : HEq owner (greedyOwner (blocks:=physical.cube.header.blocks) (K:=physical.cube.K) (h:=physical.cube.h)
      R physical.cube.b physical.cube.s label recv widths)) :
    owner=greedyOwner (blocks:=planner.cube.header.blocks) (K:=planner.cube.K) (h:=planner.cube.h)
      R planner.cube.b planner.cube.s
      (cast (congrArg (fun t : Layout => Fin t.cube.cells → Cube.Label (t.cube.n+1) t.cube.header.d) same) label)
      (cast (congrArg (fun t : Layout => T → Fin t.cube.cells) same) recv) widths := by
  subst planner
  exact eq_of_heq auth

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end
