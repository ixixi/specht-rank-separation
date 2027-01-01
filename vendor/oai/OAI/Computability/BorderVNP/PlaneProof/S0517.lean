module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0500
public import OAI.Computability.BorderVNP.PlaneProof.S0512
public import OAI.Computability.BorderVNP.PlaneProof.S0458B
public import OAI.Computability.BorderVNP.PlaneProof.S0342
public import OAI.Computability.BorderVNP.PlaneProof.S0444
public import OAI.Computability.BorderVNP.PlaneProof.S0347
public import OAI.Computability.BorderVNP.PlaneProof.S0495
public import OAI.Computability.BorderVNP.PlaneProof.S0467
public import OAI.Computability.BorderVNP.PlaneProof.S0491
public import OAI.Computability.BorderVNP.PlaneProof.S0500B
public import OAI.Computability.BorderVNP.PlaneProof.S0495B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalChosenSignedCalendar

/-! # Common choice of the physical signed verifier, packet, and native time budget -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Branch Crossing Cover Epoch Packing DeckGrid PackedHistoryCircuit RoutingISA VPVNP
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter TeamScales
open Packing.Inherited FrozenTape ExternalSew TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open RoutingISA.SignedTaskArena _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    {S : SiteSchedule G} (cube : FixedCube K) {extra E deg Q a₀ b₀ j : ℕ}
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} scales (E+1) deg Q a₀ b₀ j)
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ)

/-- The selected physical geometry ceiling, signed packet installation and per-directory emissions at one length. -/
def CalendarOutputAt (c k factor A n : ℕ) : Prop :=
  let g := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
  let r := stretch b.ρ n
  let d := CoverScale.initialDepth (Cube D) r n-1
  let tiles := GridHosts.tileCount (Fintype.card (Epoch.Cube D)) d
  let T := epochs scales.τ n
  let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
  let copies := TeamScales.width n scales.α
  let R := b.physical.teamsPred n
  NativeGeometryWindow (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) n r
    (b.physical.word n) (R+1) tiles ((fan S)^T*tiles)
    (routingRows (boundaryShape S (d+1) T) cells ((fan S)^T*tiles) ((R+1)*tiles)) ∧
  SignedReaderInstallAt (aux:=φ ∘ cube.table) (q:=q) cube b (cube.signedSiteProgram G) adv c k factor
    (4*(E+2)) (8*(11920000+1500000+16008100*A+37)) n ∧
  ∀ {teams time pins link inner : ℕ} {Edge : Type} (wiring : Wiring teams r time pins link inner n Edge)
    (order : Fin tiles ≃ (Fin (Fintype.card (Epoch.Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Epoch.Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (desc : ℕ) (number : G.Entry → ℕ),
    let dir := b.signedStartupDirectory n desc
    let physical : Directory.Layout := {dir with sites := tiles, entries := (fan S)^T*tiles}
    physical = dir ∧ SignedPacketInputBounds S (d+1) T cells ((R+1)*tiles) (60*logWidth r n) (b.physical.word n)
      (logWidth r n) E A g (Boundary.seedFormat wiring order position copies) physical rfl number

/-- A positive common header has a canonical zero-traffic layout on exactly the same physical links. -/
def CalendarBlankAt (c k n : ℕ) : Prop :=
  let r := stretch b.ρ n
  let R := b.physical.teamsPred n
  let T := adv (adviceScale b.σ b.ρ n)
  let symbols := alphabet scales.α n
  let X := (R+1)*exterior ((scales.τ:ℝ)/5) r n
  let blocks := blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1))
  let cap := declarationCap cube.pred symbols blocks cube.b cube.h cube.width
  let reserve := SeedPlan.profileReserve r n
  let tally := b.physical.tally n
  ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {C : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch C)
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    (reader : ChosenReader chart (R+1) r (b.physical.multBits n) tally (b.physical.word n) (T+6)),
    reader.charge ≤ c*(T+1)^k →
    let dim := pairedTableParameters (l+1) size+Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    let len := PositiveFields.width reserve cube.pred symbols cap (R+1) dim tally
    ∃ blank : Routing.WireLayout (R+1) r (b.physical.link n),
      blank.header = len ∧ 0<blank.header ∧ blank.width=(fun _ _ => 0) ∧
      ∀ (later : Routing.WireLayout (R+1) r (b.physical.link n)) (same : later.header=blank.header)
        (bits : List Bool) (old : bits.length=blank.header),
        exterior blank bits old (fun _ _ _ => false) =
          exterior later bits (old.trans same.symm) (fun _ _ _ => false)

/-- The complete addressed signed task for every charged chart on this length. -/
def CalendarTaskAt (c k headerFactor C power n : ℕ) : Prop :=
  ∀ l, n=l+1 →
  let r := stretch b.ρ n
  let R := b.physical.teamsPred n
  let W := b.physical.word n
  let link := b.physical.link n
  let lit := literal scales.α n
  let start := CoverScale.initialDepth (Epoch.Cube D) r n
  let V := CoverScale.sites (Epoch.Cube D) start
  let T := epochs scales.τ n
  let entries := (epochCopies S)^T*V
  let reserve := SeedPlan.profileReserve r n
  let symbols := alphabet scales.α n
  let X := (R+1)*exterior ((scales.τ:ℝ)/5) r n
  let cap := declarationCap cube.pred symbols (blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1)))
    cube.b cube.h cube.width
  let lim := adv (adviceScale b.σ b.ρ n)
  ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (R+1) r W W W (lim+6)), reader.charge≤c*(lim+1)^k →
    let par := pairedTableParameters (l+1) size
    let scalars := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    let len := PositiveFields.width reserve cube.pred symbols cap (R+1) (par+scalars) W
    let initial : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
    let query := Fintype.card (Board.Physical par (lim+6) W (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
    let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
    ∀ (desc ceiling outputs field : ℕ) (dirs : GeometryDirectories), 1≤field →
      GeometryAdviceRate.packetWords ceiling reserve outputs field*W ≤ r*width n (95/100:ℝ) →
      let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
      let task := b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling outputs field dirs
      let raw := rawAddress initial reserve cube.pred symbols cap
      task.ScalarRoom W query guesses reader.gates (C*(r*n+1)^power) ∧
        task.endAddress W query guesses reader.gates < 2^W ∧
        initial.next ≤ task.cube.header.header ∧ raw+(R+1)*(par+scalars)*W = initial.ibase ∧
        initial.frame+30 < 2^W ∧ initial.ibase+(par+2)*(lim+6) ≤ task.tallyBits ∧
        initial.hbase+(par+2)*(lim+6) ≤ task.tallyBits ∧
        initial.dense+(6+3*reader.gates+query)*W ≤ task.tallyBits

/-- All five phase budgets with coefficients from the actual fixed signed program. -/
noncomputable def EpochScales.chosenSignedWindows (scales : EpochScales S (cube.pred+1) extra)
    (E n r : ℕ) :=
  let selector := Cube.Tally.selectorWidth cube.pred cube.copies cube.h
  let routeK := 512*(cube.pred+1+selector+1)
  let fixed := (CubeConstants.install (cube.cubeID G)).slots
  let args := Cube.Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width
  let finish := Evaluator.ScheduleClock.cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width args
  let read := Cube.TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width
  scales.signedWindows (E+2) routeK fixed finish read n r

/-- At an admitted length all the phase, field-reader, packet, sparse-burst,
and frozen-site estimates refer to this same scheduled batch. -/
structure SignedCalendarAt (cube : FixedCube K) {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1))
    (φ : K →+* F) (q : ℕ) (hm : 0 < m) (header C A₀ a B₀ b₁ J j outputCoeff addr pow cut : ℕ)
    (adv : ℕ → ℕ) (c k factor n : ℕ) : Prop where
  /-- Cut, initial capacity, and primitive table bounds at this length. -/
  length : LengthBudget b cut n
  /-- Checked sparse geometry frames and their measured total work. -/
  receipt : selectedReceiptAt.{0,1} S scales C p n (stretch b.ρ n)
  /-- One true augmented seed machine with its measured phase sizes and public tape bound. -/
  seed : SignedSeedAt G scales hm header Q A₀ a B₀ b₁ J j n (stretch b.ρ n)
  /-- Private cell validator on original received inputs. -/
  privateCell : PrivateCellBudgetAt 3076 (tableLimit G) (breadth+10) (sourcePower+1) (16*(G.count+1)) 1 (E+2) n (stretch b.ρ n)
  /-- The greatest genuine paid-or-cube scalar index fits the checked
  digit bound of the private validator. -/
  sourceDigits : let g := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    (g-1).size+1 ≤ breadth*(logWidth (stretch b.ρ n) n+1)^sourcePower
  /-- Every cell's reported multiplicity consumes one full hardware word. -/
  reportDigits : b.physical.word n ≤ (logWidth (stretch b.ρ n) n+1)^(E+2)
  /-- Measured copy lengths and sparse private interpreter steps. -/
  sparse : SparseExterior.PrivateCallsAt 3076 (tableLimit G) (breadth+10) (sourcePower+1) (16*(G.count+1)) 1 (E+2) n (stretch b.ρ n)
  /-- Curve and integer multiplicities fit the real tape fields. -/
  tally : ReaderTallyInputsAt cube b n
  /-- Real signed program and its timed reference packet on the fixed geometry. -/
  sites : SignedSitesAt G cube b φ q adv c k n
  /-- The five numerical charges together lie inside the timed simulator. -/
  time : let r := stretch b.ρ n
    let win := scales.chosenSignedWindows cube E n r
    win.core+win.before+win.argumentsCalls+win.finish+win.reader ≤ ticks ((scales.τ:ℝ)/5) r n
  /-- Charged frozen output, installed reader, and true word bounds on every original roster. -/
  output : CalendarOutputAt cube b φ q adv c k factor outputCoeff n
  /-- An initial zero-traffic layout for the true positive header and every later routed word. -/
  blank : CalendarBlankAt cube b φ q adv c k n
  /-- Signed address space and common raw header on the physical task. -/
  task : CalendarTaskAt cube b φ q adv c k header addr pow n

/-- Select the cube, shortening, fixed-source bounds and stretched batch before
any polynomial advice bound, field reader, candidate or pin assignment. Afterwards
one length threshold obtains every physical estimate for that characteristic. -/
theorem exists_chosen_signed_calendar (G : PaidIdentity F D m) (φ : K →+* F) (q : ℕ) [CharP F q]
    (hm : 0 < m) (minimum : ℕ) :
    ringChar F = q ∧
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule G, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{1} z) ∧
    ∀ extra : ℕ, ∃ scales : EpochScales S (cube.pred+1) extra, ∃ C p : ℕ,
    ∀ E : ℕ, ∃ outputCoeff : ℕ, ∀ headerExtra Qextra sourceDigitCoeff sourceDigitPower : ℕ,
    let header := 8+headerExtra
    let Q := Qextra+1
    let g := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    let breadth := max ((g-1).size+1) sourceDigitCoeff
    ∃ A₀ a B₀ b₁ J j : ℕ, ∀ limit : ℝ, 0 < limit →
    ∃ b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourceDigitPower+1),
      b.ω ≤ limit ∧ ∀ cut : ℕ, ∀ adv : ℕ → ℕ, PolynomiallyBounded adv → ∀ c k factor : ℕ,
      ∃ addr pow : ℕ, ∀ᶠ n : ℕ in atTop,
        SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₁ J j outputCoeff addr pow cut adv c k factor n := by
  refine ⟨ringChar.eq F q,?_⟩
  obtain ⟨cube,width,S,physical,select⟩ := exists_signed_seed_schedule G φ q hm minimum
  refine ⟨cube,width,S,physical,?_⟩
  intro extra
  obtain ⟨scales,C,p,choose⟩ := select extra
  refine ⟨scales,C,p,?_⟩
  intro E
  obtain ⟨outputCoeff,outputs⟩ := scales.exists_charged_signed_output cube φ q E
  refine ⟨outputCoeff,?_⟩
  intro headerExtra Qextra sourceDigitCoeff sourceDigitPower header Q g breadth
  let sel := Cube.Tally.selectorWidth cube.pred cube.copies cube.h
  let routeK := 512*(cube.pred+1+sel+1)
  let fixed := (CubeConstants.install (cube.cubeID G)).slots
  let packet := Cube.Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width
  let finish := Evaluator.ScheduleClock.cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width packet
  let read := Cube.TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width
  obtain ⟨A₀,a,B₀,b₁,J,j,batch⟩ := choose header E (5*(E+2)) Q 3076 (tableLimit G) (breadth+10)
    (sourceDigitPower+1) (16*(G.count+1)) 1 (E+2) (E+2) routeK fixed finish read
  refine ⟨A₀,a,B₀,b₁,J,j,?_⟩
  intro limit positive
  obtain ⟨b,cap,all⟩ := batch limit positive
  refine ⟨b,cap,?_⟩
  intro cut adv poly c k factor
  obtain ⟨addr,pow,tasks⟩ := b.eventually_frozen_signed_task cube φ q adv poly c k header
  refine ⟨addr,pow,?_⟩
  have output := outputs b (le_max_left ..) adv poly c k factor
  have blank := b.eventually_blank_signed_layout (aux := φ ∘ cube.table) (q := q) cube adv poly c k
  filter_upwards [all cut adv poly c k,output,blank,tasks] with n bounds emit free fits
  let r := stretch b.ρ n
  have digits : (g-1).size+1 ≤ breadth*(logWidth r n+1)^sourceDigitPower :=
    (le_max_left _ _).trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))
  have report : b.physical.word n ≤ (logWidth r n+1)^(E+2) :=
    Nat.pow_le_pow_left (Nat.le_succ (logWidth r n)) _
  refine ⟨bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2.1,digits,report,bounds.2.2.2.2.1,
    bounds.2.2.2.2.2.1,bounds.2.2.2.2.2.2.1,bounds.2.2.2.2.2.2.2,emit,free,?_⟩
  exact fun l hn => fits l hn ⟨bounds.2.2.1.choose⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenPacketEmitterCharge

/-! # Cost of the fixed signed emitter before every private verifier input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.History.Native CellPacketGeometry.LiveWords
open Packing.CellAddresses Packing.CellAddressPhysical Packing.RoutingOutputs CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ParseBatchSort
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies : ℕ}
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (σ : Type) [Fintype σ] {reserve : ℕ}
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d

local notation "w" => 60*logWidth r n
local notation "sh" => boundaryShape S (d+1) T
local notation "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "epochFmt" => ProgramSchemas.epoch S (d+1) w fmt T
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "J" => (fan S)^T * tiles
local notation "g₁" => inputBlockWidth r n axes d
variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (extend : 60*logWidth r n ≤ packetWidth)
    (dir : Directory.Layout) (number : e.Entry → ℕ) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (ownerFits : k ≤ packetWidth)
local notation3 (prettyPrint := false) "publicDir" => {dir with sites := tiles, entries := J}
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local notation3 (prettyPrint := false) "old₁" => (originalPins sitePos offs : Fin J → Fin (sh).sites)
local notation3 (prettyPrint := false) "schema₁" => (epochFmt).schema.append (Sewn.schema (2*(sh).edges+6*(R+1)*tiles) w)
local notation3 (prettyPrint := false) "final₁" => FinalTies.tieSchema ((sh).edges+4*(R+1)*tiles) ((R+1)*tiles) packetWidth

variable {qbits tagCap control : ℕ} (arena stride gap desc gadgets digits : ℕ) (controls : Fin control → Fin (2^packetWidth))
    (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
    (keyFits : 60*logWidth r n≤qbits) (sitesFit : (boundaryShape S (d+1) T).sites<2^qbits)
    (keysFit : cells+1<2^k) (sw : ∀ j, ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).width j≤packetWidth)
    (pad : (roster (boundaryShape S (d+1) T).sites ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))) (FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth)).length<2^qbits) (dest hdr : ℕ)

local notation3 (prettyPrint := false) "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "tpl₁" => template schema₁ final₁ boxes₁ hs hf priv₁ reports₁

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0434B (oldWire)

local notation3 (prettyPrint := false) "rep₀" => FinalReports.Spare.reports (C:=cells) (g:=gadgets)
  (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "priv₀" => FinalReports.Spare.priv (C:=cells) (g:=gadgets)
  (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "tpl₀" => template schema₁ final₁ boxes₁ hs hf priv₀ rep₀
local notation3 (prettyPrint := false) "packet₀" => frozenPacketEmitter (reserve:=reserve) S G order position σ
  actual count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits
  controls hs hf keyFits sitesFit keysFit sw pad dest hdr
local notation "liveCount" => (R+1)*tiles
local notation3 (prettyPrint := false) "written" => signedGridOutputCount ((sh).edges+4*(R+1)*tiles)
  cells J liveCount control (Total (tpl₀).publicDepth (tpl₀).chunkDepth)

omit [Fintype Edge] in
/-- The fixed signed emitter and all bits of its native output satisfy the
reservation charge, with the real original descriptor slots, spare cell,
absolute directory marks and widened source. The native clock is independent
of the later chart or any potentially malformed profile word. -/
theorem frozenPacketEmitter_charge (E A controlsCap : ℕ) (hpos : 1 ≤ logWidth r n)
    (nv : packetWidth = (logWidth r n)^(E+2))
    (keyRoom : Cover.AddressCircuit.keyWidth axes (EnrichedOuter.depth S (d+1) T+1) ≤ packetWidth)
    (logs : Nat.clog 2 (routingRows sh cells J liveCount) ≤ packetWidth)
    (qFit : qbits ≤ packetWidth) (wp : (tpl₀).publicDepth ≤ packetWidth)
    (wd : (tpl₀).chunkDepth ≤ packetWidth) (wb : (tpl₀).recordDepth ≤ packetWidth)
    (wh : Nat.clog 2 ((roster (sh).sites schema₁ final₁).length+(cells+1)) ≤ packetWidth)
    (wl : Nat.clog 2 (((sh).sites+1)+(roster (sh).sites schema₁ final₁).length) ≤ packetWidth)
    (volume : sourceVolume schema₁ final₁ boxes₁ rep₀ ≤
      A*routingRows sh cells J liveCount*(logWidth r n)^(max 2 (E+2)))
    (controlsFit : control ≤ controlsCap) :
    (packet₀).size+written*packetWidth ≤
      (8*(11920000+16008100*A+controlsCap))*routingRows sh cells J liveCount*(logWidth r n)^(4*(E+2)) := by
  exact signedGridEmitter_charge (X := σ) (reserve := reserve) (Move := allowedMoves (Cube D) S.budget)
    actual (show 0 < tiles from Fintype.card_pos) count hg short sh (factorEnum D) cellNumber cf epochFmt id
    vf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*g₁) (attachedName offs copies) FinalTies.routePresent
    extend ownerFits old₁ controls boxes₁ arena stride gap desc gadgets digits
    (fun i => oldWire (FinalTies.sewnPresent (fieldSewParams actual axes d) FinalTies.routePresent i))
    (fun _ => true) (.inr true) hs hf keyFits sitesFit (Nat.lt_trans (Nat.lt_succ_self cells) keysFit)
    sw (fun _ => le_rfl) (fun _ => Fin.last cells) (fun j => .inl (.inr j)) pad
    (Retained.packetBase dest ((sh).edges+4*(R+1)*tiles) cells J liveCount control) hdr
    (logWidth r n) E A controlsCap hpos nv keyRoom logs qFit wp wd wb wh wl volume controlsFit

local notation3 (prettyPrint := false) "pre" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (sh).edges) vf cf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "raw" => FieldExport.fields pre (fieldSewParams actual axes d) (attachedName offs copies)
local notation3 (prettyPrint := false) "route₀" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFmt
local notation3 (prettyPrint := false) "extent₀" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFmt true
local notation3 (prettyPrint := false) "primary" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₀ extent₀)
local notation3 (prettyPrint := false) "signedSource" => stagedSource raw primary
local notation3 (prettyPrint := false) "signedFields" => Fields.widenWidths (stagedFields raw) extend (Sum.inr false)

variable (bankLayout : CellBanks.Layout)
    (shapes : Fin ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d) → BottomReports.BundleSort.Shape)
local notation3 (prettyPrint := false) "banks" => ({ bankLayout with cells := cells } : CellBanks.Layout)
local notation3 (prettyPrint := false) "valid" => VPVNP.VerifierNetwork.Frame.initial (fun _ : Unit => Sum.inr true)
local notation3 (prettyPrint := false) "headers" => BottomReports.BundleSort.headerBanks banks signedFields (BottomReports.BundleSort.markedDepth cells J) old₁
  desc gap shapes valid


local notation3 (prettyPrint := false) "fullPacket" => frozenPacketWithBundles (reserve:=reserve) S G order position σ
  actual count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits
  controls hs hf keyFits sitesFit keysFit sw pad dest hdr bankLayout (BottomReports.BundleSort.markedDepth cells J) shapes

omit [Fintype Edge] in
/-- All gates and physical output bits of the actual signed terminal also
pay for its two marked-sort banks. The gate bound includes a further execution
of the staged source when the banks are appended to the first output frame. -/
theorem frozenPacketWithBundles_charge (E A controlsCap : ℕ) (hpos : 1 ≤ logWidth r n)
    (nv : packetWidth = (logWidth r n)^(E+2))
    (keyRoom : Cover.AddressCircuit.keyWidth axes (EnrichedOuter.depth S (d+1) T+1) ≤ packetWidth)
    (logs : Nat.clog 2 (routingRows sh cells J liveCount) ≤ packetWidth)
    (qFit : qbits ≤ packetWidth) (wp : (tpl₀).publicDepth ≤ packetWidth)
    (wd : (tpl₀).chunkDepth ≤ packetWidth) (wb : (tpl₀).recordDepth ≤ packetWidth)
    (wh : Nat.clog 2 ((roster (sh).sites schema₁ final₁).length+(cells+1)) ≤ packetWidth)
    (wl : Nat.clog 2 (((sh).sites+1)+(roster (sh).sites schema₁ final₁).length) ≤ packetWidth)
    (volume : sourceVolume schema₁ final₁ boxes₁ rep₀ ≤
      A*routingRows sh cells J liveCount*(logWidth r n)^(max 2 (E+2)))
    (controlsFit : control ≤ controlsCap) :
    let b := BottomReports.BundleSort.markedDepth cells J
    let o := written+(2^b+2^b)
    (fullPacket).size+o*packetWidth ≤
      (8*(11920000+1500000+16008100*A+controlsCap))*routingRows sh cells J liveCount*(logWidth r n)^(4*(E+2)) := by
  intro b o
  let rows := routingRows sh cells J liveCount
  have prefixCost := frozenPacketEmitter_charge (reserve:=reserve) S G order position σ actual count cellNumber vf cf
    hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits sitesFit keysFit sw
    pad dest hdr E A controlsCap hpos nv keyRoom logs qFit wp wd wb wh wl volume controlsFit
  have rowCap : 1+CellAddressCircuit.count (sh).sites ((sh).edges+(fieldSewParams actual axes d).slots) liveCount cells+J+liveCount ≤ rows := by
    dsimp only [rows,routingRows,fieldSewParams,Params.slots]
    rw [Nat.mul_assoc 4]
  have smallRows : 1+CellAddressCircuit.count (sh).sites ((sh).edges+(fieldSewParams actual axes d).slots) liveCount cells ≤ rows :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans rowCap)
  have sourceCost := direct_staged_cost (X:=σ) (reserve:=reserve) (Move:=allowedMoves (Cube D) S.budget)
    (factorEnum D) cellNumber cf epochFmt (fieldSewParams actual axes d) vf (@groupRow ((fan S)^T) tiles offs)
    (fun _ => copies*g₁) (attachedName offs copies) smallRows keyRoom ownerFits extend logs
  exact Retained.appendBundle_charge packet₀ signedSource banks signedFields old₁ desc gap shapes (Sum.inr true)
    hpos nv rowCap ⟨extend,ownerFits,logs⟩ prefixCost sourceCost

open Diagonal GeometryAdviceRate

variable {headerFactor multQ : ℕ} (plan : SeedPlan S n r d T copies headerFactor multQ)
    (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (widths : ℕ → ℕ)
    (ord : ∀ i, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) i ≃ Fin (widths i))

local notation "head" => grouped (CoverScale.sites (Cube D) (d+1)) (copies*g₁)
local notation3 (prettyPrint := false) "key₀" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "source₀" => plan.frozenStart G order position σ
local notation3 (prettyPrint := false) "top" => compile (plan.compiled.tapeSteps fmt head key₀ wr hm) T le_rfl
  (repeatLeaf (fan S) source₀ T)
local notation3 (prettyPrint := false) "ord₀" => broadcastOrder (fan S) widths ord T
local notation3 (prettyPrint := false) "target" => frozenPacketWithBundles (reserve:=profileReserve r n) S G order position σ
  actual count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits
  controls hs hf keyFits sitesFit keysFit sw pad dest hdr bankLayout (BottomReports.BundleSort.markedDepth cells J) shapes

/-- Lower and run the full named signed geometry program, with its selected
augmented chronological history, on the very same bounded physical table
used to compute its own absolute addresses. Both original-bundle banks,
the cell packet, the public profile and the delivery scan enter the clock. -/
theorem frozenPacketWithBundles_clock (E A controlsCap : ℕ) (hpos : 1 ≤ logWidth r n)
    (nv : packetWidth = (logWidth r n)^(E+2)) (qpos : 1 ≤ multQ) (paid : plan.TapeWithin S wr hm)
    (keyRoom : Cover.AddressCircuit.keyWidth axes (EnrichedOuter.depth S (d+1) T+1) ≤ packetWidth)
    (logs : Nat.clog 2 (routingRows sh cells J liveCount) ≤ packetWidth)
    (qFit : qbits ≤ packetWidth) (wp : (tpl₀).publicDepth ≤ packetWidth)
    (wd : (tpl₀).chunkDepth ≤ packetWidth) (wb : (tpl₀).recordDepth ≤ packetWidth)
    (wh : Nat.clog 2 ((roster (sh).sites schema₁ final₁).length+(cells+1)) ≤ packetWidth)
    (wl : Nat.clog 2 (((sh).sites+1)+(roster (sh).sites schema₁ final₁).length) ≤ packetWidth)
    (volume : sourceVolume schema₁ final₁ boxes₁ rep₀ ≤
      A*routingRows sh cells J liveCount*(logWidth r n)^(max 2 (E+2)))
    (controlsFit : control ≤ controlsCap)
    (window : NativeGeometryWindow (8*(11920000+1500000+16008100*A+controlsCap)) (4*(E+2))
      n r packetWidth (R+1) tiles J (routingRows sh cells J liveCount)) (x : σ → Bool) :
    NativeGeometryReceipt (8*(11920000+1500000+16008100*A+controlsCap)) (4*(E+2)) n r packetWidth
      (R+1) tiles J top ord₀ (plan.profile_order_fits widths ord) target x := by
  let base := (plan.execute G order position σ).choose
  have measured := paid G order position base (plan.execute G order position σ).choose_spec.1
  have cardinal : Fintype.card (SeedSlot S n r d T) = broadcastWidth (fan S) widths T :=
    (Fintype.card_congr ord₀).trans (Fintype.card_fin _)
  change ((multQ*(top).size + Fintype.card (SeedSlot S n r d T) : ℕ) : ℝ) <
    r*(n:ℝ)^(92/100:ℝ) at measured
  rw [cardinal] at measured
  have packet := frozenPacketWithBundles_charge (reserve:=profileReserve r n) S G order position σ actual count cellNumber
    vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits
    sitesFit keysFit sw pad dest hdr bankLayout shapes E A controlsCap hpos nv keyRoom logs qFit wp wd wb wh wl volume controlsFit
  have size₀ : (top).size ≤ multQ*(top).size := Nat.le_mul_of_pos_left _ qpos
  have word : 1 ≤ packetWidth := nv.symm ▸ Nat.pow_pos hpos
  exact window top ord₀ (plan.profile_order_fits widths ord) target x word measured.le
    ((Nat.add_assoc ..).le.trans (Nat.add_le_add size₀ packet))

/-- Install the literal, descriptor directory, allocated byte lanes and true
branch time of the concrete scheduled packet. All serialized output words,
including the two marked-sort banks, refer to the same lowered table. -/
theorem frozenPacketWithBundles_startup (E A : ℕ) (hpos : 1 ≤ logWidth r n)
    (nv : packetWidth = (logWidth r n)^(E+2)) (qpos : 1 ≤ multQ) (paid : plan.TapeWithin S wr hm)
    (tagFormat : tagCap=ProgramSchemas.signedTagCapacity (e:=e)) (digitFormat : digits=packetWidth)
    (qFit : qbits ≤ packetWidth)
    (inputs : SignedPacketInputBounds S (d+1) T cells liveCount w packetWidth (logWidth r n) E A gadgets
      fmt publicDir rfl number)
    (controlsFit : control ≤ 37)
    (window : NativeGeometryWindow (8*(11920000+1500000+16008100*A+37)) (4*(E+2))
      n r packetWidth (R+1) tiles J (routingRows sh cells J liveCount)) (x : σ → Bool)
    {K₀ : Type} [Field K₀] (cube : FixedCube K₀) (φ : K₀ →+* K) (char : ℕ)
    {extra degree Q a₀ b₀ j : ℕ} {scale : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scale (E+1) degree Q a₀ b₀ j) (adv : ℕ → ℕ) (c adDeg factor : ℕ)
    (rEq : r=stretch b.ρ n) (wordEq : packetWidth=b.physical.word n)
    (install : SignedReaderInstallAt (aux:=φ ∘ cube.table) (q:=char) cube b (cube.signedSiteProgram e)
      adv c adDeg factor (4*(E+2)) (8*(11920000+1500000+16008100*A+37)) n) :
    let ceiling := geometryGateCeiling (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) r n
    let program := geometryTable top ord₀ (plan.profile_order_fits widths ord) target x
    let bits := BottomReports.BundleSort.markedDepth cells J
    SignedTableStartupAt (aux:=φ ∘ cube.table) (q:=char) cube b (cube.signedSiteProgram e) adv c adDeg factor n
      program.size (program.reserve ceiling).size ceiling (written+(2^bits+2^bits)) packetWidth desc := by
  subst r packetWidth
  subst digits tagCap
  have selected := inputs sitePos
  dsimp only at selected
  rw [← Nat.mul_assoc 6 (R+1) tiles, ← Nat.mul_assoc 4 (R+1) tiles] at selected
  obtain ⟨volume,room,_,_,hs₁,hf₁,_,_,_,wp,wd,wb,wh,wl⟩ := selected
  have keyRoom := room.2.1
  have logs := room.2.2.1
  have receipt := frozenPacketWithBundles_clock S G order position σ actual count cellNumber
    vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets (b.physical.word n) controls hs hf
    keyFits sitesFit keysFit sw pad dest hdr bankLayout shapes plan wr hm widths ord E A 37 hpos nv
    qpos paid keyRoom logs qFit wp wd wb wh wl volume controlsFit window x
  have wp₀ : 1 ≤ b.physical.word n := nv.symm ▸ Nat.pow_pos hpos
  intro ceiling program bits
  unfold SignedTableStartupAt
  intro r W R₁ ξ link₁ lit start sites T₁ entries reserve cap₁ input first free l size₁ order₁ common chart _ _ reader small
  exact install.startup cube _ _ _ _ x wp₀ desc receipt chart reader small

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenSignedScalarNumbers

/-! # Exact scalar numbers in the selected signed task's physical report bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule TeamScales
open TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.SignedTaskArena _root_.OAI.Computability.BorderVNP.Cube
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} (G : PaidIdentity F D m)
    (cube : FixedCube K)
local notation "entries" => TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "gadgets" => Fintype.card (G.Entry ⊕ entries)

/-- Even when the paid-entry dictionary is empty, the chosen cube has a real
selector and a zero wire label in each basis, hence a real scalar coordinate. -/
theorem FixedCube.scalarDictionary_positive : 0 < gadgets := by
  let selector : Selector cube.pred cube.copies cube.h := (⟨0,cube.copies_pos⟩,fun _ => default)
  let vertex : Vertex (cube.pred+1) := default
  let scalar : entries := ⟨selector,vertex,⟨fun _ _ => 0,fun _ _ => 0⟩,⟨fun _ _ => 0,fun _ _ => 0⟩⟩
  exact Fintype.card_pos_iff.mpr ⟨Sum.inr scalar⟩

/-- The two injections into this shared paid/cube scalar directory use the
same numbering as the emitted task, including its highest legal coordinate. -/
theorem FixedCube.scalarNumber_le_last (z : G.Entry ⊕ entries) : cube.scalarNumber G z ≤ gadgets-1 :=
  Nat.le_pred_of_lt ((Fintype.equivFin _ z).isLt)

variable [NeZero D] {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} {s : EpochScales S (cube.pred+1) extra}

/-- The actual frozen task, for every candidate and all packet allocations, has
a fixed positive report-gadget arity. Its largest legal identifier has constant
bit width on the joint schedule (polynomial logarithmic exponent zero). -/
theorem JointSchedule.frozenSignedTask_scalarNumbers (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (n l size headerFactor : ℕ) (initial : StartupArena) (dir : Directory.Layout)
    (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories) :
    let task := b.frozenSignedTask cube n l size headerFactor initial dir profile ceiling outputs field dirs
    let breadth := (gadgets-1).size+1
    task.p.report.gadgets=gadgets ∧ 0 < task.p.report.gadgets ∧
      (∀ z : G.Entry, cube.scalarNumber G (.inl z) ≤ task.p.report.gadgets-1) ∧
      (∀ i : entries, cube.cubeID G i ≤ task.p.report.gadgets-1) ∧
      (task.p.report.gadgets-1).size+1 ≤ breadth*(logWidth (stretch b.ρ n) n+1)^0 := by
  exact ⟨rfl,cube.scalarDictionary_positive G,fun z => cube.scalarNumber_le_last G (.inl z),
    fun i => cube.scalarNumber_le_last G (.inr i),by simp only [pow_zero,Nat.mul_one]; rfl⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end
