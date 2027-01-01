module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0529B
public import OAI.Computability.BorderVNP.PlaneProof.S0529
public import OAI.Computability.BorderVNP.PlaneProof.S0481B
public import OAI.Computability.BorderVNP.PlaneProof.S0507B
public import OAI.Computability.BorderVNP.PlaneProof.S0461B
public import OAI.Computability.BorderVNP.PlaneProof.S0512
public import OAI.Computability.BorderVNP.PlaneProof.S0518B
public import OAI.Computability.BorderVNP.PlaneProof.S0517

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCompletedReader

/-! # Native team and reader readback on the accepted report candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.UncheckedCandidate

open VPVNP.BurstRAM TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open CompactMachine CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube DiagonalTallyCellReports

variable {axes box lanes selectors symbols teams n w reserve groups cap dim digits : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {fields : PositiveFields reserve axes groups cap teams dim digits}
    (X : UncheckedCandidate id gen n w teams dim digits) (H : X.Completion fields)
    (reports : NativeReports X.assigned) (raw : Fin (teams*dim*digits) → Bool)
    (ok : positivePass (X.team reports raw) (X.joined reports raw) (X.candidate reports raw))
    (u : Fin teams)
local notation3 (prettyPrint := false) "canonical" => canonicalReports X.assigned H.core
local notation3 (prettyPrint := false) "S₀" => X.team canonical raw u
local notation3 (prettyPrint := false) "p₀" => (X.candidate canonical raw).1 u

/-- The operand ledger and shared low-address placement for a guarded
source at one team. The projected ledger is the one constructed from its
real selected rows, including choices whose later matrix entry vanishes. -/
structure Completion.Protected (X : UncheckedCandidate id gen n w teams dim digits)
    (H : X.Completion fields) (raw : Fin (teams*dim*digits) → Bool) (u : Fin teams)
    (l : SignedTaskArena.Layout) (A : StartupArena) : Prop where
  post : (H.input raw u).post = l.after
  retained : ∀ j<l.after.start, j≠((X.team (canonicalReports X.assigned H.core) raw u).pub 0).val+35 →
    (H.input raw u).selected j=((X.candidate (canonicalReports X.assigned H.core) raw).1 u).2.val.2.2 j
  frame : ((X.team (canonicalReports X.assigned H.core) raw u).pub 0).val = A.frame
  placement : A.next ≤ l.cube.header.header

/-- The branch selector retained the actual numbered team on any passing
candidate. The local call directory is read on this very execution. -/
theorem Completion.teamAt (l : SignedTaskArena.Layout) (A : StartupArena)
    (kept : H.Protected X raw u l A) :
    (((X.team reports raw u).finish ((X.candidate reports raw).1 u) (ok.2 u)).val.2.2
      ((X.team reports raw u).pub 0).val).val=u.val := by
  have eq := (((X.completed H).pass_iff reports raw).mp ok).1
  subst reports
  exact (S₀).teamOfFinishReceipt p₀ (ok.2 u) l A (H.input raw u) kept.post kept.retained kept.frame
    kept.placement ((X.joined canonical raw (X.candidate canonical raw).1).teamAt u)

end RoutingISA.Evaluator.UncheckedCandidate

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 3000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {T r mult w pin : ℕ} (reader : ChosenReader chart (T+1) r mult w w pin)
local notation "par" => pairedTableParameters (k+1) s
local notation "J" => G.Entry ⊕ ι
local notation "query" => Board.Physical par pin w J
local notation "guess" => Guess (Fin par) reader.gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)
local notation "bits" => (par+2)*pin
local notation "dim" => par+Fintype.card J

variable {axes box lanes selectors symbols n sites time link inner length : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena)
    (W : Wiring T sites time ((pairedTableParameters (k+1) s+2)*pin) link inner length Edge)

/-- Physical chart inputs on the single selected lead-team execution. These
are local address and memory observations before subtotal verification. -/
structure ChosenReader.LeadPacketAt
    (S : PositiveTeam id gen n w) (p : S.Prefix) (row col : Fin bits → Bool) where
  /-- The complete extension of the installed reference packet. -/
  extension : Fin 81 → Word w
  /-- Address of the reference pin array. -/
  star : ℕ
  /-- The shared exterior words of the positive branch. -/
  exterior : Exterior T sites link → Bool
  /-- The actual destination and sources of the shared-header copy. -/
  frame : BroadcastFrame
  /-- Offset of the copied entry stripe in each literal. -/
  offset : ℕ
  /-- Number of advice bits available to the public copy. -/
  copied : ℕ
  /-- The full chronological header carried by the boot. -/
  header : List Bool
  boot : let start := l.entry w (Fintype.card query) (Fintype.card guess) reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    BootHeaderState (W.processorFields 0 col exterior A.ibase A.hbase star) frame ⟨offset,copied,A.dense⟩
      packet S.pub header S.bank S.memory
  tape : (S.pins p.1).val.1.flatMap TeamRAM.Event.choices=List.ofFn row
  operand : S.pub 20=word w (l.entry w (Fintype.card query) (Fintype.card guess) reader.gates)
  stride : (W.pinLayout 0 A.ibase A.hbase star).stride<2^w
  extent : sites*(W.program.length+time)<2^w
  pins : bits ≤ sites*(W.program.length+time)
  loops : Pins.LoopFits w (W.pinLayout 0 A.ibase A.hbase star)
  separated : Pins.Separated (W.pinLayout 0 A.ibase A.hbase star)
  indexRoom : bits ≤ A.count
  packetRoom : (6+3*reader.gates+Fintype.card query)*w ≤ A.copied
  endRoom : l.endAddress w (Fintype.card query) (Fintype.card guess) reader.gates < 2^w
  kept : ReaderKept A (6+3*reader.gates+Fintype.card query) bits S.memory (S.pins p.1).val.2.2 p.2.val.2.2

variable {reserve groups cap digits B : ℕ}
  {fields : PositiveFields reserve axes groups cap (T+1) (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) digits}
  (X : UncheckedCandidate id gen n w (T+1) (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) digits)
  (H : X.Completion fields)
  (reports : NativeReports X.assigned)
  (raw : Fin ((T+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool)
  (ok : positivePass (X.team reports raw) (X.joined reports raw) (X.candidate reports raw))
local notation3 (prettyPrint := false) "canonical" => canonicalReports X.assigned H.core
local notation3 (prettyPrint := false) "lead" => X.team canonical raw 0
local notation3 (prettyPrint := false) "chosen" => (X.candidate canonical raw).1 0

/-- On a physically accepted candidate the guarded source uniquely fixes
the report bits and shared substotals. The native reader at its actual
finishing memory therefore sees the decoded path's original total powers
and scalar multiplicities. -/
noncomputable def readerAtCompletedCandidate
    (pdim : l.p.parameters=par) (gdim : Fintype.card J=l.p.report.gadgets) (teamCount : l.cube.teams=T+1)
    (row col : Fin bits → Bool) (tally : Tally (Fin (T+1)) (Fin par) J B)
    (protectedWords : H.Protected X raw 0 l A) (input : reader.LeadPacketAt l A W lead chosen row col)
    (columns : ∀ c, (∑ i,H.rows i c)=∑ i,DiagonalTallyRAM.tallyRow (tally.numberScalars (Fintype.equivFin J)) i c) :
    ReaderImage reader (X.team reports raw 0).pub
      ((X.team reports raw 0).finish ((X.candidate reports raw).1 0) (ok.2 0)).val.2.2 row col
      tally.exponents (fun x => ∑ a : Fin (T+1),tally.counts a x) := by
  obtain ⟨eq,claim⟩ := ((X.completed H).pass_iff reports raw).mp ok
  subst reports
  let start := l.entry w (Fintype.card query) (Fintype.card guess) reader.gates
  let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits input.extension
  have len : packet.entry.length=6+3*reader.gates+Fintype.card query := payload_length ..
  exact readerImageOfReceipt reader lead chosen (ok.2 0) l A pdim gdim teamCount (fields.withSubtotals raw)
    H.rows (H.input raw 0) protectedWords.post protectedWords.retained input.extension W input.star input.exterior row col
    input.frame input.offset input.copied input.header tally input.boot input.tape input.operand protectedWords.frame
    input.stride input.extent input.pins input.loops input.separated protectedWords.placement input.indexRoom
    (len ▸ input.packetRoom) input.endRoom (len ▸ input.kept) claim H.rowFit H.sumFit columns

/-- Physical inputs belonging to the exact canonical inverse of the report
check. Each local ledger retains the low fields of the same selected
processor; the lead packet carries its own true pin choice and advice. -/
structure ChosenReader.CompletedPacket (X : UncheckedCandidate id gen n w (T+1)
    (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) digits)
    (H : X.Completion fields) (row col : Fin bits → Bool) where
  /-- The local post-call task allocation used by each returning team. -/
  layout : Fin (T+1) → SignedTaskArena.Layout
  /-- The length allocation holding each team’s startup operands and pins. -/
  arena : Fin (T+1) → StartupArena
  protectedWords : ∀ t, H.Protected X (PositiveFields.canonicalSubtotals digits H.rows) t (layout t) (arena t)
  parameters : (layout 0).p.parameters=par
  gadgets : Fintype.card J=(layout 0).p.report.gadgets
  teams : (layout 0).cube.teams=T+1
  /-- The live pin and field-reader copy on the canonical lead execution. -/
  leadPacket : let reports := canonicalReports X.assigned H.core
    let claim := PositiveFields.canonicalSubtotals digits H.rows
    reader.LeadPacketAt (layout 0) (arena 0) W (X.team reports claim 0)
      ((X.candidate reports claim).1 0) row col

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalLocatedFrozenRouting

/-! # Routing the located signed table on the chosen schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP Filter Branch Crossing Cover Packing TeamScales ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots RoutingISA
open GeometryAdvice GeometryAdviceRate _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} (cube : FixedCube K) {extra E deg Q A B j : ℕ}
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) deg Q A B j)
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c k n : ℕ)

local notation "r" => stretch b.ρ n
local notation "R" => b.physical.teamsPred n
local notation "W" => b.physical.word n
local notation "ξ" => (s.τ:ℝ)/5
local notation "X" => exterior ξ r n
local notation "lim" => adv (adviceScale b.σ b.ρ n)
local notation "reserve" => SeedPlan.profileReserve r n
local notation "start" => CoverScale.initialDepth (Epoch.Cube D) r n
local notation "T" => epochs s.τ n
local notation "V" => CoverScale.sites (Epoch.Cube D) start
local notation "symbols" => alphabet s.α n
local notation "cap" => declarationCap cube.pred symbols (blocksFor ((R+1)*X : ℕ)
  (cube.h*cube.b) (symbols^(cube.pred+1))) cube.b cube.h cube.width
local notation "entries" => _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width

/-- At this batch the original sewn paths and the concrete located table use the same
per-link exterior budget. Table allocation precedes both the live placement and route rows. -/
structure LocatedFrozenRoutingAt : Prop where
  /-- Every history on a selected signed plan uses the calibrated crossing width. -/
  sewn : ∀ header work, ∀ plan : SeedPlan S n r (start-1) T (width n s.α) header work,
    ∃ count : (fan S)^T*width n s.α=R+1, plan.SewnWidths count (b.physical.link n) X (1/2)
  /-- The actual reserved table and the task built from its directory accept every ordered route table. -/
  table : ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField e (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (R+1) r (b.physical.multBits n) (b.physical.tally n) W (lim+6)),
    reader.charge≤c*(lim+1)^k →
    let len := PositiveFields.width reserve cube.pred symbols cap (R+1)
      (pairedTableParameters (l+1) size+Fintype.card (e.Entry ⊕ entries)) (b.physical.tally n)
    let initial : StartupArena := ⟨R+1,r,literal s.α n,b.physical.link n,len,reader.packetBitCount⟩
    ∀ (header desc ceiling factor tiles origins : ℕ)
      (t : SeedPlan.LocatedFrozenTable reserve W ceiling n r (R+1) tiles origins (fun raw o =>
        SignedTableStartupAt (aux:=φ ∘ cube.table) (q:=q) cube b (cube.signedSiteProgram e)
          adv c k factor n raw ceiling ceiling o W desc)),
    let gates := (t.raw.reserve ceiling).size
    let dir := b.signedStartupDirectory n desc
    let task := b.frozenSignedTask cube n l size header initial dir reserve ceiling t.outputs W t.directories
    SelectedRawWriterRoom task.cube dir W X initial.next reserve gates t.outputs W ∧
      RouteTableInputs task.cube dir s.α ξ n W initial.frame (b.physical.link n)

/-- The original packet's startup receipt supplies the reader copy bound. Its measured serialization
pays the selected row table and checked raw writer on the very same frozen task. -/
theorem JointSchedule.eventually_located_frozen_routing (poly : PolynomiallyBounded adv) :
    ∀ᶠ n : ℕ in atTop, LocatedFrozenRoutingAt cube b φ q adv c k n := by
  filter_upwards [b.eventually_signedSewnWidths (1/2) (by norm_num),
    b.eventually_common_route_header (aux:=φ ∘ cube.table) (q:=q) cube adv poly c k,
    b.eventually_signed_free_table cube,b.eventually_cube_startup_workspace cube,
    b.eventually_selected_raw_writer_room cube,b.eventually_word_capacity 1 0,eventually_ge_atTop 1]
    with n sewn headerFits route workspace raw words hn
  refine ⟨sewn,?_⟩
  intro l size ord common chart _ _ reader cost len initial head desc ceiling factor tiles origins
    t gates dir task
  let batch := stretch b.ρ n
  let word := b.physical.word n
  let profile := SeedPlan.profileReserve batch n
  let traffic := exterior ((s.τ:ℝ)/5) batch n
  have lenFit := (headerFits.2 chart reader cost).2.1
  have copied := (t.startup chart reader cost).2.2.1
  have packet : packetWords ceiling profile t.outputs word*word ≤ batch*width n (95/100:ℝ) :=
    (Nat.le_add_left ..).trans t.packet_bound
  have positive : 1 ≤ word := by
    have h := words.2.2.1
    by_contra! bad
    have zero : word = 0 := by omega
    change 1*(batch*n+1)^0 < 2^word at h
    simp [zero] at h
  have hr := stretch_one b.ρ n
  have hα : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have literal_le : literal s.α n ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
      (show 1-(s.α:ℝ)/3 ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
  have high := workspace dir len reader.packetBitCount (batch*n) profile ceiling t.outputs word lenFit copied
    (Nat.mul_pos hr hn) (Nat.mul_le_mul_left batch literal_le) le_rfl rfl rfl rfl (le_refl _) rfl rfl positive packet
  change SelectedRawWriterRoom task.cube dir word traffic initial.next profile (t.raw.reserve ceiling).size t.outputs word ∧ _
  rw [t.reserved_size]
  exact ⟨raw desc initial.next profile ceiling t.outputs word high.2.1,
    route desc len reader.packetBitCount profile ceiling t.outputs word lenFit copied positive packet⟩

variable {cube b φ q adv c k n}

/-- Instantiating the physical startup and the true grid directory by their
registered equalities preserves both admissions on the same gate instructions. -/
theorem LocatedFrozenRoutingAt.table_at (h : LocatedFrozenRoutingAt cube b φ q adv c k n) :
    ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField e (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (R+1) r (b.physical.multBits n) (b.physical.tally n) W (lim+6)),
    reader.charge≤c*(lim+1)^k →
    let len := PositiveFields.width reserve cube.pred symbols cap (R+1)
      (pairedTableParameters (l+1) size+Fintype.card (e.Entry ⊕ entries)) (b.physical.tally n)
    let canonical : StartupArena := ⟨R+1,r,literal s.α n,b.physical.link n,len,reader.packetBitCount⟩
    ∀ (header desc ceiling factor tiles origins : ℕ)
      (t : SeedPlan.LocatedFrozenTable reserve W ceiling n r (R+1) tiles origins (fun raw o =>
        SignedTableStartupAt (aux:=φ ∘ cube.table) (q:=q) cube b (cube.signedSiteProgram e)
          adv c k factor n raw ceiling ceiling o W desc)),
    ∀ (initial : StartupArena) (dir : Directory.Layout) (link : ℕ),
    initial = canonical → dir = b.signedStartupDirectory n desc → link = b.physical.link n →
    let gates := (t.raw.reserve ceiling).size
    let task := b.frozenSignedTask cube n l size header initial dir reserve ceiling t.outputs W t.directories
    SelectedRawWriterRoom task.cube dir W X initial.next reserve gates t.outputs W ∧
      RouteTableInputs task.cube dir s.α ξ n W initial.frame link := by
  intro l size ord common chart _ _ reader cost len canonical header desc ceiling factor tiles origins
    t initial dir link initialEq dirEq linkEq
  subst initial dir link
  exact h.table chart reader cost header desc ceiling factor tiles origins t

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalLocatedTableArgument

/-! # The argument charge for the two saved banks of the actual frozen table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamContraction.ProcessorSlots RoutingISA RoutingISA.Evaluator ScheduleClock _root_.OAI.Computability.BorderVNP.Cube
open TeamScales GeometryAdvice GeometryAdviceRate Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

open PackedHistoryCircuit.TerminalCells

/-- The selected table pays the real installer's instruction count and all
argument and private-directory work of a native row image. These estimates
precede the choice of declaration, placement, local row data and pin. -/
def LocatedTableArgumentAt (n : ℕ) : Prop :=
  let r := stretch b.ρ n
  let teams := b.physical.teamsPred n
  let w := b.physical.word n
  let reserve := SeedPlan.profileReserve r n
  let ext := exterior ((s.τ:ℝ)/5) r n
  let fixed := (CubeConstants.install (cube.cubeID G)).slots
  let coeff := cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width
    (Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width)
  let budget := (s.chosenSignedWindows cube E n r).argumentsCalls
  ∀ (initial : StartupArena) (desc ceiling l size head tiles origins : ℕ)
    {install : ℕ → ℕ → Prop} (t : SeedPlan.LocatedFrozenTable reserve w ceiling n r (teams+1) tiles origins install),
    let dir := b.signedStartupDirectory n desc
    let task := b.frozenSignedTask cube n l size head initial dir reserve ceiling t.outputs w t.directories
    let ar := task.cube
    ∀ (p d live controls powers : ℕ),
      t.outputs=signedGridOutputCount ar.cables ar.cells dir.entries live controls (CellPacketGeometry.Total p d) →
      powers≤r →
      ∀ pp lp (frame axis : ℕ) (after : ℕ → ℕ),
        let labels := LabelIndex.layout frame after
        let groups := LocalRow.weightLayout ar frame axis
        let allocation := LocalRow.teamLayout ar teams
        ar.stop<2^w → labels.cells=ar.cells → labels.cableCount=ar.cables →
        labels.deliveryCount=(dir.directory pp lp).length → labels.labels=ar.alphabet →
        fixed+argumentDirectory ar.cells dir.entries+
          32*descriptorTicks labels after (ar.alphabet-1) (ar.n+1) groups allocation+
          (82*labels.cableCount+coeff*(ar.alphabet^2+ext+1))+
          cellWork w (2^p+2^d) powers ext ≤ budget

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
/-- Increasing the common length threshold suffices for every published
memory at once. The native cell program and the phase meter use the same
fixed cube installer. -/
theorem JointSchedule.eventually_located_table_argument :
    ∀ᶠ n : ℕ in atTop, LocatedTableArgumentAt cube b n := by
  let fixed := (CubeConstants.install (cube.cubeID G)).slots
  let F₀ := cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width
    (Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width)
  let visits := TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width
  filter_upwards [b.eventually_published_argument_window cube (E+2) fixed F₀ visits (le_refl _),
    b.eventually_word_capacity 1 1,eventually_ge_atTop 1] with n paid bits positive
  unfold LocatedTableArgumentAt
  intro r teams w reserve ext scale coeff budget initial desc ceiling l size head tiles origins install t dir task ar
    p d live controls powers shape slots pp lp frame axis after labels groups allocation stop hc he hr hl
  let P := RoutingISA.Evaluator.publicWork (cube.pred+1) s.α r n (teams+1)
  have wordPos : 1≤w := (GeometryAdviceRate.indexWidths (stretch_one b.ρ n) positive).1.trans bits.1
  have cap : ((r*width n (95/100:ℝ):ℕ):ℝ) ≤ P := by
    rw [Nat.cast_mul]
    have col : (width n (95/100:ℝ):ℝ) ≤ (n:ℝ)^(19/20:ℝ) := by
      rw [show (95/100:ℝ)=19/20 by norm_num]
      exact Nat.floor_le (by positivity)
    exact (mul_le_mul_of_nonneg_left col (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  have geo : (GeometryAdviceRate.ticks ceiling reserve t.outputs w w:ℝ)≤P :=
    (Nat.cast_le.mpr ((Nat.le_add_right _ _).trans t.packet_bound)).trans cap
  let base := Allocation.stop (initial.next+7*dir.candidates) reserve ceiling t.outputs w w
  exact paid desc base reserve ceiling w p d live controls pp lp frame axis powers after
    stop hc he hr hl wordPos (shape ▸ geo) slots

end Diagonal

end BorderVNP
end Computability
end OAI

end
