module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0512B
public import OAI.Computability.BorderVNP.PlaneProof.S0488B
public import OAI.Computability.BorderVNP.PlaneProof.S0512
public import OAI.Computability.BorderVNP.PlaneProof.S0468B
public import OAI.Computability.BorderVNP.PlaneProof.S0513B
public import OAI.Computability.BorderVNP.PlaneProof.S0495B
public import OAI.Computability.BorderVNP.PlaneProof.S0498
public import OAI.Computability.BorderVNP.PlaneProof.S0514

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalBootedPinExecution

/-! # Building a live column from the actual booted and jointly returning teams -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ChosenReader

open Branch Crossing ResidueBox ResiduePins ResidueIndex TeamContraction ProcessorSlots
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {e : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField e aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pin exp t link inner : ℕ} (reader : ChosenReader chart (R+1) r mult tally w pin)
    {Edge : Type} {dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)

local notation "h" => pairedTableParameters (k+1) s
local notation "Idx" => Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin h) (chart.pinRadius (R+1) r)
local notation "codec" => boxPinCodec h reader.rankFits reader.boxFits
local notation "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock (k+1))

variable (G : Wiring R r t ((pairedTableParameters (k+1) s+2)*pin) link inner (k+1) Edge)
    (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (limit burst : ℕ) (cap : TeamScales.width (k+1) (1/2) ≤ burst)
    (Path : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Type) [∀ raw, Fintype (Path raw)]
    (assigned : ∀ raw, Path raw → Tally (Fin (R+1)) (Fin (pairedTableParameters (k+1) s)) (e.Entry ⊕ ι) exp)

set_option maxRecDepth 4500
set_option maxHeartbeats 1300000

variable (j : Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin (pairedTableParameters (k+1) s)) (chart.pinRadius (R+1) r))
    (B : (x : {ext // PositiveExterior G args ((boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode j) w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args ((boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode j) x.val u)

local notation3 (prettyPrint := false) "active" => PinStart.preCallSupport (fun x u => (B x u).start) id
local notation3 (prettyPrint := false) "X" => {ext // PositiveExterior G args ((boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode j) w ext ∧ active ext}

variable (next : (x : {ext // PositiveExterior G args ((boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode j) w ext ∧
        PinStart.preCallSupport (fun z u => (B z u).start) id ext}) → (u : Fin (R+1)) →
      let bt := B ⟨x.val,x.property.1⟩ u
      PositiveContinuation id gen (k+1) (pub u) (TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock (k+1))) bt.start.bank bt.memory bt.pins bt.used limit)

local notation3 (prettyPrint := false) "teams" => BootedPinStart.supportedTeam id B limit burst cap next

/-- On the chosen reader pin the physical boot fixes the support, local
pin dictionaries, native program, rejection of every losing exterior and the
remaining clocks. The cell checks and the path bijection use the complete
tuple of jointly returning teams. -/
noncomputable def executionOfBoots (paid : ∀ x u, (B x u).used ≤ limit)
    (joined : (x : X) → (a : (u : Fin (R+1)) → (teams x u).Prefix) →
      JoinedCells (fun u => (teams x u).pub) (fun u => (teams x u).postMemory) (fun u => (teams x u).generated) a)
    (fiber : NativeColumnFiber reader teams joined Path assigned j) :
    reader.WiredPinExecution id gen G args mac pub reg limit burst Path assigned j :=
  ⟨active,BootedPinStart.product_zero id B limit burst ((k+1)^25),teams,joined,
    BootedPinStart.supportedTeam_value id B limit burst cap next paid,fiber⟩

end Diagonal.ChosenReader

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenReportScannerRoom

/-! # The two word bounds of the frozen retained-site scanner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover PackedHistoryCircuit.Normalized Filter TeamScales Packing
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.SignedTaskArena

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E deg Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) deg Q A B j)

/-- The actual header of each original opaque report fits one selected word.
The header and body together fit the scanner's source-length operand. These
bounds precede the chart, bundle order, report values and local run. -/
theorem JointSchedule.eventually_frozen_report_scanner_room (headerFactor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l size (initial : StartupArena) (dir : Directory.Layout)
        (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories),
      let task := b.frozenSignedTask cube n l size headerFactor initial dir profile ceiling outputs field dirs
      task.p.siteWidth ≤ b.physical.word n ∧ task.p.siteWidth + task.p.bodyCap < 2^b.physical.word n := by
  filter_upwards [b.eventually_signed_description_fit headerFactor,eventually_ge_atTop (2^headerFactor)] with n desc hn
  let r := stretch b.ρ n
  let L := logWidth r n
  have positive : 1≤n := (Nat.one_le_pow _ _ (by decide : 1≤2)).trans hn
  have small : n<2^L := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r (stretch_one ..))
  have factor : headerFactor ≤ L := by
    by_contra! less
    exact (hn.trans_lt small).not_ge (Nat.pow_le_pow_right (by decide : 0<2) less.le)
  have Lpos : 1≤L := by
    by_contra! h
    have zero : L=0 := by omega
    rw [zero,pow_zero] at small
    omega
  have words : L ≤ b.physical.word n := Nat.le_self_pow (by omega : E+2 ≠ 0) _
  have wordSquare : L^2 ≤ b.physical.word n :=
    Nat.pow_le_pow_right Lpos (by omega : 2≤E+2)
  intro l size initial dir profile ceiling outputs field dirs task
  constructor
  · exact (Nat.mul_le_mul_right L factor).trans ((pow_two L).symm.le.trans wordSquare)
  · exact ((Nat.le_add_right _ _).trans desc).trans_lt
      (small.trans_le (Nat.pow_le_pow_right (by decide : 0<2) words))

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPublishedFrontWindows

/-! # The actual publication and route charges before the signed private calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow ScheduleClock _root_.OAI.Computability.BorderVNP.Cube CubeArena
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra}

set_option maxRecDepth 5000 in
/-- Reading the four actual published header words calibrates the entire native
schedule. Both windows are chosen before all pins, placements, routes and teams
at this length. They can be charged before any private call is made. -/
theorem JointSchedule.eventually_published_front_windows (b : JointSchedule s (E+1) d Q A B j)
    (degree fixed emitted H : ℕ) (exponent : E+2≤degree) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let teams := b.physical.teamsPred n
      let R := teams+1
      let w := b.physical.word n
      let X := exterior ((s.τ:ℝ)/5) r n
      let a := cube.pred+1
      let bitWidth := Tally.selectorWidth cube.pred cube.copies cube.h
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      let J := (epochCopies S)^T*V
      let P := RoutingISA.Evaluator.publicWork a s.α r n R
      let windows := s.signedWindows degree (512*(a+bitWidth+1)) fixed emitted H n r
      ∀ (desc base reserve k outputs field : ℕ),
        let dir := ExternalSew.freeDirectory teams r (literal s.α n) (b.physical.link n) V (blockWidth (r*n) V) J desc
        let sizes := selectedSizes base (Cube.alphabet s.α n) (R*X) cells cables dir.candidates R r n reserve
        let ar := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        ∀ pp lp, ∀ (frame saved axis : ℕ) (after : ℕ → ℕ),
          let rows := dir.directory pp lp
          let tab := ar.table frame (rows.length+ar.header.d.choose 2)
          let l := LabelIndex.layout frame after
          let geo := GeometryAdviceRate.ticks k reserve outputs field w
          ar.stop < 2^w → l.cells=ar.cells → l.cableCount=ar.cables → l.deliveryCount=rows.length → l.labels=ar.alphabet →
          outputs≤⌈P⌉₊ → (geo:ℝ)≤P → cells≤outputs → J≤outputs →
          2048*(X+(R+1)^3+tab.count+r+1)≤windows.core ∧
            geo+beforeDirectory R V dir.entries+rawScheduleTicks ar frame saved axis teams rows.length after≤windows.before := by
  filter_upwards [b.eventually_published_source_windows cube degree fixed emitted H exponent] with n paid
  intro r teams R w X a bitWidth start V T cells cables J P windows desc base reserve k outputs field dir sizes ar
    pp lp frame saved axis after rows tab l geo room nativeCells nativeCables nativeDeliveries nativeLabels out geometry
    capCells capJ
  let core := 2048*(X+(R+1)^3+tab.count+r+1)
  obtain ⟨coreBound,beforeBound,_⟩ := paid desc base reserve k outputs field pp lp frame saved axis 0 core 0 0 0 after
    room nativeCells nativeCables nativeDeliveries nativeLabels (by simp) out geometry capCells capJ
    (Nat.zero_le _) (Nat.zero_le _) (Nat.le_refl _)
  have scheduled := rawScheduleTicks_eq ar frame saved axis teams rows.length after nativeCells nativeLabels nativeDeliveries rfl
  rw [scheduled]
  refine ⟨coreBound,?_⟩
  change geo+beforeDirectory R V dir.entries+
    (descriptorTicks l after (l.labels-1) a (weightLayout ar frame axis) (teamLayout ar teams)+
      declarationTicks (ar.header.decoder saved) cube.pred bitWidth)≤windows.before
  rw [nativeLabels,←Nat.add_assoc]
  exact beforeBound

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPublishedArgumentWindow

/-! # Paying for the argument phase of the selected signed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow ScheduleClock _root_.OAI.Computability.BorderVNP.Cube CubeArena
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra}

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0144 (logWidth_pos)

/-- The threshold precedes all substituted input bytes, public geometry
outputs and received rows. The actual emitter pays the two packet sections
and both control directories; the counted power positions can be any part
of one stretched batch. -/
theorem JointSchedule.eventually_published_argument_window (b : JointSchedule s (E+1) d Q A B j)
    (degree fixed emitted H : ℕ) (exponent : E+2≤degree) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let X := exterior ((s.τ:ℝ)/5) r n
      let a := cube.pred+1
      let bitWidth := Tally.selectorWidth cube.pred cube.copies cube.h
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      let J := (epochCopies S)^T*V
      let P := RoutingISA.Evaluator.publicWork a s.α r n R
      let windows := s.signedWindows degree (512*(a+bitWidth+1)) fixed emitted H n r
      ∀ desc base reserve gates field p q live controls,
        let dir := ExternalSew.freeDirectory (b.physical.teamsPred n) r (literal s.α n) (b.physical.link n)
          V (blockWidth (r*n) V) J desc
        let sizes := selectedSizes base (Cube.alphabet s.α n) (R*X) cells cables dir.candidates R r n reserve
        let ar := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        let outputs := PackedHistoryCircuit.TerminalCells.signedGridOutputCount cables cells J live controls (CellPacketGeometry.Total p q)
        ∀ pp lp frame axis powers (after : ℕ → ℕ),
          let rows := dir.directory pp lp
          let l := LabelIndex.layout frame after
          let g := weightLayout ar frame axis
          let t := teamLayout ar (b.physical.teamsPred n)
          ar.stop < 2^w → l.cells=ar.cells → l.cableCount=ar.cables → l.deliveryCount=rows.length → l.labels=ar.alphabet →
          1≤field → (GeometryAdviceRate.ticks gates reserve outputs field w : ℝ)≤P → powers≤r →
          fixed+argumentDirectory ar.cells J+32*descriptorTicks l after (ar.alphabet-1) a g t+
            (82*l.cableCount+emitted*(ar.alphabet^2+X+1))+cellWork w (2^p+2^q) powers X ≤ windows.argumentsCalls := by
  filter_upwards [b.eventually_published_source_windows cube degree fixed emitted H exponent,
    b.eventually_word_capacity 1 1,eventually_ge_atTop 1] with n windowsAt word npos
  intro r R w X a bitWidth start V T cells cables J P windows desc base reserve gates field p q live controls
    dir sizes ar outputs pp lp frame axis powers after rows l g t room cellCount cableCount deliveryCount labels
    fieldPos geometry powerCap
  have logPos := logWidth_pos npos (stretch_one b.ρ n)
  have wPos : 1≤w := logPos.trans word.1
  have measured := signed_emitted_and_report_words (reportWords:=0) wPos fieldPos (by simp) geometry
  have words : (w+1)*(2^p+2^q)≤⌈P⌉₊ := by simpa using measured.1
  have cellsOut : cells≤outputs := by unfold outputs PackedHistoryCircuit.TerminalCells.signedGridOutputCount; omega
  have originalsOut : J≤outputs := by unfold outputs PackedHistoryCircuit.TerminalCells.signedGridOutputCount; omega
  have powersFit := powerCap.trans (Nat.le_mul_of_pos_right r logPos)
  have bound := windowsAt desc base reserve gates outputs field pp lp frame 0 axis (2^p+2^q) 0 powers 0 0 after
    room cellCount cableCount deliveryCount labels words measured.2 geometry cellsOut originalsOut powersFit (by omega) (Nat.zero_le _)
  have result := bound.2.2.1
  change fixed+argumentDirectory cells J+32*descriptorTicks l after (ar.alphabet-1) a g t+
    (82*cables+emitted*(ar.alphabet^2+X+1))+cellWork w (2^p+2^q) powers X ≤ windows.argumentsCalls at result
  rw [cableCount]
  exact result

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentDirectoryReturn

/-! # The real fragment emitter and stable bucket on every returning path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Evaluator.ScheduleClock

variable {w u v k ctl : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (a : SignedTaskArena.Layout)
local notation "head" => readings pub 0
local notation "mem" => readings m
local notation "f" => Layout.fromFrame head mem

/-- Recover the sparse emitter's actual intermediate image and the stable bucket
result at the final registers and memory of the given native return. -/
theorem emission_of_return (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (low : head+112 ≤ ctl) (below : ctl+37 ≤ a.fragments.quads)
    (cables : (f).host.count = a.cube.cables) (raw : mem (head+9) ≤ a.cube.maxRows)
    (cellCount : mem (head+11)=a.cube.cells) (high : a.endAddress w u v k < 2^w)
    {es t mt} (run : Runs pub mac emitBucket s m es t mt) :
    ∃ e : SparseEmission a f m fit cellCount.symm, e.bank=t ∧ e.output=mt := by
  obtain ⟨_,_,_,rr,_,_,r,middle,_,image,_,result⟩ :=
    emitBucket_run pub mac s m a ctl u v k fit ptr words low below cables raw cellCount high
  obtain ⟨_,rfl,rfl⟩ := run.unique_of_deterministic (by decide) rr
  have quads : (f).quads=a.fragments.quads := by
    change mem (mem (head+92)+28)=_
    rw [ptr]
    exact words ⟨28,by decide⟩
  exact ⟨⟨.ofWords r middle,_,_,image,result,quads,cables,raw⟩,rfl,rfl⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end
