module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0506
public import OAI.Computability.BorderVNP.PlaneProof.S0193
public import OAI.Computability.BorderVNP.PlaneProof.S0165
public import OAI.Computability.BorderVNP.PlaneProof.S0156
public import OAI.Computability.BorderVNP.PlaneProof.S0508B
public import OAI.Computability.BorderVNP.PlaneProof.S0510B
public import OAI.Computability.BorderVNP.PlaneProof.S0293
public import OAI.Computability.BorderVNP.PlaneProof.S0511
public import OAI.Computability.BorderVNP.PlaneProof.S0346

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenReturnInputs

/-! # The retained input of a returned geometry computation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction

/-- Change proven-equal machine inputs without transporting the event list,
final bank or final memory. -/
def Returns.changeInputs {w : ℕ} {c : Code} {p q : Arg → Word w} {a b : TeamOpcode.Macros w 8}
    {s t : Bank w} {m n : Memory w} (ret : Returns c p a s m)
    (publicWords : p=q) (macros : a=b) (registers : s=t) (memory : m=n) :
    Returns c q b t n :=
  ⟨ret.val,by subst q b t n; exact ret.property⟩

/-- The observations used by every later call are the very original ones. -/
theorem Returns.changeInputs_val {w : ℕ} {c : Code} {p q : Arg → Word w} {a b : TeamOpcode.Macros w 8}
    {s t : Bank w} {m n : Memory w} (ret : Returns c p a s m)
    (pub : p=q) (mac : a=b) (bank : s=t) (ram : m=n) :
    (ret.changeInputs pub mac bank ram).val=ret.val := rfl

end RoutingISA.Evaluator

namespace TeamContraction

open VPVNP BurstRAM RoutingISA.Evaluator RoutingISA.Pins

variable {R r t d link inner n w : ℕ} {Edge : Type}
    {G H : Wiring R r t d link inner n Edge} (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool)

/-- A team’s substituted pin width only uses its index and the fixed pin count. -/
theorem Wiring.pinLayout_guessWidth_at (i₀ h₀ s₀ i₁ h₁ s₁ : ℕ) :
    (G.pinLayout u i₀ h₀ s₀).guessWidth=(H.pinLayout u i₁ h₁ s₁).guessWidth := rfl

/-- The literal, exterior and supplied pin bits form the initial memory.
The three later scratch addresses may be chosen independently on both sides. -/
theorem Wiring.processorMemory_at (same : G=H) (i₀ h₀ s₀ i₁ h₁ s₁ : ℕ) :
    let fields := G.processorFields u pin ext i₀ h₀ s₀
    RAMMemory.initialMemory fields.header.length (TeamTapeInputEmit.headerWord w fields.header) =
      processorMemory (H.processorFields u pin ext i₁ h₁ s₁) w := by
  subst H
  rfl

end TeamContraction

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator

/-- The installed evaluator uses the same native routines at the raw startup
and at the pin continuation, independently of the chosen boot witness. -/
theorem BootedPinStart.installed_routines_at {R r t d link inner n w : ℕ} {Edge : Type}
    {gen : Fragment IO} {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    {ext : Exterior R r link → Bool} {u : Fin (R+1)} (B : BootedPinStart gen G pub reg args pin ext u) :
    install gen n (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)) =
      install gen n B.start.routines := rfl

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterOwnedPaddingWidths

/-! # Actual occupied-width pointer and full square array after the owned return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA RoutingISA.Evaluator RoutingISA.CubeArena RoutingISA.LocalRow
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0489 (array_word)

/-- The original interval directory supplies both the width-array pointer and
all its occupied bin widths in the later returned host memory. -/
theorem owned_widths {ar : CubeArena.Layout} {il : NativeIntervals.Layout} {frame controls R broadcast : ℕ}
    {axis : Fin (ar.n+1)} {before dir initial written mem : ℕ → ℕ}
    (keep : FiniteEvaluator.CubeAllocation.HostRetention ar frame initial written mem)
    (entry : NativeEntry ar frame controls axis R (powerHeaderImage ar broadcast dir) initial written)
    (atFrame : il.frame=frame) (fields : il.Fields before) (image : il.Image before il.count dir)
    (low : ∀ x < ar.publicBase, dir x=initial x) (width : il.widths=ar.widthBase) (ord : il.ordinals=ar.ordinalBase) :
    mem (frame+57)=ar.widthBase ∧ ∀ k < ar.alphabet^2, mem (ar.widthBase+k)=dir (il.widths+k) := by
  have primary := keep.primary
  have header := ar.writer_order.1
  obtain ⟨_,_,_,_,widthLo,ordinalLo,_,powHi,groupHi,teamHi,pairHi,hostHi,recordHi⟩ := ar.group_order
  have widthEnd : ar.widthBase+ar.alphabet^2=ar.ordinalBase := rfl
  have ordEnd : ar.ordinalBase+ar.cables=ar.powerBase := rfl
  obtain ⟨scheduled,res,im⟩ := entry.image
  constructor
  · have ptr := fields.2.2.2.2.1
    rw [atFrame,width] at ptr
    have preserved := image.outside (frame+57) (by rw [width]; omega) (by rw [ord]; omega)
    exact (keep.lower _ (by omega) (by omega) (by omega)).trans ((low _ (by omega)).symm.trans (preserved.trans ptr))
  · intro k hk
    have lo : ar.publicBase ≤ ar.widthBase+k := by omega
    have hi : ar.widthBase+k < ar.powerBase := by omega
    rw [width]
    exact (keep.tables _ lo (by omega)).trans ((scheduled_before ar res im.pairRows
      ⟨rfl,rfl,rfl,rfl,rfl⟩ (by omega)).trans (array_word ar dir broadcast lo hi))

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReportPublishedExtent

/-! # The two report widths after private placement and demand publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP.BurstRAM VPVNP.VerifierNetwork RoutingISA Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open GeometryFrameEncoding ParseBatchSort DiagonalResidueRAM

/-- The complete tail after the private placement pairs survives the two
native writers. This includes every live pair, every private cell extent and
the word that points to the original site inside that cell. -/
theorem published_after_private_pairs {D : Directory.Layout} {frame origin cables cells next gap w : ℕ}
    (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory w}
    (place : (privateLayout frame origin cables cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (a : ℕ) (above : (bases origin cables cells D.entries).livePairs ≤ a) :
    readings (Directory.ISA.publish placed frame next (D.directory pp lp)) a=readings profile a := by
  dsimp only [bases] at above
  have packed := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
  have h := place.outside a (fun j hj => by dsimp only [privateLayout,bases]; omega)
    (.inr (by dsimp only [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]; omega))
  exact (congrArg Fin.val (CableTriples.published_outside placed frame next (D.directory pp lp) a
    (by omega) (.inr (by omega)))).trans h

/-- The first appended column at a cell retains its entire private extent. -/
theorem published_private_extent {D : Directory.Layout} {frame origin cables cells next gap w ports : ℕ}
    (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory w}
    (place : (privateLayout frame origin cables cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin) (c : Fin cells) :
    let a := (bases origin cables cells D.entries).livePairs+2*ports+c.val
    readings (Directory.ISA.publish placed frame next (D.directory pp lp)) a=readings profile a := by
  intro a
  exact published_after_private_pairs pp lp place low reserve a (by dsimp only [a]; omega)

variable {dim sites cables ports cells cb lb bits w frame origin next gap o : ℕ}
    {P σ : Type*} [Fintype P] [Fintype σ] {sizes : P → ℕ} (N : Network dim P sizes)
    (cell : N.Site → Fin cells) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin sites)
    (edgeID : N.Edge ↪ Fin cables) (portID : P ↪ Fin ports) (F : Fields sites cables ports cells cb lb bits σ)
    {x : σ → Bool} (D : Directory.Layout) (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory w}
local notation "table" => bases origin cables cells D.entries
local notation3 (prettyPrint := false) "published" => readings (Directory.ISA.publish placed frame next (D.directory pp lp))

/-- The columns used by the report preparation are the supplied size and
the sum of the guessed wires and the private program sizes on this exact
network, including empty cells. -/
theorem Image.published_reportWidths
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings profile))
    (net : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (place : (privateLayout frame origin cables cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (rest : Frame σ (Outputs o bits)) (width : bits ≤ w)
    (words : ∀ i : Fin ((cells+(D.entries+cells))+o),
      profile (origin+cables*3+count cables cells D.entries (D.teams*D.sites)+i.val)=
        word w (value fun j => (withPrivateViews F (siteID ∘ original) rest).eval x (.inl (i,j))))
    (c : Fin cells) :
    published ((table).ends+2*cables+c.val)=suppliedSize N cell c ∧
      published ((table).livePairs+2*(D.teams*D.sites)+c.val)=guessedSize N cell c+siteSize N cell c aux := by
  refine ⟨image.published_supplied N cell aux siteID edgeID portID F D original live pp lp net codes fit place low reserve c,
    (published_private_extent pp lp place low reserve c).trans ?_⟩
  exact (owned_words N cell aux siteID edgeID portID F net fit original rest origin profile width words).1 c

/-- At each originally present site ordinal, the published pointer is the
actual start of that site's private program bank in its receiving cell. -/
theorem published_original_siteBase
    (net : Represents N cell aux siteID edgeID portID F x)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (place : (privateLayout frame origin cables cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (rest : Frame σ (Outputs o bits)) (width : bits ≤ w)
    (words : ∀ i : Fin ((cells+(D.entries+cells))+o),
      profile (origin+cables*3+count cables cells D.entries (D.teams*D.sites)+i.val)=
        word w (value fun j => (withPrivateViews F (siteID ∘ original) rest).eval x (.inl (i,j))))
    (i : Fin D.entries) :
    published ((table).livePairs+2*(D.teams*D.sites)+cells+i.val)=
      siteBase N cell (cell (original i)) siteID aux ⟨original i,rfl⟩ := by
  exact (published_after_private_pairs pp lp place low reserve _ (by omega)).trans
    ((owned_words N cell aux siteID edgeID portID F net fit original rest origin profile width words).2.1 i)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryFrozenHeaderSelection

/-! # Physical selection of one history across arbitrary signed declarations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots VerifierNetwork
open RoutingISA RoutingISA.Pins GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit
open Shortening Adaptive Packing Epoch.Round RoutingISA.Evaluator
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open Cover Packing.Inherited Packing.Inherited.FrozenTape PackedHistoryCircuit.Normalized.SelectedSchedule
open ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar BorderVNP.Cube
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {K : Type} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines a link n e : ℕ}
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
variable (S : SiteData teams r reg 32 W a) (fit : fitsWith physical reg 32 r W a teams link n e)
variable (valuation entry totals : Fin (teams+1) → ℕ) (old : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)
variable [NeZero dim] {sched : Normalized.SiteSchedule paid} {depth rounds copies headerFactor Q : ℕ}
    (plan : SelectedSchedule.SeedPlan sched n r depth rounds copies headerFactor Q)
    {time p₀ seedLink inner : ℕ} {Edge : Type} [Fintype Edge] (G₀ : Wiring teams r time p₀ seedLink inner n Edge)
    (tileOrder : Fin (ExternalSew.GridHosts.tileCount (Fintype.card (Epoch.Cube dim)) depth) ≃
      (Fin (Fintype.card (Epoch.Cube dim)) → Cover.Deck (depth+2)))
    (position : (Fin (Fintype.card (Epoch.Cube dim)) → Cover.Deck (depth+2)) →
      {v : EuclideanSpace ℝ (Fin dim) // ‖v‖ ≤ 1})
    {X : Type} [Fintype X] {g : ℕ} {len : Fin n} {state : Fin g}
    (witness : DeckGrid.WiredWitness G₀ len dim (Fintype.card (Epoch.Cube dim)) depth tileOrder state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (siteID : (witness.routedFine position).Site ↪ Fin ns) (edgeID : (witness.routedFine position).Edge ↪ Fin ne)
    (portID : Fin r × Fin (publicWidth G₀) ↪ Fin np)
    (tableData : (DeckGrid.seedBundle G₀ (Fintype.card (Epoch.Cube dim)) depth tileOrder position copies).Tables K)
    (x : X → Bool)
    (wr : SelectedSchedule.WidthRanges sched (depth+1) rounds (60*TeamScales.logWidth r n)) (hm : 0<labels)
    {reserve o b : ℕ} (widths : ℕ → ℕ)
    (order : ∀ j, EnrichedOuter.Machine.Guess sched (depth+1) (fun _ _ => 60*TeamScales.logWidth r n) j ≃ Fin (widths j))
    (fits : broadcastWidth (fan sched) widths rounds ≤ reserve)
    (emit : Frame ((X ⊕ Fin reserve) ⊕ ProgramSchemas.outerPins sched (depth+1) (60*TeamScales.logWidth r n)
      (Boundary.seedFormat G₀ tileOrder position copies) rounds) (Fin o × Fin b))

local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "bottom" => (plan.execute G₀ tileOrder position X).choose
local notation3 (prettyPrint := false) "leaf" => plan.frozenLeaf G₀ tileOrder position witness tag siteID edgeID portID tableData x
local notation3 (prettyPrint := false) "source" => plan.frozenStart G₀ tileOrder position X
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G₀ tileOrder position copies
local notation "hdrPorts" => WorkWords.grouped (CoverScale.sites (Epoch.Cube dim) (depth+1))
  (copies*ExternalSew.GridHosts.inputBlockWidth r n (Fintype.card (Epoch.Cube dim)) depth)
local notation "key" => Equiv.toEmbedding (finCongr (SelectedSchedule.seedPortCount (D:=dim) depth))
local notation3 (prettyPrint := false) "aug" => plan.compiled.tapeSteps fmt hdrPorts key wr hm
local notation3 (prettyPrint := false) "history" => PackedHistoryCircuit.compile aug rounds le_rfl (repeatLeaf (fan sched) source rounds)
local notation "slots" => broadcastOrder (fan sched) widths order rounds
local notation3 (prettyPrint := false) "nativeCode" => plan.compiled.machine.nativeCode leaf bottom x rfl widths order fits
variable (D : Packing.Directory.Layout)
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=reg) physical a link L.header
local notation "fresh" => StartupArena.next arena + 7*D.candidates
variable (gateCeiling : ℕ)
local notation "table" => reservedGeometryTable history slots fits emit x gateCeiling
local notation "off" => StartupArena.literal arena/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size table) o b*W) r
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extWords" => fun u : Fin (teams+1) => Allocation.fields (old u) fresh reserve (Table.size table) o b off ell
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extWords u)
local notation "geometryBits" => fun _ : Fin (teams+1) => GeometryAdvice.serialized (GeometryAdvice.packet (w := W)
  fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
variable (boot : GeometryAdvice.Stripe) (bootBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
local notation "start" => freeStartWith physical r 32 reg W n
local notation "sites" => reader.startupSitesWith physical P S place fit D boot st bootBits geometryBits strings L.header
variable {axes groups cap claimsDim : ℕ} (physicalHeader : JointHeader.PositiveFields reserve axes groups cap (teams+1) claimsDim tally)
local notation "hdr" => JointHeader.PositiveFields.bits physicalHeader
local notation "word" => JointHeader.PositiveFields.profile physicalHeader


set_option maxRecDepth 8000 in
set_option maxHeartbeats 3600000 in
/-- One returning physical site determines the unique frozen history. Every
site on every positive declaration with the same profile then enumerates its
own pin choices and reads the same history's packet, with its own saved boot
fields and initial memory. -/
theorem ChosenReader.frozen_profile_header_selection
    (gateFit : (geometryTable history slots fits emit x).size ≤ gateCeiling) (length : (hdr).length = L.header)
    (regions : JointRoom D start a boot st) (copiesFit : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve gateCeiling o b W < 2^W)
    (first : HeaderExterior L hdr) (team : Fin (teams+1)) (initialPin : Fin indexWidth → Bool)
    (ops : TeamOpcode.Macros W 8) (registers : Bank W) :
    let T := sites
    let G := wiringWith physical P T indexWidth link n e fit
    let op := reader.siteOperandsWith physical P S place fit L.header team
    let firstFields := G.processorFields team initialPin first.val op.layout.ibase op.layout.hbase op.layout.starbase
    let firstMem := RAMMemory.initialMemory firstFields.header.length (TeamTapeInputEmit.headerWord W firstFields.header)
    Nonempty (Returns (Evaluator.withStartup pinGeometry) (T.publicWords team) ops registers firstMem) ↔
      ∃! hist : (packHistory leaf plan.compiled.machine.epoch rounds).Index,
        (nativeCode hist).val=word ∧
        ∀ (p : JointHeader.PositiveFields reserve axes groups cap (teams+1) claimsDim tally),
          p.profile=word → ∀ (wire : HeaderExterior L p.bits) (u : Fin (teams+1))
            (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W),
          let B := reader.siteOperandsWith physical P S place fit L.header u
          let pk := reader.packetAt (place u)
          let pub := T.publicWords u
          let F := G.processorFields u pin wire.val B.layout.ibase B.layout.hbase B.layout.starbase
          let f := G.transferFrame u L.header B.broadcastBase
          let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
          let time := jointBudget pk.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
            GeometryAdviceRate.ticks gateCeiling reserve o b W)
          let dest := Allocation.dest fresh reserve gateCeiling o b
          let slot := adviceOffsetWith physical r 32 reg W n
          ∃ fields : Pins.ProcessorFields ((arena).operands u slot pk).layout, HEq fields F ∧
            ProfilePaths (Evaluator.withStartup pinGeometry) B.layout.guessWidth pub mac bank initial True time dest
              (emittedWords history slots fits emit x (nativeCode hist).val)
              (BootResidence (F:=fields) arena u slot pk f B.advice pub mac p.bits initial bank) := by
  intro T G op firstFields firstMem
  constructor
  · intro returned
    have read := reader.frozen_profile_positive_sites physical P S fit valuation entry totals old L plan G₀ tileOrder
      position witness tag siteID edgeID portID tableData x wr hm widths order fits emit D gateCeiling boot bootBits
      strings physicalHeader gateFit length first team initialPin ops registers regions copiesFit width endFits
    obtain ⟨hist,decoded,unique⟩ := read.1.mp returned
    refine ⟨hist,⟨decoded,?_⟩,fun other evidence => unique other evidence.1⟩
    intro p same wire u pin mac bank
    have copied := p.bits_length.trans (physicalHeader.bits_length.symm.trans length)
    exact reader.frozen_profile_chosen_paths_physical physical P S fit valuation entry totals old L plan G₀ tileOrder
      position witness tag siteID edgeID portID tableData x wr hm widths order fits emit D gateCeiling boot bootBits
      strings p gateFit copied wire u pin mac bank regions copiesFit width endFits hist (decoded.trans same.symm)
  · rintro ⟨hist,⟨_,paths⟩,_⟩
    obtain ⟨_,_,observed⟩ := paths physicalHeader rfl first team initialPin ops registers
    exact observed.passes.mpr trivial

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalBootedRawPin

/-! # The raw substituted row at all the booted signed pin returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open RoutingISA RoutingISA.Pins RoutingISA.Evaluator VPVNP.BurstRAM CellMacro.Generator ProcessorSlots
open scoped Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (ib hb sb : Fin (R+1) → ℕ)

/-- A raw row is guessed by the lead team. The others have an empty local
guess and physically write zero on their entire inactive substitution array. -/
theorem Wiring.substitution_jointGuess (raw : Fin d → Bool) (u : Fin (R+1)) (m : Memory w) :
    let L := G.pinLayout u (ib u) (hb u) (sb u)
    SubstitutionAt L (extendGuess ((G.jointGuess ib hb sb).symm raw u)) m ↔
      SubstitutionAt L (extendGuess raw) m := by
  intro L
  by_cases lead : u=0
  · subst u
    rfl
  · have inactive (i : ℕ) : ¬ L.active i := fun h => lead (Fin.ext h.1)
    simp only [SubstitutionAt,ite_eq_right (inactive _)]

variable {gen : Fragment IO} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {col : Fin d → Bool} {ext : Exterior R r link → Bool}
    (B : ∀ u, BootedPinStart gen G pub reg args col ext u)

local notation3 (prettyPrint := false) "sub" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "live" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "ref" => fun u => (args u).starbase
local notation3 (prettyPrint := false) "layout" => fun u => G.pinLayout u ((args u).ibase) ((args u).hbase) ((args u).starbase)
local notation3 (prettyPrint := false) "digits" => (G.jointGuess sub live ref).symm

/-- The original raw row of (11.2) is physically present at the exact pin
returns in the joint exterior prefix decomposition. The calling column is
independent of these substituted row bits. -/
theorem ProcessorSlots.BootedPinStart.raw_substitution (raw : Fin d → Bool) (u : Fin (R+1))
    (apart : Separated (layout u)) :
    SubstitutionAt (layout u) (extendGuess raw) ((B u).pins (digits raw u)).val.2.2 := by
  apply (G.substitution_jointGuess sub live ref raw u _).mp
  rw [((B u).outputs (digits raw u)).2.2.2.2]
  intro i hi
  exact preparedMemory_substitute (layout u) _ _ apart le_rfl hi

/-- The immutable raw row survives the actual geometry return at every booted
team when its scratch region starts after the two pin arrays. -/
theorem ProcessorSlots.BootedPinStart.raw_geometry (raw : Fin d → Bool) (u : Fin (R+1))
    (apart : Separated (layout u)) {fresh dest clock o : ℕ} {outputs : Fin o → ℕ}
    {trace : List (TeamRAM.Event w)} {last : Bank w} {mem : Memory w} :
    let chosen := (B u).pins (digits raw u)
    PackedHistoryCircuit.GeometryReturn (pub u) (RoutingISA.CompactMachine.install gen n (B u).start.routines)
      chosen.val.2.1 chosen.val.2.2 fresh dest clock outputs trace last mem →
    (layout u).ibase+(layout u).count ≤ fresh → SubstitutionAt (layout u) (extendGuess raw) mem := by
  intro chosen returned upper
  exact Diagonal.ExternalSew.substitution_geometry (BootedPinStart.raw_substitution G B raw u apart) returned upper

end TeamContraction

end BorderVNP
end Computability
end OAI

end
