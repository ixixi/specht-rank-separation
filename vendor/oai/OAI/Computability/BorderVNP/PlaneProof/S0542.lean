module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0535
public import OAI.Computability.BorderVNP.PlaneProof.S0345
public import OAI.Computability.BorderVNP.PlaneProof.S0194
public import OAI.Computability.BorderVNP.PlaneProof.S0413
public import OAI.Computability.BorderVNP.PlaneProof.S0535B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeDemandAdmission

/-! # Every honest declaration of the signed seven-word packet is admitted -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical Diagonal Diagonal.CellEntries
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.GroupWeights TeamScales Filter
open scoped BigOperators Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0194 (list_get_sum)

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0091 (read_write)

private theorem allowed_of_canonical {n d blocks b h K s R X : ℕ} {Cell A : Type*} [Fintype A]
    (label : Cell → Label (n+1) d) (recv : A → Cell) (amount : A → ℕ)
    (sel : Packet n d blocks → Selector n K h)
    (ok : declarationCapacity R X blocks b K h
      (chosen b s sel,subtotals itemRow (crossCount b s sel) (chosen b s sel)) label recv amount) :
    broadcastAllowed R X blocks b K h label recv amount (broadcast b s sel) := by
  refine ⟨(RoutingISA.LocalRow.broadcast_passes_minimum b s sel).2,?_⟩
  let raw := broadcast b s sel
  have eqn : (Fin.ofNat (n+1) (readCode (n+1) raw.1),
      fun (pair : Sym2 (Fin d)) (j : Fin (n+1)) => readCode (declarationCap n d blocks b h s+1) (raw.2 pair j)) =
      (chosen b s sel,subtotals itemRow (crossCount b s sel) (chosen b s sel)) := by
    apply Prod.ext
    · apply Fin.ext
      simp only [raw,broadcast,read_write,Fin.ofNat,Fin.val_mk,Nat.mod_eq_of_lt (chosen b s sel).isLt]
    · funext pair j
      simp only [raw,broadcast,read_write]
  exact eqn.symm ▸ ok

/-- On the calibrated range, every selector on the physical mean-balanced
packet passes the independent public-capacity test. The rows, their
destinations and their widths come from the actual seven-word directory. -/
theorem eventually_packet_admission {F : Type} [Field F] (cube : FixedCube F)
    {α ξ : ℝ} (hα : 0 < α) (hξ : ξ < α/3) (hgap : 8*α*(cube.pred+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (r R d C : ℕ) {netDim ne np : ℕ}
      {P : Type} [Fintype P] {bits : P → ℕ} (N : Network netDim P bits)
      (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
      (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
      (gap : ℕ) (bounds : dir.DestinationBounds) {Team : Type} [Fintype Team] (teams : Fin (R+1) ≃ Team)
      (hd : 0 < d) (localMass : ℕ),
      let X := exterior ξ r k
      let list := rows N cell edge port dir old live gap
      let recv := receiver N cell edge port dir old live gap bounds
      let amount := fun j : Fin list.length => list[j.val].width
      ∀ budget : PackedLabelBudget N cell recv amount ((R+1)*X : ℕ) localMass (d^(cube.pred+1)),
      let placed := packet N cell edge port dir old live gap bounds cube teams hd budget
      1 ≤ r → (R+1 : ℝ) ≤ (k:ℝ)^(2*α) → d = alphabet α k →
      dir.teams=R+1 → dir.processors=r → dir.literal=literal α k → 0<dir.fields →
      dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) →
      ∀ select : Packet cube.pred d placed.blocks → Selector cube.pred cube.copies cube.h,
      broadcastAllowed R X placed.blocks cube.b cube.copies cube.h placed.label recv amount
        (broadcast cube.b cube.width select) := by
  filter_upwards [cube.eventually_declarationCapacity hα hξ hgap] with k charge
  intro r R d C netDim ne np P _ bits N cell edge port dir old live gap bounds Team _ teams hd localMass X list recv
    amount budget placed hr hR groups dt dp dl fields tail select
  let index := chosen cube.b cube.width select
  let decl := (index,subtotals itemRow (crossCount cube.b cube.width select) index)
  apply allowed_of_canonical placed.label recv amount select
  have written := dir.populated_width (privatePair N cell edge port dir old live gap)
    (livePair N cell edge port dir old live gap) bounds.processors fields bounds.block tail
  change (list.map Directory.Row.width).sum ≤ dir.teams*((dir.fields+1)*(dir.processors*dir.literal)) at written
  rw [list_get_sum,dt,dp,dl] at written
  have f : dir.fields+1≤3 := by have hi := bounds.fields; omega
  have total : (∑ i, amount i) ≤ 3*(R+1)*r*literal α k := by
    exact written.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ f)).trans_eq (by ring))
  have bal := (meanPackedLoads N cell recv amount (List.finRange C) (List.nodup_finRange _) (by ext; simp)
    cube.pred d hd budget).2
  have block : placed.blocks=blocksFor (X*(R+1) : ℕ) (cube.h*cube.b) (d^(cube.pred+1)) := by
    rw [Nat.mul_comm X]; rfl
  -- The arithmetic estimate uses just the symbol and cell dimensions.
  let dimensions : GroupWeights.Layout := ⟨0,0,d,cube.pred+1,0,0,0,0,C,0,0,0,0,0,0⟩
  apply charge r R dimensions placed.blocks (Fin list.length) decl select placed.label recv amount hr hR groups block
    ((passesLengths_iff cube.b cube.width select decl).2 rfl)
  · rw [Nat.mul_comm X]
    exact bal
  · exact total

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalDeployedFrozenBoots

/-! # Physical boot on the fully deployed signed site table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation "first" => freeStartWith physical r 32 64 rw (k+1)


open RoutingISA.Evaluator JointHeader BorderVNP.Cube RoutingISA.CompactMachine

local notation3 (prettyPrint := false) "actual" => reader.deployedFrozenSites physical P S fit W pos sites edges ports copies bundles
  headerFactor L t task exteriorBudget
local notation3 (prettyPrint := false) "sewn" => SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical fit
  ((actual).enrichedFree physical P (k+1) ec link) indexWidth
local notation3 (prettyPrint := false) "adOff" => adviceOffsetWith physical r 32 64 rw (k+1)
local notation3 (prettyPrint := false) "rawBase" => SignedTaskArena.rawAddress A₀ task.cube.header.profile task.cube.n
  task.cube.header.d task.cube.header.cap
local notation3 (prettyPrint := false) "off" => (A₀).literal/4
local notation3 (prettyPrint := false) "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation3 (prettyPrint := false) "st" => Allocation.stripe fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "installed" u => Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "loc" u => ReaderPlacement.inArena A₀ (places u).valuation (places u).entry (places u).totals (installed u)
local notation3 (prettyPrint := false) "pk" u => reader.packetAt (loc u)
local notation3 (prettyPrint := false) "args" => fun u : Fin (R+1) => (A₀).unitAddresses adOff (pk u)
local notation3 (prettyPrint := false) "geomBits" => GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh
  (Allocation.packed fresh reserve (Table.size t) o field rw) t (fun i => (A₀).broadcastBase+1+Fin.val i))
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))
local notation3 (prettyPrint := false) "frame" u => (sewn).transferFrame u L.header (A₀).broadcastBase
local notation3 (prettyPrint := false) "full" u => signedProfileExtension task (signedBudgetWords rw exteriorBudget) dir origin
  task.cube.cables task.cube.cells rawBase (Fin.val u) rw fresh reserve (Table.size t) o field off ell

/-- For all live indices, choose a physical boot on the deployed signed literal
before selecting any local continuation. The reference bits, signed guard budget,
original verifier rows and entire gate stripe are those of this same deployment. -/
theorem ChosenReader.deployedFrozenSites_boots (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) st) (copiesFit : reader.packetBitCount≤r)
    (memFit : (A₀).next<2^rw) (hw : 0<rw) (three : 2<R+1) (hdr : 0<L.header) (cap : L.header≤r*link)
    (clock : ∀ u, packetUnitBudget ((args) u).advice.count rw (frame u)
      ((sewn).pinLayout u ((args) u).ibase ((args) u).hbase ((args) u).starbase)≤S.limit.val) :
    (∀ u, ((args) u).Fitted sewn u (pk u) ((actual).publicWords u) adOff ∧
      (pk u).reference=(boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode reader.star) ∧
    ∃ B : (pin : Fin indexWidth → Bool) → (x : {z // PositiveExterior sewn args pin rw z}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver sewn (actual).publicWords (actual).registers args pin x.val u,
    ∀ pin x u, let ad := (args) u
      let F := (sewn).processorFields u pin x.val ad.ibase ad.hbase ad.starbase
      let pub := (actual).publicWords u
      let header := observed L x.val fixed
      let m := (B pin x u).memory
      (B pin x u).used≤(actual).limit.val ∧ BootHeaderState F (frame u) ad.advice (pk u) pub header (B pin x u).out m ∧
        JointImage dir first a (signedBootStripe first) st [] geomBits strings u.val F ∧
        LocalRow.BootPins pub (frame u) (full u) header m ∧ ∀ j : Fin 81, m ((pub 0).val+31+j.val)=(full u) j := by
  have fitted (u : Fin (R+1)) : ((args) u).Fitted sewn u (pk u) ((actual).publicWords u) adOff := by
    change ((args) u).Fitted sewn u (pk u) ((reader.siteOperandsWith physical P ordinary (fun j => loc j)
      fit L.header u).bank ((ordinary).publicWords u)) adOff
    rw [reader.siteOperands_arenaWith physical P ordinary fit (fun j => (places j).valuation)
      (fun j => (places j).entry) (fun j => (places j).totals) (fun j => installed j) L u]
    exact fitted_programArena physical P actual fit L.header reader.packetBitCount u (pk u) ((ordinary).publicWords u)
      three hdr cap (reader.packetAt_length (loc u)).le copiesFit memFit
  refine ⟨fun u => ⟨fitted u,?_⟩,?_⟩
  · rfl
  let runs := reader.frozenSignedBoot physical P ordinary fit W pos sites edges ports copies bundles headerFactor
    (fun u => (places u).valuation) (fun u => (places u).entry) (fun u => (places u).totals) (fun _ => routed)
    L t (signedBootStripe first) (fun _ => []) gap (fun _ => task) (fun _ => rawBase) Fin.val (fun _ => rw)
    task.cube.header.d task.cube.n task.cube.header.blocks task.cube.b task.cube.h task.cube.s
    fixed regions copiesFit memFit hw (fun u => ⟨fitted u,clock u⟩)
  refine ⟨fun pin => (runs pin).choose,?_⟩
  intro pin x u ad F pub header m
  obtain ⟨paid,boot,real,cube,loaded⟩ := (runs pin).choose_spec x u
  have eqn : (installed u)=full u := by
    apply reader.deployedFrozenSites_fields
  refine ⟨paid,boot,real,eqn ▸ cube,?_⟩
  intro j
  exact (loaded j).trans ((congrFun (task.extension_joint rawBase u.val rw routed fresh reserve (Table.size t)
    o field off ell task.cube.header.d task.cube.n task.cube.header.blocks task.cube.b task.cube.h task.cube.s).symm j).trans
    (congrFun eqn j))

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenBootMeter

/-! # The signed processor's actual startup cost before selecting any site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamScales TeamSite
open FieldProcessor (Scale freeWidth)
open scoped Classical

variable {Q Γ : Type} [Fintype Q] {μ g r n R w ec pins : ℕ} {α ξ : ℝ}
    {eval : Code} {lib : Fin 8 → Macro Q Γ μ g} {mark : Fin 8 → Γ}
local notation "prog" => Code.program (withStartup eval)
local notation "physical" => TimedProcessor.machine prog lib mark
local notation "width₀" => freeWidth physical α 32 64 r w n
local notation "ell" => link ξ (R+1) n
variable {geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark) ((withStartup eval).slots+1)
    64 32 α ξ r n R w ec} {header copied : ℕ} {pack : Fin (R+1) → ReferencePacket w pins}

/-- The timed initialization bound also applies after replacing the literal
advice, since neither physical frame size counts the contents of its bits. -/
theorem AllocatedPacketReady.installedTicks (ready : AllocatedPacketReady eval lib mark geo header copied pack)
    (site : SiteData R r 64 32 w width₀) (u : Fin (R+1)) :
    let ad := (programArena physical R r w n width₀ ell header copied).unitAddresses
      (adviceOffsetWith physical r 32 64 w n) (pack u)
    let wire := wiringWith physical prog site pins ell n ec geo.fits
    packetUnitBudget ad.advice.count w (wire.transferFrame u ad.header ad.dst)
      (wire.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ ticks ξ r n := by
  intro ad wire
  let patched := wiringWith physical prog (site.withPacket pack) pins ell n ec geo.fits
  have cost : packetUnitBudget ad.advice.count w (patched.transferFrame u ad.header ad.dst)
      (patched.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ ticks ξ r n :=
    (ready site (fun _ _ => 0) u).2
  have len : patched.program.length=wire.program.length := rfl
  simpa only [Wiring.transferFrame,Wiring.pinLayout,len] using cost

end TeamContraction.ProcessorSlots

namespace Diagonal

open Crossing Branch PackedHistoryCircuit.Normalized VPVNP BurstRAM
open TeamContraction TeamContraction.ProcessorSlots TeamSite TeamScales Filter
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine
open FieldProcessor (Scale freeWidth)
open scoped Classical

section Reader

variable {F K : Type} [Field F] [Field K] {D m : ℕ} {G : PaidIdentity F D m}
    {ι : Type} [Fintype ι] {aux : ι → F} {q k size : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {common : CommonField G aux q k size ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    {R r w pin ec : ℕ} {α ξ : ℝ} (cube : FixedCube K)
    (reader : ChosenReader chart (R+1) r w w w pin)

local notation3 (prettyPrint := false) "physical" => cube.signedSiteProgram G
local notation3 (prettyPrint := false) "eval" => signedBody (cube.cubeID G)
local notation3 (prettyPrint := false) "P" => (signedProgram (cube.cubeID G)).program
local notation3 (prettyPrint := false) "ell" => link ξ (R+1) (k+1)
local notation3 (prettyPrint := false) "a" => freeWidth physical α 32 64 r w (k+1)
local notation3 (prettyPrint := false) "pins" => (pairedTableParameters (k+1) size+2)*pin

variable (geo : Scale (cube.signedSiteProgram G) ((withStartup (signedBody (cube.cubeID G))).slots+1)
    64 32 α ξ r (k+1) R w ec) (L : Routing.WireLayout (R+1) r (link ξ (R+1) (k+1)))
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a ell L.header
local notation3 (prettyPrint := false) "base" => adviceOffsetWith physical r 32 64 w (k+1)

/-- The measured gather, common-header copy and native pin startup on each
site at this length. The operand placement and literal table may vary
after the absolute simulation cutoff has been chosen. -/
def ChosenReader.FrozenBootMeter : Prop :=
  ∀ (valuation entry total : Fin (R+1) → ℕ) (ext : Fin (R+1) → Fin 81 → Word w)
    (site : SiteData R r 64 32 w a) (u : Fin (R+1)),
    let packet := reader.packetAt (ReaderPlacement.inArena arena (valuation u) (entry u) (total u) (ext u))
    let ad := (arena).unitAddresses base packet
    let wire := wiringWith physical P site pins ell (k+1) ec geo.fits
    packetUnitBudget ad.advice.count w (wire.transferFrame u ad.header ad.dst)
      (wire.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ ticks ξ r (k+1)

end Reader

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
/-- The deadline is met simultaneously for the installed signed program on
the stretched sequence. The choice of scale precedes every field chart,
charged reader, site literal and operand bank. -/
theorem JointSchedule.eventually_frozen_boot_meter (φ : K →+* F) (q : ℕ)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c power : ℕ) :
    ∀ᶠ k : ℕ in atTop, let n := k+1
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let w := b.physical.word n
      let ξ := (s.τ:ℝ)/5
      let ec := Wires.sortExponent (block ξ n)
      let T := f (adviceScale b.σ b.ρ n)
      ∃ geo : Scale (cube.signedSiteProgram G) ((withStartup (signedBody (cube.cubeID G))).slots+1)
        64 32 s.α ξ r n R w ec,
      ∀ {size : ℕ} {ord : Fin n × Bool ≃ Fin (2*n)}
        {common : CommonField G (φ ∘ cube.table) q k size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r w w w (T+6)), reader.charge ≤ c*(T+1)^power →
        ∀ L : Routing.WireLayout (R+1) r (link ξ (R+1) n), 0<L.header → reader.FrozenBootMeter cube geo L := by
  filter_upwards [b.eventually_fixed_signed_sites G cube φ q f hf c power] with k offered
  intro n r R w ξ ec T
  obtain ⟨geo,checks⟩ := offered
  refine ⟨geo,?_⟩
  intro size ord common chart prime alg reader small L positive valuation entry total ext site u
  have sameLink : b.physical.link n = link ξ (R+1) n := by
    dsimp only [R,ξ]
    rw [(b.sizes (Nat.succ_pos k)).1]
    rfl
  let L' : Routing.WireLayout (R+1) r (b.physical.link n) :=
    ⟨L.three,L.width,L.header,fun e => by rw [sameLink]; exact L.fits e⟩
  have ready := (checks chart reader small L' positive valuation entry total ext).2.1
  exact ready.installedTicks site u

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeRouteInverse

/-! # The shared native exterior reconstructed by the signed prefix decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)

/-- Before the private reports are interpreted, the inverse route fixes every
physical input wire. This includes the common header and both legs of the
relayed payload, with the unused physical positions filled by zero. -/
theorem PreparationFrame.replay_exterior (raw : SharedWords ar decl) :
    (F.replay fixed raw).1.val = cubeExterior G L F.tab F.row F.dataDir F.privatePlacement F.livePlacement
      F.guess F.rows raw.val header F.length := rfl

/-- Replaying the source reports through the entire pre-call prefix restores
the exact shared wires of their routed assignment, independently of the
report guesses. -/
theorem PreparationFrame.sourceEquiv_exterior (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) :
    ((F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩).1.val =
      cubeExterior G L F.tab F.row F.dataDir F.privatePlacement F.livePlacement F.guess F.rows
        (Scatter.Assignment.Routed.encode owners q.val.val).shared header F.length := by
  change (F.replay fixed (declaredWords ar owners decl q.val)).1.val = _
  exact F.replay_exterior fixed (declaredWords ar owners decl q.val)

end TeamContraction

end BorderVNP
end Computability
end OAI

end
