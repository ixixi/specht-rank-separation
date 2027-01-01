module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0579
public import OAI.Computability.BorderVNP.PlaneProof.S0523B
public import OAI.Computability.BorderVNP.PlaneProof.S0565B
public import OAI.Computability.BorderVNP.PlaneProof.S0549B
public import OAI.Computability.BorderVNP.PlaneProof.S0518
public import OAI.Computability.BorderVNP.PlaneProof.S0558B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarNativeCalls

/-! # Actual private continuations at the selected calendar clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open Diagonal.ExternalSew GridHosts
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 4500

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "n₁" => l+1
local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local notation "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local notation "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)
local notation3 (prettyPrint := false) "task₁" => b.frozenSignedTask cube (l+1) l (size₁) header (initial₁)
  (dir₁) cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories


local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false


open RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator TeamSite
local notation3 (prettyPrint := false) "P₁" => (signedProgram (cube.cubeID paid)).program
local notation3 (prettyPrint := false) "blank₁" => TimedProcessor.scaleData (P₁)
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁)
  (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)
local notation3 (prettyPrint := false) "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation3 (prettyPrint := false) "hold₁" => cal.frozenRouteBlock chart reader chargeFit

/-- The calendar fixes the boot and its time and private-burst limits. On
every jointly returning prefix, including inconsistent report proposals,
the measured clock and original sparse calls give the positive continuations
and their individual native register reads. -/
noncomputable def SignedCalendarAt.frozenNativeCalls :=
  let selected := cal.frozenSites grid qpos position chart reader chargeFit
  let chosen := cal.frozenSites_boots grid qpos position chart reader chargeFit hold₁
  let charges := scales.chosenSignedWindows cube E (l+1) (r₁)
  let burst : TeamScales.width (l+1) (1/2:ℝ) ≤ selected.burst.val := le_rfl
  let limit : selected.limit.val=TeamScales.ticks ξ₁ r₁ (l+1) := rfl
  let fits : charges.core+charges.before+charges.argumentsCalls+charges.finish+charges.reader ≤ selected.limit.val :=
    limit.symm ▸ cal.time
  fun (pin : Fin pins₁ → Bool) measured source =>
    BootedPinStart.nativeCalls (task₁).id (chosen.2.choose pin) selected.limit.val selected.burst.val burst source
      (fun x u => (chosen.2.choose_spec pin x u).1) charges fits measured

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedPreCallSources

/-! # The bare and supported prefix decoder on the selected routed report cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep.SourceReports

open BorderVNP.Cube Physical Physical.NativeAssignments

/-- A shared routed source, its successful endpoint tests, and all the
independently chosen report paths before any team enters its cell bank. -/
abbrev Issued {R : ℕ} {ar : CubeArena.Layout}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) →
      Fin ar.header.d → Fin (R+1)} (src : SourceReports ar owners) :=
  src.Proposals

end RoutingISA.Evaluator.SignedPrep.SourceReports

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
open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)

variable (parameters : RoutingISA.SignedTaskArena.Parameters)
local notation3 (prettyPrint := false) "gap" => parameters.privateGap
local notation3 (prettyPrint := false) "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
variable (arenaBase profileBits : ℕ)
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (frame u)
    (RoutingOutputs.controlsBase (origin u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop

open VPVNP.BurstRAM TeamContraction.ProcessorSlots Routing CellMacro.Generator RoutingISA.CompactMachine
local notation3 (prettyPrint := false) "Hist" => (packHistory leaf plan.compiled.machine.epoch T).Index
local notation3 (prettyPrint := false) "core(" h ")" => plan.signedCoreDirectory (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "rsrc(" h ")" => plan.signedReportSources (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters
  arenaBase profileBits frame origin
local notation3 (prettyPrint := false) "recv(" h "," v ")" => plan.signedReceivedRows (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters
  arenaBase profileBits frame origin v
local notation3 (prettyPrint := false) "routes" => fun h : Hist => (core(h)).Route cube.width
local notation3 (prettyPrint := false) "proposals" => fun (_ : Fin pins → Bool) (h : Hist) (v : (core(h)).Route cube.width) =>
  (u : Fin (R+1)) → ReportAssignments ((recv(h,v.val)).cells u)

/-- The replayed route and the proposed reports in the stable geometric
directory are literally the issued route and per-team private claims of
this original history. Neither the raw pin nor any extra guesses are needed
to renumber the report slots. -/
noncomputable def signedIssuedPrefixCut (i : Fin pins → Bool) (q : Hist) (A : Type)
    (replay : A ≃ (rsrc(q)).Issued) :
    A ≃ Σ v : (core(q)).Route cube.width, proposals i q v := replay

variable {clockWidth headerCap tallyWidth columns : ℕ} (pub : Fin (R+1) → Arg → Word clockWidth)
    (reg : Fin (R+1) → Bank clockWidth) (args : Fin (R+1) → UnitAddresses) (readerPin : Fin pins → Bool)
    (layout : WireLayout (R+1) r link) (fixed : Block (R+1)) (hw : 0<clockWidth)
    (agreeWidth : ∀ u, (args u).header = layout.header) (base : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "headers" => JointHeader.PositiveFields.width profileBits cube.pred
  (BorderVNP.Cube.alphabet α (k+1)) headerCap (R+1) columns tallyWidth
local notation3 (prettyPrint := false) "claims" => Fin ((R+1)*columns*tallyWidth) → Bool
local notation3 (prettyPrint := false) "domains" => PreparedFields (Fin pins → Bool) Hist claims routes proposals

/-- Select the concrete decoded fields from the frozen reader. The bare
certificate is available before any site continuation or joint clock.
The later supported decoder receives exactly that bare wire and RAM tuple. -/
noncomputable def signedBareIssuedPrefixes (hdr : layout.header=headers)
    (room : ∀ u, ((G₁).transferFrame u (args u).header (args u).dst).Fits clockWidth (base u))
    (enc : Hist ↪ (Fin profileBits → Bool))
    (B₀ : (z : {ext // PositiveExterior G₁ args readerPin clockWidth ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G₁ pub reg args readerPin z.val u)
    (decoder : BootedPinStart.PreparedHistoryDecoder SparseExterior.driver (cube.cubeID e) G₁ pub reg
      readerPin layout hdr enc args fixed hw agreeWidth base room B₀) :
    let U := fun z u => (B₀ z u).start
    let ib := fun u => (args u).ibase
    let hb := fun u => (args u).hbase
    let sb := fun u => (args u).starbase
    ∀ (routed : ∀ i (q : Hist) (claim : claims),
      (Σ c : Broadcast cube.pred (BorderVNP.Cube.alphabet α (k+1)) headerCap,
        ParsedPreCall G₁ args readerPin layout fixed hw agreeWidth base room hdr U ib hb sb (fun _ _ => rfl)
          (cube.cubeID e) i ⟨enc q,c,claim⟩) ≃ Σ v : routes q, proposals i q v),
    {path : ((z : {ext // PositiveExterior G₁ args readerPin clockWidth ext}) × ((u : Fin (R+1)) →
      (U z u).Prefix (cube.cubeID e))) ≃ domains //
      ∀ (i : Fin pins → Bool) (q : Hist) (v : routes q) (c : claims) (r₀ : proposals i q v),
        let z := path.symm ⟨i,q,v,c,r₀⟩
        let received := (routed i q c).symm ⟨v,r₀⟩
        z.1.val=received.2.1.val ∧ ∀ u, (z.2 u).2.val=(received.2.2 u).val ∧
          List.ofFn (z.2 u).1=List.ofFn (((G₁).jointGuess ib hb sb).symm i u)} := by
  intro U ib hb sb routed
  exact decoder.bare routes proposals routed

/-- Certifying the post-call cells and joint clock now gives the same
selected row directory on the actual positive team bodies. -/
noncomputable def signedSupportedIssuedPrefixes (hdr : layout.header=headers)
    (room : ∀ u, ((G₁).transferFrame u (args u).header (args u).dst).Fits clockWidth (base u))
    (enc : Hist ↪ (Fin profileBits → Bool))
    (B₀ : (z : {ext // PositiveExterior G₁ args readerPin clockWidth ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G₁ pub reg args readerPin z.val u)
    (decoder : BootedPinStart.PreparedHistoryDecoder SparseExterior.driver (cube.cubeID e) G₁ pub reg
      readerPin layout hdr enc args fixed hw agreeWidth base room B₀) :
    let U := fun z u => (B₀ z u).start
    let ib := fun u => (args u).ibase
    let hb := fun u => (args u).hbase
    let sb := fun u => (args u).starbase
    let mac := TeamSiteEvents.macros (w := clockWidth) (siteLibrary SparseExterior.driver) (nativeClock (k+1))
    ∀ (limit burst : ℕ) (privateRoom : TeamScales.width (k+1) (1/2) ≤ burst)
      (next : ∀ (z : {ext // PositiveExterior G₁ args readerPin clockWidth ext ∧ PinStart.preCallSupport U (cube.cubeID e) ext})
        (u : Fin (R+1)), let team := B₀ ⟨z.val,z.property.1⟩ u
        PositiveContinuation (cube.cubeID e) SparseExterior.driver (k+1) (pub u) mac team.start.bank team.memory team.pins team.used limit)
      (routed : ∀ i (q : Hist) (claim : claims),
      (Σ c : Broadcast cube.pred (BorderVNP.Cube.alphabet α (k+1)) headerCap,
        ParsedPreCall G₁ args readerPin layout fixed hw agreeWidth base room hdr U ib hb sb (fun _ _ => rfl)
          (cube.cubeID e) i ⟨enc q,c,claim⟩) ≃ Σ v : routes q, proposals i q v),
    {path : JointBeforeCells (BootedPinStart.supportedTeam (cube.cubeID e) B₀ limit burst privateRoom next) ≃ domains //
      ∀ (i : Fin pins → Bool) (q : Hist) (v : routes q) (c : claims) (r₀ : proposals i q v),
        let z := path.symm ⟨i,q,v,c,r₀⟩
        let received := (routed i q c).symm ⟨v,r₀⟩
        z.1.val=received.2.1.val ∧ ∀ u, (z.2 u).2.val=(received.2.2 u).val ∧
          List.ofFn (z.2 u).1=List.ofFn (((G₁).jointGuess ib hb sb).symm i u)} := by
  intro U ib hb sb mac limit burst privateRoom next routed
  exact decoder.supported limit burst privateRoom next routes proposals routed

local notation3 (prettyPrint := false) "nativeCap" =>
  declarationCap (arena).n (arena).header.d (arena).header.blocks (arena).b (arena).h (arena).s

local notation3 (prettyPrint := false) "eligible(" q ")" =>
  plan.signedBroadcastAllowed p fit W position code sites edges ports table words good free count hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits

set_option maxHeartbeats 2600000 in
/-- At the selected frozen history the complete physical pin, raw cube and
owned report exteriors give exactly the route and proposals of its actual
signed core directory. The candidate retains its own observed scanner inverse. -/
noncomputable def signedAdmittedRouting
    {room : ∀ u, ((G₁).transferFrame u (args u).header (args u).dst).Fits clockWidth (base u)}
    (hdr : layout.header=JointHeader.PositiveFields.width profileBits cube.pred (BorderVNP.Cube.alphabet α (k+1))
      nativeCap (R+1) columns tallyWidth)
    (enc : Hist ↪ (Fin profileBits → Bool))
    (B₀ : (z : {ext // PositiveExterior G₁ args readerPin clockWidth ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G₁ pub reg args readerPin z.val u)
    (i : Fin pins → Bool) (q : Hist) (claim : claims) (admitted : plan.AdmitsSignedPackets cube α ξ count calibrated)
    (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ) :
    let U := fun z u => (B₀ z u).start
    let ib := fun u => (args u).ibase
    let hb := fun u => (args u).hbase
    let sb := fun u => (args u).starbase
    AdmittedPinnedFrames G₁ args readerPin layout fixed hw agreeWidth base room arena hdr U ib hb sb
          (fun _ _ => rfl) (cube.cubeID e) (core(q)).owners (rsrc(q)) i (enc q) claim (eligible(q)) template entries →
      (∀ c, ParsedPreCall G₁ args readerPin layout fixed hw agreeWidth base room hdr U ib hb sb (fun _ _ => rfl)
          (cube.cubeID e) i ⟨enc q,c,claim⟩ → LocalRow.declarationInRange c ∧ (eligible(q)) c) →
      (Σ c : Broadcast cube.pred (BorderVNP.Cube.alphabet α (k+1)) nativeCap,
        ParsedPreCall G₁ args readerPin layout fixed hw agreeWidth base room hdr U ib hb sb (fun _ _ => rfl)
          (cube.cubeID e) i ⟨enc q,c,claim⟩) ≃ Σ v : routes q, proposals i q v := by
  intro U ib hb sb candidates checked
  have honest := plan.signedBroadcastAllowed_honest p fit W position code sites edges ports table words good seeds free
    count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits admitted
  exact (candidates.preparations G₁ args readerPin layout fixed hw agreeWidth base room arena hdr U ib hb sb
    (fun _ _ => rfl) (cube.cubeID e) (core(q)).owners (rsrc(q)) i (enc q) claim (eligible(q)) template entries checked honest).trans
    (plan.signedPinnedReportProposals p fit W position code sites edges ports table words good seeds free count pos
      num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin)

/-- At this calibrated history the original decoder is the physical routed preparation
followed by reading the pinned selection and the received reports on all its teams. -/
theorem signedAdmittedRouting_eq_reindexed
    {room : ∀ u, ((G₁).transferFrame u (args u).header (args u).dst).Fits clockWidth (base u)}
    (hdr : layout.header=JointHeader.PositiveFields.width profileBits cube.pred (BorderVNP.Cube.alphabet α (k+1))
      nativeCap (R+1) columns tallyWidth)
    (enc : Hist ↪ (Fin profileBits → Bool))
    (B₀ : (z : {ext // PositiveExterior G₁ args readerPin clockWidth ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G₁ pub reg args readerPin z.val u)
    (i : Fin pins → Bool) (q : Hist) (claim : claims) (admitted : plan.AdmitsSignedPackets cube α ξ count calibrated)
    (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ) :
    let U := fun z u => (B₀ z u).start
    let ib := fun u => (args u).ibase
    let hb := fun u => (args u).hbase
    let sb := fun u => (args u).starbase
    ∀ (candidates : AdmittedPinnedFrames G₁ args readerPin layout fixed hw agreeWidth base room arena hdr U ib hb sb
          (fun _ _ => rfl) (cube.cubeID e) (core(q)).owners (rsrc(q)) i (enc q) claim (eligible(q)) template entries)
      (checked : ∀ c, ParsedPreCall G₁ args readerPin layout fixed hw agreeWidth base room hdr U ib hb sb
        (fun _ _ => rfl) (cube.cubeID e) i ⟨enc q,c,claim⟩ → LocalRow.declarationInRange c ∧ (eligible(q)) c),
      let honest := plan.signedBroadcastAllowed_honest p fit W position code sites edges ports table words good seeds free
        count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits admitted
      plan.signedAdmittedRouting (R:=R) (r:=r) (pins:=pins) (k:=k) (tallyWidth:=tallyWidth) (columns:=columns)
        p fit W position code sites edges ports table words good seeds free count pos num hp cube α ξ calibrated lit hd
        number parameters arenaBase profileBits frame origin pub reg args readerPin layout fixed hw agreeWidth base
        (room:=room) hdr enc B₀ i q claim admitted template entries candidates checked =
      (candidates.preparations G₁ args readerPin layout fixed hw agreeWidth base room arena hdr U ib hb sb
        (fun _ _ => rfl) (cube.cubeID e) (core(q)).owners (rsrc(q)) i (enc q) claim (eligible(q)) template entries
        checked honest).trans
        (plan.signedPinnedReportProposals p fit W position code sites edges ports table words good seeds free count
          pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin) := by
  intro U ib hb sb candidates checked honest
  dsimp only [signedAdmittedRouting,U,ib,hb,sb,honest]

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarFrozenRealization

/-! # Native realizations on the common length and the frozen reader table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open Diagonal.ExternalSew GridHosts
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 4500

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "n₁" => l+1
local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local notation "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local notation "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)
local notation3 (prettyPrint := false) "task₁" => b.frozenSignedTask cube (l+1) l (size₁) header (initial₁)
  (dir₁) cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories


local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

/-- The selected seed satisfies the actual physical packet bounds, with
the concrete field wiring, exterior volume, and common label rows. -/
theorem SignedCalendarAt.frozenSpliceBounds :
    (plan₁).SignedLabelRows grid.count ℓ₁ (cube.pred+1) scales.α ξ₁ ∧
    (fieldSewParams (tape₁) axes d₁).Valid ∧ 0 < BorderVNP.Cube.alphabet scales.α (l+1) := by
  constructor
  · rw [← grid.link_eq]
    exact (grid.packets Q (plan₁)).choose
  constructor
  · exact ⟨grid.block_pos,grid.block_le.trans_eq grid.link_eq,GridHosts.gridRoom _ Fintype.card_pos⟩
  · apply Nat.ceil_pos.mpr
    exact Real.rpow_pos_of_pos (by exact_mod_cast Nat.succ_pos l) _

/-- On the single fixed calendar deployment, supply the actual native run at
each residue index. All other inputs to the realization come from this same
length, original verifier, gate table, schedule and packet installation. -/
noncomputable def SignedCalendarAt.realizeFrozenSites
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F) :=
  let checks := cal.frozenPacketChecks grid qpos position chart reader chargeFit
  let bounds := cal.frozenSpliceBounds grid
  (plan₁).deployedRealizationOfRuns cube φ scales b ord chart reader geo₁ W₁ position sites₁ edges₁ ports₁
    layout₁ ((located₁).raw.reserve ceiling₁) task₁ values x₁ grid.count
    cal.length cal.tally rfl rfl rfl grid.depth_eq rfl cal.seed.choose_spec.choose_spec.2.2.2.2
    bounds.1 (geo₁).literalSize bounds.2.2 bounds.2.1 number₁ checks.1 checks.2.1 checks.2.2

end Diagonal

end BorderVNP
end Computability
end OAI

end
