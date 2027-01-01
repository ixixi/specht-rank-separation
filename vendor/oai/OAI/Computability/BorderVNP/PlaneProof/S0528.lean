module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0517
public import OAI.Computability.BorderVNP.PlaneProof.S0506
public import OAI.Computability.BorderVNP.PlaneProof.S0523
public import OAI.Computability.BorderVNP.PlaneProof.S0232
public import OAI.Computability.BorderVNP.PlaneProof.S0394
public import OAI.Computability.BorderVNP.PlaneProof.S0401B
public import OAI.Computability.BorderVNP.PlaneProof.S0362
public import OAI.Computability.BorderVNP.PlaneProof.S0277
public import OAI.Computability.BorderVNP.PlaneProof.S0475
public import OAI.Computability.BorderVNP.PlaneProof.S0423

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenCalendarWitness

/-! # The original verifier and terminal source selected before all live pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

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

/-- The chosen physical scale and original named query are fixed even before
the finite field chart is supplied. Its slot count already uses the true
coefficient-reader input length of this batch. -/
noncomputable def SignedCalendarAt.frozenWitness :
    WiredWitness (tape₁) (Fin.last l) D axes (d₁) (order₁)
      (0 : ParseTable.State (Fin (l+1) × Bool) (size₁)) :=
  (cal.length.fixed_signed_query cube b axes (d₁) (pins₁) (order₁) (geo₁)).choose

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local notation3 (prettyPrint := false) "blank₀" => (cal.blank chart reader chargeFit).choose

private theorem signed_link_length : b.physical.link (l+1) = ℓ₁ := by
  have sizes := b.sizes (Nat.succ_pos l)
  rw [sizes.1]
  exact sizes.2.1

/-- One header-only wire layout on the actual processor link serves all
original histories of this reader. -/
noncomputable def SignedCalendarAt.frozenLayout : Routing.WireLayout (R₁+1) (r₁) (ℓ₁) :=
  (signed_link_length (b:=b) (l:=l)) ▸ (blank₀)

/-- Transporting the header to the exact processor link preserves its
length and zero initial traffic. -/
theorem SignedCalendarAt.frozenLayout_fields :
    let L := cal.frozenLayout chart reader chargeFit
    let symbols := _root_.OAI.Computability.BorderVNP.Cube.alphabet scales.α (l+1)
    let traffic := (R₁+1)*TeamScales.exterior (ξ₁) (r₁) (l+1)
    let blocks := _root_.OAI.Computability.BorderVNP.Cube.Physical.blocksFor traffic (cube.h*cube.b) (symbols^(cube.pred+1))
    let cap := _root_.OAI.Computability.BorderVNP.Cube.Physical.declarationCap cube.pred symbols blocks cube.b cube.h cube.width
    let dim := pairedTableParameters (l+1) (size₁)+
      Fintype.card (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    L.header = JointHeader.PositiveFields.width (SeedPlan.profileReserve (r₁) (l+1)) cube.pred symbols cap
      (R₁+1) dim (b.physical.tally (l+1)) ∧ 0<L.header ∧ L.width=(fun _ _ => 0) := by
  have fields := (cal.blank chart reader chargeFit).choose_spec
  dsimp only
  have transport {R r x y : ℕ} (eqn : x=y) (L : Routing.WireLayout R r x) :
      (eqn ▸ L : Routing.WireLayout R r y).header=L.header ∧
      (eqn ▸ L : Routing.WireLayout R r y).width=L.width := by cases eqn; exact ⟨rfl,rfl⟩
  let kept := transport (signed_link_length (b:=b) (l:=l)) (blank₀)
  exact ⟨kept.1.trans fields.1,kept.1.symm ▸ fields.2.1,kept.2.trans fields.2.2.1⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSharedDeclarationCapacity

/-! # The same cube declaration capacity on every prepared positive team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP.BurstRAM GroupWeights RoutingISA RoutingISA.LocalRow
open scoped BigOperators
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0232 (loads_congr)

/-- Public group and total checks expressed on the common physical cells and
delivery rows. These amounts include the chosen cube coordinate, all incident
lists, delivered data, and the raw slot charge. -/
def declarationCapacity {n d : ℕ} {A Cell : Type*} [Fintype A]
    (R X blocks b K h : ℕ) (decl : LengthDeclaration n d)
    (label : Cell → Label (n+1) d) (recv : A → Cell) (size : A → ℕ) : Prop :=
  let weight := declarationWeight blocks b K h decl label recv size
  let budget : TeamBudget.Layout := ⟨R+1,X,0⟩
  (∀ j, TeamNative.loads R weight d j ≤ budget.teamLimit) ∧
    (∑ i ∈ Finset.range d, weight i) ≤ budget.totalLimit

/-- A native weight table representing the fixed public rows performs the two
checks on their actual, shared numerical values. Thus a successful preparation
on one team certifies the same bound at every equivalent row layout. -/
theorem declarationCapacity_iff {n blocks b K h X : ℕ} {l : GroupWeights.Layout} {t : TeamNative.Layout}
    {input : ℕ → ℕ} {decl : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {size : A → ℕ}
    (image : PhysicalImage l input blocks b K h decl label recv size) :
    capacities l t X input ↔ declarationCapacity t.r X blocks b K h decl label recv size := by
  let weight := declarationWeight blocks b K h decl label recv size
  have words (i : ℕ) (hi : i < l.groups) : l.weight input i = weight i :=
    (image.weight_eq ⟨i,hi⟩).trans (by simp only [weight,declarationWeight,dite_eq_left hi])
  have load := loads_congr t.r l.groups (l.weight input) weight words
  have total : (∑ i ∈ Finset.range l.groups, l.weight input i) = ∑ i ∈ Finset.range l.groups, weight i :=
    Finset.sum_congr rfl (fun i hi => words i (Finset.mem_range.mp hi))
  unfold capacities declarationCapacity
  rw [load,total]
  rfl

/-- At a fixed public geometry a header is eligible exactly when its
coordinate minimizes its announced row sums and those rows fit the shared
greedy schedule. Range is checked separately on the incoming bits. -/
def broadcastAllowed {n d cap : ℕ} {A Cell : Type*} [Fintype A]
    (R X blocks b K h : ℕ) (label : Cell → Label (n+1) d) (recv : A → Cell) (size : A → ℕ)
    (raw : Broadcast n d cap) : Prop :=
  let decl : LengthDeclaration n d := (Fin.ofNat (n+1) (readCode (n+1) raw.1),
    fun pair j => readCode (cap+1) (raw.2 pair j))
  LocalRow.declaredMinimum raw ∧ declarationCapacity R X blocks b K h decl label recv size

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenSignedLiteral

/-! # Joint installation of the public gate packet and original signed verifier literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally rw pinWidth) (physical : UniversalMachine.Program)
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
    (valuation entry totals : Fin (R+1) → ℕ) (old : Fin (R+1) → Fin 81 → Word rw)
    (L : Routing.WireLayout (R+1) r link)
    {reserve o field : ℕ} (t : Table (Fin reserve ⊕ Fin 0) o field)
    (boot : Stripe) (bootBits : Fin (R+1) → List Bool) (gap : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "boxCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "bodyCap" => BottomGridBank.bodyBudget boxCap
local notation "H₀" => headerFactor*logWidth r (k+1)
local notation "dB" => seedDescriptionWidth (k+1) r axes d H₀ bodyCap
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation3 (prettyPrint := false) "fresh" => StartupArena.next arena+gap
local notation3 (prettyPrint := false) "off" => StartupArena.literal arena/4
local notation3 (prettyPrint := false) "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve t.size o field*rw) r
local notation3 (prettyPrint := false) "st" => Allocation.stripe fresh reserve t.size o field off ell
local notation3 (prettyPrint := false) "ext" u => Allocation.fields (old u) fresh reserve t.size o field off ell
local notation3 (prettyPrint := false) "place" => fun u : Fin (R+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (ext u)
local notation3 (prettyPrint := false) "geometryBits" => fun _ : Fin (R+1) =>
  GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve t.size o field rw) t
    (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (arena).literal link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) dB
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles H₀
local notation3 (prettyPrint := false) "data" => reader.startupSitesWith physical P S place fit dir boot st bootBits
  geometryBits strings L.header

/-- One array of literal fields is fixed before the public pin and external wire
assignment. Its gate stripe contains the actual serialized fixed-address table.
The remaining field carries precisely the routed verifier's own private codes. -/
noncomputable def ChosenReader.frozenSignedData : SiteData R r 64 32 rw a := data

/-- A later choice of wire layout with the same broadcast length uses
exactly the same fixed public gate and private verifier literals. -/
theorem ChosenReader.frozenSignedData_header (L' : Routing.WireLayout (R+1) r link) (same : L.header=L'.header) :
    reader.frozenSignedData physical P S fit W pos sites edges ports copies bundles headerFactor valuation entry totals
      old L t boot bootBits gap =
    reader.frozenSignedData physical P S fit W pos sites edges ports copies bundles headerFactor valuation entry totals
      old L' t boot bootBits gap := by
  unfold ChosenReader.frozenSignedData
  rw [same]

/-- The private source used to install the descriptions, with its actual signed
parameter numbers, remains the verifier of the coefficient query after this
specific joint installation. This holds simultaneously for every pin, exterior,
team and scalar specialization, including zero entries. -/
theorem ChosenReader.frozenSignedData_query {F Gadget : Type} [CommRing F]
    (values : Gadget → F) (u : Fin (R+1)) (pin : Fin indexWidth → Bool)
    (wire : Exterior R r link → Bool) :
    let installed := wiringWith physical P data indexWidth link (k+1) ec fit
    (∑ z : W.Hidden pos, (W.seedGrid pos).value
      (fun v b g => interpret values (W.seedTags pos z v b g)) (fun i _ => publicBits installed u pin wire i)) =
    MvPolynomial.map (Int.castRingHom F) (∑ inside : Wires.Edge r 64 rw ec (rw+1) → Bool,
      ∏ i, labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s) (installed.word pin wire inside u i)) := by
  exact WiredWitness.tape_seed_value (D:=D) (q:=axes) (depth:=d) (R:=R) (r:=r) (pins:=indexWidth)
    (link:=link) (k:=k) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (a:=tail) (order:=gridOrder)
    (s:=s) (Gadget:=Gadget) (E:=F) physical fit W pos values ((data).enrichedFree physical P (k+1) ec link) u pin wire

local notation3 (prettyPrint := false) "wired" => wiringWith physical P data indexWidth link (k+1) ec fit
local notation3 (prettyPrint := false) "base" => S.withOperands (reader.siteOperandsWith physical P S place fit L.header)
local notation3 (prettyPrint := false) "packets" => fun u : Fin (R+1) => reader.packetAt (place u)
local notation3 (prettyPrint := false) "factors" => W.seedLiteralFactors pos (ParseTable.signedLiteralCode ord) sites edges ports copies bundles

/-- Every completed authenticated route on the installed literal delivers the
original verifier body and its own report-sidecar fields at the actual assigned
receiver, irrespective of later cell checks or scalar values. -/
theorem ChosenReader.frozenSignedData_received (pin : Fin indexWidth → Bool) (wire : Exterior R r link → Bool)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (origin stride : ℕ) (runs : Fin (R+1) → TeamHistory rw)
    (ib hb sb : Fin (R+1) → ℕ) (delivery : ReturnedDelivery wired pin wire L dir pp lp owner origin stride runs
      (fun u => Wiring.pinLayout wired u (ib u) (hb u) (sb u)))
    (room : JointRoom dir (freeStartWith physical r 32 64 rw (k+1)) a boot st)
    (tailPos : 0 < (dir).literal/2) (short : dB ≤ (dir).literal/2)
    (capacity : (bundles*tiles)*dB ≤ (R+1)*r*((dir).literal/2))
    (rep : (k+1+s+2)^24 ≤ r) (hf : 8 ≤ headerFactor) (small : boxCap ≤ k+1) (len : dB ≤ k+1)
    (j : Fin (bundles*tiles)) :
    let c := gridOrder (finProdFinEquiv.symm j).2
    let ps := W.seedPositions pos (ParseTable.signedLiteralCode ord) sites edges ports c
    let slot := origin+(pp j).1*stride+(pp j).2
    let mem := (runs (owner (pp j).1)).history.val.2.2
    (RoutingISA.CellPacket.Chunk.box slot H₀ (CellSparse.Packet.Source.boxBody (factors j))).Stored (fun a => (mem a).val) ∧
      DiagonalTallyBits.WordsAt mem (slot+H₀+bodyCap) (TallySidecar.words H₀ ps) ∧
      (TallySidecar.words H₀ ps).map TapeWord.value = TallySidecar.fields ps := by
  intro c ps slot mem
  have stateFit := seed_states_le (k+1) s r rep
  have hr : 1 ≤ r := (Nat.one_le_pow 24 _ (by omega)).trans rep
  have hg : Fintype.card (Fin (k+1) × Bool) + s + 1 ≤ r := by
    simpa only [ParseTable.State,Fintype.card_fin] using stateFit
  refine W.seedLiteralMatrix_decoded pos (ParseTable.signedLiteralCode ord) sites edges ports copies
    j mem slot hr hg hf small len (ParseTable.signedLiteralCode_bound ord) ?_
  intro bit
  have heard := joint_private_received_with physical P base dir packets boot st bootBits geometryBits strings fit
    pin wire L pp lp owner origin stride runs ib hb sb delivery room rfl tailPos short capacity j bit
  exact (congrArg Fin.val heard).trans (Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le
    (Nat.one_lt_pow delivery.word.ne' (by decide : 1 < 2))))

open CellPacketGeometry.History.Native CellSparse.Packet Packing.Inherited Packing.CellAddresses
open Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.BottomReports DiagonalTallyCellReports

variable {siteCap edgeCap portCap cellCount levels keyWidth liveCount gx : ℕ} {Port X O : Type}
    [Fintype Port] [Fintype X] {pw : Port → ℕ}
    (N : Network D Port pw) (cell : N.Site → Fin cellCount) (state : N.Site → Site)
    (sid : N.Site ↪ Fin siteCap) (edgeID : N.Edge ↪ Fin edgeCap) (portID : Port ↪ Fin portCap)
    (F : Fields siteCap edgeCap portCap cellCount levels keyWidth rw X) (x : X → Bool)
    (boxes : Fin siteCap → List (Source.Box O)) (idRow : Fin (bundles*GridHosts.tileCount axes d) → Fin siteCap)
    (host : Fin (bundles*GridHosts.tileCount axes d) → N.Site) (live : Fin liveCount → Port)
    (frame dest sourceBase stride reportGap digits : ℕ) (before placed : ℕ → ℕ)
local notation3 (prettyPrint := false) "pl" => RoutingOutputs.privateLayout frame dest edgeCap cellCount
  (bundles*tiles) dB reportGap
local notation3 (prettyPrint := false) "sourceWord" j => ParseBatchSort.value (fun bit =>
  (SignedFields.frame F boxes idRow sourceBase stride reportGap dB gx digits).eval x (.inr j,bit))

/-- The actual signed pointer operand reaches every original private bit of
this report bundle at its assigned team. Its body and sidecar are authenticated
before, and independently of, all reported use choices. -/
theorem ChosenReader.frozenSignedData_reportReceipt (pin : Fin indexWidth → Bool) (wire : Exterior R r link → Bool)
    (lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (runs : Fin (R+1) → TeamHistory rw) (ib hb sb : Fin (R+1) → ℕ)
    (represented : Represents N cell (fun v => (state v).size) sid edgeID portID F x)
    (codes : ∀ c, (F.cells c).val=c.val)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^rw)
    (hostRows : ∀ j, idRow j = sid (host j))
    (picture : RoutingOutputs.Image F (sid ∘ host) (portID ∘ live) x dest before)
    (placement : (pl).Image before (bundles*tiles) placed) (placeFit : (pl).Fits rw before)
    (delivery : ReturnedDelivery wired pin wire L dir (Directory.ISA.placement placed (pl).raw) lp owner sourceBase stride runs
      (fun u => Wiring.pinLayout wired u (ib u) (hb u) (sb u)))
    (room : JointRoom dir (freeStartWith physical r 32 64 rw (k+1)) a boot st)
    (tailPos : 0 < (dir).literal/2) (short : dB ≤ (dir).literal/2)
    (capacity : (bundles*tiles)*dB ≤ (R+1)*r*((dir).literal/2))
    (j : Fin (bundles*tiles))
    (address : CellPacketGeometry.History.opaquePointer (fun c => sourceBase+c*stride) (fun c => before ((pl).supplied+c))
      ((pl).owner before) reportGap dB j < 2^rw)
    (layout : ReportLayout) (headerWidth : layout.fieldWidth=H₀) (bodyWidth : layout.bodyCap=bodyCap)
    (b : ReportBundle) (siteSlot : b.header.siteSlot = sourceWord j)
    (body : b.factors = factors j)
    (sidecar : b.positions = W.seedPositions pos (ParseTable.signedLiteralCode ord) sites edges ports
      (gridOrder (finProdFinEquiv.symm j).2)) :
    b.delivered layout dB (readings (runs (owner (cell (host j)).val)).history.val.2.2) := by
  intro bit
  rw [siteSlot,body,sidecar,headerWidth,bodyWidth]
  exact chosen_descriptor_bits physical P base dir packets boot st bootBits geometryBits strings fit pin wire L lp
    owner sourceBase stride runs ib hb sb N cell state sid edgeID portID F x represented codes sizeFit boxes idRow
    host hostRows live frame dest reportGap digits before placed picture placement placeFit delivery room rfl
    tailPos short capacity j address bit

section PhysicalBoot

open RoutingISA.Evaluator JointHeader BorderVNP.Cube RoutingISA.CompactMachine

variable (task : Fin (R+1) → SignedTaskArena.Layout) (rawBase teamBase totalBase : Fin (R+1) → ℕ)
    (cubeD cubeN blocks box lanes symbols : ℕ)
local notation3 (prettyPrint := false) "signedOld" u => (task u).extension (rawBase u) (teamBase u) (totalBase u) (old u)
local notation3 (prettyPrint := false) "imageOld" => fun u : Fin (R+1) => CubeHeaderInstall.pinFields (signedOld u)
  (Allocation.stop fresh reserve (Table.size t) o field rw) cubeD (cubeN+1) (lanes*box) blocks reserve
  (Physical.declarationCap cubeN cubeD blocks box lanes symbols)
local notation3 (prettyPrint := false) "overlay₀" v => CubeHeaderInstall.jointFields v fresh reserve (Table.size t) o field
  off ell cubeD cubeN blocks box lanes symbols
local notation3 (prettyPrint := false) "signedExt" => fun u : Fin (R+1) => overlay₀ (signedOld u)
local notation3 (prettyPrint := false) "signedPlaces" => fun u : Fin (R+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (signedExt u)
local notation3 (prettyPrint := false) "signedData" => reader.frozenSignedData physical P S fit W pos sites edges ports copies
  bundles headerFactor valuation entry totals imageOld L t boot bootBits gap
local notation3 (prettyPrint := false) "adOff" => adviceOffsetWith physical r 32 64 rw (k+1)
local notation3 (prettyPrint := false) "first" => freeStartWith physical r 32 64 rw (k+1)

set_option maxHeartbeats 2100000 in
/-- The same installed private W literals, public gate table and signed-task
reader fields serve all the live pins. Every positive exterior on the actual
sewn tape has its native timed boot, full 81-word image and delivered source
fields, before any private preparation or route check. -/
theorem ChosenReader.frozenSignedBoot (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a boot st) (copyRoom : reader.packetBitCount ≤ r)
    (ceiling : (arena).next < 2^rw) (hw : 0<rw) :
    let T := signedData
    let sewn := SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical fit
      (T.enrichedFree physical P (k+1) ec link) indexWidth
    let packet := fun u : Fin (R+1) => reader.packetAt (signedPlaces u)
    let args := fun u => (arena).unitAddresses adOff (packet u)
    let frame := fun u => sewn.transferFrame u (args u).header (args u).dst
    (∀ u, (args u).Fitted sewn u (packet u) (T.publicWords u) adOff ∧
      packetUnitBudget (args u).advice.count rw (frame u) (sewn.pinLayout u (args u).ibase (args u).hbase (args u).starbase) ≤ T.limit.val) →
    ∀ pin : Fin indexWidth → Bool, ∃ B : (x : {z // PositiveExterior sewn args pin rw z}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver sewn T.publicWords T.registers args pin x.val u,
    ∀ x u, let ad := args u
      let F := sewn.processorFields u pin x.val ad.ibase ad.hbase ad.starbase
      let pub := T.publicWords u
      let hdr := observed L x.val fixed
      let m := (B x u).memory
      (B x u).used ≤ T.limit.val ∧ BootHeaderState F (frame u) ad.advice (packet u) pub hdr (B x u).out m ∧
        JointImage dir first a boot st (bootBits u) (geometryBits u) strings u.val F ∧
        LocalRow.BootPins pub (frame u) (signedExt u) hdr m ∧
        ∀ j : Fin 81, m ((pub 0).val+31+j.val) = (task u).extension (rawBase u) (teamBase u) (totalBase u)
          (overlay₀ (old u)) j := by
  intro T sewn packet args frame ready pin
  obtain ⟨B,ok⟩ := reader.booted_positive_sites physical P S fit valuation entry totals signedExt L dir
    boot st bootBits geometryBits strings SparseExterior.driver fixed pin regions copyRoom ceiling hw ready
  refine ⟨B,?_⟩
  intro x u ad F pub hdr mem
  obtain ⟨cost,loaded,fields⟩ := ok x u
  obtain ⟨cube,taskWords⟩ := reader.signedStartup_boot (task u) arena (valuation u) (entry u) (totals u)
    (rawBase u) (teamBase u) (totalBase u) (old u) fresh reserve (Table.size t) o field off ell cubeD cubeN blocks
    box lanes symbols loaded
  rw [(task u).cube_extension_signed (rawBase u) (teamBase u) (totalBase u) (old u)] at cube
  exact ⟨cost,loaded,fields,cube,taskWords⟩

end PhysicalBoot

end Diagonal

end BorderVNP
end Computability
end OAI

end
