module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0457B
public import OAI.Computability.BorderVNP.PlaneProof.S0208
public import OAI.Computability.BorderVNP.PlaneProof.S0452
public import OAI.Computability.BorderVNP.PlaneProof.S0371
public import OAI.Computability.BorderVNP.PlaneProof.S0459B
public import OAI.Computability.BorderVNP.PlaneProof.S0335
public import OAI.Computability.BorderVNP.PlaneProof.S0458
public import OAI.Computability.BorderVNP.PlaneProof.S0454
public import OAI.Computability.BorderVNP.PlaneProof.S0123
public import OAI.Computability.BorderVNP.PlaneProof.S0460B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSeedLiteralRange

/-! # Physical source capacity of the actual private signed descriptions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing Packing.DeckGrid TeamScales Filter ExternalSew
open PackedHistoryCircuit.Normalized

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The complete private source matrix fits the shared original literal tails.
These bounds include the true header, padded factor body and report suffix.
Their threshold is uniform over all later private witness and chart choices. -/
theorem JointSchedule.eventually_seedLiteralRanges (b : JointSchedule s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let axes := Fintype.card (Cube D)
      let cap := seedBoxCapacity n r axes d (Fintype.card (Direction axes))
      let desc := seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget cap)
      let entries := (epochCopies S)^epochs s.τ n*GridHosts.tileCount axes d
      let tail := literal s.α n/2
      0 < tail ∧ cap ≤ n ∧ desc ≤ n ∧ desc ≤ tail ∧ entries*desc ≤ (b.physical.teamsPred n+1)*r*tail := by
  filter_upwards [b.eventually_geometricSeedStorage header,eventually_ge_atTop 1] with n storage hn
  intro r d axes cap desc entries tail
  have small : desc ≤ tail := storage.2.2.2.1
  have capBody : cap < BottomGridBank.bodyBudget cap := by
    unfold BottomGridBank.bodyBudget
    exact (show cap < 1+19*cap by omega).trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have capDesc : BottomGridBank.bodyBudget cap ≤ desc := by
    dsimp only [desc,seedDescriptionWidth]
    omega
  have αpos : 0 ≤ (s.α : ℝ) := by exact_mod_cast s.alpha_pos.le
  have lit : literal s.α n ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
      (show (1:ℝ)-(s.α:ℝ)/3 ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
  have bound := small.trans ((Nat.div_le_self _ _).trans lit)
  refine ⟨(Nat.zero_le _).trans_lt ((capBody.trans_le capDesc).trans_le small),
    (capBody.le.trans capDesc).trans bound,bound,small,?_⟩
  rw [(b.sizes hn).1]
  exact storage.2.2.2.2

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedPlacementWords

/-! # Seven-word directory placement and the complete selected cell stride -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA RoutingISA.CubeArena ExternalSew
open Packing.RoutingOutputs
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}

/-- The placement writer can scan the whole actual stride, including its final sentinel.
The receiving and live pointer bases are the physical positions in the gate program's
packet. The estimate is simultaneous in the later private row width and all cell ranks. -/
theorem JointSchedule.eventually_selected_placement_words (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let w := b.physical.word n
      let V := CoverScale.sites (Epoch.Cube D) (CoverScale.initialDepth (Epoch.Cube D) r n)
      let entries := (epochCopies S)^(epochs s.τ n)*V
      ∀ (desc next profile gates outputs field cables cells : ℕ),
        let dir := freeDirectory R r (literal s.α n) (b.physical.link n) V (blockWidth (r*n) V) entries desc
        let fresh := next+7*dir.candidates
        let origin := GeometryAdvice.Allocation.dest fresh profile gates outputs field
        let base := GeometryAdvice.Allocation.stop fresh profile gates outputs field w
        let tabs := bases origin cables cells entries
        desc ≤ n → base ≤ 2*r*n →
        cables*3+RoutingOutputs.count cables cells entries (dir.teams*V)+(cells+(entries+cells)+37) ≤ outputs →
        ∀ extent ≤ 3*(r*n)^2+1,
          Directory.ISA.wordBound (Directory.ISA.placementBound dir tabs.privatePairs tabs.livePairs extent) < 2^w := by
  filter_upwards [b.eventually_directory_cover,b.eventually_word_capacity (32*32^4) 8,
    eventually_ge_atTop 1] with n cover space hn
  intro r R w V entries desc next profile gates outputs field cables cells dir fresh origin base tabs descFit baseFit output extent cap
  let U := r*n
  let Z := U+1
  have hr : 0 < r := stretch_one ..
  have nz : n ≤ U := Nat.le_mul_of_pos_left _ hr
  have Upos : 0 < U := Nat.mul_pos hr hn
  have Vpos := hr.trans_le cover.1
  have candidates : dir.candidates ≤ 2*U := by
    simpa only [U,Nat.mul_assoc] using (candidates_le_geometry_stop dir next profile gates outputs field w).trans baseFit
  have αpos : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have lit : dir.literal ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
      (show (1:ℝ)-(s.α:ℝ)/3 ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
  let ξ := (s.τ:ℝ)/5
  have ξpos : 0 ≤ ξ := by dsimp only [ξ]; exact div_nonneg (by exact_mod_cast s.tau_pos.le) (by norm_num)
  have bound := exterior_links_le ξ dir.teams n
  have linkEq : dir.link = TeamScales.link ξ dir.teams n := by
    change b.physical.link n = TeamScales.link ξ (R+1) n
    rw [(b.sizes hn).2.1,← (b.sizes hn).1]
  have peers : (dir.teams-1)*dir.link ≤ n := by
    rw [linkEq]
    exact bound.trans (Nat.floor_le_of_le ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
      (show 1-ξ ≤ 1 by linarith)).trans_eq (Real.rpow_one _)))
  have block : dir.block ≤ U := (ceilDiv_le_iff_le_mul Vpos).mpr (Nat.le_mul_of_pos_left _ Vpos)
  have site : dir.sites ≤ U := cover.2.1
  have stride : dir.stride ≤ 3*U := by
    change 2*dir.literal+(dir.teams-1)*dir.link ≤ 3*U
    omega
  have whole : controlsBase origin cables cells entries (dir.teams*V)+37 ≤ base := by
    dsimp only [controlsBase,bases,RoutingOutputs.count] at output ⊢
    change _ ≤ origin+outputs+GeometryOutput.packetCount profile gates outputs field*w+GeometryOutput.packetCount profile gates outputs field
    omega
  have tableFit : tabs.privatePairs ≤ 2*U ∧ tabs.livePairs ≤ 2*U := by
    dsimp only [tabs,controlsBase,bases] at whole ⊢
    have top : base ≤ 2*U := by simpa only [U,Nat.mul_assoc] using baseFit
    omega
  have un : U ≤ Z^2 := by
    rw [pow_two]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have larger : U^2 ≤ Z^2 := Nat.pow_le_pow_left (Nat.le_succ U) _
  have one : 1 ≤ Z^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have descFit₀ : dir.description ≤ n := descFit
  change extent ≤ 3*U^2+1 at cap
  have p : Directory.ISA.placementBound dir tabs.privatePairs tabs.livePairs extent+1 ≤ 32*Z^2 := by
    dsimp only [Directory.ISA.placementBound]
    omega
  change 32*(Directory.ISA.placementBound dir tabs.privatePairs tabs.livePairs extent+1)^4 < 2^w
  calc
    _ ≤ 32*(32*Z^2)^4 := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left p 4)
    _ = (32*32^4)*Z^8 := by ring
    _ < _ := space.2.2.1

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedDescriptionFits

/-! # Length and representability of each opaque body at its signed descriptor pointer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited InheritedBank Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped BigOperators Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

open TeamScales
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0371 (n_header)

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

/-- Each original factor body fits the physical description section after
its published length header. That length is itself representable in the
header, even if the encoded original uses none of the reserved payload. -/
theorem seed_body_source_fits (factor : ℕ) (hr : 1≤r) (hf : 8≤factor) :
    let H := factor*logWidth r n
    let budget := bodyBudget (seedBoxCapacity n r q depth (Fintype.card (Direction q)))
    let description := seedDescriptionWidth n r q depth H budget
    let bytes := Packet.Source.boxBody (W.seedStored position code siteID edgeID portID channelID groupID c)
    description ≤ n → H+bytes.length ≤ description ∧ bytes.length < 2^H := by
  intro H budget description bytes small
  have body := W.seedBody_room position code siteID edgeID portID channelID groupID c
  have full : H+bytes.length ≤ description := (Nat.add_le_add_left body H).trans (Nat.le_add_right _ _)
  exact ⟨full,((Nat.le_add_left _ _).trans (full.trans small)).trans_lt (n_header hr hf)⟩

end Packing.DeckGrid.WiredWitness

namespace Diagonal

open Filter Cover Epoch Crossing Packing Inherited DeckGrid TeamScales Shortening.PublicCapacity
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The very seed description used in the reserved packet satisfies the
bound needed by the header decoder at every later field and layout. -/
theorem JointSchedule.eventually_signed_description_fit (b : JointSchedule s E deg Q A B j) (factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let axes := Fintype.card (Cube D)
      seedDescriptionWidth n r axes d (factor*logWidth r n)
        (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes)))) ≤ n := by
  filter_upwards [b.eventually_programSeedStorage factor,eventually_ge_atTop 1] with n store hn
  have alpha : 0 ≤ (s.α : ℝ) := by exact_mod_cast s.alpha_pos.le
  have fits : literal s.α n ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1≤(n:ℝ)) (by linarith : 1-(s.α:ℝ)/3≤1)).trans_eq (Real.rpow_one _))
  exact store.2.2.2.1.trans ((Nat.div_le_self _ _).trans fits)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometrySignedReceipt

/-! # The signed descriptor reads the original body received by the native processor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Transmission RoutingISA.Pins
open CellSparse Packet CellPacketGeometry.History Packing Packing.Inherited Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical CellPacketGeometry.History.Native

variable {pc reg k routines arity g R r w a d link n e : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ arity g)
variable (S : SiteData R r reg k w a) (dir : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (header cap : ℕ) (fs : Fin dir.entries → List Factor) (tally : Fin dir.entries → List Bool)
variable (fit : Fits P lib r w a R link n e) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
variable (wire : Routing.WireLayout (R+1) r link) (lp : ℕ → ℕ × ℕ) (team : ℕ → Fin (R+1))
variable (arena stride : ℕ) (H : Fin (R+1) → TeamHistory w) (ib hb sb : Fin (R+1) → ℕ)

local notation3 "strings" => fun j : Fin dir.entries => Source.siteWithTally (description := dir.description) header cap (fs j) (tally j)
local notation "start" => freeStart P lib r w n
local notation3 "wired" => wiring P lib (S.joint dir start pack boot geom bootBits geomBits strings) d link n e fit
local notation3 "PL" => fun u => Wiring.pinLayout (wired) u (ib u) (hb u) (sb u)

variable {D sites edges ports C levels ownerBits L : ℕ} {Port σ O : Type} [Fintype Port] [Fintype σ] {bits : Port → ℕ}
    (N : Network D Port bits) (cell : N.Site → Fin C) (state : N.Site → Site)
    (sid : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin edges) (portID : Port ↪ Fin ports)
    (F : Fields sites edges ports C levels ownerBits w σ) (x : σ → Bool)
    (physical : Represents N cell (fun v => (state v).size) sid edgeID portID F x)
    (codes : ∀ c, (F.cells c).val=c.val)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^w)
    (boxes : Fin sites → List (Source.Box O)) (entry : Fin dir.entries → Fin sites)
    (host : Fin dir.entries → N.Site) (hosts : ∀ i, entry i=sid (host i))
    (live : Fin L → Port) (frame origin gap digits : ℕ) (before placed : ℕ → ℕ)

local notation3 "l" => RoutingOutputs.privateLayout frame origin edges C dir.entries dir.description gap
local notation3 "pp" => Packing.Directory.ISA.placement placed (l).raw

include physical codes sizeFit hosts in
/-- The original pointer pin of the shared signed frame addresses the received
private literal at the correct host team. Network geometry supplies the owning
cell and the complete preceding bank width. -/
theorem joint_signedPointer_delivered
    (geo : RoutingOutputs.Image F (sid ∘ host) (portID ∘ live) x origin before)
    (image : (l).Image before dir.entries placed) (placedFit : (l).Fits w before)
    (delivery : ReturnedDelivery (wired) pin ext wire dir (pp) lp team arena stride H PL)
    (jointRoom : JointRoom dir start a boot geom) (teams : dir.teams=R+1)
    (tail : 0 < dir.literal/2) (short : dir.description ≤ dir.literal/2)
    (volume : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    (j : Fin dir.entries) (bodyRoom : (Source.boxBody (fs j)).length ≤ cap)
    (tallyRoom : header+cap+(tally j).length ≤ dir.description)
    (address : opaquePointer (fun c => arena+c*stride) (fun c => before ((l).supplied+c))
      ((l).owner before) gap dir.description j < 2^w) :
    Source.Delivered (description := dir.description) (readings (H (team (cell (host j)).val)).history.val.2.2)
      (ParseBatchSort.value fun b => (SignedFields.frame F boxes entry arena stride gap dir.description g digits).eval
        x (.inr j,b)) header (fs j) := by
  have facts := geo.placed N cell (fun v => (state v).size) sid edgeID portID F physical codes sizeFit host live origin before
  have owns : (l).owner before j.val = (cell (host j)).val := by
    simpa only [RoutingOutputs.privateLayout,PrivatePlacement.Layout.owner,Packing.Directory.ISA.placement,
      Nat.mul_comm j.val 2] using congrArg Prod.fst (facts.1 j)
  rw [SignedFields.pointer_opaque F N cell (fun v => (state v).size) sid edgeID portID physical codes sizeFit
    boxes entry host hosts live frame origin arena stride gap dir.description before g digits geo placedFit j address]
  have sent := joint_opaquePointer_delivered P lib S dir pack boot geom bootBits geomBits header cap fs tally fit pin ext wire
    lp team arena stride H ib hb sb (l) before placed image placedFit rfl rfl delivery jointRoom teams tail short volume
    j bodyRoom tallyRoom
  rw [owns] at sent
  exact sent

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedGeometryPacket

/-! # One extension for the signed geometry, routing directory and cube cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA CubeHeaderInstall Packing RoutingOutputs GeometryAdvice

variable {w : ℕ}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2200000 in
/-- Installing the directory in the supplied old words before building a signed
task gives the same 81-word array as the physical directory and cube overlays.
Every surviving old word is preserved at its original address. -/
theorem signed_routing_extension (task : SignedTaskArena.Layout) (old : Fin 81 → Word w) (D : Directory.Layout)
    (origin edges cells raw team subtotalWidth : ℕ) :
    task.extension raw team subtotalWidth (routingExtension old D origin edges cells) =
      task.cube.extension (routingExtension (task.extension raw team subtotalWidth old) D origin edges cells) := by
  have repack (v : Word w) : TeamTapeInputEmit.word w v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
  funext i
  fin_cases i <;> first | rfl | exact repack _

/-- The geometry packet's pinned input vector, including the routing words,
is exactly the signed extension read by native demand publication. -/
theorem signed_geometry_packet (task : SignedTaskArena.Layout) (old : Fin 81 → Word w) (D : Directory.Layout)
    (origin edges cells raw team subtotal fresh profile gates outputs width off ell : ℕ) :
    Allocation.fields
      (pinFields (task.extension raw team subtotal (routingExtension old D origin edges cells))
        (Allocation.stop fresh profile gates outputs width w) task.cube.header.d (task.cube.n+1)
        (task.cube.h*task.cube.b) task.cube.header.blocks profile
        (Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s))
      fresh profile gates outputs width off ell =
      signedProfileExtension task old D origin edges cells raw team subtotal fresh profile gates outputs width off ell := by
  rw [signed_routing_extension]
  rfl

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenOuterProjection

/-! # Projecting the real subdivision and return around all inner histogram words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape ProgramSchemas EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap w)
    (base : Format) (t : ℕ) (ht : t<T) (header : WorkWords.Ports (portSlots S start t 0))
    (fits : (before S start t 0).sites ≤ 2^w)
local notation3 "geo" j => Boundary.Pins S start (boundaryShape S start) w j
local notation3 "full" j => outerPins S start w base j

/-- The actual prepared and returned tape frame projects on all words whenever
the inner combining nodes project on all words. The original outer child geometry
and every selected root pin are passed to the same public placement procedure. -/
theorem tapeStep_project
    (nodes : Steps S.fanIn S.rounds (stagePins S start w base t) (Count S start t (fun _ => w)))
    (correct : StepsProject (fun _ z => .inl (.inl z)) nodes (R.machine t ht).step)
    (xg : LocalPins (fan S) (full t) (Machine.Guess S start (fun _ _ => w) t) → Bool) (r : Result (geo (t+1))) :
    (R.tapeStep base t ht (R.tapePre base t ht header fits) nodes).eval xg (Sum.map (fun z => .inl (.inl z)) id r) =
      (R.machine.steps t ht).eval (xg ∘ Sum.map (Prod.map id (fun z => .inl (.inl z))) id) r := by
  let before (z : Fin (fan S) × (geo t)) : Fin (fan S) × (full t) := (z.1,.inl (.inl z.2))
  let after (z : geo (t+1)) : full (t+1) := .inl (.inl z)
  exact correct.wrappedEpoch before after (R.tapePre base t ht header fits) (R.machine t ht).pre
    (R.tapePost base t ht) (R.machine t ht).post (R.tapePre_geometry base t ht header fits)
    (R.tapePost_geometry base t ht) xg r

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end
