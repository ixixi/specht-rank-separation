module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0480
public import OAI.Computability.BorderVNP.PlaneProof.S0495
public import OAI.Computability.BorderVNP.PlaneProof.S0473
public import OAI.Computability.BorderVNP.PlaneProof.S0422B
public import OAI.Computability.BorderVNP.PlaneProof.S0495B
public import OAI.Computability.BorderVNP.PlaneProof.S0315
public import OAI.Computability.BorderVNP.PlaneProof.S0451B
public import OAI.Computability.BorderVNP.PlaneProof.S0427B
public import OAI.Computability.BorderVNP.PlaneProof.S0440B
public import OAI.Computability.BorderVNP.PlaneProof.S0486B
public import OAI.Computability.BorderVNP.PlaneProof.S0480B
public import OAI.Computability.BorderVNP.PlaneProof.S0428
public import OAI.Computability.BorderVNP.PlaneProof.S0467B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedReaderKeepFragments

/-! # Reader operands through the emitted fragments and stable cell buckets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ReaderKept

open VPVNP.BurstRAM TeamContraction.ProcessorSlots DiagonalTallyAllocation

/-- Both the live-fragment writer and the stable cell bucketer retain every physical word below their output arrays. -/
theorem afterFragments_word {w : ℕ} {before middle after : Memory w}
    (l : FragmentRows.Layout) (b : FragmentBucket.Layout) {tag : Fin b.rows → Fin b.cells}
    {p : Fin b.rows → Fin 3 → ℕ} {s t : Bank w}
    (first : readings middle=l.image (readings before))
    (second : FragmentBucket.Result b tag p (.ofWords s middle) (.ofWords t after))
    (floor x : ℕ) (low : x<floor)
    (reserved : floor ≤ l.control ∧ floor ≤ l.quads ∧ floor ≤ b.pairs ∧ floor ≤ b.triples ∧ floor ≤ b.cursors) :
    after x=before x := by
  apply Fin.ext
  change readings after x=readings before x
  have across : readings after x=readings middle x := second.other x (.inl (by omega)) (.inl (by omega)) (.inl (by omega))
  rw [across,first,FragmentRows.Layout.image,Function.update_of_ne (by omega : x≠l.control+29),
    Packing.BottomReports.Writer.write_outside _ _ _ _ (.inl (by omega))]

/-- The real fragment emitter updates only quadruples and control-directory slot 29.
The following stable bucketer writes only its three reserved arrays. -/
theorem afterFragments {w : ℕ} {A : StartupArena} {entries pins : ℕ} {boot pinMem before middle after : Memory w}
    (l : FragmentRows.Layout) (b : FragmentBucket.Layout) {tag : Fin b.rows → Fin b.cells}
    {p : Fin b.rows → Fin 3 → ℕ} {s t : Bank w}
    (first : readings middle=l.image (readings before))
    (second : FragmentBucket.Result b tag p (.ofWords s middle) (.ofWords t after))
    (old : ReaderKept A entries pins boot pinMem before)
    (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (reserved : A.next ≤ l.control ∧ A.next ≤ l.quads ∧ A.next ≤ b.pairs ∧ A.next ≤ b.triples ∧ A.next ≤ b.cursors) :
    ReaderKept A entries pins boot pinMem after := by
  apply old.advance
  intro x hx
  exact afterFragments_word l b first second A.next x (hx.below packet index) reserved

end RoutingISA.ReaderKept

namespace RoutingISA.SignedTaskArena

open TeamContraction.ProcessorSlots DiagonalTallyAllocation

/-- Scalar lower bounds of all later actual write regions, derived from the
single geometry placement above the physical pin arrays. The indirect geometry
controls and the sorted descriptor table have their own addressed placements. -/
theorem Layout.reader_bounds (a : Layout) (A : StartupArena) (team frame offsets control : ℕ)
    (placement : A.next ≤ a.cube.header.header) :
    let t := a.tasks team frame offsets control
    A.next ≤ a.cube.cellBank ∧ A.next ≤ a.cube.stop ∧ A.next ≤ a.fragments.quads ∧
    A.next ≤ a.fragments.pairs ∧ A.next ≤ a.fragments.triples ∧ A.next ≤ a.fragments.cursors ∧
    A.next ≤ a.fragments.external ∧ A.next ≤ a.fragments.counts ∧ A.next ≤ a.before.start ∧
    A.next ≤ a.before.merged ∧ A.next ≤ t.calls ∧ A.next ≤ t.tasks ∧ A.next ≤ a.after.start := by
  intro t
  have upper := a.cube.group_order
  have bounds := a.cube.writer_order
  have pc : a.cube.pairBase ≤ a.cube.cellBank := Nat.le_add_right ..
  have cc : a.cube.cellBank ≤ a.cube.stop := Nat.le_add_right ..
  have fg : a.cube.stop ≤ a.fragments.start := by
    change a.cube.stop ≤ CubeConstants.arenaEnd a.cube.stop a.id
    unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  have orderF : a.fragments.start ≤ a.fragments.quads ∧ a.fragments.quads ≤ a.fragments.pairs ∧
      a.fragments.pairs ≤ a.fragments.triples ∧ a.fragments.triples ≤ a.fragments.cursors ∧
      a.fragments.cursors ≤ a.fragments.external ∧ a.fragments.external ≤ a.fragments.counts :=
    ⟨le_rfl,Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..⟩
  have countEnd : a.fragments.counts ≤ a.before.start := by
    change a.fragments.counts ≤ a.fragments.counts+a.fragments.cells+1; omega
  have mb : a.before.start ≤ a.before.merged := by
    unfold BeforeTasks.merged BeforeTasks.counters BeforeTasks.supplement BeforeTasks.tailWidths; omega
  obtain ⟨calls,tasks,endAt,_⟩ := a.task_bounds team frame offsets control
  change a.before.merged ≤ t.calls at calls
  change a.before.merged ≤ t.tasks at tasks
  have ac : t.calls ≤ a.after.start := by
    change a.before.limit ≤ a.before.limit+3*a.cube.cells+7*a.cube.cells+
      a.p.scratchStride*a.cube.cells+a.p.burstStride*a.cube.cells
    omega
  omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSignedBundleGateCost

/-! # Total gate charge when the two resident bundle banks follow the signed packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open Crossing Packing Packing.BottomReports RoutingISA VPVNP.VerifierNetwork CellAddressCircuit

variable {Γ σ : Type} [Fintype Γ] [Fintype σ] {s m n d k w J o H E A ctl R : ℕ}
    (Fst : Frame Γ (Fin o × Fin w)) (src : Frame Γ σ)
    (banks : CellBanks.Layout) (F : Fields s m n banks.cells d k w σ)
    (old : Fin J → Fin s) (desc gap : ℕ) (shapes : Fin J → BundleSort.Shape)
    (ready : σ)

local notation "b" => BundleSort.markedDepth banks.cells J
local notation3 (prettyPrint := false) "head₀" => BundleSort.headerBanks banks F b old desc gap shapes (Frame.initial (fun _ : Unit => ready))

/-- Joint emitted gates and bits, including the second physical evaluation
of the staged field bus used by the header banks. No previous-output lookup
is charged to the clock a second time. -/
theorem appendBundle_charge (hpos : 1 ≤ H) (sizeW : w = H^(E+2))
    (rows : 1+count s m n banks.cells+J+n ≤ R)
    (widths : d ≤ w ∧ k ≤ w ∧ Nat.clog 2 R ≤ w)
    (prefixCost : Fst.size+o*w ≤ (8*(11920000+16008100*A+ctl))*R*H^(4*(E+2)))
    (sourceCost : src.size ≤ 433004*R*(w+1)^3) :
    (appendWords Fst ((head₀).subst src)).size+(o+(2^b+2^b))*w ≤
      (8*(11920000+1500000+16008100*A+ctl))*R*H^(4*(E+2)) := by
  let u := E+2
  have bank := BundleSort.headerBanks_bits banks F old desc gap shapes (Frame.initial (fun _ : Unit => ready)) rows
    ⟨widths.1,widths.2.1,le_rfl,widths.2.2⟩
  simp only [Frame.initial_size,Nat.zero_add] at bank
  change (head₀).size+(2^b+2^b)*w ≤ 1000032*R*(w+1)^3 at bank
  have wcub : (w+1)^3 ≤ 8*H^(4*u) := by
    have room : w+1 ≤ 2*H^u := by
      change w+1 ≤ 2*H^(E+2)
      rw [sizeW]
      have positive : 1 ≤ H^(E+2) := Nat.pow_pos hpos
      omega
    apply (Nat.pow_le_pow_left room 3).trans
    rw [mul_pow,←pow_mul]
    exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right hpos (by omega))
  have tail : src.size+(head₀).size+(2^b+2^b)*w ≤ 1500000*R*(w+1)^3 := by
    have slack : 433004*R*(w+1)^3+1000032*R*(w+1)^3 ≤ 1500000*R*(w+1)^3 := by
      rw [←Nat.add_mul,←Nat.add_mul]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    omega
  have tailCost := tail.trans (Nat.mul_le_mul_left (1500000*R) wcub)
  have sum := Nat.add_le_add prefixCost tailCost
  rw [appendWords_size,Frame.subst_size,Nat.add_mul]
  calc
    _ = (Fst.size+o*w)+(src.size+(head₀).size+(2^b+2^b)*w) := by omega
    _ ≤ _ := sum.trans_eq (by dsimp only [u]; ring)

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenSignedEmitter

/-! # The fixed public signed terminal packet for the selected cover and copy counts -/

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

/-- The complete signed terminal emitter before choosing private verifier
assignments, a chart, a history index or any return from the native RAM.
Original ports use their static row ordinals, the spare cell is the default
owner, and each original key points to its signed descriptor-address column. -/
noncomputable abbrev frozenPacketEmitter :
    Frame ((σ ⊕ Fin reserve) ⊕ (epochFmt).Output (Boundary.Pins S (d+1) (boundaryShape S (d+1)) w T) (sh).sites w w)
      (Fin (signedGridOutputCount ((sh).edges+4*(R+1)*tiles) cells J ((R+1)*tiles) control
        (Total (tpl₁).publicDepth (tpl₁).chunkDepth)) × Fin packetWidth) :=
  signedGridEmitter (X := σ) (reserve := reserve) (Move := allowedMoves (Cube D) S.budget)
    actual (show 0 < tiles from Fintype.card_pos) count hg short sh (factorEnum D) cellNumber cf epochFmt id
    vf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*g₁) (attachedName offs copies) FinalTies.routePresent
    extend ownerFits old₁ controls boxes₁ arena stride gap desc gadgets digits
    (fun i => oldWire (FinalTies.sewnPresent (fieldSewParams actual axes d) FinalTies.routePresent i))
    (fun _ => true) (.inr true) hs hf keyFits sitesFit (Nat.lt_trans (Nat.lt_succ_self cells) keysFit)
    sw (fun _ => le_rfl) (fun _ => Fin.last cells) (fun j => .inl (.inr j)) pad
    (Retained.packetBase dest ((sh).edges+4*(R+1)*tiles) cells J ((R+1)*tiles) control) hdr

local notation3 (prettyPrint := false) "first" => frozenPacketEmitter (reserve := reserve) S G order position σ actual count
  cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits sitesFit keysFit
  sw pad dest hdr
local notation3 (prettyPrint := false) "o₁" => signedGridOutputCount ((sh).edges+4*(R+1)*tiles) cells J ((R+1)*tiles)
  control (Total (tpl₁).publicDepth (tpl₁).chunkDepth)
local notation3 (prettyPrint := false) "pre" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (sh).edges) vf cf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "raw" => FieldExport.fields pre (fieldSewParams actual axes d) (attachedName offs copies)
local notation3 (prettyPrint := false) "route₀" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFmt
local notation3 (prettyPrint := false) "extent₀" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFmt true
local notation3 (prettyPrint := false) "primary" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₀ extent₀)
local notation3 (prettyPrint := false) "signedSource" => stagedSource raw primary
local notation3 (prettyPrint := false) "signedFields" => Fields.widenWidths (stagedFields raw) extend (Sum.inr false)

variable (bankLayout : CellBanks.Layout) (bundleBits : ℕ)
    (shapes : Fin ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d) → BottomReports.BundleSort.Shape)
local notation3 (prettyPrint := false) "banks" => ({ bankLayout with cells := cells } : CellBanks.Layout)
local notation3 (prettyPrint := false) "valid" => VPVNP.VerifierNetwork.Frame.initial (fun _ : Unit => Sum.inr true)
local notation3 (prettyPrint := false) "headers" => BottomReports.BundleSort.headerBanks banks signedFields bundleBits old₁
  desc gap shapes valid

/-- The complete geometry output consumed by the signed public preparation.
The existing cell packet keeps every address. The following two contiguous
banks give the native six-word bundle scanner its sorted payload and inverse
marker ranks. Their shape and their inputs are fixed before the public guess. -/
noncomputable abbrev frozenPacketWithBundles :
    Frame ((σ ⊕ Fin reserve) ⊕ (epochFmt).Output (Boundary.Pins S (d+1) (boundaryShape S (d+1)) w T) (sh).sites w w)
      (Fin (o₁+(2^bundleBits+2^bundleBits)) × Fin packetWidth) :=
  Retained.appendWords first ((headers).subst signedSource)

omit [Fintype Edge] in
/-- The native table can be compiled with the all-zero literal wiring before
its own emitted addresses are installed. Replacing the literal and the
interior wire map at this arity leaves the entire emitted frame equal. -/
theorem frozenPacketWithBundles_program
    (next : Wiring R r rTime rPins ell rInner n Wire) (program : next.program=actual.program) :
    frozenPacketWithBundles (reserve := reserve) S G order position σ next count cellNumber vf cf hg short
      extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits sitesFit keysFit sw
      pad dest hdr bankLayout bundleBits shapes =
    frozenPacketWithBundles (reserve := reserve) S G order position σ actual count cellNumber vf cf hg short
      extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits sitesFit keysFit sw
      pad dest hdr bankLayout bundleBits shapes := by
  cases actual
  cases next
  cases program
  rfl

omit [Fintype Edge] in
/-- Every complete native return retains the signed cell packet at its old
addresses and publishes the two actual stable header sort banks directly
after the packet's last word. Reading these arrays also applies when later
private cells reject. -/
theorem frozenPacketWithBundles_paths {Y : Type} [Fintype Y] {active guess time₂ hw : ℕ}
    (hist : Frame (σ ⊕ Y) ((epochFmt).Output (Boundary.Pins S (d+1) (boundaryShape S (d+1)) w T) (sh).sites w w ⊕ Unit))
    (ord : Y ≃ Fin active) (fit : active≤reserve) (x : σ → Bool) (word : Fin reserve → Bool)
    {code : Code} {pub : Arg → Word hw} {mac : TeamOpcode.Macros hw 8}
    {bank : RoutingISA.Bank hw} {mem : Memory hw} {ok : Prop} {resident : (Fin guess → Bool) → Memory hw → Prop}
    (paths : ProfilePaths code guess pub mac bank mem ok time₂ dest (emittedWords hist ord fit
      (frozenPacketWithBundles (reserve:=reserve) S G order position σ actual count cellNumber vf cf hg short extend
        dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits sitesFit keysFit sw pad dest hdr
        bankLayout bundleBits shapes) x word) resident) :
    ProfilePaths code guess pub mac bank mem ok time₂ dest (emittedWords hist ord fit first x word) resident ∧
      ∀ (run : Returns code pub mac bank mem) (i : Fin (2^bundleBits+2^bundleBits)),
        let out := Retained.branch hist ord fit x word
        let headerInput := BottomReports.BundleSort.source cells bundleBits (BottomReports.BundleSort.geometryHeaders
          signedFields old₁ desc (BottomReports.BundleSort.bankConfig banks gap valid) shapes)
        readings run.val.2.2 (Retained.packetBase dest ((sh).edges+4*(R+1)*tiles) cells J ((R+1)*tiles) control+
          Total (tpl₁).publicDepth (tpl₁).chunkDepth + i.val) =
            value (fun z => (CellPacketGeometry.geometry headerInput).eval ((signedSource).eval out) (.inl (i,z))) := by
  obtain ⟨ordinary,headersOut⟩ := ProfilePaths.split_headerBanks hist ord fit x word first signedSource banks signedFields
    old₁ desc gap shapes valid paths
  refine ⟨ordinary,fun run i => ?_⟩
  have addr : Retained.packetBase dest ((sh).edges+4*(R+1)*tiles) cells J ((R+1)*tiles) control+
      Total (tpl₁).publicDepth (tpl₁).chunkDepth = dest+o₁ := by
    dsimp only [signedGridOutputCount,Retained.packetBase,RoutingOutputs.controlsBase,RoutingOutputs.bases,RoutingOutputs.count]
    omega
  rw [addr]
  exact headersOut run i

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedBundleBankRoom

/-! # The two original-bundle banks following the selected signed cell packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open CellPacketGeometry Packing.RoutingOutputs GeometryAdvice TerminalCells

/-- The original-bundle payloads and their inverse ranks begin after every
word of the signed cell packet. The next arena can start at the real geometry
allocation's stop. This bounds all three sort regions at the same word
width used by the actual output instruction. -/
theorem signed_bundle_bank_room (fresh reserve gates cables cells originals live p d depth field w : ℕ) :
    let ordinary := signedGridOutputCount cables cells originals live 37 (Total p d)
    let outputs := ordinary+(2^depth+2^depth)
    let dest := Allocation.dest fresh reserve gates outputs field
    let ctrl := controlsBase dest cables cells originals live
    let start := packetBase dest cables cells originals live 37
    let payload := start+Total p d
    let inverse := payload+2^depth
    let next := Allocation.stop fresh reserve gates outputs field w
    next < 2^w →
      start=ctrl+37 ∧ payload=dest+ordinary ∧ inverse+2^depth=dest+outputs ∧
      ctrl+37 ≤ next ∧ payload+2^depth ≤ next ∧ inverse+2^depth ≤ next ∧
      start+2^p < 2^w ∧ 2^d ≤ 2^w ∧ start+Total p d < 2^w ∧ 2^depth ≤ 2^w := by
  intro ordinary outputs dest ctrl start payload inverse next fit
  have last : dest+outputs ≤ next := by
    change dest+outputs ≤ dest+outputs+_+_
    omega
  have packet : payload=dest+ordinary := by
    dsimp only [payload,start,ordinary,signedGridOutputCount,packetBase,controlsBase,bases,count]
    omega
  have endBanks : inverse+2^depth=dest+outputs := by dsimp only [inverse,outputs]; omega
  have positive : 0<(2:ℕ)^depth := by positivity
  have pubPositive : 0<(2:ℕ)^p := by positivity
  have descPositive : 0<(2:ℕ)^d := by positivity
  have ranks : inverse=payload+2^depth := rfl
  have total : start+((2^p+2^p)+(2^d+2^d))=payload := rfl
  have history : start=ctrl+37 := rfl
  omega

open RoutingISA.SignedTaskArena

/-- The real output offsets fill the open cell scanner's entire address
rectangle, including both original-bundle banks. Its only later allocation
bound is the task's own end, supplied by the selected signed task range. -/
theorem openRoom_of_appended_banks (t : Layout)
    (frame fresh reserve gates originals live p d depth field w chunks : ℕ) :
    let ordinary := signedGridOutputCount t.cube.cables t.cube.cells originals live 37 (Total p d)
    let outputs := ordinary+(2^depth+2^depth)
    let dest := Allocation.dest fresh reserve gates outputs field
    let ptr := bases dest t.cube.cables t.cube.cells originals
    let ctrl := controlsBase dest t.cube.cables t.cube.cells originals live
    let start := packetBase dest t.cube.cables t.cube.cells originals live 37
    let dirs := GeometryDirectories.published start p d (t.cube.cells+1) chunks ctrl (Total p d) depth
    let next := Allocation.stop fresh reserve gates outputs field w
    frame+112 ≤ fresh → t.cube.header.header = next → next<2^w →
      t.p.bundlePayload = dirs.bundlePayload → t.p.bundleInverse = dirs.bundleInverse →
      t.cube.cells+6*originals+t.cube.cells ≤ 2^depth → t.cube.cells ≤ t.p.report.cells →
      originals ≤ t.p.report.bundles → t.before.limit < 2^w →
      t.OpenRoom frame ptr.ends ctrl ptr.livePairs live originals (2^depth) w := by
  intro ordinary outputs dest ptr ctrl start dirs next low head stop first second markers cells bundles top
  have room := signed_bundle_bank_room fresh reserve gates t.cube.cables t.cube.cells originals live p d depth field w stop
  have after : fresh ≤ dest := by dsimp only [dest,Allocation.dest,Allocation.temp]; omega
  have address : ctrl+37 ≤ t.cube.header.header := head.symm ▸ room.2.2.2.1
  have host : t.cube.header.header ≤ t.cube.hostDirectory := by
    obtain ⟨_,_,_,_,_,_,_,_⟩ := t.cube.writer_order
    omega
  have crop : dest ≤ ptr.ends ∧ ptr.ends+2*t.cube.cables+t.cube.cells ≤ ctrl ∧
      dest ≤ ptr.livePairs ∧ ptr.livePairs+2*live+t.cube.cells ≤ ctrl := by
    dsimp only [ctrl,ptr,controlsBase,bases]
    omega
  have bank := t.open_table_order.1
  have lower := low.trans after
  have roomP : t.p.bundlePayload+2^depth ≤ t.cube.header.header := by
    rw [first,head]
    exact room.2.2.2.2.1
  have roomI : t.p.bundleInverse+2^depth ≤ t.cube.header.header := by
    rw [second,head]
    exact room.2.2.2.2.2.1
  exact ⟨by omega,by omega,by omega,by omega,by omega,address,roomP,roomI,markers,cells,bundles,top⟩

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end
