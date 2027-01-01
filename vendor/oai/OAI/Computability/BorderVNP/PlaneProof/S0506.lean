module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0500
public import OAI.Computability.BorderVNP.PlaneProof.S0495
public import OAI.Computability.BorderVNP.PlaneProof.S0486
public import OAI.Computability.BorderVNP.PlaneProof.S0500B
public import OAI.Computability.BorderVNP.PlaneProof.S0439
public import OAI.Computability.BorderVNP.PlaneProof.S0401B
public import OAI.Computability.BorderVNP.PlaneProof.S0473B
public import OAI.Computability.BorderVNP.PlaneProof.S0495B
public import OAI.Computability.BorderVNP.PlaneProof.S0386
public import OAI.Computability.BorderVNP.PlaneProof.S0474
public import OAI.Computability.BorderVNP.PlaneProof.S0501

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalibratedSignedOutput

/-! # A single choice of public table ceiling and signed directory bounds -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Cover.AddressCircuit Epoch Packing DeckGrid PackedHistoryCircuit
open Packing.Inherited FrozenTape CellPacketGeometry CellPacketGeometry.History
open CellPacketGeometry.LiveWords CellSparse.Packet Shortening.PublicCapacity
open ExternalSew ExternalSew.RowTrace TeamContraction PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
local notation "axes" => Fintype.card (Cube D)

/-- Choose the size constant of the actual public geometry table before the
two stretch exponents or any later field data. At every sufficiently large
degree both the native interpretation window and the slot/word certificates
for the same real signed output are available together. -/
theorem EpochScales.exists_signed_output_calibration {a extra : ℕ} (scales : EpochScales S a extra) (g E controlsCap : ℕ) :
    ∃ A : ℕ, ∀ {deg Q a₀ b₀ j : ℕ} (b : JointSchedule scales (E+1) deg Q a₀ b₀ j), 5*(E+2) ≤ deg →
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let tiles := GridHosts.tileCount axes d
      let T := epochs scales.τ n
      let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
      let copies := TeamScales.width n scales.α
      let R := b.physical.teamsPred n
      NativeGeometryWindow (8*(11920000+1500000+16008100*A+controlsCap)) (4*(E+2)) n r
        (b.physical.word n) (R+1) tiles ((fan S)^T*tiles)
        (routingRows (boundaryShape S (d+1) T) cells ((fan S)^T*tiles) ((R+1)*tiles)) ∧
      ∀ {teams time pins link inner : ℕ} {Edge : Type} (G : Wiring teams r time pins link inner n Edge)
        (order : Fin tiles ≃ (Fin axes → Deck (d+2)))
        (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (dir : Directory.Layout) (number : e.Entry → ℕ),
        let physical := {dir with sites := tiles, entries := (fan S)^T*tiles}
        SignedPacketInputBounds S (d+1) T cells ((R+1)*tiles) (60*logWidth r n) (b.physical.word n)
          (logWidth r n) E A g (Boundary.seedFormat G order position copies) physical rfl number := by
  obtain ⟨A,selected⟩ := scales.exists_frozen_packet_bounds g E
  refine ⟨A,?_⟩
  intro deg Q a₀ b₀ j b power
  let U := 8*(11920000+1500000+16008100*A+controlsCap)
  have measured := b.eventually_native_geometry_window U (4*(E+2)) (by omega)
  filter_upwards [measured,selected b] with n window inputs
  exact ⟨window,inputs⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallySignedHeaderRoom

/-! # Addresses of all original signed header reads in the physical startup arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots
open DiagonalTallyRAM DiagonalTallyAllocation DiagonalResidueRAM

variable {reserve axes groups cap width w : ℕ} (l : Layout) (A : StartupArena)
variable (p : PositiveFields reserve axes groups cap l.cube.teams l.dim width)

/-- The subtotal array begins after the positive bit, padded profile and the
actual upper-triangle spelling of the declaration. -/
def rawAddress (A : StartupArena) (reserve axes groups cap : ℕ) : ℕ :=
  A.broadcastBase+1+reserve+Cube.DeclarationBits.length axes groups cap

local notation "raw" => rawAddress A reserve axes groups cap

/-- The last subtotal bit is strictly before the first private pin position.
The sparse signed program may therefore replay the same bits through every
choice of pins and every later cell preparation. -/
theorem rawAddress_room (exactWidth : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width) :
    A.frame+112 ≤ raw ∧ raw+l.cube.teams*l.dim*width=A.ibase ∧ A.ibase ≤ A.next := by
  refine ⟨?_,?_,?_⟩
  · unfold rawAddress StartupArena.broadcastBase StartupArena.dense; omega
  · rw [StartupArena.ibase,exactWidth]
    unfold rawAddress PositiveFields.width; omega
  · unfold StartupArena.next StartupArena.hbase; omega

/-- The chosen fixed address and physical word ceiling suffice for every numerical
room condition of the genuine parsed-claim suffix, for all legal operand counts. -/
theorem finishSeedRoom {u v k : ℕ}
    (exactWidth : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width)
    (placement : A.next ≤ l.cube.header.header) (endFit : l.endAddress w u v k<2^w) :
    A.frame+101<l.after.start ∧ A.frame+45 ≤ raw ∧ raw+l.cube.teams*l.dim*width ≤ l.after.start ∧
    l.after.localBase+l.dim+l.cube.teams*l.dim+l.dim+l.dim+1+l.dim*w<2^w ∧
    l.dim<2^w ∧ l.after.localBase<2^w ∧ raw<2^w := by
  obtain ⟨low,last,pins⟩ := rawAddress_room l A exactWidth
  have high := (l.reader_bounds A 0 A.frame 0 0 placement).2.2.2.2.2.2.2.2.2.2.2.2
  have lower : l.after.start ≤ l.after.localBase := by
    have fresh : l.after.start ≤ l.after.fresh := by rw [l.after.footprint]; omega
    exact fresh.trans (Nat.le_add_right ..)
  unfold Layout.endAddress Layout.entry gateBase Layout.valuation Layout.tallyBits at endFit
  omega

/-- All header-seed reads are on the low side of every later public workspace. -/
theorem seedRead_before_pins {x : ℕ}
    (exactWidth : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width)
    (read : headerSeedRead A.frame raw (l.cube.teams*l.dim*width) x) : x<A.ibase := by
  obtain ⟨low,last,_⟩ := rawAddress_room l A exactWidth
  exact headerSeedRead_below read (by omega) last.le

/-- The private pin choice affects only the row and column banks after the
subtotal bit interval, including the saved pin position for every physical lane. -/
theorem HeaderSeed.afterPins {pub : Arg → Word w} {team : ℕ} {m : Memory w} {pins : Pins.Layout}
    (chosen : ℕ → Bool) (seed : HeaderSeed l p pub raw team m)
    (frame : (pub 0).val=A.frame) (ibase : pins.ibase=A.ibase) (hbase : pins.hbase=A.hbase)
    (exactWidth : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width) :
    HeaderSeed l p pub raw team (Pins.preparedMemory pins chosen m pins.count) := by
  apply seed.transfer
  intro x read
  have before := seedRead_before_pins l A exactWidth (frame ▸ read)
  apply Pins.preparedMemory_other
  · intro i _; rw [ibase]; omega
  · intro i _ _; rw [hbase]; unfold StartupArena.hbase; omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFixedSignedWitness

/-! # The signed query network before the actual later literals and field advice -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Packing Packing.DeckGrid Cover TeamScales TeamContraction ProcessorSlots
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar MvPolynomial
open RoutingISA RoutingISA.Evaluator CellEntries PackedHistoryCircuit.Normalized
open FieldProcessor (Scale freeWidth)
open scoped BigOperators Classical

/-- A single named verifier reads all later literal data of this native site
table on its original registered interior and exterior wiring. -/
def PrewiredSignedQuery {pc : ℕ} (D k size R r w ec a pins link axes depth : ℕ)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 8)
    (fit : fitsWith physical 64 32 r w a R link (k+1) ec)
    (order : Fin (Fintype.card (Fin axes → Deck (depth+2))) ≃ (Fin axes → Deck (depth+2))) : Prop :=
    ∃ witness : WiredWitness
      (tapeTemplate (R := R) (r := r) (link := link) (k := k) (regs := 64) (w := w) (e := ec) (width := w+1)
        (a := setupWidth (w+1) (k+1)+(prefixCapacity r 32 64 w (k+1)+1+a)) physical fit pins)
      (Fin.last k) D axes depth order (0 : ParseTable.State (Fin (k+1) × Bool) size),
    ∀ (position : (Fin axes → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
      (L Gadget : Type) [CommRing L] (values : Gadget → L)
      (data : SiteData R r 64 32 w a) (team : Fin (R+1)) (pin : Fin pins → Bool)
      (ext : Exterior R r link → Bool),
      let installed := wiringWith physical P data pins link (k+1) ec fit
      (∑ z : witness.Hidden position, (witness.seedGrid position).value
        (fun v wires x => interpret values (witness.seedTags position z v wires x))
        (fun t _ => publicBits installed team pin ext t)) =
      MvPolynomial.map (Int.castRingHom L) (∑ int : Wires.Edge r 64 w ec (w+1) → Bool,
        ∏ t, labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) size) (installed.word pin ext int team t))

set_option maxHeartbeats 1400000 in
/-- Polynomially many requested coefficient slots can be wired before
any literal or pin choice on this actual program. -/
theorem prewiredSignedQuery {pc : ℕ} (D k size R r w ec a pins link axes depth : ℕ)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 8)
    (fit : fitsWith physical 64 32 r w a R link (k+1) ec)
    (order : Fin (Fintype.card (Fin axes → Deck (depth+2))) ≃ (Fin axes → Deck (depth+2)))
    (hr : (k+1+size+2)^24 ≤ r) : PrewiredSignedQuery D k size R r w ec a pins link axes depth physical P fit order := by
  obtain ⟨witness⟩ := exists_tapeWitness (R := R) (r := r) (link := link) (k := k)
    (regs := 64) (w := w) (e := ec) (width := w+1) (D := D) (pins := pins)
    (a := setupWidth (w+1) (k+1)+(prefixCapacity r 32 64 w (k+1)+1+a)) physical fit order size hr
  refine ⟨witness,?_⟩
  intro position L Gadget _ values data team pin ext
  exact WiredWitness.tape_seed_value (D := D) (q := axes) (depth := depth) (R := R) (r := r)
    (pins := pins) (link := link) (k := k) (regs := 64) (w := w) (e := ec) (width := w+1)
    (a := setupWidth (w+1) (k+1)+(prefixCapacity r 32 64 w (k+1)+1+a))
    (order := order) (s := size) (Gadget := Gadget) (E := L)
    physical fit witness position values (data.enrichedFree physical P (k+1) ec link) team pin ext

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    (cube : FixedCube K) {S : SiteSchedule G} {extra E d Q A B j : ℕ}
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule scales (E+1) d Q A B j)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1400000 in
/-- Choose the named private verifier for the actual signed table, sorter and
selected team geometry before the field-specific reader packet, the machine's
literal contents, or either pin is known. All those later choices use its
original site names, routed fine assignments and degree-component query. -/
theorem LengthBudget.fixed_signed_query {cut k : ℕ} (bound : LengthBudget b cut (k+1))
    (axes depth pins : ℕ) (order : Fin (Fintype.card (Fin axes → Deck (depth+2))) ≃ (Fin axes → Deck (depth+2))) :
    let n := k+1
    let r := stretch b.ρ n
    let size := stretch b.σ n
    let R := b.physical.teamsPred n
    let w := b.physical.word n
    let ξ := (scales.τ:ℝ)/5
    let link := TeamScales.link ξ (R+1) n
    let ec := Wires.sortExponent (block ξ n)
    let eval := signedBody (cube.cubeID G)
    let P := (withStartup eval).program
    let physical := cube.signedSiteProgram G
    let a := freeWidth physical scales.α 32 64 r w n
    ∀ geo : Scale physical ((withStartup eval).slots+1) 64 32 scales.α ξ r n R w ec,
    PrewiredSignedQuery D k size R r w ec a pins link axes depth physical P geo.fits order := by
  intro n r size R w ξ link ec eval P physical a geo
  exact prewiredSignedQuery D k size R r w ec a pins link axes depth physical P geo.fits order bound.replication

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenPacketDirectories

/-! # Fixed descriptor and original-bundle addresses of the signed geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited Packing.BankPacket Packing.Word FrozenTape LiveWords SiteWords

variable {a C cap d t : ℕ} {R B U V E Orig : Type}
variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))

/-- The native descriptor range uses the static number of chunk labels.
Every possible geometry, field assignment and anchored row order has exactly
this many reference rows, including the real spare-cell reservations. -/
theorem directory_reference_count (args : E → ℕ) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (cells : Fin a → Fin C) (off box : Fin a → ℕ)
    (ptr : Orig → (template S L boxes sh lh priv rep).Fields) :
    ((directory S L boxes sh lh priv rep args x y cells off box).referenceRows ptr).length =
      (template S L boxes sh lh priv rep).chunkLabels.length := by
  let T := template S L boxes sh lh priv rep
  let labels := cellOf S L x y cells
  let words := fun i => scalarArgs (cap := cap) S L x y off box ((roster a S L).get i)
  let G := T.directory labels args words
  have h := (T.chunkLabels_eval labels args words ptr).trans ((G.regroup_owners (anchor S L x y) ptr).symm)
  simpa only [directory,G,T,labels,words,List.length_map] using (congrArg List.length h).symm

end CellPacketGeometry.History

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open CellPacketGeometry LiveWords RoutingISA.SignedTaskArena Packing.RoutingOutputs GeometryAdvice
open Retained

variable {E I Orig : Type} {slots cells : ℕ} (tpl : Template E I Orig slots (cells+1))
    (origin cables originals live bundleBits : ℕ)

/-- The fixed native directory of the two signed geometry sorts and both
appended bundle banks. The descriptor stream includes its spare receiver.
The 37 controls and the six-word bundle reader count the real receivers. -/
def frozenPacketDirectories : GeometryDirectories :=
  GeometryDirectories.published (packetBase origin cables cells originals live 37)
    tpl.publicDepth tpl.chunkDepth (cells+1) tpl.chunkLabels.length
    (controlsBase origin cables cells originals live) (Total tpl.publicDepth tpl.chunkDepth) bundleBits

local notation3 (prettyPrint := false) "dirs" => frozenPacketDirectories tpl origin cables originals live bundleBits
local notation "start" => packetBase origin cables cells originals live 37
local notation3 (prettyPrint := false) "ordinary" =>
  TerminalCells.signedGridOutputCount cables cells originals live 37 (Total tpl.publicDepth tpl.chunkDepth)

/-- All five bases are positions in the one fixed output of the signed
terminal. The two bundle arrays follow the ordinary emitter consecutively. -/
theorem frozenPacketDirectories_locations :
    (dirs).sorted=descriptorBank start tpl.publicDepth ∧ (dirs).padded=2^tpl.chunkDepth ∧
    (dirs).stops=cells+1+3*tpl.chunkLabels.length ∧ (dirs).bundlePayload=origin+ordinary ∧
    (dirs).bundleInverse=origin+ordinary+2^bundleBits := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩ <;>
    dsimp only [frozenPacketDirectories,GeometryDirectories.published,TerminalCells.signedGridOutputCount,
      controlsBase,bases,count] <;> omega

/-- The raw ordinal of each of the two sort markers has the exact rank-bank
address consumed by the native task. The rank of a spare-cell marker is not
used by any of the real receivers. -/
theorem frozenPacketDirectories_markers (c : Fin cells) :
    let room := tpl.sort_rooms.2.1
    (dirs).sorted+(dirs).padded+c.val = descriptorBank start tpl.publicDepth+2^tpl.chunkDepth+
      (Markers.start room c.castSucc).val ∧
    (dirs).sorted+(dirs).padded+((dirs).stops+c.val)=descriptorBank start tpl.publicDepth+2^tpl.chunkDepth+
      (Markers.stop room c.castSucc).val ∧ (dirs).stops+cells≤(dirs).padded := by
  intro room
  obtain ⟨first,last,fit⟩ := GeometryDirectories.published_markers start tpl.publicDepth
    (controlsBase origin cables cells originals live) (Total tpl.publicDepth tpl.chunkDepth) bundleBits c.castSucc room
  exact ⟨first,last,(Nat.add_le_add_left (Nat.le_succ _) _).trans fit⟩

/-- A readback of the physical inverse permutation gives the two bounds used
by the task builder for every real cell. The start and exclusive stop in each
read use the spare-inclusive order of the actual descriptor sort. -/
theorem frozenPacketDirectories_of_inverse (mem : ℕ → ℕ)
    (rank : ∀ i : Fin (2^tpl.chunkDepth),
      mem (descriptorBank start tpl.publicDepth+(2^tpl.chunkDepth+i.val)) < 2^tpl.chunkDepth) :
    (dirs).MarkerBounds cells mem := by
  have h := tpl.sort_rooms.2.1
  rw [CellPacketGeometry.Schema.coords_length] at h
  have span : cells ≤ (dirs).stops ∧ (dirs).stops+cells ≤ (dirs).padded := by
    change cells ≤ cells+1+3*tpl.chunkLabels.length ∧ cells+1+3*tpl.chunkLabels.length+cells ≤ 2^tpl.chunkDepth
    omega
  refine ⟨span,fun c hc => ?_⟩
  let cell : Fin cells := ⟨c,hc⟩
  obtain ⟨a,b,_⟩ := frozenPacketDirectories_markers tpl origin cables originals live bundleBits cell
  change mem ((dirs).sorted+(dirs).padded+cell.val) < (dirs).padded ∧ mem ((dirs).sorted+(dirs).padded+((dirs).stops+cell.val)) < (dirs).padded
  have read (i : Fin (2^tpl.chunkDepth)) :
      mem (descriptorBank start tpl.publicDepth+2^tpl.chunkDepth+i.val) < 2^tpl.chunkDepth :=
    (congrArg mem (Nat.add_assoc (descriptorBank start tpl.publicDepth) (2^tpl.chunkDepth) i.val)).le.trans_lt (rank i)
  rw [a,b]
  exact ⟨read _,read _⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeBootPinStart

/-! # The booted signed evaluator before authenticating its shared exterior

The header and each team's pin substitution are available immediately after
the physical copy. The records below can therefore be chosen on every
positive exterior before asking whether all teams reach their private calls.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit BorderVNP.Cube CellMacro.Generator JointHeader Routing
open scoped Classical

section Boot

variable {R r t d link inner n w : ℕ} {Edge : Type}
    (gen : Fragment IO) (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w)
    (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (u : Fin (R+1))

local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
local notation3 (prettyPrint := false) "ad" => args u
local notation3 (prettyPrint := false) "loc" => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "f" => G.transferFrame u (args u).header (args u).dst
local notation3 (prettyPrint := false) "F" => G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase

/-- Actual incoming RAM, header trace and complete pin-return dictionary of one team. -/
structure BootedPinStart where
  /-- Trace of the executed scalar and packet startup and the common-header copy. -/
  trace : List (TeamRAM.Event w)
  /-- Registers after the copy. -/
  out : Bank w
  /-- Memory after the copy. -/
  memory : Memory w
  /-- Execution begins at the actual tape and native initial registers. -/
  boot : Runs (pub u) mac bootHeader (reg u) (processorMemory F w) trace out memory
  /-- Copy registers identify the physical partner and source. -/
  stable : (f).Stable (readings out)
  /-- The first copied word selects evaluation. -/
  positive : (memory (f).dst).val ≠ 0
  /-- The physical mask selects the positive branch. -/
  tagged : modeTag (w := w) G args pin ext u ≠ 0
  /-- The native dispatch prefix's addresses fit the processor word. -/
  frameFit : (pub u 0).val+15 < 2^w
  /-- Pin choices and all native pin returns correspond in both directions. -/
  pins : (Fin (loc).guessWidth → Bool) ≃
    Pins.Return (pub u) (install gen n mac) (Function.update out 10 (memory (f).dst)) memory
  /-- Each pin's actual prepared memory, trace spelling and cost. -/
  outputs : PositivePinOutputs loc pins

variable {gen G pub reg args pin ext u}
variable (B : BootedPinStart gen G pub reg args pin ext u)

/-- The pre-call pin state on the original shared exterior. -/
noncomputable def BootedPinStart.start : PinStart gen n w :=
  ⟨pub u,mac,Function.update B.out 10 (B.memory (f).dst),B.memory,(loc).guessWidth,B.pins⟩

/-- Actual ticks spent at entry to the positive evaluation branch. -/
def BootedPinStart.used : ℕ := traceCost B.trace+2

variable {dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ)

/-- A missing complete pre-call preparation makes this team's native value zero at
every cutoff, including on corrupt exterior payloads. -/
theorem BootedPinStart.zero_of_empty (ticks burst clock : ℕ) (empty : ¬ Nonempty (B.start.Prefix id)) :
    positiveMaskedNativeValue G (signedBody id) mac pub reg args pin ticks burst clock ext u = 0 :=
  positiveMasked_zero_of_prefix_empty id gen G pub reg args pin ext u ticks burst clock B.start
    B.trace B.out B.memory B.boot B.stable B.positive rfl rfl rfl rfl empty

/-- On a jointly reachable exterior the same startup determines the bounded
value of the physically certified team. -/
theorem BootedPinStart.team_value (limit burst : ℕ) (small : B.used ≤ limit)
    (cap : TeamScales.width n (1/2) ≤ burst)
    (C : PositiveContinuation id gen n (pub u) mac B.start.bank B.memory B.pins B.used limit) :
    let team := C.team burst cap B.frameFit
    positiveMaskedNativeValue G (signedBody id) mac pub reg args pin limit burst (n^25) ext u =
      boundedValue (signedBody id) team.pub (install gen n team.routines) team.bank team.memory
        (team.limit-team.used) team.burst (n^25) :=
  positiveMasked_at_boot id gen G pub reg args pin ext u limit burst cap B.trace B.out B.memory
    B.boot B.stable B.positive B.tagged small B.frameFit B.pins C

variable (gen G pub reg args pin ext u)

/-- Construct the actual pre-call state from the executed packet boot. Reads
the mode bit from its copied word and preserves the same returned registers,
memory, and authentic pin guesses for subsequent history decoding. -/
theorem bootedPinStart_of_header {packet : ReferencePacket w d} {offset : ℕ} (tail : List Bool)
    (ready : (ad).Fitted G u packet (pub u) offset) (loops : LoopFits w loc)
    (tag : modeTag (w := w) G args pin ext u ≠ 0) (trace : List (TeamRAM.Event w))
    (out : Bank w) (mem : Memory w)
    (run : Runs (pub u) mac bootHeader (reg u) (processorMemory F w) trace out mem)
    (paid : traceCost trace ≤ jointBudget (ad).advice.count w+(f).readTicks)
    (header : BootHeaderState F f (ad).advice packet (pub u) (true::tail) out mem) :
    ∃ B : BootedPinStart gen G pub reg args pin ext u,
      B.used ≤ jointBudget (ad).advice.count w+(f).readTicks+2 ∧
      B.trace=trace ∧ B.out=out ∧ B.memory=mem := by
  have front := ready.physical.frame
  have endAddr := ready.physical.out
  change (pub u 0).val+31 ≤ (args u).dst at front
  change (args u).dst+(args u).header < 2^w at endAddr
  have regFit : readings (pub u) 0+24 < 2^w := by change (pub u 0).val+24 < 2^w; omega
  have one : 1 < 2^w := by change (pub u 0).val+24 < 2^w at regFit; omega
  have bit := header.header ⟨0,by simp⟩
  change mem ((f).dst+0) = DiagonalResidueRAM.word w 1 at bit
  have positive : (mem (f).dst).val ≠ 0 := by
    rw [Nat.add_zero] at bit
    rw [bit]
    change 1 % 2^w ≠ 0
    rw [Nat.mod_eq_of_lt one]
    decide
  obtain ⟨stride,count,width,_⟩ := ready.pinRoom
  obtain ⟨pins,outputs⟩ := preparePins_exact loc (pub u) (install gen n mac) mem (Function.update out 10 (mem (f).dst))
    header.frame.pins regFit (show 0 < (loc).teams by change 0 < R+1; omega) stride count width loops
  exact ⟨⟨trace,out,mem,run,header.registers,positive,tag,by change (pub u 0).val+24 < 2^w at regFit; omega,
    pins,outputs⟩,Nat.add_le_add_right paid 2,rfl,rfl,rfl⟩

end Boot

section Installed

variable {dim box lanes selectors symbols R r w d link n ec a : ℕ}

/-- Run the actual startup for a shared positive header on the complete
physical exterior. The remaining link bits are unrestricted. Both the
pre-call pin state and the typed packet refer to this same native trace. -/
theorem bootedPinStart_of_common (physical : UniversalMachine.Program)
    (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)
    (data : SiteData R r 64 32 w a) (packet : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n ec) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (ext : Exterior R r link → Bool) (u : Fin (R+1))
    (tail : List Bool) (length : (true::tail).length=L.header)
    (common : ∀ b, (L.exteriorEquiv ext).broadcast b = headerBits (true::tail) length) :
    let P := (withStartup (signedBody id)).program
    let G := wiringWith physical P (data.withPacket packet) d link n ec fit
    let ad := args u
    let f := G.transferFrame u ad.header ad.dst
    let loc := G.pinLayout u ad.ibase ad.hbase ad.starbase
    let F := G.processorFields u pin ext ad.ibase ad.hbase ad.starbase
    let pub := data.publicWords
    ad.header=L.header → ad.Fitted G u (packet u) (pub u) (adviceOffsetWith physical r 32 64 w n) →
    LoopFits w loc → modeTag (w := w) G args pin ext u ≠ 0 →
    (pub u 0).val+112 ≤ ad.dst →
    (ad.advice.dst+(packet u).bits.length ≤ ad.dst ∨ ad.dst+ad.header ≤ ad.advice.dst) →
    ∃ B : BootedPinStart gen G pub data.registers args pin ext u,
      B.used ≤ jointBudget ad.advice.count w+f.readTicks+2 ∧
      BootHeaderState F f ad.advice (packet u) (pub u) (true::tail) B.out B.memory := by
  intro P G ad f loc F pub size ready loops tag frameBefore apart
  let mac := TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
  obtain ⟨es,z,mz,run,cost,_,post⟩ := packet_header_runCommonWith physical P data packet link n ec fit u pin
    L (true::tail) length ext common ad.ibase ad.hbase ad.starbase ad.dst (pub u) mac (data.registers u) ad.advice
    (size ▸ ready.operands) (size ▸ ready.physical) (size ▸ ready.gather) ready.extended ready.literalOffset
    ready.packet ready.reference frameBefore (size ▸ apart)
  rw [←size] at cost post
  obtain ⟨B,paid,_,hout,hmem⟩ := bootedPinStart_of_header gen G pub data.registers args pin ext u tail
    ready loops tag es z mz run cost post
  exact ⟨B,paid,hout ▸ hmem ▸ post⟩

end Installed

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end
