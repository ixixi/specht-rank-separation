module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0535B
public import OAI.Computability.BorderVNP.PlaneProof.S0528B
public import OAI.Computability.BorderVNP.PlaneProof.S0501B
public import OAI.Computability.BorderVNP.PlaneProof.S0536
public import OAI.Computability.BorderVNP.PlaneProof.S0441
public import OAI.Computability.BorderVNP.PlaneProof.S0455
public import OAI.Computability.BorderVNP.PlaneProof.S0536B
public import OAI.Computability.BorderVNP.PlaneProof.S0497B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPrepAllBroadcasts

/-! # Elimination of every raw cube broadcast in the actual joint pre-call program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge) (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (S : SourceReports ar owners)
    (L : RawBroadcast ar → WireLayout (R+1) r link) (fixed : Block (R+1)) (header : RawBroadcast ar → List Bool)
    (pin : Fin d → Bool)

variable (pub : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Arg → Word w)
    (mac : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Bank w) (mem : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Memory w)


/-- The joint physical preparations at the particular bit string for this
candidate's cube rows, including every possible exterior with that prefix. -/
abbrev BroadcastPreparations (c : RawBroadcast ar) :=
  Σ x : HeaderExterior (L c) (header c), (u : Fin (R+1)) →
    Returns (prepareExpansion epochPlacement (scheduleGroups ar.n (selectorWidth ar.n ar.K ar.h))
      (signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s))) (pub c x u) (mac c x u) (reg c x u) (mem c x u)

local notation "Ret" => BroadcastPreparations ar id L header pub mac reg mem

/-- At fixed row pins, profile and subtotal claim, eliminate the entire raw
broadcast, exterior and native preparation. The only resulting indices are a
true pinned routed assignment and its own immutable, per-team source report
slots. Out-of-range, nonminimal and overloaded native candidates contribute no
histories. Every genuine routed assignment uses its unique truthful broadcast. -/
noncomputable def allBroadcastPreparedEquiv
    (allowed : RawBroadcast ar → Prop)
    (checked : ∀ c, Ret c → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners,
      allowed (routeBroadcast ar owners q).val)
    (frames : ∀ c : CheckedBroadcast ar, allowed c.val → PreparationFrame G (L c.val) ar (decodedBroadcast ar c.val)
      (header c.val) pin (pub c.val) (mac c.val) (reg c.val) (mem c.val))
    (builders : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).Builders fixed id owners)
    (source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a)) :
    (Σ c : RawBroadcast ar, Ret c) ≃ Σ q : {v : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners // S.pins v},
      S.actual q.val := by
  let Good := {c : CheckedBroadcast ar // allowed c.val}
  let check : (Σ c : RawBroadcast ar, Ret c) ≃ (Σ c : Good, Ret c.val.val) :=
    { toFun := fun z => ⟨⟨⟨z.1,(checked z.1 z.2).1⟩,(checked z.1 z.2).2⟩,z.2⟩
      invFun := fun z => ⟨z.1.val.val,z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let cuts (c : Good) := (frames c.val c.property).sourceEquiv fixed S
    (builders c.val c.property) (source c.val c.property)
  let collapse :
      (Σ c : Good, Σ v : {q : Declared ar owners (decodedBroadcast ar c.val.val) // S.pins q.val},
        S.actual v.val.val) ≃ Σ q : {v : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners // S.pins v}, S.actual q.val :=
    { toFun := fun z => ⟨⟨z.2.1.val.val,z.2.1.property⟩,z.2.2⟩
      invFun := fun z => ⟨⟨routeBroadcast ar owners z.1.val,honest z.1.val⟩,
        ⟨⟨z.1.val,(decoded_routeBroadcast ar owners z.1.val).symm⟩,z.1.property⟩,z.2⟩
      left_inv := by
        rintro ⟨⟨c,hc⟩,⟨⟨q,shape⟩,pins⟩,reports⟩
        obtain rfl := (declared_iff_routeBroadcast ar owners c q).mp shape
        rfl
      right_inv := fun _ => rfl }
  exact check.trans ((Equiv.sigmaCongrRight cuts).trans collapse)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReplaySignedBuilder

/-! # Using the physically returned cube and report builder on the same replay -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Physical.NativeAssignments Scatter

variable {R w : ℕ} {ar : CubeArena.Layout}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {raw : Symbols ar.header.d → List Bool}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {pub : Fin (R+1) → Arg → Word w}
    {mac : Fin (R+1) → TeamOpcode.Macros w 8} {bank : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}

/-- The routed return's selected host pins and all of its original ordered
report cells, prior to any choices of their private digits. -/
def DeliveredBuilder.matchesSource (B : DeliveredBuilder ar owners decl raw id pub mac bank mem) (S : SourceReports ar owners) : Prop :=
  (∀ q, B.pins q ↔ S.pins q.val) ∧ ∀ (q : Subtype B.pins) u, SameReportCells
    (B.localRows q u).cells (S.cells q.val.val u)

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))

/-- Transfer a signed installed constant/owner/report scan from its original
native delivered words to the replay indices of the public packet. The true
delivery, substituted pins and final hardware banks are supplied here for
every physically admissible array, including the zero-valued ones. -/
noncomputable def PreparationFrame.buildersOnReturned
    (installAt : ∀ raw : SharedWords ar decl, let z := F.replay fixed raw
      ∀ (H : Fin (R+1) → TeamHistory w)
        (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        f.table=F.tab → f.row=F.row → SharedWriters f F.rows (F.source z.1) →
        (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) →
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) → f.receivedRows F.rows F.group=raw.val →
        Nonempty (DeliveredBuilder ar owners decl (f.receivedRows F.rows F.group) id (fun u => (H u).pub)
          (fun u => (H u).macros) (fun u => (H u).history.val.2.1) (fun u => (H u).history.val.2.2))) :
    F.Builders fixed id owners := by
  intro raw
  apply Classical.choice
  obtain ⟨H,f,ft,fr,writer,actual,pinned,read⟩ := F.replayDelivery fixed raw
  let z := F.replay fixed raw
  obtain ⟨B⟩ := installAt raw H f ft fr writer actual pinned read
  have p : (fun u => (H u).pub)=pub z.1 := funext fun u => (actual u).1
  have op : (fun u => (H u).macros)=mac z.1 := funext fun u => (actual u).2.1
  have reg : (fun u => (H u).history.val.2.1)=fun u => (z.2 u).val.2.1 :=
    funext fun u => congrArg Prod.fst (actual u).2.2
  have word : (fun u => (H u).history.val.2.2)=fun u => (z.2 u).val.2.2 :=
    funext fun u => congrArg Prod.snd (actual u).2.2
  rw [read,p,op,reg,word] at B
  exact ⟨B⟩

/-- Choose the native builders and their agreement simultaneously. This
ensures the canonical host guard and source report inventory used in the
prefix equivalence are exactly those of the very same installed builder. -/
theorem PreparationFrame.sourceBuildersOnReturned (S : SourceReports ar owners)
    (installAt : ∀ raw : SharedWords ar decl, let z := F.replay fixed raw
      ∀ (H : Fin (R+1) → TeamHistory w)
        (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        f.table=F.tab → f.row=F.row → SharedWriters f F.rows (F.source z.1) →
        (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) →
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) → f.receivedRows F.rows F.group=raw.val →
        ∃ B : DeliveredBuilder ar owners decl (f.receivedRows F.rows F.group) id (fun u => (H u).pub)
          (fun u => (H u).macros) (fun u => (H u).history.val.2.1) (fun u => (H u).history.val.2.2), B.matchesSource S) :
    ∃ B : F.Builders fixed id owners, F.SourceAgreement fixed S B := by
  classical
  have which (raw : SharedWords ar decl) : ∃ B : DeliveredBuilder ar owners decl raw.val id
      (pub (F.replay fixed raw).1) (mac (F.replay fixed raw).1)
      (fun u => ((F.replay fixed raw).2 u).val.2.1) (fun u => ((F.replay fixed raw).2 u).val.2.2),
      B.matchesSource S := by
    obtain ⟨H,f,ft,fr,writer,actual,pinned,read⟩ := F.replayDelivery fixed raw
    let z := F.replay fixed raw
    have packet := installAt raw H f ft fr writer actual pinned read
    have p : (fun u => (H u).pub)=pub z.1 := funext fun u => (actual u).1
    have op : (fun u => (H u).macros)=mac z.1 := funext fun u => (actual u).2.1
    have reg : (fun u => (H u).history.val.2.1)=fun u => (z.2 u).val.2.1 :=
      funext fun u => congrArg Prod.fst (actual u).2.2
    have word : (fun u => (H u).history.val.2.2)=fun u => (z.2 u).val.2.2 :=
      funext fun u => congrArg Prod.snd (actual u).2.2
    rw [read,p,op,reg,word] at packet
    exact packet
  choose B actual using which
  exact ⟨B,fun raw => (actual raw).1,fun raw => (actual raw).2⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorSignedRouteInvalid

/-! # Rejection of a malformed received row family by the finite field evaluator

The header parser, minimum check and shared writer all refer to the advertised
declaration, before any assignment has been recovered. If the constant installers
and owned traversals subsequently return on every team, their chronological tapes
and physical row banks recover one assignment with those exact received words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open BorderVNP.Cube BorderVNP.Cube.Physical RoutingISA VPVNP.BurstRAM

/-- The actual parser and subsequent first-minimum return, together with the
locations, fitted arithmetic and decoded lengths of the advertised declaration. -/
structure DeclarationReturn {n d w : ℕ} (decl : LengthDeclaration n d) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) where
  /-- Physical locations and widths read by the declaration parser. -/
  layout : HeaderDecode.Layout
  /-- Registers immediately before decoding the copied public declaration. -/
  regs : Bank w
  /-- Shared memory after the static header was installed. -/
  input : Memory w
  /-- The decoder trace and its returned registers and shared RAM. -/
  decoded : Evaluator.Returns HeaderDecode.program pub mac regs input
  /-- The minimum check starts at the endpoint of this same decoder trace. -/
  minimum : Evaluator.Returns CubeLengths.minimum pub mac decoded.val.2.1 decoded.val.2.2
  fits : HeaderDecode.Fits layout w
  atFrame : HeaderDecode.AtFrame layout (readings pub) (readings input)
  primary : readings pub 0+63 < 2^w
  header : layout.header+12 < 2^w
  totalsRoom : layout.totals+layout.a ≤ 2^w
  separate : layout.dense+layout.entries ≤ layout.totals ∨ layout.totals+layout.a ≤ layout.dense
  sumRoom : layout.d*layout.d*layout.cap < 2^w
  radix : layout.d=d
  axes : layout.a=n+1
  bounds : CubeLengths.Fits w (readings pub) (readings decoded.val.2.2)
  claimed : (CubeLengths.layout (readings pub) (readings decoded.val.2.2)).claimed=layout.dense
  totals : (CubeLengths.layout (readings pub) (readings decoded.val.2.2)).totals=layout.totals
  coordinates : (CubeLengths.layout (readings pub) (readings decoded.val.2.2)).coordinates=layout.a
  chosen : (CubeLengths.layout (readings pub) (readings decoded.val.2.2)).chosen=decl.1.val
  stored : CubeLengths.StoredRows (readings decoded.val.2.2) layout.dense decl.2

end FiniteEvaluator

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter DiagonalTallyPacketEmit FiniteEvaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin sendStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}

/-- Source operands of the shared writer and field installer. Their addresses
and word bounds are independent of a subsequent all-team owned return. -/
structure SharedCubeSource (delivery : ReturnedDelivery G pin ext wire dir pp lp owner origin sendStride H pins)
    (g : SharedRows.Layout) (src : Fin (R+1) → ℕ → ℕ) (ar : CubeArena.Layout)
    (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    {F : Type*} [Fintype F] (table : TableEntry ar.n ar.b ar.h ar.K ar.s → F) where
  /-- Reference team whose common row metadata the writer uses. -/
  anchor : Fin (R+1)
  /-- Placement of the field table, recipes, literals and result operands. -/
  template : Frame
  /-- Number of records in the public transmission table. -/
  count : ℕ
  symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group
  banks : g.banks=ar.pairBase
  spacing : g.stride=ar.pairStride
  room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0)
  tab : ∀ u, delivery.table=ar.table (readings (H u).pub 0) count
  frame : ∀ u, g.frame=readings (H u).pub 0
  scanner : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
    (readings (H u).pub) (src u) decl.2
  wide : CubeDeck.minimumWidth F ar.n ar.b ar.h ar.K ar.s ≤ w
  deck : CubeConstants.arenaEnd ar.stop (CubeDeck.entry table)<2^w
  fields : ∀ u, CubeConstants.Fields (CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s)
    (readings (H u).pub 0) (CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s) (src u)

end TeamContraction

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter
open FiniteEvaluator RoutingISA RoutingISA.Transmission TeamContraction Routing
open VPVNP VPVNP.BurstRAM Diagonal.Layout
open scoped BigOperators Classical

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R header profile cells cables maxRows stride : ℕ)
variable (decl : LengthDeclaration L.dimension L.alphabet) (group : Fin L.alphabet → Fin (R+1))
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable {r t d link inner n : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin sendStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {delivery : ReturnedDelivery G pin ext wire dir pp lp owner origin sendStride H pins}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
local notation "ar" => planArena L R header profile cells cables maxRows stride
local notation "pub" => fun u : Fin (R+1) => TeamHistory.pub (H u)
local notation "regs" => fun u : Fin (R+1) => Prod.fst (Prod.snd (Subtype.val (TeamHistory.history (H u))))
local notation "ram" => fun u : Fin (R+1) => Prod.snd (Prod.snd (Subtype.val (TeamHistory.history (H u))))
local notation "seen" => ReturnedDelivery.receivedRows delivery g group

variable (writer : SharedWriters delivery g src) (source : SharedCubeSource delivery g src (planArena L R header profile cells cables maxRows stride) decl group table)
variable (check : DeclarationReturn decl (H source.anchor).pub (H source.anchor).macros)
variable (scheduled : group = declaredTeam (planArena L R header profile cells cables maxRows stride) decl L.label V.recv V.dataWidth R) (alternatives : 1 ≤ L.alternatives)

include writer source check scheduled alternatives in
/-- Every jointly returning field-deck installer and owned traversal recovers a
unique routed assignment on its actual split memory and chronological events. -/
theorem observed_of_route_returns {mc : Fin (R+1) → TeamOpcode.Macros w 8} (model : ∀ u, (H u).macros=mc u)
    (paths : ∀ u, Evaluator.Returns (CubeTriple.installGroups table) ((pub) u) (mc u) ((regs) u) ((ram) u)) :
    ∃! q, ObservedOwned ar decl group (CubeTriple.splitTeams ar table paths) (V.owners R) seen q := by
  have handoff := writer.splitHandoff ar decl group table source.template source.count paths model
    source.banks source.spacing source.room source.tab source.frame source.scanner source.wide source.deck source.fields
  have room := source.room source.anchor
  have blocks := Nat.pos_of_mul_pos_right room.payload
  have before := room.primary
  have space := LocalRow.space_of_arena ar w (readings (H source.anchor).pub 0) room.axes room.alphabet blocks
    (by omega) room.stopFit room.fixedFit room.positive
  exact (writer.recover_owned_family ar decl L.label V.recv V.dataWidth group (CubeTriple.splitTeams ar table paths)
    scheduled source.symbols handoff alternatives space.2.1.le space.2.2 check.layout check.decoded.property check.minimum.property
    check.fits check.atFrame check.primary check.header check.totalsRoom check.separate check.sumRoom check.radix check.axes
    check.bounds check.claimed check.totals check.coordinates check.chosen (check.claimed.symm ▸ check.stored)).1

include writer source check scheduled alternatives in
/-- Joint returns force membership of the literal delivered declaration and common
word lists in the range of the field network's received-word map. -/
theorem received_of_route_returns {mc : Fin (R+1) → TeamOpcode.Macros w 8} (model : ∀ u, (H u).macros=mc u)
    (paths : ∀ u, Evaluator.Returns (CubeTriple.installGroups table) ((pub) u) (mc u) ((regs) u) ((ram) u)) :
    (decl,seen) ∈ Set.range (V.receivedWords R) := by
  obtain ⟨q,obs,_⟩ := V.observed_of_route_returns R header profile cells cables maxRows stride decl group table
    writer source check scheduled alternatives model paths
  exact V.observed_received R header profile cells cables maxRows stride decl group seen _ obs

variable (length : ℕ) (codec : Cells.Codec) (prep : RoutingISA.Code)
variable (ticks : Fin (R+1) → ℕ) (burst clock : ℕ)
local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock length
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "assembled" => Code.seq (openCells table) (Code.seq prep privateReturns)

include writer source check scheduled alternatives in
/-- A physical route whose received pair is absent contributes zero to the
all-team product for every residual clock and private preparation program. -/
theorem malformed_route_zero (model : ∀ u, (H u).macros=mac) (invalid : (decl,seen) ∉ Set.range (V.receivedWords R)) :
    (∏ u, boundedWeight ((pub) u) lib ret fuel assembled ((regs) u) ((ram) u) (ticks u) burst clock)=0 := by
  apply V.invalid_received_zero R header profile cells cables maxRows stride decl group seen table length codec prep
    pub regs ram ticks burst clock _ invalid
  intro paths
  obtain ⟨q,obs,_⟩ := V.observed_of_route_returns R header profile cells cables maxRows stride decl group table
    writer source check scheduled alternatives model paths
  exact ⟨_,q,obs⟩

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalRoutedSourceReports

/-! # The pinned source report rows of each routed cube assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory

variable {D R bundles : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (ar : CubeArena.Layout) (N : Network D P bits) (cell : N.Site → Fin ar.cells)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (slot : LiveBit N cell ↪ Slot ar.n ar.header.d ar.header.blocks (ar.h*ar.b))
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin bundles → Fin ar.cells) (bodies : Fin bundles → ReportBundle)
    (supplied wires : ℕ → ℕ)

/-- Numeric owner of an original cell in the selected coordinate. The
report directory scans only its finite real cell range. -/
def routedOwnerWord (q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners) (c : ℕ) : ℕ :=
  if hc : c < ar.cells then (owners q.1 (label ⟨c,hc⟩ (chosen ar.b ar.s q.1))).val else 0

/-- The actual two-ended zero padding and the mathematical ordered cells
received by each team; all sampled report positions start at zero before
the native report choices are made. -/
noncomputable def routedSourceReports : SourceReports ar owners where
  pins := RoutedPins N cell owners slot
  layout _ := charts
  cells q u := sourceCells (charts u) home bodies u.val (routedOwnerWord ar owners label q)
    (fun c => ar.cellBank+c*ar.cellStride) supplied wires (fun _ _ _ => false)

/-- At every genuine cell the selection uses the declared coordinate of its
own labels and the owner of that coordinate on the actual routed selector. -/
theorem routedOwnerWord_at (q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners) (c : Fin ar.cells) :
    routedOwnerWord ar owners label q c.val=(owners q.1 (label c (chosen ar.b ar.s q.1))).val :=
  dite_eq_left c.isLt

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPreparedOwnedReportRows

/-! # Report rows on the private bank of the decoded owned dispatch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PreparedOwned

open TeamContraction TeamContraction.ProcessorSlots CellDispatch CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical

variable {R n w axes b h K s dim digits : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    {X Raw Hist : Type} {Route : Hist → Type}
    {Report : (i : Raw) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (prep : JointBeforeCells S ≃ PreparedFields Raw Hist (Fin ((R+1)*dim*digits) → Bool) Route Report)
    (cells : Hist → ℕ) (owner : (q : Hist) → Route q → Fin (cells q) → Fin (R+1))
    (base : PreparedFields Raw Hist (Fin ((R+1)*dim*digits) → Bool) Route Report → Fin (R+1) → ℕ)
    (table : ∀ (f : PreparedFields Raw Hist (Fin ((R+1)*dim*digits) → Bool) Route Report) u,
      let z := prep.symm f
      OwnerTable (S z.1 u).pub ((S z.1 u).postMemory (z.2 u)) ⟨u.val,base f u,cells f.2.1⟩
        (PositiveTeam.ownerWord (owner f.2.1 f.2.2.1)))
    (size : ∀ q, Fin (cells q) → ℕ)
    (width : ∀ (f : PreparedFields Raw Hist (Fin ((R+1)*dim*digits) → Bool) Route Report) (c : Fin (cells f.2.1)),
      let z := prep.symm f
      let u := owner f.2.1 f.2.2.1 c
      (((S z.1 u).generated (z.2 u)).cell c.val).privateWires=size f.2.1 c)

local notation "Fields" => PreparedFields Raw Hist (Fin ((R+1)*dim*digits) → Bool) Route Report
local notation3 (prettyPrint := false) "J₀" => join S prep cells owner base table
local notation3 (prettyPrint := false) "B₀" => bank S prep cells owner base table size width
local notation3 (prettyPrint := false) "J(" f ")" => observed S prep cells owner base table f

variable (i : Raw) (q : Hist) (v : Route q × ((c : Fin (cells q)) → Fin (size q c) → Bool))
    (layout : Fin (R+1) → ReportLayout) (ss : ∀ u,List (AssignedCell (layout u)))
    (order : Report i q v.1 ≃ NativeReports ss)

/-- Install a received source directory on the public join, using the actual
owner-dispatched sparse call at each report and subtotal proposal. -/
noncomputable def cellRows
    (observedRows : ∀ (rr : NativeReports ss) (cc : Fin ((R+1)*dim*digits) → Bool),
      let f : Fields := ⟨i,q,v.1,cc,order.symm rr⟩
      (J(f)).ReportImage (((J(f)).bankEquiv (Equiv.refl _) (size q) (width f)).symm v.2) ss rr) :
    PreparedCellRows (Bank := fun z => (c : Fin (cells z)) → Fin (size z c) → Bool) S J₀ prep B₀ i q v where
  layout := layout
  cells := ss
  order := order
  read rr cc := reportImage S prep cells owner base table size width ⟨i,q,v.1,cc,order.symm rr⟩ v.2 ss rr (observedRows rr cc)

end RoutingISA.Evaluator.PreparedOwned

end BorderVNP
end Computability
end OAI

end
