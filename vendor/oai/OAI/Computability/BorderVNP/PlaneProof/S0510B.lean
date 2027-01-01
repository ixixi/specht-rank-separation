module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0503B
public import OAI.Computability.BorderVNP.PlaneProof.S0502B
public import OAI.Computability.BorderVNP.PlaneProof.S0262
public import OAI.Computability.BorderVNP.PlaneProof.S0403
public import OAI.Computability.BorderVNP.PlaneProof.S0485
public import OAI.Computability.BorderVNP.PlaneProof.S0504B
public import OAI.Computability.BorderVNP.PlaneProof.S0325
public import OAI.Computability.BorderVNP.PlaneProof.S0396
public import OAI.Computability.BorderVNP.PlaneProof.S0480

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorReportPublishedWidths

/-! # Physical canonical widths after private placement and demand publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP.BurstRAM RoutingISA Crossing CellAddresses CellAddressCircuit CellAddressPhysical

variable {dim sites cables ports cells cellBits lenBits bits w frame origin next gap : ℕ}
variable {P σ : Type*} [Fintype P] [Fintype σ] {sizes : P → ℕ} (N : Network dim P sizes)
variable (cell : N.Site → Fin cells) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin cables) (portID : P ↪ Fin ports)
variable (F : Fields sites cables ports cells cellBits lenBits bits σ) {x : σ → Bool}
variable (D : Directory.Layout) (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
variable (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory w}
local notation "tables" => bases origin cables cells D.entries
local notation "plan" => privateLayout frame origin cables cells D.entries D.description gap

/-- Private placement and demand publication preserve the entire cable
geometry and canonical-width prefix, including every occupied and unused row. -/
theorem published_geometry {D : Directory.Layout} {frame origin cables cells next gap : ℕ}
    (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory w}
    (place : (privateLayout frame origin cables cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (a : ℕ) (start : origin ≤ a) (stop : a < (bases origin cables cells D.entries).counters) :
    readings (Directory.ISA.publish placed frame next (D.directory pp lp)) a=readings profile a := by
  have packed := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
  dsimp only [bases] at stop
  have old := place.outside a (fun j _ => by dsimp only [privateLayout,bases]; omega)
    (Or.inl (by dsimp only [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]; omega))
  exact (congrArg Fin.val (CableTriples.published_outside placed frame next (D.directory pp lp) a
    (by omega) (.inr (by omega)))).trans old

/-- Publishing the sparse demand directory preserves the native canonical
supplied widths. Each width is the original network's true sum of supplied
bits at this cell, also for a cell with no incoming data. -/
theorem Image.published_supplied
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings profile))
    (net : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fits : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (place : (plan).Image (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin) (c : Fin cells) :
    readings (Directory.ISA.publish placed frame next (D.directory pp lp))
      ((tables).ends+2*cables+c.val)=suppliedSize N cell c := by
  have orig := (image.placed N cell aux siteID edgeID portID F net codes fits original live origin (readings profile)).2.1 c
  let a := (tables).ends+2*cables+c.val
  have hi := c.isLt
  have addr : a=(tables).supplied+c.val := by dsimp only [a,bases]; rw [Nat.mul_comm cables 2]
  exact (published_geometry pp lp place low reserve a (by dsimp only [a,bases]; omega)
    (by dsimp only [a,bases]; omega)).trans (addr ▸ orig)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeSparseValues

/-! # The actual signed sparse cell driver reads the original geometric end assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited
open RoutingISA RoutingISA.SparseExterior RoutingISA.CompactMachine Cube.Physical CellSparse
open scoped Classical

variable {D R r literalWidth link V g m n entries desc w : ℕ}
variable (arena : SignedTaskArena.Layout) (N : Network D (FreeBlock R V) (fun _ => g))
variable (cell : N.Site → Fin arena.fragments.cells) (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
variable (head base : ℕ) (old : Memory w) (mem : ℕ → ℕ)
local notation "f" => FragmentRows.Layout.fromFrame head mem
variable (fits : (FragmentRows.Layout.fromFrame head mem).Fits w mem)
variable (cells : arena.fragments.cells=(FragmentRows.Layout.fromFrame head mem).cells)
variable (rows : CableRows N cell edgeID portID (FragmentRows.Layout.fromFrame head mem).host mem)
variable (hg : 0<g) (room : r*(2*literalWidth+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ)
variable (place : LivePlacement N cell edgeID portID lp)
local notation "supplied" => (fun c : ℕ => mem (FragmentRows.Layout.supplied f+c))
variable (counts : ∀ c, mem ((FragmentRows.Layout.fromFrame head mem).supplied+c.val)=suppliedSize N cell c)
variable (privateAfter : ∀ j : Fin entries, mem ((FragmentRows.Layout.fromFrame head mem).supplied+(pp j.val).1) ≤ (pp j.val).2)
variable (input : FreePort R r literalWidth → Bool) (ends : Bool → LiveBit N cell → Bool)
local notation "bank" => fillFree hg room input (fun _ => false)
local notation "data" => endData N cell edgeID portID bank ends
local notation "dir" => freeDirectory R r literalWidth link V g entries desc
local notation "published" => readings (Directory.ISA.publish old head base (Packing.Directory.Layout.directory dir pp lp))

include rows place counts privateAfter in
/-- The return of the physical serializer for a true global cell restores its precise
typed supply and report tail. This uses the compact seven-word directory that the
original-site and live data passes published, even when a supplied lane is unused. -/
theorem emitted_owned_values (c : Fin arena.fragments.cells) (dense : ℕ) (tail : List Bool)
    (original : readings old (head+8)=base) (apart : head+9 < base)
    (rowRoom : ((dir).directory pp lp).length < 2^w)
    (words : ∀ i : Fin ((dir).directory pp lp).length, ∀ x ∈ ((dir).directory pp lp)[i.val].words, x<2^w)
    (ptr : mem (head+8)=published (head+8)) (num : mem (head+9)=published (head+9))
    (kept : ∀ addr, base ≤ addr → addr < base+7*((dir).directory pp lp).length → mem addr=published addr)
    (order : Ordered (supplied c.val) 0 (spans ((f).stream mem) data c.val)) :
    (emittedOwned arena f mem fits cells c data dense (supplied c.val) tail).field.values =
      List.ofFn (Placement.endSupply N cell c edgeID portID bank ends) ++ tail := by
  have actual := FragmentRows.stream_from_published old head base dir pp lp mem original apart rowRoom words ptr num kept
  change expand (supplied c.val) tail 0 (spans ((f).stream mem) data c.val) = _
  rw [actual] at order ⊢
  exact expand_endSupply (desc:=desc) N cell edgeID portID rows hg room pp lp supplied place counts privateAfter input ends c tail order

include rows place counts privateAfter in
/-- The private machine on the true physically compressed burst has the signed
sum of the original cell's sparse terms on its complete end vector and report tail. -/
theorem emitted_owned_value (c : Fin arena.fragments.cells) (dense : ℕ) (tail : List Bool)
    (directory : CellSparse.Directory) (privateWires length : ℕ) (hw : 0 < w)
    (original : readings old (head+8)=base) (apart : head+9 < base)
    (rowRoom : ((dir).directory pp lp).length < 2^w)
    (words : ∀ i : Fin ((dir).directory pp lp).length, ∀ x ∈ ((dir).directory pp lp)[i.val].words, x<2^w)
    (ptr : mem (head+8)=published (head+8)) (num : mem (head+9)=published (head+9))
    (kept : ∀ addr, base ≤ addr → addr < base+7*((dir).directory pp lp).length → mem addr=published addr)
    (order : Ordered (supplied c.val) 0 (spans ((f).stream mem) data c.val)) (profile : directory.ProfileWidths) :
    let field := (emittedOwned arena f mem fits cells c data dense (supplied c.val) tail).field
    SparseExterior.clock w directory privateWires field ≤ length^25 →
      (∑ o ∈ choices SparseExterior.driver length (CompactFrame.pack w (Packet.input directory privateWires field.bytes)), o.2.value) =
        (⟨directory,privateWires,List.ofFn (Placement.endSupply N cell c edgeID portID bank ends) ++ tail⟩ : CellInput).weight := by
  intro field paid
  have trueData := emitted_owned_values (desc := desc) arena N cell edgeID portID head base old mem fits cells rows
    hg room pp lp place counts privateAfter input ends c dense tail original apart rowRoom words ptr num kept order
  have value := SparseExterior.cell_value directory privateWires field hw profile paid
  change field.values = _ at trueData
  rw [trueData] at value
  exact value

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFragmentNativeWords

/-! # Sparse exterior sources in a genuine recovered owned-group execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP BurstRAM Crossing TeamContraction RoutingISA RoutingISA.Transmission RoutingISA.Pins Routing
open Packing Packing.CellAddresses BorderVNP.Cube Cube.Physical Cube.Scatter Cube.NativeIntervals
open Cube.HostAddress Cube.HostScatter Cube.TeamRows Cube.Tally Scatter.Assignment
open Diagonal.Layout DiagonalTallyPacketEmit FiniteEvaluator

variable {R r t pins link inner n W V g entries desc D C m nP M : ℕ}
    {Edge : Type} {G : Wiring R r t pins link inner n Edge}
    {inputPin : Fin pins → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory W} {ib hb sb : Fin (R+1) → ℕ}
    {layout : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar W}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "dir" => freeDirectory R r (G.program.length+t) link V g entries desc

variable {f : ReturnedDelivery G inputPin ext wire
    (freeDirectory R r (G.program.length+t) link V g entries desc) pp lp owner origin stride H
    (fun u => G.pinLayout u (ib u) (hb u) (sb u))}
    (writer : SharedWriters f layout src) (symbols : SymbolFrame layout (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f layout src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows layout group) q)
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin nP)
    {il : NativeIntervals.Layout} (ord : N.CrossingEdge cell ≃ Fin M) {row : Fin M ↪o Fin il.count}
    (label : Fin C → Label (ar.n+1) ar.header.d)
    {before scan : Fin (R+1) → ℕ → ℕ} {hz : ar.header.d^(ar.n+1) = il.alphabet}

set_option quotPrecheck false in
local notation "axis" => chosen ar.b ar.s q.1
local notation "host" => hostLayout F.pub F.output

variable (tab : HostTables (blocks := ar.header.blocks) (b := ar.b) (h := ar.h) (K := ar.K) (s := ar.s)
    N cell edgeID portID il ord row label (chosen ar.b ar.s q.1) group Fin.valEmbedding F.pub F.output origin stride before scan hz)
    (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) u ≤ ar.header.blocks*(ar.h*ar.b))

set_option quotPrecheck false in
local notation "single" => fun x => lookup q.2 (.inl x)
set_option quotPrecheck false in
local notation "bitsAtEnd" => fun side j => readEnd single (demands q.2) side (packedSlotEmbedding N cell ord label ar.header.blocks (ar.h*ar.b) cap j)

include writer symbols handoff receipt tab in
/-- Every actual host destination contains the one recovered physical assignment's
endpoint bit or the program's true raw literal/substitution. The two ordered
fields need no input convention on their unused and padded lanes. -/
theorem native_source_words_at_inputs (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)
    (place : LivePlacement N cell edgeID portID lp) (input : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (PL u) (extendGuess input) (H u).initial)
    (assigned : ∀ z : FreePort R r (G.program.length+t),
      let c := cell (N.attach (freeLane hg room z).1)
      owner c.val=group (label c axis))
    (pointers : ∀ t, (host t).packets = ar.header.packetBase ∧ (host t).singles = ar.singleBank)
    (bank : origin = ar.cellBank) (step : stride = ar.cellStride) (cells : C ≤ ar.cells) :
    SourceWords N cell edgeID portID hg room lp origin stride (freeBits G input) bitsAtEnd
      (hostWords label axis group F.pub F.output) := by
  have packets : (fun t => (host t).packets) = fun _ => ar.header.packetBase := funext fun t => (pointers t).1
  have singles : (fun t => (host t).singles) = fun _ => ar.singleBank := funext fun t => (pointers t).2
  have banks : EndBanks axis group (fun t => (host t).packets) (fun t => (host t).singles)
      (fun t => readings (F.output t)) single (demands q.2) ar.K ar.s := by
    rw [packets,singles,←receipt.allocation]
    exact receipt.recovered.endBanks
  constructor
  · intro side e j
    exact host_crossing_word N cell edgeID portID il ord row label axis group Fin.valEmbedding F.pub F.output
      origin stride tab banks cap side e j
  · intro z a c
    let pos := laneAddress lp a
    let who := group (label c axis)
    let addr := origin+c.val*stride+pos.2
    have atCell : pos.1 = c.val := congrArg Prod.fst (place a.1)
    have atPos := placedOrdinal N cell edgeID portID place c ⟨a.1,rfl⟩ a.2
    change pos = _ at atPos
    have limit : pos.2 < suppliedSize N cell c := by rw [atPos]; exact Fin.isLt _
    have kept := host_prefix_free_lane N cell edgeID portID place (tab.cables who) origin stride
      (tab.bases who) tab.room (host who).count le_rfl a
    dsimp only at kept
    change (host who).prefix (readings (F.output who)) (host who).count
      (origin+pos.1*stride+pos.2) = readings (F.output who) (origin+pos.1*stride+pos.2) at kept
    rw [atCell] at kept
    have high : ar.publicBase ≤ origin := bank ▸ (ar.separated.2.2.2.1.trans (Nat.le_add_right ..))
    have below : addr < ar.stop := by
      change origin+c.val*stride+pos.2 < _
      rw [bank,step]
      exact FragmentRows.cell_address (c.isLt.trans_le cells) (step ▸ limit.trans_le (tab.room c))
    have old := writer.owned_delivery_word symbols handoff receipt who addr (by dsimp [addr]; omega) (.inl below)
    have field := received_free_word f hg room input subst z
    have posOwner : owner pos.1 = who := (congrArg owner atCell).trans (assigned z)
    dsimp only at field
    change (H (owner pos.1)).history.val.2.2 (origin+pos.1*stride+(lp (a.1.1.val*V+a.1.2.val)).2+a.2.val) =
      Fin.ofNat _ (freeBits G input z).toNat at field
    rw [posOwner,atCell,Nat.add_assoc] at field
    have word : (H who).history.val.2.2 addr = Fin.ofNat _ (freeBits G input z).toNat := field
    have lim : 1 < 2^W := Nat.one_lt_pow f.word.ne' (by decide)
    refine kept.trans ((congrArg Fin.val (old.trans word)).trans ?_)
    cases freeBits G input z <;> simp [Nat.mod_eq_of_lt lim]

include writer symbols handoff receipt tab in
/-- A global receiving schedule also supplies the lane-specific owner reads. -/
theorem native_source_words (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)
    (place : LivePlacement N cell edgeID portID lp) (input : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (PL u) (extendGuess input) (H u).initial)
    (assigned : ∀ c : Fin C, owner c.val = group (label c axis))
    (pointers : ∀ t, (host t).packets = ar.header.packetBase ∧ (host t).singles = ar.singleBank)
    (bank : origin = ar.cellBank) (step : stride = ar.cellStride) (cells : C ≤ ar.cells) :
    SourceWords N cell edgeID portID hg room lp origin stride (freeBits G input) bitsAtEnd
      (hostWords label axis group F.pub F.output) := by
  exact native_source_words_at_inputs writer symbols handoff receipt N cell edgeID portID ord label tab cap hg room place
    input subst (fun z => assigned (cell (N.attach (freeLane hg room z).1))) pointers bank step cells

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteProfilePublishedWriter

/-! # Slotted writer and chooser returned by the actual finite publication program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open PackedHistoryCircuit Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank GeometryAdvice DiagonalResidueRAM CubeHeaderInstall
open BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

variable {R r lit link inner n w nt ng : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (L : Routing.WireLayout (R+1) r link) (u : Fin (R+1))
variable (ext : Exterior R r link → Bool) (bank : Bank w)
variable (lib : Fin 8 → TeamSite.Macro Q Γ nt ng) (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2500000 in
/-- For every actual accepted field profile, execute the two publication passes
on its own native memory, yielding the complete writer input and the corresponding
physical chooser placement, on exactly the same private placement return. -/
theorem FrontReceipt.published_writer {D s p depth k b v : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin task.cube.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^b)
    (hk : k ≤ b) (widthFit : b ≤ w) (positive : 0<task.cube.cells)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ t,bits (live t)=dir.block)
    (other : Arg → Word w) (old : Fin 81 → Word w) (gapIndex : 8<v) (controls : Fin v → Fin (2^b))
    (raw subt o start clock profile gates off ell : ℕ) (hdr : List Bool) (len : hdr.length=L.header) :
    let a := task.cube
    let A := ProfileArena.arena G L ([] : List (Word w))
    let outputs := a.cables*3+(RoutingOutputs.count a.cables a.cells dir.entries (dir.teams*dir.sites)+
      ((a.cells+(dir.entries+a.cells))+(v+o)))
    let fresh := A.next+7*dir.candidates
    let origin := Allocation.dest fresh profile gates outputs b
    let extra := signedProfileExtension task old dir origin a.cables a.cells raw u.val subt fresh profile gates outputs b off ell
    let B := ProfileArena.operands G L ([] : List (Word w)) extra Fin.elim0 start u
    let params := core (withDemandBase (task.routeBank A.frame other) A.next) origin a.cables a.cells
    let pub := B.bank params
    let fields := G.processorFields u Fin.elim0 ext A.ibase A.hbase A.dense
    let mac := TeamSiteEvents.macros lib fuel
    let f := G.transferFrame u L.header A.broadcastBase
    let h := privateLayout A.frame origin a.cables a.cells dir.entries dir.description (controls ⟨8,gapIndex⟩).val
    let tables := bases origin a.cables a.cells dir.entries
    let sc := Sum.elim (fun j : SuppliedWord N cell => j.1) (id : Fin a.cells → Fin a.cells)
    let sw := Sum.elim (supplyWidth N cell) (fun _ : Fin a.cells => (controls ⟨8,gapIndex⟩).val)
    let si := reserveID (C:=a.cells) (suppliedID N cell edgeID portID)
    B.Fits w → A.next < 2^w → a.stop < 2^w → fresh ≤ a.header.header →
    controlsBase origin a.cables a.cells dir.entries (dir.teams*dir.sites)+8<2^w →
    dir.teams=R+1 → dir.processors=r → dir.literal=G.program.length+lit → dir.link=link →
    dir.DestinationBounds → 0<dir.fields → dir.processors≤dir.sites → dir.entries≤dir.teams*dir.sites →
    dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) →
    (∀ c, suppliedSize N cell c+(controls ⟨8,gapIndex⟩).val+dir.entries*dir.description ≤ a.cellStride) →
    ISA.wordBound (ISA.placementBound dir tables.privatePairs tables.livePairs a.cellStride)<2^w →
    a.cells ≤ 2^w → ∀ words : Fin outputs → ℕ, ∀ z : Returns profileFront pub mac bank (processorMemory fields w),
    FrontReceipt G u ext A.ibase A.hbase A.dense L.header A.broadcastBase pub bank lib ret fuel z A.copied extra
      hdr clock fresh origin words →
    Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings z.val.2.2) →
    readings z.val.2.2 (controlsBase origin a.cables a.cells dir.entries (dir.teams*dir.sites)+8)=(controls ⟨8,gapIndex⟩).val →
    ∃ (es fs : List (TeamRAM.Event w)) (mr fr : Bank w) (mid : Memory w),
      let pp := ISA.placement (readings mid) h.raw
      let lp := ISA.placement (readings mid) tables.livePairs
      let rows := dir.directory pp lp
      let out := ISA.publish mid A.frame A.next rows
      let lab := LabelIndex.layout A.frame (readings out)
      Runs pub mac PrivatePlacement.program z.val.2.1 z.val.2.2 es mr mid ∧
      h.Image (readings z.val.2.2) dir.entries (readings mid) ∧ h.Fits w (readings z.val.2.2) ∧
      Runs pub mac ISA.program mr mid fs fr out ∧
      Runs pub mac (.seq PrivatePlacement.program ISA.program) z.val.2.1 z.val.2.2 (es++fs) fr out ∧
      traceCost (es++fs) ≤ deliveryScanTicks dir.entries dir.teams dir.sites ∧
      (∀ e∈es++fs,e.choices=[] ∧ e.sign=.plus) ∧
      ProfileRouteInputs fields f pub (Pins.extendGuess (noPin G u A.ibase A.hbase A.dense)) out ∧
      LocalRow.BootPins pub f extra hdr out ∧
      (∃ writer : SlottedWriter a dir pp lp B.layout pub mid A.next (Sum.elim sc (cell ∘ original))
        (numbered si) (Sum.elim sw (fun _ => dir.description)), ∀ key,
        writer.placement.key key = key.elim Sum.inr (fun j => Sum.inl (Sum.inl (suppliedPort N cell (live j))))) ∧
      ∃ (count : lab.cells=a.cells) (ep : Endpoints lab (readings out))
        (edges : N.CrossingEdge cell ↪ Fin lab.cableCount) (del : Fin rows.length ≃ Fin lab.deliveryCount)
        (recv : Fin rows.length → Fin a.cells), (∀ i,(recv i).val=rows[i.val].cell) ∧
        RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables lab (readings out) ep)
          (finCongr count.symm) (edges.sumMap del.toEmbedding) := by
  intro a A outputs fresh origin extra B params pub fields mac f h tables sc sw si fitted nextFit cubeFit
    headerFloor control dt dp dl dlink bounds fieldsPos procs entries tail cellRoom wordRoom cells words z receipt img gap
  let prev := pinFields (task.extension raw u.val subt old) (Allocation.stop fresh profile gates outputs b w)
    a.header.d (a.n+1) (a.h*a.b) a.header.blocks profile (declarationCap a.n a.header.d a.header.blocks a.b a.h a.s)
  have geom : extra=Allocation.fields (controlsExtension (directoryFields prev dir) origin a.cables a.cells dir.entries
      (dir.teams*dir.sites)) fresh profile gates outputs b off ell := signedProfileExtension_geometry ..
  have fd : fresh ≤ origin := by dsimp only [origin,Allocation.dest,Allocation.temp]; omega
  have nf : A.next ≤ fresh := Nat.le_add_right ..
  have ht : dir.teams ≤ 2^w := by rw [dt]; exact (fitted B.layout.teams (by simp [PacketOperands.values])).le
  have hp : dir.processors ≤ 2^w := by rw [dp]; exact (fitted B.layout.processors (by simp [PacketOperands.values])).le
  have hl : dir.literal < 2^w := by rw [dl]; exact fitted B.layout.literal (by simp [PacketOperands.values])
  have small : ISA.placementBound dir tables.privatePairs tables.livePairs a.cellStride < 2^w := by
    let v := ISA.placementBound dir tables.privatePairs tables.livePairs a.cellStride
    change 32*(v+1)^4 < 2^w at wordRoom
    nlinarith only [wordRoom,Nat.zero_le (v^4),Nat.zero_le (v^3),Nat.zero_le (v^2)]
  have wide : tables.livePairs<2^w ∧ a.cellStride<2^w := by dsimp only [ISA.placementBound] at small; omega
  have hf : dir.fields ≤ 2^w := by
    have count := bounds.fields
    have two : 2 ≤ 2^w := by
      dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense] at nextFit
      omega
    omega
  obtain ⟨base,host,head,controlAt,_⟩ := receipt.routing_headers G L u ext bank lib ret fuel task dir other old raw subt
    start clock fresh origin profile gates outputs b off ell hdr words fitted nf nextFit cubeFit control z
  have primary : A.frame+92<2^w := by
    dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense] at nextFit
    omega
  have ready := img.privateFit N cell aux siteID edgeID portID F net ids wireFit original (live ∘ finProdFinEquiv.symm)
    A.frame origin dir.description (controls ⟨8,gapIndex⟩).val (readings z.val.2.2) primary (by rw [controlAt]; exact control)
    wide.1 (fun c => (cellRoom c).trans_lt wide.2)
  have receipt' := receipt
  rw [geom] at receipt'
  obtain ⟨es,fs,mr,fr,mid,first,placed,second,joined,paid,ordinary,source,boot⟩ :=
    FrontReceipt.publish_image G L u ext bank lib ret fuel o v gapIndex dir N cell aux siteID edgeID portID F x net ids wireFit
      original (live ∘ finProdFinEquiv.symm) controls (task.routeBank A.frame other) prev start profile gates off ell
      a.cellStride clock hdr len fitted ⟨dt,dp,dl,dlink⟩ bounds (dt ▸ Nat.zero_lt_succ R) fieldsPos procs entries
      (by omega) control cellRoom wordRoom words z receipt' img gap
  rw [←geom] at boot
  let W := receipt.slottedNetwork G L u ext bank lib ret fuel task dir N cell aux siteID edgeID portID F x net
    ids wireFit original live liveWidth other extra start clock fresh origin (controls ⟨8,gapIndex⟩).val hdr words fitted nf
    (nf.trans fd) nextFit cubeFit host headerFloor dt dp dl fieldsPos tail bounds cellRoom z img ready mid placed
  refine ⟨es,fs,mr,fr,mid,first,placed,ready,second,joined,paid,ordinary,source,boot,⟨W,fun key => by cases key <;> rfl⟩,?_⟩
  have labels := slotted_label_placement a dir N cell aux siteID edgeID portID F x net ids wireFit hk widthFit positive
    original live liveWidth pub A.next origin (controls ⟨8,gapIndex⟩).val z.val.2.2 mid W img
    (base ▸ placed) (base ▸ ready) (base ▸ head) fd (by dsimp only [controlsBase,bases] at control; omega)
    ht hp hf hl cells wide.2.le
  rw [←base]
  exact labels

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end
