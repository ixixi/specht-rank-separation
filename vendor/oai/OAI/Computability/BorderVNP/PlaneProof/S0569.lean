module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0563
public import OAI.Computability.BorderVNP.PlaneProof.S0555
public import OAI.Computability.BorderVNP.PlaneProof.S0547
public import OAI.Computability.BorderVNP.PlaneProof.S0547B
public import OAI.Computability.BorderVNP.PlaneProof.S0523
public import OAI.Computability.BorderVNP.PlaneProof.S0540B
public import OAI.Computability.BorderVNP.PlaneProof.S0563B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPinnedSignedReportSource

/-! # Physical selected-row source agreement on the actual pinned signed route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open CubeHeaderInstall CubeArena TeamContraction TeamContraction.JointHeader LocalRow Transmission
open VPVNP.BurstRAM
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R : ℕ} {P A : Type} [Fintype A] {bits : P → ℕ} (N : Network D P bits)
    (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells) (recv : A → Fin t.cube.cells) (size : A → ℕ)
    {D₀ : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pub : Arg → Word w} {base : ℕ}
    {slotted : Memory w} (f : BroadcastFrame) (old : Fin 81 → Word w)
    (fresh gates outputs width off ell : ℕ) {origin : ℕ} (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (G : List Bool) (claims : List (List Bool)) (pad X : ℕ)
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
local notation3 (prettyPrint := false) "mem" => Packing.Directory.ISA.publish slotted (pub 0).val base (D₀.directory pp lp)
local notation3 (prettyPrint := false) "frame" => (pub 0).val
local notation3 (prettyPrint := false) "dir" => LabelIndex.layout frame (readings mem)
local notation "table" => bases origin t.cube.cables t.cube.cells D₀.entries
local notation "ctl" => controlsBase origin t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)
variable (room : PinnedRawInput (ar := t.cube) (D := D₀) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
    f old fresh gates outputs width off ell
      (controlsBase origin t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)) G claims pad raw R X)
local notation3 (prettyPrint := false) "number" => finCongr room.cells.symm
local notation3 (prettyPrint := false) "labels" =>
  meanPackedLabel N cell recv size ((List.finRange (dir).cells).map (number).symm) t.cube.n t.cube.header.d
    ((Nat.succ_pos 1).trans_le room.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s labels recv size


variable {cb lb polyWord o ns np : ℕ} {σ : Type} [Fintype P] [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : σ → Bool}
    (original : Fin D₀.entries → N.Site) (live : Fin (D₀.teams*D₀.sites) → P)
    (team : Fin (R+1)) (host : Fin D₀.entries → Fin t.cube.cells)
    (header : Fin D₀.entries → BundleHeader) (body factors : Fin D₀.entries → List CellSparse.Factor)
    (src : Fin D₀.entries → ℕ → Bool) {bankBits gap : ℕ} {profile : Memory w}
local notation "aux" => (fun v => Site.size (state v))
local notation "key" => (fun v => Fin.val (cell v))
local notation "report" => reportLayout t.before t.after frame ctl t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation "bd" => t.bundleLayout frame ctl D₀.entries
local notation "rows" => t.controlRows team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
local notation3 (prettyPrint := false) "payload" b => fun j => physicalBundle (header j) (body j) (factors j) (b j)

set_option maxHeartbeats 1500000 in
/-- For the same routed selector and original signed profile, the report
scanner's directory is the source list ordered by the actual greedy owner,
with the true network widths at every occupied row. -/
theorem pinned_signed_report_source
    (edgeOrd : N.CrossingEdge cell ↪ Fin (dir).cableCount) (dataOrd : A ↪ Fin (dir).deliveryCount)
    (traffic : RowPlacement (networkRows N cell recv size) (fromTables dir (readings mem) room.labels.endpoints)
      number (edgeOrd.sumMap dataOrd))
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg mem)
    (q : NativeAssignments.Routed (b := t.cube.b) (s := t.cube.s) owns)
    (spells : ∀ h : t.cube.header.cap=declarationCap t.cube.n t.cube.header.d t.cube.header.blocks t.cube.b t.cube.h t.cube.s,
      h ▸ raw = broadcast t.cube.b t.cube.s q.1)
    (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
    (written returned : ℕ → ℕ)
    (entry : NativeEntry t.cube frame ctl (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)) R
      (powerHeaderImage t.cube f.dst (readings z.val.2.2)) (readings mem) written)
    (keep : CubeAllocation.HostRetention t.cube frame (readings mem) written returned)
    (place : OpenSuffix.Placement
      (t.openInputs team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites) D₀.entries bankBits host header)
      t.cube t.before frame returned)
    (space : t.OpenRoom frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites) D₀.entries (2^bankBits) w)
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings profile))
    (net : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c,(F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^polyWord)
    (privatePlace : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings profile) D₀.entries (readings slotted))
    (low : frame+112 ≤ base) (reserve : base+7*D₀.candidates ≤ origin)
    (rest : Frame σ (Outputs o polyWord)) (wf : polyWord ≤ w)
    (words : ∀ i : Fin ((t.cube.cells+(D₀.entries+t.cube.cells))+o),
      profile (origin+t.cube.cables*3+Packing.RoutingOutputs.count t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)+i.val)=
        word w (ParseBatchSort.value fun j => (withPrivateViews F (siteID ∘ original) rest).eval x (.inl (i,j))))
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool) :
    SameReportCells (directoryCells bd rows report host (payload src)
      (grouped bd host (payload src) (OpenSuffix.hostImage frame returned)) digits)
      ((routedSourceReports t.cube N cell owns slot labels (fun _ => report) host (payload (fun _ _ => false))
        (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)).cells q team) := by
  have chosen := pinned_routed_owner_word N t.cube cell recv size f old fresh gates outputs width off ell ctl mac reg G claims
    pad X raw room edgeOrd dataOrd traffic z q (spells _)
  exact t.signedProfile_reportSource N cell state siteID edgeID portID F D₀ original live pp lp team _ host header body
    factors src _ written returned entry keep place space _ chosen image net codes fit privatePlace low reserve rest wf words digits

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalUniformSourceOwnedAt

/-! # Reindexing the actual issued ownership state at the common frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {Φ : Type} (atFrame : Φ → SourceReports ar owners) {physical uniform : Φ}
    (F : PreparationFrame G L ar decl header pin pub mac reg mem) (builders : F.Builders fixed id owners)

/-- The native ownership register bank, trace and memory are the same after
the installed frame coordinates are replaced by their common value. The cast
carries the original report proposal and the selected padded route. -/
theorem PreparationFrame.sourceOwnedAt_onUniform (alignment : physical=uniform)
    (agree : F.SourceAgreement fixed (atFrame physical) builders)
    (q : {v : Declared ar owners decl // (atFrame physical).pins v.val})
    (reports : (atFrame physical).actual q.val.val) (u : Fin (R+1)) :
    let canonical := (congrArg (fun f => F.SourceAgreement fixed (atFrame f) builders) alignment).mp agree
    let padded : {v : Declared ar owners decl // (atFrame uniform).pins v.val} :=
      ⟨q.val,(congrArg (fun f => (atFrame f).pins q.val.val) alignment).mp q.property⟩
    let tape := cast (congrArg (fun f => (atFrame f).actual q.val.val) alignment) reports
    F.sourceOwnedAt fixed (atFrame physical) builders agree q reports u =
      F.sourceOwnedAt fixed (atFrame uniform) builders canonical padded tape u := by
  cases alignment
  rfl

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedPinnedHost

/-! # The host of an actual signed chooser prefix on its recovered assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing PackedHistoryCircuit
open BorderVNP.Cube Cube.Physical Cube.Scatter Cube.TeamRows Scatter.Assignment DiagonalTallyPacketEmit
open FiniteEvaluator Evaluator SignedPrep Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Packing.Directory CellAddressPhysical Cube.MeanChoice Cube.LabelIndex Cube.NativeIntervals Cube.HostScatter
open TeamContraction.JointHeader CubeHeaderInstall LocalRow Physical.NativeAssignments
open Diagonal.ExternalSew.Fragments
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0091 (read_write)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500

private theorem selected_axis_of_cast {n d cap blocks b h K s : ℕ}
    (raw : Broadcast n d cap) (select : Packet n d blocks → Selector n K h)
    (size : cap = declarationCap n d blocks b h s) (same : size ▸ raw=broadcast b s select) :
    Fin.ofNat (n+1) (readCode (n+1) raw.1)=chosen b s select := by
  subst cap
  have fst : raw.1=(broadcast b s select).1 := congrArg Prod.fst same
  rw [fst]
  apply Fin.ext
  simp only [broadcast,read_write,Fin.ofNat,Fin.val_mk,Nat.mod_eq_of_lt (chosen b s select).isLt]

private theorem broadcast_of_decoded {cap teams : ℕ} (a : CubeArena.Layout)
    (own : (Packet a.n a.header.d a.header.blocks → Selector a.n a.K a.h) → Fin a.header.d → Fin (teams+1))
    (q : NativeAssignments.Routed (b:=a.b) (s:=a.s) own) (raw : Broadcast a.n a.header.d cap)
    (size : cap=declarationCap a.n a.header.d a.header.blocks a.b a.h a.s)
    (checked : declarationInRange raw)
    (same : (Fin.ofNat (a.n+1) (readCode (a.n+1) raw.1),fun row j => readCode (cap+1) (raw.2 row j)) =
      (Routed.encode own q).declaration) : size ▸ raw=broadcast a.b a.s q.1 := by
  subst cap
  let words : CheckedBroadcast a := ⟨raw,checked⟩
  exact congrArg Subtype.val ((declared_iff_routeBroadcast a own words q).mp same.symm)

variable {R r t pins₀ link inner e₀ w : ℕ} {Edge : Type} {G : Wiring R r t pins₀ link inner e₀ Edge}
variable {pin : Fin pins₀ → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {histDir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {ownedOrigin ownedStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L histDir pp lp owner ownedOrigin ownedStride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable (u : Fin (R+1))
variable {D s n d k b : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    {a : CubeArena.Layout} (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin a.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin n)
    (F : Fields s a.cables n a.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (wordFit : b ≤ w) (positive : 0<a.cells)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block) (bounds : dir.DestinationBounds)
    (base origin gap : ℕ) (before mid : Memory w)

local notation3 (prettyPrint := false) "pub" => (H u).pub
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "pr" => privateLayout head origin a.cables a.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tables" => bases origin a.cables a.cells dir.entries
local notation3 (prettyPrint := false) "placedOriginal" => ISA.placement (readings mid) (pr).raw
local notation3 (prettyPrint := false) "placedLive" => ISA.placement (readings mid) (tables).livePairs
local notation3 (prettyPrint := false) "rows" => dir.directory placedOriginal placedLive
local notation3 (prettyPrint := false) "published" => readings (ISA.publish mid head base rows)
local notation3 (prettyPrint := false) "geometry" => LabelIndex.layout head published
local notation3 (prettyPrint := false) "list" => NativeDemands.rows N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds

local notation3 (prettyPrint := false) "width₀" => fun i : Fin (list).length => list[i.val].width

variable {decl : LengthDeclaration a.n a.header.d}
variable {group : Fin a.header.d → Fin (R+1)} {owned : TeamRows.Returns (Fin (R+1)) a w}

variable {template : Frame} {id : TableEntry a.n a.b a.h a.K a.s → ℕ} {count : ℕ}

local notation3 (prettyPrint := false) "il" => signedChooserLayout a head origin
variable (alphabet : 0<a.header.d)
local notation3 (prettyPrint := false) "lab" => meanPackedLabel N cell recv width₀ (List.finRange a.cells) a.n a.header.d alphabet
local notation3 (prettyPrint := false) "who" => greedyOwner (blocks:=a.header.blocks) (K:=a.K) (h:=a.h) R a.b a.s lab recv width₀
local notation3 (prettyPrint := false) "entryMem" => Packing.Directory.ISA.publish mid head base rows

include net ids wireFit hk wordFit positive liveWidth in
/-- On the team's actual interval return and writer history the entire host reads its
canonical sparse rows; its physical receiving cell uses that same assignment's greedy owner. -/
theorem SharedWriters.signed_pinned_host
    {I : Type} [Fintype I] {sc : I → Fin a.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {sourcePins}
    (write : SlottedWriter a dir placedOriginal placedLive sourcePins pub mid base sc sid sw)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (place : (pr).Image (readings before) dir.entries (readings mid)) (fit : (pr).Fits w (readings before))
    (hdr : Header head origin a.cables a.cells dir.entries (readings before))
    (scratch : base+7*dir.candidates≤origin) (originFits : origin<2^w)
    (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fields : dir.fields≤2^w) (literal : dir.literal<2^w)
    (cells : a.cells≤2^w) (stride : a.cellStride≤2^w) (below : origin+3*a.cables≤a.header.header)
    {bf : BroadcastFrame} {old : Fin 81 → Word w} {fresh gates outputs width off ell controls X : ℕ}
    {inputBits : List Bool} {claims : List (List Bool)} {pad : ℕ} {raw : Broadcast a.n a.header.d a.header.cap}
    (room : PinnedRawInput (ar:=a) (D:=dir) (pp:=placedOriginal) (lp:=placedLive) («pub»:=pub) (slotted:=mid) (base:=base)
      bf old fresh gates outputs width off ell controls inputBits claims pad raw R X)
    (writer : SharedWriters f g src) (symbols : SymbolFrame g (src anchor) a.header.blocks a.K a.h decl group)
    (handoff : OwnedHandoff f g src a decl group template id count owned)
    (q : NativeAssignments.Routed (b:=a.b) (s:=a.s) who)
    (receipt : ObservedOwned a decl group owned who (f.receivedRows g group) q)
    (decoded : (Fin.ofNat (a.n+1) (readCode (a.n+1) raw.1),fun pair j => readCode (a.header.cap+1) (raw.2 pair j))=decl)
    {reg rt : Bank w} {last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory a.n (Cube.Tally.selectorWidth a.n a.K a.h) pub (H u).macros reg entryMem es rt last)
    (ready : DataReady pub W.dataInput) (records : (DataWriter.layout (readings pub) (readings W.dataInput)).output=a.records)
    (source : src u=readings W.sharedInput) :
    ∃ z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub (H u).macros reg entryMem,
    let axis := chosen a.b a.s q.1
    let frame := readings (owned.pub u) 0
    let input := powerHeaderImage a bf.dst (readings z.val.2.2)
    CubeAllocation.HostRetention a frame published (readings W.dataInput) (readings (owned.output u)) ∧
    NativeEntry a frame controls axis R input published (readings W.dataInput) ∧
    (∀ c : Fin a.cells, (a.receivingOwner frame axis R input c.val).val=routedOwnerWord a who lab q c.val) ∧
    published (frame+72)=a.hostDirectory ∧
    ((hostLayout owned.pub owned.output u).packets=a.header.packetBase ∧ (hostLayout owned.pub owned.output u).singles=a.singleBank) ∧
    ∃ earlier : ℕ → ℕ, ∃ row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin a.cables,
      (∀ e, (row (NativeDemands.cableOrder N cell edgeID e)).val=(edgeID e.val).val) ∧
      PhysicalRows N cell il earlier (NativeDemands.cableOrder N cell edgeID) row Fin.valEmbedding lab
        (productCode a.n a.header.d a.alphabet rfl) ∧ (il).Image earlier a.cables (readings z.val.2.2) ∧
      ResidentRows (hostLayout owned.pub owned.output u) il earlier (readings z.val.2.2) (readings (owned.output u))
        a.n a.header.d a.header.blocks a.b a.h a.K a.s := by
  obtain ⟨tr,midReg,selected,run,_,_,beforeWriter,_⟩ :=
    write.raw_schedule bf old fresh gates outputs width off ell controls (H u).macros reg inputBits claims pad raw R X
      room.boot room.geometry room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena room.labels
      room.cells room.teamCount room.teamArena room.budget room.million room.scaled room.controlLow room.pointers
      room.processors room.payload room.fields room.rawSpace room.records
  let z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub (H u).macros reg entryMem :=
    ⟨⟨tr,midReg,selected⟩,run⟩
  have rawRead := broadcast_of_decoded a who q raw
    (show a.header.cap=declarationCap a.n a.header.d a.header.blocks a.b a.h a.s by rw [room.geometry]; rfl)
    (beforeWriter.sound W.prefixRun).1.1 (decoded.trans receipt.observed.1.symm)
  have axisRead := selected_axis_of_cast raw q.1 (b:=a.b) (s:=a.s)
    (show a.header.cap=declarationCap a.n a.header.d a.header.blocks a.b a.h a.s by rw [room.geometry]; rfl) rawRead
  have declAxis : chosen a.b a.s q.1=decl.1 := congrArg Prod.fst receipt.observed.1
  have entry : NativeEntry a head controls decl.1 R (powerHeaderImage a bf.dst (readings z.val.2.2))
      published (readings W.dataInput) :=
    (axisRead.trans declAxis) ▸ (beforeWriter.sound W.prefixRun).2.1
  refine ⟨z,?_⟩
  intro axis frame input
  have chooser := signed_published_interval_rows a dir N cell aux siteID edgeID portID F x net ids wireFit hk wordFit positive
    original live liveWidth bounds pub base origin gap before mid write img place fit hdr scratch originFits teams procs fields
    literal cells stride room below z.property
  have addresses := room.signed_host_operands
  have physical := writer.published_host_rows symbols handoff receipt u W ready records source N cell edgeID lab il rfl rfl rfl
    entry addresses.1 addresses.2.1 addresses.2.2 (by
      obtain ⟨mem,run,fit,fields,cables,low,row,ids,physicalRows⟩ := chooser
      exact ⟨mem,run,fit,fields,cables,low,row,fun e => congrArg Fin.val (ids e),physicalRows⟩)
  have whoReads := signed_published_owner_word a dir N cell aux siteID edgeID portID F x net ids wireFit hk wordFit positive
    original live liveWidth bounds pub base origin gap before mid write img place fit hdr scratch originFits teams procs fields
    literal cells stride bf old fresh gates outputs width off ell controls (H u).macros reg inputBits claims pad X raw room z alphabet q rawRead
  have frameRead : frame=head := congrFun (congrArg readings (handoff.pub u)) 0
  have host : published (head+72)=a.hostDirectory := by
    have room' := room.arena
    obtain ⟨_,_,_,_,_,_,_,_⟩ := a.writer_order
    exact room.boot.arenaOperand a old fresh inputBits.length gates outputs width off ell
      (k:=72) (value:=a.hostDirectory) rfl (by omega)
  have srcPointers : CubeAllocation.HostPointers a g.frame (src u) := by
    rw [handoff.frame u,source]
    exact room.signed_host_pointers.after_data W entry ready records room.frameSpace
  have hostWords := writer.owned_host_words symbols handoff receipt u srcPointers
  exact ⟨physical.1,physical.2.1,fun c => by
    change (a.receivingOwner frame (chosen a.b a.s q.1) R input c.val).val=_
    rw [frameRead,←axisRead]
    exact whoReads c,frameRead ▸ host,⟨hostWords.2.1,hostWords.2.2.1⟩,physical.2.2⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCandidateReportedFrame

/-! # Fragment inputs preserved by the genuine owned and report returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator Packing BottomReports
open RoutingISA.Evaluator.SignedPrep FiniteEvaluator DiagonalTallyCellReports DiagonalTallyAllocation

variable {w team base ctl offsets live ports bundles b : ℕ} (t : SignedTaskArena.Layout)
    (owner : Fin bundles → Fin t.cube.cells) (headers : Fin bundles → BundleHeader)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {owned : Memory w}
    {supply : Fin t.cube.cells → ℕ} {input : ℕ → ℕ}
local notation "H" => t.openInputs team base offsets ctl live ports bundles b owner headers
local notation "rows" => t.controlRows team base offsets ctl live ports

/-- The report scanner changes its guess stream and private output buffers.
The original frame and the geometry control table remain readable on every
return, using the physical seed and allocation that precede the report. -/
theorem FrozenControlEntry.reported_fields
    (stage : FrozenControlEntry t H base (pub 0).val ctl offsets w supply input (readings owned))
    (fields : t.OpenFields team base offsets ctl live ports bundles input)
    (width : input (base+30)=w) (limit : input (base+14)=t.before.limit)
    (tasks : input (base+89)=(rows).tasks)
    (room : t.OpenRoom base offsets ctl live ports bundles (2^b) w)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {desc : ℕ} {banks : CellBanks.Layout}
    (advance : Returns SignedPrep.controls pub mac s owned)
    (run : Returns prepareCellReports pub mac advance.val.2.1 advance.val.2.2)
    (seed : PreparedReportInput pub advance.val.2.2 cs q desc)
    (alloc : ReportAllocation t.before t.after banks l cs q) (bank : banks.bankStart=t.cube.cellBank) :
    (rows).Fields (readings run.val.2.2) ∧ readings run.val.2.2 (base+30)=w ∧
      readings run.val.2.2 (base+14)=t.before.limit ∧ readings run.val.2.2 (base+89)=(rows).tasks ∧
      readings run.val.2.2 (base+92)=ctl ∧ ∀ i : Fin 37, readings run.val.2.2 (ctl+i.val)=t.controls i.val := by
  have frame : l.frame=base := seed.framePointer.symm.trans stage.frame
  have openImage := ((OpenSuffix.run H stage.ready).sound advance.property).2
  have low (z : ℕ) (before : z<t.cube.header.header) (n35 : z≠base+35) (n90 : z≠base+90) : readings run.val.2.2 z=readings owned z := by
    have below := before.trans_le t.open_table_order.1
    have preserved := ScheduleClock.report_return_before_cells seed alloc run (x:=z) (bank ▸ below) (frame ▸ n35)
    have wrote := congrFun openImage z
    change _=(H).image (pub 0).val (readings owned) z at wrote
    rw [stage.frame] at wrote
    exact (congrArg Fin.val preserved).trans (wrote.trans (t.open_image_low owner headers stage.placement z below n90))
  have read (i : ℕ) (small : i<112) (a : i≠13) (b' : i≠35) (c : i≠46) (d : i≠90) :
      readings run.val.2.2 (base+i)=input (base+i) := by
    have space : base+i<t.cube.header.header := by have := stage.retained.primary; omega
    exact (low _ space (by omega) (by omega)).trans (stage.retained.lower _ space (by omega) (by omega))
  have after := fields.transfer t (m':=readings run.val.2.2) fun i hi => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    exact read i (by omega) (by omega) (by omega) (by omega) (by omega)
  have controls (j : Fin 37) : readings run.val.2.2 (ctl+j.val)=t.controls j.val := by
    have first := stage.frameEnd
    exact (low _ (by have := room.controlEnd; omega) (by omega) (by omega)).trans (stage.controls j)
  exact ⟨(after.inputs t controls).2,(read 30 (by decide) (by decide) (by decide) (by decide) (by decide)).trans width,
    (read 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans limit,
    (read 89 (by decide) (by decide) (by decide) (by decide) (by decide)).trans tasks,after.controlWord,controls⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end
