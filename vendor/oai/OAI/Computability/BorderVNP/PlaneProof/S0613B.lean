module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0552
public import OAI.Computability.BorderVNP.PlaneProof.S0599B
public import OAI.Computability.BorderVNP.PlaneProof.S0525
public import OAI.Computability.BorderVNP.PlaneProof.S0506
public import OAI.Computability.BorderVNP.PlaneProof.S0603
public import OAI.Computability.BorderVNP.PlaneProof.S0576B
public import OAI.Computability.BorderVNP.PlaneProof.S0602B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCandidateSignedBootReadback

/-! # The signed lookup and actual copied subtotal at the declared candidate writer -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace RoutingISA.SignedTaskArena
open VPVNP.BurstRAM TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader Packing
open PackedHistoryCircuit RoutingISA.LocalRow

/-- The published boot fields and copied header suffice for the subtotal reader at
this memory. They need no copy of unrelated bootstrap registers. -/
theorem headerSeed_ofPublishedPins {w reserve axes groups cap width : ℕ} (l : Layout)
    (p : PositiveFields reserve axes groups cap l.cube.teams l.dim width) (pub : Arg → Word w)
    (raw team : ℕ) (old : Fin 81 → Word w) (D : Directory.Layout)
    (origin edges cells fresh profile gates outputs geomWidth off ell : ℕ) {f : BroadcastFrame} {mem : Memory w}
    (rawAt : raw=f.dst+1+reserve+Cube.DeclarationBits.length axes groups cap)
    (boot : BootPins pub f (signedProfileExtension l old D origin edges cells raw team width fresh profile gates
      outputs geomWidth off ell) p.bits mem)
    (dimFit : l.dim<2^w) (localFit : l.after.localBase<2^w) (rawFit : raw<2^w)
    (teamsFit : l.cube.teams<2^w) (member : team<l.cube.teams) (widthFit : width ≤ w) (wpos : 0<w) :
    HeaderSeed l p pub raw team mem := by
  let previous := fun k => (l.cube.extension old ⟨min (k-31) 80,by omega⟩).val
  have atField (i : Fin 81) (h : i.val+31 ∈ [33,34,35,36,38,39,40,44,45,46,71,80,89,90,95])
      (fit : l.reportFields raw team width previous (31+i.val)<2^w) :
      (mem ((pub 0).val+(31+i.val))).val=l.reportFields raw team width previous (31+i.val) := by
    rw [←Nat.add_assoc,boot.extension]
    exact signedProfileExtension_report l old D origin edges cells raw team width fresh profile gates outputs geomWidth off ell i h fit
  have machine : (mem ((pub 0).val+101)).val=w := by
    change (mem ((pub 0).val+31+(70 : Fin 81).val)).val=w
    rw [boot.extension,signedProfileExtension_geometry]
    exact Nat.mod_eq_of_lt Nat.lt_two_pow_self
  have addr : l.after.descriptors < 2^w := by
    apply lt_of_le_of_lt _ localFit
    unfold DiagonalTallyAllocation.AfterTasks.localBase DiagonalTallyAllocation.AfterTasks.fresh
    omega
  refine ⟨⟨⟨atField 2 (by decide) dimFit,atField 3 (by decide) localFit⟩,
    ⟨atField 5 (by decide) rawFit,atField 7 (by decide) teamsFit,atField 8 (by decide) (member.trans teamsFit),
      atField 9 (by decide) (widthFit.trans_lt Nat.lt_two_pow_self)⟩,⟨atField 13 (by decide) addr,machine⟩⟩,?_,?_⟩
  · exact atField 64 (by decide) ((Nat.le_add_right l.p.parameters l.p.report.gadgets).trans_lt dimFit)
  · exact rawAt ▸ (p.copied wpos boot.copy).2.2

end RoutingISA.SignedTaskArena

namespace RoutingISA.Evaluator.SignedPrep
open VPVNP.BurstRAM TeamContraction JointHeader ProcessorSlots Packing BorderVNP.Cube Physical LocalRow
open PackedHistoryCircuit Crossing SignedTaskArena DiagonalTallyPacketEmit Transmission

variable {w R X : ℕ} (sa : SignedTaskArena.Layout) {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {word : Broadcast sa.cube.n sa.cube.header.d sa.cube.header.cap} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration sa.cube.n sa.cube.header.d} {group : Fin sa.cube.header.d → Fin (R+1)}
    {frame base : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {I : Type*} [Fintype I] {host : I → Fin sa.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {d : ℕ} {P A : Type*} {bits : P → ℕ} {N : Network d P bits} {cell : N.Site → Fin sa.cube.cells}
    {recv : A → Fin sa.cube.cells} {amount : A → ℕ}


local notation3 (prettyPrint := false) "Site₀" => CandidateSite (X:=X) sa.cube D pp lp word owner decl group
  frame base pins fields f guess pub mac reg mem host key sizes N cell recv amount

set_option maxHeartbeats 900000
set_option maxRecDepth 6500

/-- Every count uses the descriptor, ID destination and fixed lookup dimensions
of this candidate site's own signed packet and returned writer. -/
theorem CandidateSite.sharedLookup (site : Site₀) (previous : Fin 81 → Word w)
    (origin raw team subtotal visits : ℕ)
    (installed : site.old=routingExtension (sa.extension raw team subtotal previous) D origin sa.cube.cables sa.cube.cells)
    (room : sa.after.packed ≤ 2^w) :
    LookupPointers (sa.lookupFrame visits) sa.after.ids (pub 0).val (readings site.receipt.history.sharedInput) := by
  have loaded := site.input.boot
  rw [←site.actual,installed] at loaded
  exact site.receipt.done.signed_lookup sa site.receipt.history previous origin sa.cube.cables sa.cube.cells
    raw team subtotal site.fresh site.profile.length site.gates site.outputs site.width site.off site.ell visits
    loaded room site.input.frameSpace

/-- The selected candidate's real published claims survive the signed scheduler
and its data writer, on the same shared RAM used by the native lookup. -/
theorem CandidateSite.sharedHeaderSeed (site : Site₀) (A₀ : StartupArena)
    {res side blocks cap width : ℕ} (p : PositiveFields res side blocks cap sa.cube.teams sa.dim width)
    (previous : Fin 81 → Word w) (origin team : ℕ)
    (installed : site.old=routingExtension (sa.extension (rawAddress A₀ res side blocks cap) team width previous)
      D origin sa.cube.cables sa.cube.cells)
    (header : padded (spelling (site.profile++DeclarationBits.spelling word) site.claims) site.pad=p.bits)
    (head : (pub 0).val=A₀.frame) (dest : f.dst=A₀.broadcastBase)
    (size : A₀.header=PositiveFields.width res side blocks cap sa.cube.teams sa.dim width)
    (secondary : A₀.next ≤ sa.cube.header.header) {query guesses gates : ℕ}
    (endFit : sa.endAddress w query guesses gates<2^w)
    (teamsFit : sa.cube.teams<2^w) (member : team<sa.cube.teams) (widthFit : width≤w) (wordPos : 0<w) :
    HeaderSeed sa p pub (rawAddress A₀ res side blocks cap) team site.receipt.history.sharedInput := by
  have loaded := site.input.boot
  rw [←site.actual,installed,header] at loaded
  obtain ⟨_,_,_,_,dimFit,localFit,rawFit⟩ := finishSeedRoom sa A₀ size secondary endFit
  have seed := headerSeed_ofPublishedPins sa p pub (rawAddress A₀ res side blocks cap) team previous D
    origin sa.cube.cables sa.cube.cells site.fresh site.profile.length site.gates site.outputs site.width
    site.off site.ell (by rw [dest]; rfl) loaded dimFit localFit rawFit teamsFit member widthFit wordPos
  exact HeaderSeed.sharedInput sa A₀ p team head size site.receipt.history site.receipt.done seed secondary

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCandidatePrefixRun

/-! # Finishing the original positive prefix from a returned candidate’s frozen controls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.SignedTaskArena RoutingISA.Evaluator FiniteEvaluator NativeAssignments
open scoped BigOperators Classical

open CompactMachine CellMacro.Generator

variable {D w : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) {gen : Fragment IO} {n : ℕ} (S : PositiveTeam sa.id gen n w) (pr : S.Prefix) (control fieldWidth bodyCap : ℕ)
set_option quotPrecheck false
set_option autoImplicit false
local notation "pub" => S.pub
local notation "mac" => install gen n S.routines
local notation "visited" => prefixVisits S pr
local notation "reportL" => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local notation "nteams" => sa.cube.teams
variable {cell : N.Site → Fin sa.cube.cells}
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (team : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (rc : ReceivedRows (fun _ : Fin sa.cube.teams => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (t : Fin sa.cube.teams)

local notation "cursor" => sa.after.reportCursor
local notation "data" => pathBanks a sa.cube.header.packetBase sa.cube.singleBank
local notation "X" => gadgetLookup sa pub (Fin.val ∘ team) t.val D data

variable {reserve axes groups cap width : ℕ} (A : StartupArena)
    (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
local notation "raw" => rawAddress A reserve axes groups cap


set_option synthInstance.maxSize 4000
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

open SignedPrep

/-- A frozen candidate already stores the actual selected controls and pointer
on the owned return. It therefore needs only the three original frame sizes
to continue its own emitted reports, cell arguments and tally. -/
noncomputable def PrefixFinishRun.ofCandidateOpen
    (src : ∀ u : Fin nteams, ReportAssignments (rc.cells u)) {description : ℕ}
    {sourceCursor : ReportCursor} (cut : ReportArgumentCut (visited).reports (src t) sourceCursor description)
    (offsets ctl live ports bundles bits₀ : ℕ)
    (owner : Fin bundles → Fin sa.cube.cells) (headers : Fin bundles → Packing.BottomReports.BundleHeader)
    (axis : Fin (sa.cube.n+1))
    (alloc : ReportAllocation sa.before sa.after (sa.cube.cellWriter (pub 0).val ctl axis)
      reportL (rc.cells t) cursor)
    (sameFrame : (pub 0).val=A.frame)
    (header : HeaderSeed sa p pub raw t.val (visited).owned.val.2.2)
    (deck : CubePacket.WordPrepared X sa.id pub (visited).owned.val.2.2)
    {base : ℕ} {supplied : Fin sa.cube.cells → ℕ} {initial : ℕ → ℕ}
    (frozen : TeamContraction.FrozenControlEntry sa (sa.openInputs t.val base offsets ctl live ports bundles bits₀ owner headers)
      base (pub 0).val ctl offsets w supplied initial (readings (visited).owned.val.2.2))
    (controlEnd : ctl+37 ≤ sa.cube.header.header) (controlAt : control=ctl)
    (markBounds : ∀ c∈rc.cells t, ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ)
    (addresses : sa.FinishAddresses A ctl reserve axes groups cap width w query guesses gates)
    (scalars : let m := readings (visited).owned.val.2.2
      m (base+7)=sa.cube.cables ∧ m (base+9) ≤ sa.cube.maxRows ∧ m (base+11)=sa.cube.cells)
    {Orig : Type} (placed : ℕ → CellPacket.Placed Orig) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac (visited).reports.val.2.1
      (visited).reports.val.2.2).symm (visited).arguments
      ∃ input : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2, ScheduleClock.ProducedRoster sa
        (sa.controlRows t.val (pub 0).val offsets ctl live ports) (readings parts.1.val.2.2) placed geom extra input)
    (codes : ∀ e,sa.id e=(id e).val) :
    PrefixFinishRun sa S pr control fieldWidth bodyCap id team a rc t
      (fun u => (reportAssignmentEquiv (rc.cells u)).symm (src u)) A p := by
  have baseEq := frozen.frame
  subst base
  have restored := cut.header_on_frozen_control sa owner headers (visited).controls (visited).reports
    header frozen controlEnd controlAt alloc rfl scalars.1 scalars.2.1 scalars.2.2
  exact ofOwnedCut sa S pr control fieldWidth bodyCap id team a rc t A p src restored.choose
    offsets ctl live ports bundles bits₀ owner headers axis alloc sameFrame header deck ⟨frozen.ready,frozen.placement⟩
    markBounds query guesses gates addresses restored.choose_spec.2 placed geom extra production codes

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFundedRosterOnVisits

/-! # The funded roster on the actual sparse argument visits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {teams n w axes b h K symbols : ℕ} (id : TableEntry axes b h K symbols → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix id)
local notation3 (prettyPrint := false) "pub" => (U agent).pub
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local notation3 (prettyPrint := false) "visit" => PinStart.visits id U p
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (visit).reports.val.2.1 (visit).reports.val.2.2).symm (visit).arguments

variable {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    {Site : Type}

local notation3 (prettyPrint := false) "R" => a.controlRows team frame offsets ctl live ports
variable (patch : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a f orig data i.val)

/-- Read the roster and the call input from the same funded launch after
identifying the physical memory at the end of fragment generation. -/
theorem SparseEmission.NativeInputAt.rosterOnVisits {description : ℕ}
    (launch : SparseEmission.NativeInputAt id U p e patch row description)
    (atMemory : e.output=(stages).1.val.2.2) :
    ProducedRoster a R (readings (stages).1.val.2.2) patch.placed patch.geometry patch.extra launch.native.source :=
  congrArg (fun mem : Memory w =>
    ProducedRoster a R (readings mem) patch.placed patch.geometry patch.extra launch.native.source) atMemory ▸ launch.roster

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end
