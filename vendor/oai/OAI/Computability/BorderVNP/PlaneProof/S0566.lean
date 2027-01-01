module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0559
public import OAI.Computability.BorderVNP.PlaneProof.S0549B
public import OAI.Computability.BorderVNP.PlaneProof.S0523B
public import OAI.Computability.BorderVNP.PlaneProof.S0559B
public import OAI.Computability.BorderVNP.PlaneProof.S0506B
public import OAI.Computability.BorderVNP.PlaneProof.S0558
public import OAI.Computability.BorderVNP.PlaneProof.S0544
public import OAI.Computability.BorderVNP.PlaneProof.S0531
public import OAI.Computability.BorderVNP.PlaneProof.S0560

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSupportedIssuedSource

/-! # Issued all-zero private banks on the supported native continuations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator BorderVNP.Cube
open PinStart CellDispatch ScheduleClock
open scoped Classical
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option maxHeartbeats 2600000

variable {R r t d link inner n w dim box lanes selectors symbols : ℕ} {Edge : Type}
    (id : TableEntry dim box lanes selectors symbols → ℕ)
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
local notation3 (prettyPrint := false) "X" => {ext // PositiveExterior G args pin w ext ∧
  preCallSupport (fun x u => (B x u).start) id ext}
local notation3 (prettyPrint := false) "bt(" x ", " u ")" => B ⟨Subtype.val x,(Subtype.property x).1⟩ u
local notation3 (prettyPrint := false) "U(" x ")" => fun u => BootedPinStart.start (bt(x,u))
local notation3 (prettyPrint := false) "used(" x ")" => fun u => BootedPinStart.used (bt(x,u))
local notation3 (prettyPrint := false) "logical(" src ")" => fun i => SparseExterior.logicalCell
  ((SparseSource.arguments src).placed i) ((SparseSource.arguments src).extra i) ((SparseSource.arguments src).field i)

variable (limit burst : ℕ) (cap : TeamScales.width n (1/2)≤burst)
    (source : NativeSources id B)


open Crossing Packing.Inherited Packing.BottomReports Packing.CellAddresses
open Cube.Physical Cube.Physical.NativeAssignments DiagonalTallyCellReports

variable (selected : NativeCalls id B limit burst cap source)
    {D axisCount : ℕ} {P Hist Raw : Type} [Fintype P] {bits : P → ℕ}
    {N : Hist → Network D P bits} {blocks : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) dim axisCount (blocks h) box lanes selectors R)
    (portSource : Raw → Ports bits) (siteOwner : ∀ h,Fin (core h).siteRows → ℕ)
    (bottom : ∀ h, Fin (core h).cells → List Bundle)
    (charts : Raw → (h : Hist) → (core h).Route symbols → Fin (R+1) → ReportLayout)
    (received : ∀ i h v, ReceivedRows (charts i h v) (core h).cells)
local notation3 (prettyPrint := false) "teams" => supportedTeam id B limit burst cap selected.next
local notation3 (prettyPrint := false) "choices" => CoreDirectory.Proposals core charts received
variable {axes digits : ℕ}
    (prepare : JointBeforeCells (supportedTeam id B limit burst cap selected.next) ≃ PreparedFields Raw Hist (Fin ((R+1)*axes*digits) → Bool)
      (fun h => (core h).Route symbols) (CoreDirectory.Proposals core charts received))
    (out : PreparedFields Raw Hist (Fin ((R+1)*axes*digits) → Bool)
      (fun h => (core h).Route symbols) (CoreDirectory.Proposals core charts received))
local notation3 (prettyPrint := false) "start" => prepare.symm out
local notation3 (prettyPrint := false) "i₀" => out.1
local notation3 (prettyPrint := false) "h₀" => out.2.1
local notation3 (prettyPrint := false) "route₀" => out.2.2.1
local notation3 (prettyPrint := false) "path" => out.2.2.1.val
local notation3 (prettyPrint := false) "rr" => received i₀ h₀ route₀
local notation3 (prettyPrint := false) "execCore" => core h₀
local notation3 (prettyPrint := false) "reports" =>
  (rr).physicalReportEquiv (N h₀) (execCore).cell (execCore).siteID (execCore).edgeID (execCore).portID
    (execCore).programs (execCore).owners (execCore).slot (portSource i₀) (siteOwner h₀) (bottom h₀) path
    (fun _ _ => false) (rr).cells (fun _ => rfl) out.2.2.2.2
local notation3 (prettyPrint := false) "actualCall" =>
  (rr).sourceCall (N h₀) (execCore).cell (execCore).siteID (execCore).edgeID (execCore).portID
    (execCore).programs (execCore).owners (execCore).slot (portSource i₀) (siteOwner h₀) (bottom h₀) path
    (fun _ _ => false) reports

/-- On the supported continuation chosen for each boot, read the true three-word
owner table, the published sparse source and its preserved per-cell input before
guessing any private wire. This assembles the native all-false issuer required
by the core decoder on the inverse of the same prepared source tuple. -/
noncomputable def NativeCalls.issuedOnPrefix
    (who : Fin (execCore).cells → Fin (R+1)) (base : Fin (R+1) → ℕ)
    (owner : ∀ u (i : Fin ((rr).cells u).length), who ((rr).order ⟨u,i⟩)=u)
    (table : ∀ u, OwnerTable ((teams (start).1 u).pub) ((teams (start).1 u).postMemory ((start).2 u))
      ⟨u.val,base u,(execCore).cells⟩ (PositiveTeam.ownerWord who))
    (readback : ∀ u (i : Fin ((rr).cells u).length),
      (source (start).1 (start).2 u).logicalAt ((rr).order ⟨u,i⟩).val=actualCall u i) :
    CoreDirectory.Issued core portSource siteOwner bottom charts received teams prepare out := by
  exact CoreDirectory.issuedFromDispatch core portSource siteOwner bottom charts received teams prepare out who owner
    (fun u => (source (start).1 (start).2 u).logicalAt) base table (selected.reads (start).1 (start).2) readback

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalBareOwnedHandoff

/-! # Carrying the observed transmission into the original native owned scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep RoutingISA.Transmission
open RoutingISA.CompactMachine CellMacro.Generator BorderVNP.Cube BorderVNP.Cube.Physical Routing
open scoped Classical

variable {R n w : ℕ} (ar : CubeArena.Layout)
    {gen : Fragment IO} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    (U : Fin (R+1) → PinStart gen n w) (a : ∀ u, (U u).Prefix id)
    (H : Fin (R+1) → TeamHistory w)
local notation3 (prettyPrint := false) "V(" u ")" => (U u).visited (a u)
local notation3 (prettyPrint := false) "F" => PinStart.ownedVisits (ar:=ar) U a

variable (pub : ∀ u, (U u).pub=(H u).pub)
    (macEq : ∀ u, RoutingISA.CompactMachine.install gen n (U u).routines=(H u).macros)
    (routed : ∀ u, (H u).history.val.2=((U u).visited (a u)).routing.val.2)

private theorem runAt {p p' : Arg → Word w} {q q' : TeamOpcode.Macros w 8} {bs bs' : Bank w} {m m' : Memory w}
    {code : Code} {events : List (TeamRAM.Event w)} {last : Bank w} {saved : Memory w}
    (hp : p=p') (hq : q=q') (hs : (bs,m)=(bs',m')) (run : Runs p q code bs m events last saved) :
    Runs p' q' code bs' m' events last saved := by
  obtain rfl := hp
  obtain rfl := hq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
  exact run

include pub macEq routed in
/-- The installer recorded in a complete native preparation is a true run
from the public transition's exact returned registers and memory. -/
theorem installed_on_bare (u : Fin (R+1)) :
    ∃ es, Runs (H u).pub (H u).macros (CubeConstants.install id) (H u).history.val.2.1 (H u).history.val.2.2
      es ((F).initialRegs u) ((F).input u) := by
  refine ⟨(V(u)).constants.val.1,?_⟩
  exact runAt (pub u) (macEq u) (routed u).symm (V(u)).constants.property

/-- Relabeling the inputs of a joint owned scan along equal functions
preserves every chronological event and both of its output arrays. -/
private theorem ownedHistory_transport
    {p p' : Fin (R+1) → Arg → Word w} {m m' : Fin (R+1) → TeamOpcode.Macros w 8}
    {b b' : Fin (R+1) → Bank w} {h h' : Fin (R+1) → Memory w}
    (pubEq : p=p') (macEq : m=m') (regsEq : b=b') (memEq : h=h') (z : OwnedRuns ar p m b h) :
    ∃ z' : OwnedRuns ar p' m' b' h', ownedHistory ar p' m' b' h' z'=ownedHistory ar p m b h z := by
  subst p'; subst m'; subst b'; subst h'
  exact ⟨z,rfl⟩

include pub macEq routed in
/-- The canonical constant table installer used by the physical owned
equivalence reaches exactly the state of the original chronological
preparation. The resulting joint owned run carries every native event. -/
theorem bare_owned_after_install
    (canonical : ∀ u, Returns (CubeConstants.install id) (H u).pub (H u).macros (H u).history.val.2.1 (H u).history.val.2.2) :
    let p := fun u => (H u).pub
    let m := fun u => (H u).macros
    let b := fun u => (canonical u).val.2.1
    let h := fun u => (canonical u).val.2.2
    ∃ z : OwnedRuns ar p m b h, ownedHistory ar p m b h z=F := by
  intro p m b h
  have states (u : Fin (R+1)) : (V(u)).constants.val.2=(canonical u).val.2 := by
    obtain ⟨es,run⟩ := installed_on_bare ar U a H pub macEq routed u
    let actual : Returns (CubeConstants.install id) (H u).pub (H u).macros (H u).history.val.2.1 (H u).history.val.2.2 :=
      ⟨(es,(F).initialRegs u,(F).input u),run⟩
    have empty : (canonical u).val.1.flatMap TeamRAM.Event.choices=[] := List.flatMap_eq_nil_iff.mpr fun v hv =>
      ((canonical u).property.unsigned_events (CubeConstants.install_unsigned id).1 v hv).1
    have native := (CubeConstants.install id).nativeOnly_of_unsigned (CubeConstants.install_unsigned id).1
    have same := return_eq_of_empty (H u).pub (H u).macros native (canonical u) actual empty
    exact congrArg (fun z => z.val.2) same.symm
  exact ownedHistory_transport ar (funext pub) (funext macEq) (funext fun u => congrArg Prod.fst (states u))
    (funext fun u => congrArg Prod.snd (states u)) fun u => (V(u)).owned

variable {r t d link inner : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {receive : ℕ → Fin (R+1)} {origin stride : ℕ}
    {pins : Fin (R+1) → Pins.Layout} {f : ReturnedDelivery G pin ext wire D pp lp receive origin stride H pins}
    {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {decl : LengthDeclaration ar.n ar.header.d}
    {group : Fin ar.header.d → Fin (R+1)} {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}

include pub routed in
/-- Reuse the actual fitted scanner words, pointer layout and complete
constant table from the received wire image. The handoff into the original
tuple uses its own recorded constant-installer run. -/
theorem OwnedHandoff.onBareVisits {prior : TeamRows.Returns (Fin (R+1)) ar w}
    (old : OwnedHandoff f g src ar decl group template id count prior)
    (sameMacro : ∀ u, RoutingISA.CompactMachine.install gen n (U u).routines = (H u).macros) :
    OwnedHandoff f g src ar decl group template id count (PinStart.ownedVisits (ar:=ar) U a) := by
  refine ⟨pub,?_,old.banks,old.spacing,old.room,old.table,old.frame,old.source,old.fits,old.fields,?_⟩
  · exact sameMacro
  · exact installed_on_bare ar U a H pub sameMacro routed

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalLocatedSignedSourceBounds

/-! # The actual original block and retained program fit the short frozen history words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Shortening.PublicCapacity EnrichedOuter ExternalSew TeamScales TeamContraction ProcessorSlots RoutingISA RoutingISA.Evaluator
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar FieldProcessor
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K F : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {cube : FixedCube K} {a E p Q A B j : ℕ} {s : EpochScales S (cube.pred+1) a}
    {b : JointSchedule.{0} s (E+1) p Q A B j} {n header : ℕ}

/-- Taking the numerical certificate at the short word bounds the entire loaded
program. It also bounds the original replicated block inside the actual base mass. -/
theorem LocatedSignedGridAt.source_bounds (grid : LocatedSignedGridAt cube b header n) :
    let r := stretch b.ρ n
    let d := CoverScale.initialDepth (Cube D) r n-1
    let copies := width n s.α
    let short := 60*logWidth r n
    let L := S.publicProgramFactor^epochs s.τ n*initialMass (D:=D) n r d copies header
    copies*GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d < 2^short ∧ 15*L < 2^short := by
  intro r d copies short L
  let axes := Fintype.card (Cube D)
  let deg := Fintype.card (Direction axes)
  let K₀ := seedBoxCapacity n r axes d deg
  let H := seedChannelWidth n r axes d
  let desc := seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget K₀)
  have cap : GridHosts.inputBlockWidth r n axes d ≤ K₀ := by dsimp only [K₀,seedBoxCapacity]; omega
  have block : copies*GridHosts.inputBlockWidth r n axes d ≤ initialMass (D:=D) n r d copies header := by
    have h : GridHosts.inputBlockWidth r n axes d ≤ 2*K₀+desc+(2*deg+1)*H := by omega
    change _ ≤ seedPublicBase deg+12+810487*K₀+copies*(2*K₀+desc+(2*deg+1)*H)
    exact (Nat.mul_le_mul_left copies h).trans (Nat.le_add_left _ _)
  have positive : 0 < S.publicProgramFactor := by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor
    positivity
  have loaded : initialMass (D:=D) n r d copies header ≤ L := Nat.le_mul_of_pos_left _ (Nat.pow_pos positive)
  have raw := (grid.packetNumerals short le_rfl).operands
  have lower (mass site scalar w : ℕ) (hr : max (15*mass) site+scalar+1<2^w) : 15*mass<2^w := by omega
  have room : 15*L < 2^short := lower L _ _ short raw
  exact ⟨block.trans_lt (loaded.trans_lt (by omega)),room⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReferenceReaderBanks

/-! # Boot and tally fields on the selected reference-writer frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Tally SharedRows PackedHistoryCircuit
open TeamContraction.ProcessorSlots RoutingISA.SignedTaskArena CellMacro.Generator

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (wire : WireLayout (R+1) r link) (ar : CubeArena.Layout) (D : Packing.Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (frame : ℕ) (header : List Bool)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
local notation "PL" u => G.pinLayout u (ib u) (hb u) (sb u)

variable (pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w) (mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior wire header → Fin (R+1) → Bank w) (mem : HeaderExterior wire header → Fin (R+1) → Memory w)
    (epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u))
    (published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2)
    (endReg : HeaderExterior wire header → Fin (R+1) → Bank w) (out : HeaderExterior wire header → Fin (R+1) → Memory w)
    (events : HeaderExterior wire header → Fin (R+1) → List (TeamRAM.Event w))
    (W : ∀ x u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub x u) (mac x u)
      (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u))

variable (F : PreparationFrame G wire ar decl header pin pub mac reg mem)
  (chosen : PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb
    pub mac reg mem epoch published endReg out events W F)

set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

/-- Independently recovered public returns in a native visit are the
very placement and publication used by the reference writer. This also
identifies the intermediate epoch memory, where the private placement
image is certified. -/
theorem pinned_publication_states {bank : Bank w} {m : Memory w} {p : Arg → Word w} {machines : TeamOpcode.Macros w 8}
    (e : Returns epochPlacement p machines bank m)
    (written : Returns Packing.Directory.ISA.program p machines e.val.2.1 e.val.2.2)
    {o clock : ℕ} {output : Fin o → ℕ} {trace : List (TeamRAM.Event w)} {after : Bank w}
    {fresh dest : ℕ} {geo : Memory w} (actual : GeometryReturn p machines bank m fresh dest clock output trace after geo)
    {placed publishedWords : Memory w} {mr fr : Bank w} {es fs : List (TeamRAM.Event w)}
    (slots : Runs p machines PrivatePlacement.program after geo es mr placed)
    (publish : Runs p machines Packing.Directory.ISA.program mr placed fs fr publishedWords) :
    e.val.2=(mr,placed) ∧ written.val.2=(fr,publishedWords) := by
  let recovered : Returns epochPlacement p machines bank m :=
    ⟨(trace++es,mr,placed),Runs.seq_iff.mpr ⟨_,_,trace,es,rfl,actual.run,slots⟩⟩
  have epochEq := SignedPrep.return_eq_of_empty p machines (show epochPlacement.nativeOnly=true by decide) recovered e
    (by change (trace++es).flatMap _=[]; simp [actual.effects.2.2,Pins.noChoices slots (by decide)])
  have during : e.val.2=(mr,placed) := congrArg (fun z => z.val.2) epochEq.symm
  have afterSlots : Runs p machines Packing.Directory.ISA.program e.val.2.1 e.val.2.2 fs fr publishedWords := by
    rw [during]
    exact publish
  let out : Returns Packing.Directory.ISA.program p machines e.val.2.1 e.val.2.2 := ⟨(fs,fr,publishedWords),afterSlots⟩
  have done := SignedPrep.return_eq_of_empty p machines (show Packing.Directory.ISA.program.nativeOnly=true by decide)
    out written (Pins.noChoices publish (by decide))
  exact ⟨during,congrArg (fun z => z.val.2) done.symm⟩

include chosen in
/-- The common frame's source on this actual exterior is the returning
writer's physical memory. Its private copy of the arbitrary claim and its
reader source are those of the very epoch and directory selected by the
reference constructor, with the original routed team's own substituted pin. -/
theorem PreparationFrame.WriterProjection.sourceBanks
    (x : HeaderExterior wire header) (u : Fin (R+1)) (A : StartupArena) (task : SignedTaskArena.Layout)
    (cubeLayout : task.cube=ar) {res side blocks hdrCap digits : ℕ}
    (fields : JointHeader.PositiveFields res side blocks hdrCap task.cube.teams task.dim digits)
    {gen : Fragment IO} (hardware : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (B : BootedPinStart gen G (pub x) hardware args pin x.val u)
    (sub : Fin (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase).guessWidth → Bool)
    (memAt : mem x u=(B.pins sub).val.2.2)
    {entryWords count : ℕ} (packet : entryWords*w≤A.copied) (index : count≤A.count)
    (posI : (args u).ibase=A.ibase) (posH : (args u).hbase=A.hbase) (head : (pub x u 0).val=A.frame)
    (size : A.header=JointHeader.PositiveFields.width res side blocks hdrCap task.cube.teams task.dim digits)
    (seed : HeaderSeed task fields (pub x u) (rawAddress A res side blocks hdrCap) u.val B.memory)
    {o clock : ℕ} {output : Fin o → ℕ} {trace : List (TeamRAM.Event w)} {after : Bank w} {geo : Memory w}
    {fresh dest : ℕ} (actual : GeometryReturn (pub x u) (mac x u) (reg x u) (mem x u)
      fresh dest clock output trace after geo)
    (sourceRoom : A.next≤fresh) (outputRoom : A.next≤dest)
    {edgeCap cellCap gap : ℕ}
    (placement : (Packing.RoutingOutputs.privateLayout A.frame dest edgeCap cellCap D.entries D.description gap).Image
      (readings geo) D.entries (readings (epoch x u).val.2.2))
    (publishedAt : (published x u).val.2.2=Packing.Directory.ISA.publish (epoch x u).val.2.2 A.frame A.next (D.directory pp lp))
    (writer : ReturnedWriters ar D pp lp owner decl group (PL u) (W x u))
    (secondary : A.next ≤ ar.header.header) :
    F.source x u=readings (W x u).sharedInput ∧
      ReaderKept A entryWords count B.memory (B.pins sub).val.2.2 (W x u).sharedInput ∧
      HeaderSeed task fields (pub x u) (rawAddress A res side blocks hdrCap) u.val (W x u).sharedInput := by
  -- Read the preserved words of the scheduled geometry interpreter at its actual pin output.
  have resident (j : ℕ) (hj : j<A.next) : geo j=Pins.preparedMemory
      (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase) (Pins.extendGuess sub) B.memory
      (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase).count j := by
    rw [actual.preserved j (hj.trans_le sourceRoom),memAt,(B.outputs sub).2.2.2.2]
  have read := B.readerAfterProfile A entryWords count packet index posI posH sub geo B.memory B.out B.trace B.boot resident
  have claim := B.headerAfterProfile task A fields posI posH head size sub geo B.memory B.out B.trace B.boot resident seed
  have ready := read.directoryPublished (D.directory pp lp) placement outputRoom packet index
  have checked := HeaderSeed.directoryPublished fields claim head size (D.directory pp lp) placement outputRoom
  rw [←publishedAt] at ready checked
  refine ⟨chosen.image x u,ready.sharedInput ar (W x u) writer head secondary packet index,?_⟩
  subst ar
  exact HeaderSeed.sharedInput task A fields u.val head size (W x u) writer checked secondary

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalDecodedGuardedPackets

/-! # The completed guarded packet on the original history decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 3000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {common : CommonField G aux q k s ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    {R r mult w pin : ℕ} (reader : ChosenReader chart (R+1) r mult w w pin)
local notation "bits" => (pairedTableParameters (k+1) s+2)*pin
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pin w (G.Entry ⊕ ι))
local notation "dim" => pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)

variable (l : SignedTaskArena.Layout) (A : StartupArena)
    {sites time link inner n : ℕ} {Edge : Type}
    (wire : Wiring R sites time ((pairedTableParameters (k+1) s+2)*pin) link inner n Edge)
    {pub : Fin (R+1) → Arg → Word w} {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    (col : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (boot : (x : {ext // PositiveExterior wire args col w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver wire pub regs args col x.val u)
    (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
open Routing BootedPinStart

/-- The prepared packet property on one fixed boot and live column,
with every accepted core indexed by the actual supported source decoder. -/
def ChosenReader.GuardedDecodedColumn : Prop :=
  ∀ (run : (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) →
      (u : Fin (R+1)) → let b := boot ⟨x.val,x.property.1⟩ u
        PositiveContinuation l.id SparseExterior.driver n (pub u)
          (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
          b.start.bank b.memory b.pins b.used limit)
    {Hist : Type} {Route : Hist → Type} {Report : (Fin bits → Bool) → (h : Hist) → Route h → Type}
    {reserve groups capacity digits : ℕ}
    (L : WireLayout (R+1) sites link) (headerWidth : L.header=PositiveFields.width reserve l.cube.n groups capacity (R+1) dim digits)
    (enc : Hist ↪ (Fin reserve → Bool)) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u,(wire.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (decoder : PreparedHistoryDecoder SparseExterior.driver l.id wire pub regs col L headerWidth enc args fixed hw size base fit boot)
    (routed : ∀ (i : Fin bits → Bool) (h : Hist) (claim : Fin ((R+1)*dim*digits) → Bool),
      (Σ c : Physical.Broadcast l.cube.n groups capacity,
        ParsedPreCall wire args col L fixed hw size base fit headerWidth (fun x u => (boot x u).start)
          (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
          (fun _ _ => rfl) l.id i ⟨enc h,c,claim⟩) ≃ Σ v : Route h,Report i h v),
    let teams := BootedPinStart.supportedTeam l.id boot limit burst cap run
    let prep := (decoder.supported limit burst cap run Route Report routed).val
    ∀ {Private : Hist → Type}
      (joined : ∀ x (p : (u : Fin (R+1)) → (teams x u).Prefix),
        JoinedCells (fun u => (teams x u).pub) (fun u => (teams x u).postMemory) (fun u => (teams x u).generated) p)
      (banks : ∀ f : PreparedFields (Fin bits → Bool) Hist (Fin ((R+1)*dim*digits) → Bool) Route Report,
        (joined (prep.symm f).1 (prep.symm f).2).Private ≃ Private f.2.1)
      {i : Fin bits → Bool} {hist : Hist} {v : Route hist × Private hist}
      (rows : PreparedCellRows teams joined prep banks i hist v)
      (fields : PositiveFields reserve l.cube.n groups capacity (R+1) dim digits)
      (actualRows : Fin (R+1) → Fin dim → ℕ) (trueColumn : Fin dim → ℕ),
      (∃ H : rows.candidate.Completion fields,H.rows=actualRows ∧ (∀ proposed t,H.Protected rows.candidate proposed t l A) ∧
        ∀ c,(∑ t,H.rows t c)=trueColumn c) →
      (∀ z : JointBeforeCells teams, let b := boot ⟨z.1.val,z.1.property.1⟩ 0
        ReaderKept A (6+3*reader.gates+query) bits b.memory (b.pins (z.2 0).1).val.2.2 (z.2 0).2.val.2.2) →
      ∃ H : rows.candidate.Completion fields, Nonempty (reader.CompletedPacket wire rows.candidate H i col) ∧
        ∀ c,(∑ t,H.rows t c)=trueColumn c

/-- A source history decoder supplies the pinned lead row on the very
preparation equivalence used to construct the original routed candidate.
The proof selects the completed report bank once on that same prefix. -/
theorem ChosenReader.guardedPacketsAtDecoded
    (source : ∀ x, reader.ProtectedReader l A wire (boot x 0) limit burst cap)
    (pdim : l.p.parameters=pairedTableParameters (k+1) s)
    (gdim : Fintype.card (G.Entry ⊕ ι)=l.p.report.gadgets) (nt : l.cube.teams=R+1)
    : reader.GuardedDecodedColumn l A wire col boot limit burst cap := by
  intro run Hist Route Report reserve groups capacity digits L headerWidth enc fixed hw size base fit decoder routed
    teams prep Private joined banks i hist v rows fields actualRows trueColumn completed kept
  exact reader.guardedPacketsAtSupported l A wire col boot limit burst cap source pdim gdim nt run
    joined prep banks rows fields actualRows trueColumn completed (fun u => (args u).ibase) (fun u => (args u).hbase)
    (fun u => (args u).starbase) kept (decoder.supportedLeadDigits routed limit burst cap run)

end Diagonal

end BorderVNP
end Computability
end OAI

end
