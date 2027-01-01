module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0512
public import OAI.Computability.BorderVNP.PlaneProof.S0512B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPinnedPublicationReturn

/-! # The geometry and directory prefix tested by signed declaration guards -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit Packing CellMacro.Generator BorderVNP.Cube JointHeader
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0481 (before_iff)

variable {w k : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {initial : Memory w} {trace out saved} (f : BroadcastFrame)
variable (boot : Runs pub mac bootHeader s initial trace out saved) (stable : f.Stable (readings out))
    (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin k → Bool) ≃ Pins.Return pub mac (Function.update out 10 (saved f.dst)) saved)
    (pinChoices : ∀ v, (pins v).val.1.flatMap TeamRAM.Event.choices = List.ofFn v)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub mac s initial)
    (readChoices : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)

include boot stable positive pinChoices readChoices in
/-- Publish the authenticated geometry at the actual start of a recorded
preparation. The resulting prefix has empty choice stream, even if the
unchecked declaration or later report will be rejected. -/
theorem pinnedPublicationRun {dim bits : ℕ} (v : Fin k → Bool)
    (p : Returns (beforeRoute epochPlacement (scheduleGroups dim bits)) pub mac (pins v).val.2.1 (pins v).val.2.2)
    {publication : List (TeamRAM.Event w)} {dest : Bank w} {memory : Memory w}
    (publish : Runs pub mac (.seq PrivatePlacement.program Directory.ISA.program)
      (profile v).val.2.1 (profile v).val.2.2 publication dest memory) :
    ∃ es, Runs pub mac (.seq epochPlacement Directory.ISA.program)
      (pins v).val.2.1 (pins v).val.2.2 es dest memory ∧ es.flatMap TeamRAM.Event.choices=[] := by
  obtain ⟨z,m,gs,_,_,geometry,_⟩ := Runs.seq_iff.mp ((before_iff dim bits).mp p.property)
  obtain ⟨state,none,_⟩ := profile_at_pin_return f boot stable positive pins pinChoices profile readChoices v
    ⟨(gs,z,m),geometry⟩
  obtain ⟨z',m',es,ds,eq,slot,directory⟩ := Runs.seq_iff.mp publish
  change (profile v).val.2 = (z,m) at state
  rw [state] at slot
  refine ⟨(gs++es)++ds,(geometry.seq slot).seq directory,?_⟩
  have silent : publication.flatMap TeamRAM.Event.choices = [] :=
    List.flatMap_eq_nil_iff.mpr (fun a ha => (publish.unsigned_events (by decide) a ha).1)
  simpa only [eq, List.flatMap_append, none, List.nil_append] using silent

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPrepRows

/-! # Elimination of the extra shared-row index -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment DiagonalTallyCellReports

variable {R : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (decl : LengthDeclaration ar.n ar.header.d)

/-- All shared row words at the declared physical widths. -/
abbrev SharedWords := {raw : Symbols ar.header.d → List Bool //
  ∀ p, (raw p).length=SharedRows.reserved ar.header.blocks ar.K ar.h decl p}

/-- All routed assignments selecting the declared axis and attaining each claimed row subtotal. -/
abbrev Declared := {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners //
  (Routed.encode owners q).declaration=decl}

/-- The physical shared word of a declared assignment fits its transmitted row. -/
noncomputable def declaredWords (q : Declared ar owners decl) : SharedWords ar decl :=
  ⟨(Routed.encode owners q.val).shared,fun p => by
    have width := (Routed.encode_accepts owners q.val).common.lengths p
    rw [q.property] at width
    exact width⟩

/-- Every routed cube assignment determines its shared traffic exactly once. -/
noncomputable def sharedMatchingEquiv :
    (Σ raw : SharedWords ar decl, Matching ar owners decl raw.val) ≃ Declared ar owners decl where
  toFun x := ⟨x.2.val,x.2.property.1⟩
  invFun q := ⟨declaredWords ar owners decl q,⟨q.val,q.property,rfl⟩⟩
  left_inv := fun ⟨⟨raw,width⟩,⟨q,shape,shared⟩⟩ => by
    change (Routed.encode owners q).shared=raw at shared
    subst raw
    rfl
  right_inv _ := rfl

variable (pins : ∀ raw : SharedWords ar decl, Matching ar owners decl raw.val → Prop)

/-- Pinned assignments expressed without a second copy of their physical traffic. -/
abbrev PinnedDeclared := {q : Declared ar owners decl //
  let x := (sharedMatchingEquiv ar owners decl).symm q
  pins x.1 x.2}

/-- Drop the unique shared word while preserving the physical host guard. -/
noncomputable def pinnedMatchingEquiv :
    (Σ raw : SharedWords ar decl, Subtype (pins raw)) ≃ PinnedDeclared ar owners decl pins := by
  let C := sharedMatchingEquiv ar owners decl
  let joined : (Σ raw, Subtype (pins raw)) ≃ {x : Σ raw : SharedWords ar decl, Matching ar owners decl raw.val // pins x.1 x.2} :=
    { toFun x := ⟨⟨x.1,x.2.val⟩,x.2.property⟩
      invFun x := ⟨x.val.1,⟨x.val.2,x.property⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact joined.trans (Equiv.subtypeEquivOfSubtype' C)

/-- At fixed parsed claims the physically free reports at all teams are indexed
only by the compatible pinned cube assignment and the true received cell rows. -/
noncomputable def jointRowReportsEquiv
    (layout : ∀ (raw : SharedWords ar decl), Subtype (pins raw) → Fin (R+1) → ReportLayout)
    (cells : ∀ (raw : SharedWords ar decl) (q : Subtype (pins raw)) (u : Fin (R+1)), List (ReportCell (layout raw q u))) :
    (Σ raw : SharedWords ar decl, Σ q : Subtype (pins raw), (u : Fin (R+1)) → ReportAssignments (cells raw q u)) ≃
      Σ q : PinnedDeclared ar owners decl pins, let x := (pinnedMatchingEquiv ar owners decl pins).symm q
        (u : Fin (R+1)) → ReportAssignments (cells x.1 x.2 u) :=
  (Equiv.sigmaAssoc _).symm.trans (Equiv.sigmaCongrLeft' (pinnedMatchingEquiv ar owners decl pins))

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalChosenJointBoot

/-! # Positive pre-call support on the chosen residue reader's installed tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Pins TeamScales
open Branch Crossing MvPolynomial TeamContraction TeamContraction.ProcessorSlots
open CellMacro.Generator JointHeader
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
    {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {C : CommonField paid aux q k s ord}
    {chart : AdvisedBranch C} [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pinSize pc routines a link n ec : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally w pinSize)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
    (S : SiteData R r 64 32 w a) (fit : fitsWith physical 64 32 r w a R link n ec)
    (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word w)
    (L : Routing.WireLayout (R+1) r link)
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=64) physical a link L.header
local notation "place" => fun u : Fin (R+1) => ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "pack" => fun u : Fin (R+1) => reader.packetAt (place u)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinSize
local notation "off" => adviceOffsetWith physical r 32 64 w n
local notation "start" => freeStartWith physical r 32 64 w n
variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2200000 in
/-- Select the signed pin states for all positive exteriors of the actual
reader in one family. Both the gathered reference packet and the copies of
the geometric and private source bits are read from this same physical
site table, including arbitrary payload and padding positions. -/
theorem ChosenReader.booted_positive_sites (gen : Fragment IO) (fixed : Routing.Block (R+1))
    (pin : Fin indexWidth → Bool) (regions : JointRoom D start a boot geom)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^w) (hw : 0 < w) :
    let T := reader.startupSitesWith physical P S place fit D boot geom bootBits geomBits strings L.header
    let G := wiringWith physical P T indexWidth link n ec fit
    let args := fun u : Fin (R+1) => (arena).unitAddresses off (pack u)
    let frame := fun u => G.transferFrame u (args u).header (args u).dst
    let loc := fun u => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
    (∀ u, (args u).Fitted G u (pack u) (T.publicWords u) off ∧
      packetUnitBudget (args u).advice.count w (frame u) (loc u) ≤ T.limit.val) →
    ∃ B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
        BootedPinStart gen G T.publicWords T.registers args pin x.val u,
      ∀ x u, let ad := args u
        let F := G.processorFields u pin x.val ad.ibase ad.hbase ad.starbase
        (B x u).used ≤ T.limit.val ∧
        BootHeaderState F (frame u) ad.advice (pack u) (T.publicWords u)
          (observed L x.val fixed) (B x u).out (B x u).memory ∧
        JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
  intro T G args frame loc ready
  have choose (x : {ext // PositiveExterior G args pin w ext}) (u : Fin (R+1)) :
      ∃ B : BootedPinStart gen G T.publicWords T.registers args pin x.val u,
      let ad := args u
      let F := G.processorFields u pin x.val ad.ibase ad.hbase ad.starbase
      B.used ≤ T.limit.val ∧
      BootHeaderState F (frame u) ad.advice (pack u) (T.publicWords u) (observed L x.val fixed) B.out B.memory ∧
      JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
    obtain ⟨tail,same,length,header⟩ := positive_common_boot_header G args pin L fixed hw (fun _ => rfl)
      (fun u => (T.publicWords u 0).val) (fun u => (ready u).1.physical) x.val x.property
    obtain ⟨B,paid,read,source⟩ :=
      reader.booted_sitesCommon physical P S fit valuation entry totals extension L D boot geom bootBits geomBits strings
        gen tail length x.val header u pin regions copies ceiling (ready u).1 (x.property u).1
    change B.used ≤ jointBudget (args u).advice.count w+(frame u).readTicks+2 at paid
    have room := (ready u).2
    unfold packetUnitBudget at room
    refine ⟨B,paid.trans (by omega),?_,source⟩
    rw [same]
    exact read
  exact ⟨fun x u => (choose x u).choose,fun x u => (choose x u).choose_spec⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSupportedSparseTeams

/-! # The supported signed teams read the exact sparse cells of every complete tuple -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator BorderVNP.Cube
open PinStart CellDispatch ScheduleClock
open scoped Classical
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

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

/-- Select one true private continuation at each supported team. On all
joint preparations, regardless of later rejection or a zero scalar, its
dispatched cell at an owned ordinal is exactly the cell decoded from the
sparse packet prepared on that tuple. The same prefix may be compared
with any number of different complete tuples. -/
theorem exists_sparse_teams (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
    (charges : PhaseCharges)
    (fits : charges.core+charges.before+charges.argumentsCalls+charges.finish+charges.reader ≤ limit)
    (measured : ∀ x : X, JointClock id (U(x)) (used(x)) charges)
    (source : ∀ (x : X) (a : JointPrefix id (U(x))) u, SparseSource id (U(x)) (a u)) :
    ∃ next : (x : X) → (u : Fin (R+1)) →
      let b := bt(x,u)
      PositiveContinuation id SparseExterior.driver n (pub u) b.start.routines b.start.bank b.memory b.pins b.used limit,
    ∀ (x : X) (a : JointPrefix id (U(x))) u,
      let team := supportedTeam id B limit burst cap next x u
      let frame := Frame.ofMemory team.pub (team.postMemory (a u))
      ∀ i < frame.count, readings (team.postMemory (a u)) (frame.address i)=frame.team →
        (team.generated (a u)).cell i = (logical(source x a u)) i := by
  let ok (x : X) : jointSupport id (U(x)) :=
    (preCallSupport_iff (fun z u => (B z u).start) x.val x.property.1).mp x.property.2
  let candidate (x : X) (u : Fin (R+1)) :=
    joint_sparse_continuation_on_inputs id (U(x)) (used(x)) charges (ok x) fits (measured x) (source x) u
  refine ⟨fun x u => (candidate x u).choose,?_⟩
  exact fun x a u => (candidate x u).choose_spec a

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end
