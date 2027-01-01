module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0475B
public import OAI.Computability.BorderVNP.PlaneProof.S0469
public import OAI.Computability.BorderVNP.PlaneProof.S0466B
public import OAI.Computability.BorderVNP.PlaneProof.S0473
public import OAI.Computability.BorderVNP.PlaneProof.S0448

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorReportFactors

/-! # Numerical value of the actual finite field report continuations

The full native task history is indexed by the matrices guessed at its owned
cells. After each such history the signed compact validators and scalar readers
act on the resulting RAM. The owned cube data survive these histories, so all
of them use the same numerical product of addressed cube entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamContraction
open scoped Classical BigOperators

variable {F : Type*} [Field F] [Fintype F] {w n b h K s : ℕ}

/-- The signed checks on the compact cell inputs, cast to the field and multiplied
by the actual scalar-report readback from the same owned rows. -/
noncomputable def Cells.Inputs.hostFactor (X : Cells.Inputs F) (pub : Arg → Word w) (mem : Memory w) : F :=
  let f := CellDispatch.Frame.ofMemory pub mem
  ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod

namespace TaskReadback

open CellPacket.Supplement

variable (pub : Arg → Word w) (bank : Bank w) (mem : Memory w) (N : ℕ)
variable (Y : CubePacket.Inputs n b h K s F) (reports : Reports.Layout) (rows : List Reports.Row)
variable (tasks : TypedTaskBuilder.Layout) (supp : ℕ → Batch.Cell) (count controls : ℕ)
variable (start : Setup pub mem reports rows tasks supp count controls)
variable {packet cell deck stop : ℕ} (placed : Placement pub Y reports rows tasks supp count packet cell deck stop)
variable (original : CubePacket.Prepared Y pub mem) (fields : reports.scalars=Fintype.card F)

section
variable (codec : Cells.Codec)
local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "Hist" => Evaluator.Returns prepareTasks pub mac bank mem
local notation "Values" => Matrices F reports.digits rows

include start placed original fields in
/-- Exact field sum of the two final pieces of the assembled positive branch,
beginning immediately before the real report choices. -/
theorem report_factors_for (ticks burst clock : ℕ) (wide : 2*Fintype.card F<w) (privateRoom : 2*Fintype.card F<fuel)
    (oneWord : 1 ≤ TeamScales.width N (1/2)) (wordCap : TeamScales.width N (1/2) ≤ burst)
    (choiceCap : N^25 ≤ clock) :
    ∃ E : Values ≃ Hist, (∀ c : Values, ∀ i : Fin rows.length,
      ((Reports.rebit rows ((E c).val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits=
        FiniteScalarRounds.stream F (c i)) ∧
      ∀ X : Values → Cells.Inputs F, (∀ c : Values, let out := E c
        Cells.Prepared (X c) pub out.val.2.2 N codec ∧ CubePacket.Sources Y (X c).layout ∧
        traceCost out.val.1+(X c).validatorCost pub out.val.2.2+(X c).scalarCost+Y.cost ≤ ticks) →
      boundedWeight pub lib ret fuel (.seq prepareTasks privateReturns) bank mem ticks burst clock =
        (∑ c : Values, (X c).hostFactor pub (E c).val.2.2) * ∏ i, Y.scalar i := by
  obtain ⟨decode,physical⟩ := return_equiv pub mac Y reports rows tasks supp count controls bank mem start placed original
  have sized (i : Fin rows.length) : rows[i].bits.length=reports.digits*Fintype.card F := by
    obtain ⟨_,_,_,_,dim⟩ := start.rooms i
    simpa only [fields,Nat.mul_comm] using dim
  let E := (matrixEquiv F reports.digits rows sized).trans decode.symm
  have bits (c : Values) : (matrixEquiv F reports.digits rows sized c).val=(E c).val.1.flatMap TeamRAM.Event.choices := by
    simpa only [E,Equiv.trans_apply,Equiv.apply_symm_apply] using (physical (E c)).1
  refine ⟨E,fun c i => ?_,?_⟩
  · simpa only [bits c] using matrixEquiv_read F reports.digits rows sized c i
  · intro X done
    have choices : 1 ≤ clock := by
      have pos : N≠0 := by rintro rfl; norm_num [TeamScales.width,Real.zero_rpow] at oneWord
      exact (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero pos)).trans choiceCap
    let Bnd := Evaluator.BoundedReturns prepareTasks pub mac bank mem ticks burst clock
    let := Fintype.ofFinite Bnd
    have within (c : Values) : Within ticks burst clock (E c).val.1 :=
      ((E c).property.nativeOnly_limits (by decide)).mono (by have := (done c).2.2; omega) (Nat.zero_le _) choices
    let real : Values ≃ Bnd := E.trans ⟨fun x => ⟨x,by simpa only [Equiv.apply_symm_apply] using within (E.symm x)⟩,
      Subtype.val,fun _ => rfl,fun _ => rfl⟩
    rw [boundedWeight_seq,← real.sum_comp,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    obtain ⟨cells,src,time⟩ := done c
    have observed := (physical (E c)).2.1
    have after := CubePacket.Prepared.post (X c) cells Y observed src
    change weight pub lib ret fuel prepareTasks bank (E c).val.1 *
        boundedWeight pub lib ret fuel privateReturns (E c).val.2.1 (E c).val.2.2 (ticks-traceCost (E c).val.1) burst clock =
      (X c).hostFactor pub (E c).val.2.2 * ∏ i, Y.scalar i
    rw [weight_native pub lib ret fuel (E c).property (by decide),one_mul]
    exact CellsCube.bounded_prepared_for (X c) Y pub codec (E c).val.2.1 (E c).val.2.2 N _ _ _ cells after wide privateRoom oneWord
      (by omega) wordCap choiceCap

end

local notation "lib" => Cells.library F
local notation "ret" => Cells.terminals F
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "Hist" => Evaluator.Returns prepareTasks pub mac bank mem
local notation "Values" => Matrices F reports.digits rows

include start placed original fields in
/-- Exact field sum of the two final pieces of the assembled positive branch,
beginning immediately before the real report choices. -/
theorem report_factors (ticks burst clock : ℕ) (wide : 2*Fintype.card F<w) (privateRoom : 2*Fintype.card F<fuel)
    (oneWord : 1 ≤ TeamScales.width N (1/2)) (wordCap : TeamScales.width N (1/2) ≤ burst)
    (choiceCap : N^25 ≤ clock) :
    ∃ E : Values ≃ Hist, (∀ c : Values, ∀ i : Fin rows.length,
      ((Reports.rebit rows ((E c).val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits=
        FiniteScalarRounds.stream F (c i)) ∧
      ∀ X : Values → Cells.Inputs F, (∀ c : Values, let out := E c
        Cells.Prepared (X c) pub out.val.2.2 N ∧ CubePacket.Sources Y (X c).layout ∧
        traceCost out.val.1+(X c).validatorCost pub out.val.2.2+(X c).scalarCost+Y.cost ≤ ticks) →
      boundedWeight pub lib ret fuel (.seq prepareTasks privateReturns) bank mem ticks burst clock =
        (∑ c : Values, (X c).hostFactor pub (E c).val.2.2) * ∏ i, Y.scalar i :=
  report_factors_for pub bank mem N Y reports rows tasks supp count controls start placed original fields .dense
    ticks burst clock wide privateRoom oneWord wordCap choiceCap

end TaskReadback
end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenReadback

/-! # Opening the physical cube evaluator on the returned private word

The native owner traversal publishes the true directory count and packet
banks. The four following stages use the actual receiving-cell bank and
packed cable widths. The same cube lookup is ready at the end of the open
phase on every returning path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OpenSuffix

open VPVNP.BurstRAM BorderVNP.Cube RoutingISA

/-- Exact decomposition of the finite evaluator's opening code. -/
theorem openCells_eq {n b h K s : ℕ} {F : Type*} [Fintype F] (table : TableEntry n b h K s → F) :
    openCells table = .seq (CubeDeck.install table) (.seq (TeamRows.ownedGroups n b h K s) code) := rfl

/-- All four suffix stages run without consuming further private choices or sign bits. -/
theorem unsigned : code.unsigned = true := by decide

/-- Readable numerical controls for the receiving cells and compact output arrays. -/
structure Placement (H : Inputs) (a : CubeArena.Layout) (allocated : DiagonalTallyAllocation.BeforeTasks)
    (base : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Frame word 72 points to the real two-word receiving-cell directory. -/
  pointer : mem (base+72) = a.hostDirectory
  /-- Each second directory word is the address of its actual receiving-cell bank. -/
  bank : ∀ c < a.cells, mem (a.hostDirectory+2*c+1)=a.cellBank+c*a.cellStride
  /-- Every owned endpoint of a delivered cable fits the assigned receiving-cell stride. -/
  ends : let host := HostScatter.Layout.fromFrame base mem
    ∀ i < host.count, ∀ side, host.Owned mem i side →
      host.cell mem i side < a.cells ∧ mem (host.relative+2*i+side.toNat)+host.width mem i ≤ a.cellStride
  /-- Compacted per-cell range directory in the report reservation. -/
  ranges : H.bundles.ranges = allocated.ranges
  /-- Six-word bundle rows in the same report reservation. -/
  bundles : H.bundles.output = allocated.bundleTable
  /-- Four-word owned-cell control array. -/
  four : H.control.four = allocated.four
  /-- Six-word owned-cell control array. -/
  six : H.control.six = allocated.six

variable {w n b h K d : ℕ} {F : Type*} (H : Inputs) (a : CubeArena.Layout)
variable (allocated : DiagonalTallyAllocation.BeforeTasks) (deckEnd : ℕ)
variable (P : CubePacket.Inputs n b h K d F) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r z : Bank w} {mem out : Memory w} {es : List (TeamRAM.Event w)}

/-- Physical receiving-cell geometry and a report reservation anywhere past the
field deck suffice for all the addressed inputs, including on the signed task arena. -/
theorem placed_words (ready : Ready H (pub 0).val (readings mem) w)
    (placed : Placement H a allocated (pub 0).val (readings mem))
    (returned : Runs pub mac code r mem es z out)
    (low : (pub 0).val+112 ≤ a.header.packetBase) (past : a.stop ≤ deckEnd) (start : deckEnd ≤ allocated.start)
    (location : ∀ x, CubePacket.ReadAt P pub x → (∃ j ∈ CubePacket.frameWords, x=(pub 0).val+j) ∨
      (a.header.packetBase ≤ x ∧ x<a.cellBank) ∨ (a.stop ≤ x ∧ x<deckEnd)) :
    ∀ x, CubePacket.ReadAt P pub x → out x=mem x :=
  cube_words H P a deckEnd ready returned low past location
    (CubeAllocation.host_dest a (pub 0).val (readings mem) placed.pointer placed.bank placed.ends)
    (afterDeck_of_allocation H allocated start placed.ranges placed.bundles placed.four placed.six)

/-- On the genuine memory from the owned traversal the padding test supplies
the precise success condition. The remainder uses no private choices, and
its final memory retains the complete lookup. -/
theorem placed_run [Fintype F] (original : CubePacket.Prepared P pub mem)
    (ready : Ready H (pub 0).val (readings mem) w)
    (placed : Placement H a allocated (pub 0).val (readings mem))
    (valid : (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem))
    (low : (pub 0).val+112 ≤ a.header.packetBase) (past : a.stop ≤ deckEnd) (start : deckEnd ≤ allocated.start)
    (location : ∀ x, CubePacket.ReadAt P pub x → (∃ j ∈ CubePacket.frameWords, x=(pub 0).val+j) ∨
      (a.header.packetBase ≤ x ∧ x<a.cellBank) ∨ (a.stop ≤ x ∧ x<deckEnd)) :
    Owned.TraceRun pub mac code r mem [] (H.cost (pub 0).val (readings mem))
      (fun _ mt => readings mt=H.image (pub 0).val (readings mem) ∧ CubePacket.Prepared P pub mt) := by
  obtain ⟨events,last,mt,path,ok,cost,image⟩ := Owned.traceRun_unsigned ((run H ready).complete valid) unsigned
  exact ⟨events,last,mt,path,ok,cost,image,original.transfer P
    (placed_words H a allocated deckEnd P ready placed path low past start location)⟩

end FiniteEvaluator.OpenSuffix

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (t : Fin (R+1))
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (B : DiagonalTallyAllocation.Bounds) (l : TypedTaskBuilder.Layout) (sw bw : ℕ)
variable (pub : Arg → Word w)

local notation "arena" => planArena L R header profile cells cables maxRows stride
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "number" => Fin.val ∘ V.owners R (Sigma.fst (Prod.fst raw))
local notation "packet" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header arena)
local notation "single" => CubeArena.Layout.singleBank arena
local notation "A" => bankData V R raw packet single
local notation "scan" => CubeArena.Layout.scanner arena (Fin.val (pub 0)) (Fin.val t) (Fin.val axis) (CubeArena.Layout.rowSelectorBits arena)
local notation "vbase" => CubeArena.Layout.vertexBase arena
local notation "stop" => CubeArena.Layout.publicBase arena
local notation "power" => CubeArena.Layout.powerBase arena
local notation "fresh" => CubeArena.Layout.stop arena
local notation "f" => CubeAllocation.frame arena table B l sw bw (List.length (teamPairs V R raw t))
local notation "dst" => DiagonalTallyAllocation.AfterTasks.ids (CubeAllocation.after arena table B l sw bw)
local notation "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "Y" => cubeInputs V R raw t packet f rfl table fresh dst
local notation "deckEnd" => CubeConstants.arenaEnd fresh (CubeDeck.entry table)
local notation "reports" => CubeAllocation.before arena table B

variable (H : OpenSuffix.Inputs)
variable {mac : TeamOpcode.Macros w 8} {r z : Bank w} {es : List (TeamRAM.Event w)} {mem out : Memory w}

/-- Every word needed for the actual routed lookup survives all four stages of
the opening suffix, using the word addresses of its assigned host and report banks. -/
theorem open_cube_words (first : (pub 0).val+112 ≤ header)
    (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
    (placed : OpenSuffix.Placement H arena reports (pub 0).val (readings mem))
    (returned : Runs pub mac OpenSuffix.code r mem es z out) :
    ∀ x, CubePacket.ReadAt Y pub x → out x = mem x := by
  have low : (pub 0).val+112 ≤ packet := first.trans (by unfold CubeHeaderInstall.Inputs.packetBase; change header ≤ header+13+2*_+_; omega)
  have past : fresh ≤ deckEnd := by unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  exact OpenSuffix.placed_words H arena reports deckEnd Y ready placed returned low past le_rfl
    (fun _ read => V.cubeRead_location R raw t header profile cells cables maxRows stride table B l sw bw pub read)

/-- The end of the actual owned-group scan and any return through all remaining
opening instructions together supply the complete pre-cell lookup in its final
word memory. All operand addresses are recovered from the given routed word. -/
theorem cube_ready_after_open (initial : Memory w)
    (observed : CubeTriple.Readback (l:=scan) A number power vbase stop initial mem)
    (boot : CubeDeck.At table f fresh (readings initial))
    (initialFrame : Frame.resident {f with count:=readings initial ((pub 0).val+46)} (readings pub) (readings initial))
    (tableWord : readings initial ((pub 0).val+47)=ptr) (dstWord : readings initial ((pub 0).val+71)=dst)
    (first : (pub 0).val+112 ≤ header) (word : (CubeAllocation.after arena table B l sw bw).packed ≤ 2^w)
    (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
    (placed : OpenSuffix.Placement H arena reports (pub 0).val (readings mem))
    (returned : Runs pub mac OpenSuffix.code r mem es z out) :
    CubePacket.Prepared Y pub out ∧ CubePacket.Sources Y (CubeAllocation.tasks arena table B l sw bw) := by
  obtain ⟨original,sources⟩ := V.cube_ready_of_readback R raw t header profile cells cables maxRows stride table B l sw bw
    pub initial mem observed boot initialFrame tableWord dstWord first word
  exact ⟨original.transfer Y (V.open_cube_words R raw t header profile cells cables maxRows stride table B l sw bw
    pub H first ready placed returned),sources⟩

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalReceivedTerms

/-! # Group the finite-field routed terms by their actual received shared lists -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube Cube.Physical Cube.Scatter.Assignment
open scoped BigOperators Classical
set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ)

/-- The two real transmission outputs visible to every successful joint
run before the independent private team choices are made. -/
def receivedWords (z : V.Public R) :
    LengthDeclaration L.dimension L.alphabet × (Symbols L.alphabet → List Bool) :=
  (z.val.declaration,z.val.shared)

/-- Exactly the declarations and full shared word arrays produced by
the genuine routed assignments of this selected terminal network. -/
abbrev Received := Set.range (V.receivedWords R)

/-- The received public class of one full checked native word. -/
def receive (z : V.Public R) : V.Received R := ⟨V.receivedWords R z,z,rfl⟩

private theorem receive_surjective : Function.Surjective (V.receive R) := fun z =>
  ⟨z.property.choose,Subtype.ext z.property.choose_spec⟩

/-- Choose one routed assignment merely to name this fiber. Its original
private work bank and private team words do not affect the fiber. -/
noncomputable def receivedRaw (a : V.Received R) : V.Raw R :=
  (V.readPublic R a.property.choose,fun _ _ => false)

/-- Full accepted words yielding a specified received class are precisely
the private fiber used by the actual owned-group traversal. -/
noncomputable def receivedFiberEquiv (a : V.Received R) :
    {z : V.Public R // V.receive R z = a} ≃ V.PublicFiber R (V.receivedRaw R a) := by
  let z := a.property.choose
  have encoded : Routed.encode (V.owners R) (V.readPublic R z) = z.val :=
    congrArg Subtype.val ((Routed.wordsEquiv (V.owners R) L.bitWidth L.supply).apply_symm_apply z)
  have seen : V.receivedWords R z=a.val := a.property.choose_spec
  refine Equiv.subtypeEquivRight fun b => ?_
  change V.receive R b=a ↔ b.val.declaration=(Routed.encode (V.owners R) (V.readPublic R z)).declaration ∧
    b.val.shared=(Routed.encode (V.owners R) (V.readPublic R z)).shared
  rw [encoded,Subtype.ext_iff,←seen,Prod.ext_iff]
  rfl

/-- Genuine private words over a shared transmission are counted once
each. This fiber may contain many positive, negative, or zero contributions. -/
theorem value_by_received (bank : Ports bits) :
    letI : Fintype (V.Public R) := Fintype.ofEquiv _ (Routed.wordsEquiv (V.owners R) L.bitWidth L.supply)
    letI : Finite (V.Received R) := Finite.of_surjective _ (V.receive_surjective R)
    letI : Fintype (V.Received R) := Fintype.ofFinite _
    (∑ z : V.Public R, V.publicValue R bank z) =
      ∑ a : V.Received R, ∑ z : V.PublicFiber R (V.receivedRaw R a), V.publicValue R bank z.val := by
  let : Fintype (V.Public R) := Fintype.ofEquiv _ (Routed.wordsEquiv (V.owners R) L.bitWidth L.supply)
  let : Finite (V.Received R) := Finite.of_surjective _ (V.receive_surjective R)
  let : Fintype (V.Received R) := Fintype.ofFinite _
  refine (Fintype.sum_fiberwise (V.receive R) (V.publicValue R bank)).symm.trans ?_
  apply Finset.sum_congr rfl
  intro a _
  exact Fintype.sum_equiv (V.receivedFiberEquiv R a) _ _ (fun _ => rfl)

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorSignedCubeInputs

/-! # True signed-arena finite field lookup after the reconstructed physical team return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally FiniteEvaluator RoutingISA
open VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (u : Fin (R+1))
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (params : SignedTaskArena.Parameters)

local notation "ar" => planArena L R header profile cells cables maxRows stride
local notation "packet" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header ar)
local notation "single" => CubeArena.Layout.singleBank ar
local notation "fresh" => CubeArena.Layout.stop ar
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "number" => Fin.val ∘ V.owners R (Sigma.fst (Prod.fst raw))

/-- The field plan uses the same signed task layout, fixed scalar ID table and sparse
fragment reservation as the machine's length-only extension. -/
noncomputable def signedPlanArena (L : FieldPacketPlan N F) (R header profile cells cables maxRows stride : ℕ)
    (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
    (p : SignedTaskArena.Parameters) : SignedTaskArena.Layout :=
  ⟨planArena L R header profile cells cables maxRows stride,CubeDeck.entry table,p⟩

local notation "signed" => signedPlanArena L R header profile cells cables maxRows stride table params
local notation "f" => SignedTaskArena.Layout.lookupFrame signed (List.length (teamPairs V R raw u))
local notation "dst" => DiagonalTallyAllocation.AfterTasks.ids (SignedTaskArena.Layout.after signed)

/-- The exact lookup whose descriptor and reference outputs follow all fragment,
report and private call reservations in the signed evaluator. -/
noncomputable def signedInputs :=
  V.cubeInputs R raw u packet f rfl table fresh dst

local notation "Y" => signedInputs V R raw u header profile cells cables maxRows stride table params

set_option maxHeartbeats 1600000 in
/-- For an allocated signed layout every original lookup operand is in the
primary frame, the earlier packet/triple area, or the actual fixed field deck. -/
theorem signedRead_location (pub : Arg → Word w) {addr : ℕ} (read : CubePacket.ReadAt Y pub addr) :
    (∃ j ∈ CubePacket.frameWords, addr=(pub 0).val+j) ∨ (packet ≤ addr ∧ addr<(ar).cellBank) ∨
      (fresh ≤ addr ∧ addr<CubeConstants.arenaEnd fresh (CubeDeck.entry table)) := by
  let A := V.bankData R raw packet single
  have bounded : (V.teamPairs R raw u).length ≤ (ar).vertexCap :=
    (congrArg List.length (V.numbered_pairs R raw u)).symm ▸ CubeAllocation.team_count ar axis number u.val
  exact CubeAllocation.read_location_frame ar table f dst rfl A rfl bounded (V.teamVisit R raw packet u)
    (fun i => ⟨((V.teamPairs R raw u).get i).1,rfl⟩) D pub read

set_option maxHeartbeats 1600000 in
/-- Source readiness and all generated lookup addresses for the signed task windows,
including the physical fragment area preceding those windows. -/
theorem signed_cube_of_readback (pub : Arg → Word w) (initial mem : Memory w) (offsets control : ℕ)
    (read : CubeTriple.Readback (l := (ar).scanner (pub 0).val u.val (axis).val (ar).rowSelectorBits)
      (V.bankData R raw packet single) number (ar).powerBase (ar).vertexBase (ar).publicBase initial mem)
    (boot : CubeDeck.At table f fresh (readings initial))
    (frameWords : Frame.resident {f with count := readings initial ((pub 0).val+46)} (readings pub) (readings initial))
    (tableWord : readings initial ((pub 0).val+47) = CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply)
    (dstWord : readings initial ((pub 0).val+71) = dst)
    (primary : (pub 0).val+112 ≤ header) (fit : (signed).after.packed ≤ 2^w)
    (countRoom : (V.teamPairs R raw u).length ≤ params.report.vertices)
    (digits : argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ params.report.cubeWidth) :
    CubePacket.Prepared Y pub mem ∧ CubePacket.Sources Y ((signed).tasks u.val (pub 0).val offsets control) := by
  let A := V.bankData R raw packet single
  have length := congrArg List.length (V.numbered_pairs R raw u)
  have bounded : (V.teamPairs R raw u).length ≤ (ar).vertexCap := length.symm ▸ CubeAllocation.team_count ar axis number u.val
  have place : (ar).publicBase ≤ fresh := (ar).separated.2.2.2.1.trans ((Nat.le_add_right ..).trans (ar).separated.2.2.2.2.2)
  have triple := V.team_triples R raw u packet single (ar).vertexBase mem read.triples
  have views x (who : V.owners R raw.1.1 (x.row axis).1=u) := read.views x (congrArg Fin.val who)
  have deck := read.deck table f f fresh place boot
  have frame := read.resident f (pub := pub) rfl length.symm frameWords
  obtain ⟨frameRoom,deckRoom,tripleRoom,banks,rows,refs,word⟩ :=
    (signed).lookup_rooms A rfl bounded countRoom digits primary fit
  have ranges := (signed).lookup_sources u.val (pub 0).val offsets control A rfl bounded
  exact ⟨V.cubeInputs_original R raw u packet f rfl table fresh dst single deck frame triple views
    ((read.field 47 (by decide) (by decide)).trans tableWord) ((read.field 71 (by decide) (by decide)).trans dstWord)
    frameRoom deckRoom tripleRoom (fun j => banks ((V.teamPairs R raw u).get j).1) rows refs word,
    V.cubeInputs_sources R raw u packet f rfl table fresh dst _ ranges.1 ranges.2.1
      (fun j => ranges.2.2 ((V.teamPairs R raw u).get j).1)⟩

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end
