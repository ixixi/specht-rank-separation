module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0429B
public import OAI.Computability.BorderVNP.PlaneProof.S0454B
public import OAI.Computability.BorderVNP.PlaneProof.S0319
public import OAI.Computability.BorderVNP.PlaneProof.S0279
public import OAI.Computability.BorderVNP.PlaneProof.S0388
public import OAI.Computability.BorderVNP.PlaneProof.S0378
public import OAI.Computability.BorderVNP.PlaneProof.S0228
public import OAI.Computability.BorderVNP.PlaneProof.S0438
public import OAI.Computability.BorderVNP.PlaneProof.S0139

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorTaskCubeRun

/-! # Native task preparation retains the owned cube lookup

The finite report choices write their real bit banks. The ordinary task builder
reads that output, and the supplemental prepass uses the resulting descriptors.
Their joined trace consumes precisely the report choices and retains the field
cube data needed by the final private-return phase.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.TaskReadback

open VPVNP.BurstRAM RoutingISA CellPacket.Supplement DiagonalResidueRAM

variable {w n b h K s : ℕ} {F : Type*} [Fintype F]
variable (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
variable (Y : CubePacket.Inputs n b h K s F) (reports : Reports.Layout) (rows : List Reports.Row)
variable (tasks : TypedTaskBuilder.Layout) (supp : ℕ → Batch.Cell)
variable (count controls : ℕ)

/-- Real pointers, typed descriptor words and patch separations at the last
stage of task preparation. -/
structure Launch (pub : Arg → Word w) (tasks : TypedTaskBuilder.Layout) (supp : ℕ → Batch.Cell)
    (count controls : ℕ) (m : Memory w) : Prop where
  pointer : readings m ((pub 0).val+92)+11 < 2^w
  len : readings m ((pub 0).val+90)=count
  base : readings m ((pub 0).val+89)=tasks.tasks
  control : readings m (readings m ((pub 0).val+92)+11)=controls
  taskRoom : tasks.tasks+7*count ≤ 2^w
  controlRoom : controls+4*count ≤ 2^w
  stored : ∀ i<count, Batch.Stored (supp i) tasks.tasks controls i m ∧ Batch.Room (supp i) w
  apart : ∀ j<count, ∀ k<j, ∀ a ∈ (supp j).sources tasks.tasks controls j, (supp k).Outside a

/-- Starting with actual report headers and true sorted task operands, the three
stages have a unique run for the supplied guess string. Its actual splice
input contains the published tasks on the original report image. The final RAM retains
the full cube operands at the original addresses. -/
theorem run_image {packet cell deck stop : ℕ} (placed : Placement pub Y reports rows tasks supp count packet cell deck stop)
    (bank : Bank w) (m : Memory w) (original : CubePacket.Prepared Y pub m)
    (ptr : (pub 0).val=reports.frame) (seed : reports.Seed rows.length (readings m))
    (frame : reports.frame+92 < 2^w) (control : reports.control+27 < 2^w) (headers : reports.headers+6*rows.length < 2^w)
    (inputs : Reports.Inputs reports w rows reports.headers (readings m))
    (fields : tasks.Fields (Reports.image reports rows (readings m)))
    (room : tasks.Room (Reports.image reports rows (readings m)) w)
    (launch : ∀ mt : Memory w, readings mt=tasks.published (Reports.image reports rows (readings m)) →
      Launch pub tasks supp count controls mt) :
    ∃ es t mt, Runs pub mac prepareTasks bank m es t mt ∧
      es.flatMap TeamRAM.Event.choices=rows.flatMap Reports.Row.bits ∧
      traceCost es ≤ Reports.setup.slots+Reports.ticks rows+TypedTaskBuilder.setup.slots+
        tasks.cells*(TypedTaskBuilder.body.slots+1)+19+62*count ∧
      CubePacket.Prepared Y pub mt ∧
      (∃ two : Memory w, readings two=tasks.published (Reports.image reports rows (readings m)) ∧
        mt=Batch.written two supp count) ∧
      ∀ fs u mu, Runs pub mac prepareTasks bank m fs u mu → fs.flatMap TeamRAM.Event.choices=rows.flatMap Reports.Row.bits →
        fs=es ∧ u=t ∧ mu=mt := by
  obtain ⟨«as»,z,one,first,trace,cost₁,writes⟩ := Reports.prepare_run pub mac bank m reports rows ptr seed frame control headers inputs
  obtain ⟨bs,v,two,second,published,cost₂,clean₂,_⟩ := TypedTaskBuilder.native_program pub mac z one tasks placed.frame.symm
    (writes ▸ fields) (writes ▸ room)
  obtain ⟨hp,hn,hb,hc,ht,hr,stored,apart⟩ := launch two (published.trans (congrArg tasks.published writes))
  obtain ⟨cs,t,third,cost₃,clean₃,_⟩ := Batch.entry_run (pub := pub) (mac := mac) v two supp (ptr ▸ frame)
    hp hn hb hc ht hr stored apart
  have native : Runs pub mac prepareTasks bank m («as»++(bs++cs)) t (Batch.written two supp count) := first.seq (second.seq third)
  have choices : («as»++(bs++cs)).flatMap TeamRAM.Event.choices=rows.flatMap Reports.Row.bits := by
    rw [List.flatMap_append,List.flatMap_append,trace.2.1,
      List.flatMap_eq_nil_iff.mpr (fun e h => (clean₂ e h).1),List.flatMap_eq_nil_iff.mpr (fun e h => (clean₃ e h).1)]
    simp
  refine ⟨_,_,_,native,choices,?_,prepared pub Y placed original writes published,⟨two,published.trans (congrArg tasks.published writes),rfl⟩,?_⟩
  · rw [show traceCost («as»++(bs++cs))=traceCost «as»+traceCost (bs++cs) from VPVNP.RAMBuckets.cost_append ..,
      show traceCost (bs++cs)=traceCost bs+traceCost cs from VPVNP.RAMBuckets.cost_append ..]
    omega
  · intro fs u mu other same
    exact unique_returns (c:=prepareTasks) (prepareTasks.program_tag_native (by decide)) other native (tail:=[]) (tail':=[]) (by simpa using same.trans choices.symm)

/-- Starting with actual report headers and true sorted task operands, the three
stages have a unique run for the supplied guess string. The final RAM retains
the full cube operands at the original addresses. -/
theorem run {packet cell deck stop : ℕ} (placed : Placement pub Y reports rows tasks supp count packet cell deck stop)
    (bank : Bank w) (m : Memory w) (original : CubePacket.Prepared Y pub m)
    (ptr : (pub 0).val=reports.frame) (seed : reports.Seed rows.length (readings m))
    (frame : reports.frame+92 < 2^w) (control : reports.control+27 < 2^w) (headers : reports.headers+6*rows.length < 2^w)
    (inputs : Reports.Inputs reports w rows reports.headers (readings m))
    (fields : tasks.Fields (Reports.image reports rows (readings m)))
    (room : tasks.Room (Reports.image reports rows (readings m)) w)
    (launch : ∀ mt : Memory w, readings mt=tasks.published (Reports.image reports rows (readings m)) →
      Launch pub tasks supp count controls mt) :
    ∃ es t mt, Runs pub mac prepareTasks bank m es t mt ∧
      es.flatMap TeamRAM.Event.choices=rows.flatMap Reports.Row.bits ∧
      traceCost es ≤ Reports.setup.slots+Reports.ticks rows+TypedTaskBuilder.setup.slots+
        tasks.cells*(TypedTaskBuilder.body.slots+1)+19+62*count ∧
      CubePacket.Prepared Y pub mt ∧
      ∀ fs u mu, Runs pub mac prepareTasks bank m fs u mu → fs.flatMap TeamRAM.Event.choices=rows.flatMap Reports.Row.bits →
        fs=es ∧ u=t ∧ mu=mt := by
  obtain ⟨es,t,mt,run,choices,cost,held,_,unique⟩ := run_image pub mac Y reports rows tasks supp count controls
    placed bank m original ptr seed frame control headers inputs fields room launch
  exact ⟨es,t,mt,run,choices,cost,held,unique⟩

end FiniteEvaluator.TaskReadback

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorProgramNative

/-! # Bounded native paths of the closed positive field evaluator

The preparatory paths run the actual pin, profile, layout, transmission, host
and report code. After each of those paths, the signed validator, scalar
readback and cube calls use the resulting shared memory and remaining clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins TeamContraction FiniteDiagonal
open BorderVNP.Cube BorderVNP.Cube.Tally
open scoped BigOperators Classical

variable {dim b h K d w : ℕ} {F : Type*} [Field F] [Fintype F]
variable (table : TableEntry dim b h K d → F)

/-- Source stages before the final typed task builder in the actual positive table. -/
noncomputable def preparationStages : List Code :=
  [preparePins, Evaluator.epochPlacement,
    .block [Packing.Directory.ISA.program,Evaluator.scheduleGroups dim (selectorWidth dim K h),Evaluator.route], openCells table]

/-- The exact preparatory source instructions up to the first cell call. -/
noncomputable def preparation : Code := (preparationStages table).foldr Code.seq prepareTasks

variable (pub : Arg → Word w) {L : Pins.Layout} (fields : ProcessorFields L) (f : BroadcastFrame)
variable (N : ℕ) (bank : Bank w) {pre hs : List (TeamRAM.Event w)} {post loaded : Bank w} {after mb : Memory w}
local notation "cfuel" => CompactMachine.nativeClock N
local notation "clib" => Cells.library F
local notation "cret" => Cells.terminals F
local notation "mac" => TeamSiteEvents.macros (w := w) clib cfuel

variable (startup : Runs pub (TeamSiteEvents.macros (Cells.library F) (CompactMachine.nativeClock N)) wideStartup bank (Evaluator.processorMemory fields w) pre post after)
variable (header : Runs pub (TeamSiteEvents.macros (Cells.library F) (CompactMachine.nativeClock N)) readBroadcast post after hs loaded mb)
variable (stable : f.Stable (readings loaded)) (high : (mb f.dst).val ≠ 0)
variable (ticks burst clock : ℕ) (fit : pre.length+hs.length+2 ≤ ticks)
local notation "startBank" => Function.update loaded 10 (mb f.dst)
local notation "remaining" => ticks-(pre.length+hs.length+2)
local notation "M" => Evaluator.processorMachine (program table) pub mac bank fields
local notation "Prefix" => Evaluator.BoundedReturns (preparation table) pub mac startBank mb remaining burst clock

include startup header stable high fit

/-- Each genuine bounded path of the closed positive-tag program corresponds to
one original preparation path and one original return of its field routines.
The emitted path retains the exact chronological tape and the product of the
two real field weights, including signed and field zero. -/
theorem program_positiveEquiv :
    ∃ E : (Σ x : Prefix, Evaluator.BoundedReturns privateReturns pub mac x.val.val.2.1 x.val.val.2.2
        (remaining-traceCost x.val.val.1) burst clock) ≃ NativePath M ticks burst clock, ∀ p,
      (E p).val = Evaluator.dispatchPrefix f mb pre hs ++ (p.1.val.val.1++p.2.val.val.1) ∧
      weight pub clib cret cfuel (program table) bank (E p).val =
        weight pub clib cret cfuel (preparation table) startBank p.1.val.val.1 *
          weight pub clib cret cfuel privateReturns p.1.val.val.2.1 p.2.val.val.1 := by
  obtain ⟨whole,hw⟩ := positive_weightedBodyEquiv pub clib cret cfuel (positive table) fields f bank
    startup header stable high (positive_returns table) ticks burst clock fit
  let join := chargedSeqEquiv pub (preparation table) privateReturns startBank mb remaining burst clock mac
  let bracket := reassociateEquiv pub mac (preparationStages table) prepareTasks privateReturns startBank mb remaining burst clock
  let internal := join.trans bracket.symm
  refine ⟨internal.trans whole,?_⟩
  rintro ⟨x,y⟩
  let path := internal ⟨x,y⟩
  have both := hw path
  refine ⟨both.1,both.2.trans ?_⟩
  exact (reassociate_weight pub clib cret cfuel (preparationStages table) prepareTasks privateReturns path.val.property).trans
    (weight_seq pub clib cret cfuel x.val.property y.val.property)

/-- The actual closed program on its positive physical tag. For every original
preparation path the cube operands reside in protected ranges at its exit,
and the evaluator preserves them across the sparse validator and report calls.
The final factor uses the very same cube table embedded in the code. -/
theorem program_positive_prepared (wide : 2*Fintype.card F<w) (privateFit : 2*Fintype.card F<cfuel)
    (oneWord : 1≤TeamScales.width N (1/2)) (words : TeamScales.width N (1/2) ≤ burst) (choices : N^25 ≤ clock) :
    letI := Fintype.ofFinite Prefix
    letI := Fintype.ofFinite (NativePath M ticks burst clock)
    ∀ (X : Prefix → Cells.Inputs F) (Y : Prefix → CubePacket.Inputs dim b h K d F),
      (∀ x : Prefix, let mem := x.val.val.2.2
        Cells.Prepared (X x) pub mem N ∧ CubePacket.Prepared (Y x) pub mem ∧
          CubePacket.Sources (Y x) (X x).layout ∧ (Y x).entry = table ∧
          (X x).validatorCost pub mem+(X x).scalarCost+(Y x).cost ≤ remaining-traceCost x.val.val.1) →
      (∑ p : NativePath M ticks burst clock, weight pub clib cret cfuel (program table) bank p.val) =
        ∑ x : Prefix, let mem := x.val.val.2.2
          let localFrame := CellDispatch.Frame.ofMemory pub mem
          weight pub clib cret cfuel (preparation table) startBank x.val.val.1 *
            (((((localFrame.ownedRows mem 0 localFrame.count).map (fun i => ((X x).cells i).weight)).prod : ℤ) : F) *
              (X x).outputs.prod * ∏ i, table (((Y x).visits i).entry (Y x).demand)) := by
  intro X Y prepared
  apply (positive_native_sum pub clib cret cfuel (positive table) fields f bank startup header stable high
    (positive_returns table) ticks burst clock fit).trans
  apply (reassociate_boundedWeight pub clib cret cfuel (preparationStages table) prepareTasks privateReturns startBank mb remaining burst clock).trans
  apply (boundedWeight_seq pub clib (preparation table) privateReturns startBank mb remaining burst clock cret cfuel).trans
  apply Finset.sum_congr rfl
  intro x _
  obtain ⟨cells,cube,ranges,deck,time⟩ := prepared x
  have afterCalls := CubePacket.Prepared.post (X x) cells (Y x) cube ranges
  have suffix := CellsCube.bounded_prepared (X x) (Y x) pub x.val.val.2.1 x.val.val.2.2 N _ _ _ cells afterCalls
    wide privateFit oneWord time words choices
  apply congrArg (weight pub clib cret cfuel (preparation table) startBank x.val.val.1 * ·)
  simpa only [privateReturns,CellsCube.code,CubePacket.Inputs.scalar,deck] using suffix

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorSparseProgram

/-! # Closed finite-field evaluator with the real sparse exterior encoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally

variable {n b h K s : ℕ} {F : Type*} [Fintype F]

/-- The finite count guesser writes the real uncompressed chronological
report tail. Fragment collection and bucketing preserve occupied intervals.
After the typed task and supplemental geometry are installed, the sparse
encoder appends those true report bits to the compressed prefix and writes
the physical byte address and length consumed by slot zero. -/
def prepareSparseTasks : Code := .block [prepareReports,FragmentRows.program,FragmentBucket.program,
  TypedTaskBuilder.program,CellPacket.Supplement.Batch.entry,SparseExterior.prepare]

/-- The public task preparation matching the physical private decoder.
The sparse driver and every public instruction are fixed independently
of the site-dependent interval list. -/
def prepareTasksFor : Cells.Codec → Code
  | .dense => prepareTasks
  | .sparse _ => prepareSparseTasks

/-- True continuation after publication of the seven-word demands. -/
noncomputable def afterPublicationFor (table : TableEntry n b h K s → F) (codec : Cells.Codec) : Code := .seq
  (.seq (Evaluator.scheduleGroups n (selectorWidth n K h)) Evaluator.route)
  (.seq (openCells table) (.seq (prepareTasksFor codec) privateReturns))

/-- True continuation after the private history programs are placed. -/
noncomputable def afterPlacementFor (table : TableEntry n b h K s → F) (codec : Cells.Codec) : Code := .seq
  (.block [Packing.Directory.ISA.program,Evaluator.scheduleGroups n (selectorWidth n K h),Evaluator.route])
  (.seq (openCells table) (.seq (prepareTasksFor codec) privateReturns))

/-- Positive branch on the physically matched exterior encoding. -/
noncomputable def positiveFor (table : TableEntry n b h K s → F) (codec : Cells.Codec) : Code :=
  .seq preparePins (.seq Evaluator.epochPlacement (afterPlacementFor table codec))

/-- Concrete finite program, including its actual wide startup, branch
dispatch, native fragment producer, sparse packet encoder and field calls. -/
noncomputable def programFor (table : TableEntry n b h K s → F) (codec : Cells.Codec) : Code :=
  FiniteDiagonal.dispatchTable FiniteDiagonal.wideStartup (positiveFor table codec)

/-- The one sparse physical evaluator for all authentic interval data. -/
noncomputable def sparseProgram (table : TableEntry n b h K s → F) : Code :=
  programFor table (.sparse fun _ => ⟨0,[],[]⟩)

/-- Sparse metadata are used by the word-correctness proof only; the
assembled native code is identical for every legal private payload. -/
theorem sparseProgram_eq (table : TableEntry n b h K s → F) (fields : ℕ → SparseExterior.Field) :
    programFor table (.sparse fields) = sparseProgram table := rfl

/-- Every positive instruction of the real sparse program returns to the
common dispatcher. -/
theorem positiveFor_returns (table : TableEntry n b h K s → F) (codec : Cells.Codec) :
    (positiveFor table codec).withoutAccept = true := by
  cases codec with
  | dense => exact positive_returns table
  | sparse fields =>
    have sparse : prepareSparseTasks.withoutAccept = true := by decide
    have dense : prepareTasks.withoutAccept = true := by decide
    simpa only [positiveFor,afterPlacementFor,prepareTasksFor,positive,afterPlacement,Code.withoutAccept,sparse,dense]
      using positive_returns table

/-- Actual chronological execution on this table uses exactly the events
and choice blocks of its corresponding positive or unit branch. -/
theorem programFor_execute_iff (table : TableEntry n b h K s → F) (codec : Cells.Codec) {w : ℕ}
    {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {bank : Bank w} {m bits es} :
    TeamRAM.execute ((programFor table codec).program.fetch pub macros) ⟨0,bank⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros (programFor table codec) bank m es t mt) ∧ es.map TeamRAM.Event.choices=bits :=
  Code.execute_iff_runs (FiniteDiagonal.dispatchTable_withoutAccept
    (by decide : FiniteDiagonal.wideStartup.withoutAccept=true) (positiveFor_returns table codec))

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeJointDictionary

/-! # Equivalence between complete owned-group return tuples and private assignments

The shared row words are fixed first. The actual choices of every physical
team then determine exactly one routed assignment, and each assignment is
executed by precisely one tuple of returning native histories within the real
per-team tick bounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Scatter
open VPVNP.BurstRAM RoutingISA RoutingISA.Owned DiagonalResidueRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0444 (owned_native)
open scoped Classical

variable {w n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Team]
variable {axis : Fin (n+1)} {select : Packet n d blocks → Selector n K h} {owner : Fin d → Team}

variable (code : Team ↪ ℕ) (layout : Team → TeamRowPrepare.Layout)
variable (packet single power base stop actual claimed : Team → ℕ)
variable (rows : Sym2 (Fin d) → Fin (n+1) → ℕ) (pub : Team → Arg → Word w)
variable (mac : Team → TeamOpcode.Macros w 8) (initialRegs : Team → Bank w) (initial : Team → Memory w)
variable (observed : Assignment.Choices b s select axis owner)

local notation "encoding" => nativeWordsEquiv b s select axis owner

/-- Assignment fiber for the observed common crossing suffixes. -/
abbrev Fiber := {f : Assignment.Choices b s select axis owner // (encoding f).1=(encoding observed).1}

/-- A complete tuple of actual native returns, retaining each team's
chronology, final bank and final memory. -/
abbrev Histories (n b h K s : ℕ) := (t : Team) →
  Evaluator.Returns (ownedGroups n b h K s) (pub t) (mac t) (initialRegs t) (initial t)

/-- The authenticated length-only setup and the actual common rows give the
full field-diagonal branch dictionary at the owned-group stage. Each private
assignment has its exact native tape, final lookup data and measured clock. -/
theorem assignment_dictionary
    (setup : ∀ t, PhysicalSetup (l := teamLayout layout code d t) (Assignment.bankData observed (packet t) (single t))
      (code ∘ owner) (power t) (base t) (stop t) (actual t) (claimed t) rows (pub t) (initial t)) :
    ∃ E : Fiber observed ≃ Histories pub mac initialRegs initial n b h K s, ∀ f t,
      let L := teamLayout layout code d t
      let a := Assignment.bankData f.val (packet t) (single t)
      let out := E f t
      TraceOK out.val.1 (((encoding f.val).2 t).val) out.val.1.length ∧
        traceCost out.val.1 ≤ 4+(ticks L (wordOwner (code ∘ owner)) (physicalCostAt L blocks b h K s axis)+11) ∧
        Readback (l := L) a (code ∘ owner) (power t) (base t) (stop t) (initial t) out.val.2.2 := by
  let Y := Histories pub mac initialRegs initial n b h K s
  have one (f : Fiber observed) (t : Team) :
      ∃ y : Evaluator.Returns (ownedGroups n b h K s) (pub t) (mac t) (initialRegs t) (initial t),
        let L := teamLayout layout code d t
        TraceOK y.val.1 (((encoding f.val).2 t).val) y.val.1.length ∧
          traceCost y.val.1 ≤ 4+(ticks L (wordOwner (code ∘ owner)) (physicalCostAt L blocks b h K s axis)+11) ∧
          Readback (l := L) (Assignment.bankData f.val (packet t) (single t)) (code ∘ owner) (power t) (base t) (stop t) (initial t) y.val.2.2 := by
    let L := teamLayout layout code d t
    have P := setup_assignment (l := L) code (packet t) (single t) (power t) (base t) (stop t) (actual t)
      (claimed t) rows (pub t) (initial t) (setup t) f.property
    obtain ⟨es,u,mu,run,ok,cost,read⟩ := native_run P (mac t) (initialRegs t)
    have tape := nativeWordsEquiv_teamRows code f.val t L rfl rfl (packet t) (single t)
    exact ⟨⟨(es,u,mu),run⟩,tape.symm ▸ ok,cost,read⟩
  choose send property using one
  have inj : Function.Injective send := by
    intro f g e
    apply Subtype.ext
    apply (encoding).injective
    apply Prod.ext (f.property.trans g.property.symm)
    funext t
    apply Subtype.ext
    have same := congrArg (fun z : Y => (z t).val.1.flatMap TeamRAM.Event.choices) e
    exact (property f t).1.2.1.symm.trans (same.trans (property g t).1.2.1)
  have onto : Function.Surjective send := by
    intro y
    obtain ⟨f,⟨common,scripts⟩,_⟩ := unique_assignment code layout packet single power base stop actual claimed rows pub mac
      initialRegs initial (fun t => (y t).val.1) (fun t => (y t).val.2.1) (fun t => (y t).val.2.2) observed setup (fun t => (y t).property)
    let a : Fiber observed := ⟨f,common⟩
    refine ⟨a,funext fun t => ?_⟩
    have word := (property a t).1.2.1.trans (scripts t).1
    obtain ⟨es,reg,mem⟩ := unique_returns ((ownedGroups n b h K s).program_tag_native (owned_native ..))
      (send a t).property (y t).property (congrArg (· ++ []) word)
    exact Subtype.ext (Prod.ext es (Prod.ext reg mem))
  exact ⟨Equiv.ofBijective send ⟨inj,onto⟩,property⟩

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI

end
