module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0458B
public import OAI.Computability.BorderVNP.PlaneProof.S0434
public import OAI.Computability.BorderVNP.PlaneProof.S0428
public import OAI.Computability.BorderVNP.PlaneProof.S0461
public import OAI.Computability.BorderVNP.PlaneProof.S0429B
public import OAI.Computability.BorderVNP.PlaneProof.S0139
public import OAI.Computability.BorderVNP.PlaneProof.S0444
public import OAI.Computability.BorderVNP.PlaneProof.S0320
public import OAI.Computability.BorderVNP.PlaneProof.S0416

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorSignedCubeAllocation

/-! # Field lookup addresses in the signed evaluator's physical allocation

Its task and lookup buffers follow the full compressed-fragment allocation,
the report metadata and the actual private task windows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks
open FiniteEvaluator VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyPacketEmit
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0390 (packet_end_le)

/-- The field lookup frame at the actual post-fragment task pointers. -/
noncomputable def Layout.lookupFrame (l : Layout) (count : ℕ) : Frame :=
  ⟨count,l.cube.vertexBase,l.cube.stop+2,l.after.lookupRefs,l.after.lookupRows,l.cube.stop,l.cube.stop+1,
    argumentWidth l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s,Fintype.card (Vertex (l.cube.n+1))⟩

variable (l : Layout)

private theorem lookup_order : l.cube.header.header ≤ l.cube.header.packetBase ∧
    l.cube.header.packetBase ≤ l.cube.packetEnd ∧ l.cube.packetEnd ≤ l.cube.vertexBase ∧
    l.cube.publicBase ≤ l.cube.stop ∧ l.cube.stop ≤ CubeConstants.arenaEnd l.cube.stop l.id ∧
    CubeConstants.arenaEnd l.cube.stop l.id ≤ l.before.limit ∧ l.before.limit ≤ l.after.start := by
  have parts := l.cube.separated
  have before : l.before.start ≤ l.before.limit := by rw [BeforeTasks.footprint]; omega
  refine ⟨?_,Nat.le_add_right ..,?_,parts.2.2.2.1.trans ((Nat.le_add_right ..).trans parts.2.2.2.2.2),
    ?_,l.constants_le_before.trans before,?_⟩
  · unfold CubeHeaderInstall.Inputs.packetBase; omega
  · apply le_trans _ parts.2.1
    unfold CubeArena.Layout.singleBank
    omega
  · unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  · dsimp only [Layout.after,TypedTaskBuilder.Layout.windowsEnd]; omega

/-- The live triples and all packet payloads are below the installed field deck. The
real fragment area, report metadata and private tasks then separate that deck from
the actual generated descriptor, reference and ID arrays. -/
theorem Layout.lookup_rooms {w base count : ℕ}
    (A : Data l.cube.n l.cube.header.d l.cube.header.blocks l.cube.b l.cube.h l.cube.K l.cube.s)
    (placed : A.packetBase = l.cube.header.packetBase) (tripleCap : count ≤ l.cube.vertexCap)
    (reportCap : count ≤ l.p.report.vertices) (digits : argumentWidth l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s ≤ l.p.report.cubeWidth)
    (primary : base+112 ≤ l.cube.header.header) (fit : l.after.packed ≤ 2^w) :
    let f := l.lookupFrame count
    base+112 ≤ l.cube.stop ∧ CubeConstants.arenaEnd l.cube.stop l.id ≤ f.descriptors ∧
      f.triples+3*f.count ≤ f.descriptors ∧
      (∀ p, A.packetAddr p+bankWidth l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s ≤ f.descriptors) ∧
      f.descriptors+2*f.count ≤ f.refs ∧ f.refs+f.count*f.width ≤ l.after.ids ∧ l.after.ids+f.count < 2^w := by
  intro f
  obtain ⟨head,pack,ends,pub,deck,limit,tasks⟩ := lookup_order l
  have high : l.cube.vertexBase+3*count ≤ l.cube.publicBase := Nat.add_le_add_left (Nat.mul_le_mul_left 3 tripleCap) _
  have verts : l.cube.vertexBase ≤ l.cube.publicBase := Nat.le_add_right ..
  have cap : count ≤ l.after.bound.vertices := reportCap
  have separate := l.after.lookup_separated cap
  have space : f.refs+count*f.width ≤ f.refs+count*l.after.bound.cubeWidth :=
    Nat.add_le_add_left (Nat.mul_le_mul_left count digits) _
  change base+112 ≤ l.cube.stop ∧ CubeConstants.arenaEnd l.cube.stop l.id ≤ l.after.start ∧
    l.cube.vertexBase+3*count ≤ l.after.start ∧ (∀ p, A.packetAddr p+_ ≤ l.after.start) ∧ _ ∧ _ ∧ _
  refine ⟨by omega,by omega,by omega,?_,separate.1,space.trans separate.2.1,separate.2.2.1.trans_le fit⟩
  intro p
  have bound := packet_end_le A p
  rw [placed] at bound
  change A.packetAddr p+_ ≤ l.cube.packetEnd at bound
  omega

/-- All lookup inputs precede the genuine signed team's call and task outputs. -/
theorem Layout.lookup_sources {count : ℕ} (team frame offsets control : ℕ)
    (A : Data l.cube.n l.cube.header.d l.cube.header.blocks l.cube.b l.cube.h l.cube.K l.cube.s)
    (placed : A.packetBase = l.cube.header.packetBase) (cap : count ≤ l.cube.vertexCap) :
    let t := l.tasks team frame offsets control
    let endDeck := CubeConstants.arenaEnd l.cube.stop l.id
    t.SourceRange l.cube.stop (endDeck-l.cube.stop) ∧ t.SourceRange l.cube.vertexBase (3*count) ∧
      ∀ p, t.SourceRange (A.packetAddr p) (bankWidth l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s) := by
  intro t endDeck
  obtain ⟨_,_,ends,pub,deck,limit,_⟩ := lookup_order l
  have bound : l.cube.vertexBase+3*count ≤ l.cube.publicBase := Nat.add_le_add_left (Nat.mul_le_mul_left 3 cap) _
  have keep (base len : ℕ) (low : base+len ≤ l.before.limit) : t.SourceRange base len :=
    ⟨low.trans (by dsimp [t,Layout.tasks,TypedTaskBuilder.Layout.windows]; omega),.inl low⟩
  refine ⟨keep _ _ (by dsimp only [endDeck]; omega),keep _ _ (by omega),fun p => keep _ _ ?_⟩
  have packet := packet_end_le A p
  rw [placed] at packet
  change A.packetAddr p+_ ≤ l.cube.packetEnd at packet
  omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorTaskCubeChoices

/-! # Exact report tapes of the complete physical task preparation

Every report bit string of the public length yields one complete preparatory
history. Every actual returning history yields its own unique bit string and
the same protected cube operands, including at an empty report directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.TaskReadback

open VPVNP.BurstRAM RoutingISA CellPacket.Supplement DiagonalResidueRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0429B (shape rebit_inputs bits_rebit shape_ticks)

variable {w n b h K s : ℕ} {F : Type*} [Fintype F]
variable (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
variable (Y : CubePacket.Inputs n b h K s F) (reports : Reports.Layout) (rows : List Reports.Row)
variable (tasks : TypedTaskBuilder.Layout) (supp : ℕ → Batch.Cell) (count controls : ℕ)

/-- The complete true guess stream for one native owned-report directory. -/
abbrev ReportTape (rows : List Reports.Row) := {bs : List Bool // bs.length=Reports.capacity rows}

omit [Fintype F] in
/-- Replacing report values by any stream of the genuine public length preserves
the addresses, stored lengths, and all patch separations. -/
theorem Placement.rebit {packet cell deck stop : ℕ}
    (placed : Placement pub Y reports rows tasks supp count packet cell deck stop) (t : ReportTape rows) :
    Placement pub Y reports (Reports.rebit rows t.val) tasks supp count packet cell deck stop := by
  refine ⟨placed.frame,placed.ordered,placed.operands,placed.reportCounts,?_,placed.outputs,placed.patch⟩
  intro r hr
  obtain ⟨j,eq⟩ := List.get_of_mem hr
  let k : Fin rows.length := Fin.cast (Reports.rebit_length rows t.val) j
  obtain ⟨_,base,can,len⟩ := shape rows t.val t.property.symm.le k
  have old := placed.reportBits (rows.get k) (List.get_mem rows k)
  rw [← eq]
  change cell ≤ (Reports.rebit rows t.val)[k.val].base+(Reports.rebit rows t.val)[k.val].canonical ∧
    (Reports.rebit rows t.val)[k.val].base+(Reports.rebit rows t.val)[k.val].canonical+(Reports.rebit rows t.val)[k.val].bits.length ≤ deck
  simpa only [← base,← can,← len,Reports.Row.start,List.get_eq_getElem,Fin.getElem_fin] using old

variable (bank : Bank w) (m : Memory w)

/-- Source headers, arithmetic bounds and true supplemental sources before
executing any particular report choices. -/
structure Setup (pub : Arg → Word w) (m : Memory w) (reports : Reports.Layout) (rows : List Reports.Row)
    (tasks : TypedTaskBuilder.Layout) (supp : ℕ → Batch.Cell) (count controls : ℕ) : Prop where
  ptr : (pub 0).val=reports.frame
  seed : reports.Seed rows.length (readings m)
  frame : reports.frame+92 < 2^w
  control : reports.control+27 < 2^w
  endHeaders : reports.headers+6*rows.length < 2^w
  headers : ∀ i : Fin rows.length, rows[i].Stored (reports.headers+6*i.val) (readings m)
  rooms : ∀ i : Fin rows.length, rows[i].Fits reports w (reports.headers+6*i.val)
  apart : ∀ i j : Fin rows.length, i<j → ∀ k : Fin 3, rows[i].Outside reports (reports.headers+6*j.val+k.val)
  typed : ∀ t : ReportTape rows, let first := Reports.image reports (Reports.rebit rows t.val) (readings m)
    tasks.Fields first ∧ tasks.Room first w ∧ ∀ mt : Memory w, readings mt=tasks.published first → Launch pub tasks supp count controls mt

variable (start : Setup pub m reports rows tasks supp count controls)
local notation "Hist" => Evaluator.Returns prepareTasks pub mac bank m

include start in
/-- Every returning task program has the declared number of guesses, regardless
of their values or the recorded register and memory endpoint. -/
theorem choices_length (x : Hist) : (x.val.1.flatMap TeamRAM.Event.choices).length=Reports.capacity rows := by
  obtain ⟨u,mu,«as»,bs,eq,first,tail⟩ := Runs.seq_iff.mp x.property
  have read := Reports.prepare_cover pub mac bank m reports rows start.ptr start.seed start.frame start.control start.endHeaders
    start.headers start.rooms start.apart first
  have clean := tail.unsigned_events (by decide : (Code.seq TypedTaskBuilder.program Batch.entry).unsigned=true)
  rw [eq,List.flatMap_append,List.flatMap_eq_nil_iff.mpr (fun e he => (clean e he).1),List.append_nil]
  exact read.1

variable {packet cell deck stop : ℕ} (placed : Placement pub Y reports rows tasks supp count packet cell deck stop)
variable (original : CubePacket.Prepared Y pub m)

local notation "ticks" => Reports.setup.slots+Reports.ticks rows+TypedTaskBuilder.setup.slots+
  tasks.cells*(TypedTaskBuilder.body.slots+1)+19+62*count

include start placed original in
/-- The observed flattened report tape is a bijection, and every actual
preparation endpoint satisfies the cube lookup and the native clock. -/
theorem return_equiv :
    ∃ E : Hist ≃ ReportTape rows, ∀ x : Hist, (E x).val=x.val.1.flatMap TeamRAM.Event.choices ∧
      CubePacket.Prepared Y pub x.val.2.2 ∧ traceCost x.val.1 ≤ ticks := by
  let read (x : Hist) : ReportTape rows := ⟨_,choices_length pub mac reports rows tasks supp count controls bank m start x⟩
  have inject : Function.Injective read := by
    intro x y eq
    have tapes : x.val.1.flatMap TeamRAM.Event.choices=y.val.1.flatMap TeamRAM.Event.choices := congrArg Subtype.val eq
    obtain ⟨h1,h2,h3⟩ := unique_returns (c:=prepareTasks) (prepareTasks.program_tag_native (by decide)) x.property y.property
      (tail:=[]) (tail':=[]) (by simpa using tapes)
    exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))
  have existsRun (t : ReportTape rows) : ∃ x : Hist, read x=t ∧ CubePacket.Prepared Y pub x.val.2.2 ∧ traceCost x.val.1 ≤ ticks := by
    obtain ⟨fields,room,launch⟩ := start.typed t
    have data := rebit_inputs reports reports.headers rows (readings m) t.val t.property.symm.le start.headers start.rooms start.apart
    obtain ⟨es,z,mz,r,bs,hc,cube,_⟩ := run pub mac Y reports (Reports.rebit rows t.val) tasks supp count controls
      (placed.rebit pub Y reports rows tasks supp count t) bank m original start.ptr
      ((Reports.rebit_length rows t.val) ▸ start.seed) start.frame start.control
      ((Reports.rebit_length rows t.val) ▸ start.endHeaders) data fields room launch
    refine ⟨⟨⟨es,z,mz⟩,r⟩,Subtype.ext ?_,cube,?_⟩
    · change es.flatMap TeamRAM.Event.choices=t.val
      rw [bs,bits_rebit,List.take_of_length_le t.property.le]
    · simpa only [shape_ticks t.property.symm.le] using hc
  refine ⟨Equiv.ofBijective read ⟨inject,fun t => (existsRun t).imp (fun _ h => h.1)⟩,fun x => ⟨rfl,?_⟩⟩
  obtain ⟨y,same,done⟩ := existsRun (read x)
  exact inject same ▸ done

end FiniteEvaluator.TaskReadback

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorPreparationWeight

/-! # Field weights of the real preparation paths

Each accepted sequence of public reads, routing choices, packet scatters and
report guesses contributes a unit before the private calls. The proof follows
the actual instruction counter and registers, including every binary choice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamRAM FieldProcessor BorderVNP.Cube BorderVNP.Cube.Tally
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0444 (groups_native owned_native)

variable {F : Type*} {dim b h K d w p r m g a k : ℕ} {Q Γ : Type}

private theorem native_sign (action : CallAction w (PrivateRAM.LogConfig w p r))
    {bits old t sg} (step : (TeamOpcode.nativeAction action).advance bits old = some (t,sg)) :
    sg=.plus := by
  cases action with
  | finish v => cases v <;> contradiction
  | reject => contradiction
  | _ =>
    cases bits with
    | nil => cases old with
      | nil => simp_all [TeamOpcode.nativeAction,Instr.advance]
      | cons x xs => cases xs <;> simp_all [TeamOpcode.nativeAction,Instr.advance]
    | cons bit bs => cases bs <;> cases old <;> simp_all [TeamOpcode.nativeAction,Instr.advance]

private theorem path_native [Field F] (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → TeamSite.Macro Q Γ m g) (ret : Returns Q Γ F m a) (fuel : ℕ)
    (tags : ∀ pc, P.tag pc=.native) (s : TeamOpcode.State w p r) (es : List (TeamRAM.Event w))
    (valid : Local (P.fetch pub (TeamSiteEvents.macros lib fuel)) s es) :
    pathProduct P pub lib ret fuel s es = 1 := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨_,next,advance,rest⟩ := valid
    have hp : e.sign=.plus := by
      have step := advance
      simp only [TeamOpcode.Program.fetch,tags] at step
      split at step
      · exact native_sign _ step
      · cases step
    have factor : eventWeight lib ret fuel (TeamOpcode.prepare P pub s).1 e=1 := by
      simp only [TeamOpcode.prepare,tags]
      split <;> simp [eventWeight,hp,Sign.value]
    simpa only [pathProduct,foldEvents,advance,factor,one_mul] using ih next rest

/-- All physical paths in a program compiled entirely to ordinary native tags
have field weight one, with the complete original choice and probe chronology. -/
theorem weight_native [Field F] (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
    (ret : Returns Q Γ F m 8) (fuel : ℕ) {c s mem es t mt}
    (run : Runs pub (TeamSiteEvents.macros lib fuel) c s mem es t mt) (native : c.nativeOnly=true) :
    weight pub lib ret fuel c s es=1 :=
  path_native _ _ _ _ _ (c.program_tag_native native) _ _ (execute_spec run.execute).1

/-- Every instruction in the assembled field evaluator preceding its validators
and field-return calls has an ordinary native opcode. -/
theorem preparation_nativeOnly [Fintype F] (table : TableEntry dim b h K d → F) :
    (preparation table).nativeOnly=true := by
  have constants := (CubeConstants.install (fun e => CubeWord.encode (table e))).nativeOnly_of_unsigned
    (CubeConstants.install_unsigned _).1
  simp only [preparation,preparationStages,List.foldr,openCells,Code.block,Code.nativeOnly,constants,groups_native,owned_native,
    show preparePins.nativeOnly=true by decide,show Evaluator.epochPlacement.nativeOnly=true by decide,
    show Packing.Directory.ISA.program.nativeOnly=true by decide,show Evaluator.route.nativeOnly=true by decide,
    show Padding.verify.nativeOnly=true by decide,show HostScatter.program.nativeOnly=true by decide,
    show Packing.BundleDirectory.program.nativeOnly=true by decide,show CellControlRows.program.nativeOnly=true by decide,
    show prepareTasks.nativeOnly=true by decide,Bool.and_self]

/-- The authentic positive-branch prefix contributes one and each of its events
costs at most one binary choice and zero extra word probes. -/
theorem preparation_weight [Field F] [Fintype F] (table : TableEntry dim b h K d → F)
    (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : Returns Q Γ F m 8) (fuel : ℕ)
    {s mem es t mt} (run : Runs pub (TeamSiteEvents.macros lib fuel) (preparation table) s mem es t mt) :
    weight pub lib ret fuel (preparation table) s es=1 ∧ TeamContraction.Within (traceCost es) 0 1 es :=
  ⟨weight_native pub lib ret fuel run (preparation_nativeOnly table),run.nativeOnly_limits (preparation_nativeOnly table)⟩

open RoutingISA.Pins TeamContraction FiniteDiagonal
open scoped BigOperators Classical

variable [Field F] [Fintype F] (table : TableEntry dim b h K d → F)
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

/-- Every true bounded preparation history contributes the field values of its
owned validators, its scalar count readback, and the table entries selected by
its actual cube visits. -/
theorem program_positive_factors (wide : 2*Fintype.card F<w) (privateFit : 2*Fintype.card F<cfuel)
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
          ((((localFrame.ownedRows mem 0 localFrame.count).map (fun i => ((X x).cells i).weight)).prod : ℤ) : F) *
              (X x).outputs.prod * ∏ i, table (((Y x).visits i).entry (Y x).demand) := by
  intro X Y prepared
  apply (program_positive_prepared table pub fields f N bank startup header stable high ticks burst clock fit
    wide privateFit oneWord words choices X Y prepared).trans
  apply Finset.sum_congr rfl
  intro x _
  rw [(preparation_weight table pub clib cret cfuel x.val.property).1,one_mul]

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeRawDictionary

/-! # Routed finite-field cube terms and complete native return tuples

The flat cell work, selectors and common crossing suffixes are fixed. Varying
the private packet/singleton assignment runs through exactly the true team
histories. Their addressed cube entries multiply to the factor in the opened
field path, including for zero-valued entries and empty local directories.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open Padding.Banks FiniteEvaluator RoutingISA VPVNP.BurstRAM
open scoped Classical BigOperators

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)

/-- Replace the distributed private fiber in the concrete raw path while
retaining the original selected tuple, observed common words and flat cell work. -/
def withPrivate (f : CubeTriple.Fiber raw.1.2) : V.Raw R := (⟨raw.1.1,f.val⟩,raw.2)

variable (layout : Fin (R+1) → TeamRowPrepare.Layout)
variable (packet single power base stop actual claimed : Fin (R+1) → ℕ)
variable (rows : Sym2 (Fin L.alphabet) → Fin (L.dimension+1) → ℕ) (pub : Fin (R+1) → Arg → Word w)
variable (mac : Fin (R+1) → TeamOpcode.Macros w 8) (initialRegs : Fin (R+1) → Bank w) (initial : Fin (R+1) → Memory w)

local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "teamOwner" => V.owners R (Sigma.fst (Prod.fst raw))
local notation "number" => Fin.val ∘ teamOwner
local notation "scan" => CubeTriple.teamLayout layout (Fin.valEmbedding : Fin (R+1) ↪ ℕ) L.alphabet
local notation "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis teamOwner

/-- On the actual observed public setup the field path's private payload fiber
is in bijection with all returning owned-group histories, retaining each
physical address, incident bank word, selected cube factor, and measured bound. -/
theorem native_owned_dictionary
    (setup : ∀ t, TeamRows.PhysicalSetup (l := scan t) (V.bankData R raw (packet t) (single t)) number
      (power t) (base t) (stop t) (actual t) (claimed t) rows (pub t) (initial t)) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ CubeTriple.Histories pub mac initialRegs initial L.dimension L.bitWidth L.copies L.alternatives L.supply,
      ∀ f, let next := V.withPrivate R raw f
        ((∀ t, let out := E f t
          let A := V.bankData R next (packet t) (single t)
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 t).val) out.val.1.length ∧
          traceCost out.val.1 ≤ 4+(TeamRows.ticks (scan t) (TeamRows.wordOwner number)
            (TeamRows.physicalCostAt (scan t) L.blocks L.bitWidth L.copies L.alternatives L.supply axis)+11) ∧
          CubeTriple.Readback (l := scan t) A number (power t) (base t) (stop t) (initial t) out.val.2.2 ∧
          ∀ j : Fin (V.teamPairs R next t).length, let z := V.teamVisit R next (packet t) t j
            z.tripleAt (readings out.val.2.2) (base t+3*j.val) ∧ VertexAt out.val.2.2 z.base z.selector z.vertex z.ends z.supply) ∧
          ∏ t : Fin (R+1), ∏ j : Fin (V.teamPairs R next t).length, V.teamEntry R next (packet t) t j =
            cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2) := by
  obtain ⟨E,works⟩ := CubeTriple.assignment_dictionary ⟨Fin.val,Fin.val_injective⟩ layout packet single power base stop actual claimed
    rows pub mac initialRegs initial raw.1.2 setup
  refine ⟨E,fun f => ?_⟩
  let next := V.withPrivate R raw f
  refine ⟨fun t => ?_,V.team_entries R next packet⟩
  obtain ⟨trace,cost,read⟩ := works f t
  refine ⟨trace,cost,read,fun j => ?_⟩
  have tri := V.team_triples R next t (packet t) (single t) (base t) _ read.triples
  have views (x : View L.dimension L.alphabet L.blocks (L.copies*L.bitWidth)) (own : V.owners R next.1.1 (x.row axis).1=t) :
      (V.bankData R next (packet t) (single t)).Holds (E f t).val.2.2 x := by
    apply read.views x
    exact congrArg Fin.val own
  exact ⟨tri j,V.team_banks R next (packet t) (single t) _ t views j⟩

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end
