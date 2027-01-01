module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0330
public import OAI.Computability.BorderVNP.PlaneProof.S0289
public import OAI.Computability.BorderVNP.PlaneProof.S0319
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0228
public import OAI.Computability.BorderVNP.PlaneProof.S0299
public import OAI.Computability.BorderVNP.PlaneProof.S0310
public import OAI.Computability.BorderVNP.PlaneProof.S0266
public import OAI.Computability.BorderVNP.PlaneProof.S0288
public import OAI.Computability.BorderVNP.PlaneProof.S0279
public import OAI.Computability.BorderVNP.PlaneProof.S0103

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenDenseSiteEpoch

/-!
# Site shortening on the actual public rows and chosen terminal motions

One schedule fixes the finite stage bins, compiled frame selectors, terminal
motion catalog, congruence drop, fan-in, potential weight and error term.
For every permitted absolute level, every specified row order and valid
compiled selection produces its own normalized program. Every minimizing
final motion yields a site execution of that same program with the exact
formal tensor and the bounds of (6.1).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Cover.Frame Shortening Packing Catalog Adaptive Filter
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}

namespace SiteSchedule

variable (S : SiteSchedule e) (d : ℕ) (P : Type) (bits : P → ℕ)

/-- The prepared public program installs precisely the requested source labels,
whole-pack samples, incoming slot order and saved outgoing slots. -/
def HasPrograms : Prop :=
  Nonempty (S.Selections d P bits) ∧
    ∀ (before : S.InputRows d P bits) (after : S.OutputRows d P bits) (sel : S.Selections d P bits),
      ∃ M : SiteMachine S d P bits, M.before = before ∧ M.after = after ∧ M.select = sel

variable {d P bits} [Fintype P]

/-- Each input tuple has its genuine subdivided leaves, and the site output may
use any specified true minimizing final motion on each attained histogram. -/
def RunsInputs (M : SiteMachine S d P bits) : Prop :=
  ∀ (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget),
    ∃ flat : Fin (S.fanIn^S.rounds) → S.State d P bits 0,
      ∀ (σ : M.F.Hist flat → Cube D → Fin S.motions),
        (∀ i, S.Minimizes (M.F.terminal flat i) (σ i)) →
        ∃ run : SiteExecution S M input route, run.flat = flat ∧ HEq run.selected σ

omit [Fintype P] in
/-- The finite terminal score always has a minimizing product motion. -/
theorem exists_minimum (p : PlacedPack D P bits K (Cube D) (S.level d S.rounds)) :
    ∃ σ, S.Minimizes p σ := by
  have := S.hasMotion
  let f := fun σ => terminalScore p.pack (S.terminalMove p σ) p.active
  obtain ⟨σ,_,hs⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨σ,fun τ => hs τ (Finset.mem_univ τ)⟩

/-- The specified public choices admit a complete physical execution for any
tuple of input packs, without postulating a successful terminal selector. -/
theorem RunsInputs.exists_run {M : SiteMachine S d P bits} (runs : S.RunsInputs M)
    (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget) :
    Nonempty (SiteExecution S M input route) := by
  obtain ⟨flat,exec⟩ := runs input route
  choose σ hσ using fun i : M.F.Hist flat => S.exists_minimum (M.F.terminal flat i)
  obtain ⟨run,_,_⟩ := exec σ hσ
  exact ⟨run⟩

end SiteSchedule

set_option maxHeartbeats 1300000 in
/-- Fully quantified public site epoch with a single finite schedule before
the absolute level, every network and every field entry. Its programs retain
the source selectors and use the dense slot order supplied by the caller. -/
theorem exists_site_executions (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ S : SiteSchedule e, ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ),
      S.HasPrograms d P bits ∧ ∀ M : SiteMachine S d P bits, S.RunsInputs M := by
  obtain ⟨S,hs⟩ := exists_enriched_executions e hm
  refine ⟨S,?_⟩
  intro d hd P fp bits
  obtain ⟨fits,leaves,enriched⟩ := hs d hd
  let source := S.source
  let high := S.high d
  have hk := S.positiveFanIn
  constructor
  · refine ⟨⟨fun i c => ?_⟩,?_⟩
    · exact ((source.pattern i).exists_selectionAt (source.stepDepth S.last high i) (fits.2 i) hk
        (fun j => (c j).val) (fun j => (c j).property)).some
    · intro before after sel
      obtain ⟨F,names,measure,receipt,stored⟩ := source.program_selected S.last high before after hk fits.2 sel
      exact ⟨⟨before,after,sel,F,names,measure,fun i c => (receipt i c).1,fun i c => (receipt i c).2,stored⟩,
        rfl,rfl,rfl⟩
  · intro M input route
    obtain ⟨flat,initial,orig,oldCost,oldRoutes⟩ := leaves input route
    refine ⟨flat,?_⟩
    intro σ hmin
    let view := fun j (p : S.State d P bits j) => p.val
    obtain ⟨out⟩ := enriched view M.F (fun p => p.property) M.measured M.saveNames flat initial σ hmin
    refine ⟨⟨flat,initial,orig,oldRoutes,σ,hmin,out.out,out.origins,out.charges,out.first,?_,?_⟩,rfl,HEq.rfl⟩
    · intro i
      rw [← funext oldCost]
      exact out.bound i
    · intro x
      rw [← funext orig]
      exact out.tensor x

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportModel

/-! # Compact cells, their chronological report bits and the emitted operand order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM TallySidecar DiagonalTallyMaterialize
open Packing.BottomReports

/-- Addresses and fixed field dimensions supplied to the owner's traversal. -/
structure ReportLayout where
  /-- Public frame address. -/
  frame : ℕ
  /-- Frame-92 control subdirectory. -/
  control : ℕ
  /-- Beginning of the six-word owned-cell headers. -/
  headers : ℕ
  /-- Beginning of the globally grouped six-word bottom bundle headers. -/
  bundleTable : ℕ
  /-- Number of parameter coordinates before the gadget counts. -/
  parameters : ℕ
  /-- Number of possible gadget IDs, fixed with the shortening identity. -/
  gadgets : ℕ
  /-- Per-gadget count bit width. -/
  countWidth : ℕ
  /-- Scalar width of the delivered private sidecar metadata. -/
  fieldWidth : ℕ
  /-- Reserved one-copy box body length before the separate sidecar. -/
  bodyCap : ℕ
  /-- Address of the literal zero word. -/
  zeroAddr : ℕ
  /-- Tail-width output words indexed by genuine global cell. -/
  tailWidths : ℕ
  /-- Reserved supplemental checker-row arena. -/
  supplement : ℕ
  /-- Address stride of that arena between global cells. -/
  supplementStride : ℕ
  /-- Address of the two supplemental counters per global cell. -/
  counters : ℕ

/-- Persistent physical output cursors across owned cells. -/
structure ReportCursor where
  /-- First unused packed metadata word. -/
  packed : ℕ
  /-- First unused five-word descriptor position. -/
  descriptors : ℕ
  /-- First unused indirect bit-address word. -/
  refs : ℕ
  /-- Number of complete operands already emitted. -/
  prior : ℕ

/-- One immutable site description, its public clone geometry, and the prescribed
use bits of the currently considered expanded assignment. -/
structure ReportBundle where
  /-- The six public physical operands read from the retained-site traversal. -/
  header : BundleHeader
  /-- The actual original factor description in the opaque box prefix. -/
  factors : List CellSparse.Factor
  /-- Listed weighted positions, with immutable one-copy relative staging lanes. -/
  positions : List Position
  /-- One true/false choice for each listed position and each copy, in that order. -/
  uses : Fin (positions.length*header.copies) → Bool

/-- An owned cell and the reports physically guessed before its private call. -/
structure ReportCell (l : ReportLayout) where
  /-- Global cell number in the prepared owned row. -/
  number : ℕ
  /-- Absolute RAM address of the cell's supplied words. -/
  external : ℕ
  /-- Number of original supplied words before the supplement. -/
  supplied : ℕ
  /-- Number of private wires before the supplied wires in the private assignment. -/
  privateWires : ℕ
  /-- First ordinal in the stable globally grouped bottom-bundle array. -/
  first : ℕ
  /-- The cell's actual retained bottom bundles in their native order. -/
  bundles : List ReportBundle
  /-- Checked gadget fields, little-endian per coordinate. -/
  counts : Fin l.gadgets → Fin l.countWidth → Bool

/-- The owned-cell ABI contains every cell, including an empty original-bundle range. -/
def ReportCell.headerWords {l : ReportLayout} (c : ReportCell l) : List ℕ :=
  [c.number,c.external,c.supplied,c.privateWires,c.first,c.first+c.bundles.length]

/-- Number of actual weighted-use bits in this bottom bundle. -/
def ReportBundle.useCount (b : ReportBundle) := b.positions.length*b.header.copies

/-- The exact compact choice stream, with each reported bit guessed once. -/
def ReportCell.bits {l : ReportLayout} (c : ReportCell l) : List Bool :=
  (List.ofFn fun g => List.ofFn (c.counts g)).flatten ++ c.bundles.flatMap (fun b => List.ofFn b.uses)

/-- Exact count-and-use width supplied to the typed task row builder. -/
def ReportCell.tailWidth {l : ReportLayout} (c : ReportCell l) : ℕ :=
  l.gadgets*l.countWidth+(c.bundles.map ReportBundle.useCount).sum

theorem ReportCell.bits_length {l : ReportLayout} (c : ReportCell l) : c.bits.length=c.tailWidth := by
  simp [bits,tailWidth,List.length_flatten,List.map_ofFn,
    Function.comp_def,List.ofFn_const]
  rfl

/-- The per-cell count writer starts immediately after the original supplied inputs. -/
def ReportCell.countFrame {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    DiagonalTallyOperandArray.Frame :=
  ⟨l.parameters,l.gadgets,l.countWidth,l.zeroAddr,q.packed,0,0,c.external+c.supplied,
    q.descriptors,q.refs,q.prior⟩

/-- A bundle's unary writer uses that site's decoded metadata and the current physical cursors. -/
def ReportBundle.frame (l : ReportLayout) (b : ReportBundle) (q : ReportCursor) (external : ℕ) :
    DiagonalTallyOperandArray.Frame :=
  ⟨l.parameters,l.gadgets,l.countWidth,l.zeroAddr,q.packed,b.positions.length,b.header.copies,
    external,q.descriptors,q.refs,q.prior⟩

/-- Reserve just the emitted words after the gadget block. -/
def ReportCursor.afterCounts (q : ReportCursor) (l : ReportLayout) : ReportCursor :=
  ⟨q.packed,q.descriptors+5*l.gadgets,q.refs+l.gadgets*l.countWidth,q.prior+l.gadgets⟩

/-- Reserve the count header, three fields per mark, and one operand per actual marked copy. -/
def ReportCursor.afterBundle (q : ReportCursor) (b : ReportBundle) : ReportCursor :=
  ⟨q.packed+1+3*b.positions.length,q.descriptors+5*b.useCount,q.refs+b.useCount,q.prior+b.useCount⟩

/-- The immutable source of the given flattened position/copy occurrence. -/
def ReportBundle.source (b : ReportBundle) (i : Fin b.useCount) : Position :=
  b.positions[i.val/b.header.copies]'(by
    have hi := i.isLt
    change i.val<b.positions.length*b.header.copies at hi
    have hp : 0<b.header.copies := by
      by_contra! hz
      have e : b.header.copies=0 := by omega
      simp [e] at hi
    exact (Nat.div_lt_iff_lt_mul hp).mpr hi)

/-- A real emitted use row, with the address of the source parameter and exponent, its
own report bit and the corresponding binary increment. -/
def ReportBundle.operand (b : ReportBundle) (q : ReportCursor) (external : ℕ) (i : Fin b.useCount) :
    Operand :=
  let a := q.packed+3*(i.val/b.header.copies)+1
  unaryOperand a (a+1) (q.refs+i.val) (external+i.val) (b.source i).parameter (b.source i).place (b.uses i)

/-- All chronological uses for the grouped bottom bundles, retaining exact physical addresses. -/
def bundleOperands : List ReportBundle → ReportCursor → ℕ → List Operand
  | [],_,_ => []
  | b::bs,q,a => List.ofFn (b.operand q a) ++ bundleOperands bs (q.afterBundle b) (a+b.useCount)

/-- The actual descriptor order of one owned cell, before the final cube suffix. -/
def ReportCell.operands {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) : List Operand :=
  (List.ofFn fun g => (c.countFrame q).countRow g (c.counts g)) ++
    bundleOperands c.bundles (q.afterCounts l) (c.external+c.supplied+l.gadgets*l.countWidth)

/-- The next owned cell inherits precisely the four advanced global cursors. -/
def ReportCell.after {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) : ReportCursor :=
  c.bundles.foldl ReportCursor.afterBundle (q.afterCounts l)

/-- The physical operand list of all owned cells in native order. -/
def cellOperands {l : ReportLayout} : List (ReportCell l) → ReportCursor → List Operand
  | [],_ => []
  | c::cs,q => c.operands q ++ cellOperands cs (c.after q)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACellControlProgram

/-! # Verified native pre-sidecar owned-cell header production -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellControlRows

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM TypedTaskBuilder
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0330 (both emit_exact)

private theorem updated (l : Layout) (i j k : ℕ) (z t : NatState) (old : l.Ready i j z)
    (keep : ∀ r : Reg, r.val < 20 → r ≠ 18 → r ≠ 19 → t.reg r=z.reg r)
    (ci : t.reg 18=i+1) (cj : t.reg 19=k) : l.Ready (i+1) k t := by
  intro r hr
  by_cases h : r=18
  · subst r; exact ci
  by_cases h' : r=19
  · subst r; exact cj
  rw [keep _ hr h h',old r hr]
  rcases r with ⟨r,rr⟩; change r < 20 at hr
  interval_cases r <;> first | rfl | contradiction

private theorem commit_effect (l : Layout) (mem : ℕ → ℕ) (pub : Arg → ℕ) (i w : ℕ)
    (z : NatState) (fit : l.Room w) (hi : i < l.cells) (h : l.Gathered mem i (l.before mem i) z)
    (hm : z.mem=l.image mem i) :
    commit.fixedSafe w pub z ∧ l.Ready (i+1) (l.before mem (i+1)) (commit.fixedEval pub z) ∧
      (commit.fixedEval pub z).mem=l.image mem (i+1) := by
  let j := l.before mem i
  have ji : j < l.cells := (l.before_le mem i).trans_lt hi
  have he := emit_exact l mem pub w i j z h ji fit
  let b : Code := .ifEq 21 5 emit .nop
  let v := b.fixedEval pub z
  have team : z.reg 5=l.team := h.ready 5 (by decide)
  have one : z.reg 1=1 := h.ready 1 (by decide)
  have idx : z.reg 18=i := h.ready 18 (by decide)
  have cur : z.reg 19=j := h.ready 19 (by decide)
  have ev : v=if l.owner mem i=l.team then both l mem i j z else z := by
    change (if z.reg 21=z.reg 5 then emit.fixedEval pub z else Code.nop.fixedEval pub z) = _
    rw [h.owner,team,he.2]
    rfl
  have sb : b.fixedSafe w pub z := by
    change (if z.reg 21=z.reg 5 then emit.fixedSafe w pub z else Code.nop.fixedSafe w pub z)
    split
    · exact he.1
    · trivial
  have same (r : Reg) (h19 : r ≠ 19) (h20 : r ≠ 20) : v.reg r=z.reg r := by
    rw [ev]; split <;> simp [both,h19,h20]
  have vx := (same 18 (by decide) (by decide)).trans idx
  have v1 := (same 1 (by decide) (by decide)).trans one
  have vj : v.reg 19=l.before mem (i+1) := by rw [ev,TypedTaskBuilder.Layout.before]; split <;> simp [both,cur,j]
  have vm : v.mem=l.image mem (i+1) := by rw [ev,Layout.image]; split <;> simp [both,hm,j]
  have s : commit.fixedSafe w pub z := by
    change b.fixedSafe w pub z ∧ v.reg 18 + v.reg 1 < 2^w
    refine ⟨sb,?_⟩; rw [vx,v1]; have := fit.result.1; omega
  have end' : commit.fixedEval pub z = ⟨Function.update v.reg 18 (i+1),v.mem⟩ := by
    change (Code.binary .add 18 18 1).fixedEval pub v=_
    simp only [Code.fixedEval,Code.evalNat,addressOp,vx,v1]
  rw [end']
  refine ⟨s,updated l i j _ z _ h.ready ?_ ?_ ?_,vm⟩
  · intro r hr h18 h19
    have h20 : r ≠ 20 := fun eq => by subst r; exact (by decide : ¬(20 : Reg).val < 20) hr
    exact (Function.update_of_ne h18 ..).trans (same r h19 h20)
  · change Function.update v.reg (18 : Reg) (i+1) 18=i+1
    simp
  · change Function.update v.reg (18 : Reg) (i+1) 19=l.before mem (i+1)
    rw [Function.update_of_ne (by decide : (19 : Reg) ≠ 18)]
    exact vj

private theorem body_run {w : ℕ} (l : Layout) (orig : ℕ → ℕ) (fit : l.Room w)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (i : ℕ) (hi : i < l.cells) (s : Bank w) (m : Memory w)
    (hr : l.Ready i (l.before orig i) (.ofWords s m)) (hm : readings m=l.image orig i) :
    BoundedRun pub mac body s m body.slots (fun z => l.Ready (i+1) (l.before orig (i+1)) z ∧ z.mem=l.image orig (i+1)) := by
  have read (a : ℕ) (ha : l.inputs i a) : readings m a=orig a := by
    rw [hm]
    exact image_outside l orig hi.le (fit.inputApart i hi a ha)
  apply (gather_run pub mac s m l orig fit i _ hi hr read).seq
  rintro u mu ⟨h,memory⟩
  have hh := commit_effect l orig (readings pub) i w (.ofWords u mu) fit hi h (memory.trans hm)
  exact (commit.runFixed pub mac u mu hh.1).mono le_rfl (fun out eq => eq ▸ hh.2)

private theorem finish_run {w : ℕ} (l : Layout) (orig : ℕ → ℕ) (fit : l.Room w)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (hp : (pub 0).val=l.frame) (s : Bank w) (m : Memory w)
    (r : l.Ready l.cells (l.before orig l.cells) (.ofWords s m)) (mem : readings m=l.image orig l.cells) :
    BoundedRun pub mac finish s m finish.slots (fun z => z.mem=l.published orig) := by
  have f : readings pub 0=l.frame := hp
  have n : readings s 19=l.before orig l.cells := r 19 (by decide)
  have hs : finish.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide:=true}) [finish,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,f]
    have := fit.frame.1; omega
  apply (finish.runFixed pub mac s m hs).mono le_rfl
  rintro z rfl
  simp (config := {decide:=true}) [finish,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,f,n,mem,Layout.published]

/-- Real unsigned word-RAM execution producing both compact owned-cell tables and
their shared true count, before any private sidecar is parsed. -/
theorem program_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (hp : (pub 0).val=l.frame) (fields : l.Fields (readings m)) (fit : l.Room w) :
    BoundedRun pub mac program s m (setup.slots+l.cells*(body.slots+1)+1+finish.slots)
      (fun z => z.mem=l.published (readings m)) := by
  let orig := readings m
  let P := fun i (z : NatState) => l.Ready i (l.before orig i) z ∧ z.mem=l.image orig i
  have first := (setup_run pub mac s m l hp fields fit).mono le_rfl (Q := P 0) (fun _ h => h)
  have loop (u : Bank w) (mu : Memory w) (start : P 0 (.ofWords u mu)) :
      BoundedRun pub mac (.whileLt 18 6 body) u mu (l.cells*(body.slots+1)+1) (P l.cells) := by
    apply run_counted_loop pub mac 18 6 body l.cells body.slots P _ _ 0 (Nat.zero_le _) u mu start
    · intro i z h; exact ⟨h.1 18 (by decide),h.1 6 (by decide)⟩
    · intro i hi z mz h; exact body_run l orig fit pub mac i hi z mz h.1 h.2
  have tail (u : Bank w) (mu : Memory w) (start : P 0 (.ofWords u mu)) :
      BoundedRun pub mac (.seq (.whileLt 18 6 body) finish) u mu (l.cells*(body.slots+1)+1+finish.slots)
        (fun z => z.mem=l.published orig) :=
    (loop u mu start).seq (fun v mv h => finish_run l orig fit pub mac hp v mv h.1 h.2)
  exact (first.seq tail).mono (by omega) (fun _ h => h)

/-- The native pre-sidecar producer has one positive execution and consumes no private
choice bits. Both compact output tables are determined by the live shared memory. -/
theorem native_program {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (hp : (pub 0).val=l.frame) (fields : l.Fields (readings m)) (fit : l.Room w) :
    ∃ es t mt, Runs pub mac program s m es t mt ∧ readings mt=l.published (readings m) ∧
      traceCost es ≤ setup.slots+l.cells*(body.slots+1)+1+finish.slots ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      (∀ bits fs, TeamRAM.execute (program.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs=es ∧ bits=es.map TeamRAM.Event.choices) := by
  obtain ⟨es,t,mt,run,cost,output⟩ := program_run pub mac s m l hp fields fit
  refine ⟨es,t,mt,run,output,cost,run.unsigned_events (by decide),?_⟩
  intro bits fs
  rw [Code.execute_iff_runs (by decide : program.withoutAccept=true)]
  constructor
  · rintro ⟨⟨u,mu,r⟩,hbits⟩
    obtain ⟨rfl,_,_⟩ := r.unique_of_deterministic (by decide) run
    exact ⟨rfl,hbits.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨t,mt,run⟩,rfl⟩

end RoutingISA.CellControlRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorDriver

/-! # Actual private path sum for an RLE cell burst on the original dense logical bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellMacro CellMacro.Generator CellSparse CompactMachine CellDispatch

/-- The true, relatively addressed external slices of one prepared cell. -/
structure Field where
  /-- Number of supplied logical wire bits before the reports. -/
  width : ℕ
  /-- Ordered occupied intervals of that logical bank. -/
  spans : List Span
  /-- Raw reported counts and any source-use bits. -/
  tail : List Bool

/-- Bytes actually staged and fetched at the shared external interface. -/
def Field.bytes (e : Field) := encode e.width e.tail 0 e.spans

/-- The logical values presented to all original sparse directory operations. -/
def Field.values (e : Field) := expand e.width e.tail 0 e.spans

/-- The complete fixed private machine first restores the dense external slots, then
invokes the actual typed compiler, sparse generator and signed bytecode. -/
noncomputable def driver := CompactPacket.driver (Private.restore.seq CellPrivate.translate) 8 3

/-- The private work spent on restoring and reversing the logical bank. -/
def Field.restoreCost (e : Field) := Private.cost e.width e.tail 0 e.spans+2*e.values.length+1

/-- All true private work plus the actual sized burst reads. -/
noncomputable def clock (w : ℕ) (D : Directory) (k : ℕ) (e : Field) :=
  let payload := Packet.input D k e.bytes
  let ops := (withExternal e.values (D.program k)).expand []
  2*(3*((CompactFrame.pack w payload).length*w) +
    CompactPacket.generationCost 8 (Packet.bits D k) e.values (D.program k) (e.restoreCost+CellPrivate.translateClock D k) +
    (2*(stream ops).length+1)+budget ops)

/-- Real execution on the sparse supplied payload returns the original logical
external directory's code, including its signed terms and all private choices. -/
theorem driver_run (D : Directory) (k : ℕ) (e : Field) (widths : D.ProfileWidths) :
    ∃ t ≤ CompactPacket.generationCost 8 (Packet.bits D k) e.values (D.program k)
        (e.restoreCost+CellPrivate.translateClock D k),
      driver.Runs t (io (Packet.input D k e.bytes) [] [])
        (io [] [] (stream ((withExternal e.values (D.program k)).expand [])).reverse) := by
  obtain ⟨s,hs,restore⟩ := Private.restore_run e.width 0 e.tail e.spans (Packet.bits D k) []
  obtain ⟨t,ht,translated⟩ := CellPrivate.translate_run D k e.values widths
  have full := Fragment.runs_seq _ _ restore translated
  obtain ⟨u,hu,run⟩ := CompactPacket.driver_run_external (Private.restore.seq CellPrivate.translate) 8 3
    (Packet.bits D k) e.bytes e.values (D.program k) (D.program_fitsDepth _) full
  change s ≤ e.restoreCost at hs
  refine ⟨u,?_,run⟩
  dsimp only [CompactPacket.generationCost] at hu ⊢
  omega

/-- The signed sum on the actual fetched burst is the true directory value on the
zero-restored external assignment. -/
theorem cell_value {w n : ℕ} (D : Directory) (k : ℕ) (e : Field) (hw : 0<w) (widths : D.ProfileWidths)
    (room : clock w D k e ≤ n^25) :
    ∑ o ∈ choices driver n (CompactFrame.pack w (Packet.input D k e.bytes)), o.2.value =
      ∑ x : Fin k → Bool, D.weight (lookup (List.ofFn x++e.values)) := by
  obtain ⟨t,ht,run⟩ := driver_run D k e widths
  apply Eq.trans (sum_choices_packed driver n hw (Packet.input D k e.bytes) _ run ?_)
    (value_external_directory ..)
  dsimp only [clock] at room
  omega

/-- Physical packed-row certification for the prepared RLE driver and the logical
cells consumed by the signed continuation. The actual seven-word task postimage
supplies the compact bytes, while each bytecode reads the restored logical values. -/
theorem packedRows {w table count n : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → TypedBatch.Task} (D : ℕ → Directory) (k : ℕ → ℕ) (ext : ℕ → Field) (hw : 0 < w)
    (placed : TypedBatch.PlacedRows pub m tasks count n (fun i => ⟨D i,k i,(ext i).bytes⟩))
    (layout : TypedBatch.Allocated w table count tasks) (room : ∀ j < count, (tasks j).cell.Room w)
    (control : TypedBatch.ControlLayout pub m tasks count)
    (data : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      (D i).ProfileWidths ∧ clock w (D i) (k i) (ext i) ≤ n^25) :
    PackedRows (Frame.ofMemory pub m) (TypedBatch.written m tasks count) driver n
      (fun i => Packet.input (D i) (k i) (ext i).bytes)
      (fun i => (withExternal (ext i).values ((D i).program (k i))).expand []) := by
  have args := placed.arguments layout room control
  refine ⟨hw,fun i hi ho => (args i hi ho).1,fun i hi ho => (args i hi ho).2.1,
    fun i hi ho => (args i hi ho).2.2,?_⟩
  intro i hi ho
  obtain ⟨widths,bound⟩ := data i hi (by rw [←control.survives.2 i hi]; exact ho)
  obtain ⟨t,ht,run⟩ := driver_run (D i) (k i) (ext i) widths
  refine ⟨t,run,?_⟩
  dsimp only [clock] at bound
  omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketSupplementalProducerRows

/-! # Both supplemental input tables name the same actual owned cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement.Batch

open VPVNP.BurstRAM TypedTaskBuilder CellSparse
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0330 (supplemented_length)

variable {Site : Type} {w : ℕ} (l : CellControlRows.Layout)

/-- Four physical control scalars at the global cell number, together with the
address of the last four descriptor triples read from the sorted section markers. -/
def cellLayout (mem : ℕ → ℕ) (c : ℕ) : Supplement.Layout :=
  ⟨l.sorted+mem (l.sorted+l.padded+(l.stops+c))-12,l.supplemental+l.stride*c,
    l.counters+2*c,l.merged+c,l.reportWords⟩

/-- Select the cell in true compact owner order and use the physical sorted geometry,
external bit pointer, scratch and burst bases of the actual seven-word producer. -/
noncomputable def produced (mem : ℕ → ℕ) (p : ℕ → Placed Site) (geom : ℕ → ℕ)
    (extra : ℕ → List Record) (j : ℕ) : Owned Site :=
  let c := globalCell l.toLayout mem j
  ⟨l.atCell mem p c,cellLayout l mem c,geom c,extra c,l.call c⟩

private theorem before_eq (orig next : ℕ → ℕ) (owners : ∀ c < l.cells, l.owner next c = l.owner orig c)
    (k : ℕ) (hk : k ≤ l.cells) : l.before next k = l.before orig k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [TypedTaskBuilder.Layout.before,TypedTaskBuilder.Layout.before,ih (by omega),owners k (by omega)]

/-- Native owner compaction at two different stages returns the same original cell
when the two stages read the same ownership words. -/
theorem same_global (orig next : ℕ → ℕ) (owners : ∀ c < l.cells, l.owner next c = l.owner orig c)
    {j : ℕ} (hj : j < l.before next l.cells) :
    globalCell l.toLayout next j = globalCell l.toLayout orig j := by
  let c := globalCell l.toLayout next j
  obtain ⟨hc,ho,rank⟩ := global_spec l.toLayout next hj
  have own : l.owner orig c=l.team := (owners c hc).symm.trans ho
  have idx : l.before orig c=j := (before_eq l orig next owners c hc.le).symm.trans rank
  exact (idx ▸ global_at l.toLayout orig hc own).symm

set_option maxRecDepth 3000 in
/-- The real compact control table and later seven-word task producer supply both
initial rows of the supplemental scanner. Only the intervening sidecar's preservation
of physical owner/control cells and numeric separation of the task-writer destinations
are needed. The placement's reserved descriptor prefix ends at the computed tail. -/
theorem producer_rows (orig next : ℕ → ℕ) (m : Memory w) (p : ℕ → Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List Record) (controlFit : l.Room w) (taskFit : l.toLayout.Room next w)
    (physical : readings m = l.toLayout.published next)
    (owners : ∀ c < l.cells, l.owner next c = l.owner orig c)
    (held : ∀ j < l.before orig l.cells, ∀ k < 4, next (l.four+4*j+k) = l.published orig (l.four+4*j+k))
    (apart : ∀ j < l.before next l.cells, ∀ k < 4, ¬ l.outputAt (l.four+4*j+k))
    {j : ℕ} (hj : j < l.before next l.cells) :
    let c := globalCell l.toLayout next j
    let o := produced l next p geom extra j
    next (l.sorted+l.padded+c) < next (l.sorted+l.padded+(l.stops+c)) →
    next (l.sorted+l.padded+(l.stops+c))-next (l.sorted+l.padded+c)-1 = 3*((p c).parts.length+3) →
    next (l.offsets+2*l.cables+c)+next (l.tails+c) = (p c).external.length →
    o.typed.Stored m l.tasks j ∧
      WordsAt (readings m) (l.four+4*j) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords] ∧
      o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length = o.layout.tail := by
  intro c o order span wires
  have row := augmented_stored l.toLayout next p (cellLayout l next) geom extra taskFit m physical hj order span wires
  have oldRank := hj.trans_eq (before_eq l orig next owners l.cells le_rfl)
  have ctrl := (CellControlRows.published_rows l orig controlFit oldRank).2
  have same := same_global l orig next owners hj
  rw [←same] at ctrl
  refine ⟨row,?_,?_⟩
  · change WordsAt (readings m) (l.four+4*j) (l.rowFour c)
    intro k
    have lt : k.val < 4 := k.isLt
    let a := l.four+4*j+k.val
    have clear := apart j hj k.val lt
    have frame : a ≠ l.frame+90 := fun eq => clear (.inr (.inr eq))
    rw [physical,TypedTaskBuilder.Layout.published,Function.update_of_ne frame,
      l.toLayout.image_outside next l.cells le_rfl a clear,held j oldRank k.val lt]
    exact ctrl k
  · let q := l.atCell next p c
    have chunks := supplemented_length q (cellLayout l next c) (geom c) (extra c)
    change (prefixChunks q++tailChunks (cellLayout l next c) q (geom c) (extra c)).length = (p c).parts.length+3 at chunks
    rw [List.length_append,show (tailChunks (cellLayout l next c) q (geom c) (extra c)).length = 4 from rfl] at chunks
    rw [CellPacket.descriptors_length]
    change l.sorted+next (l.sorted+l.padded+c)+1+3*(prefixChunks q).length = l.sorted+next (l.sorted+l.padded+(l.stops+c))-12
    omega

end RoutingISA.CellPacket.Supplement.Batch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBundleDirectoryRun

/-! # Complete stable six-word bundle publication from the live marker ranks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket
open BottomReports CellPacketGeometry

private theorem loop_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) (g : ℕ → List BundleHeader) (m₀ : ℕ → ℕ) {width : ℕ}
    (fit : l.Fits w width) (secs : l.Sections g width m₀) (total : «prefix» g l.cells = l.bundles)
    (i : ℕ) (hi : i ≤ l.cells) (s : RoutingISA.Bank w) (m : Memory w) (h : Scan l g m₀ i (.ofWords s m)) :
    BoundedRun pub mac (.whileLt 38 31 cellStep) s m
      (16*(l.cells-i)+30*(l.bundles-«prefix» g i)+1) (Scan l g m₀ l.cells) := by
  by_cases eqn : i = l.cells
  · subst i
    simp only [total,Nat.sub_self,Nat.mul_zero,Nat.zero_add]
    exact ⟨_,s,m,.whileDone (show ¬(s 38).val < (s 31).val by
      change ¬ (NatState.ofWords s m).reg 38 < (NatState.ofWords s m).reg 31
      rw [h.cell,h.cells]; omega),le_rfl,h⟩
  · have lt : i < l.cells := by omega
    obtain ⟨a,t,mt,first,ca,ht⟩ := cell_run pub mac s m l g m₀ fit secs total lt h
    obtain ⟨b,u,mu,tail,cb,hu⟩ := loop_run pub mac l g m₀ fit secs total (i+1) lt t mt ht
    refine ⟨_,u,mu,.whileStep (show (s 38).val < (s 31).val by
      change (NatState.ofWords s m).reg 38 < (NatState.ofWords s m).reg 31
      rwa [h.cell,h.cells]) first tail,?_,hu⟩
    change 1+traceCost (a++b) ≤ _
    rw [show traceCost (a++b) = traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]
    have hmax := prefix_mono g (show i+1 ≤ l.cells from lt)
    rw [total,prefix_succ] at hmax
    rw [prefix_succ] at cb
    have widthWords : (cellWords g i).length = 6*(g i).length := fields_length _
    rw [widthWords] at ca
    omega
termination_by l.cells-i

/-- Running the native producer writes the entire compact table and every cell's
first/past pair in linear time in the actual number of cells and bundles. -/
theorem program_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : RoutingISA.Bank w) (m : Memory w) (l : Layout) (g : ℕ → List BundleHeader) {width : ℕ}
    (loaded : l.loaded (pub 0).val (readings m)) (fit : l.Fits w width)
    (secs : l.Sections g width (readings m)) (total : «prefix» g l.cells = l.bundles) :
    BoundedRun pub mac program s m (setup.slots+16*l.cells+30*l.bundles+1)
      (fun z => z.mem = l.image g (readings m) l.cells) := by
  have run := (setup_run pub mac s m l g loaded fit).seq (fun t mt ht =>
    loop_run pub mac l g (readings m) fit secs total 0 (Nat.zero_le _) t mt ht)
  exact run.mono (by simp [Nat.add_assoc]) (fun _ h => h.mem)

/-- A marker certificate from the geometry circuit supplies every input to the
compact writer, including strictly ordered marker addresses for empty groups. -/
theorem Layout.sections_of_sort (l : Layout) {b : ℕ} (owner : Fin l.bundles → Fin l.cells)
    (header : Fin l.bundles → BundleHeader) (rect : l.cells+6*l.bundles+l.cells ≤ 2^b)
    (m : ℕ → ℕ) (banks : l.rank = l.payload+2^b)
    (actual : BundleSort.SectionSpec rect owner header m l.payload) :
    l.Sections (groups owner header) (2^b) m := by
  have left (c : Fin l.cells) :
      l.payload+(2^b+(Markers.start rect c).val) = l.rank+c.val := by simp [Markers.start,banks,Nat.add_assoc]
  have right (c : Fin l.cells) :
      l.payload+(2^b+(Markers.stop rect c).val) = l.stopRank+c.val := by
    simp [Layout.stopRank,Markers.stop,banks,Nat.add_assoc]
  have select (c : Fin l.cells) : BundleSort.selected owner header c = cellWords (groups owner header) c.val :=
    selected_fields owner header c
  constructor
  · intro i hi
    let c : Fin l.cells := ⟨i,hi⟩
    exact ⟨left c ▸ actual.rankBound (Markers.start rect c),right c ▸ actual.rankBound (Markers.stop rect c)⟩
  · intro i hi
    let c : Fin l.cells := ⟨i,hi⟩
    have order := actual.markerOrder c
    rw [left,right] at order
    have e := (actual.cell c).1
    simp only [sectionRange,left,right,select] at e
    change l.payload+m (l.rank+c.val)+1+(cellWords (groups owner header) c.val).length =
      l.payload+m (l.stopRank+c.val)
    omega
  · intro i hi
    let c : Fin l.cells := ⟨i,hi⟩
    simpa only [sectionRange,left,select,Layout.start] using (actual.cell c).2

/-- Actual per-cell table with ordinals into the global compact row array, and the
exact original header order inside each cell, for one execution of the native code. -/
theorem publish_sort {w b : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : RoutingISA.Bank w) (m : Memory w) (l : Layout) (owner : Fin l.bundles → Fin l.cells)
    (header : Fin l.bundles → BundleHeader) (rect : l.cells+6*l.bundles+l.cells ≤ 2^b)
    (loaded : l.loaded (pub 0).val (readings m)) (fit : l.Fits w (2^b))
    (banks : l.rank = l.payload+2^b) (sort : BundleSort.SectionSpec rect owner header (readings m) l.payload) :
    let g := groups owner header
    BoundedRun pub mac program s m (setup.slots+16*l.cells+30*l.bundles+1) (fun z =>
      z.mem = l.image g (readings m) l.cells ∧ ∀ c : Fin l.cells,
        WordsAt z.mem (l.ranges+2*c.val) [«prefix» g c.val,«prefix» g (c.val+1)] ∧
        WordsAt z.mem (l.output+6*«prefix» g c.val) (BundleSort.selected owner header c)) := by
  intro g
  have total := prefix_groups owner header
  apply (program_runs pub mac s m l g loaded fit (l.sections_of_sort owner header rect _ banks sort) total).mono le_rfl
  intro z he
  refine ⟨he,fun c => ?_⟩
  rw [he,selected_fields]
  exact l.image_cell g (readings m) total fit.rangesOutput _ le_rfl c.val c.isLt

private theorem header_words_at (m : ℕ → ℕ) (base : ℕ) (hs : List BundleHeader)
    (h : WordsAt m base (hs.flatMap BundleHeader.words)) (i : Fin hs.length) :
    WordsAt m (base+6*i.val) hs[i.val].words := by
  have e : hs.take i.val ++ hs[i.val] :: hs.drop (i.val+1) = hs := by
    rw [←List.drop_eq_getElem_cons i.isLt,List.take_append_drop]
  have he := congrArg (List.flatMap BundleHeader.words) e
  simp only [List.flatMap_append,List.flatMap_cons] at he
  have a : WordsAt m base ((hs.take i.val).flatMap BundleHeader.words ++
      (hs[i.val].words ++ (hs.drop (i.val+1)).flatMap BundleHeader.words)) := he ▸ h
  have result := a.right.left
  rw [fields_length,List.length_take,Nat.min_eq_left i.isLt.le] at result
  exact result

/-- Dereferencing any reached local ordinal recovers the six scalar operands of
its unique original source. The same source equivalence enumerates every retained
bundle across all cells, including when two bundle headers have identical values. -/
theorem Layout.image_header (l : Layout) (owner : Fin l.bundles → Fin l.cells)
    (header : Fin l.bundles → BundleHeader) (m : ℕ → ℕ)
    (sep : apart l.ranges (2*l.cells) l.output (6*l.bundles))
    (c : Fin l.cells) (j : Fin (sourceRows owner c.val).length) :
    let g := groups owner header
    WordsAt (l.image g m l.cells) (l.output+6*(«prefix» g c.val+j.val))
      (header (sourceEquiv owner ⟨c,j⟩)).words := by
  intro g
  have hg := (l.image_cell g m (prefix_groups owner header) sep l.cells le_rfl c.val c.isLt).2
  let i : Fin (g c.val).length := ⟨j.val,by simp [g,groups]⟩
  have row := header_words_at _ _ (g c.val) hg i
  have value : (g c.val)[i.val] = header (sourceEquiv owner ⟨c,j⟩) := groups_get owner header c j
  simpa [value,i,Nat.mul_add,Nat.add_assoc] using row

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewEnriched

/-! # Original vertex addresses on enriched public histograms -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Adaptive Packing Cover Epoch Epoch.Round CellEntries PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] {bits : P → ℕ} {e : PaidIdentity K D m}

/-- The saved cable numbering gives the actual layout isomorphism of each
branch, even when the state keeps additional data beyond its placed pack. -/
noncomputable def namesStorage {k b : ℕ} {I : Type} [Fintype I] {A : ℕ → Type*}
    {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : PackedHistoryCircuit.Normalized.Program (B := B) e view) (names : F.SaveNames) :
    DenseReplay.Saved F := fun i c q => by
  rw [names.stored i c q]
  exact Storage.dense _ (names.number i c q)

variable {d : ℕ} {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {A : ℕ → Type*}
    {view : S.GeometricView d P bits A} (F : S.EnrichedProgram d view)
    (flat : Fin (S.fanIn^S.rounds) → A 0)
    (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    (originalPack : ∀ i, (initial i).pack = input i)

/-- Installation sends an original host to its old endpoint in the
particular routed equality subdivision chosen for this public input. -/
noncomputable def enrichedInstalledHosts (i : Fin (S.fanIn^S.rounds)) :
    Retains (input i).layout (view 0 (flat i)).pack.layout := by
  let data := initial i
  let original := Retains.ofEq (congrArg Pack.layout (originalPack i).symm)
  let installed := Retains.ofEq (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact original.trans ((Retains.subdivide data.pack.layout (data.routes.routes S.radius)).trans installed)

/-- The address of each original host in the stored output of this
particular enriched histogram, including its true leaf subdivision. -/
noncomputable def enrichedHistoryHosts (names : F.SaveNames) (q : F.Hist flat) :
    Retains (parallelPacks input).layout (flattenPack S.rounds (F.terminal flat q).pack).layout :=
  (Retains.parallel (enrichedInstalledHosts flat initial originalPack)).trans
    (normalizedHosts F (namesStorage F names) flat q)

variable [Fintype P] {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}

/-- Original addresses on the output returned for the given native index,
with the initial layout and leaf names read from this execution itself. -/
noncomputable def enrichedEpochHosts {F : S.EnrichedProgram d view}
    (run : SiteSchedule.EnrichedExecution F input route) (names : F.SaveNames) (q : F.Hist run.flat) :
    Retains (parallelPacks input).layout (flattenPack S.rounds (F.terminal run.flat q).pack).layout :=
  enrichedHistoryHosts F run.flat run.initialSites run.originalPack names q

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryNormalizedOuter

/-! # Iterating the site-to-site frame on its complete stored rows

The physical state at each outer node retains its valued network, integral
routes, sparse row names and all bits returned by the preceding frame. The
next epoch runs on precisely these children. Its dependent local index is
the inner program's native joint histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing Epoch Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Number of whole site packs entering one epoch. -/
abbrev fan := S.fanIn^S.rounds

/-- Outer congruence depth after the specified number of epochs. -/
def depth (start t : ℕ) := start-S.drop*t

/-- Output level parameter for the epoch above the children at stage t. -/
def offset (start t : ℕ) := depth S start (t+1)-1

/-- Both boundary levels agree exactly with the prescribed outer depths. -/
theorem levels {start T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) :
    S.floor ≤ offset S start t ∧ offset S start t+1 = depth S start (t+1) ∧
      S.high (offset S start t) = depth S start t := by
  have h := Nat.mul_le_mul_left S.drop (Nat.succ_le_of_lt ht)
  simp only [offset,depth,SiteSchedule.high,Nat.mul_succ] at *
  omega

/-- Actual physical boundary state, including the slots occupied by zero-width
cables and the entire assigned pin vector consumed by the next epoch. -/
structure State (start : ℕ) (P : Type) (bits : P → ℕ) (shape : ℕ → Shape) (W : ℕ → Type) (t : ℕ) where
  /-- Valued network on the true nested ports. -/
  pack : Pack D (Port (fan S) P t) (width bits (fan S) t) K
  /-- Integral site routing at its outer congruence level. -/
  route : SiteRoutes pack (Cube D) (depth S start t) S.budget
  /-- Stable occupied rows in the allocated rectangle. -/
  rows : Rows (shape t) pack.layout
  /-- Endpoint of the dummy loop used at a vacant cable row. -/
  dummy : Fin (shape t).edges → pack.layout.Site
  /-- All bits of the assigned outer frame. -/
  words : W t → Bool

variable {S} {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
    {good : ∀ t, State S start P bits shape W t → Prop}

/-- Only physical rows satisfying the incoming invariant are used as children. -/
abbrev Admissible (good : ∀ t, State S start P bits shape W t → Prop) (t : ℕ) := {s // good t s}

variable (deep : S.floor+1+S.drop*T ≤ start)

/-- The actual child routes transported to the starting level of this inner program. -/
noncomputable def routes {t : ℕ} (ht : t<T) (c : Fin (fan S) → Admissible good t) (i : Fin (fan S)) :=
  reindexRoutes (levels S deep ht).2.2.symm (c i).val.route

/-- Count pins for one inner round inside this outer epoch. -/
abbrev Count (S : SiteSchedule e) (start t : ℕ) (w : ℕ → ℕ) :=
  Physical.Pin (Cube D) (fun i => (S.source.pattern i).bins.Bin) (S.level (offset S start t)) e.count w

/-- Input assignment at the single public subdivision frame. -/
def childWords {t : ℕ} (c : Fin (fan S) → Admissible good t) : Fin (fan S) × W t → Bool :=
  fun a => (c a.1).val.words a.2

variable [∀ j, Fintype (W j)]

/-- A uniform inner program and its physical frames at this level. Every
child tuple uses the same circuits, with its own actual input assignments. -/
structure Epoch {t : ℕ} (ht : t<T) (good : ∀ t, State S start P bits shape W t → Prop)
    (V : ℕ → Type) [∀ j, Fintype (V j)] (w : ℕ → ℕ) where
  /-- Complete admissible states used inside this epoch. -/
  Inner : ℕ → Type u
  /-- Actual placement of each complete state. -/
  view : S.GeometricView (offset S start t) (Port (fan S) P t) (width bits (fan S) t) Inner
  /-- Program installed on these states. -/
  F : S.EnrichedProgram (offset S start t) view
  /-- The destination cable numbering and dense saved state for each inner-round histogram. -/
  saveNames : F.SaveNames
  records : ∀ i c, (F.stage i c).RecordFactor e (S.source.pattern i).record
  room : F.Fits w
  /-- All assigned bits of each stored state. -/
  pins : ∀ j, Inner j → V j → Bool
  /-- Public input subdivision, actual inner stages, and terminal placement. -/
  pre : Frame (Fin (fan S) × W t) (Fin (fan S) × V 0)
  /-- Inner-round circuits that read count pins and advance the stored state words. -/
  step : Steps S.fanIn S.rounds V (Count S start t w)
  /-- Terminal frame computing the next outer words from the original children and the final inner state. -/
  post : Frame ((Fin (fan S) × W t) ⊕ V S.rounds) (W (t+1))
  checked : LocalCorrect (F.codec room) (fun j z a => z = pins j a) step
  /-- Native enriched physical run on the supplied child packs and routes. -/
  run : ∀ c : Fin (fan S) → Admissible good t,
    SiteSchedule.EnrichedExecution F (fun i => (c i).val.pack) (routes deep ht c)
  initial : ∀ c i, (fun j => pre.eval (childWords c) (i,j)) = pins 0 ((run c).flat i)
  /-- Stable row names of each final routed histogram. -/
  rows : ∀ c (q : F.Hist (run c).flat),
    Rows (shape (t+1)) (flattenPack S.rounds (F.terminal (run c).flat q).pack).layout
  /-- Actual dummy loop endpoint carried by each vacant row. -/
  dummy : ∀ c (q : F.Hist (run c).flat),
    Fin (shape (t+1)).edges → (flattenPack S.rounds (F.terminal (run c).flat q).pack).layout.Site
  /-- The returned physical pack, names and computed pin vector meet the
  next stage's input invariant on this exact histogram. -/
  closed : ∀ c (q : F.Hist (run c).flat), good (t+1)
    ⟨flattenPack S.rounds (F.terminal (run c).flat q).pack,
      reindexRoutes (levels S deep ht).2.1 ((run c).output.out q).routes.flatten,
      rows c q,dummy c q,post.eval (Sum.elim (childWords c) (pins S.rounds ((run c).root q)))⟩

namespace Epoch

variable {deep} {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch deep ht good V w) (c : Fin (fan S) → Admissible good t)

/-- The true stored successor, including every assigned post-frame output bit. -/
noncomputable def term (q : E.F.Hist (E.run c).flat) : Admissible good (t+1) :=
  ⟨_,E.closed c q⟩

/-- Every complete inner histogram appears once with its actual routed pack. -/
noncomputable def choice : ProfileSum (Admissible good (t+1)) :=
  ⟨E.F.Hist (E.run c).flat,inferInstance,E.term c⟩

/-- The local tensor equality uses the very native histogram index of the circuit. -/
theorem epochTensor (x : Ports (width bits (fan S) (t+1))) :
    (parallelPacks (fun i => (c i).val.pack)).tensor x =
      ∑ q : E.F.Hist (E.run c).flat, ((E.term c q).val.pack).tensor x := by
  have h := (E.run c).output.tensor x
  rwa [funext (E.run c).originalPack] at h

set_option maxHeartbeats 1400000 in
/-- Equation (6.1) for each actual returned routed branch on these children. -/
theorem epochBound (q : E.F.Hist (E.run c).flat) :
    (E.term c q).val.route.potential S.weight / (S.fanIn : ℝ)^S.rounds ≤
      maximumLeaf S.positiveFanIn id (fun i => (c i).val.route.potential S.weight)/2 +
      S.error*Fintype.card (Cube D → Deck (depth S start t+1)) := by
  have h := (E.run c).output.bound q
  rw [funext (E.run c).originalPotential] at h
  have left := reindexRoutes_potential (levels S deep ht).2.1 ((E.run c).output.out q).routes.flatten S.weight
  have inputs : (fun i => (routes deep ht c i).potential S.weight) =
      (fun i => (c i).val.route.potential S.weight) :=
    funext fun i => reindexRoutes_potential (levels S deep ht).2.2.symm _ _
  rw [inputs,(levels S deep ht).2.2] at h
  have heq : (E.term c q).val.route.potential S.weight = ((E.run c).output.out q).routes.potential S.weight :=
    left.trans (((E.run c).output.out q).routes.flatten_potential S.weight)
  rw [heq]
  exact h

end Epoch
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedEnrichedEpochRecords

/-! # Physical records on the richer named processor state

The true machine keeps its incoming cable order, outgoing cable order and
auxiliary words throughout each inner history. Its stage measurements and
retained records apply to that exact geometric view of the named state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution

open Crossing Epoch Epoch.Round Cover Shortening Packing Catalog Adaptive
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {view : S.GeometricView d P bits A} {F : S.EnrichedProgram d view}
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget} (run : EnrichedExecution F input route)
    (fields : ∀ i, RecordData (input i).layout)

/-- Input box fields transported to the very input installed at this leaf. -/
def inputFields (i : Fin (S.fanIn^S.rounds)) : RecordData (run.initialSites i).pack.layout :=
  cast (congrArg (fun p : Pack D P bits K => RecordData p.layout) (run.originalPack i).symm) (fields i)

/-- The corresponding initial local bounds hold at the real input cover depth. -/
theorem inputFields_bound (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) :
    ∀ i t, @localRecords D (Port S.fanIn P 0) (portFintype (P := P)) (width bits S.fanIn 0)
      (run.initialSites i).pack.layout ex (run.inputFields fields i).prior (run.inputFields fields i).payload
      (fun v => reduceMove (S.level d 0) ((run.initialSites i).routes.origin v) = t) ≤ M := by
  intro i
  exact RecordData.transfer_site_cap (S.start_level d) (run.originalPack i) (run.originalRoutes i) (fields i) ex M
    (fun t => by
      have heq : (portFintype (P := P) (k := S.fanIn) (b := 0) : Fintype P) = ‹Fintype P› := Subsingleton.elim _ _
      change @localRecords D P (portFintype (P := P) (k := S.fanIn) (b := 0)) bits (input i).layout ex
        (fields i).prior (fields i).payload (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M
      rw [heq]; exact hm i t)

/-- The installed metadata in the selected output of this native histogram. -/
noncomputable def recordFields (names : F.SaveNames) (q : F.Hist run.flat) :
    RecordData (flattenPack S.rounds (F.terminal run.flat q).pack).layout :=
  let r := F.siteRecords names run.flat run.initialSites (run.inputFields fields) q
  ⟨r.prior,r.payload⟩

/-- Both modes of the local cap use the same named histories and the same
public terminal motions, including when child sidecar fields differ. -/
theorem recordCertificate (names : F.SaveNames)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (S.source.pattern i).record) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) :
    ∀ q t, 1+localRecords (flattenPack S.rounds (F.terminal run.flat q).pack).layout ex
      (run.recordFields fields names q).prior (run.recordFields fields names q).payload
      (fun v => reduceMove (d+1) ((run.output.out q).routes.flatten.origin v) = t) ≤ S.recordFactor*(1+M) :=
  fun q t => F.siteRecords_bound names (fun i => (S.source.pattern i).record) cert
    run.flat run.initialSites (run.inputFields fields) ex M (run.inputFields_bound fields ex M hm) q (run.output.out q) t

end PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution

end BorderVNP
end Computability
end OAI

end
