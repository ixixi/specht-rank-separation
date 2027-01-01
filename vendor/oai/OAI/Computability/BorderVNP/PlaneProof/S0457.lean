module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0426
public import OAI.Computability.BorderVNP.PlaneProof.S0433
public import OAI.Computability.BorderVNP.PlaneProof.S0220
public import OAI.Computability.BorderVNP.PlaneProof.S0270
public import OAI.Computability.BorderVNP.PlaneProof.S0451
public import OAI.Computability.BorderVNP.PlaneProof.S0290
public import OAI.Computability.BorderVNP.PlaneProof.S0413B
public import OAI.Computability.BorderVNP.PlaneProof.S0385
public import OAI.Computability.BorderVNP.PlaneProof.S0451B
public import OAI.Computability.BorderVNP.PlaneProof.S0358

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockTally

/-! # Charging the aligned tally and final lead-team reader

Sparse work is counted on the physically emitted cell reports and owned
vertices. The remaining work processes the complete rectangular table of
team subtotals. Both that rectangle and the lead team's exact staged reader
fit one fixed polynomial in the chosen reader charge and the number of teams.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM DiagonalTallyRAM DiagonalTallyMaterialize DiagonalTallyCellReports
open ResidueRates DiagonalResidueRAM Filter

/-- Sparse, rectangular and fixed scalar charges of the complete aligned
arena. The count and the materializer's bit visits use the actual record list. -/
theorem alignedWork_le (a : Arena) {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (vertices : ℕ) (record : Fin vertices → Operand) (cube : ∀ j, (record j).digits.length=1)
    (pubWords powers w : ℕ) (countFields : cs.length*(l.gadgets+l.gadgets*l.countWidth) ≤ pubWords)
    (use : teamWeighted cs ≤ powers) (count : a.count=(cellOperands cs q ++ List.ofFn record).length)
    (width : a.width ≤ w) :
    let os := cellOperands cs q ++ List.ofFn record
    alignTallies.slots+allocateTallies.slots+a.work w os ≤
      64*(pubWords+powers+vertices)+512*(a.teams+1)*(a.dim+1)*(w+1) := by
  intro os
  have mat := materialize_charge cs q vertices record cube pubWords powers countFields use
  have simple : a.count ≤ pubWords+powers+vertices := by
    rw [count,List.length_append,List.length_ofFn,(actual_operand_sizes cs q).1]
    rw [Nat.mul_add] at countFields
    omega
  change 16+21*os.length+8*(os.map fun o => o.digits.length).sum+1 ≤ 16+1+21*pubWords+29*(powers+vertices) at mat
  change 14+49+(16+21*os.length+8*(os.map fun o => o.digits.length).sum+1+(11+4*a.dim+1)+
    (19+22+20+18+(13*a.count+3)+(8*(a.teams*a.dim)*(a.width+1)+8)+(6*a.dim+1)+((5*a.teams+8)*a.dim+1))+
    19+10*(a.dim*w)+1) ≤ _
  calc
    _ ≤ 14+49+(17+21*pubWords+29*(powers+vertices)+(11+4*a.dim+1)+
      (19+22+20+18+(13*(pubWords+powers+vertices)+3)+(8*(a.teams*a.dim)*(w+1)+8)+(6*a.dim+1)+
      ((5*a.teams+8)*a.dim+1))+19+10*(a.dim*w)+1) := by gcongr
    _ ≤ _ := by ring_nf; omega

/-- Aligned allocation and all tally stages execute on the emitted count/use
descriptors and vertex suffix. The serialized words are the exact natural
team sums. The sparse bound counts only occupied descriptors and bits. -/
theorem aligned_natural_run {w : ℕ} (a : Arena) {l : ReportLayout} (cs : List (ReportCell l))
    (q : ReportCursor) (vertices : ℕ) (record : Fin vertices → Operand) (cube : ∀ j, (record j).digits.length=1)
    (pubWords powers : ℕ) (countFields : cs.length*(l.gadgets+l.gadgets*l.countWidth) ≤ pubWords)
    (use : teamWeighted cs ≤ powers) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (ptr : ℕ) (rows : Fin a.teams → Fin a.dim → ℕ) :
    let os := cellOperands cs q ++ List.ofFn record
    a.alignedSeed pub m ptr → ∀ fit : a.Fits w (pub 0).val, (pub 0).val+101 < 2^w →
    supplied m a.fresh ptr os →
    (∀ j, operandReads ptr os j → outsidePointers (pub 0).val j ∧ j≠(pub 0).val+34) →
    (∀ j, a.raw≤j → j<a.raw+(a.teams*a.dim)*a.width → outsidePointers (pub 0).val j ∧ j≠(pub 0).val+34) →
    os.length=a.count → (∀ o∈os,o.pair.1<a.dim) →
    DiagonalTallyBits.WordsAt m a.raw (DiagonalTallyRAM.broadcast a.width rows) →
    (∀ c,a.localRow os c.val=rows ⟨a.team,fit.team⟩ c) →
    (∀ i c,rows i c<2^a.width) → (∀ c,∑ i, rows i c<2^w) →
    ∃ es t m', Runs pub mac alignedAllocateAndEvaluate s m es t m' ∧
      traceCost es ≤ 64*(pubWords+powers+vertices)+512*(a.teams+1)*(a.dim+1)*(w+1) ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin a.dim, ∀ j<w, m' ((a.bitFrame w).dst+(c.val*w+j))=word w (((∑ i,rows i c).testBit j).toNat) := by
  intro os seed fit header ops opSep rawSep count coords bits localCounts rowFit sumFit
  obtain ⟨es,t,mt,run,cost,trace,out⟩ := alignedAllocateAndEvaluate_natural_runs a pub mac s m os ptr rows
    seed fit header ops opSep rawSep count coords bits localCounts rowFit sumFit
  exact ⟨es,t,mt,run,cost.trans (alignedWork_le a cs q vertices record cube pubWords powers w
    countFields use count.symm fit.width),trace,out⟩

/-- The exact lead-team staging and gate/guess scan fit the same charge as
the selected finite-field verifier. The other teams' seven instructions
fit the same upper bound. -/
theorem leadTicks_le (x : ReaderSizes) (k v : ℕ) (hv : v ≤ x.guessBits) :
    max 7 (6+(prepareTicks x.publicBits k x.word+ticks k v)) ≤ 7+x.stagedCharge k := by
  let B := x.publicBits+x.guessBits+k+x.word
  have h := staged_ticks_le (u:=x.publicBits) (k:=k) (v:=v) (w:=x.word) (B:=B)
    (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega)
  dsimp only [ReaderSizes.stagedCharge]
  dsimp only [B] at h
  omega

/-- For either physical team role, every returning actual lead fragment is
charged to its staged certificate. The word-room and source premises are
needed only for the reader invoked on team zero. -/
theorem lead_traceCost {w u v k : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (x : ReaderSizes) (hu : u=x.publicBits) (hw : w=x.word) (hv : v ≤ x.guessBits)
    (s : Bank w) (mem : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : VPVNP.BooleanTranscript.Circuit (Fin u ⊕ Fin v) k) (bits : Fin u → Bool)
    (zero : mem (pub 0).val = 0 → DiagonalResidueRAM.Layout base start dense src v k w ∧ (pub 0).val+30<2^w ∧
      packFrame pub mem dense start (6+3*k+u) ∧
      DiagonalTallyBits.WordsAt mem dense ((payload w base start c src).map wordBits) ∧
      ∀ i, mem (src i)=wordBit w (bits i))
    {es t mt} (run : Runs pub mac leadEntry s mem es t mt) : traceCost es ≤ 7+x.stagedCharge k := by
  have bound := leadTicks_le x k v hv
  by_cases h : mem (pub 0).val = 0
  · obtain ⟨L,frameFit,pack,advice,source⟩ := zero h
    obtain ⟨_,_,_,cost,_⟩ := lead_zero_ticks pub mac s mem base start dense src c bits L frameFit pack advice source h run
    rw [cost,hu,hw]
    exact (le_max_right ..).trans bound
  · rw [(lead_other_ticks h run).1]
    exact (le_max_left ..).trans bound

/-- Actual rectangular word work and the final reader fit one polynomial of
the stage certificate. The public pin and count input widths cover every
local coordinate when the transmitted subtotal has at least one bit. -/
theorem readerRectangle_le (x : ReaderSizes) (k R : ℕ) (tally : 1 ≤ x.tally) :
    512*(R+1)*(x.h+x.labels+1)*(x.word+1) + (7+x.stagedCharge k) ≤
      1024*(R+1)*(x.stagedCharge k+1)^2 := by
  let C := x.stagedCharge k
  have dim0 : x.h+x.labels ≤ (x.h+x.labels)*x.tally := Nat.le_mul_of_pos_right _ tally
  have dim : x.h+x.labels ≤ C := by dsimp only [C,ReaderSizes.stagedCharge,ReaderSizes.publicBits]; omega
  have word : x.word ≤ C := by
    have sq := Nat.le_self_pow (by decide : 2 ≠ 0) (x.publicBits+x.guessBits+k+x.word+1)
    dsimp only [C,ReaderSizes.stagedCharge]
    omega
  have rect : 512*(R+1)*(x.h+x.labels+1)*(x.word+1) ≤ 512*(R+1)*(C+1)^2 := by
    rw [pow_two,← Nat.mul_assoc]
    gcongr
  change _ + (7+C) ≤ 1024*(R+1)*(C+1)^2
  calc
    _ ≤ 512*(R+1)*(C+1)^2+(7+C) := Nat.add_le_add_right rect _
    _ ≤ _ := by ring_nf; omega

/-- The geometric stretch absorbs all dense native tally work and the
lead-team entry call uniformly over the later chosen chart and layout. -/
theorem eventually_readerRectangle {σ ρ : ℝ} (positive : 0 < σ) (gap : σ<ρ)
    (ceiling : ℕ → ℕ) (poly : VPVNP.PolynomiallyBounded ceiling) (A C E J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : ReaderSizes) (k R : ℕ), let M := Diagonal.adviceScale σ ρ n
      R ≤ E*(M+1)^J → x.stagedCharge k ≤ A*(ceiling M+1)^C → 1 ≤ x.tally →
      512*(R+1)*(x.h+x.labels+1)*(x.word+1)+(7+x.stagedCharge k) < Diagonal.stretch ρ n := by
  let R (M : ℕ) := E*(M+1)^J
  let K (M : ℕ) := A*(ceiling M+1)^C
  let bound (M : ℕ) := 1024*(R M+1)*(K M+1)^2
  have r : VPVNP.PolynomiallyBounded R := (VPVNP.PolynomiallyBounded.const E).mul
    ((VPVNP.PolynomiallyBounded.id.add (.const 1)).pow J)
  have c : VPVNP.PolynomiallyBounded K := (VPVNP.PolynomiallyBounded.const A).mul ((poly.add (.const 1)).pow C)
  have b : VPVNP.PolynomiallyBounded bound := ((VPVNP.PolynomiallyBounded.const 1024).mul
    (r.add (.const 1))).mul ((c.add (.const 1)).pow 2)
  filter_upwards [Diagonal.polynomial_at_adviceScale_lt_batch positive gap b] with n room
  intro x k teams M teamSize entry tally
  apply (readerRectangle_le x k teams tally).trans_lt
  apply lt_of_le_of_lt _ room
  change _ ≤ 1024*(R M+1)*(K M+1)^2
  gcongr

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointPositiveProgram

/-! # Joint weighted preparations of the real positive signed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator BorderVNP.Cube

open scoped BigOperators Classical

variable {dim box lanes selectors symbols w : ℕ} (id : TableEntry dim box lanes selectors symbols → ℕ)
    (gen : Fragment IO) (n : ℕ)

/-- Concrete returning state after the packet boot on a team of the
positive branch, with the private-call and total budgets on that state. -/
structure PositiveTeam (w : ℕ) where
  /-- Public word registers fixed in the genuine processor header. -/
  pub : Arg → Word w
  /-- The fixed private routine table; slot zero executes the cell generator. -/
  routines : TeamOpcode.Macros w 8
  /-- Post-boot register file and the physically initialized shared memory. -/
  bank : Bank w
  /-- Shared memory at entry to the positive branch. -/
  memory : Memory w
  /-- Number of independent substituted bits on this team (zero off the lead team). -/
  guessWidth : ℕ
  /-- All and only genuine returns from the signed machine's pin preparation. -/
  pins : (Fin guessWidth → Bool) ≃ Pins.Return pub (install gen n routines) bank memory
  /-- Ticks already charged by the actual startup. -/
  used : ℕ
  /-- Initial native cutoff from the physical packet. -/
  limit : ℕ
  /-- Native burst allowance. -/
  burst : ℕ
  /-- Room for each actual bounded cell burst. -/
  burstFit : TeamScales.width n (1/2) ≤ burst
  /-- Addressability of the native cell-dispatch prefix. -/
  frameFit : (pub 0).val+15 < 2^w
  /-- Directory extent for every returning preparation. -/
  room : ∀ b (p : SignedPreps id pub routines gen n bank memory pins b),
    let f := Frame.ofMemory pub p.val.2.2
    f.base+3*f.count ≤ 2^w
  /-- Physically addressed sparse cell inputs and their genuine generator receipts. -/
  cells : ∀ b (p : SignedPreps id pub routines gen n bank memory pins b),
    GeneratedCells gen n pub p.val.2.2
  /-- Bounds for the actual preparation, private calls, deterministic tally and residue reader. -/
  window : SignedStageWindow id pub routines gen n bank memory pins used limit

namespace PositiveTeam

variable {id gen n} (S : PositiveTeam id gen n w)

/-- The substituted local pin guess and actual physical preparation return. -/
abbrev Prefix := Σ b : Fin S.guessWidth → Bool,
  SignedPreps id S.pub S.routines gen n S.bank S.memory S.pins b

/-- Finiteness follows from the charged public-stage runs, also on rejected
continuations, so the sum retains the whole true prefix domain. -/
noncomputable instance prefixFinite : Fintype S.Prefix := by
  letI (b : Fin S.guessWidth → Bool) := @Fintype.ofFinite _ (S.window.preparationFinite id S.pub S.routines
    gen n S.bank S.memory S.pins b)
  unfold Prefix
  infer_instance

/-- Memory produced by this actual prefix, including its materialized cell directory. -/
abbrev postMemory (p : S.Prefix) := p.2.val.2.2

/-- Genuine sparse private input contract for that preparation's own frame. -/
noncomputable abbrev generated (p : S.Prefix) := S.cells p.1 p.2

/-- Signed contribution of the exact native events preceding the private call. -/
def prefixWeight (p : S.Prefix) := pathWeight p.2.val.1

private theorem native_positive (c : Code) (native : c.nativeOnly = true) : c.positive = true := by
  induction c <;> simp_all [Code.nativeOnly,Code.positive,Bool.and_eq_true]

/-- The true preparation uses only ordinary bit choices and unsigned RAM
operations, so its entire chronological prefix contributes one. -/
theorem prefixWeight_one (p : S.Prefix) : S.prefixWeight p = 1 := by
  apply List.prod_eq_one
  intro v hv
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  change TeamRAM.Sign.value a.sign = 1
  rw [(p.2.property.positive (native_positive _ (signedPrepare_nativeOnly id))) a ha]
  rfl

/-- Actual deterministic subtotal check followed by the lead-team matrix
entry count, or the other team's unit check. -/
noncomputable def readerWeight (p : S.Prefix) :=
  let mac := install gen n S.routines
  tallyValue S.pub mac (cellBank S.pub mac p.2.val.2.1 p.2.val.2.2) p.2.val.2.2
    signedOccurrences signedOccurrences_deterministic

/-- The bounded positive body factors through its actual local prefix,
independent owned cell calls and deterministic subtotal continuation. -/
theorem local_sum (hn : 1 ≤ n) :
    boundedValue (signedBody id) S.pub (install gen n S.routines) S.bank S.memory
      (S.limit-S.used) S.burst (n^25) =
      ∑ p : S.Prefix, S.prefixWeight p * ((S.generated p).product * S.readerWeight p) := by
  let (b : Fin S.guessWidth → Bool) := @Fintype.ofFinite _ (S.window.preparationFinite id S.pub S.routines
    gen n S.bank S.memory S.pins b)
  have source := signedBody_bounded_product id S.pub S.routines gen n S.bank S.memory S.pins S.window hn S.burst
    S.burstFit S.frameFit S.room S.cells
  refine source.trans ?_
  exact (Fintype.sum_sigma (fun p : S.Prefix => S.prefixWeight p * ((S.generated p).product * S.readerWeight p))).symm

end PositiveTeam

/-- Complete product on all agreeing positive-branch teams. The remaining
indices are true joint native prefixes and one independently guessed private
bit vector per actually owned cell. -/
theorem joint_positive_program {teams : ℕ} (hn : 1 ≤ n) (S : Fin teams → PositiveTeam id gen n w)
    (joint : ∀ a : (u : Fin teams) → (S u).Prefix,
      JoinedCells (fun u => (S u).pub) (fun u => (S u).postMemory) (fun u => (S u).generated) a) :
    (∏ u, boundedValue (signedBody id) (S u).pub (install gen n (S u).routines)
      (S u).bank (S u).memory ((S u).limit-(S u).used) (S u).burst (n^25)) =
      ∑ a : (u : Fin teams) → (S u).Prefix, ∑ z : (joint a).Private,
        (∏ u, (S u).prefixWeight (a u)) * (joint a).privateWeight z * (∏ u, (S u).readerWeight (a u)) := by
  refine (Finset.prod_congr rfl fun u _ => (S u).local_sum hn).trans ?_
  exact joint_private_sum (fun u => (S u).pub) (fun u => (S u).postMemory) (fun u => (S u).generated)
    (fun u => (S u).prefixWeight) (fun u => (S u).readerWeight) joint

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenSharedNode

/-! # One native node for geometry, work, clipped intervals and the complete row tape

The measured selector and checked successor are run on the same old words. The
actual histogram, earlier immutable rows and the new geometry remain accessible
to the record writers. Vacant old widths are masked once before all writers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Shared

open Crossing Shortening Shortening.PublicDenseReceipt Shortening.SeedIntervals Shortening.StaticRows
open DirectoryCircuit CellAddressCircuit PackedHistoryCircuit VPVNP.VerifierNetwork
open scoped Classical

/-- Source, measured old fields, returned widths and guard before masking. -/
abbrev Front (Input Measured Widths : Type) := Input ⊕ (Measured ⊕ (Widths ⊕ Unit))
/-- The whole shared assignment after computing the old-width mask. -/
abbrev Context (Input Measured Widths : Type) (rows w : ℕ) := OldFields.Pin (Front Input Measured Widths) rows w

/-- The measured old operand in the unmasked source. -/
def operand {X Y Z : Type} (y : Y) : Front X Y Z := .inr (.inl y)
/-- An original child or histogram bit in the masked shared source. -/
def input {X Y Z : Type} {rows w : ℕ} (x : X) : Context X Y Z rows w := .inl (.inl x)
/-- A selected measurement bit in the masked shared source. -/
def selected {X Y Z : Type} {rows w : ℕ} (y : Y) : Context X Y Z rows w := .inl (operand y)
/-- A returned geometry or width bit in the masked shared source. -/
def widths {X Y Z : Type} {rows w : ℕ} (z : Z) : Context X Y Z rows w := .inl (.inr (.inr (.inl z)))
/-- The bank acceptance flag emitted by the checked width and geometry pass. -/
def guard {X Y Z : Type} {rows w : ℕ} : Context X Y Z rows w := .inl (.inr (.inr (.inr ())))
/-- One of the two shared Boolean constant wires. -/
def literal {X Y Z : Type} {rows w : ℕ} (b : Bool) : Context X Y Z rows w := .inr (.inr b)

variable {D rows w : ℕ} {Input MeasuredInput A Widths : Type}
    [Fintype Input] [Fintype MeasuredInput] [Fintype Widths] (O : Operands MeasuredInput A D rows w)
    (fromGeo : MeasuredInput → Input) (next : Frame Input (Widths ⊕ Unit))

/-- Run both selected passes and keep every original histogram and child tape wire. -/
noncomputable def front : Frame Input (Front Input O.Pin Widths) :=
  (parallelFrame (O.frame.subst (Frame.initial fromGeo)) next).withInput

/-- The sole preparatory mask for old holes and the two shared literal wires. -/
noncomputable def source : Frame Input (Context Input O.Pin Widths rows w) :=
  (OldFields.frame (mapPins (operand (X := Input) (Z := Widths)) O.pop) (mapColumns operand O.col)).subst
    (front O fromGeo next)

theorem source_size : (source O fromGeo next).size ≤ O.frame.size+next.size+(rows*w+2)*3 := by
  simp only [source,front,Frame.subst_size,Frame.initial_size,zero_add,Frame.withInput_size,parallelFrame_size]
  exact Nat.add_le_add_left (OldFields.frame_size _ _) _

theorem source_input (x : Input → Bool) (z : Input) :
    (source O fromGeo next).eval x (input z) = x z := by
  simp only [source,input,Frame.subst_eval,OldFields.original,front,Frame.withInput_eval_inl]

theorem source_selected (x : Input → Bool) (z : O.Pin) :
    (source O fromGeo next).eval x (selected z) = O.frame.eval (x ∘ fromGeo) z := by
  simp only [source,selected,operand,Frame.subst_eval,OldFields.original,front,Frame.withInput_eval_inr,
    parallelFrame_eval_inl]
  exact congrArg (fun y => O.frame.eval y z) (funext fun j => Frame.initial_eval fromGeo x j)

theorem source_widths (x : Input → Bool) (z : Widths) :
    (source O fromGeo next).eval x (widths z) = next.eval x (.inl z) := by
  simp only [source,widths,Frame.subst_eval,OldFields.original,front,Frame.withInput_eval_inr,parallelFrame_eval_inr]

theorem source_guard (x : Input → Bool) :
    (source O fromGeo next).eval x guard = next.eval x (.inr ()) := by
  simp only [source,guard,Frame.subst_eval,OldFields.original,front,Frame.withInput_eval_inr,parallelFrame_eval_inr]

theorem source_literal (x : Input → Bool) (b : Bool) :
    (source O fromGeo next).eval x (literal b) = b := by
  simp only [source,literal,Frame.subst_eval,OldFields.literal]

variable {Tape : Type} [Fintype Tape] (emit : Frame (Context Input O.Pin Widths rows w) Tape)

/-- The width-augmented geometry and guard keep their checked outputs; the complete
tape is installed next to them in the very same returned node. -/
noncomputable def install : Frame Input ((Widths ⊕ Tape) ⊕ Unit) :=
  (emit.withInput.select (Sum.elim (Sum.elim (Sum.inl ∘ widths) Sum.inr) (fun _ => .inl guard))).subst
    (source O fromGeo next)

theorem install_size : (install O fromGeo next emit).size ≤
    O.frame.size+next.size+(rows*w+2)*3+emit.size := by
  simp only [install,Frame.subst_size,Frame.select_size,Frame.withInput_size]
  exact Nat.add_le_add_right (source_size O fromGeo next) _

theorem install_widths (x : Input → Bool) (z : Widths) :
    (install O fromGeo next emit).eval x (.inl (.inl z)) = next.eval x (.inl z) := by
  simp [install,source_widths]

theorem install_guard (x : Input → Bool) :
    (install O fromGeo next emit).eval x (.inr ()) = next.eval x (.inr ()) := by
  simp [install,source_guard]

theorem install_tape (x : Input → Bool) (z : Tape) :
    (install O fromGeo next emit).eval x (.inl (.inr z)) = emit.eval ((source O fromGeo next).eval x) z := by
  simp [install]

end Packing.Inherited.FrozenTape.Shared

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenSeedFormatSize

/-! # The size of the initial immutable row directory

A grouped tile has one box, one port and at most two incidence rows for each
direction. The bottom rectangle counts one site and one cable for each
tile and direction respectively. Thus twice its physical row count suffices,
including when a directed edge loops back to its starting tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch Packing Packing.DeckGrid Packing.Inherited
open Packing.Inherited.FrozenTape Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open TeamContraction ParseBatch ParseBatchVerifier Prewire TeamScales
open scoped Classical BorderVNP.Epoch.Cube

variable {D n r d teams time pins link inner : ℕ} {Edge : Type}
    (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (copies : ℕ)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "P₀" => physicalRows (SelectedSchedule.bottom (D := D) (d+1))
local notation3 "fmt" => seedFormat G order position copies
local notation3 "channels" => (groupedGridRows G axes d order position copies).edge
local notation3 "groups" => (Equiv.refl (Fin tiles)).toEmbedding
local notation3 "rs₀" => Seed.rows n r order position channels groups copies

private theorem bottom_count :
    tiles*(2+2*Fintype.card (Direction axes)) = 2*P₀ := by
  simp only [physicalRows, SelectedSchedule.bottom, Shortening.PublicCapacity.gridShape,
    GridHosts.tileCount, CoverScale.sites, Fintype.card_fun, Fintype.card_fin]
  ring

/-- Two physical rectangles hold every reserved public row of the actual birth format. -/
theorem seedFormat_rows : Fintype.card (fmt).Rows ≤ 2*P₀ := by
  have h : Fintype.card (fmt).Rows = Fintype.card (Bottom.Row rs₀ 0) := Fintype.card_congr (Equiv.refl _)
  rw [h]
  simpa only [Nat.add_zero, bottom_count] using
    Seed.row_slots n r order position channels groups copies 0

/-- Every real row contributes at most nine scalar words of the common width. -/
theorem seedFormat_payload : Fintype.card (fmt).Payload ≤ 2*P₀*9*w := by
  have h : Fintype.card (fmt).Payload = Fintype.card (Bottom.Payload rs₀ 0 w) := Fintype.card_congr (Equiv.refl _)
  rw [h]
  simpa only [bottom_count] using
    Seed.payload_slots n r order position channels groups copies 0 w

/-- Full pin count at any chosen owner width, including active flags and all scalar bits. -/
theorem seedFormat_pins (ownerWidth : ℕ) :
    Fintype.card (FrozenTape.Pins (fmt).Rows (fmt).Payload ownerWidth) ≤ 2*P₀*(1+ownerWidth+9*w) := by
  have h : Fintype.card (FrozenTape.Pins (fmt).Rows (fmt).Payload ownerWidth) =
      Fintype.card (FrozenTape.Pins (Bottom.Row rs₀ 0) (Bottom.Payload rs₀ 0 w) ownerWidth) :=
    Fintype.card_congr (Equiv.refl _)
  rw [h]
  have count := Seed.pin_count n r order position channels groups copies 0 w ownerWidth
  simp only [Nat.add_zero, bottom_count] at count
  exact count.trans_eq (by ring)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenSelectedCarry

/-! # Uniform cost of the literal carried-tape circuit of a selected round -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch Shortening Shortening.PublicCapacity Diagonal Filter TeamScales
open PackedHistoryCircuit PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork
open CellPacketGeometry.LiveWords
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- At every selected subround the actual finite schema's row count pays
for the literal fixed carry circuit used by the named saved-directory proof.
The one coefficient is chosen before the input, parallelism and base format. -/
theorem eventually_stage_carry {a x : ℕ} (s : EpochScales S a x) (C₀ : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let w := 60*logWidth r n
      ∀ base : Format, Fintype.card base.Rows ≤ C₀*physicalRows (bottom (D := D) start) →
      S.floor+1+S.drop*(epochs s.τ n) ≤ start →
      ∀ t < epochs s.τ n, ∀ j : Fin S.rounds,
        let shape := before S start t j
        let fmt := stage S start w base t j
        ∀ {σ : Type*} [Fintype σ] (oldRoom : shape.sites ≤ 2^w) (newRoom : S.fanIn*shape.sites ≤ 2^w)
          (childPin : Fin S.fanIn × Pins fmt.Rows fmt.Payload w → σ),
          (carryFrame oldRoom newRoom childPin).size ≤ rowWork C V (logWidth r n) 4 (shape.parallel S.fanIn) := by
  obtain ⟨C,hC⟩ := eventually_carry_cost S s C₀
  refine ⟨C,?_⟩
  filter_upwards [hC] with n budget
  intro r hr start V w base small deep t ht j shape fmt σ inst oldRoom newRoom childPin
  apply (carryFrame_size oldRoom newRoom childPin).trans
  apply budget r hr (Fintype.card base.Rows) small t ht j
  exact (stage_slots S start w base deep ht j j.isLt.le).le

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end
