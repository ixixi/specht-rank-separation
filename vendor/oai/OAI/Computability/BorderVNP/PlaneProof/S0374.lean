module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0365
public import OAI.Computability.BorderVNP.PlaneProof.S0101
public import OAI.Computability.BorderVNP.PlaneProof.S0337
public import OAI.Computability.BorderVNP.PlaneProof.S0317
public import OAI.Computability.BorderVNP.PlaneProof.S0296
public import OAI.Computability.BorderVNP.PlaneProof.S0117
public import OAI.Computability.BorderVNP.PlaneProof.S0307

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedVertexCount

/-! # Publishing the owned vertex count from the actual record cursor

The native directory uses three words for each vertex. The start fragment
reads its base from frame field 78. The finish fragment measures the distance
from that base and publishes its quotient by three in field 46. Both routines
run with a unique unsigned trace of fixed length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

/-- Store the directory count in its public frame word. -/
def publishVertexCount {w : ℕ} (m : Memory w) (frame count : ℕ) : Memory w :=
  Function.update m (frame+46) (Fin.ofNat (2^w) count)

/-- The directory count can be read back at the actual frame address. -/
theorem publishVertexCount_here {w : ℕ} (m : Memory w) (frame count : ℕ) (fit : count < 2^w) :
    readings (publishVertexCount m frame count) (frame+46) = count := by
  simp [publishVertexCount,readings,Fin.ofNat,Nat.mod_eq_of_lt fit]

/-- Every word outside the directory count is preserved. -/
theorem publishVertexCount_other {w : ℕ} (m : Memory w) (frame count x : ℕ) (hx : x ≠ frame+46) :
    publishVertexCount m frame count x = m x := Function.update_of_ne hx ..

/-- The directory startup has four real opcode slots. -/
theorem startVertices_slots : startVertices.slots = 4 := rfl

/-- The two frame accesses and three arithmetic instructions occupy eleven slots. -/
theorem finishVertices_slots : finishVertices.slots = 11 := rfl

variable {w : ℕ}

private def straight : Code → Bool
  | .seq a b => straight a && straight b
  | c => c.isAtom

private theorem straight_length {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub mac c s m es t mt)
    (h : straight c = true) : es.length = c.slots := by
  induction run with
  | @atom c _ _ _ _ _ _ hc _ _ => cases c <;> simp_all [Code.isAtom,Code.slots]
  | seq _ _ ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    rw [List.length_append,Code.slots,ih a,jh b]
  | ifEq | ifLt | choose | whileDone | whileStep => contradiction

private theorem exactReturn {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} {k : ℕ} {P : Bank w → Memory w → Prop}
    (r : TraceRun pub mac c s m [] k P) (run : Runs pub mac c s m es t mt)
    (det : c.deterministic = true) (line : straight c = true) :
    TraceOK es [] c.slots ∧ traceCost es = c.slots ∧ P t mt := by
  obtain ⟨_,_,_,first,good,_,post⟩ := r
  obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic det run
  have size := straight_length first line
  exact ⟨size ▸ good,(first.deterministic_cost det).trans size,post⟩

/-- Start the owned-vertex directory by reading field 78 into the word cursor. -/
theorem startVertices_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame base : ℕ) (hf : readings pub 0 = frame)
    (fit : frame+78 < 2^w) (ptr : readings m (frame+78) = base) :
    TraceRun pub mac startVertices s m [] 4 (fun t mt => readings t 7 = base ∧ mt = m) := by
  have safe := readFrame_fixedSafe 7 78 (readings pub) (.ofWords s m) w (by simpa [hf] using fit)
  apply (traceRun_unsigned (startVertices.runFixed pub mac s m safe) (by decide)).mono le_rfl
  intro t mt eqn
  have value := congrArg (fun z : NatState => z.reg 7) eqn
  have memory := congrArg NatState.mem eqn
  simp (config := {decide := true}) [startVertices,readFrame_fixedEval,NatState.ofWords,hf,ptr] at value memory
  exact ⟨value,funext fun j => Fin.ext (congrFun memory j)⟩

/-- Every actual return of the start routine has exactly four ordinary ticks,
no choice bits, and the register and memory described by the directory frame. -/
theorem startVertices_return {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} {frame base : ℕ} {es t mt}
    (hf : readings pub 0 = frame) (fit : frame+78 < 2^w) (ptr : readings m (frame+78) = base)
    (run : Runs pub mac startVertices s m es t mt) :
    TraceOK es [] 4 ∧ traceCost es = 4 ∧ readings t 7 = base ∧ mt = m :=
  exactReturn (startVertices_run pub mac s m frame base hf fit ptr) run (by decide) (by decide)

private theorem finish_raw (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame base : ℕ) (hf : readings pub 0 = frame)
    (fit : frame+78 < 2^w) (ptr : readings m (frame+78) = base) (hlo : base ≤ readings s 7) :
    TraceRun pub mac finishVertices s m [] 11 (fun t mt => readings t 7 = readings s 7 ∧
      mt = publishVertexCount m frame ((readings s 7-base)/3)) := by
  let n := (readings s 7-base)/3
  have nf : n < 2^w := (Nat.div_le_self ..).trans_lt ((Nat.sub_le ..).trans_lt (s 7).isLt)
  have val : (Fin.ofNat (2^w) n).val = n := Nat.mod_eq_of_lt nf
  have safeR := fun z => readFrame_fixedSafe 54 78 (readings pub) z w (by simpa [hf] using fit)
  have cap46 : frame+46 < 2^w := by omega
  have c3 : 3 < 2^w := by omega
  have safe : finishVertices.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [finishVertices,Code.block,Code.fixedSafe,Code.fixedEval,
      readFrame_fixedEval,writeFrame,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,
      NatState.ofWords,hf,ptr,safeR,c3,hlo,cap46]
    omega
  apply (traceRun_unsigned (finishVertices.runFixed pub mac s m safe) (by decide)).mono le_rfl
  intro t mt eqn
  have cursor := congrArg (fun z : NatState => z.reg 7) eqn
  have memory := congrArg NatState.mem eqn
  simp (config := {decide := true}) [finishVertices,Code.block,Code.fixedEval,readFrame_fixedEval,
    writeFrame,Code.evalNat,addressOp,NatState.ofWords,hf,ptr] at cursor memory
  refine ⟨cursor,funext fun j => Fin.ext ?_⟩
  have atJ := congrFun memory j
  by_cases same : j = frame+46
  · subst j
    change (mt (frame+46)).val = (publishVertexCount m frame n (frame+46)).val
    rw [publishVertexCount,Function.update_self,val]
    simpa [n,readings] using atJ
  · simpa [readings,publishVertexCount,same] using atJ

/-- An exact number of appended vertex triples is recorded in field 46. -/
theorem finishVertices_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame base count : ℕ) (hf : readings pub 0 = frame)
    (fit : frame+78 < 2^w) (ptr : readings m (frame+78) = base)
    (cursor : readings s 7 = base+3*count) :
    TraceRun pub mac finishVertices s m [] 11 (fun t mt =>
      readings t 7 = readings s 7 ∧ mt = publishVertexCount m frame count) := by
  have lo : base ≤ readings s 7 := by omega
  have quotient : (readings s 7-base)/3 = count := by omega
  simpa only [quotient] using finish_raw pub mac s m frame base hf fit ptr lo

/-- On a complete triple boundary the published word reconstructs the final cursor,
including an empty directory. Only the count word changes. -/
theorem finish_count (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame base : ℕ) (hf : readings pub 0 = frame)
    (fit : frame+78 < 2^w) (ptr : readings m (frame+78) = base)
    (hlo : base ≤ readings s 7) (aligned : 3 ∣ readings s 7-base) :
    TraceRun pub mac finishVertices s m [] 11 (fun t mt =>
      readings t 7 = base+3*readings mt (frame+46) ∧
      mt = publishVertexCount m frame ((readings s 7-base)/3)) := by
  obtain ⟨n,hn⟩ := aligned
  have cur : readings s 7 = base+3*n := by omega
  have q : (readings s 7-base)/3 = n := by omega
  have nf : n < 2^w := by have := (s 7).isLt; change readings s 7 < 2^w at this; omega
  apply (finishVertices_run pub mac s m frame base n hf fit ptr cur).mono le_rfl
  rintro t mt ⟨h, rfl⟩
  exact ⟨by rw [publishVertexCount_here m frame n nf,h,cur], by rw [q]⟩

/-- Invert any returning finish routine on a directory of exactly `count` triples. -/
theorem finishVertices_return {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} {frame base count : ℕ} {es t mt}
    (hf : readings pub 0 = frame) (fit : frame+78 < 2^w) (ptr : readings m (frame+78) = base)
    (cursor : readings s 7 = base+3*count) (run : Runs pub mac finishVertices s m es t mt) :
    TraceOK es [] 11 ∧ traceCost es = 11 ∧ readings t 7 = readings s 7 ∧
      mt = publishVertexCount m frame count :=
  exactReturn (finishVertices_run pub mac s m frame base count hf fit ptr cursor) run (by decide) (by decide)

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedStrictSideInverse

/-! # Inverting a full native strict side into its physical bits

Extend the actual finite chronological word to a tape. Its owned packet bits
give a physical realization with the same routed input streams. The resulting
native execution is unique all the way through both ordered singleton passes
and the final directory stores.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Physical Physical.Owned Cube.Tally VPVNP.BurstRAM DiagonalResidueRAM Owned

variable {w n d blocks b h K s : ℕ}

/-- The entire strict-side traversal uses only ordinary register, memory and binary-choice instructions. -/
theorem strictSide_nativeOnly (n b h K s : ℕ) : (strictSide n b h K s).nativeOnly = true := by
  have setup := (OwnedRowSetup.packet n b h K s).nativeOnly_of_unsigned (OwnedRowSetup.packet_unsigned ..)
  have vertices := (OwnedVertex.vertexRow n).nativeOnly_of_unsigned (vertexRow_frame n).1
  have swap : OwnedRowSetup.swap.nativeOnly = true := by decide
  simp only [strictSide,strictScatter,packetStage,doubleStage,Code.nativeOnly,setup,
    PacketRowData.loop_nativeOnly,singleStage_nativeOnly,swap,vertices,Bool.and_self]

/-- All fetched PCs in the complete strict-side program carry the native opcode tag. -/
theorem strictSide_native (n b h K s : ℕ) : ∀ pc, (strictSide n b h K s).program.tag pc = .native :=
  Code.program_tag_native _ (strictSide_nativeOnly n b h K s)

variable (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)

/-- The complete public crossing list is invariant under changing private physical words. -/
theorem crossing_exterior (x z) (outside : D.KeepsExterior x z) :
    commonCrossings b D.axis D.pair D.select z (fun q => A.value q.1.val q.2) =
      commonCrossings b D.axis D.pair D.select D.supply (fun q => A.value q.1.val q.2) := by
  have packet (p : Packet n d blocks) : crossingStream b (D.select p) D.axis (z p) =
      crossingStream b (D.select p) D.axis (D.supply p) := by
    simp only [crossingStream_eq_keys]
    apply List.map_congr_left
    intro q _
    exact (outside p).2.2 (q.1,D.axis) q.2 (.inl rfl)
  simp only [commonCrossings,packet]

/-- Every true normal return produces the precise choices and memory of a physical
assignment agreeing with the incoming public words and the untouched side. -/
theorem strictSide_recover (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (ready : SideReady D A pub src r m)
    {es t mt} (run : Runs pub mac (strictSide n b h K s) r m es t mt) :
    ∃ x z, D.KeepsExterior x z ∧
      (∀ p, (D.body p).map Position.routed = ((D.withWords x z).body p).map Position.routed) ∧
      TraceOK es (rowChoices packetTrialValid (D.withWords x z).choices) es.length ∧
      traceCost es ≤ sideCost D A ∧ SideResult (D.withWords x z) A src r m t mt := by
  let bs := es.flatMap TeamRAM.Event.choices
  obtain ⟨x,z,outside,routed,tape⟩ := D.realize_tape (ChoiceTape.extend bs)
  let E := D.withWords x z
  have streams := crossing_exterior D A x z outside
  have inputs : SideReady E A pub src r m := {ready with crosses := streams ▸ ready.crosses}
  obtain ⟨fs,y,my,canon,tr,cost,post⟩ := strictSide_run E A pub mac src r m inputs
  obtain ⟨a,a',compat⟩ := ChoiceTape.compatible bs (ChoiceTape.offset D.privateWidth (packetTrials n d blocks))
  have agree := (congrArg (· ++ a) (tr.2.1.trans tape)).trans compat
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns (strictSide_native n b h K s) canon run agree
  exact ⟨x,z,outside,routed,tr,cost,post⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPaddingBanksFrame

/-! # Preserving scattered words through the vertex directory and row tally -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical Physical.Owned HostAddress RoutingISA VPVNP.BurstRAM DiagonalResidueRAM Tally

variable {n d blocks b h K s w : ℕ} (A : Data n d blocks b h K s)

/-- Actual words needed by the team's scattered singleton and packet banks. -/
def Data.BankWord (a : ℕ) : Prop :=
  (∃ q : SingleSlot n d blocks (h*b), a = A.singleAddr q) ∨
    ∃ p : Packet n d blocks, ∃ j : Fin (bankWidth n b h K s), a = A.packetAddr p+j.val

/-- A subsequent native memory update with the same reserved words preserves every local view. -/
theorem Data.holds_of_words {m m' : Memory w} (eq : ∀ a, A.BankWord a → m' a = m a)
    (x : View n d blocks (h*b)) (old : A.Holds m x) : A.Holds m' x := by
  cases x with
  | single q side => exact (eq _ (Or.inl ⟨q,rfl⟩)).trans old
  | vertex p v => exact A.vertex_congr p v (fun j => eq _ (Or.inr ⟨p,j,rfl⟩)) old

/-- The actual append-only vertex directory preserves every bank word below its start,
and the subsequent native row tally preserves every bank word outside its scratch and totals. -/
theorem Data.post_row_words {scatter final : Memory w} (pair : Symbols d) (high : Bool) (out base scratch : ℕ)
    (below : ∀ a, A.BankWord a → a < out)
    (away : ∀ a, A.BankWord a → PacketTally.Outside n h base scratch a)
    (tally : ∀ a, PacketTally.Outside n h base scratch a →
      readings final a = (OwnedVertex.rowImage (blocks := blocks) A.axis pair high A.packetBase
        (bankWidth n b h K s) (selectorWidth n K h) out (readings scatter) (packetTrials n d blocks)).2 a) :
    ∀ a, A.BankWord a → final a = scatter a := by
  intro a word
  apply Fin.ext
  exact (tally a (away a word)).trans
    ((OwnedVertex.rowImage_frame (blocks := blocks) A.axis pair high A.packetBase (bankWidth n b h K s)
      (selectorWidth n K h) out (readings scatter) (packetTrials n d blocks)).2 a (below a word))

/-- One physical assignment with the native reservations of its current team. -/
def Data.atTeam {Team : Type*} (pack singles : Team → ℕ) (t : Team) : Data n d blocks b h K s :=
  {A with packetBase := pack t, singleBase := singles t}

/-- Extract the two kinds of actual endpoint words from completed owned packet and
singleton views, in the address convention of the padded host. -/
theorem Data.endBanks_of_views {Team : Type*} (hw : 0 < w) (group : Fin d → Team)
    (pack singles : Team → ℕ) (mem : Team → Memory w)
    (views : ∀ t (x : View n d blocks (h*b)), group (x.row A.axis).1 = t →
      (A.atTeam pack singles t).Holds (mem t) x) :
    EndBanks A.axis group pack singles (fun t => readings (mem t))
      (fun q => A.value q.1.val q.2) A.demand K s := by
  constructor
  · intro q side t
    have own : group (((View.single q side).row A.axis).1) = t := by
      cases side <;> rfl
    have ok := views t (.single q side) own
    change mem t ((A.atTeam pack singles t).singleAddr q) = wordBit w (A.value q.1.val q.2) at ok
    exact (congrArg Fin.val ok).trans (Nat.mod_eq_of_lt
      ((A.value q.1.val q.2).toNat_le.trans_lt (one_lt_pow₀ (by decide) hw.ne')))
  · intro p v side j t
    let vertex := if side then stop v else start v
    have own := congrArg group (View.vertex_row_owner (b := b) (h := h) A.axis p vertex)
    have read := views t (.vertex p vertex) own
    exact read.demand (v,side) rfl j

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowCleared

/-! # Preserving the actual descriptor while clearing a local declaration row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Tally OwnedRowSetup

/-- Register and memory facts supplied to the full local tally after its zero fill. -/
structure Cleared (l : Layout) {n : ℕ} (b h K s actual claim vertex : ℕ) (i : Fin (n+1))
    (lo hi : Fin l.d) (z : NatState) : Prop where
  cfg : SingleTally.Config i lo hi actual (l.blocks*l.bc) z
  packet : ∀ eqn : lo < hi, Owned.packetReady (blocks := l.blocks) i ⟨(lo,hi),eqn⟩ (bankWidth n b h K s) l.bank 0 z
  descriptor : z.reg 8 = head l n b h K s
  header : PacketTally.Header z.mem (head l n b h K s) n K h actual (head l n b h K s+8) s
  declared : z.reg 59 = claim
  saved : z.reg 61 = vertex
  zeros : ∀ j : Fin (n+1), z.mem (actual+j.val) = 0

/-- Clearing from the addressed setup zeros this role's own subtotal and leaves
the eight-word descriptor, all packet selectors and the true declaration intact. -/
theorem clearReady_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (i : Fin (n+1)) (lo hi : Fin l.d)
    (b h K s actual claim vertex : ℕ)
    (ready : Ready l b h K s actual claim vertex i lo hi (.ofWords r m))
    (before : actual+(n+1) ≤ head l n b h K s) (endRoom : actual+(n+1) ≤ 2^w) :
    BoundedRun pub mac clear r m (4*(n+1)+1) (fun z =>
      Cleared l b h K s actual claim vertex i lo hi z ∧
      ∀ x, x < actual ∨ actual+(n+1) ≤ x → z.mem x = readings m x) := by
  apply (withKeptRegs (clear_run pub mac r m actual (n+1) ready.cfg.zero ready.cfg.one ready.zero
    ready.dim ready.base endRoom)).mono le_rfl
  rintro z ⟨mem,reg⟩
  have old (x : ℕ) (hx : x < actual ∨ actual+(n+1) ≤ x) : z.mem x = readings m x := by
    rw [mem]
    simp [zeroPrefix,show ¬(actual ≤ x ∧ x < actual+(n+1)) by omega]
  have retain (k : ℕ) : z.mem (head l n b h K s+k) = readings m (head l n b h K s+k) := old _ (.inr (by omega))
  refine ⟨⟨?_,?_,(reg 8 (by decide)).trans ready.descriptor,?_,
    (reg 59 (by decide)).trans ready.declared,(reg 61 (by decide)).trans ready.saved,?_⟩,old⟩
  · apply ready.cfg.transfer
    intro k hk _ _
    exact reg k ((by decide : ∀ k : Reg, k.val < 24 → clear.keeps k = true) k hk)
  · intro good
    obtain ⟨e0,e1,e2,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19⟩ := ready.packet good
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals apply (reg _ (by decide)).trans
    all_goals assumption
  · obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7⟩ := ready.header
    exact ⟨(retain 0).trans e0,(retain 1).trans e1,(retain 2).trans e2,(retain 3).trans e3,
      (retain 4).trans e4,(retain 5).trans e5,(retain 6).trans e6,(retain 7).trans e7⟩
  · intro j
    rw [mem]
    simp [zeroPrefix,j.isLt]

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedPositive

/-! # Event signs of the native owned-group traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0131 (scan Indexing Indexing.lookup Indexing.advance ownerCode)

private theorem mode_program_positive (xs : List Mode) : (program xs).positive = true := by
  have hc (a : Mode) : a.code.positive=true := by cases a <;> rfl
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [program,Code.positive,hc,ih,Bool.and_self]

private theorem scan_positive (key : Reg) (advance : Code) (ha : advance.positive=true)
    {k : ℕ} (branches : Fin k → Code) (hb : ∀ j,(branches j).positive=true) :
    (scan key advance branches).positive=true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [scan,Code.positive,hb,ha,ih (branches ∘ Fin.succ) (fun j ↦ hb j.succ),Bool.and_self]

private theorem lookup_positive (idx : Indexing) {k : ℕ} (branches : Fin k → Code)
    (hb : ∀ j,(branches j).positive=true) : (Indexing.lookup idx branches).positive=true := by
  have ha : (Indexing.advance idx).positive=true := by cases idx <;> rfl
  simp only [Indexing.lookup,Code.positive,scan_positive _ _ ha _ hb,Bool.and_self]

/-- Positive signs for every packet mode and selector dispatch branch. -/
theorem ownedPacket_positive (n b h K s : ℕ) : (ownedPacket n b h K s).positive=true := by
  have dp : (scatterPacket n b h K s).positive=true := by
    unfold scatterPacket dispatch
    apply lookup_positive
    intro k
    apply lookup_positive
    intro i
    simp only [ownerCode,Code.positive,mode_program_positive,Bool.and_self]
  simp only [ownedPacket,ownedPrefix,copySelectors,Code.positive,dp,mode_program_positive,
    show startPacket.positive=true by decide,show decodeOwner.positive=true by decide,Bool.and_self]

end Cube.Scatter

namespace Cube.TeamRows

open RoutingISA BorderVNP.Cube.Scatter
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0114 (singleTail)

private theorem positive_of_unsigned {c : Code} (hc : c.unsigned = true) : c.positive = true := by
  induction c <;> simp_all [Code.unsigned,Code.positive]

/-- Every event of the compiled group traversal, including the local binary
guesses in its packet and singleton rows, has positive sign. -/
theorem ownedGroups_positive (n b h K s : ℕ) : (ownedGroups n b h K s).positive=true := by
  have pf (k : ℕ) : (Owned.packetFilter k).positive=true := by
    induction k with
    | zero => rfl
    | succ k ih => change (true && ((Owned.packetFilter k).positive && true))=true; rw [ih]; rfl
  have sf (k : ℕ) : (singleTail k).positive=true := by
    induction k with
    | zero => rfl
    | succ k ih => change (true && (true && (singleTail k).positive))=true; rw [ih]; rfl
  have pc : (Owned.packetCandidate n).positive=true := by
    change (true && (Owned.packetFilter n).positive) = true
    rw [pf]; rfl
  have sc : (Owned.singleCandidate n).positive=true := by
    change (true && (true && (singleTail n).positive)) = true
    rw [sf]; rfl
  have lit (x : ℕ) : (Constants.literal (Constants.digits x)).positive=true :=
    positive_of_unsigned (Constants.literal_unsigned _).1
  have pa : (OwnedRowSetup.parameters n b h K s).positive=true := by
    simp only [OwnedRowSetup.parameters,Code.block,Code.positive,lit,Bool.and_self]
  have ph (x : ℕ) : (LocalRow.pushLiteral x).positive=true := by
    simp only [LocalRow.pushLiteral,Code.positive,lit,show (LocalRow.push 58).positive=true by decide,Bool.and_self]
  simp only [ownedGroups,startVertices,finishVertices,scan,body,select,strictRole,diagonalRole,
    OwnedStages.strictSide,OwnedStages.diagonalSide,OwnedStages.strictScatter,OwnedStages.packetStage,
    OwnedStages.doubleStage,OwnedStages.singleStage,OwnedRowSetup.packet,OwnedVertex.vertexRow,
    Owned.rowLoop,LocalRow.strictChecked,LocalRow.diagonalChecked,LocalRow.setup,LocalRow.prime,LocalRow.metadata,
    DeclaredRow.strict,SingleTally.oriented,SingleTally.row,Code.block,Code.positive,pc,sc,pa,
    ownedPacket_positive,ph,Bool.and_self,Bool.and_true,Bool.true_and]
  rfl

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamPrivateKeysPath

/-! # Recovering the distributed cube assignment from all native team tapes

For fixed selectors, an arbitrary strict crossing suffix and arbitrary private
team tapes of their exact lengths have one joint physical realization. Repeating
this fiber equivalence over selectors yields a bijection on entire cube paths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Crossing Physical
open scoped Classical

variable {n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Team]
variable {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {owner : Fin d → Team}

/-- The common half of the complete native encoding uses exactly the actual
shared crossing streams of every strict unordered row. -/
theorem nativeWordsEquiv_shared (f : Assignment.Choices b s select i owner) (pair : Symbols d) :
    (((nativeWordsEquiv b s select i owner) f).1 pair).val =
      commonCrossings b i pair select (Assignment.supplies f) (fun z => Assignment.lookup f (.inl z)) :=
  choiceWordsEquiv_shared b s select i owner f pair

/-- Every choice of shared row words and chronological native team tapes of
the proper lengths has exactly one physical assignment on the routing fibers. -/
theorem existsUnique_dispatch_assignment (code : Team ↪ ℕ) (layouts : Team → TeamRowPrepare.Layout)
    (dimensions : ∀ t, (layouts t).d = d) (ids : ∀ t, (layouts t).teamID = code t)
    (packetBase singleBase : Team → ℕ) (common : StrictCrossWords b s select i)
    (localWords : TeamPrivateWords b s select i owner) :
    ∃! f : Assignment.Choices b s select i owner,
      (∀ pair, commonCrossings b i pair select (Assignment.supplies f) (fun z => Assignment.lookup f (.inl z)) =
        (common pair).val) ∧ ∀ t, TeamRows.choices (layouts t) (TeamRows.wordOwner (code ∘ owner))
          ((Assignment.bankData f (packetBase t) (singleBase t)).privateTapeAt (layouts t)) = (localWords t).val := by
  let e := nativeWordsEquiv b s select i owner
  have equiv (f : Assignment.Choices b s select i owner) :
      ((∀ pair, commonCrossings b i pair select (Assignment.supplies f) (fun z => Assignment.lookup f (.inl z)) =
        (common pair).val) ∧ ∀ t, TeamRows.choices (layouts t) (TeamRows.wordOwner (code ∘ owner))
        ((Assignment.bankData f (packetBase t) (singleBase t)).privateTapeAt (layouts t)) = (localWords t).val) ↔
      e f = (common,localWords) := by
    constructor
    · rintro ⟨shared,localEq⟩
      apply Prod.ext
      · funext pair
        exact Subtype.ext ((nativeWordsEquiv_shared f pair).trans (shared pair))
      · funext t
        exact Subtype.ext ((nativeWordsEquiv_teamRows code f t (layouts t) (dimensions t) (ids t)
          (packetBase t) (singleBase t)).trans (localEq t))
    · intro eq
      constructor
      · intro pair
        exact (nativeWordsEquiv_shared f pair).symm.trans (congrArg (fun x => (x.1 pair).val) eq)
      · intro t
        exact (nativeWordsEquiv_teamRows code f t (layouts t) (dimensions t) (ids t)
          (packetBase t) (singleBase t)).symm.trans (congrArg (fun x => (x.2 t).val) eq)
  exact ⟨e.symm (common,localWords),(equiv _).mpr (e.apply_symm_apply _),
    fun f hf => e.injective (((equiv f).mp hf).trans (e.apply_symm_apply _).symm)⟩

/-- Reindex the entire path: carry private host bits and selectors, then use the
actual common-row suffixes and arbitrary chronological words of the greedy
team owners for that selector tuple. -/
noncomputable def pathWordsEquiv {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    (N : Network D P bits) (cell : N.Site → Cell) (n d blocks b h K s : ℕ)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team) :
    Path N cell n d blocks b h K s ≃
      (∀ c, N.InsideAssignment cell c) ×
        ((u : Packet n d blocks → Selector n K h) ×
          StrictCrossWords b s u (chosen b s u) × TeamPrivateWords b s u (chosen b s u) (owners u)) :=
  (Assignment.adaptivePathEquiv N cell n d blocks b h K s owners).trans
    ((Equiv.refl _).prodCongr (Equiv.sigmaCongrRight fun u => nativeWordsEquiv b s u (chosen b s u) (owners u)))

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedRawStrictTail

/-! # Selector-bank and source retention to the end of an arbitrary strict-side return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Physical Cube.Physical.Owned Cube.Scatter Cube.Tally VPVNP.BurstRAM Owned OwnedVertex

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)

/-- Geometric and word-size data for the singleton scatters and vertex output. The routed
crossing stream has no value or length precondition here. -/
structure RawTailRoom (pub : Arg → Word w) (src : Set ℕ) : Prop where
  /-- Stable packet stride. -/
  stride : D.stride = bankWidth n b h K s
  /-- Ordinary scalar and packet-loop word room. -/
  fit : PacketRoom (layout D A.power A.header) w n b h K s (pub 0).val
  /-- Word room for each actual singleton family. -/
  single : SingleRoom w n d (blocks*(h*b)) (pub 0).val A.bank
  /-- The physically addressed frame and power words are protected. -/
  frame : Protected (layout D A.power A.header) n (pub 0).val src
  /-- Both singleton lookup fields are protected. -/
  fields : (pub 0).val+56 ∈ src ∧ (pub 0).val+88 ∈ src
  /-- Singleton stores do not alias the protected source words. -/
  dest : ∀ u v : Label (n+1) d, ∀ j < blocks*(h*b),
    singleBase A.bank (d^(n+1)) (blocks*(h*b)) (finFunctionFinEquiv u).val (finFunctionFinEquiv v).val+j ∉ src
  /-- Packet slots precede all singleton writes. -/
  beforeSingle : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.bank
  /-- Packet slots precede all vertex writes. -/
  beforeVertices : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.out
  /-- Directory end fits a word. -/
  directory : A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) < 2^w
  /-- Vertex-directory writes miss the designated source words. -/
  separated : ∀ x ∈ src, x < A.out ∨ A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ x

/-- Arbitrary actual singleton and vertex returns retain the previously decoded selector
slots. Their input source words may have any values, and the crossing cursor may be anywhere. -/
theorem rawTail_return {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} (src : Set ℕ)
    {r : Bank w} {m : Memory w} {es u mu fs t mt}
    (entry : Entry D.axis D.pair.val.1 D.pair.val.2 r)
    (group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val)
    (output : readings r 7 = A.out) (loaded : (layout D A.power A.header).Loaded n (readings pub) (readings m))
    (zAt : readings m ((pub 0).val+56) = d^(n+1)) (bankAt : readings m ((pub 0).val+88) = A.bank)
    (room : RawTailRoom D A pub src)
    (stored : ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair →
      SelectorRead.Stored (readings m) (OwnedVertex.bankAt D.base D.stride p) (D.select p))
    (doubleRun : Runs pub mac (doubleStage n) r m es u mu)
    (vertexRun : Runs pub mac (vertexStage n b h K s) u mu fs t mt) :
    (∀ j, Control j → j ≠ 7 → t j = r j) ∧ t 36 = r 36 ∧
      readings t 7 = A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ∧ (∀ x ∈ src, mt x = m x) ∧
      ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair →
        SelectorRead.Stored (readings mt) (OwnedVertex.bankAt D.base D.stride p) (D.select p) := by
  let L := layout D A.power A.header
  let keepSet := src ∪ {x : ℕ | x < A.bank}
  let one := D.singletonRow D.pair.val.1 D.pair.val.2 A.bank 0 0 A.value
  let two := D.singletonRow D.pair.val.2 D.pair.val.1 A.bank 0 0 A.value
  have frame : Protected L n (pub 0).val keepSet := ⟨fun j hj => .inl (room.frame.fields j hj),
    ⟨.inl room.frame.secondary.1,.inl room.frame.secondary.2⟩,fun j hj => .inl (room.frame.powers j hj)⟩
  have sep (X : SingleRowData n d (blocks*(h*b))) (bank : X.bank = A.bank) (k : Fin (singlePairTrials n d))
      (x : ℕ) (hx : x ∈ keepSet) : x < X.address k ∨ X.address k+blocks*(h*b) ≤ x := by
    rcases hx with hs|low
    · by_contra! wrong
      have off : x-X.address k < blocks*(h*b) := by omega
      have ban := room.dest (X.pair k).1 (X.pair k).2 (x-X.address k) off
      rw [← bank] at ban
      change X.address k + (x-X.address k) ∉ src at ban
      rw [show X.address k+(x-X.address k) = x by omega] at ban
      exact ban hs
    · change x < A.bank at low
      exact .inl (low.trans_le (by simp [SingleRowData.address,singleBase,bank]))
  obtain ⟨controls,sel,retained⟩ := doubleStage_raw_frame L one two keepSet entry rfl rfl rfl rfl loaded
    room.fit.layout frame (.inl room.fields.1) (.inl room.fields.2) zAt bankAt room.single
    (fun k _ => sep one rfl k) (fun k _ => sep two rfl k) doubleRun
  have old (x : ℕ) (hx : x ∈ src) := retained x (.inl hx)
  have below (p : Packet n d blocks) (j : Fin (selectorWidth n K h)) :
      OwnedVertex.bankAt D.base D.stride p+j.val < D.base+(d*d)^(n+1)*2*blocks*D.stride := by
    have bound := (LocalRow.packetWord_between (l := L) (b := b) (s := s) p j).2
    rw [LocalRow.head_eq] at bound
    simpa only [L,layout,OwnedVertex.bankAt,room.stride] using bound
  have prefixRetained (p : Packet n d blocks) (row : p.1.1 D.axis = D.pair) :
      SelectorRead.Stored (readings mu) (OwnedVertex.bankAt D.base D.stride p) (D.select p) :=
    fun j => (congrArg Fin.val (retained _ (.inr ((below p j).trans_le room.beforeSingle)))).trans (stored p row j)
  have forward := vertexStage_run L D pub mac u mu A.out (entry.keep controls)
    ((congrArg Fin.val (controls 3 (by decide))).trans group) (room.frame.loaded loaded old) room.fit rfl room.stride
    ((congrArg Fin.val (controls 7 (by decide))).trans output) room.beforeVertices room.directory prefixRetained
  obtain ⟨_,_,_,native,_,_,rest,s36,_,cursor,image⟩ := forward
  obtain ⟨_,rfl,rfl⟩ := native.unique_of_deterministic (vertexStage_deterministic ..) vertexRun
  let N := packetTrials n d blocks
  have low := (rowImage_frame (blocks := blocks) D.axis D.pair D.high D.base D.stride (selectorWidth n K h) A.out (readings mu) N).2
  have high := rowImage_above (blocks := blocks) D.axis D.pair D.high D.base D.stride (selectorWidth n K h) A.out (readings mu) N
  dsimp only at high
  rw [rowImage_cursor,selectedPrefix_end] at high
  refine ⟨fun j hj h7 => (rest j hj h7).trans (controls j hj),s36.trans sel,cursor,?_,?_⟩
  · intro x hx
    have same := (room.separated x hx).elim (low x) (high x)
    exact (Fin.ext ((congrFun image x).trans same)).trans (old x hx)
  · intro p row j
    exact ((congrFun image _).trans (low _ ((below p j).trans_le room.beforeVertices))).trans (prefixRetained p row j)

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end
