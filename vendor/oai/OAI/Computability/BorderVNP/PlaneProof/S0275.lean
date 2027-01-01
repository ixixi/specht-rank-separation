module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0263
public import OAI.Computability.BorderVNP.PlaneProof.S0095
public import OAI.Computability.BorderVNP.PlaneProof.S0127
public import OAI.Computability.BorderVNP.PlaneProof.S0264
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0168

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteProcessorEndpoint

/-! # Field-augmented endpoint decoder, live loop and sender -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamSite.Endpoint TeamPrivateFragment TeamLocalClock TeamTapeHandoff
open BurstRAM (Word)
open RAMTape.PublicExprMachine
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0191 (rename_acc)

variable {Q Γ : Type} {p r k a m g w : ℕ} {F : Type*} [Field F] [Fintype F]

/-- Only the instruction loop can contribute an endpoint field factor. -/
noncomputable def endpointFactor {P : TeamOpcode.Program p r k a} (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) : Endpoint.Label P Q m g → F
  | .loop _ q => loopFactor lib weights q
  | _ => 1

/-- Actual finite-control endpoint with its accumulator. -/
noncomputable def endpointCode (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a) :=
  FieldStack.productCode (Endpoint.code P lib) (endpointFactor lib weights)

private def closing {P : TeamOpcode.Program p r k a} : Endpoint.Label P Q m g → Prop
  | .loop _ (.close ..) | .finish .. | .done .. | .invalid => True
  | _ => False

private theorem closing_next (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (q : Endpoint.Label P Q m g) (hq : closing q) : FieldStack.AllNext closing (Endpoint.code P lib q) := by
  cases q with
  | startup _ _ => exact hq.elim
  | loop last q => cases q <;> first | exact hq.elim | trivial
  | finish sg q =>
    cases q <;> first
      | exact FieldStack.allNext_rename _ _ _ _ (fun _ => trivial)
      | (rename_i ok; cases ok <;> trivial)
  | done _ | invalid => trivial

omit [Fintype F] in
private theorem closing_neutral (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    (q : Endpoint.Label P Q m g) (h : closing q) : endpointFactor lib weights q = 1 := by
  cases q with
  | loop last q => cases q <;> first | rfl | exact h.elim
  | _ => rfl

/-- All physical sender and closing rows preserve the field element. -/
theorem close_lift (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    (acc : F) {last sg live bits s q tail out n}
    (h : StackRuns (replay (Endpoint.code P lib)) n (.loop last (.close sg live),bits) s (q,tail) out) :
    StackRuns (replay (endpointCode P lib weights)) n ((.loop last (.close sg live),Fintype.equivFin F acc),bits) s
      ((q,Fintype.equivFin F acc),tail) out :=
  FieldStack.neutral_forward _ _ closing acc (closing_neutral P lib weights) (closing_next P lib) h trivial

/-- The physically checked predecessor frame is decoded on the original stacks,
and the field control enters its chosen next phase at the same time. -/
theorem predecessor_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (acc : F) (last : Bool) (fits : p ≤ 2^w) (pub : Fin k → Word w)
    (f : Frame w r) (H limit cap : Word w) (suffix bits : List Bool) (base : Stacks (Endpoint.Port r k (m*g)))
    (ready : base ∘ Endpoint.startup = Startup.input pub H limit cap (f.bits++suffix)) :
    ∃ t ≤ Startup.budget r w+1, StackRuns (replay (endpointCode P lib weights)) t
      ((.startup last (Startup.entry p r),Fintype.equivFin F acc),bits) base
      ((afterStartup last (Startup.result p f limit),Fintype.equivFin F acc),bits)
      (installStacks Endpoint.startup base (Startup.decoded pub f H (Startup.remaining p f limit) cap suffix)) := by
  obtain ⟨t,ht,hr⟩ := Startup.run p fits pub f H limit cap suffix
  let label := fun z => (Endpoint.Label.startup (P := P) (Q := Q) (m := m) (g := g) last z,Fintype.equivFin F acc)
  have lift := hr.lift Endpoint.startup startup_injective label base (target := endpointCode P lib weights) (by
    intro z hz
    have eq : Endpoint.code P lib (.startup last z) = (Startup.code p r k z).rename Endpoint.startup (.startup last) := by
      cases z with
      | done b => cases b <;> contradiction
      | _ => rfl
    simp only [endpointCode,FieldStack.productCode,label,endpointFactor,Equiv.symm_apply_apply,mul_one,eq,rename_acc])
  rw [installStacks_eq startup_injective base _ (congrFun ready)] at lift
  let b := installStacks Endpoint.startup base (Startup.decoded pub f H (Startup.remaining p f limit) cap suffix)
  have step : StackRuns (endpointCode P lib weights) 1 (label (.done (Startup.result p f limit))) b
      (afterStartup last (Startup.result p f limit),Fintype.equivFin F acc) b := by
    apply StackRuns.cons _ (StackRuns.nil ..)
    exact .goto (by simp [endpointCode,FieldStack.productCode,Endpoint.code,label,endpointFactor,StackOp.rename])
  exact ⟨_,by omega,replay_segment (lift.trans step) bits⟩

/-- Install an entire weighted loop run in the physical endpoint, preserving both
accumulators, every choice bit and all non-loop stacks. -/
theorem loop_segment (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    (last : Bool) {t q acc bits s q' v rest out}
    (hr : StackRuns (replay (loopCode P lib weights)) t ((q,acc),bits) s ((q',v),rest) out)
    (base : Stacks (Endpoint.Port r k (m*g))) (ready : base ∘ Endpoint.Port.site = s) :
    StackRuns (replay (endpointCode P lib weights)) t ((.loop last q,acc),bits) base
      ((.loop last q',v),rest) (installStacks Endpoint.Port.site base out) := by
  let label := fun z : FieldStack.ProductState (Loop.Label P Q m g) F => (Endpoint.Label.loop last z.1,z.2)
  have r := TeamLink.replay_lift hr (endpointCode P lib weights) Endpoint.Port.site (fun _ _ he => Endpoint.Port.site.inj he)
    label base (by
    rintro ⟨z,i⟩ hz
    have eq : Endpoint.code P lib (.loop last z) = (Loop.code P lib z).rename Endpoint.Port.site (.loop last) := by
      cases z <;> first | rfl | simp [loopCode,FieldStack.productCode,Loop.code,StackOp.returns] at hz
    simp only [label,endpointCode,loopCode,FieldStack.productCode,endpointFactor,eq]
    cases Loop.code P lib z <;> rfl)
  rwa [installStacks_eq (fun _ _ he => Endpoint.Port.site.inj he) base s (congrFun ready)] at r

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyOperandExpressions

/-! # Native descriptor and bit-reference expressions for compact cell reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.BurstRAM RoutingISA

/-- A fixed gadget-count field or all copies of the marked unary rows in one bottom bundle. -/
inductive Kind | count | unary deriving DecidableEq

/-- Registers kept live while a count block or one decoded bundle is being emitted. -/
structure Frame where
  /-- Number of parameter coordinates. -/
  parameters : ℕ
  /-- Number of fixed gadget coordinates. -/
  gadgets : ℕ
  /-- Number of bits per gadget count. -/
  width : ℕ
  /-- Address of a zero word in ordinary memory. -/
  zeroAddr : ℕ
  /-- Start of the packed sidecar including its count. -/
  side : ℕ
  /-- Number of marked positions in that original site. -/
  marked : ℕ
  /-- Number of copies in the current bundle. -/
  copies : ℕ
  /-- Absolute first report-bit address for this stage. -/
  external : ℕ
  /-- First output descriptor word. -/
  descriptors : ℕ
  /-- First output reference word. -/
  refs : ℕ
  /-- Previously emitted operand count. -/
  prior : ℕ

/-- Values of the stable caller registers. -/
structure Frame.Loaded (f : Frame) (r : Reg → ℕ) : Prop where
  /-- Parameter-coordinate offset. -/
  parameters : r 9=f.parameters
  /-- Fixed gadget count. -/
  gadgets : r 10=f.gadgets
  /-- Bit width of each gadget count. -/
  width : r 11=f.width
  /-- Physical zero-word address. -/
  zeroAddr : r 12=f.zeroAddr
  /-- Decoded metadata base. -/
  side : r 20=f.side
  /-- Current bundle multiplicity. -/
  copies : r 21=f.copies
  /-- Current absolute report cursor. -/
  external : r 22=f.external
  /-- Current five-word descriptor cursor. -/
  descriptors : r 30=f.descriptors
  /-- Current reference cursor. -/
  refs : r 31=f.refs
  /-- Number of previously appended operands. -/
  prior : r 32=f.prior

/-- Each selected unary copy has one reference; each count has a full bit field. -/
def Frame.nrefs (f : Frame) : Kind → ℕ
  | .count => f.gadgets*f.width
  | .unary => f.marked*f.copies

/-- Number of five-word descriptors actually appended. -/
def Frame.nrows (f : Frame) : Kind → ℕ
  | .count => f.gadgets
  | .unary => f.marked*f.copies

/-- Sufficient physical word headroom for this block's dynamic cursors and indirect addresses. -/
structure Frame.Fits (f : Frame) (k : Kind) (w : ℕ) : Prop where
  /-- The small immediate five fits. -/
  small : 5<2^w
  /-- Last decoded triple and its end sentinel fit. -/
  sideEnd : f.side+1+3*f.marked<2^w
  /-- The entire external report interval fits. -/
  externalEnd : f.external+f.nrefs k<2^w
  /-- The reference array fits. -/
  refsEnd : f.refs+f.nrefs k<2^w
  /-- The descriptor array fits. -/
  descEnd : f.descriptors+5*f.nrows k<2^w
  /-- All gadget coordinates fit. -/
  coordinateEnd : f.parameters+f.gadgets<2^w
  /-- The final operand count fits. -/
  countEnd : f.prior+f.nrows k<2^w

/-- Word at the given index of the bit-reference vector. Count bits are physically
little-endian and are enumerated most-significant first by the gather operation. -/
def Frame.refValue (f : Frame) (k : Kind) (i : ℕ) : ℕ :=
  match k with
  | .unary => f.external+i
  | .count => f.external+(i-i%f.width+(f.width-1-i%f.width))

/-- The five ordinary descriptor fields at the given flattened index. -/
def Frame.field (f : Frame) (k : Kind) (i : ℕ) : ℕ :=
  let g := i/5
  let j := i%5
  match k with
  | .unary =>
    let p := f.side+3*(g/f.copies)+1
    if j=0 then 0 else if j=1 then p else if j=2 then f.refs+g
    else if j=3 then f.refs+g+1 else p+1
  | .count =>
    let a := f.refs+g*f.width
    if j=0 then f.parameters+g else if j=1 then f.zeroAddr else if j=2 then a
    else if j=3 then a+f.width else f.zeroAddr

/-- Compile one bit-reference expression, using the actual physical index and live cursors. -/
def refExpr : Kind → Code
  | .unary => .binary .add 50 22 40
  | .count => .block [.binary .mod 44 40 11,.binary .sub 45 40 44,.binary .sub 46 11 43,
      .binary .sub 46 46 44,.binary .add 45 45 46,.binary .add 50 22 45]

/-- Decode the flattened field index once, then read the relevant static or dynamic operands. -/
def fieldExpr (k : Kind) : Code :=
  let index := Code.block [.constant 46 5,.binary .div 44 40 46,.binary .mod 45 40 46,
    .constant 47 0,.constant 48 2,.constant 49 3]
  let assign (a b c d e : Code) := Code.ifEq 45 47 a
    (.ifEq 45 43 b (.ifEq 45 48 c (.ifEq 45 49 d e)))
  .seq index (match k with
  | .unary => .block [.binary .div 51 44 21,.binary .mul 51 49 51,.binary .add 51 20 51,
      .binary .add 51 51 43,.binary .add 52 31 44,
      assign (.copy 50 47) (.copy 50 51) (.copy 50 52) (.binary .add 50 52 43) (.binary .add 50 51 43)]
  | .count => .block [.binary .mul 51 44 11,.binary .add 52 31 51,
      assign (.binary .add 50 9 44) (.copy 50 12) (.copy 50 52) (.binary .add 50 52 11) (.copy 50 12)])

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyPacketEmitRun

/-! # Returning native execution for all owned packet argument references -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacketEmit

open VPVNP.BurstRAM RoutingISA

variable {w : ℕ}

/-- Memory after the complete descriptor and reference arrays have been written. -/
def Frame.image (f : Frame) (orig : ℕ → ℕ) : ℕ → ℕ :=
  written f.refs (f.refValue orig) (written f.descriptors f.descValue orig (2*f.count)) (f.count*f.width)

/-- Physical addresses preceding both output arrays retain their original values. -/
theorem Frame.image_before (f : Frame) (m : ℕ → ℕ) (hd : f.descriptors ≤ f.refs) (a : ℕ)
    (h : a < f.descriptors) : f.image m a = m a := by
  rw [Frame.image,written_before _ _ _ (h.trans_le hd),written_before _ _ _ h]

/-- An entire generated digit-address vector is in the bank starting at slot 80. -/
theorem Frame.image_ref (f : Frame) (m : ℕ → ℕ) (i : ℕ) (hi : i < f.count*f.width) :
    f.image m (f.refs+i) = f.refValue m i := written_at _ _ _ hi

/-- The end pointers and start pointers for all vertices are in the descriptor bank. -/
theorem Frame.image_descriptor (f : Frame) (m : ℕ → ℕ) (h : f.descriptors+2*f.count ≤ f.refs)
    (i : ℕ) (hi : i<2*f.count) : f.image m (f.descriptors+i) = f.descValue i := by
  rw [Frame.image,written_before _ _ _ (by omega),written_at _ _ _ hi]

set_option maxRecDepth 4000 in
private theorem setup_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : Frame) (hr : f.resident (readings pub) (readings m))
    (fit : f.Fits (readings m) w (pub 0).val) :
    ∃ es t, Runs pub mac setup s m es t m ∧ traceCost es ≤ setup.slots ∧ State f 0 (.ofWords t m) := by
  obtain ⟨count,triples,recipes,refs,desc,zeroAddr,oneAddr,width,vertices⟩ := hr
  have dir : readings pub 0+84 < 2^w := by
    change (pub 0).val+84 < _
    have := fit.frameBefore; have := fit.outputs; have := fit.room; omega
  have space := fit.room
  have hd := fit.outputs
  have hw : w ≠ 0 := by rintro rfl; simp at dir
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [setup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,addressOp,count,width,hw]; omega
  obtain ⟨es,t,r,hc,ht⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨es,t,r,hc,?_⟩
  constructor
  all_goals
    change readings t _ = _
    rw [ht]
    simp (config := {decide := true}) [setup,readFrame,Code.block,Code.evalNat,Function.update,addressOp,
      count,triples,recipes,refs,desc,zeroAddr,oneAddr,width,vertices,two_mul]

/-- The actual finite native table resolves every owned triple and static recipe.
No dynamic bit-address vector is assumed on entry. -/
theorem emitReferences_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : Frame) (hr : f.resident (readings pub) (readings m))
    (fit : f.Fits (readings m) w (pub 0).val) :
    ∃ es t m', Runs pub mac emitReferences s m es t m' ∧
      traceCost es ≤ setup.slots+(2*f.count)*(descStep.slots+1)+1+1+
        (f.count*f.width)*(refStep.slots+1)+1 ∧
      readings m' = f.image (readings m) ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) := by
  let orig := readings m
  obtain ⟨a,t,ra,ha,ht⟩ := setup_runs pub mac s m f hr fit
  let I (i : ℕ) (z : NatState) := State f i z ∧ z.mem = written f.descriptors f.descValue orig i
  have hI : I 0 (.ofWords t m) := ⟨ht,by funext k; simp [written,orig,NatState.ofWords]⟩
  obtain ⟨b,u,mu,rb,hb,hu⟩ := run_counted_loop pub mac 15 13 descStep (2*f.count) descStep.slots I
    (fun _ _ h => ⟨h.1.cursor,h.1.numDesc⟩)
    (fun i hi su mu h => descStep_runs f pub mac su mu orig i hi fit h.1 h.2) 0 (by omega) t m hI
  let previous := written f.descriptors f.descValue orig (2*f.count)
  have mPrev : readings mu = previous := hu.2
  have hc : (Code.copy 15 0).safeReadOnly w (readings pub) (readings mu) (readings u) := trivial
  obtain ⟨c,y,rc,hc',cy⟩ := (Code.copy 15 0).runReadOnly pub mac mu u hc
  have hReset : State f 0 (.ofWords y mu) := by
    apply hu.1.preserve
    · intro j hj
      change readings y j = readings u j
      rw [cy]
      exact (Code.copy 15 0).evalNat_protected _ _ _ (by decide) j hj
    · change readings y 15 = 0
      rw [cy]; simp only [Code.evalNat,Function.update_self]; exact hu.1.zeroEq
  let J (i : ℕ) (z : NatState) := State f i z ∧ z.mem = written f.refs (f.refValue orig) previous i
  have hJ : J 0 (.ofWords y mu) := ⟨hReset,by funext k; simp [written,NatState.ofWords,mPrev]⟩
  have step (i : ℕ) (hi : i<f.count*f.width) (sy : Bank w) (my : Memory w)
      (h : J i (.ofWords sy my)) :
      BoundedRun pub mac refStep sy my refStep.slots (J (i+1)) := by
    apply refStep_runs pub mac sy my f orig previous i hi fit h.1 _ h.2
    intro k hk
    change (NatState.ofWords sy my).mem k = orig k
    rw [h.2,written_before _ _ _ (by have := fit.outputs; omega)]
    exact written_before _ _ _ hk
  obtain ⟨d,z,mz,rd,hd,hz⟩ := run_counted_loop pub mac 15 14 refStep (f.count*f.width) refStep.slots J
    (fun _ _ h => ⟨h.1.cursor,h.1.numRefs⟩) step 0 (by omega) y mu hJ
  have run : Runs pub mac emitReferences s m (a++(b++(c++d))) z mz := ra.seq (rb.seq (rc.seq rd))
  refine ⟨_,z,mz,run,?_,hz.2,DiagonalTallyRAM.ordinary_run (by decide) run⟩
  unfold traceCost
  simp only [VPVNP.RAMBuckets.cost_append]
  change traceCost a+(traceCost b+(traceCost c+traceCost d)) ≤ _
  simp only [Nat.sub_zero] at hb hd
  change traceCost c ≤ 1 at hc'
  omega

end DiagonalTallyPacketEmit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAHeaderDecodeFrame

/-! # Installing the compact decoder from the actual primary and secondary frames -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open VPVNP.BurstRAM Cube.DeclarationBits

/-- Meaning of the static words read by the compact header program. The source
starts one word past the branch bit and the specified number of epoch bits. -/
structure AtFrame (l : Layout) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Frame 63 supplies the secondary header pointer. -/
  header : frameField pub mem 63 = l.header
  /-- Frame 59 supplies the grouping alphabet. -/
  d : frameField pub mem 59 = l.d
  /-- Actual common-header bit location after the epoch words. -/
  source : frameField pub mem 25 + 1 + mem (l.header+9) = l.source
  /-- Static claimed table base. -/
  dense : mem (l.header+1) = l.dense
  /-- Static dense table length. -/
  entries : mem (l.header+2) = l.entries
  /-- Static totals table base. -/
  totals : mem (l.header+3) = l.totals
  /-- Direction count. -/
  dimension : mem (l.header+4) = l.a
  /-- Width of the coordinate field. -/
  cw : mem (l.header+10) = l.cw
  /-- Width of each subtotal field. -/
  rw : mem (l.header+11) = l.rw
  /-- Public cap of every subtotal. -/
  cap : mem (l.header+12) = l.cap

/-- State at the first coordinate bit, before any external header field is decoded. -/
structure Initial (l : Layout) (old : ℕ → ℕ) (z : NatState) : Prop where
  /-- All persistent dimensions and pointers are loaded from the physical frames. -/
  fixed : Static l z.reg
  /-- Initially no dense field is processed. -/
  cursor : z.reg 23 = 0
  /-- Source points at the first coordinate bit. -/
  source : z.reg 24 = l.source
  /-- The reader is set to the exact coordinate field width. -/
  width : z.reg 41 = l.cw
  /-- Coordinate limit is the physical direction count. -/
  bound : z.reg 42 = l.a
  /-- Setup reads only the physical memory. -/
  memory : z.mem = old

private theorem primarySafe {w : ℕ} (d : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ) (reg : Reg → ℕ)
    (h : p 0+f.val < 2^w) : (readFrame d 62 63 f).safeReadOnly w p m reg := by
  simp (config := {decide := true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,h]
  omega

/-- Actual frame traversal leaves a fully initialized coordinate decoder and public
column-aggregation registers. The shared memory is retained byte for byte. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (frame : AtFrame l (readings pub) (readings m)) (room : Fits l w)
    (primary : readings pub 0 + 63 < 2^w) (header : l.header+12 < 2^w) :
    BoundedRun pub mac setup s m setup.slots (Initial l (readings m)) := by
  let p := readings pub
  let mem := readings m
  let reg := readings s
  have pr (d : Reg) (f : Word 8) (hf : f.val ≤ 63) (t : Reg → ℕ) :=
    primarySafe (w := w) d f p mem t (by change readings pub 0+_ < _; omega)
  have sec (d : Reg) (f : Word 8) (hf : f.val ≤ 12) (t : Reg → ℕ) :=
    CubeLengths.fieldSafe d f p mem t primary (by change frameField (readings pub) (readings m) 63+f.val < _
                                                  rw [frame.header]; omega)
  have p59 := pr 28 59 (by decide)
  have p63 := pr 22 63 (by decide)
  have p25 := pr 24 25 (by decide)
  have f2 := sec 29 2 (by decide)
  have f1 := sec 30 1 (by decide)
  have f3 := sec 31 3 (by decide)
  have f4 := sec 32 4 (by decide)
  have f12 := sec 34 12 (by decide)
  have f10 := sec 20 10 (by decide)
  have f11 := sec 21 11 (by decide)
  have f9 := sec 62 9 (by decide)
  obtain ⟨ptr,alphabet,source,dense,entries,totals,a,cw,rw,cap⟩ := frame
  change frameField p mem 63 = l.header at ptr
  change frameField p mem 59 = l.d at alphabet
  change frameField p mem 25 + 1 + mem (l.header+9) = l.source at source
  change mem (l.header+1) = l.dense at dense
  change mem (l.header+2) = l.entries at entries
  change mem (l.header+3) = l.totals at totals
  change mem (l.header+4) = l.a at a
  change mem (l.header+10) = l.cw at cw
  change mem (l.header+11) = l.rw at rw
  change mem (l.header+12) = l.cap at cap
  have lo : l.source ≤ l.start l.entries := by dsimp [Layout.start,fieldStart]; omega
  have sourceFit : l.source < 2^w := lo.trans_lt room.stream
  have start1 : frameField p mem 25 + 1 < 2^w := by omega
  have square : l.d*l.d < 2^w :=
    (Nat.le_mul_of_pos_right (l.d*l.d) room.dimension).trans_lt room.count
  have five : 5 < 2^w := by omega
  have one : 1 < 2^w := by omega
  have head5 : l.header+5 < 2^w := room.coordinate
  have safe : setup.safeReadOnly w p mem reg := by
    simp (config := {decide := true}) [setup,Code.block,Code.safeReadOnly,p59,p63,p25,f2,f1,f3,f4,f12,f10,f11,f9,
      CubeLengths.fieldValue,readFrameFixed,Code.evalNat,addressOpFits,addressOp,alphabet,ptr,source,sourceFit,start1,square,five,one,head5]
  obtain ⟨es,t,r,cost,eq⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨es,t,m,r,cost,?_⟩
  change Initial l mem ⟨readings t,mem⟩
  rw [eq]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,rfl⟩ <;>
    simp (config := {decide := true}) [setup,Code.block,Code.evalNat,readFrameFixed,CubeLengths.fieldValue,addressOp,
      ptr,alphabet,source,dense,entries,totals,a,cw,rw,cap,p,mem]

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedScatterShape

/-! # Reading the selected cube packet and its owner before scattering -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA RoutingISA.OwnedVertex Physical Physical.VertexIndex
open VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

/-- Install the grouping symbol, its coordinate and the half-cube dimension. -/
def loadOwner : Code := .block [.copy 39 3, .copy 40 4, .copy 48 5]

/-- Decode the copied selector and compute the axis and owner keys of the body dispatcher. -/
def decodeOwner : Code := .seq OwnedVertex.selectorShape
  (.seq SelectorRead.reader (.seq loadOwner OwnedVertex.prepareShape))

/-- Cost of reading the selector and preparing the two group keys. -/
def decodeOwnerCost (n width : ℕ) : ℕ :=
  2 + (SelectorRead.init.slots + width * (SelectorRead.step.slots + 1) + 1 + (requireLt 43 42).slots) +
  3 + (shapeSetup.slots + n * (shapeBody.slots + 1) + 1)

/-- Entry words retained by the enclosing owned-row traversal. -/
structure OwnerInput {w n d blocks K h : ℕ} (p : Packet n d blocks) (i : Fin (n+1))
    (high : Bool) (r : Bank w) : Prop where
  /-- Upper endpoint symbol of this strict pair. -/
  upper : readings r 15 = (p.1.1 i).val.2.val
  /-- Orientation of this packet. -/
  orientation : readings r 25 = p.1.2.toNat
  /-- Grouping symbol of the local team. -/
  group : readings r 3 = (groupSymbol p i high).val
  /-- Grouping coordinate. -/
  axis : readings r 4 = i.val
  /-- Number of coordinates other than the grouping coordinate. -/
  dim : readings r 5 = n
  /-- Width in bits of the common selector. -/
  bits : readings r 8 = selectorWidth n K h
  /-- Number of valid common selectors. -/
  count : readings r 9 = Fintype.card (Selector n K h)

/-- The registers written by the key-decoding prefix. -/
def decodeScratch : List Reg := [39,40,41,42,43,44,45,46,48,50,51,52,53,54]

variable {w n d blocks K h : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The selector reader and the owner calculation run without altering memory or input cursors.
The three keys are the exact ordinal, coordinate place, and local ownership bit. -/
theorem decodeOwner_run (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (u : Selector n K h) (r : Bank w) (m : Memory w) (base : ℕ)
    (entry : OwnerInput (K := K) (h := h) p i high r) (addr : readings r 24 = base)
    (stored : SelectorRead.Stored (readings m) base u)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (room : base + selectorWidth n K h ≤ 2^w) :
    ∃ t es, Runs pub mac decodeOwner r m es t m ∧ TraceOK es [] es.length ∧
      traceCost es ≤ decodeOwnerCost n (selectorWidth n K h) ∧
      t 43 = word w (selectorOrder n K h u).val ∧ t 44 = word w (2^i.val) ∧
      t 45 = wordBit w (ownerBit i p.1.2 high) ∧
      ∀ j : Reg, j ∉ decodeScratch → t j = r j := by
  have cube : 2^(n+1) < 2^w := (le_max_right ..).trans_lt fit
  have two : 2 < 2^w := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ n+1)).trans_lt cube
  have half : 2^n < 2^w := (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)).trans_lt cube
  let first := effect false r m OwnedVertex.selectorShape
  have start := effect_runs pub mac false r m OwnedVertex.selectorShape (by decide)
  have hbase : readings first.bank 24 = base := addr
  have hwidth : readings first.bank 41 = selectorWidth n K h := entry.bits
  have hcount : readings first.bank 42 = Fintype.card (Selector n K h) := entry.count
  obtain ⟨es,a,ma,read,costRead,mem,rank,_⟩ := SelectorRead.physical_run
    (pub := pub) (mac := mac) first.bank m base u stored hbase hwidth hcount two room
  have eqMem : ma = m := funext fun j => Fin.ext (congrFun mem j)
  subst ma
  have firstKeep (j : Reg) (hj : j.val < 39) : a j = r j := by
    have k : ∀ j : Reg, j.val < 39 → SelectorRead.reader.keeps j = true ∧
        OwnedVertex.selectorShape.keeps j = true := by decide
    exact (read.keepsReg (k j hj).1).trans (start.keepsReg (k j hj).2)
  let move := effect false a m loadOwner
  have setup := effect_runs pub mac false a m loadOwner (by decide)
  have mu : readings move.bank 15 = (p.1.1 i).val.2.val :=
    (congrArg Fin.val (firstKeep 15 (by decide))).trans entry.upper
  have mo : readings move.bank 25 = p.1.2.toNat :=
    (congrArg Fin.val (firstKeep 25 (by decide))).trans entry.orientation
  have mg : readings move.bank 39 = (groupSymbol p i high).val :=
    (congrArg Fin.val (firstKeep 3 (by decide))).trans entry.group
  have mc : readings move.bank 40 = i.val :=
    (congrArg Fin.val (firstKeep 4 (by decide))).trans entry.axis
  have md : readings move.bank 48 = n :=
    (congrArg Fin.val (firstKeep 5 (by decide))).trans entry.dim
  obtain ⟨fs,t,mt,shape,costShape,place,side,_,mem',_,_⟩ :=
    OwnedVertex.prepareShape_run pub mac p i high move.bank m mu mo mg mc md half two
  have eqMem' : mt = m := funext fun j => Fin.ext (congrFun mem' j)
  subst mt
  let tr := first.trace ++ (es ++ (move.trace ++ fs))
  have run : Runs pub mac decodeOwner r m tr t m := start.seq (read.seq (setup.seq shape))
  have all := run.unsigned_events (by decide)
  have fitWord {v : Word w} {k : ℕ} (eqn : v.val = k) : v = word w k :=
    Fin.ext (eqn.trans (word_val w k (eqn ▸ v.isLt)).symm)
  have rank' : (t 43).val = (selectorOrder n K h u).val :=
    (congrArg Fin.val ((shape.keepsReg (k := 43) (by decide)).trans
      (setup.keepsReg (k := 43) (by decide)))).trans rank
  refine ⟨t,tr,run,⟨rfl,List.flatMap_eq_nil_iff.mpr (fun e he => (all e he).1),fun e he => (all e he).2⟩,
    ?_,fitWord rank',fitWord place,fitWord side,?_⟩
  · have hc₁ : traceCost first.trace = 2 := rfl
    have hc₂ : traceCost move.trace = 3 := rfl
    simp only [tr,traceCost,VPVNP.RAMBuckets.cost_append] at *
    unfold decodeOwnerCost
    omega
  · intro j hj
    exact run.keepsReg ((by decide : ∀ j : Reg, j ∉ decodeScratch → decodeOwner.keeps j = true) j hj)

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPacketInverse

/-! # Recovering owned private choices from an actual packet return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM DiagonalResidueRAM Tally

variable {w n b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- At fixed, valid decoded keys the returning native traces are exactly the realizations of
the physical packet's fixed source modes. All operand loads and branches before the realization
are forced. -/
theorem scatterPacket_iff (u : Selector n K h) (i : Fin (n+1)) (owner : Bool)
    (r : Bank w) (m : Memory w) (one : r 59 = 1) (key : r 43 = word w (selectorOrder n K h u).val)
    (place : r 44 = word w (2^i.val)) (side : r 45 = wordBit w owner)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    {es t mt} :
    Runs pub mac (scatterPacket n b h K s) r m es t mt ↔
      ∃ ds : List Digit, ds.map Digit.mode = bodyModes b s u i owner ∧
        let e := result ds (Function.update r (58 : Reg) 0) m
        es = List.replicate (dispatchTicks (selectorOrder n K h u) i owner) (tick w) ++ e.trace ∧
          t = e.bank ∧ mt = e.mem := by
  rw [scatterPacket,dispatch_iff _ _ _ one fit]
  let k := selectorOrder n K h u
  have keyfit (k' : Fin (Fintype.card (Selector n K h))) : k'.val < 2^w :=
    k'.isLt.trans ((le_max_left ..).trans_lt fit)
  have ifit (i' : Fin (n+1)) : 2^i'.val < 2^w :=
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) i'.isLt.le).trans_lt ((le_max_right ..).trans_lt fit)
  have ofit (bit : Bool) : bit.toNat < 2^w :=
    bit.toNat_le.trans_lt ((Nat.one_le_pow (n+1) 2 (by decide)).trans_lt ((le_max_right ..).trans_lt fit))
  constructor
  · rintro ⟨k',i',bit,hk,hi,hbit,fs,rfl,hr⟩
    have ek : k' = k := by
      apply Fin.ext
      simpa only [word_val _ _ (keyfit k'),word_val _ _ (keyfit k)] using congrArg Fin.val (hk.symm.trans (show r 43 = word w k.val from key))
    have ei : i' = i := by
      apply Fin.ext
      apply (Nat.pow_right_injective (by decide : 2 ≤ 2))
      simpa only [word_val _ _ (ifit i'),word_val _ _ (ifit i)] using congrArg Fin.val (hi.symm.trans place)
    have eo : bit = owner := by
      have val := congrArg Fin.val (hbit.symm.trans side)
      change (word w bit.toNat).val = (word w owner.toNat).val at val
      rw [word_val _ _ (ofit bit),word_val _ _ (ofit owner)] at val
      cases bit <;> cases owner <;> simp_all
    subst k'
    subst i'
    subst bit
    rw [show (selectorOrder n K h).symm k = u from Equiv.symm_apply_apply ..] at hr
    obtain ⟨ds,hm,htr,ht,hm'⟩ := program_run_inv _ hr
    exact ⟨ds,hm,congrArg (_++·) htr,ht,hm'⟩
  · rintro ⟨ds,hm,rfl,rfl,rfl⟩
    refine ⟨k,i,owner,key,place,side,_,rfl,?_⟩
    simpa only [k,Equiv.symm_apply_apply,hm] using
      program_run pub mac ds (Function.update r (58 : Reg) 0) m

/-- The entire native realization, including every chronological probe and local guess,
is unique for a prescribed stream of private bits. -/
theorem scatterPacket_unique {u : Selector n K h} {i : Fin (n+1)} {owner : Bool} {r : Bank w} {m : Memory w}
    (one : r 59 = 1) (key : r 43 = word w (selectorOrder n K h u).val)
    (place : r 44 = word w (2^i.val)) (side : r 45 = wordBit w owner)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w) {es fs t t' mt mt'}
    (run : Runs pub mac (scatterPacket n b h K s) r m es t mt)
    (run' : Runs pub mac (scatterPacket n b h K s) r m fs t' mt')
    (eq : es.flatMap TeamRAM.Event.choices = fs.flatMap TeamRAM.Event.choices) :
    es = fs ∧ t = t' ∧ mt = mt' := by
  obtain ⟨ds,hm,rfl,rfl,rfl⟩ := (scatterPacket_iff u i owner r m one key place side fit).mp run
  obtain ⟨xs,hx,rfl,rfl,rfl⟩ := (scatterPacket_iff u i owner r m one key place side fit).mp run'
  have hds := (result_trace ds (Function.update r (58 : Reg) 0) m).1.2.1
  have hxs := (result_trace xs (Function.update r (58 : Reg) 0) m).1.2.1
  simp only [List.flatMap_append,List.append_cancel_left_eq,hds,hxs] at eq
  obtain rfl := choices_injective (hm.trans hx.symm) eq
  exact ⟨rfl,rfl,rfl⟩

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedSingleRowModel

/-! # Exact source cursors and memory of a physical singleton row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.Owned VPVNP.BurstRAM DiagonalResidueRAM

/-- A row of singleton trials fixes one ordered symbol pair and visits all remaining label digits.
Each pair that shares a coordinate has its own interval of singleton bits. -/
structure SingleRowData (n d len : ℕ) where
  /-- Coordinate at which the two symbols are fixed. -/
  axis : Fin (n+1)
  /-- Source symbol at the grouping coordinate. -/
  left : Fin d
  /-- Destination symbol at the grouping coordinate. -/
  right : Fin d
  /-- Absolute start of the global singleton reservation. -/
  bank : ℕ
  /-- Next selector address at entry. Singleton visits leave this cursor in place. -/
  selector : ℕ
  /-- Next address in the shared crossing stream at entry. -/
  crossing : ℕ
  /-- Prescribed bits at actual ordered endpoint labels. -/
  value : Label (n+1) d × Label (n+1) d → Fin len → Bool

namespace SingleRowData

variable {n d len w : ℕ} (D : SingleRowData n d len)

/-- A candidate is active precisely when the reconstructed endpoint labels share a coordinate. -/
abbrev selected (t : Fin (singlePairTrials n d)) := singleTrialValid D.axis D.left D.right t

/-- Actual endpoint labels of a candidate. -/
def pair (t : Fin (singlePairTrials n d)) : Label (n+1) d × Label (n+1) d :=
  (singleOrderedPairs D.axis D.left D.right t).val

/-- Consecutive bits at one endpoint pair, in the native ordinal order. -/
def bits (t : Fin (singlePairTrials n d)) := List.ofFn (D.value (D.pair t))

/-- Source mode of each singleton slot is determined by group equality. -/
def positions (t : Fin (singlePairTrials n d)) :=
  singlePositions (decide (D.left = D.right)) (D.bits t)

/-- Label codes returned by the physical candidate preparation. -/
def codes (t : Fin (singlePairTrials n d)) : ℕ × ℕ :=
  ((finFunctionFinEquiv (D.pair t).1).val,(finFunctionFinEquiv (D.pair t).2).val)

/-- Address of this candidate's interval in the complete ordered label-pair reservation. -/
def address (t : Fin (singlePairTrials n d)) :=
  singleBase D.bank (d^(n+1)) len (D.codes t).1 (D.codes t).2

/-- Number of shared crossing words consumed at a selected pair. -/
def crossWords := if D.left = D.right then 0 else len

/-- Crossing cursor and full memory after the first `k` trials of this ordered symbol row. -/
def before (m : Memory w) : ℕ → ℕ × Memory w
  | 0 => (D.crossing,m)
  | k+1 =>
    let prev := before m k
    if ht : k < singlePairTrials n d then
      let t := (⟨k,ht⟩ : Fin (singlePairTrials n d))
      if D.selected t then (prev.1+D.crossWords,image (D.positions t) (D.address t) prev.2)
      else prev
    else prev

/-- The step at a selected row index advances the shared stream by its width and performs
the actual local or copied stores. -/
theorem before_visit (m : Memory w) (t : Fin (singlePairTrials n d)) (h : D.selected t) :
    D.before m (t.val+1) = ((D.before m t.val).1+D.crossWords,
      image (D.positions t) (D.address t) (D.before m t.val).2) := by
  simp only [before,t.isLt,dite_true,Fin.eta,h,ite_true]

/-- A rejected candidate performs no stores and consumes no crossing word. -/
theorem before_skip (m : Memory w) (t : Fin (singlePairTrials n d)) (h : ¬D.selected t) :
    D.before m (t.val+1) = D.before m t.val := by
  simp only [before,t.isLt,dite_true,Fin.eta,h,ite_false]

/-- Initial routed input and address separation for all selected families. -/
def PreparedRow (src : Set ℕ) (m : Memory w) : Prop :=
  ∀ t, D.selected t → Prepared src (D.positions t)
    ⟨D.selector,(D.before m t.val).1,D.address t⟩ m

/-- Every prefix of the native stores preserves the routed input and the frame data in
the source region, including prefixes ending at rejected digit trials. -/
theorem before_source {src : Set ℕ} (m : Memory w) (prepared : D.PreparedRow src m) (k : ℕ) :
    ∀ j ∈ src, (D.before m k).2 j = m j := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro j hj
    by_cases hk : k < singlePairTrials n d
    · let t : Fin (singlePairTrials n d) := ⟨k,hk⟩
      by_cases yes : D.selected t
      · rw [D.before_visit m t yes]
        have ready := prepared_congr _ _ _ _ ih (prepared t yes)
        exact (ready.image_source hj).trans (ih j hj)
      · rw [D.before_skip m t yes]
        exact ih j hj
    · simpa only [before,hk,dite_false] using ih j hj

/-- The two label codes, their paired key and the exclusive end of their interval fit in the
full label-square allocation. This covers zero-length singleton intervals too. -/
theorem fits {limit : ℕ} (t : Fin (singlePairTrials n d))
    (keys : d^(n+1)*d^(n+1) ≤ limit) (allocation : D.bank+d^(n+1)*d^(n+1)*len < limit) :
    (D.codes t).1 < limit ∧ (D.codes t).2 < limit ∧
      (D.codes t).1*d^(n+1)+(D.codes t).2 < limit ∧ D.address t+len < limit := by
  let A := d^(n+1)
  let a := finFunctionFinEquiv (D.pair t).1
  let b := finFunctionFinEquiv (D.pair t).2
  have pos : 0 < A := pow_pos (Nat.zero_lt_of_lt D.left.isLt) _
  have key : a.val*A+b.val < A*A := by
    have hh := (finProdFinEquiv (a,b)).isLt
    change b.val+A*a.val < A*A at hh
    simpa only [Nat.add_comm,Nat.mul_comm] using hh
  have scale : A ≤ A*A := Nat.le_mul_of_pos_right A pos
  have last : (a.val*A+b.val+1)*len ≤ A*A*len := Nat.mul_le_mul_right len key
  change a.val < limit ∧ b.val < limit ∧ a.val*A+b.val < limit ∧ D.bank+(a.val*A+b.val)*len+len < limit
  change D.bank + A*A*len < limit at allocation
  rw [Nat.add_mul,Nat.one_mul] at last
  exact ⟨a.isLt.trans_le (scale.trans keys),b.isLt.trans_le (scale.trans keys),key.trans_le keys,by omega⟩

end SingleRowData

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedVertexCapacity

/-! # Exact capacity of the owned vertex directory

The cursor charges only valid packet trials. At the end of the row the
number of charged packets is precisely the physical strict-pair count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.Owned Finset

variable {n d blocks : ℕ}

/-- Number of physically selected packets before a local counter. -/
def selectedPrefix (i : Fin (n+1)) (pair : Symbols d) (k : ℕ) : ℕ :=
  ∑ j ∈ range k, (packetAtNat (blocks := blocks) i pair j).isSome.toNat

/-- The cursor reflects precisely the emitted triples at every intermediate trial. -/
theorem rowImage_cursor (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride width out : ℕ)
    (initial : ℕ → ℕ) (k : ℕ) :
    (rowImage (blocks := blocks) i pair high base stride width out initial k).1 =
      out + selectedPrefix (blocks := blocks) i pair k * (3*2^n) := by
  induction k with
  | zero => simp [rowImage, selectedPrefix]
  | succ k ih =>
    rw [rowImage]
    have hs : selectedPrefix (blocks := blocks) i pair (k+1) =
        selectedPrefix (blocks := blocks) i pair k + (packetAtNat (blocks := blocks) i pair k).isSome.toNat :=
      sum_range_succ ..
    rw [hs]
    cases h : packetAtNat (blocks := blocks) i pair k with
    | none => simpa using ih
    | some p => simp [appendPacket,ih,Nat.add_mul,Nat.add_assoc]

/-- The final number of selected packets equals the explicit physical row cardinality. -/
theorem selectedPrefix_end (i : Fin (n+1)) (pair : Symbols d) :
    selectedPrefix (blocks := blocks) i pair (packetTrials n d blocks) = 2*blocks*(d.choose 2)^n := by
  unfold selectedPrefix
  rw [← Fin.sum_univ_eq_sum_range]
  have part (t : Fin (packetTrials n d blocks)) :
      (packetAtNat (blocks := blocks) i pair t.val).isSome.toNat = if packetTrialValid t then 1 else 0 := by
    by_cases h : packetTrialValid t <;> simp [packetAtNat,packetTrial,t.isLt,h]
  simp_rw [part]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype]
  exact (Fintype.card_congr (packetRowEquiv i pair)).trans (card_packets_row i pair)

/-- Any one selected packet and all earlier output records fit inside the
exact row-sized buffer. -/
theorem selectedPrefix_capacity (i : Fin (n+1)) (pair : Symbols d)
    (t : Fin (packetTrials n d blocks)) (h : packetTrialValid t) :
    selectedPrefix (blocks := blocks) i pair t.val + 1 ≤ 2*blocks*(d.choose 2)^n := by
  rw [← selectedPrefix_end i pair]
  have e : selectedPrefix (blocks := blocks) i pair (t.val+1) =
      selectedPrefix (blocks := blocks) i pair t.val + 1 := by
    unfold selectedPrefix
    rw [sum_range_succ, (selected_fields i pair t h).1]
    rfl
  rw [← e]
  apply sum_le_sum_of_subset_of_nonneg (range_mono t.isLt)
  exact fun _ _ _ => Nat.zero_le _

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAPacketTallyRow

/-! # Native execution of every selected packet in one physical declaration row

The invariant tracks the subtotal in every cut direction and preserves the
header, packet banks and all memory outside the local row and digit scratch.
Validity is tested on the actual selector words stored at each packet address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PacketTally

open RoutingISA Physical Physical.Owned VPVNP.BurstRAM Tally
open scoped Classical

/-- An address outside both mutable work arrays. -/
def Outside (n h row scratch a : ℕ) : Prop :=
  (a < row ∨ row+(n+1) ≤ a) ∧ (a < scratch ∨ scratch+h ≤ a)

/-- Natural fit and separation facts for the fixed owned-row allocation. -/
structure Rooms (w n d blocks K h row scratch head bank stride : ℕ) : Prop where
  /-- The header fits eight words. -/
  metadata : head+7 < 2^w
  /-- Candidate enumeration fits one counter. -/
  counter : packetTrials n d blocks < 2^w
  /-- Packet stride is positive. -/
  positive : 0 < stride
  /-- The selector prefix fits in one packet. -/
  width : selectorWidth n K h ≤ stride
  /-- The complete padded packet bank fits. -/
  packets : bank+(d*d)^(n+1)*2*blocks*stride ≤ 2^w
  /-- The mutable pair row fits. -/
  rowWords : row+(n+1) ≤ 2^w
  /-- The temporary decoded edge sequence fits. -/
  digitWords : scratch+h ≤ 2^w
  /-- Row and scratch do not overlap. -/
  work : scratch+h ≤ row ∨ row+(n+1) ≤ scratch
  /-- Metadata survives the writes. -/
  metadataOutside : ∀ k < 8, Outside n h row scratch (head+k)
  /-- Every allocated packet word survives the writes. -/
  packetOutside : ∀ a, bank ≤ a → a < bank+(d*d)^(n+1)*2*blocks*stride → Outside n h row scratch a

private theorem header_transfer {mem old : ℕ → ℕ} {a n K h row scratch s : ℕ}
    (head : Header old a n K h row scratch s) (keep : ∀ k < 8, mem (a+k) = old (a+k)) :
    Header mem a n K h row scratch s :=
  ⟨(keep 0 (by decide)).trans head.bits,(keep 1 (by decide)).trans head.terms,
    (keep 2 (by decide)).trans head.radix,(keep 3 (by decide)).trans head.rowBase,
    (keep 4 (by decide)).trans head.dimension,(keep 5 (by decide)).trans head.digits,
    (keep 6 (by decide)).trans head.count,(keep 7 (by decide)).trans head.edgeWidth⟩

private theorem words_transfer (n K h : ℕ) {mem old : ℕ → ℕ} {a : ℕ}
    (same : ∀ k < selectorWidth n K h, mem (a+k) = old (a+k)) :
    (SelectorRead.Valid mem a (selectorWidth n K h) (Fintype.card (Selector n K h)) ↔
      SelectorRead.Valid old a (selectorWidth n K h) (Fintype.card (Selector n K h))) ∧
      selection n K h mem a = selection n K h old a := by
  have decoded : SelectorRead.decoded mem a (selectorWidth n K h) =
      SelectorRead.decoded old a (selectorWidth n K h) := by
    apply congrArg (VPVNP.RAMSerialization.wordBits _).symm
    exact funext fun j => by rw [same j.val j.isLt]
  have valid : SelectorRead.Valid mem a (selectorWidth n K h) (Fintype.card (Selector n K h)) ↔
      SelectorRead.Valid old a (selectorWidth n K h) (Fintype.card (Selector n K h)) := by
    unfold SelectorRead.Valid
    rw [decoded]
    exact and_congr_left' (forall_congr' fun j => forall_congr' fun hj => by rw [same j hj])
  refine ⟨valid,?_⟩
  by_cases hv : SelectorRead.Valid old a (selectorWidth n K h) (Fintype.card (Selector n K h))
  · simp only [selection,dite_eq_left hv,dite_eq_left (valid.mpr hv),Option.some.injEq]
    congr 2
    exact congrArg Fin.val decoded
  · simp only [selection,dite_eq_right hv,dite_eq_right (valid.not.mpr hv)]

private structure RowState {n d blocks : ℕ} (i : Fin (n+1)) (sym : Symbols d)
    (f : Packet n d blocks → Fin (n+1) → ℕ) (old : ℕ → ℕ) (h row scratch : ℕ)
    (reg : Reg → ℕ) (k : ℕ) (z : NatState) : Prop where
  low : ∀ r : Reg, r.val < 24 → r ≠ 18 → z.reg r = reg r
  cursor : z.reg 18 = k
  subtotal : ∀ j : Fin (n+1), z.mem (row+j.val) = old (row+j.val) + rowPrefix i sym f k j
  outside : ∀ a, Outside n h row scratch a → z.mem a = old a

private theorem ready_transfer {n d blocks : ℕ} (i : Fin (n+1)) (sym : Symbols d)
    (stride bank k : ℕ) (x y : NatState)
    (head : RoutingISA.Owned.packetReady (blocks := blocks) i sym stride bank 0 x)
    (low : ∀ r : Reg, r.val < 24 → r ≠ 18 → y.reg r = x.reg r) (cursor : y.reg 18 = k) :
    RoutingISA.Owned.packetReady (blocks := blocks) i sym stride bank k y := by
  simp only [RoutingISA.Owned.packetReady] at head ⊢
  simp only [low 0 (by decide) (by decide),low 1 (by decide) (by decide),
    low 2 (by decide) (by decide),low 10 (by decide) (by decide),low 11 (by decide) (by decide),
    low 12 (by decide) (by decide),low 13 (by decide) (by decide),low 14 (by decide) (by decide),
    low 15 (by decide) (by decide),low 16 (by decide) (by decide),low 17 (by decide) (by decide),
    low 19 (by decide) (by decide),cursor,true_and]
  tauto

/-- Complete concrete scan of a strict physical row, including skipped trials and
the native selector and accumulator callback at every valid trial. The success
condition involves only the original addressed packet words. -/
theorem row_run {w n d blocks K h : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (sym : Symbols d)
    (b s row scratch bank stride : ℕ)
    (ready : RoutingISA.Owned.packetReady (blocks := blocks) i sym stride bank 0 (.ofWords r m))
    (head : Header (readings m) (readings r 8) n K h row scratch s)
    (room : Rooms w n d blocks K h row scratch (readings r 8) bank stride)
    (sums : ∀ j : Fin (n+1), readings m (row+j.val)+packetTrials n d blocks*(h*s) < 2^w) :
    let addr := fun p : Packet n d blocks => bank+packetIndex p*stride
    let f := fun (p : Packet n d blocks) => contribution K h b s (readings m) (addr p) p
    TestRun pub mac (RoutingISA.Owned.rowLoop (RoutingISA.Owned.packetCandidate n) callback) r m
      ((∑ t : Fin (packetTrials n d blocks),
        (6*n+22 + if packetTrialValid t then cost n K h else 1))+1)
      (∀ p : {p : Packet n d blocks // p.1.1 i = sym}, SelectorRead.Valid (readings m) (addr p.val)
        (selectorWidth n K h) (Fintype.card (Selector n K h)))
      (fun z => (∀ j : Fin (n+1), z.mem (row+j.val) = readings m (row+j.val)+∑ p : {p : Packet n d blocks // p.1.1 i = sym}, f p.val j) ∧
        (∀ a, Outside n h row scratch a → z.mem a = readings m a) ∧
        (∀ q : Reg, q.val < 24 → q ≠ 18 → z.reg q = readings r q) ∧ z.reg 18 = packetTrials n d blocks) := by
  let old := readings m
  let reg := readings r
  let addr (p : Packet n d blocks) := bank+packetIndex p*stride
  let f (p : Packet n d blocks) := contribution K h b s old (addr p) p
  let I := RowState i sym f old h row scratch reg
  let good (t : Fin (packetTrials n d blocks)) := ∀ ht : packetTrialValid t,
    SelectorRead.Valid old (addr (packetRowEquiv i sym ⟨t,ht⟩).val) (selectorWidth n K h)
      (Fintype.card (Selector n K h))
  have init : I 0 (.ofWords r m) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,cur,_⟩ := ready
    exact ⟨fun _ _ _ => rfl,cur,fun j => by simp [rowPrefix,old,NatState.ofWords],fun _ _ => rfl⟩
  have stable : RoutingISA.Owned.stableLow I := fun k z y hs keep hm =>
    ⟨fun j hj ne => (keep j hj).trans (hs.low j hj ne),(keep 18 (by decide)).trans hs.cursor,
      fun j => (congrFun hm _).trans (hs.subtotal j),fun a ha => (congrFun hm a).trans (hs.outside a ha)⟩
  have regs k z (hs : I k z) := ready_transfer i sym stride bank k _ z ready hs.low hs.cursor
  have skip (t : Fin (packetTrials n d blocks)) (ht : ¬packetTrialValid t) (z : NatState) (hs : I t.val z) :
      I (t.val+1) (RoutingISA.Owned.increment 18 z) := by
    refine ⟨fun j hj ne => (Function.update_of_ne ne ..).trans (hs.low j hj ne),
      by simp [RoutingISA.Owned.increment,hs.cursor],
      fun j => ?_,hs.outside⟩
    simpa only [RoutingISA.Owned.increment,prefix_skip i sym f t ht] using hs.subtotal j
  have visit (t : Fin (packetTrials n d blocks)) (ht : packetTrialValid t) (u : Bank w) (mu : Memory w)
      (hs : I t.val (.ofWords u mu)) (atPacket : RoutingISA.Owned.packetAt i sym stride bank t (.ofWords u mu)) :
      TestRun pub mac callback u mu (cost n K h) (good t) (RoutingISA.Owned.nextAt I 18 t.val) := by
    let p := (packetRowEquiv i sym ⟨t,ht⟩).val
    have rank := trialPacketIndex_eq i sym ⟨t,ht⟩
    have pk : readings u 24 = addr p := by simpa only [NatState.ofWords,addr,p,← rank] using atPacket.1
    have pkIndex : packetIndex p < (d*d)^(n+1)*2*blocks := rank ▸ trialPacketIndex_lt i sym t
    have bound : addr p+stride ≤ bank+(d*d)^(n+1)*2*blocks*stride := by
      have v := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt pkIndex)
      rw [Nat.succ_mul] at v
      dsimp [addr]; omega
    have width := room.width
    have packetSpace := room.packets
    have packetRoom : addr p+selectorWidth n K h ≤ 2^w := by omega
    have h8 : readings u 8 = reg 8 := hs.low 8 (by decide) (by decide)
    have live : Header (readings mu) (readings u 8) n K h row scratch s := by
      rw [h8]
      exact header_transfer head fun k hk => hs.outside _ (room.metadataOutside k hk)
    have liveBits (k : ℕ) (hk : k < selectorWidth n K h) :
        readings mu (addr p+k) = old (addr p+k) := by
      apply hs.outside _ (room.packetOutside _ ?_ ?_)
      · dsimp [addr]; omega
      · omega
    have ⟨valid,sel⟩ := words_transfer n K h liveBits
    have fit (j : ℕ) (hj : j < n+1) : readings mu (row+j)+h*s < 2^w := by
      let v : Fin (n+1) := ⟨j,hj⟩
      have start := hs.subtotal v
      change readings mu (row+j) = old (row+j)+rowPrefix i sym f t.val v at start
      have sum := sums v
      have pre := prefix_le i sym f (h*s) (fun p j => contribution_le ..) t.val v
      have mx := Nat.mul_le_mul_right (h*s) (Nat.succ_le_of_lt t.isLt)
      rw [Nat.succ_mul] at mx
      change old (row+j)+packetTrials n d blocks*(h*s) < _ at sum
      omega
    have run := callback_test (pub := pub) (mac := mac) u mu p b s row scratch (addr p) pk live
      (h8 ▸ room.metadata) packetRoom room.rowWords room.digitWords room.work fit
    apply run.mono le_rfl (valid.trans ⟨fun good _ => good,fun good => good ht⟩)
    rintro z ⟨⟨rows,out⟩,low⟩
    have cur := (low 18 (by decide)).trans hs.cursor
    have one : reg 1 = 1 := ready.2.1
    refine ⟨(low 1 (by decide)).trans ((hs.low 1 (by decide) (by decide)).trans one),cur,
      ⟨fun j hj ne => (Function.update_of_ne ne ..).trans ((low j (by omega)).trans (hs.low j hj ne)),
      by simp [RoutingISA.Owned.increment,cur],fun j => ?_,
      fun a ha => (out a ha.1 ha.2).trans (hs.outside a ha)⟩⟩
    have cg : contribution K h b s (readings mu) (addr p) p j = f p j := by
      simp only [f,contribution,sel]
    change z.mem (row+j.val) = old (row+j.val) + rowPrefix i sym f (t.val+1) j
    rw [rows j,cg,show readings mu (row+j.val) = _ from hs.subtotal j,prefix_valid i sym f t ht]
    exact Nat.add_assoc ..
  have run := RoutingISA.Owned.packetRow_run pub mac i sym stride bank callback (fun _ => cost n K h)
    good I stable regs room.counter room.positive (fun t => trialPacketBase_lt i sym t room.positive room.packets)
    visit skip r m init
  apply run.mono le_rfl ?_ ?_
  · constructor
    · intro all p
      let t := (packetRowEquiv i sym).symm p
      have same : packetRowEquiv i sym t = p := Equiv.apply_symm_apply ..
      exact same ▸ all t.val t.property t.property
    · intro all t ht _
      exact all (packetRowEquiv i sym ⟨t,ht⟩)
  · intro z hs
    exact ⟨fun j => (hs.subtotal j).trans (congrArg (old (row+j.val)+·) (prefix_full i sym f j)),
      hs.outside,hs.low,hs.cursor⟩

/-- Constant setup, linear selector read and one quotient and row update per slot. -/
theorem cost_eq (n K h : ℕ) : cost n K h = 39 + 12*selectorWidth n K h + 15*h := by
  change 24+(4+selectorWidth n K h*12+1+3+(15*h+7)) = _
  omega

/-- On the selector assignment stored in the owned packet banks, the entire packet
pass adds exactly the first sum in the strict physical row formula. -/
theorem physical_row_run {w n d blocks K h : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (sym : Symbols d)
    (b s row scratch bank stride : ℕ) (select : Packet n d blocks → Selector n K h)
    (ready : RoutingISA.Owned.packetReady (blocks := blocks) i sym stride bank 0 (.ofWords r m))
    (head : Header (readings m) (readings r 8) n K h row scratch s)
    (room : Rooms w n d blocks K h row scratch (readings r 8) bank stride)
    (sums : ∀ j : Fin (n+1), readings m (row+j.val)+packetTrials n d blocks*(h*s) < 2^w)
    (stored : ∀ p : {p : Packet n d blocks // p.1.1 i = sym},
      SelectorRead.Stored (readings m) (bank+packetIndex p.val*stride) (select p.val)) :
    BoundedRun pub mac (RoutingISA.Owned.rowLoop (RoutingISA.Owned.packetCandidate n) callback) r m
      ((∑ t : Fin (packetTrials n d blocks),
        (6*n+22 + if packetTrialValid t then cost n K h else 1))+1)
      (fun z => (∀ j : Fin (n+1), z.mem (row+j.val) = readings m (row+j.val) +
        ∑ t : {t : Fin (packetTrials n d blocks) // packetTrialValid t},
          crossCount b s select (.inl (packetRowEquiv i sym t).val) j) ∧
        (∀ a, Outside n h row scratch a → z.mem a = readings m a) ∧
        (∀ q : Reg, q.val < 24 → q ≠ 18 → z.reg q = readings r q) ∧ z.reg 18 = packetTrials n d blocks) := by
  have run := row_run pub mac r m i sym b s row scratch bank stride ready head room sums
  have valid (p : {p : Packet n d blocks // p.1.1 i = sym}) :
      SelectorRead.Valid (readings m) (bank+packetIndex p.val*stride) (selectorWidth n K h)
        (Fintype.card (Selector n K h)) := by
    refine ⟨fun j hj => ?_,(stored p).rank ▸ (selectorOrder n K h (select p.val)).isLt⟩
    rw [stored p ⟨j,hj⟩]
    exact Nat.lt_succ_of_le (Bool.toNat_le _)
  apply (run.complete valid).mono le_rfl
  rintro z ⟨rowAt,remaining⟩
  refine ⟨fun j => (rowAt j).trans (congrArg (readings m (row+j.val)+·) ?_),remaining⟩
  apply Fintype.sum_equiv (packetRowEquiv i sym).symm
  intro p
  rw [Equiv.apply_symm_apply]
  simp only [contribution,selection_of_stored (stored p)]
  rfl

end Cube.PacketTally

end BorderVNP
end Computability
end OAI

end
