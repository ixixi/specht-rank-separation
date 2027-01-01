module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0215
public import OAI.Computability.BorderVNP.PlaneProof.S0137
public import OAI.Computability.BorderVNP.PlaneProof.S0109
public import OAI.Computability.BorderVNP.PlaneProof.S0208
public import OAI.Computability.BorderVNP.PlaneProof.S0216
public import OAI.Computability.BorderVNP.PlaneProof.S0120
public import OAI.Computability.BorderVNP.PlaneProof.S0018

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TransmissionReferencePacket

/-! # The advised reference index in the literal packet of §11 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0002 (wordData_length)

/-- The three consecutive parts of the physical advice packet. The frame extension
has one word for each field from 31 through 111 inclusive. -/
structure ReferencePacket (w d : ℕ) where
  /-- Header, gates and input addresses of the signed residue-entry routine. -/
  entry : List (Word w)
  /-- The 81 scalar words installed after the fixed boot frame. -/
  extension : Fin 81 → Word w
  /-- The chosen matrix-index coordinate H*. -/
  reference : Fin d → Bool

variable {w d : ℕ}

/-- Number of packed bits preceding the reference index. -/
def ReferencePacket.offset (p : ReferencePacket w d) : ℕ := w * (p.entry.length+81)

/-- The entry data and extension words precede the unmodified reference-index bits. -/
def ReferencePacket.bits (p : ReferencePacket w d) : List Bool :=
  (p.entry ++ List.ofFn p.extension).flatMap wordBits ++ List.ofFn p.reference

private theorem packetPrefix_length (p : ReferencePacket w d) :
    ((p.entry ++ List.ofFn p.extension).flatMap wordBits).length = p.offset := by
  rw [wordData_length, List.length_append, List.length_ofFn, ReferencePacket.offset, Nat.mul_comm]

/-- The reference field occupies exactly the last `d` bits. -/
theorem ReferencePacket.bits_length (p : ReferencePacket w d) : p.bits.length = p.offset+d := by
  rw [ReferencePacket.bits,List.length_append,packetPrefix_length,List.length_ofFn]

/-- Reading the addressed advice bit in the reference field returns its genuine index bit. -/
theorem ReferencePacket.reference_at (p : ReferencePacket w d) (i : Fin d) :
    p.bits[p.offset+i.val]? = some (p.reference i) := by
  rw [ReferencePacket.bits,List.getElem?_append_right (by rw [packetPrefix_length]; omega),
    packetPrefix_length,Nat.add_sub_cancel_left]
  simp

variable {pc reg k routines m g R r a : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- Pin one real literal bit per processor to the corresponding packet position.
Outside the packet the designated position is canonically zero. -/
def SiteData.withPacket (pack : Fin (R+1) → ReferencePacket w d) : SiteData R r reg k w a :=
  { S with advice := fun u j => (pack u).bits[j.val]?.getD false }

/-- The native gather installs every reference bit of H* at the frame's starbase.
The reference contents are derived from the actual pinned literal assignments. -/
theorem gather_reference (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : Fits P lib r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (mem : Memory w)
    (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiring P lib (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    f.At (readings pub) (readings mem) → Frame L (readings pub) (readings mem) → F.ContainsInput mem →
    A.At (readings pub) (readings mem) → f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    A.offset = adviceOffset P lib r w n → (pack u).offset+d ≤ A.count →
    starbase = A.dst + (pack u).offset →
    TestRun pub mac readLiteralAdvice s mem (literalAdviceSetup.slots+A.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = A.copied f (readings mem) A.count ∧
        ∀ i : Fin d, z.mem (starbase+i.val) = (TeamTapeInputEmit.word w ((pack u).reference i).toNat).val) := by
  intro G L F broadcast pins physical fields room fits off count star
  have installed := gather_advice P lib (S.withPacket pack) d link n e fit u pin ext ibase hbase starbase
    pub mac s mem f A broadcast pins physical fields room fits off
  have procs : f.processors = r := broadcast.2.2.1.symm.trans pins.processors
  have enough : A.count ≤ r := procs ▸ fits.count
  apply installed.mono le_rfl Iff.rfl
  rintro z ⟨image, allBits⟩
  refine ⟨image, fun i => ?_⟩
  have hval := i.isLt
  have hi : (pack u).offset+i.val < A.count := by omega
  let j : Fin r := ⟨(pack u).offset+i.val, hi.trans_le enough⟩
  have atSite := allBits j hi
  rw [star,Nat.add_assoc]
  change z.mem (A.dst+j.val) = _
  rw [atSite]
  change (TeamTapeInputEmit.word w ((pack u).bits[(pack u).offset+i.val]?.getD false).toNat).val = _
  rw [(pack u).reference_at, Option.getD_some]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteProcessorLoop

/-! # Field-augmented elementary instruction loop

Clock charging, timestamp reset and ordinary memory callbacks are the same
elementary instructions of the signed validator and carry a neutral field factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamPrivateFragment
open VPVNP.BurstRAM (Word wordBits)
open RAMSerialization (WordRecord)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0191 (rename_acc)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0100 (callback)

variable {Q Γ : Type} {p r k a m g width H : ℕ} {F : Type*} [Field F] [Fintype F] {hw : 2 ≤ width+1}

/-- The private-halt factor in the actual nested instruction loop. -/
noncomputable def loopFactor {P : TeamOpcode.Program p r k a} (lib : Fin a → Macro Q Γ m g)
    (w : Returns Q Γ F m a) : Loop.Label P Q m g → F
  | .privateCall _ j _ q => privateFactor (lib j) (w j) q
  | _ => 1

/-- The original loop code with field weights, ready to install in the physical processor. -/
noncomputable def loopCode (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) :=
  FieldStack.productCode (Loop.code P lib) (loopFactor lib w)

/-- A charged fetch preserves the accumulator on every physical clock and dispatcher row. -/
theorem clock_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a)
    (sg : Option Bool) (acc : F) (pub : Fin k → Word width) (s : TeamOpcode.State width p r)
    (block left elapsed cap : Word width) (safe : elapsed.val+left.val < 2^width)
    (base : Stacks (TeamSite.Port r k (m*g))) (hc : base ∘ TeamSite.Port.clock = TeamLocalClock.bank pub s block left elapsed cap)
    (bits : List Bool) :
    let x := TeamLocalClock.Loop.result P pub s block left elapsed cap
    ∃ n ≤ 1050*(width+1)^2, StackRuns (replay (loopCode P lib w)) n
      ((.clock sg (.enter s.pc),Fintype.equivFin F acc),bits) base
      ((.clock sg (.exit x.1),Fintype.equivFin F acc),bits) (installStacks TeamSite.Port.clock base x.2) := by
  intro x
  obtain ⟨n,hn,h⟩ := TeamLocalClock.Loop.step P pub s block left elapsed cap safe
  let label := fun q => (Loop.Label.clock (P := P) (Q := Q) (m := m) (g := g) sg q,Fintype.equivFin F acc)
  have r := h.lift TeamSite.Port.clock (fun _ _ he => TeamSite.Port.clock.inj he) label base (target := loopCode P lib w) (by
    intro q hq
    have eq : Loop.code P lib (.clock sg q) = (TeamLocalClock.Loop.rows P q).rename TeamSite.Port.clock (.clock sg) := by
      cases q <;> first | rfl | simp [TeamLocalClock.Loop.rows] at hq
    simp only [loopCode,FieldStack.productCode,label,loopFactor,Equiv.symm_apply_apply,mul_one,eq,rename_acc])
  have he := installStacks_eq (fun _ _ he => TeamSite.Port.clock.inj he) base (TeamLocalClock.bank pub s block left elapsed cap) (congrFun hc)
  exact ⟨n,hn,by simpa only [he] using replay_segment r bits⟩

/-- Timestamp clearing contributes no field factor and reaches the original next PC. -/
theorem reset_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a)
    (sg : Option Bool) (acc : F) (pc : Fin p) (s : Stacks (TeamSite.Port r k (m*g))) (bits : List Bool) :
    StackRuns (replay (loopCode P lib w)) ((s (.clock .stamp)).length+1)
      ((Loop.resume sg pc,Fintype.equivFin F acc),bits) s
      ((.clock sg (.enter pc),Fintype.equivFin F acc),bits) (Function.update s (.clock .stamp) []) := by
  let q := fun z => (Loop.Label.reset (P := P) (Q := Q) (m := m) (g := g) sg pc z,Fintype.equivFin F acc)
  apply replay_segment
  apply TeamLink.routine_id (SliceArithmetic.CallClear.clear_runs _ s) (loopCode P lib w) q (.clock sg (.enter pc),Fintype.equivFin F acc)
  intro u
  simp only [loopCode,FieldStack.productCode,q,Loop.code,loopFactor,Equiv.symm_apply_apply,mul_one,rename_acc]
  congr 1
  funext o
  cases o <;> rfl

/-- An ordinary memory callback consumes the same previous-word bits, emits the
same records and preserves the field accumulator. -/
theorem memory_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a)
    (sg : Option Bool) (acc : F) (pc : Fin p) (op : TeamMemoryCallback.Op r) (old : Word width) (suffix : List Bool)
    {s : Stacks (TeamSite.Port r k (m*g))} {rs : List (WordRecord (width+1))}
    (ready : Work.Ready hw H rs s) (pub : Fin k → Word width) (state : TeamOpcode.State width p r)
    (meter : Fin 6 → Word width) (tick cap : Word width)
    (clock : s ∘ TeamSite.Port.clock = TeamLocalClock.banks pub state.logged meter cap (wordBits tick))
    (free : rs.length+2 ≤ 4*H) :
    ∃ t out, t ≤ 186*width+227 ∧ StackRuns (replay (loopCode P lib w)) t
      ((.clock sg (.exit (.callback (Work.memoryExit pc op))),Fintype.equivFin F acc),(wordBits old).reverse++suffix) s
      ((Loop.resume sg pc,Fintype.equivFin F acc),suffix) out ∧ Work.Ready hw H (rs++TeamMemoryCallback.pair op state.reg tick old) out ∧
      out ∘ TeamSite.Port.clock = TeamLocalClock.banks pub
        (TeamOpcode.State.logged ⟨pc,TeamMemoryCallback.registers op state.reg old⟩) meter cap (wordBits tick) := by
  have entry := ready.memoryReady (pub := pub) (reg := state.reg) (tick := tick)
    (funext fun j => congrFun clock (.isa j)) (congrFun clock .stamp) (congrFun clock .copyScratch)
  obtain ⟨t,b,ht,run,out⟩ := TeamMemoryCallback.run op old suffix entry free
  let label := fun z => (Loop.Label.memory (P := P) (Q := Q) (m := m) (g := g) sg pc op z,Fintype.equivFin F acc)
  have path := TeamLink.replay_lift run (loopCode P lib w) TeamSite.memory TeamSite.memory_injective label s (by
    intro j hj
    have eq : Loop.code P lib (.memory sg pc op j) = (TeamMemoryCallback.code op j).rename TeamSite.memory (.memory sg pc op) := by
      cases j <;> first | rfl | simp [TeamMemoryCallback.code] at hj
    simp only [loopCode,FieldStack.productCode,label,loopFactor,Equiv.symm_apply_apply,mul_one,eq,rename_acc])
  have first : StackRuns (replay (loopCode P lib w)) 1
      ((.clock sg (.exit (.callback (Work.memoryExit pc op))),Fintype.equivFin F acc),(wordBits old).reverse++suffix) s
      (label (TeamMemoryCallback.entry op),(wordBits old).reverse++suffix) s := by
    cases op <;> apply StackRuns.cons _ (StackRuns.nil ..) <;> apply StackStep.goto <;>
      simp [replay,loopCode,FieldStack.productCode,Loop.code,loopFactor,Work.memoryExit,label,callback,StackOp.rename]
  have last : StackRuns (replay (loopCode P lib w)) 1 (label .done,suffix) (Work.withMemory s b)
      ((Loop.resume sg pc,Fintype.equivFin F acc),suffix) (Work.withMemory s b) := by
    apply StackRuns.cons _ (StackRuns.nil ..)
    exact .goto (by simp [replay,loopCode,FieldStack.productCode,Loop.code,loopFactor,label,StackOp.rename])
  rw [installStacks_eq TeamSite.memory_injective s (s ∘ TeamSite.memory) (fun _ => rfl),Work.installMemory] at path
  refine ⟨_,_,by omega,(first.trans path).trans last,ready.withMemory out,?_⟩
  funext j
  cases j with
  | isa j => exact congrFun out.registers j
  | stamp => exact out.time
  | copyScratch => exact out.tmp
  | meter j => exact congrFun clock (.meter j)
  | maxBurst => exact congrFun clock .maxBurst

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteProcessorRowLive

/-! # From a guarded live RAM row to a complete physical processor replay -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape RAMSerialization TeamPrivateFragment Layout TeamTapeHandoff TeamLocalClock
open TeamSiteChoices TeamSiteEvents SupplyRun RAMTape.PublicExprMachine

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- Clock window after successful reception of a live predecessor. -/
abbrev Context.window (elapsed : Word w) := blockWindow X.block X.limit elapsed X.cap

/-- Canonical actual register/clock installation inside the full endpoint's work bank. -/
noncomputable def Context.loopBank (s : TeamOpcode.State w p r) (elapsed : Word w) :=
  installStacks TeamSite.Port.clock (X.base ∘ site) ((X.window elapsed).bank X.pub s)

theorem Context.windowSafe (elapsed : Word w) (ok : elapsed ≤ X.limit) : (X.window elapsed).Safe := by
  unfold Window.Safe
  rw [← blockWindow_total X.block X.limit elapsed X.cap ok]
  exact X.limit.isLt

/-- Actual starting RAM clock bank at the beginning of the live row. -/
theorem Context.loopBank_clock (s : TeamOpcode.State w p r) (elapsed : Word w) :
    X.loopBank s elapsed ∘ TeamSite.Port.clock = (X.window elapsed).bank X.pub s :=
  funext fun i => installStacks_at (fun _ _ he => TeamSite.Port.clock.inj he) _ _ i

/-- Initialized chronological records and all private scratch survive the startup decoder. -/
theorem Context.loopBank_work (s : TeamOpcode.State w p r) (elapsed : Word w) :
    Work.Ready X.hw₂ (2^e) X.initial (X.loopBank s elapsed) := X.work.installClock _

/-- The physical ending-frame test on a live block is exactly the row's transmitted
candidate (or the final halt test). -/
theorem Context.guard_frame (live : Option (Fin p)) (regs : Fin r → Word w) (elapsed : Word w) :
    X.guard (Finish.frame (Endpoint.closeMode live) regs elapsed) =
      Endpoint.valid (Endpoint.closeMode live) X.last regs elapsed (X.base .outgoing) := by
  cases hl : X.last <;> cases live <;> simp [Context.guard,Endpoint.valid,hl,Endpoint.closeMode,Finish.frame,Finish.Mode.halted,Frame.halted]

/-- Time envelope of one complete physical instruction loop, including its terminal fetch. -/
abbrev nativeCost (w m g fuel : ℕ) (es : List (TeamRAM.Event w)) :=
  Work.chunkBudget w m g fuel es + Work.closeBudget w

/-- An exact guarded native chunk gives a true physical terminal. Its transmitted frame
and memory sorting tests determine whether that terminal validates the chunk. -/
theorem Context.live_model (fuel : ℕ) (s z : TeamOpcode.State w p r) (elapsed : Word w)
    (inputFrame : X.frame = .live (packed w s.pc.val) s.reg elapsed) (safe : elapsed ≤ X.limit)
    (es : List (TeamRAM.Event w)) (fin : Window w) (live : Option (Fin p))
    (chunk : Chunk (P.fetch X.pub (macros lib fuel)) s (X.window elapsed) es z fin)
    (closed : Closed P X.pub z fin live) :
    X.Model (chunkBits es) (chunkSign (some false) es)
      (X.guard (Finish.frame (Endpoint.closeMode live) z.reg fin.elapsed) = true ∧ X.sorted es)
      (X.cost (nativeCost w m g fuel es) es) := by
  let sg := chunkSign (some false) es
  let decoded := X.loopBank s elapsed
  have sc := X.windowSafe elapsed safe
  obtain ⟨t,b,ht,run,wr,cr⟩ := close_complete P X.pub lib fuel chunk live closed (some false) X.initial
    decoded [] sc (X.loopBank_clock ..) (X.loopBank_work ..) X.space
  rw [List.append_nil] at run
  have fc : fin.cap = X.cap := (chunk.clock sc).2.2.2.2.2.2
  have view := X.startup
  rw [inputFrame] at view
  obtain ⟨tt,htt,out,hfull,hsites⟩ := Endpoint.live_block P lib X.last X.fits X.pub s z X.block X.limit
    elapsed X.cap fin.block fin.global fin.elapsed safe [] (chunkBits es) [] [] (X.base ∘ endpoint)
    (by simpa only [List.append_nil,Function.comp_assoc] using view) X.payload t sg live b run (fun i => by
      rw [← fc]; exact congrFun cr i)
  have hb : RecordBuffer.Holds X.hw₂ (2^e) (X.slots es) (out ∘ Endpoint.Port.site ∘ probe ∘ TeamProbeEmit.Port.buffer) := by
    have same : out ∘ Endpoint.Port.site ∘ probe ∘ TeamProbeEmit.Port.buffer = b ∘ probe ∘ TeamProbeEmit.Port.buffer :=
      funext fun i => hsites _
    rw [same,Context.slots,inputFrame]
    exact wr.buffer
  rw [X.guard_frame]
  apply X.finish es sg _ (nativeCost w m g fuel es) _ hfull hb
  change t ≤ nativeCost w m g fuel es at ht
  nlinarith

/-- From a typed live exit certificate, recover the exact native chunk and close mode. -/
theorem Context.forward_live (fuel : ℕ) (word elapsed : Word w) (regs : Fin r → Word w)
    (inputFrame : X.frame = .live word regs elapsed) {es : List (TeamRAM.Event w)} {out : Frame w r}
    (certificate : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out) :
    X.Model (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es)
      (X.cost (nativeCost w m g fuel es) es) := by
  rw [inputFrame] at certificate
  obtain ⟨ok,pc,z,fin,hpc,chunk,endMode⟩ := certificate
  subst word
  let s : TeamOpcode.State w p r := ⟨pc,regs⟩
  rcases endMode with ⟨guard,rfl⟩ | ⟨guard,rfl⟩
  · exact X.live_model fuel s z elapsed inputFrame ok es fin none chunk (Or.inl ⟨rfl,congrArg Prod.fst guard⟩)
  · exact X.live_model fuel s z elapsed inputFrame ok es fin (some z.pc) chunk (Or.inr ⟨rfl,congrArg Prod.fst guard⟩)

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteProcessorRowHalt

/-! # Physical processor rows after the native RAM has accepted

A canonical halted predecessor consumes no branch choices. The local clock, physical
successor comparison and occupied sort lanes are still checked on each such row. Its
initialization records are the entire row presented to the sorter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape Layout TeamTapeHandoff TeamPrivateFragment

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- Exact terminal execution after a prior acceptance, including on wrong successor
bits, an excessive global tick, or malformed comparison messages. -/
theorem Context.halted_model (elapsed : Word w) (frame : X.frame = .accepted elapsed) :
    X.Model [] (some false)
      (Endpoint.haltValid X.last r elapsed X.limit (X.base .outgoing) = true ∧ X.sorted [])
      (X.cost 0 []) := by
  have ready : (X.base ∘ endpoint) ∘ Endpoint.startup = TeamLocalClock.Startup.input
      X.pub X.block X.limit X.cap ((Frame.accepted elapsed : Frame w r).bits ++ []) := by
    simpa only [frame, List.append_nil, Function.comp_assoc] using X.startup
  obtain ⟨t,ht,out,ep,_,preserve⟩ := Endpoint.halted_run P lib X.last P.base.entry X.fits X.pub
    X.block X.limit elapsed X.cap [] [] (X.base ∘ endpoint) ready X.payload
  have bufferEq : out ∘ Endpoint.Port.site ∘ probe ∘ TeamProbeEmit.Port.buffer =
      (X.base ∘ site) ∘ probe ∘ TeamProbeEmit.Port.buffer :=
    funext fun j => preserve (probe (.buffer j))
  apply X.finish [] (some false) _ 0 (by omega) ep
  have noEvents : X.slots [] = X.initial := List.append_nil _
  rw [bufferEq,noEvents]
  exact X.work.buffer

/-- The logical endpoint relation for this branch names the single empty event list
and the propagated time. The frame guard compares the same bits as the actual tape. -/
theorem Context.halt_pass_iff (elapsed : Word w) (frame : X.frame = .accepted elapsed)
    (macros : TeamOpcode.Macros w a) :
    (Endpoint.haltValid X.last r elapsed X.limit (X.base .outgoing) = true ∧ X.sorted []) ↔
      ∃ output, EndpointRow P X.pub macros X.block X.limit X.cap X.frame [] output ∧
        X.guard output = true ∧ X.sorted [] := by
  cases last : X.last <;> simp [Endpoint.haltValid,Context.guard,EndpointRow,frame,last,Frame.halted,
    and_assoc]


/-- On the actual bounded signed machine the only possible accepting leaf after a
prior halt is the empty choice word with positive sign. It occurs exactly when the
clock, successor frame, and local sorter all accept. -/
theorem Context.halted_leaf_iff (elapsed : Word w) (frame : X.frame = .accepted elapsed)
    (clock : ℕ) (fits : X.cost 0 [] ≤ clock) (bits : List Bool) (z : Bool) :
    (bits,z) ∈ TeamContraction.Replay.leaves (code P lib) negative clock start
      (StackCompiler.labeledInput input X.raw) ↔
      bits = [] ∧ z = false ∧ Endpoint.haltValid X.last r elapsed X.limit (X.base .outgoing) = true ∧
        X.sorted [] := by
  rw [TeamContraction.Replay.mem_leaves_iff]
  obtain ⟨t,ht,q,out,b,run,halt,valid,_,sign⟩ := X.halted_model elapsed frame
  constructor
  · rintro ⟨t',_,q',s',other,accept,sg⟩
    have withBits := TeamSiteWitness.append_choices run bits
    simp only [List.nil_append] at withBits
    have accept' : replay (code P lib) (q',[]) = .halt true := by simp [replay,accept]
    have halt' : replay (code P lib) (q,bits) = .halt b := by simp [replay,halt]
    obtain ⟨_,same,_⟩ := TeamContraction.Replay.terminal_unique other withBits accept' halt'
    obtain ⟨rfl,empty⟩ := Prod.mk.inj same
    have yes := StackOp.halt.inj (halt.symm.trans accept)
    exact ⟨empty.symm,sg.symm.trans (sign yes),(valid.mp yes).1⟩
  · rintro ⟨rfl,rfl,pass,sorted⟩
    have yes := valid.mpr ⟨⟨pass,sorted⟩,rfl⟩
    exact ⟨t,ht.trans_le fits,q,out,run,yes ▸ halt,sign yes⟩

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamContractionPhysical

/-! # From the actual row replay dictionary to the whole signed team

The real register wires are traversed in processor order. Their typed states fix the
timestamps used by each local emitted sorting row. All the validated rows together
recover a unique native execution on the original shared memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSiteConsistency TeamContraction.Wires TeamSite TeamSiteEvents TeamTapeHandoff TeamSiteTraversal
open scoped Classical

variable {R teams t d link inner n p regs pub a e w m g : ℕ} {Q Γ : Type}
variable (M : Setup teams w p regs pub a e) (G : Wiring R teams t d link inner n (Edge teams regs w e (w+1)))
    (lib : Fin a → Macro Q Γ m g) (pin : Fin d → Bool) (ext : Exterior R teams link → Bool) (team : Fin (R+1))

/-- The single-site dictionary on the true physical assignment. It is tested only for
a canonical predecessor already present on the incident wires, exactly as at startup. -/
def RowDictionary : Prop :=
  ∀ links j incoming, Reads (edgeEquiv links).1 M.first j incoming → ∀ (bits : List Bool) (neg : Bool),
    (bits,neg) ∈ physicalLeaves G Layout.input (Processor.code M.program lib) Processor.negative Processor.start
      36 pin ext links team j ↔
    ∃ es out, EndpointRow M.program M.pub M.lib M.block M.limit M.cap incoming es out ∧
      Writes (edgeEquiv links).1 j out ∧ sorted M.width M.sorter M.input links j incoming es ∧
      bits = chunkBits es ∧ chunkSign (some false) es = some neg

private theorem elapsed {blocks : Fin teams → List (TeamRAM.Event w)} {outs : Fin teams → Frame w regs}
    (row : ∀ j, EndpointRow M.program M.pub M.lib M.block M.limit M.cap (predecessor M.first outs j) (blocks j) (outs j))
    (j : Fin teams) : (predecessor M.first outs j).elapsed.val+1 = 1+blockOffset blocks j := by
  have rows := (endpointRows_iff_pointwise ..).mpr row
  have eq := rows.predecessor_elapsed j
  change (predecessor M.first outs j).elapsed.val = 0+blockOffset blocks j at eq
  omega

variable {M G lib pin ext team}

/-- Recover a complete checked history from any collection of actual local leaves on
one shared assignment. Replaying the exact finite branch bits makes this history unique. -/
theorem RowDictionary.history (localLaw : RowDictionary M G lib pin ext team)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (clock : max 1 (fuel-1) ≤ M.privateClock)
    (s : SiteWitness G M.program lib pin ext team) : ∃! z : M.Histories, Spells z.val s := by
  let R' (j : Fin teams) (f : Frame w regs) (es : List (TeamRAM.Event w)) (out : Frame w regs) :=
    EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
    sorted M.width M.sorter M.input s.1 j f es ∧ chunkBits es = (s.2 j).val.1 ∧
      chunkSign (some false) es = some (s.2 j).val.2
  have find (j : Fin teams) (f : Frame w regs) (input : Reads (edgeEquiv s.1).1 M.first j f) :
      ∃ es out, R' j f es out ∧ Writes (edgeEquiv s.1).1 j out := by
    obtain ⟨es,out,row,guard,sort,bs,sign⟩ :=
      (localLaw s.1 j f input (s.2 j).val.1 (s.2 j).val.2).mp (s.2 j).property
    exact ⟨es,out,⟨row,sort,bs.symm,sign⟩,guard⟩
  obtain ⟨bs,input,out,frames,rows,last⟩ := collect (edgeEquiv s.1).1 M.first R' find
  obtain rfl : input = predecessor M.first out := (frameChecks_iff.mp frames).2
  let z : RawHistory teams regs w e := ⟨bs,out,s.1⟩
  have checks : M.EndpointChecks z := by
    refine ⟨fun j => (rows j).1,last,frames,?_⟩
    intro j
    exact (sorted_iff_global M.width M.sorter M.input s.1 bs j (predecessor M.first out j)
      (elapsed M (fun j => (rows j).1) j)).mp (rows j).2.1
  let hist : M.Histories := ⟨z,(M.endpointChecks_iff_fuel z lib fuel hlib clock).mp checks⟩
  have spelled : Spells hist.val s := ⟨rfl,fun j => (rows j).2.2.1,fun j => (rows j).2.2.2⟩
  refine ⟨hist,spelled,?_⟩
  intro other hother
  exact histories_unique_fuel M lib fuel hlib clock other hist (hother.links.symm.trans spelled.links)
    (fun j => (hother.bits j).trans (spelled.bits j).symm)

/-- Conversely, each nonzero genuine checked history contributes its prescribed raw
links, sign and script to the actual leaf set on every real processor. -/
theorem RowDictionary.witness (localLaw : RowDictionary M G lib pin ext team)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (clock : max 1 (fuel-1) ≤ M.privateClock)
    (z : M.NonzeroHistories) : ∃ s : SiteWitness G M.program lib pin ext team, Spells z.val.val s := by
  apply (spells_exists_iff z.val.val z.property).mpr
  have checks := (M.endpointChecks_iff_fuel z.val.val lib fuel hlib clock).mpr z.val.property
  obtain ⟨rows,last,frames,owners⟩ := checks
  intro j
  let f := predecessor M.first z.val.val.frames j
  have both := frame_conditions (edgeEquiv z.val.val.links).1 M.first _ _ frames last j
  apply (localLaw _ j f both.1 ..).mpr
  refine ⟨_,_,rows j,both.2,(sorted_iff_global M.width M.sorter M.input _ _ j f (elapsed M rows j)).mpr (owners j),rfl,?_⟩
  have good := (rawWeight_ne_zero_iff z.val.val).mp z.property j
  cases eq : chunkSign (some false) (z.val.val.blocks j) with
  | none => simp [eq] at good
  | some b => rfl

/-- The actual local replay dictionary suffices for the global signed identification.
The native shared-memory execution, scheduler and link uniqueness all follow from
the physical endpoint, frame and sorter checks. -/
theorem RowDictionary.bijection (localLaw : RowDictionary M G lib pin ext team)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (clock : max 1 (fuel-1) ≤ M.privateClock) :
    SpellingBijection M G lib pin ext team :=
  ⟨localLaw.history fuel hlib clock,localLaw.witness fuel hlib clock⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteProcessorRowReadout

/-! # Reading exact signed witnesses from a physical team processor

The physical replay reads one finite string of branch choices. Extending that
string to a supply determines the same terminal on the native row and on the
physical processor. The underlying sorter verdict also identifies valid rows
whose accumulated sign is zero and whose physical coefficient is therefore zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape TeamPrivateFragment TeamTapeHandoff
open TeamSiteChoices TeamSiteEvents
open TeamContraction.Replay (leaves mem_leaves_iff)

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- A physically valid sorter halt at its exact consumed branch string. It retains
the sign, including zero, before the accepting bit is masked by that sign. -/
def Context.checkedRun (clock : ℕ) (bits : List Bool) (sg : Option Bool) : Prop :=
  ∃ t < clock, ∃ q bank, StackRuns (replay (code P lib)) t (start,bits)
    (StackCompiler.labeledInput Layout.input X.raw) (q,[]) bank ∧ Checked q sg

/-- The physical inputs certify a native event sequence with this exact spelling
and accumulated sign. Both the frame test and the memory tests are required. -/
def Context.certified (fuel : ℕ) (bits : List Bool) (sg : Option Bool) : Prop :=
  ∃ es out, EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out ∧
    X.guard out = true ∧ X.sorted es ∧ bits = chunkBits es ∧ chunkSign (some false) es = sg

/-- The unmasked sorter verdict fixes both the actual masked halt and the
reported negative bit for every physically checked terminal label. -/
theorem checked_halt {q : Label P Q m g} {sg : Option Bool} (h : Checked q sg) :
    code P lib q = .halt sg.isSome ∧ negative q = sg.getD false := by
  obtain ⟨z,rfl,row⟩ := h
  exact ⟨by simp [code,withWeight,Routine.standalone,Routine.close,row,StackOp.rename],rfl⟩

/-- The native and physical row have the same terminal and exact spelling on
any common extension of their finite choice strings. -/
private theorem compare {u : Supply} {bits bs : List Bool} {weight : Option Bool} {pass : Prop} {clock t : ℕ}
    (h : X.Model bs weight pass clock) (left : Prefix u bits) (right : Prefix u bs)
    {q bank b} (run : StackRuns (replay (code P lib)) t (start,bits)
      (StackCompiler.labeledInput Layout.input X.raw) (q,[]) bank) (halt : code P lib q = .halt b) :
    bits = bs ∧ (b = true ↔ pass ∧ weight.isSome = true) ∧
      (∀ z, Checked q z ↔ pass ∧ z = weight) ∧ (b = true → negative q = weight.getD false) := by
  obtain ⟨t',_,q',bank',b',model,terminal,accepted,checked,sign⟩ := h
  obtain ⟨spelling,_,rfl,_⟩ := TeamSiteWitness.prefix_unique u left right run model halt terminal
  obtain rfl := StackOp.halt.inj (halt.symm.trans terminal)
  exact ⟨spelling,accepted,checked,sign⟩

/-- Every choice supply follows either a genuinely rejected physical row or an exact
native event sequence whose checked frame and sort tests determine its contribution. -/
def Context.coverage (fuel : ℕ) (envelope : List (TeamRAM.Event w) → ℕ) : Prop :=
  ∀ u : Supply,
    (∃ bs sg T, Prefix u bs ∧ X.Model bs sg False T) ∨
    (∃ es out, Prefix u (chunkBits es) ∧
      EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out ∧
      X.Model (chunkBits es) (chunkSign (some false) es)
        (X.guard out = true ∧ X.sorted es) (envelope es))

private theorem some_getD (s : Option Bool) (alive : s.isSome = true) : s = some (s.getD false) := by
  cases s <;> first | rfl | contradiction

private theorem terminal_certified {fuel : ℕ} {envelope : List (TeamRAM.Event w) → ℕ}
    (covers : X.coverage fuel envelope) {bits : List Bool} {t q bank b}
    (run : StackRuns (replay (code P lib)) t (start,bits) (StackCompiler.labeledInput Layout.input X.raw) (q,[]) bank)
    (halt : code P lib q = .halt b) :
    (b = true → X.certified fuel bits (some (negative q))) ∧
      (∀ sg, Checked q sg → X.certified fuel bits sg) := by
  let u := extend bits
  have hpBits : Prefix u bits := prefix_extend _
  rcases covers u with ⟨bs,weight,T,hp,model⟩ | ⟨es,out,hp,cert,model⟩
  · obtain ⟨_,accept,check,_⟩ := compare X model hpBits hp run halt
    exact ⟨fun hb => ((accept.mp hb).1).elim,fun sg h => (((check sg).mp h).1).elim⟩
  · obtain ⟨eq,accept,check,sign⟩ := compare X model hpBits hp run halt
    constructor
    · intro hb
      obtain ⟨⟨guard,sorted⟩,alive⟩ := accept.mp hb
      refine ⟨es,out,cert,guard,sorted,eq,?_⟩
      rw [sign hb]
      exact some_getD _ alive
    · intro sg h
      obtain ⟨⟨guard,sorted⟩,hs⟩ := (check sg).mp h
      exact ⟨es,out,cert,guard,sorted,eq,hs.symm⟩

/-- Every native endpoint replays on the same input within its event-specific
cost. The finite branch string and native signed weight are preserved. -/
def Context.forwardModels (fuel : ℕ) (envelope : List (TeamRAM.Event w) → ℕ) : Prop :=
  ∀ es out, EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out →
    X.Model (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es) (envelope es)

/-- A uniform processor clock covers every proposed endpoint's measured cost. -/
def Context.coversClock (fuel T : ℕ) (envelope : List (TeamRAM.Event w) → ℕ) : Prop :=
  ∀ es out, EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out → envelope es ≤ T

/-- The unmasked terminal dictionary contains exactly the certified native rows,
including valid paths of zero weight. -/
theorem Context.checked_iff_of_models {fuel clock : ℕ} {envelope : List (TeamRAM.Event w) → ℕ}
    (forward : X.forwardModels fuel envelope) (covers : X.coverage fuel envelope)
    (time : X.coversClock fuel clock envelope) (bits : List Bool) (sg : Option Bool) :
    X.checkedRun clock bits sg ↔ X.certified fuel bits sg := by
  constructor
  · rintro ⟨t,_,q,b,run,hq⟩
    exact (terminal_certified X covers run (checked_halt hq).1).2 sg hq
  · rintro ⟨es,out,cert,frame,sort,rfl,rfl⟩
    obtain ⟨t,ht,q,b,_,run,_,_,check,_⟩ := forward es out cert
    exact ⟨t,ht.trans_le (time es out cert),q,b,run,(check _).mpr ⟨⟨frame,sort⟩,rfl⟩⟩

/-- An actual accepting leaf has the certified event spelling and its exact
positive or negative sign. The proof compares the terminal of the full physical
processor with the native row on an extension of that same choice string. -/
theorem Context.leaf_iff_of_models {fuel clock : ℕ} {envelope : List (TeamRAM.Event w) → ℕ}
    (forward : X.forwardModels fuel envelope) (covers : X.coverage fuel envelope)
    (time : X.coversClock fuel clock envelope) (bits : List Bool) (z : Bool) :
    (bits,z) ∈ leaves (code P lib) negative clock start (StackCompiler.labeledInput Layout.input X.raw) ↔
      X.certified fuel bits (some z) := by
  rw [mem_leaves_iff]
  constructor
  · rintro ⟨t,_,q,b,run,halt,sg⟩
    exact sg ▸ (terminal_certified X covers run halt).1 rfl
  · rintro ⟨es,out,cert,frame,sort,rfl,hs⟩
    obtain ⟨t,ht,q,b,ok,run,halt,valid,_,sign⟩ := forward es out cert
    have yes := valid.mpr ⟨⟨frame,sort⟩,hs ▸ rfl⟩
    exact ⟨t,ht.trans_le (time es out cert),q,b,run,yes ▸ halt,(sign yes).trans (by rw [hs]; rfl)⟩

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionSiteProcessor

/-! # Reaching the physical RAM block from the actual signed site input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RAMTape TeamSite TeamSite.Processor TeamTapeHandoff

variable {pc reg k routines m g R r w a : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- The clock allowance for parsing and building the initialization pairs from a raw site. -/
def entryBudget (w n e size : ℕ) : ℕ :=
  46*n+19+(3*(w+1)+9*Nat.clog 2 (n+1)+7*(2^e)+4) +
    (10*(w+1)+20*(2^e)+13+TeamTapeInputEmit.budget (w+1) size)

omit [Fintype Q] in
set_option maxRecDepth 3000 in
/-- The fixed processor starts on the tape carrying the supplied physical interpreter.
At its first RAM block instruction, both the endpoint and its assigned sorter see their
correct inputs, including the true initial record buffer and unmodified handoffs. -/
theorem sitePreludeWith (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg k routines)
    (lib : Fin routines → Macro Q Γ m g) (S : SiteData R r reg k w a) (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) (hw : 0 < w)
    (hH : 2^e ≤ n) (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    let data := F.row j
    let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
    let base := j.val*stride
    let raw := List.ofFn (G.word pin ext int u j)
    let incoming := ingress (S.start P u) int j
    2*(base+data.length) ≤ 2^(w+1) → 2*data.length ≤ 4*(2^e) →
    ∃ t bank, t ≤ preludeTime (entryBudget w n e data.length) reg k w (last j) ∧
      StackRuns (Processor.code P lib) t Processor.start (StackCompiler.labeledInput Layout.input raw)
        (beginBlock (last j)) bank ∧
      bank ∘ endpoint ∘ Endpoint.startup = TeamLocalClock.Startup.input
        (S.publicWords u) S.block S.limit S.burst incoming ∧
      Work.Ready (by omega : 2 ≤ w+1) (2^e) (TeamTapeInputEmit.records (w+1) base data)
        (bank ∘ Layout.site) ∧
      RouteReady n (Wires.edgeEquiv int).2 (Wires.primary j) (Wires.secondary j) bank ∧
      bank .outgoing = egress int j ∧ bank .payload = [] ∧ bank .tmp = [] := by
  intro G F data stride base raw incoming room cap
  obtain ⟨ticks,out,clock,init,ready,incident,addr,peek,bits,high,scratch,bucket⟩ :=
    entryReadyWith physical P S d link n e fit hw hH u j pin ext int ibase hbase starbase room cap
  let pad := List.replicate (n-(stride+Wires.innerWidth r reg w e (w+1))) false
  let rest := (F.exterior j).flatten ++ F.pins j ++ ownerStream int j ++ pad
  let metadataRest := metadataTail (S.publicWords u) S.block S.limit S.burst (S.start P u) j e n
    (S.advice u j) (S.free u j) ++ rest
  have width : (out (.inr .start)).length = w+1 := by rw [addr,length_wordBits]
  have pubData : out (.inl (.peek .input)) =
      TeamPublicWords.bytes (Layout.parameters (S.publicWords u) S.block S.limit S.burst) ++
        roleBytes (first j) (last j) incoming metadataRest := by
    rw [peek]
    simpa only [rest,metadataRest,incoming,List.append_assoc] using
      payload_roles (S.publicWords u) S.block S.limit S.burst (S.start P u) j e n
        (S.advice u j) (S.free u j) int rest
  have linkData := incident.trans (ownerStream_roles (S.start P u) int j)
  let outgoing := egress int j
  let marks := List.replicate (Layout.frameSize reg w) true
  let bank := Bank.loaded (r := reg) (d := m*g) out (S.publicWords u) S.block S.limit S.burst
    metadataRest (sortTail int j) marks incoming (if last j then [] else outgoing)
  have prefixRun := prelude_run P lib raw out init (S.publicWords u) S.block S.limit S.burst (first j) (last j)
    incoming outgoing metadataRest (sortTail int j) width pubData linkData
      (ingress_size ..) (egress_size int j)
  refine ⟨preludeTime ticks reg k w (last j),bank,?_,prefixRun,Bank.startup_view ..,?_,?_,?_,rfl,rfl⟩
  · change ticks ≤ entryBudget w n e data.length at clock
    unfold preludeTime
    omega
  · apply Bank.workReady
    exact ready
  · apply Bank.routeReady
    · unfold metadataRest metadataTail
      simp only [List.append_assoc]
      exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
    · exact width
    · rw [bucket,List.length_replicate]
    · exact bits
    · exact high
    · exact scratch
  · change (if last j then [] else outgoing) = egress int j
    cases h : last j with
    | false => rfl
    | true => exact (egress_at_last int j h).symm

set_option maxRecDepth 3000 in
/-- The actual fixed signed machine starts with its unmodified contraction tape alone.
At its first RAM block instruction, both the endpoint and its assigned sorter see their
correct inputs, including the true initial record buffer and unmodified handoffs. -/
theorem sitePrelude (d link n e : ℕ) (fit : Fits P lib r w a R link n e) (hw : 0 < w)
    (hH : 2^e ≤ n) (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) :
    let G := wiring P lib S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    let data := F.row j
    let stride := entryStride (Processor.machine P lib) (w+1) n (prefixCapacity r k reg w n+1+a) R link
    let base := j.val*stride
    let raw := List.ofFn (G.word pin ext int u j)
    let incoming := ingress (S.start P u) int j
    2*(base+data.length) ≤ 2^(w+1) → 2*data.length ≤ 4*(2^e) →
    ∃ t bank, t ≤ preludeTime (entryBudget w n e data.length) reg k w (last j) ∧
      StackRuns (Processor.code P lib) t Processor.start (StackCompiler.labeledInput Layout.input raw)
        (beginBlock (last j)) bank ∧
      bank ∘ endpoint ∘ Endpoint.startup = TeamLocalClock.Startup.input
        (S.publicWords u) S.block S.limit S.burst incoming ∧
      Work.Ready (by omega : 2 ≤ w+1) (2^e) (TeamTapeInputEmit.records (w+1) base data)
        (bank ∘ Layout.site) ∧
      RouteReady n (Wires.edgeEquiv int).2 (Wires.primary j) (Wires.secondary j) bank ∧
      bank .outgoing = egress int j ∧ bank .payload = [] ∧ bank .tmp = [] :=
  sitePreludeWith (Processor.machine P lib) P lib S d link n e fit hw hH u j pin ext int ibase hbase starbase

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyCellOperands

/-! # Connecting actual cell reports to native tally operands

The finite public directory stores addresses of reported little-endian fields. A passing
private call verifies their contents against the actual table observations. Its outer
reader constructs a weighted use record from a delivered coordinate and binary place,
and a count record per fixed gadget position.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyMaterialize

open CellSparse DiagonalTallyGather

/-- A unary occurrence names its parameter and binary place in the delivered local
record, and its one-bit use flag in the returned assignment bank. -/
def unaryOperand (paramAddr placeAddr refAddr bitAddr i j : ℕ) (b : Bool) : Operand :=
  ⟨0,paramAddr,i,refAddr,[(bitAddr,b)],placeAddr,j⟩

/-- The real branch flag contributes its binary place exactly on selection. -/
theorem unaryOperand_pair (paramAddr placeAddr refAddr bitAddr i j : ℕ) (b : Bool) :
    (unaryOperand paramAddr placeAddr refAddr bitAddr i j b).pair =
      (i,if b then 2^j else 0) := by
  cases b <;> simp [unaryOperand,Operand.pair,readDigits]

/-- Read one cell's count field, retaining every supplied bit address and reversing
only the public traversal order for the most-significant-first native accumulator. -/
def countOperand (h zeroAddr refAddr : ℕ) (D : Directory) (bank : ℕ → Bool)
    (g : Fin D.reportedCounts.length) : Operand :=
  ⟨h+g.val,zeroAddr,0,refAddr,((D.reportedCounts[g]).map (fun a => (a,bank a))).reverse,zeroAddr,0⟩

private theorem report_value (bank : ℕ → Bool) (bits : List ℕ) :
    VPVNP.TapeWord.value (bits.map bank) = CellSparse.word bank bits := by
  induction bits with
  | nil => rfl
  | cons a xs ih =>
    cases h : bank a <;> simp [CellSparse.word,VPVNP.TapeWord.value,ih,h]

/-- The native pair computed for a checked count field stores exactly the number of
observed occurrences of that gadget ID, independently of its scalar value. -/
theorem countOperand_pair (h zeroAddr refAddr : ℕ) (D : Directory) (bank : ℕ → Bool)
    (g : Fin D.reportedCounts.length) (obs : List (Bool × Option ℕ))
    (checked : countsValid bank D.reportedCounts obs) :
    (countOperand h zeroAddr refAddr D bank g).pair =
      (h+g.val,(obs.filterMap Prod.snd).count g.val) := by
  rw [Operand.pair,countOperand]
  simp only [Nat.add_zero,List.map_reverse,List.map_map,Function.comp_def,pow_zero,Nat.mul_one]
  rw [readDigits_reverse, report_value,← checked.2 g]

/-- When the mathematical private cell generator passes, its count operand reads
exactly the ID frequency, with the required observation list produced by that generator. -/
theorem countOperands_of_passing (h zeroAddr refAddr : ℕ) (D : Directory) (bank : ℕ → Bool)
    (passing : D.weight bank ≠ 0) : ∃ obs, D.observations bank = some obs ∧
      ∀ g, (countOperand h zeroAddr refAddr D bank g).pair =
        (h+g.val,(obs.filterMap Prod.snd).count g.val) := by
  classical
  unfold Directory.weight at passing
  cases ho : D.observations bank with
  | none => simp [ho] at passing
  | some obs =>
    have hv : (∀ r ∈ D.records, r.Valid D.boxes bank) ∧ countsValid bank D.reportedCounts obs := by
      by_contra hn
      simp [ho,hn] at passing
    exact ⟨obs,rfl,fun g => countOperand_pair h zeroAddr refAddr D bank g obs hv.2⟩

/-- A chosen cube table position is named by its runtime output word and contributes
one occurrence. The one-bit operand points to a literal true word. -/
def packetOperand (h idAddr zeroAddr refAddr trueAddr id : ℕ) : Operand :=
  ⟨h,idAddr,id,refAddr,[(trueAddr,true)],zeroAddr,0⟩

/-- Each selected table position has its own exact count coordinate. -/
theorem packetOperand_pair (h idAddr zeroAddr refAddr trueAddr id : ℕ) :
    (packetOperand h idAddr zeroAddr refAddr trueAddr id).pair = (h+id,1) := by
  simp [packetOperand,Operand.pair,readDigits]

end DiagonalTallyMaterialize

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyPacketLookup

/-! # Fixed native lookup of the selected cube gadget IDs

Each owned cube vertex has one descriptor giving the first and ending word of a vector
of bit addresses. The native gather reads the actual selector and vertex bits and the
actual incident arguments. Its resulting word is an index in the fixed cube ID table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacket

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM DiagonalTallyGather
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0209 (digitsAt_of_refsAt)

/-- Public two-word descriptor and the reached bit values for a selected packet vertex. -/
structure Request where
  /-- First address of the vector of bit references. -/
  start : ℕ
  /-- Actual addresses and bits in most-significant-first order. -/
  digits : List (ℕ × Bool)

/-- The complete raw argument code for one native lookup. -/
def Request.index (r : Request) : ℕ := readDigits 0 (r.digits.map Prod.snd)

/-- Load the bit address vector and initialize its accumulator. -/
def startLookup : Code := .block [.load 50 40, .binary .add 40 40 63, .load 52 40,
  .binary .add 40 40 63, .constant 55 0]

/-- Compute the physical table address and fetch its selected gadget ID. -/
def lookupWord : Code := .block [.binary .add 56 43 55,.load 55 56]

/-- Keep the read ID in the output bank for the subsequent sparse tally record. -/
def keepWord : Code := .block [.store 42 55,.binary .add 42 42 63]

/-- One selected table-position lookup for one vertex. -/
def body : Code := .block [startLookup,DiagonalTallyGather.gather,lookupWord,keepWord]

/-- Scan every public packet-vertex descriptor for this team. -/
def loop : Code := .whileLt 40 41 body

/-- Slots 45 through 47 give the descriptor base, vertex count and shared fixed table.
Slot 71 is a fresh bank for the selected ID words. -/
def setup : Code := .block [readFrame 40 60 61 45,readFrame 41 60 61 46,
  readFrame 43 60 61 47,readFrame 42 60 61 71,.binary .add 41 41 41,
  .binary .add 41 40 41,.constant 63 1]

/-- Entry before materializing the corresponding cube tally increments. -/
def packetLookup : Code := .seq setup loop

variable {w : ℕ}

/-- Values of the descriptor fields and the input addresses they reference. -/
def Request.resident (r : Request) (m : Memory w) (p : ℕ) : Prop :=
  (m p).val = r.start ∧ (m (p+1)).val = r.start+r.digits.length ∧
    DiagonalTallyMaterialize.digitRefsAt m r.start r.digits

/-- Loop registers for the input row interval, next output ID and shared fixed table. -/
def ready (s : Bank w) (p stop dst table : ℕ) : Prop :=
  (s 40).val = p ∧ (s 41).val = stop ∧ (s 42).val = dst ∧ (s 43).val = table ∧ (s 63).val = 1

/-- Each native row fetches a genuine value at the index computed from its reached
bits, at a cost of at most eight ticks per bit plus ten ticks for the row. -/
theorem body_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (r : Request) (p stop dst table : ℕ) (hs : ready s p stop dst table) (hr : r.resident m p)
    (hptr : p+2 < 2^w) (hout : dst+1 < 2^w) (haddr : table+r.index < 2^w) :
    ∃ es t, Runs pub mac body s m es t (Function.update m dst (m (table+r.index))) ∧
      traceCost es ≤ 10+8*r.digits.length ∧ ready t (p+2) stop (dst+1) table := by
  obtain ⟨h40,h41,h42,h43,h63⟩ := hs
  obtain ⟨head,stopDigits,hrefs⟩ := hr
  have ha : startLookup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [startLookup,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
      readings,h40,h63]; omega
  obtain ⟨a,t,ra,ca,ta⟩ := Code.runReadOnly startLookup pub mac m s ha
  have ht : ready t (p+2) stop dst table ∧ readings t 50 = r.start ∧
      readings t 52 = r.start+r.digits.length ∧ readings t 55 = 0 := by
    change (readings t 40 = _ ∧ readings t 41 = _ ∧ readings t 42 = _ ∧ readings t 43 = _ ∧
      readings t 63 = _) ∧ _
    rw [ta]
    simp [startLookup,Code.block,Code.evalNat,Function.update,addressOp,readings,
      h40,h41,h42,h43,h63,head,stopDigits]
  obtain ⟨b,u,rb,cb,_,u55,keep⟩ := gather_runs pub mac t m (r.digits.map Prod.snd)
    r.start 0 (r.start+r.digits.length) ht.2.1 ht.2.2.2 ht.2.2.1 ht.1.2.2.2.2 (by simp)
    (digitsAt_of_refsAt m _ _ hrefs) (show r.index < 2^w by omega)
  have hu : ready u (p+2) stop dst table := by
    simpa only [ready,keep 40 (by decide) (by decide) (by decide),
      keep 41 (by decide) (by decide) (by decide),keep 42 (by decide) (by decide) (by decide),
      keep 43 (by decide) (by decide) (by decide),keep 63 (by decide) (by decide) (by decide)] using ht.1
  obtain ⟨u40,u41,u42,u43,u63⟩ := hu
  change (u 55).val = r.index at u55
  have hlookup : lookupWord.safeReadOnly w (readings pub) (readings m) (readings u) := by
    simp [lookupWord,Code.block,Code.safeReadOnly,readings,addressOpFits,u43,u55,haddr]
  obtain ⟨c,y,rc,cc,tc⟩ := Code.runReadOnly lookupWord pub mac m u hlookup
  have hy : ready y (p+2) stop dst table ∧ readings y 55 = (m (table+r.index)).val := by
    change (readings y 40 = _ ∧ readings y 41 = _ ∧ readings y 42 = _ ∧ readings y 43 = _ ∧
      readings y 63 = _) ∧ _
    rw [tc]
    simp [lookupWord,Code.block,Code.evalNat,readings,addressOp,Function.update,u40,u41,u42,u43,u55,u63]
  obtain ⟨⟨y40,y41,y42,y43,y63⟩,y55⟩ := hy
  have ys : y 55 = m (table+r.index) := Fin.ext y55
  let e := effect false y m keepWord
  have rd := effect_runs pub mac false y m keepWord (by decide)
  change Runs pub mac keepWord y m e.trace e.bank e.mem at rd
  have me : e.mem = Function.update m dst (m (table+r.index)) := by
    change Function.update m (y 42).val (y 55) = _
    rw [y42,ys]
  rw [me] at rd
  have y42' : (y 42+y 63).val = dst+1 := by rw [Fin.val_add,y42,y63,Nat.mod_eq_of_lt hout]
  have endState : ready e.bank (p+2) stop (dst+1) table := by
    simp [ready,e,keepWord,Code.block,effect,Function.update,BinaryOp.eval,y40,y41,y42',y43,y63]
  refine ⟨_,_,ra.seq (rb.seq (rc.seq rd)),?_,endState⟩
  unfold traceCost
  simp only [VPVNP.RAMBuckets.cost_append]
  change traceCost a+(traceCost b+(traceCost c+traceCost e.trace)) ≤ _
  have c₁ : startLookup.slots = 5 := by decide
  have c₂ : lookupWord.slots = 2 := by decide
  have c₃ : traceCost e.trace = 2 := (DiagonalTallyRAM.ordinary_cost (by decide) rd).trans rfl
  simp only [List.length_map] at cb
  omega

end DiagonalTallyPacket

end BorderVNP
end Computability
end OAI

end
