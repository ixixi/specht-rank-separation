module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0270
public import OAI.Computability.BorderVNP.PlaneProof.S0084
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0224
public import OAI.Computability.BorderVNP.PlaneProof.S0102
public import OAI.Computability.BorderVNP.PlaneProof.S0248
public import OAI.Computability.BorderVNP.PlaneProof.S0156
public import OAI.Computability.BorderVNP.PlaneProof.S0148
public import OAI.Computability.BorderVNP.PlaneProof.S0199
public import OAI.Computability.BorderVNP.PlaneProof.S0241
public import OAI.Computability.BorderVNP.PlaneProof.S0271
public import OAI.Computability.BorderVNP.PlaneProof.S0240

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellPacketSupplementalBatch

/-! # The native supplemental record prepass over the team's owned task rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement.Batch

open VPVNP.BurstRAM

/-- Read the exclusive descriptor endpoint from the seven-word task table and the
four control scalars from the local owned-cell table. -/
def readRow : Code := .block [
  .constant 44 7,.binary .mul 45 44 43,.binary .add 45 41 45,.constant 44 1,.binary .add 45 45 44,
  .load 46 45,.constant 47 12,.binary .sub 2 46 47,
  .constant 47 4,.binary .mul 45 47 43,.binary .add 45 42 45,
  .load 3 45,.binary .add 45 45 44,.load 4 45,.binary .add 45 45 44,.load 5 45,
  .binary .add 45 45 44,.load 6 45]

/-- Read, patch, then advance to the next owned row. -/
def body : Code := .seq readRow (.seq Supplement.code (.binary .add 43 43 44))

/-- The loop executes precisely once per owned cell, including teams with zero cells. -/
def scan : Code := .seq (.constant 43 0) (.whileLt 43 40 body)

/-- Initialize the count and two pointers from the genuine current geometry frame.
Control word 11 is read indirectly through the directory pointer in slot 92. -/
def loadDirectory : Code := .block [readFrame 40 62 63 90,readFrame 41 62 63 89,
  readFrame 42 62 63 92,.constant 63 11,.binary .add 62 42 63,.load 42 62]

/-- Public evaluator entry for the sparse supplemental prepass. -/
def entry : Code := .seq loadDirectory scan

/-- Register invariant shared by all loop iterations. -/
def Ready (tasks controls count i : ℕ) (s : Reg → ℕ) : Prop :=
  s 40 = count ∧ s 41 = tasks ∧ s 42 = controls ∧ s 43 = i

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {tasks controls count i : ℕ}

set_option maxRecDepth 3000 in
private theorem readRow_run (s : Bank w) (m : Memory w) (c : Cell) (hi : i < count)
    (h : Ready tasks controls count i (readings s)) (stored : Stored c tasks controls i m)
    (room : Room c w) (taskFit : tasks+7*count ≤ 2^w) (controlFit : controls+4*count ≤ 2^w) :
    ∃ es t, Runs pub mac readRow s m es t m ∧ traceCost es ≤ 18 ∧ Input c.layout c.data t m ∧
      Ready tasks controls count i (readings t) ∧ readings t 44 = 1 := by
  obtain ⟨hc,ht,hp,hi'⟩ := h
  have tail := room.tail
  have positive : w ≠ 0 := by rintro rfl; simp at tail
  have safe : readRow.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [readRow,Code.block,Code.safeReadOnly,Code.evalNat,
      addressOpFits,addressOp,ht,hp,hi']
    have endWord := stored.tailEnd
    omega
  obtain ⟨es,t,run,cost,eq⟩ := readRow.runReadOnly pub mac m s safe
  refine ⟨_,_,run,cost,⟨?_,?_,?_,?_,?_,stored.base,stored.tailLen,stored.geomCount,
    stored.suppCount,stored.suppWords⟩,?_,?_⟩
  all_goals
    simp (config := {decide := true}) [Ready,eq,readRow,Code.block,Code.evalNat,addressOp,
      hc,ht,hp,hi',stored.source]
  · rw [stored.tailEnd]; omega
  · exact stored.counters
  · simpa [Nat.add_assoc] using stored.merged
  · simpa [Nat.add_assoc] using stored.report

private theorem body_run (s : Bank w) (m : Memory w) (c : Cell) (hi : i < count)
    (h : Ready tasks controls count i (readings s)) (stored : Stored c tasks controls i m)
    (room : Room c w) (taskFit : tasks+7*count ≤ 2^w) (controlFit : controls+4*count ≤ 2^w) :
    ∃ es t, Runs pub mac body s m es t (Supplement.image c.layout c.data m) ∧
      traceCost es ≤ 61 ∧ Ready tasks controls count (i+1) (readings t) := by
  obtain ⟨xs,t,r₁,b₁,input,stable,one⟩ := readRow_run (pub := pub) (mac := mac) s m c hi h stored room taskFit controlFit
  obtain ⟨ys,v,mv,r₂,b₂,out⟩ := Supplement.run (pub := pub) (mac := mac) c.layout c.data t m
    input room.tail room.counters room.base room.count
  have same : mv = Supplement.image c.layout c.data m := funext fun j => Fin.ext (congrFun out j)
  subst mv
  have kept (j : Reg) (ok : Supplement.code.keeps j = true) : readings v j = readings t j :=
    congrArg Fin.val (r₂.keepsReg ok)
  have before : Ready tasks controls count i (readings v) :=
    ⟨(kept 40 (by decide)).trans stable.1,(kept 41 (by decide)).trans stable.2.1,
      (kept 42 (by decide)).trans stable.2.2.1,(kept 43 (by decide)).trans stable.2.2.2⟩
  have unit := (kept 44 (by decide)).trans one
  let inc : Code := .binary .add 43 43 44
  have safe : inc.safeReadOnly w (readings pub) (readings (Supplement.image c.layout c.data m)) (readings v) := by
    change readings v 43 + readings v 44 < 2^w
    rw [before.2.2.2,unit]
    have fits : count < 2^w := h.1.symm.trans_lt (s 40).isLt
    omega
  obtain ⟨zs,z,r₃,b₃,final⟩ := inc.runReadOnly pub mac _ v safe
  refine ⟨_,z,r₁.seq (r₂.seq r₃),?_,?_⟩
  · have last : traceCost zs ≤ 1 := b₃
    rw [show traceCost (xs++(ys++zs)) = traceCost xs+traceCost (ys++zs) from VPVNP.RAMBuckets.cost_append ..,
      show traceCost (ys++zs) = traceCost ys+traceCost zs from VPVNP.RAMBuckets.cost_append ..]
    omega
  · obtain ⟨hc,ht,hp,idx⟩ := before
    simp (config := {decide := true}) [Ready,final,inc,Code.evalNat,addressOp,hc,ht,hp,idx,unit]

/-- The native scan computes the chronological memory fold from the initially supplied
rows and numeric address separation. It uses at most 62 ticks per owned cell and two
additional ticks for initialization and the final guard. -/
theorem scan_run (s : Bank w) (m : Memory w) (cells : ℕ → Cell)
    (len : readings s 40 = count) (base : readings s 41 = tasks) (ctrl : readings s 42 = controls)
    (taskFit : tasks+7*count ≤ 2^w) (controlFit : controls+4*count ≤ 2^w)
    (init : ∀ i < count, Stored (cells i) tasks controls i m ∧ Room (cells i) w)
    (apart : ∀ j < count, ∀ k < j, ∀ addr ∈ (cells j).sources tasks controls j, (cells k).Outside addr) :
    ∃ es t, Runs pub mac scan s m es t (written m cells count) ∧ traceCost es ≤ 2+62*count ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧ Ready tasks controls count count (readings t) := by
  let P (i : ℕ) (z : NatState) := Ready tasks controls count i z.reg ∧ z.mem = readings (written m cells i)
  have step (i : ℕ) (hi : i < count) (u : Bank w) (mu : Memory w) (p : P i (.ofWords u mu)) :
      BoundedRun pub mac body u mu 61 (P (i+1)) := by
    have live : mu = written m cells i := funext fun j => Fin.ext (congrFun p.2 j)
    subst mu
    obtain ⟨source,room⟩ := init i hi
    obtain ⟨xs,t,run,cost,ready⟩ := body_run (pub := pub) (mac := mac) u _ (cells i) hi p.1
      (stored_prefix m cells source (apart i hi)) room taskFit controlFit
    exact ⟨_,t,_,run,cost,ready,rfl⟩
  obtain ⟨xs,u,setup,b₁,regs⟩ := (Code.constant 43 0).runReadOnly pub mac m s (Nat.two_pow_pos _)
  have zero : P 0 (.ofWords u m) := by
    refine ⟨?_,rfl⟩
    change Ready tasks controls count 0 (readings u)
    simp (config := {decide := true}) [Ready,regs,Code.evalNat,len,base,ctrl]
  obtain ⟨ys,t,mt,loop,b₂,done⟩ := run_counted_loop pub mac 43 40 body count 61 P
    (fun _ _ h => ⟨h.1.2.2.2,h.1.1⟩) step 0 (Nat.zero_le _) u m zero
  have exactMem : mt = written m cells count := funext fun j => Fin.ext (congrFun done.2 j)
  subst mt
  have full := setup.seq loop
  refine ⟨_,t,full,?_,full.unsigned_events (by decide),done.1⟩
  rw [show traceCost (xs++ys) = traceCost xs+traceCost ys from VPVNP.RAMBuckets.cost_append ..]
  change traceCost xs ≤ 1 at b₁
  omega

/-- The outer frame and its indirect four-word table pointer are fetched by unsigned
native instructions before the owned-cell scan begins. -/
theorem entry_run (s : Bank w) (m : Memory w) (cells : ℕ → Cell)
    (frame : (pub 0).val+92 < 2^w) (pointer : readings m ((pub 0).val+92)+11 < 2^w)
    (len : readings m ((pub 0).val+90) = count) (base : readings m ((pub 0).val+89) = tasks)
    (ctrl : readings m (readings m ((pub 0).val+92)+11) = controls)
    (taskFit : tasks+7*count ≤ 2^w) (controlFit : controls+4*count ≤ 2^w)
    (init : ∀ i < count, Stored (cells i) tasks controls i m ∧ Room (cells i) w)
    (apart : ∀ j < count, ∀ k < j, ∀ addr ∈ (cells j).sources tasks controls j, (cells k).Outside addr) :
    ∃ es t, Runs pub mac entry s m es t (written m cells count) ∧ traceCost es ≤ 17+62*count ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧ Ready tasks controls count count (readings t) := by
  have safe : loadDirectory.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [loadDirectory,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
      addressOpFits,addressOp,readings]
    change (m ((pub 0).val+92)).val+11 < 2^w at pointer
    omega
  obtain ⟨xs,u,first,b₁,eq⟩ := loadDirectory.runReadOnly pub mac m s safe
  have loaded : readings u 40 = count ∧ readings u 41 = tasks ∧ readings u 42 = controls := by
    simp (config := {decide := true}) [eq,loadDirectory,readFrame,Code.block,Code.evalNat,addressOp,
      show readings pub 0 = (pub 0).val from rfl,len,base,ctrl]
  obtain ⟨ys,t,rest,b₂,_,done⟩ := scan_run (pub := pub) (mac := mac) u m cells
    loaded.1 loaded.2.1 loaded.2.2 taskFit controlFit init apart
  have full := first.seq rest
  refine ⟨_,t,full,?_,full.unsigned_events (by decide),done⟩
  rw [show traceCost (xs++ys) = traceCost xs+traceCost ys from VPVNP.RAMBuckets.cost_append ..]
  change traceCost xs ≤ 15 at b₁
  omega

end RoutingISA.CellPacket.Supplement.Batch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionJointHeaderBoot

/-! # Copying the canonical common header after the complete physical packet startup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP BurstRAM Routing RoutingISA RoutingISA.Pins ProcessorSlots

/-- The installed packet and complete common header at the branch instruction. -/
structure BootHeaderState {w d : ℕ} {L : Pins.Layout} (F : ProcessorFields L) (f : BroadcastFrame)
    (A : AdviceLayout) (p : ReferencePacket w d) (pub : Arg → Word w) (bits : List Bool)
    (s : Bank w) (mem : Memory w) : Prop where
  /-- All words of the original signed processor inputs survive the copy. -/
  input : F.ContainsInput mem
  /-- The ordinary boot frame retains its scalar operands. -/
  frame : PacketFrame L f A p.entry.length w (readings pub) (readings mem)
  /-- All 31 ordinary frame values, including caller-supplied cable, slot and cell fields. -/
  core (i : Fin 31) : mem ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))
  /-- The packed decoder's 81 extended frame values survive. -/
  extension (i : Fin 81) : mem ((pub 0).val+31+i.val) = p.extension i
  /-- The residue entry certificate remains at its packed source. -/
  entry : DiagonalTallyBits.WordsAt mem A.dst (p.entry.map wordBits)
  /-- Every true reference bit is still available in the advised array. -/
  reference (i : Fin d) : mem (L.starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat
  /-- One physical word per bit of the actual canonical common header. -/
  header : FlatAt mem f.dst bits
  /-- Physical geometry and reference partner are available to the branch selector. -/
  registers : f.Stable (readings s)

/-- The actual executed instruction prefix before selecting either signed branch. -/
def bootHeader : Code := .seq Evaluator.unitStartup readBroadcast

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : UniversalMachine.Program)
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

set_option maxRecDepth 3500 in
/-- Execute the packet startup on an arbitrary physical wire assignment carrying the common header. -/
theorem packet_header_runCommonWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (pin : Fin d → Bool)
    (L : WireLayout (R+1) r link) (bits : List Bool) (length : bits.length = L.header)
    (wire : Exterior R r link → Bool) (common : ∀ b, (L.exteriorEquiv wire).broadcast b = headerBits bits length)
    (ibase hbase starbase dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let ext := wire
    let loc := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u L.header dst
    let p := pack u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    PacketFrame loc f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    (pub 0).val+112 ≤ dst → (A.dst+p.bits.length ≤ dst ∨ dst+L.header ≤ A.dst) →
    ∃ es t mt, Runs pub mac bootHeader s initial es t mt ∧
      traceCost es ≤ jointBudget A.count w + f.readTicks ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧ BootHeaderState F f A p pub bits t mt := by
  intro G ext loc F f p initial scalar room advice extended off cap star frameBefore apart
  have hw : 0 < w := by
    by_contra! hz
    have h := extended.frameBound
    simp [show w = 0 by omega] at h
  obtain ⟨bs,b,mb,boot,bc,_,input,frame,extension,entry,ref,core⟩ :=
    jointPacket_run_coreWith physical P S pack link n e fit u pin ext ibase hbase starbase pub mac s f A
      scalar room advice extended off cap star
  obtain ⟨cs,z,mz,copy,cc,stable,stored,values⟩ :=
    native_copy L G u pin ext bits length common
      ibase hbase starbase dst pub mac b mb hw input frame.broadcast room
  change readings mz = f.copied (readings mb) L.header at stored
  have kept (addr : ℕ) (away : addr < dst ∨ dst+L.header ≤ addr) : mz addr = mb addr := by
    apply Fin.ext
    have value := congrFun stored addr
    change readings mz addr = (if dst ≤ addr ∧ addr-dst < L.header then _ else readings mb addr) at value
    change readings mz addr = readings mb addr
    simpa only [ite_eq_right (show ¬ (dst ≤ addr ∧ addr-dst < L.header) by omega)] using value
  have packetWord (addr : ℕ) (lo : A.dst ≤ addr) (hi : addr < A.dst+p.bits.length) :
      mz addr = mb addr := kept addr (by omega)
  have inputRoom : F.header.length ≤ (pub 0).val := by
    rw [F.header_length, scalar.input_extent]
    exact room.input
  have run : Runs pub mac bootHeader s initial (bs++cs) z mz := boot.seq copy
  refine ⟨_,_,_,run,(RAMBuckets.cost_append ..).trans_le (Nat.add_le_add bc cc),
    run.unsigned_events (by decide),?_,?_,?_,?_,?_,?_,flatAt_of_values hw mz dst bits values,stable⟩
  · intro j hj
    exact (kept j (.inl (by omega))).trans (input j hj)
  · apply frame.congr
    intro i hi
    exact congrArg Fin.val (kept ((pub 0).val+i) (.inl (by omega)))
  · intro i
    exact (kept ((pub 0).val+i.val) (.inl (by have := i.isLt; omega))).trans (core i)
  · intro i
    exact (kept ((pub 0).val+31+i.val) (.inl (by omega))).trans (extension i)
  · apply DiagonalTallyBits.words_congr mb mz A.dst w _ entry
    · intro v hv
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
      exact length_wordBits x
    · intro addr lo hi
      have bound : p.entry.length*w ≤ p.bits.length := by
        rw [p.bits_length,ReferencePacket.offset,Nat.mul_comm w (p.entry.length+81),Nat.add_mul]
        omega
      rw [List.length_map] at hi
      exact packetWord addr lo (hi.trans_le (Nat.add_le_add_left bound _))
  · intro i
    change mz (starbase+i.val) = _
    rw [packetWord _ (by omega) (by rw [p.bits_length]; omega)]
    exact ref i

/-- The signed site starts from the genuine time-zero RAM of the canonical exterior
assignment, boots the scalar frame, gathers the advised packet, installs its extended
frame and reads the full broadcast from the real partner blocks. -/
theorem packet_header_runWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (pin : Fin d → Bool)
    (L : WireLayout (R+1) r link) (bits : List Bool) (length : bits.length = L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) (ibase hbase starbase dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let ext := exterior L bits length payload
    let loc := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u L.header dst
    let p := pack u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    PacketFrame loc f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    (pub 0).val+112 ≤ dst → (A.dst+p.bits.length ≤ dst ∨ dst+L.header ≤ A.dst) →
    ∃ es t mt, Runs pub mac bootHeader s initial es t mt ∧
      traceCost es ≤ jointBudget A.count w + f.readTicks ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧ BootHeaderState F f A p pub bits t mt := by
  exact packet_header_runCommonWith physical P S pack link n e fit u pin L bits length
    (exterior L bits length payload) (exterior_header L bits length payload)
    ibase hbase starbase dst pub mac s A

/-- The ordinary signed processor instance of the physical packet header result. -/
theorem packet_header_run (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : Fits P lib r w a R link n e) (u : Fin (R+1)) (pin : Fin d → Bool)
    (L : WireLayout (R+1) r link) (bits : List Bool) (length : bits.length = L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) (ibase hbase starbase dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout) :
    let G := wiring P lib (S.withPacket pack) d link n e fit
    let ext := exterior L bits length payload
    let loc := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u L.header dst
    let p := pack u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    PacketFrame loc f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffset P lib r w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    (pub 0).val+112 ≤ dst → (A.dst+p.bits.length ≤ dst ∨ dst+L.header ≤ A.dst) →
    ∃ es t mt, Runs pub mac bootHeader s initial es t mt ∧
      traceCost es ≤ jointBudget A.count w + f.readTicks ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧ BootHeaderState F f A p pub bits t mt :=
  packet_header_runWith (TeamSite.Processor.machine P lib) P S pack link n e fit u pin L bits length payload
    ibase hbase starbase dst pub mac s A

set_option maxRecDepth 3500 in
/-- The whole header startup on the site's actual 32-word bank. Every team's literal
contains the encoded frame base, physical header layout and exact packet charge. The
reference address follows the 81 decoded frame words by construction. -/
theorem allocated_packet_header_runWith (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
    (S : SiteData R r reg 32 w a)
    (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg 32 r w a R link n e) (u : Fin (R+1)) (pin : Fin d → Bool)
    (L : WireLayout (R+1) r link) (bits : List Bool) (length : bits.length = L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool)
    (ibase hbase frameBase dense dst : Fin (R+1) → ℕ) (mac : TeamOpcode.Macros w 8) (s : Bank w) :
    let G₀ := wiringWith physical P S d link n e fit
    let A := fun v => (⟨adviceOffsetWith physical r 32 reg w n,(pack v).bits.length,dense v⟩ : AdviceLayout)
    let star := fun v => dense v + (pack v).offset
    let B := fun v => operandsAtSite G₀ v (ibase v) (hbase v) (star v) (frameBase v) L.header (dst v) (A v) (pack v)
    let T := S.withOperands B
    let G := wiringWith physical P (T.withPacket pack) d link n e fit
    let F := G.processorFields u pin (exterior L bits length payload) (ibase u) (hbase u) (star u)
    let f := G.transferFrame u L.header (dst u)
    let pub := T.publicWords u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    (B u).Fits w → f.Fits w (frameBase u) → (A u).Fits f w (frameBase u) →
    ExtendedFrame.Fits w (frameBase u) (dense u) (pack u).entry.length →
    frameBase u+112 ≤ dst u → (dense u+(pack u).bits.length ≤ dst u ∨ dst u+L.header ≤ dense u) →
    ∃ es t mt, Runs pub mac bootHeader s initial es t mt ∧
      traceCost es ≤ jointBudget (pack u).bits.length w + f.readTicks ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      BootHeaderState F f (A u) (pack u) pub bits t mt := by
  intro G₀ A star B T G F f pub initial bound room advice extended above apart
  have base : (pub 0).val = frameBase u := (B u).frameBase_word (S.publicWords u) bound
  have scalar := (B u).packetFrame (S.publicWords u) bound
  apply packet_header_runWith physical P T pack link n e fit u pin L bits length payload (ibase u) (hbase u) (star u)
    (dst u) pub mac s (A u) scalar
  · exact base.symm ▸ room
  · exact base.symm ▸ advice
  · exact base.symm ▸ extended
  · rfl
  · exact le_rfl
  · rfl
  · exact base.symm ▸ above
  · exact apart

/-- The ordinary signed processor instance of the physical packet header result. -/
theorem allocated_packet_header_run (P : TeamOpcode.Program pc reg 32 routines)
    (lib : Fin routines → TeamSite.Macro Q Γ m g) (S : SiteData R r reg 32 w a)
    (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : Fits P lib r w a R link n e) (u : Fin (R+1)) (pin : Fin d → Bool)
    (L : WireLayout (R+1) r link) (bits : List Bool) (length : bits.length = L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool)
    (ibase hbase frameBase dense dst : Fin (R+1) → ℕ) (mac : TeamOpcode.Macros w 8) (s : Bank w) :
    let G₀ := wiring P lib S d link n e fit
    let A := fun v => (⟨adviceOffset P lib r w n,(pack v).bits.length,dense v⟩ : AdviceLayout)
    let star := fun v => dense v + (pack v).offset
    let B := fun v => operandsAtSite G₀ v (ibase v) (hbase v) (star v) (frameBase v) L.header (dst v) (A v) (pack v)
    let T := S.withOperands B
    let G := wiring P lib (T.withPacket pack) d link n e fit
    let F := G.processorFields u pin (exterior L bits length payload) (ibase u) (hbase u) (star u)
    let f := G.transferFrame u L.header (dst u)
    let pub := T.publicWords u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    (B u).Fits w → f.Fits w (frameBase u) → (A u).Fits f w (frameBase u) →
    ExtendedFrame.Fits w (frameBase u) (dense u) (pack u).entry.length →
    frameBase u+112 ≤ dst u → (dense u+(pack u).bits.length ≤ dst u ∨ dst u+L.header ≤ dense u) →
    ∃ es t mt, Runs pub mac bootHeader s initial es t mt ∧
      traceCost es ≤ jointBudget (pack u).bits.length w + f.readTicks ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      BootHeaderState F f (A u) (pack u) pub bits t mt :=
  allocated_packet_header_runWith (TeamSite.Processor.machine P lib) P S pack link n e fit u pin L bits length payload
    ibase hbase frameBase dense dst mac s

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativePacketColumn

/-! # The assembled, clocked processor tables give the complete unit column

A local unit contribution is selected by the true bit at the reference address of
the original processor input. The complete machine in each term uses the very same
table, public parameters, register state and private routines as its physical literal.
The product and sum share a single exterior assignment for every pair of endpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open TeamScales Filter Diagonal.Layout
open scoped BigOperators Classical

/-- Public scratch intervals and the number of saved broadcast bits. -/
structure UnitAddresses where
  /-- Common prefix length. -/
  header : ℕ
  /-- Destination of the common broadcast. -/
  dst : ℕ
  /-- Substituted-column base. -/
  ibase : ℕ
  /-- Live-column base. -/
  hbase : ℕ
  /-- Reference-column base in the gathered advice. -/
  starbase : ℕ
  /-- Processor-literal gather parameters. -/
  advice : AdviceLayout

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- The advertised operands and disjoint, word-sized physical ranges at a single
team. These conditions do not depend on the exterior assignment or the chosen live pin. -/
structure UnitAddresses.Fitted (a : UnitAddresses) (G : Wiring R r t d link inner n Edge) (u : Fin (R+1))
    (p : ReferencePacket w d) (pub : Arg → Word w) (offset : ℕ) : Prop where
  /-- Broadcast, pin and packet fields in the pinned public arguments. -/
  operands : PacketFrame (G.pinLayout u a.ibase a.hbase a.starbase) (G.transferFrame u a.header a.dst)
    a.advice p.entry.length w (fun _ => 0) (operand pub)
  /-- Physical inputs precede the broadcast frame. -/
  physical : (G.transferFrame u a.header a.dst).Fits w (pub 0).val
  /-- The designated literal position and advice output fit the physical allocation. -/
  gather : a.advice.Fits (G.transferFrame u a.header a.dst) w (pub 0).val
  /-- The 81-word suffix can be decoded into the extended frame. -/
  extended : ExtendedFrame.Fits w (pub 0).val a.advice.dst p.entry.length
  /-- The gather reads the actual prescribed advice position in each literal. -/
  literalOffset : a.advice.offset = offset
  /-- The full encoded packet fits the literal advice-bit gather. -/
  packet : p.bits.length ≤ a.advice.count
  /-- H* begins immediately after the packed words. -/
  reference : a.starbase = a.advice.dst+p.offset
  /-- Broadcast scratch and the reference slice are disjoint. -/
  apart : a.starbase+d ≤ a.dst ∨ a.dst+a.header ≤ a.starbase

/-- The live secondary positions, literal divisions and reference reads all fit
at the real word width. The ordinary packet and gather allocation implies these bounds. -/
theorem UnitAddresses.Fitted.pinRoom {a : UnitAddresses} {G : Wiring R r t d link inner n Edge}
    {u : Fin (R+1)} {p : ReferencePacket w d} {pub : Arg → Word w} {off : ℕ}
    (h : a.Fitted G u p pub off) :
    let L := G.pinLayout u a.ibase a.hbase a.starbase
    L.stride < 2^w ∧ L.count < 2^w ∧ L.width ≤ L.count ∧ IdentityFits L w := by
  intro L
  let f := G.transferFrame u a.header a.dst
  have physical : f.Fits w (pub 0).val := h.physical
  have stride : L.stride = f.stride := by
    simp [L,f,Wiring.pinLayout,Wiring.transferFrame,Layout.stride,Layout.offset,BroadcastFrame.stride]
    omega
  have procs : 0 < L.processors := physical.procs
  have total : L.processors*L.stride ≤ (pub 0).val := stride ▸ physical.input
  have hs := ((Nat.le_mul_of_pos_left L.stride procs).trans total).trans_lt (pub 0).isLt
  have lit : 0 < L.literal := (Nat.zero_le _).trans_lt h.gather.literal
  have hc : L.count ≤ L.processors*L.stride :=
    Nat.mul_le_mul_left _ (show L.literal ≤ L.stride by simp [Layout.stride])
  have hd : L.width ≤ L.count := (p.dimensions_le h.packet).2.trans
    (h.gather.count.trans (Nat.le_mul_of_pos_right _ lit))
  have hp := h.packet
  rw [ReferencePacket.bits_length] at hp
  have endStar : a.starbase+d ≤ 2^w := by
    have out := h.gather.dest
    rw [h.reference,Nat.add_assoc]
    exact (Nat.add_le_add_left hp a.advice.dst).trans out
  exact ⟨hs,(hc.trans total).trans_lt (pub 0).isLt,hd,lit,fun i hi =>
    ((livePinAddress_lt L (hi.trans_le hd)).trans_le total).trans (pub 0).isLt,
    fun i hi => (Nat.add_lt_add_left hi a.starbase).trans_le endStar⟩

/-- A successful logical unit assignment gives the zero tag at the reference address
in the original, unbooted physical processor memory. -/
theorem UnitAddresses.tag_zero_of_local {a : UnitAddresses} (G : Wiring R r t d link inner n Edge)
    (u : Fin (R+1)) (pin advised : Fin d → Bool) (ext : Exterior R r link → Bool)
    {base : ℕ} (fit : (G.transferFrame u a.header a.dst).Fits w base) (ok : LocalUnit u pin advised ext) :
    let f := G.transferFrame u a.header a.dst
    let F := G.processorFields u pin ext a.ibase a.hbase a.starbase
    readings (processorMemory F w) (f.addr f.partner 0) = 0 := by
  intro f F
  have hw : 0 < w := by by_contra! hz; obtain rfl := Nat.eq_zero_of_le_zero hz; have := fit.frame; have := fit.out; simp at *; omega
  have partner := f.partner_spec fit.three
  let v : Fin (R+1) := ⟨f.partner,partner.2⟩
  have ne : u ≠ v := fun he => partner.1 (congrArg Fin.val he.symm)
  let pos : Fin (r*link) := ⟨0,Nat.mul_pos fit.procs fit.width⟩
  have read := G.read_exterior_val hw u v ne pin ext a.ibase a.hbase a.starbase
    (processorMemory F w) (F.containsInput_initial w) pos
  exact read.trans (by rw [ok.1 v ne _ _]; rfl)

variable {m g a : ℕ} {Q Γ : Type} [Fintype Q]

/-- The unit-tag part of one local native value. The tag is read from the genuine
exterior input of the machine before startup. -/
noncomputable def wiredUnitValueWith (physical : UniversalMachine.Program) (eval : Code) (mac : TeamOpcode.Macros w 8)
    (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (link n e : ℕ) (fit : fitsWith physical 64 32 r w a R link n e)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1)) (args : UnitAddresses) : ℤ :=
  let G := wiringWith physical (withStartup eval).program (S.withPacket pack) d link n e fit
  let f := G.transferFrame u args.header args.dst
  let F := G.processorFields u pin ext args.ibase args.hbase args.starbase
  if readings (processorMemory F w) (f.addr f.partner 0) = 0 then
    nativeValue (processorMachine (withStartup eval) (S.publicWords u) mac
      (S.registers u) F) S.limit.val S.burst.val (n^25)
  else 0

/-- Unit-tag value specialized to the ordinary signed processor. -/
noncomputable def wiredUnitValue (eval : Code) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
    (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (link n e : ℕ) (fit : Fits (withStartup eval).program lib r w a R link n e)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1)) (args : UnitAddresses) (fuel : ℕ) : ℤ :=
  wiredUnitValueWith (TeamSite.Processor.machine (withStartup eval).program lib) eval (TeamSiteEvents.macros lib fuel)
    S pack link n e fit pin ext u args

/-- For every sufficiently large processor length, summing the full initialized native
tables on the unit branch over the one shared exterior assignment gives the basis column
at the advised H* of team zero. Both program and macro library are the ones encoded in
the processor literals; the clock and burst parameters are read from those same literals. -/
theorem eventually_wired_unit_columnWith {ξ η : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hη : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (physical : UniversalMachine.Program) (R r w a d e : ℕ) (eval : Code) (mac : TeamOpcode.Macros w 8)
      (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
      (fit : fitsWith physical 64 32 r w a R (TeamScales.link ξ (R+1) n) n e)
      (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool), eval.withoutAccept = true →
      R+1 ≤ width n η → ticks ξ r n ≤ S.limit.val →
      (let G := wiringWith physical (withStartup eval).program (S.withPacket pack) d (TeamScales.link ξ (R+1) n) n e fit
       ∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
      (∑ ext : Exterior R r (TeamScales.link ξ (R+1) n) → Bool, ∏ u : Fin (R+1),
        wiredUnitValueWith physical eval mac S pack _ n e fit pin ext u (args u)) =
        if pin = (pack 0).reference then 1 else 0 := by
  filter_upwards [eventually_packetUnitBudget_le_ticks hξ hξ' hη] with n budget
  intro physical R r w a d e eval mac S pack fit args pin hc hteams hlimit ready
  let P := (withStartup eval).program
  let l := TeamScales.link ξ (R+1) n
  let G := wiringWith physical P (S.withPacket pack) d l n e fit
  have localValue (ext : Exterior R r l → Bool) (u : Fin (R+1)) :
      wiredUnitValueWith physical eval mac S pack l n e fit pin ext u (args u) =
        if LocalUnit u pin (pack 0).reference ext then 1 else 0 := by
    let a := args u
    let p := pack u
    let f := G.transferFrame u a.header a.dst
    let L := G.pinLayout u a.ibase a.hbase a.starbase
    let F := G.processorFields u pin ext a.ibase a.hbase a.starbase
    have h : a.Fitted G u p (S.publicWords u) (adviceOffsetWith physical r 32 64 w n) := ready u
    have same : LocalUnit u pin p.reference ext ↔ LocalUnit u pin (pack 0).reference ext := by
      by_cases hu : u = 0
      · subst u; rfl
      · simp [LocalUnit,hu]
    by_cases zero : readings (processorMemory F w) (f.addr f.partner 0) = 0
    · unfold wiredUnitValueWith
      rw [ite_eq_left zero,←propext same]
      have team : (f.teams:ℝ) ≤ (n:ℝ)^η :=
        (Nat.cast_le.mpr hteams).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      have time := budget w d ((S.publicWords u) 0).val p a.advice f L h.physical rfl team h.packet h.gather.count rfl
      obtain ⟨hs,hn,hd,ids⟩ := h.pinRoom
      exact jointPacket_unit_valueWith physical P S pack l n e fit u pin ext a.header a.dst a.ibase a.hbase a.starbase
        (S.publicWords u) mac (S.registers u) a.advice eval hc
        S.limit.val S.burst.val (n^25) h.operands h.physical h.gather h.extended h.literalOffset
        h.packet h.reference zero hs hn hd h.apart (fun _ => ids) (time.trans hlimit)
    · have fail : ¬ LocalUnit u pin (pack 0).reference ext := fun ok =>
        zero (UnitAddresses.tag_zero_of_local G u pin _ ext h.physical (same.mpr ok))
      unfold wiredUnitValueWith
      rw [ite_eq_right zero,ite_eq_right fail]
  refine Eq.trans ?_ (unit_column (R := R) (r := r) (link := l) pin (pack 0).reference)
  apply Finset.sum_congr rfl
  intro ext _
  exact Finset.prod_congr rfl (fun u _ => localValue ext u)

/-- Complete unit column for the ordinary signed processor literal. -/
theorem eventually_wired_unit_column {ξ η : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hη : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d e : ℕ) (eval : Code) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
      (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
      (fit : Fits (withStartup eval).program lib r w a R (TeamScales.link ξ (R+1) n) n e)
      (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool) (fuel : ℕ), eval.withoutAccept = true →
      R+1 ≤ width n η → ticks ξ r n ≤ S.limit.val →
      (let G := wiring (withStartup eval).program lib (S.withPacket pack) d (TeamScales.link ξ (R+1) n) n e fit
       ∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffset (withStartup eval).program lib r w n)) →
      (∑ ext : Exterior R r (TeamScales.link ξ (R+1) n) → Bool, ∏ u : Fin (R+1),
        wiredUnitValue eval lib S pack _ n e fit pin ext u (args u) fuel) =
        if pin = (pack 0).reference then 1 else 0 := by
  filter_upwards [eventually_wired_unit_columnWith hξ hξ' hη] with n uniform
  intro R r w a d e eval lib S pack fit args pin fuel
  exact uniform (TeamSite.Processor.machine (withStartup eval).program lib) R r w a d e eval
    (TeamSiteEvents.macros lib fuel) S pack fit args pin

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionStartupArena

/-! # A contiguous physical allocation for the signed processor startup

The native input is followed by the 112 scalar frame cells, the gathered advice
(including the reference index), the copied common header, the guessed substitution
array, and the saved live pin array. Subsequent directory and geometry allocations
start at the first word beyond these regions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- Sizes of actual physical input rows and the two variable-size startup copies. -/
structure StartupArena where
  /-- Number of teams, including the distinguished team. -/
  teams : ℕ
  /-- Physical processors per team. -/
  processors : ℕ
  /-- Width of both the literal and the extra pin field. -/
  literal : ℕ
  /-- Bits per direct peer field per processor. -/
  link : ℕ
  /-- Complete broadcast width (including mode and all proposed counts). -/
  header : ℕ
  /-- Number of distributed literal bits copied to the dense advice region. -/
  copied : ℕ

namespace StartupArena

variable (A : StartupArena)

/-- Whole RAM input width per physical processor. -/
def stride : ℕ := 2*A.literal+(A.teams-1)*A.link
/-- The first writable address, immediately after all physical input words. -/
def frame : ℕ := A.processors*A.stride
/-- First bit word of the residue, extension and H* packet. -/
def dense : ℕ := A.frame+112
/-- Saved header from the exterior block reference scan. -/
def broadcastBase : ℕ := A.dense+A.copied
/-- First substituted pin bit. -/
def ibase : ℕ := A.broadcastBase+A.header
/-- Total width of one full pin field across the team. -/
def count : ℕ := A.processors*A.literal
/-- First saved live pin bit. -/
def hbase : ℕ := A.ibase+A.count
/-- First available scratch address for the demand directory and later stages. -/
def next : ℕ := A.hbase+A.count

/-- Actual scalar operands installed by the packet encoder. Unclaimed fields are
supplied by the subsequent native stages through the public-operand bank. -/
def operands {w d : ℕ} (u : Fin A.teams) (off : ℕ) (p : ReferencePacket w d) : PacketOperands :=
  ⟨⟨u.val,A.teams,A.processors,A.literal,A.link,d,A.ibase,A.hbase,A.dense+p.offset⟩,
    A.frame,A.header,A.broadcastBase,⟨off,A.copied,A.dense⟩,p.entry.length⟩

/-- The complete one-team allocation, used to bound the machine's word width. -/
theorem next_eq : A.next = A.processors*(2*A.literal+(A.teams-1)*A.link)+112+
    A.copied+A.header+2*(A.processors*A.literal) := by
  unfold next hbase ibase broadcastBase dense frame stride count; omega

/-- The wired layout and operand tuple agree whenever the arena dimensions are taken
from the very same processor. Thus the operands enter via ordinary site literal bits. -/
theorem operandsAtSite_eq {R r t d link inner n w : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (u : Fin (R+1)) (header copied off : ℕ) (p : ReferencePacket w d) :
    let arena : StartupArena := ⟨R+1,r,G.program.length+t,link,header,copied⟩
    arena.operands u off p = operandsAtSite G u arena.ibase arena.hbase (arena.dense+p.offset)
      arena.frame header arena.broadcastBase ⟨off,copied,arena.dense⟩ p := rfl

set_option maxHeartbeats 600000 in
/-- All scalar operands, both pin scans and both native advice/header copies fit
simultaneously, including the extension decoder's sentinel. Only the physical counts,
the source slot, and the ceiling of the single contiguous allocation enter the proof. -/
theorem fits {w d : ℕ} (u : Fin A.teams) (off : ℕ) (p : ReferencePacket w d)
    (three : 2 < A.teams) (procs : 0 < A.processors) (lit : 0 < A.literal) (link : 0 < A.link)
    (hdr : 0 < A.header) (block : A.header ≤ A.link*A.processors) (slot : off < A.literal)
    (packet : p.bits.length ≤ A.copied) (copies : A.copied ≤ A.processors) (ceiling : A.next < 2^w) :
    let B := A.operands u off p
    B.Fits w ∧ B.broadcast.Fits w B.frameBase ∧ B.advice.Fits B.broadcast w B.frameBase ∧
      ExtendedFrame.Fits w B.frameBase B.advice.dst B.entryWords ∧
      LoopFits w B.layout ∧ IdentityFits B.layout w ∧ B.layout.width ≤ B.layout.count := by
  intro B
  have hp : p.offset+d ≤ A.copied := p.bits_length ▸ packet
  have stack : A.frame+112+A.copied+A.header+2*A.count = A.next := by
    dsimp only [next,hbase,ibase,broadcastBase,dense]; omega
  have pos : 0 < w := by
    by_contra! hz
    have eq : w=0 := by omega
    rw [eq,pow_zero] at ceiling
    omega
  have entries : p.entry.length ≤ p.offset := (Nat.le_add_right p.entry.length 81).trans
    (Nat.le_mul_of_pos_left _ pos)
  have lstride : B.layout.stride = A.stride := by
    change A.literal+(A.teams-1)*A.link+A.literal = 2*A.literal+(A.teams-1)*A.link
    omega
  have input := Nat.le_mul_of_pos_left A.stride procs
  change A.stride ≤ A.frame at input
  have slit : A.literal ≤ A.stride := by dsimp [stride]; omega
  have teamlt : A.teams ≤ A.stride := by
    have m := Nat.le_mul_of_pos_right (A.teams-1) link
    dsimp [stride]; omega
  have linklt : A.link ≤ A.stride := by
    have h := Nat.le_mul_of_pos_left A.link (by omega : 0 < A.teams-1)
    dsimp [stride]; omega
  have procnt : A.processors ≤ A.count := Nat.le_mul_of_pos_right _ lit
  have dw : d ≤ A.count := by omega
  have slarge : A.frame+112+A.copied+A.header+2*A.count < 2^w := stack ▸ ceiling
  have ib : A.ibase = A.frame+112+A.copied+A.header := rfl
  have hb : A.hbase = A.frame+112+A.copied+A.header+A.count := rfl
  have strideFit : B.layout.processors*B.layout.stride = A.frame := by rw [lstride]; rfl
  refine ⟨?_,?_,?_,?_,?_,?_,dw⟩
  · intro x hx
    change x ∈ [A.frame,u.val,A.teams,A.processors,A.literal,A.link,A.header,A.ibase,A.hbase,d,
      A.dense+p.offset,A.broadcastBase,off,A.copied,A.dense,p.entry.length,w] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    have own := u.isLt
    have hw : w < 2^w := Nat.lt_two_pow_self
    rcases hx with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> subst x <;>
      first | omega | (dsimp only [dense,broadcastBase]; omega)
  · exact ⟨three,u.isLt,procs,link,hdr,block,le_rfl,by change A.frame+31 ≤ A.frame+112+A.copied; omega,
      by change A.frame+112+A.copied+A.header < 2^w; omega⟩
  · refine ⟨slot,copies,by change A.frame+112+A.copied ≤ 2^w; omega,?_,?_⟩
    · intro x hx
      change x < A.frame at hx
      change ¬ (A.frame+112 ≤ x ∧ _); omega
    · intro j hj
      change ¬ (A.frame+112 ≤ A.frame+j ∧ _); omega
  · refine ⟨by change A.frame+112 < 2^w; omega,le_rfl,?_⟩
    change A.frame+112+p.entry.length*w+81*w < 2^w
    have e : p.entry.length*w+81*w = p.offset := by unfold ReferencePacket.offset; ring
    omega
  · refine ⟨lit, fun x hx => (livePinAddress_lt B.layout hx).trans_le ?_, ?_, ?_⟩
    · rw [strideFit]; omega
    · intro x hx
      change x < A.count at hx
      change A.ibase+x < 2^w
      omega
    · intro x hx _
      change x < A.count at hx
      change A.hbase+x < 2^w
      omega
  · refine ⟨lit,?_,?_⟩
    · intro i hi
      exact (livePinAddress_lt B.layout (show i < B.layout.count from hi.trans_le dw)).trans_le (by rw [strideFit]; omega)
    · intro i hi
      change i < d at hi
      change A.frame+112+p.offset+i < 2^w
      omega

end StartupArena
end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeCellProduct

/-! # Reindexing the native owned-cell products over all private assignments

On each team the actual address test decides which directory rows are called.
With a faithful ordinal for the cells and the common ownership data, multiplying
these row products visits each cell once. Expanding its checked signed private
sum then enumerates one complete assignment of all the cell-local wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM CompactMachine CellMacro CellSparse
open scoped BigOperators Classical

variable {w : ℕ} {Cell : Type*} [Fintype Cell]

private theorem prod_filter {A R : Type*} [CommMonoid R] (p : A → Bool) (f : A → R) (xs : List A) :
    ((xs.filter p).map f).prod = (xs.map fun i => if p i then f i else 1).prod := by
  induction xs with
  | nil => rfl
  | cons i xs ih => cases h : p i <;> simp [h,ih]

/-- The true native owned-row product can be read in any finite naming of the same cells.
The unowned rows are inspected but contribute the multiplicative unit. -/
theorem Frame.ownedRows_product (f : Frame) (m : Memory w) (order : Fin f.count ≃ Cell)
    (value : ℕ → ℤ) (owner : Cell → ℕ) (amount : Cell → ℤ)
    (ownerAt : ∀ i : Fin f.count, (m (f.address i.val)).val = owner (order i))
    (valueAt : ∀ i : Fin f.count, owner (order i) = f.team → value i.val = amount (order i)) :
    ((f.ownedRows m 0 f.count).map value).prod = ∏ c, if owner c = f.team then amount c else 1 := by
  rw [ownedRows,prod_filter]
  have rangeEq : List.range' 0 f.count = List.ofFn (fun i : Fin f.count => i.val) := by
    apply List.ext_getElem <;> simp
  rw [rangeEq,List.map_ofFn,List.prod_ofFn,←order.prod_comp (fun c => if owner c = f.team then amount c else 1)]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Function.comp_def,decide_eq_true_eq,ownerAt]
  split <;> first | rfl | exact valueAt _ ‹_›

/-- Multiplying the true row products on all teams gives precisely one factor for
each global cell. An unowned row can have arbitrary contents on that team. -/
theorem all_ownedRows_product {T : ℕ} (frames : Fin T → Frame) (mem : Fin T → Memory w)
    (order : ∀ t, Fin (frames t).count ≃ Cell) (owner : Cell → Fin T)
    (rows : Fin T → ℕ → CellInput) (cells : Cell → CellInput)
    (teamAt : ∀ t, (frames t).team = t.val)
    (ownerAt : ∀ t (i : Fin (frames t).count), ((mem t) ((frames t).address i.val)).val = (owner (order t i)).val)
    (cellAt : ∀ t (i : Fin (frames t).count), owner (order t i) = t → rows t i.val = cells (order t i)) :
    (∏ t : Fin T, (((frames t).ownedRows (mem t) 0 (frames t).count).map fun i => (rows t i).weight).prod) =
      ∏ c, (cells c).weight := by
  have row (t : Fin T) := (frames t).ownedRows_product (mem t) (order t) (fun i => (rows t i).weight)
    (fun c => (owner c).val) (fun c => (cells c).weight) (ownerAt t)
    (fun i eq => congrArg CellInput.weight (cellAt t i (Fin.ext (eq.trans (teamAt t)))))
  simp_rw [row,teamAt,←Fin.ext_iff]
  rw [Finset.prod_comm]
  simp

/-- The product of native cell call weights expands into one sum over all independent
private bit assignments. Each directory reads exactly those bits followed by its fixed
external data. -/
theorem all_ownedRows_private_sum {T : ℕ} (frames : Fin T → Frame) (mem : Fin T → Memory w)
    (order : ∀ t, Fin (frames t).count ≃ Cell) (owner : Cell → Fin T)
    (rows : Fin T → ℕ → CellInput) (cells : Cell → CellInput)
    (teamAt : ∀ t, (frames t).team = t.val)
    (ownerAt : ∀ t (i : Fin (frames t).count), ((mem t) ((frames t).address i.val)).val = (owner (order t i)).val)
    (cellAt : ∀ t (i : Fin (frames t).count), owner (order t i) = t → rows t i.val = cells (order t i)) :
    (∏ t : Fin T, (((frames t).ownedRows (mem t) 0 (frames t).count).map fun i => (rows t i).weight).prod) =
      ∑ z : (c : Cell) → Fin (cells c).privateWires → Bool,
        ∏ c, (cells c).directory.weight (lookup (List.ofFn (z c) ++ (cells c).external)) := by
  rw [all_ownedRows_product frames mem order owner rows cells teamAt ownerAt cellAt]
  simp only [CellInput.weight,Finset.prod_univ_sum,Fintype.piFinset_univ]

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryRouteRows

/-! # Public site-route rows passed between physical epochs

The move field is a finite relative table index. Addresses use actual deck
coordinates at the current level. Each physical cable, including a frozen
or zero-width one, keeps its own public occupancy bit and endpoint pointers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Crossing Cover Cover.AddressCircuit Epoch
open Shortening.PublicEndpoints Shortening.PublicSegments VPVNP.VerifierNetwork
open scoped Classical

/-- Per-cable occupancy and one-hot moves, followed by the charge mask, site
address bank, and stable endpoint and width columns. -/
abbrev Pins (Move : Type*) (q l V E w : ℕ) :=
  (Fin E × (Unit ⊕ Move)) ⊕ Raw (ProductSlots q l) V E w w

variable {D q d w : ℕ} {P : Type*} {K : Type*} {bits : P → ℕ} {I : Type*} [Fintype I] {L : ℝ}
    (enum : Fin q ≃ I) (p : Pack D P bits K) (r : SiteRoutes p I d L) {s : Shape}
    (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)

/-- A public physical boundary represents the chosen integral motion of each
nonlocal cable and all stable names and pointers of the routed pack. -/
structure Ready (x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool) : Prop where
  /-- Dynamic source, target and width values for all rows, including holes. -/
  names : PublicEndpoints.Represents p.layout row.site row.edge dummy (fun j => x (.inr (.inr j)))
  /-- The old site position supplies the reduced integral origin, in the specified factor order. -/
  origins : ∀ v j, x (.inr (.inr (.inl (row.site v,j)))) =
    productWires (d+1) (fun i => (r.origin v (enum i) : Deck (d+1))) j
  /-- Every original cable has its public row, including a real wire of width zero. -/
  present : ∀ i, x (.inl (i,.inl ())) = true ↔ i ∈ Set.range row.edge
  /-- The subdivision decision for each real cable is exactly the chosen site routing. -/
  active : ∀ e, x (.inr (.inl (row.edge e))) = r.active e
  /-- A vacant stripe receives no subdivisions. -/
  hole : ∀ i, i ∉ Set.range row.edge → x (.inr (.inl i)) = false
  /-- The finite move selector identifies the exact integral motion on each active cable. -/
  move : ∀ e (he : r.active e) t, x (.inl (row.edge e,.inr t)) = decide (t = r.step e he)

/-- A shared endpoint lookup, together with the original route row inputs. -/
noncomputable def endpoints (q d V E w : ℕ) (Move : Type*) [Fintype Move] (fit : V ≤ 2^w) :
    Frame (Pins Move q d V E w) (Pins Move q d V E w ⊕ ((Fin E × Bool) × ProductSlots q d)) :=
  (((PublicEndpoints.join (ProductSlots q d) w fit).select Sum.inr).subst
    (Frame.initial fun j => .inr (.inr j))).withInput

/-- The product address joined from the source (or target) of a physical cable. -/
theorem endpoints_origin {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool}
    (ready : Ready enum p r row dummy x) (fit : s.sites ≤ 2^w) (e : p.layout.Edge) (side : Bool) (j : ProductSlots q (d+1)) :
    (endpoints q (d+1) s.sites s.edges w (allowedMoves I L) fit).eval x (.inr ((row.edge e,side),j)) =
      productWires (d+1) (fun i => (r.origin (if side then p.layout.src e else p.layout.dst e) (enum i) : Deck (d+1))) j := by
  let vals := fun v : PublicEndpoints.Inputs (ProductSlots q (d+1)) s.sites s.edges w w => x (.inr (.inr v))
  have hx : (Frame.initial fun v : PublicEndpoints.Inputs (ProductSlots q (d+1)) s.sites s.edges w w =>
      (.inr (.inr v) : Pins (allowedMoves I L) q (d+1) s.sites s.edges w)).eval x = vals := funext fun _ => by simp [vals]
  have he := PublicEndpoints.join_occupied p.layout row.site row.edge dummy fit ready.names e
  simp only [endpoints,Frame.withInput_eval_inr,Frame.subst_eval,Frame.select_eval,hx]
  cases side
  · exact (he.2.1 j).trans (ready.origins _ j)
  · exact (he.1 j).trans (ready.origins _ j)

/-- Only the single sparse batched join is charged for the dynamic endpoint addresses. -/
theorem endpoints_size (q d V E w : ℕ) (Move : Type*) [Fintype Move] (fit : V ≤ 2^w) :
    (endpoints q d V E w Move fit).size ≤
      300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+Fintype.card (ProductSlots q d)+1)^3 := by
  simpa [endpoints] using PublicEndpoints.join_size (cables := E) (ProductSlots q d) w fit

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridRoutedUse

/-! # Following a successful original unary report through equality subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing Diagonal.CellEntries CellSparse
open scoped Classical

variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (routes : N.WireRoutes)

/-- At an old site the actual routed local tensor reads its original lanes at the
endpoint hops, including self-loops. -/
theorem routed_local_row {R : Type*} [Zero R] [One R] (t : N.Tables R) (v : N.Site)
    (read : CellBox.Lane (N.subdivide routes) (.inl v) → Bool) :
    CellBox.localRow (N.subdivide routes) (N.subdivideTables routes t) (.inl v) read =
      CellBox.localRow N t v (read ∘ endpointLane N routes v) := by
  dsimp only [CellBox.localRow,Network.subdivideTables,Function.comp_apply]
  congr 1
  funext e k
  by_cases h : N.src e.val = v <;> simp [endpointLane,h]

/-- An old rule's physical outcome uses precisely the old lane view of the supplied
new words. Only the selected bit is compared at an old unary source. -/
theorem routed_old_pass (r : ∀ v, Rule N v) (v : N.Site)
    (read : CellBox.Lane (N.subdivide routes) (.inl v) → Bool) (use : Port → Bool) :
    (routedRule N routes r (.inl v)).passes read use =
      (r v).passes (read ∘ endpointLane N routes v) use := by
  cases hr : r v <;> simp [routedRule,hr,Rule.passes,Function.comp_def]

variable {b : ℕ} {T Param Gadget : Type*} [Fintype T] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)} (sites : PowerSites T Param Gadget b N tags)

/-- Equality subdivision preserves the true or false unary bit at each named old
site, for all choices of the incident routed words. -/
theorem routed_old_selected (w : PowerSlot T Param b)
    (read : CellBox.Lane (N.subdivide routes) (.inl (sites.site w)) → Bool) :
    CellBox.localRow (N.subdivide routes) (sites.subdivision routes).toWords.selected
        (.inl (sites.site w)) read w =
      CellBox.localRow N sites.toWords.selected (sites.site w)
        (read ∘ endpointLane N routes (sites.site w)) w := by
  let v := sites.site w
  have own : (sites.subdivision routes).site w = .inl v := rfl
  have ht := routed_local_row N routes tags v read
  unfold CellBox.localRow at ht ⊢
  dsimp only [v] at own ht
  simp only [PowerSites.toWords, own, true_and]
  rw [ht]
  exact decide_eq_decide.mpr (and_iff_right rfl)

/-- An original unary report proven correct before routing is correct on the
actual local assignment of every surviving routed occurrence. -/
theorem report_at_routed_source (rules : ∀ v, Rule N v) (w : PowerSlot T Param b)
    (port : Port) (use : Port → Bool)
    (original : ∀ read, (rules (sites.site w)).passes read use = true →
      use port = CellBox.localRow N sites.toWords.selected (sites.site w) read w)
    (read : CellBox.Lane (N.subdivide routes) (.inl (sites.site w)) → Bool)
    (ok : (routedRule N routes rules (.inl (sites.site w))).passes read use = true) :
    use port = CellBox.localRow (N.subdivide routes) (sites.subdivision routes).toWords.selected
      (.inl (sites.site w)) read w :=
  (original _ ((routed_old_pass N routes rules _ read use).symm.trans ok)).trans
    (routed_old_selected N routes sites w read).symm

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end
