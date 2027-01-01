module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0248
public import OAI.Computability.BorderVNP.PlaneProof.S0242
public import OAI.Computability.BorderVNP.PlaneProof.S0111
public import OAI.Computability.BorderVNP.PlaneProof.S0095
public import OAI.Computability.BorderVNP.PlaneProof.S0030
public import OAI.Computability.BorderVNP.PlaneProof.S0249
public import OAI.Computability.BorderVNP.PlaneProof.S0246
public import OAI.Computability.BorderVNP.PlaneProof.S0234
public import OAI.Computability.BorderVNP.PlaneProof.S0239
public import OAI.Computability.BorderVNP.PlaneProof.S0214
public import OAI.Computability.BorderVNP.PlaneProof.S0226
public import OAI.Computability.BorderVNP.PlaneProof.S0247
public import OAI.Computability.BorderVNP.PlaneProof.S0080
public import OAI.Computability.BorderVNP.PlaneProof.S0199
public import OAI.Computability.BorderVNP.PlaneProof.S0250

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TransmissionPacketOperands

/-! # Constructing the actual 32-operand boot bank for the signed site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- Ordinary boot operands reserved by the physical input, packet and broadcast routines.
The caller supplies the public words of every other evaluator stage independently. -/
structure PacketOperands where
  /-- Physical dimensions and pin-array bases. -/
  layout : Layout
  /-- Base of the common scalar frame. -/
  frameBase : ℕ
  /-- Common header width. -/
  header : ℕ
  /-- Address of the team's common-broadcast copy. -/
  broadcastBase : ℕ
  /-- Source offset, count, and destination of the one-bit-per-processor copy. -/
  advice : AdviceLayout
  /-- Number of residue-entry words preceding the 81 extended-frame words. -/
  entryWords : ℕ

/-- Shared physical geometry as used by the common-header reader. -/
def PacketOperands.broadcast (B : PacketOperands) : BroadcastFrame :=
  ⟨B.layout.team,B.layout.teams,B.layout.processors,B.layout.literal,B.layout.link,B.header,B.broadcastBase⟩

/-- Operand zero is the frame base. Operand `i+1` initializes frame word `i`.
Unclaimed operands preserve their supplied caller values. -/
def PacketOperands.value (B : PacketOperands) (w : ℕ) : ℕ → Option ℕ
  | 0 => some B.frameBase
  | 1 => some B.layout.team
  | 2 => some B.layout.teams
  | 3 => some B.layout.processors
  | 4 => some B.layout.literal
  | 5 => some B.layout.link
  | 6 => some B.header
  | 22 => some B.layout.ibase
  | 23 => some B.layout.hbase
  | 24 => some B.layout.width
  | 25 => some B.layout.starbase
  | 26 => some B.broadcastBase
  | 27 => some B.advice.offset
  | 28 => some B.advice.count
  | 29 => some B.advice.dst
  | 30 => some B.entryWords
  | 31 => some w
  | _ => none

/-- The finite list of scalars encoded by the packet allocator. -/
def PacketOperands.values (B : PacketOperands) (w : ℕ) : List ℕ :=
  [B.frameBase,B.layout.team,B.layout.teams,B.layout.processors,B.layout.literal,B.layout.link,B.header,
    B.layout.ibase,B.layout.hbase,B.layout.width,B.layout.starbase,B.broadcastBase,
    B.advice.offset,B.advice.count,B.advice.dst,B.entryWords,w]

/-- A single word-fit condition on the ordinary scalar values is sufficient for the encoder. -/
def PacketOperands.Fits (B : PacketOperands) (w : ℕ) : Prop := ∀ x ∈ B.values w, x < 2^w

/-- Actual finite bank read by the native processor's public operand decoder. -/
def PacketOperands.bank {w : ℕ} (B : PacketOperands) (other : Arg → Word w) (i : Arg) : Word w :=
  (B.value w i.val).elim (other i) (TeamTapeInputEmit.word w)

/-- Every unclaimed operand retains the exact original word, even if its contents happen
to equal one of the packet values. -/
theorem PacketOperands.bank_other {w : ℕ} (B : PacketOperands) (other : Arg → Word w) (i : Arg)
    (unclaimed : B.value w i.val = none) : B.bank other i = other i := by
  simp [PacketOperands.bank,unclaimed]

/-- Scalar operands 7 through 21 belong entirely to the independent routing stages. -/
theorem PacketOperands.bank_passthrough {w : ℕ} (B : PacketOperands) (other : Arg → Word w)
    (i : Arg) (lo : 7 ≤ i.val) (hi : i.val ≤ 21) : B.bank other i = other i := by
  apply B.bank_other
  generalize he : i.val = j at lo hi ⊢
  interval_cases j <;> rfl

private theorem read_claim {w x : ℕ} (B : PacketOperands) (other : Arg → Word w) (i : Arg)
    (claim : B.value w i.val = some x) (hx : x < 2^w) : readings (B.bank other) i = x := by
  simp [readings,PacketOperands.bank,claim,TeamTapeInputEmit.word, Nat.mod_eq_of_lt hx]

/-- The concrete bank supplies the true frame-base address. -/
theorem PacketOperands.frameBase_word {w : ℕ} (B : PacketOperands) (other : Arg → Word w) (room : B.Fits w) :
    readings (B.bank other) 0 = B.frameBase :=
  read_claim B other 0 rfl (room _ (by simp [PacketOperands.values]))

/-- The concrete encoding of all required scalar values discharges the pure public-frame
premise of the boot/gather/install theorem. -/
theorem PacketOperands.packetFrame {w : ℕ} (B : PacketOperands) (other : Arg → Word w) (room : B.Fits w) :
    PacketFrame B.layout B.broadcast B.advice B.entryWords w (fun _ => 0) (operand (B.bank other)) := by
  have h (i : Arg) (x : ℕ) (claim : B.value w i.val = some x) (mem : x ∈ B.values w) :
      readings (B.bank other) i = x := read_claim B other i claim (room _ mem)
  constructor
  · unfold BroadcastFrame.At
    repeat' apply And.intro
    all_goals (apply h _ _ rfl; simp [PacketOperands.values,PacketOperands.broadcast])
  · constructor
    all_goals (apply h _ _ rfl; simp [PacketOperands.values])
  · unfold AdviceLayout.At
    repeat' apply And.intro
    all_goals (apply h _ _ rfl; simp [PacketOperands.values])
  · unfold ExtendedFrame.Loaded
    repeat' apply And.intro
    all_goals (apply h _ _ rfl; simp [PacketOperands.values])

variable {R r reg w a : ℕ}

/-- Install the allocator on the ordinary 32 public operands of each real team's
site literal. The logical caps, prescribed initial registers and advice stay available. -/
def SiteData.withOperands (S : SiteData R r reg 32 w a) (B : Fin (R+1) → PacketOperands) :
    SiteData R r reg 32 w a :=
  { S with publicWords := fun u => (B u).bank (S.publicWords u) }

/-- Choosing the public operands and the separate distributed literal bit commutes exactly. -/
theorem SiteData.withOperands_withPacket {d : ℕ} (S : SiteData R r reg 32 w a)
    (B : Fin (R+1) → PacketOperands) (pack : Fin (R+1) → ReferencePacket w d) :
    (S.withOperands B).withPacket pack = (S.withPacket pack).withOperands B := rfl

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeUnitPacket

/-! # The charged unit contribution on the fully initialized, advised processor table

The literals determine the native advice packet and H*. The reference tag in the
original processor input determines the branch. All execution and memory facts needed
by the value theorem are supplied by the actual boot, literal gather and decoder.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- The total charged tick allowance of the real packet reader, broadcast, selector
and physical unit test. -/
def packetUnitBudget (count w : ℕ) (f : BroadcastFrame) (L : Layout) : ℕ :=
  jointBudget count w + (f.readTicks+(2+unitBudget f L))

/-- The native value of the complete assembled table, on the unit tag of the wired
processor input, is one precisely for a zero incident exterior assignment with the
correct live column on its owner. All other traces contribute zero. -/
theorem jointPacket_unit_valueWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout)
    (eval : Code) (fallsThrough : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings (processorMemory F w) (f.addr f.partner 0) = 0 →
    L.stride < 2^w → L.count < 2^w → L.width ≤ L.count →
    (starbase+d ≤ dst ∨ dst+header ≤ starbase) → (u = 0 → IdentityFits L w) →
    packetUnitBudget A.count w f L ≤ ticks →
    nativeValue (processorMachine (withStartup eval) pub mac s F) ticks burst clock =
      if LocalUnit u pin p.reference ext then 1 else 0 := by
  intro G L F f p scalar physRoom advice extended off count star zero stride cap room apart pins allowance
  obtain ⟨es,b,mb,run,cost,_,input,frame,_,_,ref⟩ := jointPacket_runWith physical P S pack link n e fit u
    pin ext ibase hbase starbase pub mac s f A scalar physRoom advice extended off count star
  exact G.startup_unit_value u pin p.reference ext header dst ibase hbase starbase pub mac s eval
    fallsThrough (jointBudget A.count w) ticks burst clock run cost input ref frame.broadcast frame.pins
    physRoom zero stride cap room apart (fun eq => pins (Fin.ext eq)) allowance

/-- The ordinary signed processor instance of the program-indexed result. -/
theorem jointPacket_unit_value (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : Fits P lib r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout)
    (eval : Code) (fallsThrough : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let G := wiring P lib (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffset P lib r w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings (processorMemory F w) (f.addr f.partner 0) = 0 →
    L.stride < 2^w → L.count < 2^w → L.width ≤ L.count →
    (starbase+d ≤ dst ∨ dst+header ≤ starbase) → (u = 0 → IdentityFits L w) →
    packetUnitBudget A.count w f L ≤ ticks →
    nativeValue (processorMachine (withStartup eval) pub mac s F) ticks burst clock =
      if LocalUnit u pin p.reference ext then 1 else 0 :=
  jointPacket_unit_valueWith (TeamSite.Processor.machine P lib) P S pack link n e fit u pin ext header dst ibase hbase starbase
    pub mac s A eval fallsThrough ticks burst clock

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeEvalPacket

/-! # The evaluation tag on the genuine joint-packet processor header

After the fixed boot, literal gathering and extended-frame decode, the common tag is
read from the true shared exterior input. A disagreeing broadcast has no native paths.
A common positive tag invokes the evaluation branch with its true remaining clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped BigOperators Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0220 (linked_iff withoutAccept)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0201 (copied_pinFrame)

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- The physical broadcast setup sees the same real exterior words as the initialized
processor header, and every reference word in its prefix is a genuine bit. -/
theorem Wiring.broadcast_input (G : Wiring R r t d link inner n Edge) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase header dst : ℕ)
    (m : Memory w) (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    {base : ℕ} (fit : (G.transferFrame u header dst).Fits w base) :
    let f := G.transferFrame u header dst
    let F := G.processorFields u pin ext ibase hbase starbase
    f.ReferenceBits (readings m) ∧ ∀ v < f.teams, v ≠ f.team → ∀ j < f.capacity,
      readings m (f.addr v j) = readings (processorMemory F w) (f.addr v j) := by
  intro f F
  have hw : 0 < w := by
    by_contra! hz
    obtain rfl := Nat.eq_zero_of_le_zero hz
    have := fit.frame
    have := fit.out
    simp at *; omega
  have hp := f.partner_spec fit.three
  let partner : Fin (R+1) := ⟨f.partner,hp.2⟩
  have ne : u ≠ partner := fun he => hp.1 (congrArg Fin.val he.symm)
  refine ⟨?_,?_⟩
  · intro j hj
    have h := hj.trans_le fit.cap
    let pos : Fin (r*link) := ⟨j,by simpa [Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm] using h⟩
    exact (G.read_exterior_val hw u partner ne pin ext ibase hbase starbase m physical pos).trans_lt (Bool.toNat_lt _)
  · intro v hv hd j hj
    let v' : Fin (R+1) := ⟨v,hv⟩
    have hne : u ≠ v' := fun he => hd (congrArg Fin.val he.symm)
    let pos : Fin (r*link) := ⟨j,by simpa [f,Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm] using hj⟩
    exact (G.read_exterior_val hw u v' hne pin ext ibase hbase starbase m physical pos).trans
      (G.read_exterior_val hw u v' hne pin ext ibase hbase starbase (processorMemory F w) (F.containsInput_initial w) pos).symm

namespace ProcessorSlots

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

set_option maxRecDepth 4000 in
/-- The fully initialized evaluator either rejects a disagreeing physical broadcast or
continues from the actual post-copy state. On tag one, the value is the evaluation
body's finite signed path sum at the exact residual clock. The unchanged physical inputs,
preserved scalar fields and copy of the header are available for that continuation. -/
theorem jointPacket_eval_valueCoreWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout)
    (eval : Code) (he : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    let initial := processorMemory F w
    let value := nativeValue (processorMachine (withStartup eval) pub mac s F) ticks burst clock
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val → ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings initial (f.addr f.partner 0) ≠ 0 →
    jointBudget A.count w + f.readTicks + 2 ≤ ticks →
    (¬ f.Agrees (readings initial) → value = 0) ∧
    (f.Agrees (readings initial) → ∃ used b mb,
      used ≤ jointBudget A.count w + f.readTicks + 2 ∧ F.ContainsInput mb ∧
      Frame L (readings pub) (readings mb) ∧
      (∀ j < header, readings mb (dst+j) = readings initial (f.addr f.partner j)) ∧
      (∃ booted, PacketFrame L f A p.entry.length w (readings pub) (readings booted) ∧
        (∀ i : Fin 81, booted ((pub 0).val+31+i.val) = p.extension i) ∧
        DiagonalTallyBits.WordsAt booted A.dst (p.entry.map wordBits) ∧
        (∀ i : Fin d, booted (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
        (∀ i : Fin 31, booted ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
        readings mb = f.copied (readings booted) f.header) ∧
      value = boundedValue eval pub mac b mb (ticks-used) burst clock) := by
  intro G L F f p initial value scalar fits adv ex off count star one allowance
  obtain ⟨pre,z,mz,start,ct,_,phys,packet,extended,entry,ref,core⟩ := jointPacket_run_coreWith physical P S pack link n e fit u
    pin ext ibase hbase starbase pub mac s f A scalar fits adv ex off count star
  obtain ⟨bits,real⟩ := G.broadcast_input u pin ext ibase hbase starbase header dst mz phys fits
  have partner := f.partner_spec fits.three
  have eq (v : ℕ) (hv : v < f.teams) (hd : v ≠ f.team) (i : ℕ) (hi : i < f.header) :=
    real v hv hd i (hi.trans_le fits.cap)
  have agrees : f.Agrees (readings mz) ↔ f.Agrees (readings initial) :=
    forall_congr' fun v => forall_congr' fun hv => forall_congr' fun hd =>
      forall_congr' fun i => forall_congr' fun hi => by rw [eq v hv hd i hi,eq _ partner.2 partner.1 i hi]
  have test := readBroadcast_test f pub mac z mz packet.broadcast fits bits
  constructor
  · intro bad
    have empty : IsEmpty (NativePath (processorMachine (withStartup eval) pub mac s F) ticks burst clock) := by
      constructor
      intro x
      obtain ⟨⟨b,mb,r⟩,_⟩ := (Code.execute_iff_runs (withoutAccept he)).mp x.property.1
      obtain ⟨_,_,_,_,_,first,tail⟩ := Runs.seq_iff.mp (linked_iff.mp r)
      obtain ⟨_,rfl,rfl⟩ := start.unique_of_deterministic (by decide) first
      obtain ⟨_,_,_,_,_,bc,_⟩ := Runs.seq_iff.mp tail
      exact bad (agrees.mp (test.sound bc).1)
    simp [value,nativeValue]
  · intro good
    obtain ⟨hs,b,mb,bc,cap,stable,copy⟩ := test.complete (agrees.mpr good)
    change readings mb = f.copied (readings mz) f.header at copy
    have dest (j : ℕ) (hj : j < f.header) : readings mb (f.dst+j) = readings initial (f.addr f.partner j) := by
      rw [copy,f.copied_at _ hj,eq _ partner.2 partner.1 j hj]
    have nonzero : (mb f.dst).val ≠ 0 := by
      have h := dest 0 fits.branch
      simpa only [Nat.add_zero,readings] using h.trans_ne one
    have used : pre.length+hs.length+2 ≤ jointBudget A.count w + f.readTicks + 2 := by
      have pLen := start.deterministic_cost (by decide)
      have bLen := bc.deterministic_cost (by decide)
      omega
    have fh : F.header.length ≤ (pub 0).val := by
      rw [F.header_length,scalar.input_extent]
      exact fits.input
    have live : F.ContainsInput mb := by
      intro a ha
      have before : a < f.dst := (ha.trans_le fh).trans_le (by have := fits.frame; omega)
      apply Fin.ext
      change readings mb a = _
      rw [copy,f.copied_before _ _ _ before]
      exact congrArg Fin.val (phys a ha)
    have frame : Frame L (readings pub) (readings mb) := copy ▸ copied_pinFrame f L fits packet.pins
    refine ⟨pre.length+hs.length+2, Function.update b 10 (mb f.dst), mb, used, live, frame, dest,
      ⟨mz,packet,extended,entry,ref,core,copy⟩,?_⟩
    have val := startup_selected_value f eval F s start bc stable he ticks burst clock (used.trans allowance)
    simpa only [selected,ite_eq_right nonzero] using val

/-- The same signed native value with the selected pin and certificate readback. -/
theorem jointPacket_eval_valueWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout)
    (eval : Code) (he : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    let initial := processorMemory F w
    let value := nativeValue (processorMachine (withStartup eval) pub mac s F) ticks burst clock
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val → ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings initial (f.addr f.partner 0) ≠ 0 →
    jointBudget A.count w + f.readTicks + 2 ≤ ticks →
    (¬ f.Agrees (readings initial) → value = 0) ∧
    (f.Agrees (readings initial) → ∃ used b mb,
      used ≤ jointBudget A.count w + f.readTicks + 2 ∧ F.ContainsInput mb ∧
      Frame L (readings pub) (readings mb) ∧
      (∀ j < header, readings mb (dst+j) = readings initial (f.addr f.partner j)) ∧
      (∃ booted, PacketFrame L f A p.entry.length w (readings pub) (readings booted) ∧
        (∀ i : Fin 81, booted ((pub 0).val+31+i.val) = p.extension i) ∧
        DiagonalTallyBits.WordsAt booted A.dst (p.entry.map wordBits) ∧
        (∀ i : Fin d, booted (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
        readings mb = f.copied (readings booted) f.header) ∧
      value = boundedValue eval pub mac b mb (ticks-used) burst clock) := by
  intro G L F f p initial value scalar fits adv ex off count star one allowance
  have full := jointPacket_eval_valueCoreWith physical P S pack link n e fit u pin ext header dst ibase hbase starbase
    pub mac s A eval he ticks burst clock scalar fits adv ex off count star one allowance
  refine ⟨full.1,fun good => ?_⟩
  obtain ⟨used,b,mb,cap,inp,frame,dest,⟨booted,pf,ef,entry,ref,_,copy⟩,result⟩ := full.2 good
  exact ⟨used,b,mb,cap,inp,frame,dest,⟨booted,pf,ef,entry,ref,copy⟩,result⟩

/-- The ordinary signed processor instance of the program-indexed result. -/
theorem jointPacket_eval_value (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : Fits P lib r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout)
    (eval : Code) (he : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let G := wiring P lib (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    let initial := processorMemory F w
    let value := nativeValue (processorMachine (withStartup eval) pub mac s F) ticks burst clock
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val → ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffset P lib r w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings initial (f.addr f.partner 0) ≠ 0 →
    jointBudget A.count w + f.readTicks + 2 ≤ ticks →
    (¬ f.Agrees (readings initial) → value = 0) ∧
    (f.Agrees (readings initial) → ∃ used b mb,
      used ≤ jointBudget A.count w + f.readTicks + 2 ∧ F.ContainsInput mb ∧
      Frame L (readings pub) (readings mb) ∧
      (∀ j < header, readings mb (dst+j) = readings initial (f.addr f.partner j)) ∧
      (∃ booted, PacketFrame L f A p.entry.length w (readings pub) (readings booted) ∧
        (∀ i : Fin 81, booted ((pub 0).val+31+i.val) = p.extension i) ∧
        DiagonalTallyBits.WordsAt booted A.dst (p.entry.map wordBits) ∧
        (∀ i : Fin d, booted (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
        readings mb = f.copied (readings booted) f.header) ∧
      value = boundedValue eval pub mac b mb (ticks-used) burst clock) :=
  jointPacket_eval_valueWith (TeamSite.Processor.machine P lib) P S pack link n e fit u pin ext header dst ibase hbase starbase
    pub mac s A eval he ticks burst clock

end ProcessorSlots
end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicPaddedWords

/-!
# Public identifier and count widths for stable shortening rectangles

Expanded local records bound the total cable-bit population, including inactive
cables. A single binary word can hold every stable row identifier and every
possible multiplied seed count. The bit length is logarithmic in the processor
parameters throughout the complete public history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing TeamScales Filter Finset
open scoped Classical

/-- Summed expanded records pay for every bit of every old cable, including
cables which are presently uncharged. -/
theorem totalWidth_le_records {D : ℕ} {P T : Type*} [Fintype P] [Fintype T]
    {bits : P → ℕ} (N : Network D P bits) (tile : N.Site → T) (prior payload : N.Site → ℕ)
    (cap : ℕ) (hc : ∀ t, localRecords N true prior payload (fun v => tile v=t) ≤ cap) :
    (∑ e, N.width e) ≤ Fintype.card T * cap := by
  have all := localRecords_near N true prior payload tile Finset.univ
  simp only [Finset.mem_univ] at all
  have widths : (∑ e, N.width e) ≤ localRecords N true prior payload (fun _ => True) := by
    simp only [localRecords,testedWidth,recordCost,↓reduceIte]
    have here := Finset.sum_le_sum (s := Finset.univ) fun e _ => Nat.le_add_left (N.width e) 1
    omega
  exact widths.trans (all.le.trans (by simpa using Finset.sum_le_sum (s := Finset.univ) fun t _ => hc t))

/-- Word width sufficient for both stable endpoint/edge pointers and the
entire multiplied seed pool. -/
def wordSize (sites edges multiplier tiles expanded : ℕ) :=
  Nat.clog 2 (1+sites+edges+multiplier*(tiles*expanded))

theorem wordSize_fits (sites edges multiplier tiles expanded : ℕ) :
    sites ≤ 2^wordSize sites edges multiplier tiles expanded ∧
      edges ≤ 2^wordSize sites edges multiplier tiles expanded ∧
      multiplier*(tiles*expanded) < 2^wordSize sites edges multiplier tiles expanded := by
  have h := Nat.le_pow_clog (by decide : 1<2) (1+sites+edges+multiplier*(tiles*expanded))
  unfold wordSize
  omega

/-- The ordinary address logarithm of §7 equals the binary ceiling logarithm. -/
theorem public_logWidth (n r : ℕ) : logWidth r n = Nat.clog 2 (2*n*r) := by
  unfold logWidth
  rw [← Real.natCeil_logb_natCast]
  norm_cast

/-- With at most a fixed polynomial in the physical length and team size
worth of bits and names, the chosen word width is an explicit constant
multiple of the paper's ordinary address logarithm. -/
theorem wordSize_le_logWidth {n r sites edges multiplier tiles expanded : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hptr : sites+edges+1 ≤ 2*n*r)
    (htiles : tiles ≤ n*r) (hbits : expanded ≤ n) (hm : multiplier ≤ n) :
    wordSize sites edges multiplier tiles expanded ≤ 3*logWidth r n := by
  let U := 2*n*r
  have tilesU : tiles ≤ U := htiles.trans (by dsimp [U]; nlinarith)
  have hb : multiplier*(tiles*expanded) ≤ n*(U*n) := Nat.mul_le_mul hm (Nat.mul_le_mul tilesU hbits)
  have sup : 1+sites+edges+multiplier*(tiles*expanded) ≤ U^3 := by
    have un : 2*n ≤ U := by dsimp [U]; exact Nat.le_mul_of_pos_right _ hr
    have square : n*n + 1 ≤ U*U := by nlinarith [Nat.mul_le_mul un un]
    have use := Nat.mul_le_mul_left U square
    change sites+edges+1 ≤ U at hptr
    nlinarith only [hptr,hb,use]
  rw [public_logWidth]
  apply Nat.clog_le_of_le_pow
  change _ ≤ 2^(3*Nat.clog 2 U)
  rw [mul_comm 3 _,pow_mul]
  exact sup.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) U) 3)

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The exact static rectangle cap throughout the history, in the form used
by the sparse compiler. Its multiplier includes the K children of every node. -/
theorem joinedRows_real_bound {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ)
    (seeds : ℕ → ℕ → ℕ) (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) {t T j : ℕ}
    (ht : t<T) (hj : j<rounds) (A : ℝ) (ha : 0 ≤ A) {n r : ℕ}
    (hinit : (initial.volume V : ℝ) ≤ A*(r*(n : ℝ)^(9/10 : ℝ))) {α : ℝ} (hw : 1 ≤ width n α) :
    let old := epochRows e fan rounds extra seeds initial t
    let rows := (combineRows e fan (seeds t) (old.subdivide extra) j).parallel fan
    (rows.volume V : ℝ) ≤ A*(r*(n : ℝ)^(9/10 : ℝ))*
      ((epochFactor e fan rounds extra bins : ℝ)^T * width n α) := by
  intro old rows
  have h : (rows.volume V : ℝ) ≤ (epochFactor e fan rounds extra bins : ℝ)^T * initial.volume V := by
    exact_mod_cast joinedRows_le e hf rounds extra V bins seeds hs initial ht hj
  apply h.trans
  have hW : 1 ≤ (width n α : ℝ) := by exact_mod_cast hw
  calc
    _ ≤ (epochFactor e fan rounds extra bins : ℝ)^T * (A*(r*(n : ℝ)^(9/10 : ℝ))) := by gcongr
    _ ≤ _ := by
      let vol := A*(r*(n : ℝ)^(9/10 : ℝ))
      let G := (epochFactor e fan rounds extra bins : ℝ)^T
      change G*vol ≤ vol*(G*(width n α : ℝ))
      calc
        G*vol ≤ (G*vol)*(width n α : ℝ) := le_mul_of_one_le_right (by dsimp [G,vol]; positivity) hW
        _ = _ := by ring

/-- For all large lengths and all team sizes, the true static row-name range
is at most the ordinary processor address range. The fixed extra constant
for the initial grid is absorbed before any team size is selected. -/
theorem eventually_row_names {fan : ℕ} (hf : 1 ≤ fan) (rounds extra bins : ℕ)
    {α τ : ℝ} (hα : α < 1/1000) (hτ : 0 ≤ τ)
    (hg : τ * Real.logb 2 (epochFactor e fan rounds extra bins) ≤ α/10) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, ∀ (V : ℕ) (seeds : ℕ → ℕ → ℕ) (initial : Shape),
      (∀ t j, seeds t j ≤ V*bins) →
      (initial.volume V : ℝ) ≤ A*(r*(n : ℝ)^(9/10 : ℝ)) →
      ∀ t < epochs τ n, ∀ j < rounds,
        let old := epochRows e fan rounds extra seeds initial t
        let rows := (combineRows e fan (seeds t) (old.subdivide extra) j).parallel fan
        rows.volume V ≤ r*n := by
  let G := epochFactor e fan rounds extra bins
  have tend := (tendsto_rpow_atTop (show 0 < (1/20:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,tend.eventually_ge_atTop A] with n hn hA
  intro r V seeds initial hs hi t ht j hj old rows
  have cap : (rows.volume V : ℝ) ≤ (G : ℝ)^epochs τ n * initial.volume V := by
    exact_mod_cast joinedRows_le e hf rounds extra V bins seeds hs initial ht hj
  have hG := epoch_growth_le (by exact_mod_cast epochFactor_pos e hf rounds extra bins : 1 ≤ (G : ℝ)) hn hτ hg
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have he : (n : ℝ)^(α/10) ≤ (n : ℝ)^(1/20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  change A ≤ (n : ℝ)^(1/20 : ℝ) at hA
  have hcap := cap.trans (mul_le_mul (hG.trans he) hi (by positivity) (by positivity))
  have final : (rows.volume V : ℝ) ≤ (r : ℝ)*n := by
    apply hcap.trans
    calc
      _ ≤ (n : ℝ)^(1/20 : ℝ)*((n : ℝ)^(1/20 : ℝ)*(r*(n : ℝ)^(9/10 : ℝ))) := by gcongr
      _ = _ := by
        rw [show (n : ℝ)^(1/20 : ℝ)*((n : ℝ)^(1/20 : ℝ)*(r*(n : ℝ)^(9/10 : ℝ))) =
          r*((n : ℝ)^(1/20 : ℝ)*(n : ℝ)^(1/20 : ℝ)*(n : ℝ)^(9/10 : ℝ)) by ring,
          ←Real.rpow_add hn0,←Real.rpow_add hn0]
        norm_num
  exact_mod_cast final

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativePackedProduct

/-! # Evaluation with the actual typed cell translator

The generator in the private routine slot is arbitrary here. Its physical packed-row
contract supplies a genuine bounded private execution for each owned cell. This
allows the evaluator to run the concrete typed translator over delivered packet bytes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator

variable {w : ℕ}

/-- The local cell inputs and the argument words of an installed finite private generator.
The verified generator produces the sparse statement on the exact fetched bytes. -/
structure GeneratedCells (gen : Fragment IO) (n : ℕ) (pub : Arg → Word w) (m : Memory w) where
  /-- The finite sparse input at each actual row of the native directory. -/
  cell : ℕ → CellInput
  /-- Typed payload bits serialized at the actual burst location. -/
  payload : ℕ → List Bool
  /-- The fitted true burst, canonical bytes and private generator execution. -/
  packed : PackedRows (Frame.ofMemory pub m) m gen n payload (fun i => (cell i).stmt.expand [])

/-- The product of all independent private choices on the team's owned rows. -/
noncomputable def GeneratedCells.product {gen : Fragment IO} {n : ℕ} {pub : Arg → Word w} {m : Memory w}
    (C : GeneratedCells gen n pub m) : ℤ :=
  let f := Frame.ofMemory pub m
  ((f.ownedRows m 0 f.count).map (fun i => (C.cell i).weight)).prod

/-- Product formula from the native private machine's true row-generation runs. -/
theorem GeneratedCells.histories {gen : Fragment IO} {n : ℕ} {pub : Arg → Word w} {m : Memory w}
    (C : GeneratedCells gen n pub m) :
    (∑ es ∈ (Frame.ofMemory pub m).histories pub m (choices gen n), pathWeight es) = C.product := by
  unfold pathWeight
  rw [sum_directory pub gen n C.packed]
  unfold product
  congr 1
  apply List.map_congr_left
  intro i _
  exact value_external_directory ..

variable (pub : Arg → Word w) (routines : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (gen : Fragment IO) (n : ℕ) (epochs groups arguments occurrences : Code)

local notation "mac" => install gen n routines

/-- The native evaluator sum with the physically installed private machine, including
the concrete translator that reads compressed typed cell packets. The sparse product
counts only choices that its actual bounded native runs admit. -/
theorem evaluate_packed_product {k : ℕ} (pins : (Fin k → Bool) ≃ Pins.Return pub mac s m)
    (hd : occurrences.deterministic = true) (hf : (pub 0).val+15 < 2^w)
    (room : ∀ (b : Fin k → Bool) (p : Returns (prepareExpansion epochs groups arguments) pub mac
      (pins b).val.2.1 (pins b).val.2.2),
      let f := Frame.ofMemory pub p.val.2.2
      f.base+3*f.count ≤ 2^w)
    (C : ∀ (b : Fin k → Bool) (p : Returns (prepareExpansion epochs groups arguments) pub mac
      (pins b).val.2.1 (pins b).val.2.2), GeneratedCells gen n pub p.val.2.2)
    [Fintype (Returns (evaluate epochs groups arguments occurrences) pub mac s m)]
    [∀ b : Fin k → Bool, Fintype (Returns (prepareExpansion epochs groups arguments) pub mac (pins b).val.2.1 (pins b).val.2.2)]
    [∀ b : Fin k → Bool, Fintype (Returns (expansionBody epochs groups arguments occurrences) pub mac (pins b).val.2.1 (pins b).val.2.2)]
    [∀ (b : Fin k → Bool) (z : Returns (expansionBody epochs groups arguments occurrences) pub mac
      (pins b).val.2.1 (pins b).val.2.2), Fintype (Returns leadEntry pub mac z.val.2.1 z.val.2.2)] :
    (∑ z : Returns (evaluate epochs groups arguments occurrences) pub mac s m, pathWeight z.val.1) =
    ∑ b : Fin k → Bool, ∑ p : Returns (prepareExpansion epochs groups arguments) pub mac (pins b).val.2.1 (pins b).val.2.2,
      pathWeight p.val.1 * ((C b p).product * tallyValue pub mac
        (cellBank pub mac p.val.2.1 p.val.2.2) p.val.2.2 occurrences hd) := by
  rw [evaluate_sum pub mac epochs groups arguments occurrences s m pins]
  apply Finset.sum_congr rfl
  intro b _
  rw [expansion_signed_sum pub mac _ _ epochs groups arguments occurrences hd (choices gen n)
    (mem_choices gen n routines) hf (room b)]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  rw [(C b p).histories]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalOperandLedger

/-! # Native sparse operand subtotals on one fully assigned physical path

The unary operands read the reported use bits. A merged private cell checks its externally
supplied count words against its observed table IDs. Every routed cube vertex contributes
one ID from the actual cube table. Finite orderings retain the physical row order while
counting every routed source once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open Crossing Diagonal Diagonal.CellEntries DiagonalTallyMaterialize DiagonalTallyScatter
open scoped BigOperators Classical

/-- One reported unary bit and its three native address sources. -/
structure UseRead where
  /-- Address of the parameter coordinate. -/
  parameterAddr : ℕ
  /-- Address of the binary place. -/
  placeAddr : ℕ
  /-- Pointer to the bit-address list. -/
  referenceAddr : ℕ
  /-- Address of the delivered and checked use bit. -/
  bitAddr : ℕ
  /-- Value read at the checked use-bit address. -/
  bit : Bool

/-- Runtime addresses for the one-unit operand of a routed packet vertex. -/
structure PacketRead where
  /-- Address filled by the packet table lookup. -/
  idAddr : ℕ
  /-- Address of the constant zero word. -/
  zeroAddr : ℕ
  /-- Address of the reference to the constant-one bit. -/
  referenceAddr : ℕ
  /-- Address of the constant-one bit. -/
  oneAddr : ℕ

/-- A passing sparse cell and its ordered original-site observations. The bank, directory,
reported word addresses and per-site observation lists refer to this one private assignment. -/
structure CellRead (Site : Type*) (U : ℕ) where
  /-- Number of original sites in this physical cell. -/
  count : ℕ
  /-- Ordered site list from the public geometry. -/
  order : Fin count ≃ Site
  /-- Merged directory of boxes, physical wiring and reported count addresses. -/
  directory : CellSparse.Directory
  /-- Fully assigned private and incoming bit bank. -/
  bank : ℕ → Bool
  /-- A count is supplied for every genuine gadget ID. -/
  reportLength : directory.reportedCounts.length = U
  /-- One site's observations of signs and selected table IDs. -/
  observed : Site → List (Bool × Option ℕ)
  /-- The actual checker reads the ordered concatenation of the site observations. -/
  reads : directory.observations bank = some ((List.ofFn order).flatMap observed)
  /-- The actual signed assignment passes the cell checker. -/
  pass : directory.weight bank ≠ 0
  /-- Address of the zero word used by the count descriptors. -/
  zeroAddr : ℕ
  /-- Beginning of the address list for a gadget's count word. -/
  references : Fin U → ℕ

/-- The actual operand for the specified gadget's reported count. -/
def CellRead.operand {Site : Type*} {U : ℕ} (c : CellRead Site U) (H : ℕ) (g : Fin U) : Operand :=
  countOperand H c.zeroAddr (c.references g) c.directory c.bank (g.cast c.reportLength.symm)

/-- A passing private call makes the public operand equal the sum of its actual original
site ID frequencies, without consulting any of the associated field scalar values. -/
theorem CellRead.operand_pair {Site : Type*} [Fintype Site] {U : ℕ} (c : CellRead Site U)
    (H : ℕ) (g : Fin U) :
    (c.operand H g).pair = (H+g.val,∑ v : Site, ((c.observed v).filterMap Prod.snd).count g.val) := by
  have eq := CellSparse.merged_countOperand_pair c.directory c.bank (List.ofFn c.order) c.observed
    c.reads c.pass H c.zeroAddr (c.references g) (g.cast c.reportLength.symm)
  change _ = (H+g.val,_) at eq
  unfold operand
  rw [eq,List.map_ofFn,List.sum_ofFn]
  exact congrArg (Prod.mk (H+g.val)) (c.order.sum_comp (fun v => ((c.observed v).filterMap Prod.snd).count g.val))

variable {n d blocks b h K s D B T H U : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
variable (tags : N.Tables (Entry (Fin H) (Fin U))) (x : Ports bits)
variable (pos : Packet n d blocks → TableEntry n b h K s → Fin U)
variable (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
variable (label : Cell → Label (n+1) d) (team : Fin d → Fin T)
variable (a : Path N cell n d blocks b h K s) (t : Fin T)

/-- The actual three chronological lists of owned sources on the currently chosen
minimizing coordinate. Any public ordering of the same rows is permitted. -/
structure Orders where
  /-- Number of owned unary occurrences. -/
  nUse : ℕ
  /-- Number of owned cells. -/
  nCell : ℕ
  /-- Number of owned packet vertices. -/
  nVertex : ℕ
  /-- Every original power slot processed by this team, once. -/
  uses : Fin nUse ≃ {i // routedPowerOwner tags words label team a i = t}
  /-- Every host cell processed by this team, once. -/
  cells : Fin nCell ≃ {c // pathCellOwner label team a c = t}
  /-- Every physical cube vertex processed by this team, once. -/
  vertices : Fin nVertex ≃ {v // pathOwner label team a (.inr v) = t}

variable (o : Orders tags words label team a t) (uses : PowerSlot (Fin T) (Fin H) B → UseRead)
    (cells : ∀ c : Cell, CellRead {v : N.Site // cell v = c} U)
    (packets : Packet n d blocks × Vertex (n+1) → PacketRead)

/-- Native operand list for this team's three actual source tables. Cell count fields
come directly from the private checker and packet offsets use their exact lookup IDs. -/
noncomputable def operands : List Operand :=
  (List.ofFn fun j => let i := (o.uses j).val
    let z := uses i
    unaryOperand z.parameterAddr z.placeAddr z.referenceAddr z.bitAddr i.2.1.val i.2.2.val z.bit) ++
  (List.ofFn fun j => List.ofFn fun g : Fin U => (cells (o.cells j).val).operand H g).flatten ++
  (List.ofFn fun j => let pv := (o.vertices j).val
    let z := packets pv
    packetOperand H z.idAddr z.zeroAddr z.referenceAddr z.oneAddr (pathPacketID pos a pv).val)

private theorem inc_sum (base coord : ℕ) (xs : List Operand) :
    incrementAt base (base+coord) (xs.map Operand.pair) =
      (xs.map (fun z => if z.pair.1 = coord then z.pair.2 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [incrementAt,ih]

omit [Fintype Cell] [DecidableEq Cell] in
/-- One physical descriptor is consumed per unary slot, per cell and gadget ID,
and per routed cube vertex. -/
theorem operands_length :
    (operands tags pos words label team a t o uses cells packets).length = o.nUse + o.nCell*U + o.nVertex := by
  simp [operands,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.add_assoc]

omit [Fintype Cell] in
/-- Every generated operand addresses one of the H parameter or U scalar coordinates. -/
theorem operands_coordinates (op : Operand)
    (hm : op ∈ operands tags pos words label team a t o uses cells packets) : op.pair.1 < H+U := by
  unfold operands at hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
      rw [unaryOperand_pair]
      exact ((o.uses i).val.2.1.isLt).trans_le (Nat.le_add_right ..)
    · obtain ⟨xs,hx,hy⟩ := List.mem_flatten.mp hm
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      obtain ⟨g,rfl⟩ := List.mem_ofFn.mp hy
      rw [CellRead.operand_pair]
      exact Nat.add_lt_add_left g.isLt H
  · obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hm
    rw [packetOperand_pair]
    exact Nat.add_lt_add_left (pathPacketID pos a (o.vertices v).val).isLt H

/-- Actual descriptors may relocate bit addresses and order cell rows differently.
The resulting subtotal depends only on the permutation of their computed coordinate
and increment pairs, while the native execution uses the real descriptor order. -/
theorem increment_pair_perm {xs ys : List Operand} (perm : (xs.map Operand.pair).Perm (ys.map Operand.pair))
    (base c : ℕ) :
    incrementAt base (base+c) (xs.map Operand.pair) = incrementAt base (base+c) (ys.map Operand.pair) := by
  rw [inc_sum,inc_sum]
  simpa only [List.map_map,Function.comp_def] using
    (perm.map (fun z : ℕ × ℕ => if z.1 = c then z.2 else 0)).sum_eq

/-- Exact native subtotal of a physical team at every parameter or gadget coordinate.
The only value identifications concern original site observations and individually
checked use bits. -/
theorem increment_eq_row (base : ℕ) (j : Fin (H+U))
    (useBit : ∀ i, (uses i).bit = words.localUse (pathEdges slot a) (fun _ p => x p.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v = c}) g,
      (((cells c).observed v).filterMap Prod.snd).count g.val =
        (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g) :
    incrementAt base (base+j.val) ((operands tags pos words label team a t o uses cells packets).map Operand.pair) =
      physicalRow slot tags x pos words label team a t j := by
  rw [inc_sum]
  simp only [operands,List.map_append,List.sum_append,List.map_flatten,List.sum_flatten,List.map_ofFn,
    List.sum_ofFn,Function.comp_def,unaryOperand_pair,packetOperand_pair,CellRead.operand_pair,siteID]
  refine Fin.addCases ?_ ?_ j
  · intro p
    simp only [Fin.val_castAdd,physicalRow,Fin.append_left]
    have beyond (g : Fin U) : H+g.val ≠ p.val := by omega
    simp only [ite_eq_right (beyond _),Finset.sum_const_zero,add_zero]
    rw [routedParameterRow,← o.uses.sum_comp (fun i => routedPower slot tags x words a i.val p)]
    apply Finset.sum_congr rfl
    intro i _
    simp [routedPower,slotPower,Finsupp.single_apply,Fin.ext_iff,useBit]
  · intro g
    simp only [Fin.val_natAdd,physicalRow,Fin.append_right]
    have earlier (p : Fin H) : p.val ≠ H+g.val := by omega
    simp only [ite_eq_right (earlier _),Finset.sum_const_zero,zero_add,Nat.add_right_inj,←Fin.ext_iff,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [pathTally_counts_eq_cells_packets,← o.cells.sum_comp (fun c => pathCellCounts slot tags x a c.val g),
      ← o.vertices.sum_comp (fun v => if pathPacketID pos a v.val = g then 1 else 0)]
    rfl

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalDenseStagePayload

/-!
# Scalar multiplicities in a field-specialized dense crossing

The tag at a retained site is the child table at its reconstructed local
wires. Each new paid box contributes one scalar factor per selected copy,
exactly the population charged to that site's sewn payload. This bound
applies to every assignment of the local inputs of the actual tagged table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Shortening.SeedIntervals Packing PackedHistoryCircuit.Normalized
open scoped BigOperators Classical

variable {Param Gadget : Type*}

private theorem guarded_counter (ok : Prop) [Decidable ok] (g : Gadget) :
    (counters (if ok then (1 : Entry Param Gadget) else 0)).2 g ≤ 0 := by
  split <;> rfl

/-- Every copy contributes at most one occurrence of a fixed scalar
position, including when different addresses use the same position. -/
theorem gadget_product_count_le {n : ℕ} (position : Fin n → Gadget) (g : Gadget) :
    (counters (∏ i, gadget (Param := Param) (position i))).2 g ≤ n := by
  rw [counters_prod (fun i => gadget (Param := Param) (position i)) (fun _ => WithZero.coe_ne_zero),
    counters_passed,Finsupp.finsetSum_apply]
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℕ) := Finset.sum_le_sum fun i _ => by
      simp only [gadget,counters_passed,Finsupp.single_apply]
      split <;> omega
    _ = _ := by simp

/-- The two Boolean guard types have zero scalar count. Each paid tensor
box has count bounded by the number of occurrences of its selected term. -/
theorem profileTags_payloadBound {D m : ℕ} {E : Type*} [Field E] (e : PaidIdentity E D m)
    (position : e.Entry → Gadget) (j : ℕ) (p : Fin e.count → ℕ) (first : Fin D × Bool) :
    PayloadBound (profileTags (Param := Param) e position j p first) (bankUses e j p) := by
  intro v z x g
  rcases v with ⟨⟩ | u | ⟨a,v⟩
  · exact guarded_counter _ g
  · exact guarded_counter _ g
  · exact gadget_product_count_le (n := p a) _ g

namespace DenseReplay

variable {D m k d next exp : ℕ} [NeZero D] {I P B : Type} [Fintype I] [Fintype B]
    {bits : P → ℕ} {Team Param Gadget K E : Type} [Fintype Team] [Fintype Param] [Field K] [Field E]
    {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B next child) (input : ∀ i, Tracked Team Param Gadget exp (child i).pack.layout)
    (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

omit [Field K] in
/-- The unaltered old-site counter bound after parallel joining and
sorting all sparse cable IDs into the interval allocator's order. -/
theorem ordered_payloadBound (payload : ∀ i, (child i).pack.layout.Site → ℕ)
    (old : ∀ i, PayloadBound (input i).tags (payload i)) :
    PayloadBound (ordered s input).tags (fun v => payload v.1 v.2) := by
  have mergedBound : PayloadBound (merged input).tags (fun v => payload v.1 v.2) :=
    fun v _ _ g => old v.1 v.2 _ _ g
  exact mergedBound.stored (Storage.dense (raw child).layout s.slot)

set_option maxHeartbeats 600000 in
/-- For every histogram of the reference-field physical stage, each scalar
count in the actual specialized tagged output is bounded by its particular
retained payload or paid term-copy charge. Different entries may use the same scalar position. -/
theorem stageOutput_payloadBound (q : s.Index e) (payload : ∀ i, (child i).pack.layout.Site → ℕ)
    (old : ∀ i, PayloadBound (input i).tags (payload i)) :
    PayloadBound (stageOutput s input e y hy pos q).tags (s.resultPayload e q payload) := by
  have h := ordered_payloadBound s input payload old
  intro v z x g
  rcases v with v | ⟨a,v⟩
  · dsimp only [stageOutput,roundTags,seedTags,Network.sewTables,Network.cutTables,roundPieces,
      Network.bandTables,Stage.resultPayload,sewnPayload,Sum.elim_inl]
    exact h v _ _ g
  · dsimp only [stageOutput,roundTags,seedTags,Network.sewTables,seedInner,AddressPartition.parallelTables,
      Bundle.exposeTables,Stage.resultPayload,sewnPayload,Sum.elim_inr]
    apply (profileTags_payloadBound (e.specialize y hy) pos (s.matched a) (q a).val (0,false) v _ _ g).trans_eq
    rcases v with v | v | ⟨term,v⟩ <;> rfl

end DenseReplay
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridReportedUse

/-! # Matching the reported use bit to the verifier's actual power word

At its original site, the selected use is read from the designated physical edge.
The equation holds for an unused exponent position as well as a selected one.
This is the value compared by the one-copy sparse unary descriptor, independently
of the number of other powers later hosted in the same public cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse ParseBatch Diagonal.CellEntries VPVNP.BooleanTranscript
open scoped Classical
variable {X W Param Gadget : Type} [Fintype X] [Fintype W] [Fintype Param]
    {s b : ℕ} (c : Circuit (X ⊕ W) s) (weighted : Param × Fin b → W)

/-- The original PowerWords selected bit equals the weight site's actual incident bit
for either value, including zero. -/
theorem power_selected_eq (j : Param × Fin b) (a x) :
    ((BooleanLayout.powerSites (Gadget := Gadget) c weighted).toWords.selected
      (BooleanLayout.weightSite c weighted j) a x ((),j)) =
      a ⟨BooleanLayout.weightEdge c weighted j, Or.inr (BooleanLayout.weightEdge_dst ..)⟩ 0 := by
  have owner : (BooleanLayout.powerSites (Gadget := Gadget) c weighted).site ((),j) =
      BooleanLayout.weightSite c weighted j := rfl
  simp only [PowerSites.toWords,owner,true_and,BooleanLayout.powerTags_at]
  cases hx : a ⟨BooleanLayout.weightEdge c weighted j, Or.inr (BooleanLayout.weightEdge_dst ..)⟩ 0 with
  | false =>
    have hc : counters (1 : Entry Param Gadget) = (0,0) := rfl
    simp [unary,hc]
  | true =>
    have h : Finsupp.single j.1 (2^j.2.val : ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr (Nat.two_pow_pos _).ne'
    simp [unary,h]

/-- A successful one-copy sparse unary guard identifies the reported physical bit with
the actual named use recovered from the tagged source network. -/
theorem reported_selected (report : Param × Fin b → Port) (j : Param × Fin b) (a x) (use : Port → Bool)
    (passing : (verifierRule c weighted BooleanLayout.powerWeight report
      (BooleanLayout.weightSite c weighted j)).passes
        (fun | .inl ⟨e,i⟩ => a e i | .inr ⟨p,i⟩ => x p i) use = true) :
    use (report j) = (BooleanLayout.powerSites (Gadget := Gadget) c weighted).toWords.selected
      (BooleanLayout.weightSite c weighted j) a x ((),j) := by
  rw [power_selected_eq]
  rw [verifierRule_at_weight] at passing
  exact (eq_of_beq passing).symm

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalAssignedGadgetBounds

/-! # Multiplicities on the numbered paths of equation (11.2) -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Assigned

open Crossing Packing _root_.OAI.Computability.BorderVNP.Cube Branch
open scoped BigOperators Classical

set_option synthInstance.maxSize 4000

variable {D n d b h K s exp k size : ℕ} {Team Team' Gadget History Hidden Pin : Type}
    [Fintype Team] [Fintype Team']
    {Port : History → Type} {width : (q : History) → Port q → ℕ}
    (N : (q : History) → Network D (Port q) (width q))
    (packet : ∀ q, PacketPlacement Team n d b h K (N q))
    (tags : ∀ q, Hidden → Tracked Team (PairedParameters k size) Gadget exp (N q))
    (pin : Pin → ∀ q, Ports (width q)) (pos : TableEntry n b h K s → Gadget)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (teams : Team ≃ Team')

/-- The scalar word read at any numbered, fully assigned term is bounded
by the expanded payload of that same stored history and the vertices of its
own cube packets. The fine hidden choice changes the values within these
records, while the bound accounts for every original scalar use. -/
theorem numbered_counts_le (payload : ∀ q, (N q).Site → ℕ)
    (bound : ∀ q z, PayloadBound (tags q z).tags (payload q))
    (i : Pin) (a : Path N packet tags pin pos i) (g : Gadget) :
    (∑ t, (numbered N packet tags pin pos ord teams i a).counts t g) ≤
      (∑ v, payload a.1 v) + Fintype.card (Packet n d (packet a.1).blocks × Vertex (n+1)) := by
  rw [numbered,Tally.sum_renumber_counts]
  let p := packet a.1
  let t := tags a.1 a.2.1
  let run := a.2.2.val
  exact Physical.pathTally_count_le p.slot t.tags (pin i a.1) (fun _ => pos) t.words
    p.label (p.team run.2.2.2.1) (bound a.1 a.2.1) run g

end Diagonal.CellEntries.Assigned

end BorderVNP
end Computability
end OAI

end
