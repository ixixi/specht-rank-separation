module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0223
public import OAI.Computability.BorderVNP.PlaneProof.S0174
public import OAI.Computability.BorderVNP.PlaneProof.S0182
public import OAI.Computability.BorderVNP.PlaneProof.S0215
public import OAI.Computability.BorderVNP.PlaneProof.S0208
public import OAI.Computability.BorderVNP.PlaneProof.S0224
public import OAI.Computability.BorderVNP.PlaneProof.S0105
public import OAI.Computability.BorderVNP.PlaneProof.S0194
public import OAI.Computability.BorderVNP.PlaneProof.S0184

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TransmissionJointLiteral

/-! # Joint placement of self-reading program, wide advice and private site descriptions

The processor's existing startup parser fixes every bit through the distributed advice
position. The remaining space up to the reserved half-tail carries two public stripes.
The half-tail contains only the concatenated original private site descriptions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamTapeHandoff RoutingISA RoutingISA.Pins
open Packing.Directory

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)

/-- The start of the free part of a complete processor literal, immediately following
the single fixed advice bit. -/
noncomputable def freeStart (r w n : ℕ) := adviceOffset P lib r w n+1

/-- The fixed processor's prefix (including its code) consumes this many physical
positions before the free bits are assigned. -/
theorem freeStart_eq (n : ℕ) :
    freeStart P lib r w n =
      entryLiteral (TeamSite.Processor.machine P lib) (w+1) n (prefixCapacity r k reg w n+1) := by
  simp only [freeStart,adviceOffset,entryLiteral,Nat.add_assoc]

variable (S : SiteData R r reg k w a)

/-- The complete physical row presents exactly the fixed startup fields followed by
all free bits. The split uses the machine's program encoding and actual parser widths. -/
theorem literal_split (link n e : ℕ) (fit : Fits P lib r w a R link n e) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    let G := wiring P lib S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    ∃ pref : List Bool, pref.length = freeStart P lib r w n ∧ F.literal j = pref ++ List.ofFn (S.free u j) := by
  intro G F
  let pr := TeamSite.Processor.machine P lib
  let stride := entryStride pr (w+1) n (prefixCapacity r k reg w n+1+a) R link
  let interior := Wires.innerWidth r reg w e (w+1)
  let control := sitePrefix (S.publicWords u) S.block S.limit S.burst (S.start P u) j e n
  let first := programPrefix pr ++ TeamTapeInput.parameters (TeamTapeInput.digits n stride)
    (TeamTapeInput.digits n interior) ++ TeamTapeInput.Entry.setupBits (w+1) n (j.val*stride) (2^e)
  let cap := prefixCapacity r k reg w n
  refine ⟨first ++ control ++ List.replicate (cap-control.length) false ++ [S.advice u j], ?_, ?_⟩
  · have hc : control.length ≤ cap := sitePrefix_length_le ..
    simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil,first,
      TeamTapeInput.length_parameters,length_setupBits,freeStart,adviceOffset]
    dsimp only [cap,pr] at *
    unfold cutWidth
    omega
  · change programPrefix pr ++ List.ofFn (cutTail n stride interior
      (entryTail (w+1) n (j.val*stride) (2^e) (S.siteBits P n e u j))) = _
    rw [ofFn_cutTail,ofFn_entryTail,SiteData.siteBits,ofFn_payloadBits]
    simp only [first,control,cap,payload,List.append_assoc]

/-- An absolute offset within the free suffix is read back from exactly that bit
of the source function in the processor's wired literal. -/
theorem literal_free_get (link n e : ℕ) (fit : Fits P lib r w a R link n e)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (ibase hbase starbase : ℕ) (z : Fin a) :
    let F := (wiring P lib S d link n e fit).processorFields u pin ext ibase hbase starbase
    (F.literal j)[freeStart P lib r w n+z.val]? = some (S.free u j z) := by
  intro F
  obtain ⟨pref,hl,eq⟩ := literal_split P lib S link n e fit u j pin ext ibase hbase starbase
  calc
    _ = (pref ++ List.ofFn (S.free u j))[freeStart P lib r w n+z.val]? :=
      congrArg (fun xs : List Bool => xs[freeStart P lib r w n+z.val]?) eq
    _ = _ := by
      rw [← hl, List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
      simp

/-- Optional boot stripe before the shared geometry stripe. Its entries and the geometry
payload are serialized in row-major processor order. Each stripe is zero-padded. -/
def jointHead (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : List Bool)
    (proc addr : ℕ) : Bool :=
  let piece (s : GeometryAdvice.Stripe) (xs : List Bool) :=
    if s.offset ≤ addr ∧ addr < s.offset+s.width then xs[proc*s.width+(addr-s.offset)]?.getD false
    else false
  if addr < geom.offset then piece boot bootBits else piece geom geomBits

/-- Pin the two advice stripes, H*, and every original site description at once.
The supplied site control data fixes only the native startup arguments and registers.
The free and distributed advice bits of the result are determined by the packets. -/
def SiteData.joint (S : SiteData R r reg k w a) (D : Packing.Directory.Layout)
    (start : ℕ) (pack : Fin (R+1) → ReferencePacket w d) (boot geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool) :
    SiteData R r reg k w a :=
  { S.withPacket pack with
    free := fun u p z =>
      D.literalBit (fun _ => jointHead boot geom (bootBits u) (geomBits u)) strings u.val p.val (start+z.val) }

/-- Reads in the reserved tail do not depend on the head's public packet. -/
theorem literalBit_tail (D : Packing.Directory.Layout) (head other : ℕ → ℕ → ℕ → Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (team proc addr : ℕ)
    (h : D.literal-D.literal/2 ≤ addr) :
    D.literalBit head strings team proc addr = D.literalBit other strings team proc addr := by
  simp only [Layout.literalBit,ite_eq_right (not_lt_of_ge h)]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteProcessorLoopBurst

/-! # The physical burst prefix of a field-valued callback

The consecutive read words, old-value guesses, emitted record pairs and clocks
are those of the original guarded burst. The field accumulator reaches the
private loader without changing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP BurstRAM RAMTape TeamSite TeamSite.Work TeamPrivateFragment
open RAMSerialization (WordRecord)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0191 (rename_acc)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0100 (callback)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0118 (burstClock)

variable {Q Γ : Type} {p r k a m g w H : ℕ} {F : Type*} [Field F] [Fintype F] {hw : 2 ≤ w+1}
variable {rs : List (WordRecord (w+1))}

omit [Field F] in
private theorem rows_acc {K R : Type} (addr len : Fin r) (ports : TeamBurstCallbackSetup.Port r → K)
    (label : TeamBurstCallback.State addr len → R) (resume : R) (z : TeamBurstCallback.State addr len) (acc : F) :
    (TeamBurstCallback.rows addr len ports label resume z).rename id (fun q => (q,Fintype.equivFin F acc)) =
    TeamBurstCallback.rows addr len ports (fun q => (label q,Fintype.equivFin F acc)) (resume,Fintype.equivFin F acc) z := by
  cases z with
  | setup u | entry u =>
    simp only [TeamBurstCallback.rows,rename_acc]
    congr 1
    funext z
    cases z <;> rfl
  | loop q =>
    cases q with
    | test =>
      simp only [TeamBurstCallback.rows,TeamBurstProbe.rows,StackOp.rename,id_eq]
      congr 1
      funext b
      cases b <;> rfl
    | guess u =>
      simp only [TeamBurstCallback.rows,TeamBurstProbe.rows,rename_acc]
      congr 1
      funext z
      cases z <;> rfl
    | emit u | finish u =>
      simp only [TeamBurstCallback.rows,TeamBurstProbe.rows,rename_acc]
      congr 1
      funext z
      cases z <;> rfl

/-- A valid physical burst produces the exact record suffix, fills the private
input in chronological order, and retains every clock and architectural port.
Its last transition already enters the real private loader. -/
theorem burst_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (acc : F) (sg : Option Bool) (j : Fin a) (addr len : Fin r) (pc : Fin p)
    {s : Stacks (Port r k (m*g))} (h : Ready hw H rs s) (start length tick cap : Word w)
    (address : s (isa (.reg addr)) = wordBits start) (count : s (isa (.reg len)) = wordBits length)
    (stamp : s (.clock .stamp) = wordBits tick) (maxBurst : s (.clock .maxBurst) = wordBits cap)
    (legal : length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)
    (free : rs.length+2*length.val ≤ 4*H) (vs : List (Word w)) (hv : vs.length = length.val) (suffix : List Bool) :
    ∃ t out, t ≤ 1 + TeamBurstCallback.entryCost w length.val + TeamBurstProbe.loopTime w length.val 0 ∧
      StackRuns (replay (loopCode P lib weights)) t
        ((.clock sg (.exit (.callback (.call j addr len pc))),Fintype.equivFin F acc), TeamBurstProbe.choices vs++suffix) s
        ((.privateCall sg j pc (.load .start),Fintype.equivFin F acc),suffix) out ∧
      Bank hw H (rs++TeamBurstProbe.records start tick vs) (TeamPrivateCall.inputBits vs) out ∧
      out ∘ Port.clock = s ∘ Port.clock := by
  let label := fun z => (Loop.Label.burst (P := P) (Q := Q) (m := m) (g := g) sg j addr len pc z,Fintype.equivFin F acc)
  let resume := (Loop.Label.privateCall (P := P) (Q := Q) (m := m) (g := g) sg j pc (.load .start),Fintype.equivFin F acc)
  let base := s ∘ Loop.burstPort
  have ready := h.burstReady addr len address count stamp maxBurst
  obtain ⟨t,u,ht,run,step,raw,marks,width,saved,regs,st,cap',guard,high⟩ :=
    TeamBurstCallback.replay_callback (loopCode P lib weights) Loop.burstPort Loop.burstPort_injective label resume
      (fun z => by simp only [loopCode,FieldStack.productCode,label,loopFactor,Equiv.symm_apply_apply,mul_one,Loop.code]
                   exact rows_acc ..) s ready legal free vs hv suffix
  rw [installStacks_eq Loop.burstPort_injective s base (fun _ => rfl), installBurst] at run
  have first : StackRuns (replay (loopCode P lib weights)) 1
      ((.clock sg (.exit (.callback (.call j addr len pc))),Fintype.equivFin F acc), TeamBurstProbe.choices vs++suffix) s
      (label (TeamBurstCallback.start addr len),TeamBurstProbe.choices vs++suffix) s := by
    apply StackRuns.cons _ (StackRuns.nil ..)
    exact .goto (by simp [replay,loopCode,FieldStack.productCode,Loop.code,loopFactor,callback,label,StackOp.rename])
  refine ⟨_,_,by omega,first.trans run,?_,burstClock s u regs st cap'⟩
  refine ⟨?_,step.scratch,step.lifted,step.buffer,step.fields,?_,
    raw.trans (TeamBurstProbe.bytes_eq_inputBits _),h.temp,h.tracks⟩
  · intro i
    cases i with
    | address => rw [show withBurst s u (probe (.operand .address)) = _ from step.address, length_wordBits]
    | tick => rw [show withBurst s u (probe (.operand .tick)) = _ from step.time, length_wordBits]
    | before => rw [show withBurst s u (probe (.operand .before)) = [] from step.before]; simp
    | after => rw [show withBurst s u (probe (.operand .after)) = [] from step.after]; simp
  · intro aux
    cases aux with
    | reverse => change (u (.step .privateReverse)).length ≤ w; rw [show u (.step .privateReverse) = [] from step.bytes]; simp
    | marks => change (u (.step .marks)).length ≤ w; simp [marks]
    | width => change (u (.step .width)).length ≤ w; simp [width]
    | saved => change (u (.step .saved)).length ≤ w; simp [saved]
    | high => change (u .high).length ≤ w; simp [high]
    | guard i =>
      change (u (.guard i)).length ≤ w; rw [guard]
      cases i with
      | length => change (s (isa (.reg len))).length ≤ w; simp [count]
      | address => exact h.aux (.guard .address)
      | cap => exact h.aux (.guard .cap)
      | _ => exact Nat.zero_le _

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteProcessorRowSupply

/-! # Complete physical processor models for all branch supplies

Every infinite supply determines a finite physical prefix. It either rejects before
reaching a consistent typed block, or is the exact bit spelling of a genuine native
row. Its outgoing frame and physical sorter still test their arbitrary proposed bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape RAMSerialization TeamPrivateFragment Layout TeamTapeHandoff TeamLocalClock
open TeamSiteChoices TeamSiteEvents SupplyRun RAMTape.PublicExprMachine

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

private theorem model_cast {bits sg pass pass' T T'} (h : X.Model bits sg pass T)
    (he : pass ↔ pass') (ht : T ≤ T') : X.Model bits sg pass' T' := by
  have h' := propext he
  subst pass'
  obtain ⟨t,time,q,out,b,rest⟩ := h
  exact ⟨t,time.trans_le ht,q,out,b,rest⟩

/-- A genuine typed endpoint row has the full physical model, whether live or propagated. -/
theorem Context.forward (fuel : ℕ) (es : List (TeamRAM.Event w)) (out : Frame w r)
    (cert : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out) :
    X.Model (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es)
      (X.cost (nativeCost w m g fuel es) es) := by
  cases hf : X.frame with
  | live pc regs elapsed => exact X.forward_live fuel pc elapsed regs hf cert
  | accepted elapsed =>
    rw [hf] at cert
    obtain ⟨rfl,safe,rfl⟩ := cert
    apply model_cast X (X.halted_model elapsed hf)
    · cases h : X.last <;> simp [Endpoint.haltValid,Context.guard,h,safe,Frame.halted]
    · unfold Context.cost Budget.endpoint; omega

/-- One of the two genuine alternatives for a physical branch supply. -/
def Context.Supplied (fuel : ℕ) (u : Supply) : Prop :=
  (∃ bits sg clock, Prefix u bits ∧ X.Model bits sg False clock) ∨
  ∃ es out, Prefix u (chunkBits es) ∧ EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out ∧
    X.Model (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es)
      (X.cost (nativeCost w m g fuel es) es)

private theorem invalid (bits : List Bool) (q : Endpoint.Label P Q m g) {t out}
    (hr : StackRuns (replay (Endpoint.code P lib)) t (.startup X.last (Startup.entry p r),bits)
      (X.base ∘ endpoint) (q,[]) out)
    (bad : Endpoint.code P lib q = .halt false) (away : ∀ sg, q ≠ .done sg) :
    X.Model bits none False (X.preludeTicks+t+1) := by
  have pre := replay_segment X.prelude bits
  have endRun := endpoint_replay P lib hr X.base rfl
  have eq : code P lib (.block q) = .halt false := by
    cases q with
    | done sg => exact (away sg rfl).elim
    | _ => simp only [code,bad,StackOp.rename]
  exact ⟨_,by omega,_,_,false,pre.trans endRun,eq,by simp,fun z => by simp [Checked],by simp⟩

private theorem invalidStartup (fuel : ℕ) (u : Supply) (bad : Startup.result p X.frame X.limit = .reject) :
    X.Supplied fuel u := by
  obtain ⟨t,_,pre⟩ := Endpoint.predecessor_run P lib X.last X.fits X.pub X.frame X.block X.limit X.cap
    [] [] (X.base ∘ endpoint) (by simpa only [List.append_nil,Function.comp_assoc] using X.startup)
  rw [bad] at pre
  exact Or.inl ⟨[],none,_,prefix_nil _,invalid X [] .invalid pre rfl (by simp)⟩

private theorem suppliedLive (fuel : ℕ) (bound : ∀ j vs, vs.length ≤ X.cap.val →
    (lib j).bounded fuel (vs : List (Word w))) (u : Supply)
    (s : TeamOpcode.State w p r) (elapsed : Word w)
    (frame : X.frame = .live (packed w s.pc.val) s.reg elapsed) (safe : elapsed ≤ X.limit) :
    X.Supplied fuel u := by
  let c := X.window elapsed
  let base := X.loopBank s elapsed
  have safety := X.windowSafe elapsed safe
  obtain ⟨es,z,fin,v,h⟩ := exists_run P X.pub lib fuel s c u safety bound
  have ch := h.chunk
  have stopped := h.stopped
  have pre := h.prefix
  have finish (out : Frame w r) (cert : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out) :
      X.Supplied fuel u := Or.inr ⟨es,out,pre,cert,X.forward fuel es out cert⟩
  cases v with
  | accepted =>
    have guard : exit P X.pub z fin = .accepted := by cases stopped; assumption
    have hb := noncallback_bank P X.pub z fin (fun _ => by simp [guard])
    apply finish (.accepted fin.elapsed)
    rw [frame]
    exact ⟨safe,s.pc,z,fin,rfl,ch,Or.inl ⟨Prod.ext guard hb,rfl⟩⟩
  | handoff =>
    have guard : exit P X.pub z fin = .handoff z.pc := by cases stopped; assumption
    have hb := noncallback_bank P X.pub z fin (fun _ => by simp [guard])
    apply finish (.live (packed w z.pc.val) z.reg fin.elapsed)
    rw [frame]
    exact ⟨safe,s.pc,z,fin,rfl,ch,Or.inr ⟨Prod.ext guard hb,rfl⟩⟩
  | reject =>
    obtain ⟨t,q,b,_,run,bad,_⟩ := h.replay P X.pub lib fuel (some false) X.initial base []
      safety (X.loopBank_clock ..) (X.loopBank_work ..) X.space
    rw [List.append_nil] at run
    obtain ⟨time,_,z',out,hend,halt,away,_⟩ := Endpoint.live_reject P lib X.last X.fits X.pub s
      X.block X.limit elapsed X.cap safe [] (chunkBits es) [] (X.base ∘ endpoint)
      (by simpa only [List.append_nil,Function.comp_assoc,frame] using X.startup) t q b run bad.1 bad.2
    exact Or.inl ⟨chunkBits es,none,_,pre,invalid X _ z' hend halt away⟩

/-- Complete supply interpretation for arbitrary typed predecessor frames, including
word-PC values outside the fixed instruction table and already halted predecessors. -/
theorem Context.supply (fuel : ℕ) (bound : ∀ j vs, vs.length ≤ X.cap.val →
    (lib j).bounded fuel (vs : List (Word w))) (u : Supply) : X.Supplied fuel u := by
  by_cases safe : X.frame.elapsed ≤ X.limit
  · cases hf : X.frame with
    | live word regs elapsed =>
      have ok : elapsed ≤ X.limit := by simpa only [hf,Frame.elapsed] using safe
      by_cases valid : word.val < p
      · let pc : Fin p := ⟨word.val,valid⟩
        have eq : packed w pc.val = word := Fin.ext (packed_val word.isLt)
        exact suppliedLive X fuel bound u ⟨pc,regs⟩ elapsed (by simpa only [eq] using hf) ok
      · apply invalidStartup X fuel u
        simp [Startup.result,hf,Frame.elapsed,ok,(TeamLocalClockPC.lookup_reject_iff ..).mpr (Nat.le_of_not_gt valid)]
    | accepted elapsed =>
      have ok : elapsed ≤ X.limit := by simpa only [hf,Frame.elapsed] using safe
      have cert : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame [] (.accepted elapsed) := by
        rw [hf]; exact ⟨rfl,ok,rfl⟩
      exact Or.inr ⟨[],.accepted elapsed,prefix_nil _,cert,X.forward fuel [] _ cert⟩
  · apply invalidStartup X fuel u
    simp [Startup.result,safe]

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamContractionSignedSum

/-! # Integer readout after the checked row dictionary -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP TeamSite TeamSiteConsistency TeamSiteEvents UniversalMachine TeamContraction.Wires Filter
open scoped Classical

variable {p regs k a m g : ℕ} {Q Γ : Type} [Fintype Q]

/-- The fixed compiled program has the true native signed value whenever the concrete
row replay dictionary holds. Its one compilation threshold is independent of the
wire layout, geometry, team size and machine inputs. -/
theorem eventually_value_of_rows (P : TeamOpcode.Program p regs k a) (lib : Fin a → Macro Q Γ m g) :
    ∀ᶠ n : ℕ in atTop, ∀ (R teams t d link inner e w : ℕ) (M : Setup teams w p regs k a e)
      (G : Wiring R teams t d link inner n (Edge teams regs w e (w+1))),
      M.program = P → G.program = programPrefix (Processor.machine P lib) →
      ∀ pin ext team fuel, M.lib = macros lib fuel → max 1 (fuel-1) ≤ M.privateClock →
      RowDictionary M G lib pin ext team → G.value pin ext team = nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  filter_upwards [eventually_processor_witnesses P lib] with n compiled
  intro R teams t d link inner e w M G program header pin ext team fuel library clock dictionary
  subst P
  have b := dictionary.bijection fuel library clock
  have signed := compiled R teams t d link inner (Edge teams regs w e (w+1)) G header pin ext team
  refine signed.trans (Eq.trans ?_ b.sum_eq_native)
  apply Finset.sum_congr
  · ext s; simp only [Finset.mem_univ]
  · intro s _; rfl

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionSiteRowContext

/-! # The signed processor row installed on each physical contraction tape

The prepared row is obtained by executing the fixed parser and frame cutters from
the literal word, exterior pins and shared interior bits. Its primary sorting lane
contains the real time-zero records for its local portion of RAM initialization.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RAMTape TeamTapeHandoff TeamSite TeamSite.Processor

variable {pc reg k routines m g R r w a n e : ℕ} {Q Γ : Type}
variable {P : TeamOpcode.Program pc reg k routines} {lib : Fin routines → Macro Q Γ m g}

/-- Field-by-field identification of a physical processor context with the owner,
the fixed team parameters, and the interior assignment of the actual contraction. -/
structure RowInstalled (S : SiteData R r reg k w a) (u : Fin (R+1)) (j : Fin r)
    (int : Wires.Edge r reg w e (w+1) → Bool) (f : Frame w reg)
    (raw data : List Bool) (address : ℕ)
    (X : Row.Context P lib n (Nat.clog 2 r) e w) : Prop where
  rawEq : X.raw = raw
  lastEq : X.last = last j
  frameEq : X.frame = f
  pubEq : X.pub = S.publicWords u
  blockEq : X.block = S.block
  limitEq : X.limit = S.limit
  capEq : X.cap = S.burst
  primaryEq : X.primary = Wires.primary j
  secondaryEq : X.secondary = Wires.secondary j
  fieldsEq : X.fields = (Wires.edgeEquiv int).2
  initialEq : X.initial = TeamTapeInputEmit.records (w+1) address data
  outgoing : X.base .outgoing = egress int j
  dataWithin : data.length ≤ n
  preludeBound : X.preludeTicks ≤ preludeTime (entryBudget w n e data.length) reg k w (last j)

variable {S : SiteData R r reg k w a} {u : Fin (R+1)} {j : Fin r}
    {int : Wires.Edge r reg w e (w+1) → Bool} {f : Frame w reg}
    {raw data : List Bool} {address : ℕ} {X : Row.Context P lib n (Nat.clog 2 r) e w}

/-- Parser and frame extraction consume at most the prefix budget used by the uniform
row clock. -/
theorem RowInstalled.prefix_le (h : RowInstalled S u j int f raw data address X) :
    X.preludeTicks ≤ Budget.inputCost n w (2^e) data.length + Budget.prefixCost reg k w X.last := by
  rw [h.lastEq]
  have pre := h.preludeBound
  unfold preludeTime entryBudget at pre
  unfold Budget.inputCost Budget.prefixCost
  omega

/-- Bound the complete local physical path using this actual initialization length,
real owner role and runtime record count. -/
theorem RowInstalled.cost_le (h : RowInstalled S u j int f raw data address X)
    (body : ℕ) (es : List (TeamRAM.Event w)) :
    X.cost body es ≤ Budget.total reg k n (Nat.clog 2 r) e w data.length body
      (X.slots es).length (last j) := by
  have pre := h.preludeBound
  unfold preludeTime entryBudget at pre
  unfold Row.Context.cost Budget.total Budget.inputCost Budget.prefixCost
  omega

/-- The first optional padded sorter block cannot coincide with its real owner. -/
private theorem secondary_ne (j : Fin r) (v : Word (Nat.clog 2 r))
    (h : Wires.secondary j = some v) : v ≠ Wires.primary j := by
  unfold Wires.secondary at h
  split at h
  · cases h
    intro eq
    have val := congrArg Fin.val eq
    change j.val+r = j.val at val
    have bound := j.isLt
    omega
  · contradiction

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
/-- Construction of the row context from the genuine fixed input tape, including
all input registers, the signed-loop bank and both actual sorting lanes. A sender
can supply any candidate output bits. The typed incoming frame names its bits. -/
theorem siteRowContextWith (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg k routines)
    (lib : Fin routines → Macro Q Γ m g) (S : SiteData R r reg k w a)
    (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e)
    (hw : 0 < w) (hB : 2^e ≤ n) (hD : Nat.clog 2 r ≤ n) (hW : w+1 ≤ n)
    (hL : TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n)
    (capacity : 2^Nat.clog 2 r*2^e < 2^(w+1)) (pcs : pc ≤ 2^w)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) (f : Frame w reg) (incoming : f.bits = ingress (S.start P u) int j) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    let data := F.row j
    let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
    let address := j.val*stride
    let raw := List.ofFn (G.word pin ext int u j)
    2*(address+data.length) ≤ 2^(w+1) → 2*data.length+2*S.block.val ≤ 4*2^e →
    ∃ X : Row.Context P lib n (Nat.clog 2 r) e w, RowInstalled S u j int f raw data address X := by
  intro G F data stride address raw room space
  have initSpace : 2*data.length ≤ 4*2^e := by omega
  obtain ⟨t,bank,clock,parsed,startup,work,route,sent,payload,_⟩ :=
    sitePreludeWith physical P lib S d link n e fit hw hB u j pin ext int ibase hbase starbase room initSpace
  let X : Row.Context P lib n (Nat.clog 2 r) e w := {
    raw := raw
    base := bank
    last := last j
    preludeTicks := t
    prelude := parsed
    pub := S.publicWords u
    block := S.block
    limit := S.limit
    cap := S.burst
    frame := f
    startup := by rw [incoming]; exact startup
    payload := payload
    fields := (Wires.edgeEquiv int).2
    primary := Wires.primary j
    secondary := Wires.secondary j
    distinct := secondary_ne j
    initial := TeamTapeInputEmit.records (w+1) address data
    hw₂ := by omega
    capacity := capacity
    hd := hD
    hw := hW
    hB := hB
    hL := hL
    work := work
    space := by simpa only [TeamTapeInputEmit.length_records] using space
    fits := pcs
    route := route }
  have len := congrArg List.length (wordEqWith physical P S d link n e fit u j pin ext int ibase hbase starbase)
  change raw.length = (data ++ ownerStream int j ++ _).length at len
  have width : raw.length = n := List.length_ofFn
  simp only [List.length_append,width] at len
  exact ⟨X, rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,sent,by omega,clock⟩

variable [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

set_option maxRecDepth 3000 in
/-- The signed physical processor instance, using its own universal program prefix. -/
theorem siteRowContext (d link n e : ℕ) (fit : Fits P lib r w a R link n e)
    (hw : 0 < w) (hB : 2^e ≤ n) (hD : Nat.clog 2 r ≤ n) (hW : w+1 ≤ n)
    (hL : TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n)
    (capacity : 2^Nat.clog 2 r*2^e < 2^(w+1)) (pcs : pc ≤ 2^w)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) (f : Frame w reg) (incoming : f.bits = ingress (S.start P u) int j) :
    let G := wiring P lib S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    let data := F.row j
    let stride := entryStride (Processor.machine P lib) (w+1) n (prefixCapacity r k reg w n+1+a) R link
    let address := j.val*stride
    let raw := List.ofFn (G.word pin ext int u j)
    2*(address+data.length) ≤ 2^(w+1) → 2*data.length+2*S.block.val ≤ 4*2^e →
    ∃ X : Row.Context P lib n (Nat.clog 2 r) e w, RowInstalled S u j int f raw data address X := siteRowContextWith (Processor.machine P lib) P lib S d link n e fit hw hB hD hW hL
    capacity pcs u j pin ext int ibase hbase starbase f incoming

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedInstalled

/-! # The timed processor on its real wired slot input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM RAMTape UniversalMachine Filter
open TeamContraction TeamContraction.ProcessorSlots TeamTapeHandoff

variable {pc reg k routines m g R r w a : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) (mark : Fin routines → Γ)
local notation "physical" => machine P lib mark
local notation "body" => code P lib mark
local notation "input" => Layout.input (r := reg) (k := k) (d := (m+1)*g)

/-- The coefficient program compiled before the length and physical data are chosen
uses the true n^25 template and the remaining independently measured processor fuel. -/
theorem physical_value :
    ∀ᶠ n : ℕ in atTop, ∀ payload : List Bool, let raw := programPrefix physical ++ payload
      raw.length = n → signedCount raw.get =
        TeamStack.paths body (negative P) (n^36-TeamClocked.prepSteps 25 n)
          (.site Processor.start) (TrustedClock.installed input raw) :=
  TrustedClock.eventually_value input body (negative P) (.site Processor.start)

/-- The actual wire row, including the program's own description, supplies the complete
native prelude and reaches the first endpoint instruction with the same register, memory,
frame and sorting data as the ordinary site. Its private timer was constructed from
the length of this row, before any untrusted data or call was read. -/
theorem wired_start (S : SiteData R r reg k w a) (d link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (hw : 0 < w) (hH : 2^e ≤ n)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Wires.Edge r reg w e (w+1) → Bool) (ib hb sb : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ib hb sb
    let data := F.row j
    let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
    let base := j.val*stride
    let raw := List.ofFn (G.word pin ext int u j)
    let start := Label.site (P := P) (Q := Q) (m := m) (g := g) Processor.start
    2*(base+data.length) ≤ 2^(w+1) → 2*data.length ≤ 4*(2^e) →
    ∃ ticks bank, ticks ≤ Processor.preludeTime (entryBudget w n e data.length) reg k w (last j) ∧
      let physicalBank := installStacks TeamClocked.Port.user (TrustedClock.installed input raw) bank
      StackRuns (TrustedClock.code input body start) (TeamClocked.prepSteps 25 n+ticks)
        (.inl (TeamClocked.startup input 25).body.entry) (StackCompiler.labeledInput (.user input) raw)
        (.inr (.site (Processor.beginBlock (last j)))) physicalBank ∧
      MeterReady physicalBank (n^25) ∧ physicalBank ∘ TeamClocked.Port.user = bank ∧
      bank ∘ Processor.endpoint ∘ Endpoint.startup = TeamLocalClock.Startup.input
        (S.publicWords u) S.block S.limit S.burst (ingress (S.start P u) int j) ∧
      Work.Ready (by omega : 2 ≤ w+1) (2^e) (TeamTapeInputEmit.records (w+1) base data) (bank ∘ Layout.site) ∧
      Processor.RouteReady n (Wires.edgeEquiv int).2 (Wires.primary j) (Wires.secondary j) bank ∧
      bank .outgoing = egress int j ∧ bank .payload = [] ∧ bank .tmp = [] := by
  intro G F data stride base raw start room capacity
  obtain ⟨t,b,bound,pre,args,work,route,out,buffer,tmp⟩ :=
    sitePreludeWith physical P (fun j => extend (lib j) (mark j)) S d link n e fit hw hH u j pin ext int ib hb sb room capacity
  have earlier : ¬ TrustedClock.afterStartup P (Processor.beginBlock (Q := Q) (m := m+1) (g := g) (last j)) := by
    change ¬ False; exact not_false
  have inside := prelude_run P lib mark raw pre earlier
  let origin := TrustedClock.installed input raw
  have lift := inside.lift id Function.injective_id Sum.inr origin (target := TrustedClock.code input body start)
    (fun _ _ => rfl)
  have eqs (s : Stacks (TeamClocked.Port (Layout.Port reg k ((m+1)*g)))) : installStacks id origin s = s := by
    funext p; exact installStacks_at Function.injective_id origin s p
  simp only [eqs] at lift
  have run := (TrustedClock.prepare input body start raw).trans lift
  have len : raw.length = n := List.length_ofFn
  rw [len] at run
  have ready := (installed_ready (reg := reg) (k := k) (m := m) (g := g) raw).install b
  rw [len] at ready
  exact ⟨t,b,bound,run,ready,funext fun p => installStacks_at (fun _ _ => TeamClocked.Port.user.inj) origin b p,
    args,work,route,out,buffer,tmp⟩

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyPacketBank

/-! # Addressing the actual selector, antipodal ends and directed cube edges

Every packet has a fixed slot for its selector, a rectangle for the two kinds of
demand endpoints, and a rectangle for directed edges. Unused slots in the latter
are skipped by the lookup. Their contents are immaterial to the result.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Tally

open VPVNP.MotifBase VPVNP.RAMSerialization

/-- Little-endian integer code of a cube corner's binary coordinate tuple. -/
def vertexOrder (a : ℕ) : Vertex a ≃ Fin (Fintype.card (Vertex a)) :=
  (finFunctionFinEquiv : (Fin a → Fin 2) ≃ Fin (2^a)).trans (finCongr (by simp [Vertex]))

/-- Consecutive directed edges at one corner, ordered by their direction. -/
def edgeOrder (a : ℕ) : Edge a ≃ Fin (Fintype.card (Edge a)) :=
  ((vertexOrder a).prodCongr (Equiv.refl _)).trans
    (finProdFinEquiv.trans (finCongr (by simp [Edge])))

/-- Consecutive source and destination endpoint slots at each antipodal pair. -/
def endOrder (n : ℕ) : Ends n ≃ Fin (Fintype.card (Ends n)) :=
  ((vertexOrder n).prodCongr finTwoEquiv.symm).trans
    (finProdFinEquiv.trans (finCongr (by simp [Ends])))

/-- Copy number followed by the radix edge code of the ordered sequence in the selector. -/
def selectorOrder (n K h : ℕ) : Selector n K h ≃ Fin (Fintype.card (Selector n K h)) :=
  let tuple := (Equiv.piCongrRight fun _ : Fin h => edgeOrder (n+1)).trans finFunctionFinEquiv
  ((Equiv.refl (Fin K)).prodCongr tuple).trans
    (finProdFinEquiv.trans (finCongr (by simp [Selector])))

theorem edgeOrder_val (a : ℕ) (e : Edge a) :
    (edgeOrder a e).val = e.2.val+a*(vertexOrder a e.1).val := rfl

theorem endOrder_val (n : ℕ) (e : Ends n) :
    (endOrder n e).val = e.2.toNat+2*(vertexOrder n e.1).val := by
  cases e with
  | mk v b => cases b <;> rfl

variable {n b h K s D : ℕ}

/-- Per-edge public reservation for every possible selected term. -/
theorem supplyWidth_le (u : Selector n K h) (e : Edge (n+1)) (s : ℕ) :
    payload (onEdge s) u.2 e ≤ h*s := by
  unfold payload
  calc
    _ ≤ ∑ _ : Fin h, s := Finset.sum_le_sum fun _ _ => by unfold onEdge; split <;> omega
    _ = _ := by simp

/-- Width of the single physical selector field. -/
def selectorWidth (n K h : ℕ) : ℕ := Nat.clog 2 (Fintype.card (Selector n K h))

/-- Relative word address of one bit in a local demand endpoint. -/
def demandOffset (n b h K : ℕ) (e : Ends n) (j : Fin (h*b)) : ℕ :=
  selectorWidth n K h+(endOrder n e).val*(h*b)+j.val

/-- First supply word after the entire demand rectangle. -/
def supplyBase (n b h K : ℕ) : ℕ := selectorWidth n K h+Fintype.card (Ends n)*(h*b)

/-- Relative word address of one actual supply digit. The reservation uses the
uniform bound, so another term's narrower edge does not change this base. -/
def supplyOffset (n b h K s : ℕ) (e : Edge (n+1)) (j : ℕ) : ℕ :=
  supplyBase n b h K+(edgeOrder (n+1) e).val*(h*s)+j

/-- Total fixed reservation for one whole packet's publicly addressable bits. -/
def bankWidth (n b h K s : ℕ) : ℕ := supplyBase n b h K+Fintype.card (Edge (n+1))*(h*s)

private theorem rectangle_lt {m k : ℕ} (i : Fin m) {j : ℕ} (hj : j < k) :
    i.val*k+j < m*k := by
  have ht := Nat.mul_le_mul_right k (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at ht
  omega

/-- Endpoint words occupy the half-open interval between selector and supplies. -/
theorem demandOffset_range (e : Ends n) (j : Fin (h*b)) :
    selectorWidth n K h ≤ demandOffset n b h K e j ∧ demandOffset n b h K e j < supplyBase n b h K := by
  have hi := rectangle_lt (endOrder n e) j.isLt
  unfold demandOffset supplyBase; omega

/-- Every true supply edge bit lies inside the reserved packet region. -/
theorem supplyOffset_range (u : Selector n K h) (e : Edge (n+1)) (j : Fin (payload (onEdge s) u.2 e)) :
    supplyBase n b h K ≤ supplyOffset n b h K s e j.val ∧
      supplyOffset n b h K s e j.val < bankWidth n b h K s := by
  have hi := rectangle_lt (edgeOrder (n+1) e) (j.isLt.trans_le (supplyWidth_le u e s))
  unfold supplyOffset bankWidth; omega

private theorem rect_inj {m k : ℕ} {i i' : Fin m} {j j' : ℕ} (hj : j < k) (hj' : j' < k)
    (he : i.val*k+j = i'.val*k+j') : i = i' ∧ j = j' := by
  have h := congrArg (· % k) he
  simp [Nat.add_mod,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hj'] at h
  exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt hj) (Nat.add_right_cancel (h ▸ he))),h⟩

/-- The physical endpoint ordinal is recoverable uniquely from its bit address. -/
theorem demandOffset_injective {e e' : Ends n} {j j' : Fin (h*b)}
    (he : demandOffset n b h K e j = demandOffset n b h K e' j') : e = e' ∧ j = j' := by
  unfold demandOffset at he
  have hx : (endOrder n e).val*(h*b)+j.val = (endOrder n e').val*(h*b)+j'.val := by omega
  obtain ⟨a,z⟩ := rect_inj j.isLt j'.isLt hx
  exact ⟨(endOrder n).injective a, Fin.ext z⟩

/-- The shared supply edge and its digit are recoverable from the reserved address. -/
theorem supplyOffset_injective {e e' : Edge (n+1)} {j j' : ℕ} (hj : j<h*s) (hj' : j'<h*s)
    (he : supplyOffset n b h K s e j = supplyOffset n b h K s e' j') : e=e' ∧ j=j' := by
  unfold supplyOffset at he
  have hx : (edgeOrder (n+1) e).val*(h*s)+j = (edgeOrder (n+1) e').val*(h*s)+j' := by omega
  obtain ⟨a,z⟩ := rect_inj hj hj' hx
  exact ⟨(edgeOrder _).injective a,z⟩

/-- A relative packet address for each row digit. Incident half-edges at the two
vertices of a supply read the same edge-bit location. -/
def rowOffset (u : Selector n K h) (v : Vertex (n+1)) (k : RowBit u v b s) : ℕ :=
  match k with
  | .inl (.inl ⟨e,j⟩) => demandOffset n b h K (e.val,false) j
  | .inl (.inr ⟨e,j⟩) => demandOffset n b h K (e.val,true) j
  | .inr (.inl ⟨e,j⟩) => supplyOffset n b h K s e.val j.val
  | .inr (.inr ⟨e,j⟩) => supplyOffset n b h K s e.val j.val

/-- All locally referenced row digits belong to the packet. -/
theorem rowOffset_lt (u : Selector n K h) (v : Vertex (n+1)) (k : RowBit u v b s) :
    rowOffset u v k < bankWidth n b h K s := by
  cases k with
  | inl x =>
    cases x with
    | inl x | inr x =>
      exact (demandOffset_range ..).2.trans_le (Nat.le_add_right _ _)
  | inr x =>
    cases x with
    | inl x | inr x => exact (supplyOffset_range u _ _).2

end Cube.Tally

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyCellReports

/-! # The fixed gadget count fields in a cell's supplemental input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

/-- The gadget words precede the variable-length use tail. Addresses here are indices
in the private macro's full assignment, including its private wires. -/
def countFields (base gadgets width : ℕ) : List (List ℕ) :=
  List.ofFn fun g : Fin gadgets => List.ofFn fun j : Fin width => base+g.val*width+j.val

@[simp] theorem countFields_length (base gadgets width : ℕ) :
    (countFields base gadgets width).length = gadgets := by simp [countFields]

theorem countField_length (base gadgets width : ℕ) {bits : List ℕ}
    (hb : bits ∈ countFields base gadgets width) : bits.length = width := by
  simp only [countFields,List.mem_ofFn] at hb
  obtain ⟨i,rfl⟩ := hb
  simp

/-- Each bit of a declared count is at its canonical little-endian assignment index. -/
theorem countFields_at (base gadgets width : ℕ) (g : Fin gadgets) (j : Fin width) :
    ((countFields base gadgets width)[g.val]'(by simp))[j.val]'(by simp [countFields]) =
      base+g.val*width+j.val := by simp [countFields]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeGroupNativeRoom

/-! # The one-epoch team bound on the native output array

Equation (8.1) bounds the total shared widths. A fixed packet has a bounded
ratio of shared to raw width, and the balanced cell labels bound all incoming
data for each symbol. Together these give the constants on page 30 for every
word written by the verified team assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical VPVNP VPVNP.MotifBase Finset

variable {l : Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
variable {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
variable {recv : A → Fin l.cells} {w : A → ℕ}

/-- The total physical load in rational word units, using the exact lengths
in a passing declaration. -/
theorem sum_jointCost_le (s : ℕ) (select : Packet n l.groups blocks → Selector n K h)
    (pass : passesLengths b s select D) :
    (∑ u, jointCost blocks b K h D label recv w u) ≤
      2*(cutWidth b s select (chosen b s select) +
        Fintype.card (Packet n l.groups blocks)*MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℕ) +
      (∑ a, w a : ℕ) + 2*(padded n l.groups blocks (h*b) : ℚ)/1000000 := by
  have raw : ((∑ u : Fin l.groups, groupRaw (blocks*(h*b)) D.1 u : ℕ) : ℚ) ≤
      2*(padded n l.groups blocks (h*b) : ℚ) := by
    unfold padded
    exact_mod_cast SharedRows.sum_groupRaw_le (d := l.groups) (blocks*(h*b)) D.1
  have eq : (∑ u, jointCost blocks b K h D label recv w u) =
      ((∑ u, incidentWidth blocks K h D u : ℕ) : ℚ) + (∑ u, incomingWidth label recv w D.1 u : ℕ) +
        ((∑ u : Fin l.groups, groupRaw (blocks*(h*b)) D.1 u : ℕ) : ℚ)/1000000 := by
    simp [jointCost,sum_add_distrib,sum_div]
  rw [eq,sum_incidentWidth b s select D pass,sum_incomingWidth]
  push_cast
  have h := div_le_div_of_nonneg_right raw (by norm_num : (0 : ℚ) ≤ 1000000)
  push_cast at h
  linarith only [h]

/-- The verified physical cut of this declaration bounds the total group load. -/
theorem sum_jointCost_le_cut (s : ℕ) (select : Packet n l.groups blocks → Selector n K h)
    (pass : passesLengths b s select D) (volume : ℕ) (η : ℝ)
    (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (dir : (cutWidth b s select (chosen b s select) : ℝ) +
      ∑ _p : Packet n l.groups blocks, (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤
      padded n l.groups blocks (h*b) * (2/Real.sqrt (n+1)+(n+1)/l.groups+η))
    (groupRoom : (n+1 : ℝ)/l.groups ≤ 1/10^6)
    (paddingRoom : padded n l.groups blocks (h*b) ≤ 5*volume)
    (dataRoom : 4096*(∑ a, w a) ≤ volume) :
    (∑ u, jointCost blocks b K h D label recv w u) ≤ (volume : ℚ)/1024 := by
  let W : ℝ := volume
  let P : ℝ := padded n l.groups blocks (h*b)
  have posW : 0 ≤ W := by dsimp [W]; positivity
  have hP : P ≤ 5*W := by dsimp only [P,W]; exact_mod_cast paddingRoom
  have hdata : ((∑ a, w a : ℕ) : ℝ) ≤ W/4096 := by
    have := Nat.cast_le (α := ℝ).mpr dataRoom
    dsimp only [W]
    push_cast at this ⊢
    linarith
  simp only [sum_const,card_univ,nsmul_eq_mul] at dir
  have rate : 2/Real.sqrt (n+1)+(n+1)/l.groups+η ≤ (2 : ℝ)/10^6 := by linarith
  have dtotal : ((cutWidth b s select (chosen b s select) +
        Fintype.card (Packet n l.groups blocks)*MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℕ) : ℝ) ≤
      (5*W)*((2 : ℝ)/10^6) := by
    push_cast
    exact dir.trans ((mul_le_mul_of_nonneg_left rate (show 0 ≤ P by dsimp [P]; positivity)).trans
      (mul_le_mul_of_nonneg_right hP (by norm_num)))
  apply Rat.cast_le (K := ℝ) |>.mp
  have he := Rat.cast_le (K := ℝ) |>.mpr (sum_jointCost_le (label := label) (recv := recv) (w := w) s select pass)
  push_cast at he dtotal ⊢
  dsimp only [P,W] at hdata hP posW dtotal
  push_cast at hdata
  linarith only [he,hdata,hP,posW,dtotal]

/-- The aggregate bound only depends on the verified row declaration and physical
widths, so it can be established before allocating or running the team passes. -/
theorem sum_jointCost_le_volume (s : ℕ) (select : Packet n l.groups blocks → Selector n K h)
    (pass : passesLengths b s select D) (volume : ℕ) (hd : 0 < l.groups) (η : ℝ) (hη : 0 ≤ η)
    (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (width : ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
      2*2^n*Real.sqrt (n+1)*(h*b : ℕ))
    (selector : (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η*(h*b : ℕ))
    (groupRoom : (n+1 : ℝ)/l.groups ≤ 1/10^6)
    (paddingRoom : padded n l.groups blocks (h*b) ≤ 5*volume)
    (dataRoom : 4096*(∑ a, w a) ≤ volume) :
    (∑ u, jointCost blocks b K h D label recv w u) ≤ (volume : ℚ)/1024 :=
  sum_jointCost_le_cut s select pass volume η fixed (chosen_coordinate_budget b s select hd hη width selector)
    groupRoom paddingRoom dataRoom

/-- One symbol's incident, delivered and padded widths fit a single team
charge before any native schedule has been executed. -/
theorem jointCost_le_symbol_budget (s : ℕ)
    (select : Packet n l.groups blocks → Selector n K h) (pass : passesLengths b s select D)
    (X R M : ℕ) (hM : 1 ≤ M) (hd : 0 < l.groups)
    (packet : h*s + MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h ≤ M*(2^n*(h*b)))
    (balanced : ∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits w => recv j.1) u) label ≤
      4*((X*(R+1) : ℕ) : ℝ)/((l.groups^(n+1) : ℕ) : ℝ))
    (localRoom : 1024*(10*(M+1)+4)*(R+1) ≤ l.groups)
    (paddingRoom : padded n l.groups blocks (h*b) ≤ 5*(X*(R+1)))
    (u : Fin l.groups) : jointCost blocks b K h D label recv w u ≤ (X : ℚ)/1024 := by
  let W : ℝ := (X*(R+1) : ℕ)
  let P : ℝ := padded n l.groups blocks (h*b)
  have hP : P ≤ 5*W := by dsimp only [P,W]; exact_mod_cast paddingRoom
  apply Rat.cast_le (K := ℝ) |>.mp
  have hd' : 0 < (l.groups : ℝ) := by exact_mod_cast hd
  have hr : (groupRaw (blocks*(h*b)) D.1 u : ℝ) ≤ 2*P/l.groups := by
    apply (le_div_iff₀ hd').mpr
    dsimp only [P,padded]
    exact_mod_cast groupRaw_le (blocks*(h*b)) D.1 u
  have hi : (incidentWidth blocks K h D u : ℝ) ≤ M*(groupRaw (blocks*(h*b)) D.1 u : ℝ) := by
    exact_mod_cast incidentWidth_le_raw b s select D pass u M hM packet
  have hinc := incomingWidth_le label recv w D.1 u W balanced
  have raw : (groupRaw (blocks*(h*b)) D.1 u : ℝ) ≤ 10*W/l.groups := hr.trans
    (div_le_div_of_nonneg_right (by linarith) hd'.le)
  have rough := mul_le_mul_of_nonneg_left raw (show (0 : ℝ) ≤ M by positivity)
  have charge : (jointCost blocks b K h D label recv w u : ℝ) ≤ (10*(M+1)+4)*W/l.groups := by
    rw [jointCost]
    push_cast
    have hrpos : 0 ≤ (groupRaw (blocks*(h*b)) D.1 u : ℝ) := by positivity
    calc
      _ ≤ M*(10*W/l.groups) + 4*W/l.groups + 10*W/l.groups := by
        linarith only [hi,hinc,rough,raw,hrpos]
      _ = _ := by ring
  have cap : (10*(M+1)+4)*W/l.groups ≤ (X : ℝ)/1024 := by
    apply (div_le_iff₀ hd').mpr
    have room : 1024*(10*((M : ℝ)+1)+4)*(R+1) ≤ l.groups := by exact_mod_cast localRoom
    have := mul_le_mul_of_nonneg_left room (show (0 : ℝ) ≤ X by positivity)
    dsimp only [W]; push_cast
    nlinarith only [this]
  push_cast
  exact charge.trans cap

/-- The native schedule at the verified cut fits the total and per-team exterior budgets. -/
theorem ScheduleResult.team_le_exterior_of_cut (result : ScheduleResult l teams orig mem)
    (image : PhysicalImage l orig blocks b K h D label recv w)
    (s : ℕ) (select : Packet n l.groups blocks → Selector n K h) (pass : passesLengths b s select D)
    (X M : ℕ) (hM : 1 ≤ M) (hd : 0 < l.groups) (η : ℝ)
    (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (packet : h*s + MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h ≤ M*(2^n*(h*b)))
    (dir : (cutWidth b s select (chosen b s select) : ℝ) +
      ∑ _p : Packet n l.groups blocks, (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤
      padded n l.groups blocks (h*b) * (2/Real.sqrt (n+1)+(n+1)/l.groups+η))
    (balanced : ∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits w => recv j.1) u) label ≤
      4*((X*(teams.r+1) : ℕ) : ℝ)/((l.groups^(n+1) : ℕ) : ℝ))
    (groupRoom : (n+1 : ℝ)/l.groups ≤ 1/10^6)
    (localRoom : 1024*(10*(M+1)+4)*(teams.r+1) ≤ l.groups)
    (paddingRoom : padded n l.groups blocks (h*b) ≤ 5*(X*(teams.r+1)))
    (dataRoom : 4096*(∑ a, w a) ≤ X*(teams.r+1)) :
    (∑ u, jointCost blocks b K h D label recv w u) ≤ ((X*(teams.r+1) : ℕ) : ℚ)/1024 ∧
      ∀ j : Fin (teams.r+1), TeamNative.unscale (mem (teams.totals+j.val)) ≤ (X : ℚ)/256 := by
  have total := sum_jointCost_le_cut (label := label) (recv := recv) s select pass
    (X*(teams.r+1)) η fixed dir groupRoom paddingRoom dataRoom
  refine ⟨total,fun j => ?_⟩
  have maxGroup := jointCost_le_symbol_budget s select pass X teams.r M hM hd packet balanced localRoom paddingRoom
  have team := result.team_physical_le image ((X : ℚ)/1024) (by positivity) maxGroup j
  have hR : 0 < (teams.r : ℚ)+1 := by positivity
  have mean : (∑ u, jointCost blocks b K h D label recv w u)/(teams.r+1) ≤ (X : ℚ)/1024 := by
    apply (div_le_iff₀ hR).mpr
    push_cast at total
    linarith only [total]
  linarith only [team,mean,show (0 : ℚ) ≤ X by positivity]

/-- From the actual packet identity estimates and the balancing and padding
budgets, all native group words together use at most `X₀R/1024` units. Each
native team word uses at most `X₀/256` units. -/
theorem ScheduleResult.team_le_exterior (result : ScheduleResult l teams orig mem)
    (image : PhysicalImage l orig blocks b K h D label recv w)
    (s : ℕ) (select : Packet n l.groups blocks → Selector n K h) (pass : passesLengths b s select D)
    (X M : ℕ) (hM : 1 ≤ M) (hd : 0 < l.groups) (η : ℝ) (hη : 0 ≤ η)
    (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (packet : h*s + MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h ≤ M*(2^n*(h*b)))
    (width : ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
      2*2^n*Real.sqrt (n+1)*(h*b : ℕ))
    (selector : (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η*(h*b : ℕ))
    (balanced : ∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits w => recv j.1) u) label ≤
      4*((X*(teams.r+1) : ℕ) : ℝ)/((l.groups^(n+1) : ℕ) : ℝ))
    (groupRoom : (n+1 : ℝ)/l.groups ≤ 1/10^6)
    (localRoom : 1024*(10*(M+1)+4)*(teams.r+1) ≤ l.groups)
    (paddingRoom : padded n l.groups blocks (h*b) ≤ 5*(X*(teams.r+1)))
    (dataRoom : 4096*(∑ a, w a) ≤ X*(teams.r+1)) :
    (∑ u, jointCost blocks b K h D label recv w u) ≤ ((X*(teams.r+1) : ℕ) : ℚ)/1024 ∧
      ∀ j : Fin (teams.r+1), TeamNative.unscale (mem (teams.totals+j.val)) ≤ (X : ℚ)/256 :=
  result.team_le_exterior_of_cut image s select pass X M hM hd η fixed packet
    (chosen_coordinate_budget b s select hd hη width selector) balanced groupRoom localRoom paddingRoom dataRoom

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end
