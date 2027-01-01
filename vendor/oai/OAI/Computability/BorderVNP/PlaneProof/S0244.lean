module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0238
public import OAI.Computability.BorderVNP.PlaneProof.S0223
public import OAI.Computability.BorderVNP.PlaneProof.S0239

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TransmissionJointInstall

/-! # Compatibility of the joint physical input with each native striped reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open RoutingISA RoutingISA.Pins

variable {D : Packing.Directory.Layout} {start a team : ℕ} {boot geom : GeometryAdvice.Stripe}
    {bootBits geomBits : List Bool} {strings : Fin D.entries → Fin D.description → Bool}
    {L : Pins.Layout} {F : Pins.ProcessorFields L}

/-- Installing the requested serialized public payload over the jointly constructed
processor fields recovers exactly the existing physical fields, including the other
stripe, the common program prefix and all private tail words. -/
theorem JointImage.stripe_install_eq (im : JointImage D start a boot geom bootBits geomBits strings team F)
    (first : Bool) (target : GeometryAdvice.Stripe) (xs : List Bool)
    (pick : if first then target = boot ∧ xs = bootBits else target = geom ∧ xs = geomBits)
    (pos : 0 < target.width) (cap : xs.length ≤ L.processors*target.width) :
    target.install F xs = F := by
  have keep (p : Fin L.processors) : target.literal xs p.val (F.literal p) = F.literal p := by
    apply List.ext_getElem
    · exact target.literal_length ..
    · intro j _ hj
      simp only [GeometryAdvice.Stripe.literal,List.getElem_ofFn]
      split
      next hit =>
        let t := j-target.offset
        have ht : t < target.width := by dsimp only [t]; omega
        let i : Fin xs.length := ⟨p.val*target.width+t, hit.2.2⟩
        have hp : i.val/target.width = p.val := by
          simp only [i,Nat.mul_comm p.val target.width,Nat.mul_add_div pos,Nat.div_eq_of_lt ht,Nat.add_zero]
        have hj' : target.offset+i.val%target.width = j := by
          dsimp only [i]
          rw [Nat.mul_comm p.val target.width,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt ht]
          dsimp only [t]; omega
        let p' : Fin L.processors := ⟨i.val/target.width,(Nat.div_lt_iff_lt_mul pos).mpr (i.isLt.trans_le cap)⟩
        have eq : p' = p := Fin.ext hp
        have read := im.stripe_get first target xs pick pos cap i
        change (F.literal p')[target.offset+i.val%target.width]? = some xs[i.val] at read
        rw [eq,hj',List.getElem?_eq_getElem hj,Option.some_inj] at read
        exact read.symm
      next => rfl
  cases F
  unfold GeometryAdvice.Stripe.install
  congr 1
  exact funext keep

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionJointPrivate

/-! # The private site strings read back from the same physical processor literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- The programmed literal's actual bit at the given team, processor and offset.
This includes the common code, control parameters and every distributed advice bit. -/
def Wiring.literalHead {R r t d link inner n : ℕ} {E : Type} (G : Wiring R r t d link inner n E)
    (u j i : ℕ) : Bool :=
  if h : u < R+1 ∧ j < r then (G.program ++ List.ofFn (G.literal ⟨u,h.1⟩ ⟨j,h.2⟩))[i]?.getD false
  else false

private theorem literalRow_eq {R r t d link inner n : ℕ} {E : Type}
    (G : Wiring R r t d link inner n E) (D : Packing.Directory.Layout)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ib hb sb : ℕ)
    (strings : Fin D.entries → Fin D.description → Bool) (F := G.processorFields u pin ext ib hb sb)
    (hf : F = G.processorFields u pin ext ib hb sb := by rfl) (len : (F.literal j).length = D.literal)
    (tail : ∀ i : Fin D.literal, D.literal-D.literal/2 ≤ i.val →
      (F.literal j)[i.val]? = some (D.literalBit G.literalHead strings u j i)) :
    F.literal j = List.ofFn (fun i : Fin D.literal => D.literalBit G.literalHead strings u j i) := by
  subst F
  let row := (G.processorFields u pin ext ib hb sb).literal j
  apply List.ext_getElem
  · exact len.trans List.length_ofFn.symm
  · intro i hi hj
    have inside : i < D.literal := len ▸ hi
    simp only [List.getElem_ofFn]
    by_cases head : i < D.literal-D.literal/2
    · rw [D.literalBit_head _ _ _ _ _ head]
      simp only [Wiring.literalHead,dite_eq_left (And.intro u.isLt j.isLt)]
      change row[i] = row[i]?.getD false
      rw [List.getElem?_eq_getElem hi,Option.getD_some]
    · have h := tail ⟨i,inside⟩ (Nat.le_of_not_gt head)
      simpa only [List.getElem?_eq_getElem hi,Option.some_inj] using h

namespace ProcessorSlots

variable {pc reg k routines m g R r w a d link n e : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a) (D : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
variable (fit : Fits P lib r w a R link n e)
variable (pin : Fin d → Bool) (ext : Exterior R r link → Bool)

local notation "start" => freeStart P lib r w n
local notation "sites" => S.joint D start pack boot geom bootBits geomBits strings
local notation "wired" => wiring P lib sites d link n e fit

/-- Every word of the full self-reading literal coincides with the input expected by
the private-data directory. The head is the actual programmed literal, and every
reserved suffix bit is constructed from the original network's private descriptions. -/
theorem joint_literal_row (room : JointRoom D start a boot geom) (u : Fin (R+1)) (j : Fin r)
    (ib hb sb : ℕ) :
    ((wired).processorFields u pin ext ib hb sb).literal j =
      List.ofFn (fun i : Fin D.literal => D.literalBit (wired).literalHead strings u j i) := by
  let F := (wired).processorFields u pin ext ib hb sb
  obtain ⟨pref,len,eq⟩ := literal_split P lib sites link n e fit u j pin ext ib hb sb
  have lf : (F.literal j).length = D.literal := by
    change (((wired).processorFields u pin ext ib hb sb).literal j).length = _
    rw [eq,List.length_append,List.length_ofFn,len,room.literal]
  apply literalRow_eq (wired) D u j pin ext ib hb sb strings F rfl lf
  intro i before
  have hstart := room.bootStart
  have hboot := room.bootEnd
  have hgeo := room.geomEnd
  exact (joint_free_at P lib S D pack boot geom bootBits geomBits strings fit u pin ext ib hb sb
    room j (by omega : start ≤ i.val) i.isLt).trans
      (congrArg some (literalBit_tail D _ _ _ _ _ _ before))

/-- Original site bits occupy genuine populated delivery records on real source teams,
and are read verbatim after the substituted index has been prepared. The literals
are constructed jointly with the same two advice stripes and distributed H*. -/
theorem joint_private_source (room : JointRoom D start a boot geom) (teams : D.teams = R+1)
    (procs : D.processors = r) (pos : 0 < r) (tail : 0 < D.literal/2)
    (short : D.description ≤ D.literal/2) (capacity : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (pp lp : ℕ → ℕ × ℕ) (entry : Fin D.entries) (b : Fin D.description)
    (ib hb sb : Fin (R+1) → ℕ) (guess : Fin (R+1) → ℕ → Bool) (mem : Fin (R+1) → Memory w)
    (loaded : ∀ u, ((wired).processorFields u pin ext (ib u) (hb u) (sb u)).ContainsInput (mem u))
    (scratch : ∀ u, let L := (wired).pinLayout u (ib u) (hb u) (sb u)
      L.processors*L.stride ≤ L.ibase ∧ L.processors*L.stride ≤ L.hbase) :
    ∃ row ∈ D.directory pp lp, ∃ j < row.width, ∃ u : Fin (R+1),
      row.team = u.val ∧ row.cell = (pp entry).1 ∧ row.slot+j = (pp entry).2+b.val ∧
        let L := (wired).pinLayout u (ib u) (hb u) (sb u)
        preparedMemory L (guess u) (mem u) L.count (row.sourceBase L+j) = Fin.ofNat _ (strings entry b).toNat := by
  obtain ⟨row,hm,j,hj,field,hu,hp,ho,hcell,hslot,hbit⟩ := D.private_literal_row pp lp (wired).literalHead strings entry b
    (procs ▸ pos) tail short capacity
  let u : Fin (R+1) := ⟨row.team, teams ▸ hu⟩
  let L := (wired).pinLayout u (ib u) (hb u) (sb u)
  let F := (wired).processorFields u pin ext (ib u) (hb u) (sb u)
  let q : Fin r := ⟨row.processor, procs ▸ hp⟩
  refine ⟨row,hm,j,hj,u,rfl,hcell,hslot,?_⟩
  have programmed := joint_literal_row P lib S D pack boot geom bootBits geomBits strings fit pin ext room u q
    (ib u) (hb u) (sb u)
  change F.literal q = _ at programmed
  have length : L.literal = D.literal := (F.literal_length q).symm.trans
    ((congrArg List.length programmed).trans List.length_ofFn)
  have read := row.literal_source L F (guess u) (mem u) (loaded u) j field q.isLt (length ▸ ho)
    (scratch u).1 (scratch u).2
  change preparedMemory L (guess u) (mem u) L.count (row.sourceBase L+j) = _
  rw [read]
  change TeamTapeInputEmit.headerWord w (F.literal q) (row.offset+j) = _
  rw [programmed]
  simp [TeamTapeInputEmit.headerWord, ho, u, q, hbit]

end ProcessorSlots
end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteProcessorCallback

/-! # All finite-field callbacks of the actual validator

An enabled callback updates the processor by the native field correction for the
resolved opcode. The words, choices, records and signed continuation coincide
with the original physical instruction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP BurstRAM RAMTape TeamSite TeamSite.Work TeamPrivateFragment
open RAMSerialization (WordRecord)
open TeamEventRecords (physicalSlots)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0100 (callback)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0127 (ordinary_budget burst_budget slots_empty encode_negative)

variable {Q Γ : Type} {p r k a m g w H : ℕ} {F : Type*} [Field F] [Fintype F] {hw : 2 ≤ w+1}

private theorem choose_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    (sg : Option Bool) (acc : F) (yes no : Fin p) (b : Bool) (rest : List Bool) (s : Stacks (Port r k (m*g))) :
    StackRuns (replay (loopCode P lib weights)) 1
      ((.clock sg (.exit (.callback (.native (.choose yes no)))),Fintype.equivFin F acc),b::rest) s
      ((Loop.resume sg (if b then yes else no),Fintype.equivFin F acc),rest) s := by
  cases b <;> apply StackRuns.cons _ (StackRuns.nil ..) <;> exact .goto (by
    simp [replay,loopCode,FieldStack.productCode,Loop.code,loopFactor,callback,StackOp.rename])

/-- Every successful RAM event replays on the real charged site with exactly its
old-word and native choices. Its canonical records are appended, the native
successor registers are committed, and its path contribution multiplies the
site sign before the next instruction is entered. -/
theorem callback_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (fuel : ℕ)
    (weights : Returns Q Γ F m a) (acc : F) (sg : Option Bool) (out : TeamOpcode.Exit p r a) (bank : PrivateRAM.LogConfig w p r)
    (e : TeamRAM.Event w) (next : TeamOpcode.State w p r) (win : Window w) (tick : Word w)
    (pub : Fin k → Word w) {rs : List (WordRecord (w+1))} {s : Stacks (Port r k (m*g))}
    (work : Ready hw H rs s) (clock : s ∘ Port.clock = win.callbackBank pub bank.reg tick)
    (action : (out.action (fun j => (lib j).eval fuel) bank).action = some e.action)
    (advance : (out.action (fun j => (lib j).eval fuel) bank).advance e.choices e.old = some (next,e.sign))
    (cap : e.action.extra ≤ win.cap.val) (time : tick.val+e.action.extra ≤ 2^w)
    (free : rs.length+2*e.old.length ≤ 4*H) (suffix : List Bool) :
    ∃ t b, t ≤ eventBudget w m g fuel e.action.extra ∧
      StackRuns (replay (loopCode P lib weights)) t
        ((.clock sg (.exit (.callback out)),Fintype.equivFin F acc),eventBits e ++ suffix) s
        ((Loop.resume (Loop.times sg (signBit e.sign)) next.pc,Fintype.equivFin F (acc*eventAdjustment lib weights fuel out e)),suffix) b ∧
      Ready hw H (rs++physicalSlots tick.val e) b ∧ b ∘ Port.clock = win.callbackBank pub next.reg tick := by
  simp only [eventBits,List.append_assoc]
  rcases e with ⟨ac,vs,bits,weight⟩
  have simpleTime : 1 ≤ eventBudget w m g fuel 0 := le_trans (by omega) (ordinary_budget w m g fuel)
  have regs (i) : s (isa (.reg i)) = wordBits (bank.reg i) := congrFun clock (.isa (.reg i))
  have st : s (.clock .stamp) = wordBits tick := congrFun clock .stamp
  have max : s (.clock .maxBurst) = wordBits win.cap := congrFun clock .maxBurst
  cases out with
  | sign negative pc =>
    change some (.ordinary none) = some ac at action
    cases action
    cases bits <;> cases vs <;> try contradiction
    change some (⟨pc,bank.reg⟩, if negative then .minus else .plus) = some (next,weight) at advance
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
    simp only [eventAdjustment,mul_one,slots_empty,List.append_nil,encode_negative]
    exact ⟨1,s,simpleTime,.cons (.goto (by simp [replay,loopCode,FieldStack.productCode,Loop.code,loopFactor,callback,StackOp.rename,TeamBurstProbe.choices])) (.nil ..),work,clock⟩
  | native cb =>
    cases cb with
    | accept | reject | returnState => contradiction
    | next pc =>
      change some (.ordinary none) = some ac at action
      cases action
      cases bits <;> cases vs <;> try contradiction
      change some (⟨pc,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      simp only [eventAdjustment,mul_one,slots_empty,List.append_nil,times_plus]
      exact ⟨1,s,simpleTime,.cons (.goto (by simp [replay,loopCode,FieldStack.productCode,Loop.code,loopFactor,callback,StackOp.rename,TeamBurstProbe.choices])) (.nil ..),work,clock⟩
    | choose yes no =>
      change some (.ordinary none) = some ac at action
      cases action
      rcases bits with _ | ⟨b,_ | ⟨_,tail⟩⟩ <;> cases vs <;> try contradiction
      change some (⟨if b then yes else no,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      simp only [eventAdjustment,mul_one,slots_empty,List.append_nil,times_plus]
      exact ⟨1,s,simpleTime,choose_run P lib weights sg acc yes no b suffix s,work,clock⟩
    | read dst addr pc =>
      change some (.ordinary (some ((bank.reg addr).val,none))) = some ac at action
      cases action
      cases bits <;> rcases vs with _ | ⟨v,_ | ⟨_,tail⟩⟩ <;> try contradiction
      change some (⟨pc, Function.update bank.reg dst v⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      obtain ⟨t,b,ht,run,ready,bank'⟩ := memory_run P lib weights sg acc pc (.load dst addr) v suffix work pub
        ⟨pc,bank.reg⟩ (TeamTapeHandoff.chargeRegisters win.block win.global win.elapsed 0) tick win.cap clock
        (by simpa using free)
      rw [show TeamMemoryCallback.pair (.load dst addr) bank.reg tick v = _ from
        TeamEventRecords.ordinary_slots (.load dst addr) bank.reg tick v [] .plus] at ready
      simp only [eventAdjustment,mul_one,times_plus]
      exact ⟨t,b,ht.trans (ordinary_budget ..),by simpa [TeamBurstProbe.choices,memoryExit] using run,ready,bank'⟩
    | write addr src pc =>
      change some (.ordinary (some ((bank.reg addr).val,some (bank.reg src)))) = some ac at action
      cases action
      cases bits <;> rcases vs with _ | ⟨v,_ | ⟨_,tail⟩⟩ <;> try contradiction
      change some (⟨pc,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      obtain ⟨t,b,ht,run,ready,bank'⟩ := memory_run P lib weights sg acc pc (.store addr src) v suffix work pub
        ⟨pc,bank.reg⟩ (TeamTapeHandoff.chargeRegisters win.block win.global win.elapsed 0) tick win.cap clock
        (by simpa using free)
      rw [show TeamMemoryCallback.pair (.store addr src) bank.reg tick v = _ from
        TeamEventRecords.ordinary_slots (.store addr src) bank.reg tick v [] .plus] at ready
      simp only [eventAdjustment,mul_one,times_plus]
      exact ⟨t,b,ht.trans (ordinary_budget ..),by simpa [TeamBurstProbe.choices,memoryExit] using run,ready,bank'⟩
  | call j addr len pc =>
    change (if (bank.reg addr).val+(bank.reg len).val ≤ 2^w
      then some (.burst (bank.reg addr).val (bank.reg len).val) else none) = some ac at action
    split at action <;> try contradiction
    rename_i legal
    obtain rfl := Option.some.inj action
    change (if vs.length = (bank.reg len).val then ((lib j).eval fuel vs bits).map
      (fun z => (⟨pc,bank.reg⟩,z)) else none) = some (next,weight) at advance
    split at advance <;> try contradiction
    rename_i length
    obtain ⟨z,he,eq⟩ := Option.map_eq_some_iff.mp advance
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨n,hn,sign,u,native,rfl⟩ := ((lib j).eval_iff ..).mp he
    have range : (bank.reg addr).val+vs.length ≤ 2^w := length.symm ▸ legal
    have ticks : tick.val+vs.length ≤ 2^w := length.symm ▸ time
    obtain ⟨t,b,ht,run,ready,bank'⟩ := loop_private_run P lib weights acc sg j addr len pc work (bank.reg addr)
      (bank.reg len) tick win.cap (regs addr) (regs len) st max ⟨cap,legal⟩ (length ▸ free)
      vs length native fuel hn suffix
    have eqSlots := TeamEventRecords.burst_slots (bank.reg addr) tick vs bits (TeamPrivateCall.sign sign) range ticks
    rw [length] at eqSlots
    rw [eqSlots] at ready
    rw [length] at ht
    simp only [eventAdjustment,returned,signBit_sign]
    exact ⟨_,_,ht.trans (burst_budget _ _ _ _ _ _ hn.le),run,ready,bank'.trans clock⟩

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamContractionAllPaths

/-! # The unique physical extension of every native team path

The signed sum only observes nonzero accepting leaves. The processor also has
an unmasked memory-check verdict before it reports its path contribution. Using
that verdict includes valid paths whose private factors multiply to zero. The
bijection below retains all physical link bits, all exact local choices and all
three possible local weights.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSite TeamSiteEvents TeamSiteConsistency TeamSiteTraversal TeamContraction.Wires
open TeamPrivateFragment TeamTapeHandoff

variable {R r t d link inner n p regs k a e w m g : ℕ} {Q Γ : Type}

/-- One concrete team assignment, with the exact choices and path factor at each site. -/
structure LocalScripts (r : ℕ) (E : Type*) where
  /-- Physically shared interior bits. -/
  links : E → Bool
  /-- Ordered native and probe choices at each site. -/
  bits : Fin r → List Bool
  /-- Signed local contribution; `none` is an absorbed zero. -/
  sign : Fin r → Option Bool

variable (M : Setup r w p regs k a e) (G : Wiring R r t d link inner n (Edge r regs w e (w+1)))
    (lib : Fin a → Macro Q Γ m g) (pin : Fin d → Bool) (team : Fin (R+1))

/-- The physical run reaches the successful unmasked sorting terminal of the full
processor code, with no surplus binary choices. Its local coefficient can be zero. -/
def checkedSite (ext : Exterior R r link → Bool) (int : Edge r regs w e (w+1) → Bool)
    (j : Fin r) (bits : List Bool) (sign : Option Bool) : Prop :=
  ∃ h < n^36, ∃ q b, StackRuns (replay (Processor.code M.program lib)) h (Processor.start,bits)
    (StackCompiler.labeledInput Layout.input (G.input pin ext int team j)) (q,[]) b ∧ Processor.Row.Checked q sign

/-- A legitimate distributed path tests its physical output frame and all memory
messages, including after a zero private weight. -/
def FullyChecked (ext : Exterior R r link → Bool) (s : LocalScripts r (Edge r regs w e (w+1))) : Prop :=
  ∀ j, checkedSite M G lib pin team ext s.links j (s.bits j) (s.sign j)

/-- Dictionary for the unmasked physical verdict on every supplied canonical predecessor. -/
def CheckedDictionary (ext : Exterior R r link → Bool) : Prop :=
  ∀ int j f, Reads (edgeEquiv int).1 M.first j f → ∀ bits sign,
    checkedSite M G lib pin team ext int j bits sign ↔
      ∃ es out, EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
        Writes (edgeEquiv int).1 j out ∧ sorted M.width M.sorter M.input int j f es ∧
        bits = chunkBits es ∧ chunkSign (some false) es = sign

/-- Complete physical spelling determined by the native history. -/
def scripts (z : RawHistory r regs w e) : LocalScripts r (Edge r regs w e (w+1)) :=
  ⟨z.links,fun j => chunkBits (z.blocks j),fun j => chunkSign (some false) (z.blocks j)⟩

private theorem history_elapsed (z : RawHistory r regs w e)
    (rows : ∀ j, EndpointRow M.program M.pub M.lib M.block M.limit M.cap
      (predecessor M.first z.frames j) (z.blocks j) (z.frames j)) (j : Fin r) :
    (predecessor M.first z.frames j).elapsed.val+1 = 1+blockOffset z.blocks j := by
  have hh := ((endpointRows_iff_pointwise ..).mpr rows).predecessor_elapsed j
  change _ = 0+blockOffset z.blocks j at hh
  omega

variable {M G lib pin team}
variable {extBits : Exterior R r link → Bool}

/-- Physical validity of a complete tuple is equivalent to being the exact spelling
of a native-equivalent history. The implication from a physical witness traverses
the real register wires from the public first frame. -/
theorem CheckedDictionary.checked_iff (dict : CheckedDictionary M G lib pin team extBits) (fuel : ℕ)
    (hlib : M.lib = macros lib fuel) (bound : max 1 (fuel-1) ≤ M.privateClock)
    (s : LocalScripts r (Edge r regs w e (w+1))) :
    FullyChecked M G lib pin team extBits s ↔ ∃ z : M.Histories, scripts z.val = s := by
  constructor
  · intro checked
    let row (j : Fin r) (f : Frame w regs) (es : List (TeamRAM.Event w)) (out : Frame w regs) :=
      EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
        sorted M.width M.sorter M.input s.links j f es ∧ s.bits j = chunkBits es ∧
        chunkSign (some false) es = s.sign j
    have found (j : Fin r) (f : Frame w regs) (input : Reads (edgeEquiv s.links).1 M.first j f) :
        ∃ es out, row j f es out ∧ Writes (edgeEquiv s.links).1 j out := by
      obtain ⟨es,out,h,frame,sort,bits,sign⟩ := (dict _ _ _ input ..).mp (checked j)
      exact ⟨es,out,⟨h,sort,bits,sign⟩,frame⟩
    obtain ⟨bs,ins,outs,frames,rows,last⟩ := collect _ _ row found
    obtain rfl : ins = predecessor M.first outs := (frameChecks_iff.mp frames).2
    let z : RawHistory r regs w e := ⟨bs,outs,s.links⟩
    have valid : M.EndpointChecks z := by
      refine ⟨fun j => (rows j).1,last,frames,?_⟩
      intro j
      apply (sorted_iff_global M.width M.sorter M.input s.links bs j _
        (history_elapsed M z (fun i => (rows i).1) j)).mp (rows j).2.1
    refine ⟨⟨z,(M.endpointChecks_iff_fuel z lib fuel hlib bound).mp valid⟩,?_⟩
    rcases s with ⟨links,bits,sign⟩
    exact congrArg₂ (LocalScripts.mk links) (funext fun j => (rows j).2.2.1.symm) (funext fun j => (rows j).2.2.2)
  · rintro ⟨z,rfl⟩ j
    have valid := (M.endpointChecks_iff_fuel z.val lib fuel hlib bound).mpr z.property
    obtain ⟨rows,last,frames,owners⟩ := valid
    let f := predecessor M.first z.val.frames j
    have frame := frame_conditions _ _ _ _ frames last j
    apply (dict z.val.links j f frame.1 ..).mpr
    exact ⟨z.val.blocks j,z.val.frames j,rows j,frame.2,
      (sorted_iff_global M.width M.sorter M.input z.val.links z.val.blocks j f (history_elapsed M z.val rows j)).mpr (owners j),
      rfl,rfl⟩

/-- The exact assignment and finite choice spelling form a bijection between checked
physical scripts and the semantic histories with canonical frame and sorting fields. -/
noncomputable def CheckedDictionary.scriptEquiv (dict : CheckedDictionary M G lib pin team extBits)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (bound : max 1 (fuel-1) ≤ M.privateClock) :
    M.Histories ≃ {s // FullyChecked M G lib pin team extBits s} := by
  let embed (z : M.Histories) : {s // FullyChecked M G lib pin team extBits s} :=
    ⟨scripts z.val,(dict.checked_iff fuel hlib bound _).mpr ⟨z,rfl⟩⟩
  apply Equiv.ofBijective embed
  constructor
  · intro x y he
    have same : scripts x.val = scripts y.val := congrArg Subtype.val he
    exact histories_unique_fuel M lib fuel hlib bound x y (congrArg LocalScripts.links same)
      (congrFun (congrArg LocalScripts.bits same))
  · intro s
    obtain ⟨z,h⟩ := (dict.checked_iff fuel hlib bound s.val).mp s.property
    exact ⟨z,Subtype.ext h⟩

/-- The native path has precisely one complete physically checked extension, even
when one of its local subroutines returns zero. -/
noncomputable def CheckedDictionary.physicalEquiv (dict : CheckedDictionary M G lib pin team extBits)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (bound : max 1 (fuel-1) ≤ M.privateClock) :
    {s // FullyChecked M G lib pin team extBits s} ≃ M.Paths :=
  (dict.scriptEquiv fuel hlib bound).symm.trans M.rawEquivNative

/-- The actual coefficient contributed by the local halts. -/
def LocalScripts.weight {E : Type*} (s : LocalScripts r E) : ℤ :=
  ∏ j, (TeamPrivateCall.sign (s.sign j)).value

/-- Every factor in the product of the physical site weights agrees with the native
execution, including an absorbed zero. -/
theorem CheckedDictionary.physicalEquiv_weight (dict : CheckedDictionary M G lib pin team extBits)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (bound : max 1 (fuel-1) ≤ M.privateClock)
    (s : {s // FullyChecked M G lib pin team extBits s}) :
    s.val.weight = pathWeight ((dict.physicalEquiv fuel hlib bound) s).val := by
  obtain ⟨z,rfl⟩ := (dict.scriptEquiv fuel hlib bound).surjective s
  simp only [physicalEquiv,Equiv.trans_apply,Equiv.symm_apply_apply]
  change (scripts z.val).weight = _
  exact (rawWeight_prod z.val).symm.trans (M.rawEquivNative_weight z)

/-- Pathwise uniqueness and equality of the native and physical weights, independently
of whether that weight survives the signed sum. -/
theorem CheckedDictionary.existsUnique_extension (dict : CheckedDictionary M G lib pin team extBits)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (bound : max 1 (fuel-1) ≤ M.privateClock)
    (p : M.Paths) :
    ∃! s : {s // FullyChecked M G lib pin team extBits s},
      (dict.physicalEquiv fuel hlib bound) s = p ∧ s.val.weight = pathWeight p.val := by
  let E := dict.physicalEquiv fuel hlib bound
  refine ⟨E.symm p,⟨E.apply_symm_apply p,?_⟩,fun s h => E.injective (h.1.trans (E.apply_symm_apply p).symm)⟩
  have eq := dict.physicalEquiv_weight fuel hlib bound (E.symm p)
  rw [show (dict.physicalEquiv fuel hlib bound) (E.symm p) = p from E.apply_symm_apply p] at eq
  exact eq

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteProcessorRowClock

/-! # The measured clock for a native certificate on the physical input row

A native row cannot charge more than its initial block countdown. The parser
cost and the physical geometry therefore bound the replay on every choice
string at this row, including zero-weight private computations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape TeamSiteEvents TeamTapeHandoff Filter

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- Native endpoint validation bounds the charged events by this row's actual
initial local countdown, including already halted predecessor frames. -/
theorem Context.charge_le (fuel : ℕ) {es : List (TeamRAM.Event w)} {out : Frame w r}
    (certificate : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out) :
    TeamTapeHandoff.cost es ≤ X.block.val := by
  cases frame : X.frame with
  | accepted elapsed =>
    rw [frame] at certificate
    obtain ⟨rfl,_,_⟩ := certificate
    exact Nat.zero_le _
  | live word regs elapsed =>
    rw [frame] at certificate
    obtain ⟨ok,pc,z,fin,_,chunk,_⟩ := certificate
    exact (chunk.clock (X.windowSafe elapsed ok)).1

/-- The total physical budget covers the row cost when its executed prefix is
bounded by the input parser and word/frame loader costs. -/
theorem Context.cost_le_total (dataLength : ℕ) (prefixBound : X.preludeTicks ≤
      Budget.inputCost n w (2^e) dataLength + Budget.prefixCost r k w X.last)
    (body : ℕ) (es : List (TeamRAM.Event w)) :
    X.cost body es ≤ Budget.total r k n d e w dataLength body (X.slots es).length X.last := by
  unfold Context.cost Budget.total
  omega

/-- At every sufficiently large length, one clock covers all measured physical
rows and every endpoint certificate. The threshold depends on the fixed machine
architecture. The words, processor roles, inputs, and histories may all vary. -/
theorem eventually_row_clock (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) :
    ∀ᶠ n : ℕ in atTop, ∀ {d e w : ℕ} (X : Context P lib n d e w) (fuel dataLength : ℕ),
      X.block.val ≤ n → 2+e+d ≤ n → dataLength ≤ n → fuel ≤ n^25+1 →
      X.preludeTicks ≤ Budget.inputCost n w (2^e) dataLength + Budget.prefixCost r k w X.last →
      X.coversClock fuel (n^36) (fun es => X.cost (nativeCost w m g fuel es) es) := by
  filter_upwards [Budget.eventually_chunk_clock r k m g] with n clock
  intro d e w X fuel dataLength block dim data native front es out certificate
  have ticks := (X.charge_le fuel certificate).trans block
  exact (X.cost_le_total dataLength front _ es).trans
    (clock es (X.slots es).length X.last X.hw X.hB dim data native ticks)

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyPacketLookupLoop

/-! # Exact native execution over the selected packet vertices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacket

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0216 (refs_congr)

variable {w : ℕ}

/-- Bounds for the packet descriptor, every referenced bit, and the selected ID table word. -/
def supplied (m : Memory w) (table limit : ℕ) : ℕ → List Request → Prop
  | _, [] => True
  | p, r::rs => p+2 ≤ limit ∧ r.start+r.digits.length ≤ limit ∧
    (∀ d ∈ r.digits, d.1 < limit) ∧ table+r.index < limit ∧ r.resident m p ∧
    supplied m table limit (p+2) rs

private theorem supplied_congr (m m' : Memory w) (table limit p : ℕ) (rs : List Request)
    (he : ∀ i < limit, m' i = m i) (h : supplied m table limit p rs) : supplied m' table limit p rs := by
  induction rs generalizing p with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨hp,hd,href,ht,⟨a,b,c⟩,tail⟩ := h
    exact ⟨hp,hd,href,ht,⟨(congrArg Fin.val (he p (by omega))).trans a,
      (congrArg Fin.val (he _ (by omega))).trans b,refs_congr m m' _ _ _ he c hd href⟩,
      ih _ tail⟩

/-- Successive selected ID words in the actual output array. -/
def selectedWords (m : Memory w) : ℕ → List (Word w) → Memory w
  | _, [] => m
  | d, x::xs => selectedWords (Function.update m d x) (d+1) xs

theorem selectedWords_before (m : Memory w) (d a : ℕ) (xs : List (Word w)) (ha : a<d) :
    selectedWords m d xs a = m a := by
  induction xs generalizing m d with
  | nil => rfl
  | cons x xs ih =>
    rw [selectedWords,ih _ _ (by omega),Function.update_of_ne ha.ne]

/-- Exact one-word output per owned vertex. -/
theorem selectedWords_at (m : Memory w) (d : ℕ) (xs : List (Word w))
    (i : ℕ) (hi : i<xs.length) : selectedWords m d xs (d+i) = xs[i] := by
  induction xs generalizing m d i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [selectedWords,selectedWords_before _ (d+1) d _ (by omega)]
    | succ i =>
      rw [selectedWords,show d+(i+1) = (d+1)+i by omega,ih _ _ _ (by simpa using hi)]
      rfl

private theorem loop_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (rs : List Request) (p stop dst table limit : ℕ) (hs : ready s p stop dst table)
    (hr : supplied m table limit p rs) (hsep : limit ≤ dst) (hend : p+2*rs.length = stop)
    (hroom : dst+rs.length < 2^w) :
    ∃ es t, Runs pub mac loop s m es t (selectedWords m dst (rs.map fun r => m (table+r.index))) ∧
      traceCost es ≤ 11*rs.length+8*(rs.map fun r => r.digits.length).sum+1 ∧
      ready t stop stop (dst+rs.length) table := by
  induction rs generalizing s m p dst with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at hend
    refine ⟨_,s,.whileDone (by change ¬(s 40).val < (s 41).val; rw [hs.1,hs.2.1,hend]; omega),?_,?_⟩
    · simp [traceCost,VPVNP.RAMBuckets.cost,tick,TeamTranscript.Action.extra]
    · simpa [hend] using hs
  | cons r rs ih =>
    obtain ⟨_,_,_,hTable,resident,tail⟩ := hr
    have hstop : stop < 2^w := hs.2.1 ▸ (s 41).isLt
    simp only [List.length_cons,Nat.mul_succ] at hend hroom
    obtain ⟨a,t,ra,ha,ht⟩ := body_runs pub mac s m r p stop dst table hs resident (by omega)
      (by omega) (by omega)
    let mt := Function.update m dst (m (table+r.index))
    have preserve (i : ℕ) (hi : i<limit) : mt i = m i := Function.update_of_ne (by omega) ..
    have hr' := supplied_congr m mt table limit (p+2) rs preserve tail
    obtain ⟨b,z,rb,hb,hz⟩ := ih t mt (p+2) (dst+1) ht hr' (by omega) (by omega) (by omega)
    have stable : (rs.map fun q => mt (table+q.index)) = rs.map fun q => m (table+q.index) := by
      apply List.map_congr_left
      intro q hq
      have loc (rs : List Request) (ptr : ℕ) (hr : supplied m table limit ptr rs)
          (hq : q ∈ rs) : table+q.index < limit := by
        induction rs generalizing ptr with
        | nil => simp at hq
        | cons z zs ih =>
          rcases List.mem_cons.mp hq with rfl | hm
          · exact hr.2.2.2.1
          · exact ih _ hr.2.2.2.2.2 hm
      exact preserve _ (loc rs (p+2) tail hq)
    rw [stable] at rb
    refine ⟨_,z,.whileStep (by change (s 40).val < (s 41).val; rw [hs.1,hs.2.1]; omega) ra rb,?_,?_⟩
    · change 1+traceCost (a++b) ≤ _
      rw [show traceCost (a++b) = traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ,Nat.mul_add]
      omega
    · simpa only [List.length_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hz

/-- The four directory words accessed by the fixed packet table routine. -/
def frameAt (pub : Arg → Word w) (m : Memory w) (p dst table n : ℕ) : Prop :=
  (m ((pub 0).val+45)).val = p ∧ (m ((pub 0).val+46)).val = n ∧
    (m ((pub 0).val+47)).val = table ∧ (m ((pub 0).val+71)).val = dst

/-- Run the compiled table on the actual list of owned packet vertices, producing
exactly the IDs retrieved from the finite table. The loop's digits come only from the
referenced selector, vertex, shared demand and supply banks and the two literal words. -/
theorem packetLookup_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (rs : List Request) (p dst table limit : ℕ)
    (hf : frameAt pub m p dst table rs.length) (hs : supplied m table limit p rs)
    (hsep : limit ≤ dst) (hdir : (pub 0).val+71 < 2^w)
    (hptr : p+2*rs.length < 2^w) (hout : dst+rs.length < 2^w) :
    ∃ es t, Runs pub mac packetLookup s m es t (selectedWords m dst (rs.map fun r => m (table+r.index))) ∧
      traceCost es ≤ setup.slots+11*rs.length+8*(rs.map fun r => r.digits.length).sum+1 ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) := by
  obtain ⟨hp,hn,hTab,hd⟩ := hf
  have hw : w ≠ 0 := by rintro rfl; simp at hdir
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [setup,readFrame,Code.block,Code.evalNat,Code.safeReadOnly,readings,Function.update,addressOp,
      addressOpFits,hp,hn,hw]; omega
  obtain ⟨a,t,ra,ha,ht⟩ := Code.runReadOnly setup pub mac m s safe
  have loaded : ready t p (p+2*rs.length) dst table := by
    change readings t 40 = _ ∧ readings t 41 = _ ∧ readings t 42 = _ ∧ readings t 43 = _ ∧ readings t 63 = _
    rw [ht]
    simp [setup,readFrame,Code.block,Code.evalNat,readings,Function.update,addressOp,hp,hd,hTab,hn,two_mul]
  obtain ⟨b,z,rb,hb,_⟩ := loop_runs pub mac t m rs p _ dst table limit loaded hs hsep rfl hout
  have run := ra.seq rb
  refine ⟨_,_,run,?_,DiagonalTallyRAM.ordinary_run (show DiagonalTallyRAM.ordinary packetLookup = true by decide) run⟩
  rw [show traceCost (a++b) = traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]; omega

end DiagonalTallyPacket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyRAMAllocate

/-! # Installing count-dependent tally pointers by native word arithmetic -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- The runtime count in slot 35 comes from the current operand schedule. All five
derived pointer and width fields are calculated and stored after that count is available. -/
def allocateTallies : Code := .block [
  readFrame 48 60 61 34,readFrame 49 60 61 35,readFrame 50 60 61 33,
  readFrame 51 60 61 38,readFrame 52 60 61 101,.constant 53 1,
  .binary .add 54 49 49,.binary .add 54 48 54,.binary .add 55 54 50,
  .binary .mul 56 51 50,.binary .add 56 55 56,.binary .add 56 56 50,
  .binary .add 57 56 50,.binary .add 57 57 53,
  writeFrame 54 60 61 32,writeFrame 55 60 61 37,writeFrame 56 60 61 41,
  writeFrame 57 60 61 42,writeFrame 52 60 61 43]

/-- Initial scalar words supplied by the earlier packet, cell, and broadcast phases. -/
def Arena.seed {w : ℕ} (a : Arena) (pub : Arg → Word w) (m : Memory w) (p : ℕ) : Prop :=
  let d := (pub 0).val
  (m (d+33)).val=a.dim ∧ (m (d+34)).val=a.fresh ∧ (m (d+35)).val=a.count ∧
    (m (d+36)).val=a.raw ∧ (m (d+38)).val=a.teams ∧ (m (d+39)).val=a.team ∧
    (m (d+40)).val=a.width ∧ (m (d+44)).val=p ∧ (m (d+101)).val=w

/-- The five shared-memory updates performed by the allocator. -/
def Arena.installed (a : Arena) (w d : ℕ) (m : ℕ → ℕ) : ℕ → ℕ :=
  let m₁ := Function.update m (d+32) a.frame.localBase
  let m₂ := Function.update m₁ (d+37) a.frame.claims
  let m₃ := Function.update m₂ (d+41) a.frame.totals
  let m₄ := Function.update m₃ (d+42) (a.bitFrame w).dst
  Function.update m₄ (d+43) w

/-- Every source outside the tally pointer slots survives installation. -/
theorem Arena.installed_outside (a : Arena) (w d : ℕ) (m : ℕ → ℕ) (q : ℕ)
    (hq : q≠d+32 ∧ q≠d+37 ∧ q≠d+41 ∧ q≠d+42 ∧ q≠d+43) :
    a.installed w d m q=m q := by
  simp [Arena.installed,Function.update_of_ne,hq]

variable {w : ℕ}

set_option maxRecDepth 6000 in
/-- Genuine fixed table execution writes the current count-dependent arena allocation,
including the final Fourier bit-buffer address and the actual machine word width. -/
theorem allocateTallies_runs (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (p : ℕ) (hseed : a.seed pub m p)
    (fit : a.Fits w (pub 0).val) (hdir : (pub 0).val+101<2^w) :
    ∃ es t m', Runs pub mac allocateTallies s m es t m' ∧ traceCost es ≤ allocateTallies.slots ∧
      readings m' = a.installed w (pub 0).val (readings m) ∧
      a.frame.resident pub m' ∧ serializeFrame pub m' (a.bitFrame w) a.dim ∧
      (m' ((pub 0).val+44)).val=p := by
  obtain ⟨hd,hfresh,he,hraw,hR,hi,hb,hp,hw⟩ := hseed
  let z := NatState.ofWords s m
  have room := fit.room
  simp only [Arena.bitFrame,Arena.frame] at room
  have hw' : w ≠ 0 := by rintro rfl; simp at hdir
  have safe : allocateTallies.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [allocateTallies,readFrame,writeFrame,Code.block,Code.fixedSafe,
      Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,Function.update,
      z,NatState.ofWords,readings,hd,hfresh,he,hR,hw']
    omega
  obtain ⟨es,t,mt,r,hc,eq⟩ := allocateTallies.runFixed pub mac s m safe
  have heq := congrArg NatState.mem eq
  have himage : readings mt = a.installed w (pub 0).val (readings m) := by
    simpa (config := {decide := true}) [Arena.installed,Arena.bitFrame,Arena.frame,
      allocateTallies,readFrame,writeFrame,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update,
      NatState.ofWords,readings,hd,hfresh,he,hR,hw,two_mul] using heq
  have lookup (k : ℕ) : (mt ((pub 0).val+k)).val = a.installed w (pub 0).val (readings m) ((pub 0).val+k) :=
    congrFun himage _
  refine ⟨es,t,mt,r,hc,himage,?_,?_,?_⟩
  all_goals
    simp (config := {decide := true}) [Frame.resident,serializeFrame,lookup,Arena.installed,
      Arena.bitFrame,Arena.frame,Function.update,readings,hd,hfresh,he,hraw,hR,hi,hb,hp]

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end
