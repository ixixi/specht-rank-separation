module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0317
public import OAI.Computability.BorderVNP.PlaneProof.S0208
public import OAI.Computability.BorderVNP.PlaneProof.S0177
public import OAI.Computability.BorderVNP.PlaneProof.S0286
public import OAI.Computability.BorderVNP.PlaneProof.S0264
public import OAI.Computability.BorderVNP.PlaneProof.S0307

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteProcessorFrames

/-! # Joining adaptive field products at the actual handoff frames -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape BurstRAM TeamSite TeamSiteEvents TeamSiteConsistency TeamTapeHandoff
open RAMTape.PublicExprMachine TeamLocalClock
open scoped BigOperators Classical

variable {Q Γ : Type} {p r k a m g n d e w teams : ℕ} {F : Type*} [Field F] [Fintype F]

/-- Source field value of a processor block from its transmitted incoming state.
The halted branch reads no native events. -/
noncomputable def rowProduct (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (fuel : ℕ) (f : Frame w r) (es : List (TeamRAM.Event w)) : F :=
  match f with
  | .accepted _ => 1
  | .live word regs _ => if h : word.val < p then pathProduct P pub lib weights fuel ⟨⟨word.val,h⟩,regs⟩ es else 0

omit [Fintype F] in
theorem rowProduct_live (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (fuel : ℕ) (s : TeamOpcode.State w p r) (elapsed : Word w)
    (fits : p ≤ 2^w) (es : List (TeamRAM.Event w)) :
    rowProduct P pub lib weights fuel (.live (packed w s.pc.val) s.reg elapsed) es =
      pathProduct P pub lib weights fuel s es := by
  have he := packed_val (s.pc.isLt.trans_le fits)
  have hp : (packed w s.pc.val).val < p := by rw [he]; exact s.pc.isLt
  simp only [rowProduct,hp,dite_true]
  congr 1
  have eq : (⟨(packed w s.pc.val).val,hp⟩ : Fin p) = s.pc := Fin.ext he
  rw [eq]

/-- The physically checked leaf of any passing typed block, at its actual chosen
clock, is the adaptive field product from the received state. -/
theorem row_leaf (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    (X : Processor.Row.Context P lib n d e w) (fuel clock : ℕ) (es : List (TeamRAM.Event w)) (out : Frame w r)
    (cert : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out)
    (pass : X.guard out = true) (sorted : X.sorted es) (nonzero : (chunkSign (some false) es).isSome = true)
    (budget : X.cost (Processor.Row.nativeCost w m g fuel es) es ≤ clock) :
    (chunkBits es,rowProduct P X.pub lib weights fuel X.frame es) ∈ FieldReplay.leaves (code P lib weights)
      (FieldStack.productOutput (factor lib weights) terminal) clock (Processor.start,Fintype.equivFin F 1)
      (StackCompiler.labeledInput Layout.input X.raw) := by
  have here : (chunkBits es,rowProduct P X.pub lib weights fuel X.frame es) ∈ FieldReplay.leaves (code P lib weights)
      (FieldStack.productOutput (factor lib weights) terminal) (X.cost (Processor.Row.nativeCost w m g fuel es) es)
      (Processor.start,Fintype.equivFin F 1) (StackCompiler.labeledInput Layout.input X.raw) := by
    cases fr : X.frame with
    | accepted elapsed =>
      rw [fr] at cert
      obtain ⟨rfl,safe,rfl⟩ := cert
      exact halted_leaf P lib weights X fuel elapsed fr safe pass sorted
    | live word regs elapsed =>
      rw [fr] at cert
      obtain ⟨safe,pc,z,fin,rfl,ch,ending⟩ := cert
      let s : TeamOpcode.State w p r := ⟨pc,regs⟩
      rw [rowProduct_live P X.pub lib weights fuel s elapsed X.fits es]
      rcases ending with ⟨guard,rfl⟩ | ⟨guard,rfl⟩
      · exact live_leaf P lib weights X fuel s z elapsed fr safe es fin none ch
          (Or.inl ⟨rfl,congrArg Prod.fst guard⟩) pass sorted nonzero
      · exact live_leaf P lib weights X fuel s z elapsed fr safe es fin (some z.pc) ch
          (Or.inr ⟨rfl,congrArg Prod.fst guard⟩) pass sorted nonzero
  obtain ⟨t,ht,z,b,run,halt,val⟩ := (FieldReplay.mem_leaves_iff ..).mp here
  exact (FieldReplay.mem_leaves_iff ..).mpr ⟨t,ht.trans_le budget,z,b,run,halt,val⟩

omit [Fintype F] in
private theorem chunk_append (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (fuel : ℕ) {s z : TeamOpcode.State w p r} {c fin : Window w} {es : List (TeamRAM.Event w)}
    (ch : Chunk (P.fetch pub (macros lib fuel)) s c es z fin) (suffix : List (TeamRAM.Event w)) :
    pathProduct P pub lib weights fuel s (es++suffix) =
      pathProduct P pub lib weights fuel s es * pathProduct P pub lib weights fuel z suffix := by
  induction ch with
  | nil => simp [pathProduct,foldEvents]
  | cons _ adv _ _ _ ih =>
    simpa only [List.cons_append,pathProduct,foldEvents,adv,mul_assoc] using congrArg (eventWeight lib weights fuel _ _ * ·) ih

private theorem accepted_tail {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w} {lib : TeamOpcode.Macros w a}
    {H limit cap elapsed : Word w} {rows : List (List (TeamRAM.Event w))} {frames : List (Frame w r)}
    (check : EndpointRows P pub lib H limit cap (.accepted elapsed) rows frames) : rows.flatten = [] := by
  induction rows generalizing frames with
  | nil => rfl
  | cons es rows ih =>
    cases frames with
    | nil => exact check.elim
    | cons f fs =>
      obtain ⟨⟨rfl,_,rfl⟩,rest⟩ := check
      exact ih rest

omit [Fintype F] in
/-- Across all true incoming frames, multiplying the local field products is the
field product of the complete chronological event list on the original registers. -/
theorem product_rows (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (fuel : ℕ) (fits : p ≤ 2^w) (H limit cap : Word w)
    (start : TeamOpcode.State w p r) (blocks : Fin teams → List (TeamRAM.Event w)) (outs : Fin teams → Frame w r)
    (checked : EndpointRows P pub (macros lib fuel) H limit cap (initial (packed w start.pc.val) start.reg)
      (List.ofFn blocks) (List.ofFn outs)) :
    (∏ j : Fin teams, rowProduct P pub lib weights fuel (predecessor (initial (packed w start.pc.val) start.reg) outs j) (blocks j)) =
      pathProduct P pub lib weights fuel start (List.ofFn blocks).flatten := by
  have aux (N : ℕ) (first : Frame w r) (rows : Fin N → List (TeamRAM.Event w)) (fs ins : Fin N → Frame w r)
      (hd : ∀ j, j.val = 0 → ins j = first) (adj : ∀ i j, j.val = i.val+1 → ins j = fs i)
      (rowsOK : EndpointRows P pub (macros lib fuel) H limit cap first (List.ofFn rows) (List.ofFn fs))
      (firstFits : ∀ word regs elapsed, first = .live word regs elapsed → word.val < p) :
      (∏ j : Fin N, rowProduct P pub lib weights fuel (ins j) (rows j)) =
        rowProduct P pub lib weights fuel first (List.ofFn rows).flatten := by
    induction N generalizing first with
    | zero =>
      cases first with
      | accepted => simp [rowProduct]
      | live word regs elapsed => simp [rowProduct,firstFits word regs elapsed rfl,pathProduct,foldEvents]
    | succ N ih =>
      rw [List.ofFn_succ,List.ofFn_succ] at rowsOK
      obtain ⟨here,later⟩ := rowsOK
      have nextFits : ∀ word regs elapsed, fs 0 = .live word regs elapsed → word.val < p := by
        intro word regs elapsed outEq
        cases first with
        | accepted t =>
          have he := here.2.2
          rw [outEq] at he; contradiction
        | live word₀ regs₀ t =>
          obtain ⟨_,_,z,fin,_,_,he⟩ := here
          rcases he with ⟨_,h⟩ | ⟨_,h⟩
          · rw [outEq] at h; contradiction
          · rw [outEq] at h
            have eq := (Frame.live.inj h).1
            rw [eq,packed_val (z.pc.isLt.trans_le fits)]
            exact z.pc.isLt
      have sub := ih (fs 0) (fun j => rows j.succ) (fun j => fs j.succ) (fun j => ins j.succ)
        (fun j h => adj 0 j.succ (by simp [h])) (fun i j h => adj i.succ j.succ (by simp [h])) later nextFits
      rw [Fin.prod_univ_succ,hd 0 rfl,sub,List.ofFn_succ,List.flatten_cons]
      cases first with
      | accepted t =>
        obtain ⟨he,_,h⟩ := here
        simp [h,rowProduct]
      | live word regs elapsed =>
        obtain ⟨_,pc,z,fin,hword,ch,he⟩ := here
        rw [hword]
        let s : TeamOpcode.State w p r := ⟨pc,regs⟩
        rw [rowProduct_live P pub lib weights fuel s elapsed fits, rowProduct_live P pub lib weights fuel s elapsed fits,
          chunk_append P pub lib weights fuel ch]
        rcases he with ⟨_,h⟩ | ⟨_,h⟩
        · rw [h] at later ⊢
          simp [s,accepted_tail later,rowProduct,pathProduct,foldEvents]
        · rw [h,rowProduct_live P pub lib weights fuel z fin.elapsed fits]
  let first := initial (packed w start.pc.val) start.reg
  have frames := native_frame_checks first outs
  have hf : ∀ word regs elapsed, first = .live word regs elapsed → word.val < p := by
    intro word regs elapsed h
    have he := (Frame.live.inj h).1
    rw [← he,packed_val (start.pc.isLt.trans_le fits)]
    exact start.pc.isLt
  exact (aux teams first blocks outs (predecessor first outs) frames.initial frames.adjacent checked hf).trans
    (rowProduct_live P pub lib weights fuel start 0 fits _)

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedRowSetupPacket

/-! # Native setup of the strict symbol-pair packet loop -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedRowSetup

open Cube Cube.Physical.Owned Cube.Tally VPVNP.BurstRAM

/-- Convert the loaded endpoint count and grouping place into packet trial counts. -/
def packetRadices : Code := .block [.binary .mul 11 10 10,.binary .mul 12 12 12,
  .binary .mul 19 19 13,.binary .mul 19 19 2]

/-- Native packet setup. The static gadget parameters use the fixed literal table;
all layout-dependent operands are loaded from the primary frame and its two arrays. -/
def packet (n b h K s : ℕ) : Code := .seq single (.seq packetRadices (parameters n b h K s))

/-- The initializer never branches on a guessed bit or invokes a private routine. -/
theorem packet_deterministic (n b h K s : ℕ) : (packet n b h K s).deterministic = true := by
  simp only [packet,Code.deterministic,single_swap_deterministic.1,
    show packetRadices.deterministic = true by decide,parameters_deterministic,Bool.and_true]

/-- Neither packet setup nor its fixed scalar construction emits signed events or private choices. -/
theorem packet_unsigned (n b h K s : ℕ) : (packet n b h K s).unsigned = true := by
  simp only [packet,Code.unsigned,show single.unsigned = true by decide,
    show packetRadices.unsigned = true by decide,parameters_unsigned,Bool.and_true]

private theorem held_ne {j : Reg} (hj : Held j) : j ≠ 11 ∧ j ≠ 12 ∧ j ≠ 19 ∧ j ≠ 8 ∧ j ≠ 9 ∧
    j ≠ 16 ∧ j ≠ 57 ∧ j ≠ 58 := by
  simp only [Held,List.mem_cons,List.mem_nil_iff,or_false] at hj
  rcases hj with h|h|h|h|h|h|h|h|h|h|h <;> subst j <;> decide

/-- An addressed frame, the selected grouping coordinate and the endpoint registers supply
every input of the packet iterator and its vertex/selector callback. -/
theorem packet_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (r : Bank w)
    (m : Memory w) (l : Layout) (i : Fin (n+1)) (pair : Symbols l.d) (b h K s : ℕ)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : l.Fits w n (readings pub 0))
    (trials : packetTrials n l.d l.blocks < 2^w) (widthFit : selectorWidth n K h < 2^w)
    (countFit : Fintype.card (Selector n K h) < 2^w) (strideFit : bankWidth n b h K s < 2^w)
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (axis : readings r 4 = i.val)
    (ha : readings r 14 = pair.val.1.val) (hb : readings r 15 = pair.val.2.val) :
    BoundedRun pub mac (packet n b h K s) r m (packet n b h K s).slots (fun z =>
      Owned.packetReady (blocks := l.blocks) i pair (bankWidth n b h K s) l.bank 0 z ∧
      z.reg 5 = n ∧ z.reg 8 = selectorWidth n K h ∧ z.reg 9 = Fintype.card (Selector n K h) ∧
      (∀ j, Held j → z.reg j = readings r j) ∧ z.mem = readings m) := by
  apply (prepare_run pub mac r m l i loaded fit h0 h1 axis).seq
  rintro t mt ⟨p,keep,mem⟩
  have hi : l.d^i.val ≤ l.d^n := Nat.pow_le_pow_right (Nat.zero_lt_of_lt pair.val.1.isLt) (by omega)
  have place : l.d^i.val*l.d^i.val < 2^w := (Nat.mul_le_mul hi hi).trans_lt fit.endpoints
  have bound : singlePairTrials n l.d*l.blocks*2 = packetTrials n l.d l.blocks := by
    simp only [singlePairTrials,packetTrials,mul_pow]; ac_rfl
  have count : singlePairTrials n l.d*l.blocks*2 < 2^w := bound ▸ trials
  have h10 : readings t 10 = l.d := p.radix
  have h12 : readings t 12 = l.d^i.val := p.place
  have h13 : readings t 13 = l.blocks := p.blocks
  have h19 : readings t 19 = singlePairTrials n l.d := p.trials
  have h2 : readings t 2 = 2 := p.two
  have safe : packetRadices.fixedSafe w (readings pub) (.ofWords t mt) := by
    simp (config := {decide := true}) [packetRadices,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,
      Code.safeReadOnly,addressOp,addressOpFits,NatState.ofWords,h10,h12,h13,h19,h2,place,fit.square,count]
    omega
  apply (Code.runFixed packetRadices pub mac t mt safe).seq
  rintro u mu eu
  have ur := congrArg NatState.reg eu
  have um : readings mu = readings mt := congrArg NatState.mem eu
  have ku (j : Reg) (j11 : j ≠ 11) (j12 : j ≠ 12) (j19 : j ≠ 19) : readings u j = readings t j := by
    change (NatState.ofWords u mu).reg j = _
    rw [eu]
    simp [packetRadices,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,j11,j12,j19]
  have u11 : readings u 11 = l.d*l.d := by
    simpa (config := {decide := true}) [packetRadices,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,NatState.ofWords,h10] using congrFun ur 11
  have u12 : readings u 12 = (l.d*l.d)^i.val := by
    simpa (config := {decide := true}) [packetRadices,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,NatState.ofWords,h12,mul_pow] using congrFun ur 12
  have u19 : readings u 19 = packetTrials n l.d l.blocks := by
    simpa (config := {decide := true}) [packetRadices,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,NatState.ofWords,h19,h13,h2,bound] using congrFun ur 19
  have hw : 1 < 2^w := by have h := fit.primary; omega
  apply (parameters_run pub mac u mu n b h K s widthFit countFit strideFit hw).mono le_rfl
  rintro z ⟨w8,c9,stride,kz,zm⟩
  have fixed (j : Reg) (hj : Held j) : z.reg j = readings r j := by
    obtain ⟨j11,j12,j19,j8,j9,j16,j57,j58⟩ := held_ne hj
    exact (kz _ j8 j9 j16 j57 j58).trans ((ku _ j11 j12 j19).trans (keep _ hj))
  have preserved (j : Reg) (j8 : j ≠ 8) (j9 : j ≠ 9) (j16 : j ≠ 16) (j57 : j ≠ 57) (j58 : j ≠ 58)
      (j11 : j ≠ 11) (j12 : j ≠ 12) (j19 : j ≠ 19) : z.reg j = readings t j :=
    (kz _ j8 j9 j16 j57 j58).trans (ku _ j11 j12 j19)
  refine ⟨⟨(fixed _ (by decide)).trans h0,(fixed _ (by decide)).trans h1,?_,?_,?_,?_,?_,
    (fixed _ (by decide)).trans ha,(fixed _ (by decide)).trans hb,stride,?_,?_,?_⟩,?_,w8,c9,fixed,zm.trans (um.trans mem)⟩
  · exact (preserved 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.two
  · exact (preserved 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.radix
  · exact (kz 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans u11
  · exact (kz 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans u12
  · exact (preserved 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.blocks
  · exact (preserved 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.bank
  · exact (preserved 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.cursor
  · exact (kz 19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans u19
  · exact (preserved 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.dim

end RoutingISA.OwnedRowSetup

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedRowSelectors

/-! # Reading packet selectors after the packet and singleton scatters

Distinct packets occupy disjoint consecutive banks at their global indices.
The singleton array is a separate reservation. Thus the vertex-directory
pass can validate the actual stored selectors after all three scatter passes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.Owned VPVNP.BurstRAM Tally
open RoutingISA.OwnedVertex (bankAt)

namespace PacketRowData

variable {n d blocks b h K s w : ℕ} (D : PacketRowData n d blocks b h K s)

private theorem visit_other (p q : Packet n d blocks) (different : p ≠ q) (z : State w)
    (stride : bankWidth n b h K s ≤ D.stride) (j : Fin (selectorWidth n K h)) :
    (D.visit q z).mem (bankAt D.base D.stride p+j.val) = z.mem (bankAt D.base D.stride p+j.val) := by
  let addr := bankAt D.base D.stride p+j.val
  let dst := bankAt D.base D.stride q
  have len : (D.body q).length = bodyWidth n b h s := List.length_ofFn
  have span : selectorWidth n K h+bodyWidth n b h s ≤ D.stride := by
    simpa [bankWidth,supplyBase,bodyWidth,Nat.add_assoc] using stride
  have out : addr < dst ∨ dst+selectorWidth n K h+bodyWidth n b h s ≤ addr := by
    have ne : packetIndex p ≠ packetIndex q := fun e => different (packetIndex_injective e)
    rcases lt_or_gt_of_ne ne with low | high
    · have step := Nat.mul_le_mul_right D.stride low
      change (packetIndex p+1)*D.stride ≤ _ at step
      rw [Nat.add_mul,one_mul] at step
      dsimp only [addr,dst,bankAt]
      exact Or.inl (by have := j.isLt; omega)
    · have step := Nat.mul_le_mul_right D.stride high
      change (packetIndex q+1)*D.stride ≤ _ at step
      rw [Nat.add_mul,one_mul] at step
      dsimp only [addr,dst,bankAt]
      exact Or.inr (by omega)
  change image (D.body q) (dst+selectorWidth n K h) (image (selectorPositions (D.select q)) dst z.mem)
    addr = z.mem addr
  rw [image_outside _ _ _ (by rw [len]; omega)]
  apply image_outside
  have length : (selectorPositions (D.select q)).length = selectorWidth n K h := List.length_ofFn
  rw [length]; omega

/-- The final packet-bank prefix holds each physical selector after all other
packets have written their (disjoint) data rectangles. -/
theorem final_stored (m : Memory w) (positive : 1 < 2^w) (stride : bankWidth n b h K s ≤ D.stride)
    (p : Packet n d blocks) (row : p.1.1 D.axis = D.pair) :
    SelectorRead.Stored (readings (D.before m (packetTrials n d blocks)).mem)
      (bankAt D.base D.stride p) (D.select p) := by
  let t := (packetRowEquiv D.axis D.pair).symm ⟨p,row⟩
  have he : D.packet t.val t.property = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
  let base := bankAt D.base D.stride p
  have initial : SelectorRead.Stored (readings (D.before m (t.val.val+1)).mem) base (D.select p) := by
    rw [D.before_visit m t.val t.property,he]
    intro j
    have original := selectorImage_stored (D.before m t.val.val).mem base (D.select p) positive j
    have lower : base+j.val < base+selectorWidth n K h := Nat.add_lt_add_left j.isLt _
    change (image (D.body p) (base+selectorWidth n K h)
      (image (selectorPositions (D.select p)) base (D.before m t.val.val).mem) (base+j.val)).val = _
    rw [image_outside _ _ _ (.inl lower)]
    exact original
  have keep {k : ℕ} (lo : t.val.val+1 ≤ k) (hi : k ≤ packetTrials n d blocks) :
      SelectorRead.Stored (readings (D.before m k).mem) base (D.select p) := by
    induction lo with
    | refl => exact initial
    | @step l prev ih =>
      let u : Fin (packetTrials n d blocks) := ⟨l,hi⟩
      by_cases ok : packetTrialValid u
      · rw [D.before_visit m u ok]
        have diff : p ≠ D.packet u ok := by
          intro eqn
          have er : packetRowEquiv D.axis D.pair t = packetRowEquiv D.axis D.pair ⟨u,ok⟩ :=
            Subtype.ext (he.trans eqn)
          have ev := congrArg (fun x : {t : Fin (packetTrials n d blocks) // packetTrialValid t} => x.val.val)
            ((packetRowEquiv D.axis D.pair).injective er)
          change t.val.val = l at ev
          exact Nat.not_succ_le_self l (ev ▸ prev)
        intro j
        exact (congrArg Fin.val (D.visit_other p _ diff _ stride j)).trans (ih (by omega) j)
      · rw [D.before_skip m u ok]
        exact ih (by omega)
  exact keep t.val.isLt le_rfl

end PacketRowData

namespace SingleRowData

variable {n d len w : ℕ} (D : SingleRowData n d len)

/-- Singleton writes leave every earlier-addressed packet word unchanged, at
every intermediate trial as well as at the end of the oriented row. -/
theorem before_below_bank (m : Memory w) (k addr : ℕ) (below : addr < D.bank) :
    (D.before m k).2 addr = m addr := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < singlePairTrials n d
    · let t : Fin (singlePairTrials n d) := ⟨k,hk⟩
      by_cases yes : D.selected t
      · rw [D.before_visit m t yes]
        exact (image_outside _ _ _ (.inl (below.trans_le (Nat.le_add_right _ _)))).trans ih
      · rw [D.before_skip m t yes]
        exact ih
    · simpa only [before,hk,dite_false] using ih

end SingleRowData

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPacketPrepared

/-! # Feeding every native packet trial from the common row streams -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.PacketRowData

open RoutingISA Physical Physical.Owned VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s)

/-- Actual bits emitted by this candidate, or the empty list when it is rejected. -/
def trialWords (f : Packet n d blocks → List Bool) (t : Fin (packetTrials n d blocks)) : List Bool :=
  (packetTrial D.axis D.pair t).toList.flatMap f

/-- Concatenating all trial words preserves the order of the accepted packet visits. -/
theorem all_words (f : Packet n d blocks → List Bool) :
    (List.finRange (packetTrials n d blocks)).flatMap (D.trialWords f) =
      (packetVisits blocks D.axis D.pair).flatMap f := by
  simp only [packetVisits,List.filterMap_eq_flatMap_toList,List.flatMap_assoc]
  rfl

/-- The actual native cursors after any prefix equal their starting addresses
plus the lengths of the selector and crossing streams emitted by precisely those trials. -/
theorem before_cursors (m : Memory w) (k : ℕ) (hk : k ≤ packetTrials n d blocks) :
    (D.before m k).sel = D.selector+(trialPrefix (D.trialWords (selectorStream ∘ D.select)) k).length ∧
    (D.before m k).cross = D.crossing+(trialPrefix (D.trialWords (fun p => crossingStream b (D.select p) D.axis (D.supply p))) k).length := by
  induction k with
  | zero => simp [before,trialPrefix]
  | succ k ih =>
    let t : Fin (packetTrials n d blocks) := ⟨k,hk⟩
    have tv : t.val = k := rfl
    obtain ⟨hsel,hcross⟩ := ih (by omega)
    by_cases ok : packetTrialValid t
    · rw [D.before_visit m t ok,trialPrefix_step _ t,trialPrefix_step _ t]
      simp only [visit,trialWords,packetTrial,dite_eq_left ok,Option.toList_some,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,List.length_append,Function.comp_apply,selectorStream_length,
        crossingStream_length,tv,hsel,hcross,crossLength,Nat.add_assoc,true_and]
    · rw [D.before_skip m t ok,trialPrefix_step _ t,trialPrefix_step _ t]
      simpa only [trialWords,packetTrial,dite_eq_right ok,Option.toList_none,List.flatMap_nil,List.append_nil] using ⟨hsel,hcross⟩

/-- At row exit the crossing cursor is the actual entry address for the first
singleton orientation. The selector cursor has consumed the entire selector prefix. -/
theorem final_cursors (m : Memory w) :
    (D.before m (packetTrials n d blocks)).sel = D.selector+((packetVisits blocks D.axis D.pair).flatMap (selectorStream ∘ D.select)).length ∧
    (D.before m (packetTrials n d blocks)).cross = D.crossing+((packetVisits blocks D.axis D.pair).flatMap
      (fun p => crossingStream b (D.select p) D.axis (D.supply p))).length := by
  simpa only [trialPrefix_full,all_words] using D.before_cursors m _ le_rfl

/-- Complete resident input lists and separated packet banks prepare every valid
trial, including trials after skipped candidates and after earlier packet writes. -/
theorem preparedRow_of_streams (src : Set ℕ) (m : Memory w)
    (sels : Resident src m D.selector ((packetVisits blocks D.axis D.pair).flatMap (selectorStream ∘ D.select)))
    (cross : Resident src m D.crossing ((packetVisits blocks D.axis D.pair).flatMap
      (fun p => crossingStream b (D.select p) D.axis (D.supply p))))
    (dest : ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair → ∀ j < bankWidth n b h K s,
      RoutingISA.OwnedVertex.bankAt D.base D.stride p+j ∉ src ∧ RoutingISA.OwnedVertex.bankAt D.base D.stride p+j < 2^w) :
    D.PreparedRow src m := by
  rw [← D.all_words] at sels cross
  intro t ok
  let p := D.packet t ok
  let c := D.cursor p (D.before m t.val)
  let ps := selectorPositions (D.select p) ++ D.body p
  have psel : ps.filterMap Position.selectorBit = selectorStream (D.select p) := by
    simp only [ps,List.filterMap_append,(selector_streams _).1,body,body_selector_nil,List.append_nil]
  have pcross : ps.filterMap Position.crossBit = crossingStream b (D.select p) D.axis (D.supply p) := by
    simp only [ps,List.filterMap_append,(selector_streams _).2,body,body_cross_stream,List.nil_append]
  have plen : ps.length = bankWidth n b h K s := by
    simp only [ps,List.length_append,selectorPositions,body,bodyPositions,List.length_ofFn,bodyWidth,
      bankWidth,supplyBase,Nat.add_assoc]
  obtain ⟨csel,ccross⟩ := D.before_cursors m t.val t.isLt.le
  have selAt : Resident src m c.selector (ps.filterMap Position.selectorBit) := by
    change Resident src m (D.before m t.val).sel _
    rw [psel,csel]
    simpa only [trialWords,packetTrial,dite_eq_left ok,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,Function.comp_apply] using Resident.atTrial _ t sels
  have crossAt : Resident src m c.crossing (ps.filterMap Position.crossBit) := by
    change Resident src m (D.before m t.val).cross _
    rw [pcross,ccross]
    simpa only [trialWords,packetTrial,dite_eq_left ok,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
      List.append_nil] using Resident.atTrial _ t cross
  exact prepared_of_streams src ps c m selAt.bits crossAt.bits selAt.addresses crossAt.addresses
    (fun j hj => dest p (packetRowEquiv D.axis D.pair ⟨t,ok⟩).property j (plen ▸ hj))

end Cube.Scatter.PacketRowData

end BorderVNP
end Computability
end OAI

end
