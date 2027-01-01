module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0275
public import OAI.Computability.BorderVNP.PlaneProof.S0113
public import OAI.Computability.BorderVNP.PlaneProof.S0252

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteProcessorEndpointLive

/-! # End-to-end field endpoint replay on a live incoming frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamSite TeamSite.Endpoint
open TeamPrivateFragment TeamLocalClock TeamTapeHandoff

variable {w p r k a m g : ℕ} {Q Γ : Type} {F : Type*} [Field F] [Fintype F]

/-- An actual field-weighted loop replay on the just-decoded live bank gives an end-to-end
physical endpoint execution on the original incoming and outgoing streams. Its terminal
sign includes the outgoing frame test and its complete record-emission bank is exposed
to the sorter. -/
theorem live_block (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (acc accOut : F) (last : Bool) (fits : p ≤ 2^w) (pub : Fin k → Word w) (start z : TeamOpcode.State w p r)
    (H limit elapsed max block' left' elapsed' : Word w) (safe : elapsed ≤ limit)
    (suffix script rest stamp : List Bool) (base : Stacks (Endpoint.Port r k (m*g)))
    (ready : base ∘ startup =
      Startup.input pub H limit max ((Frame.live (packed w start.pc.val) start.reg elapsed).bits ++ suffix))
    (payload : base .payload = []) (steps : ℕ) (sg : Option Bool) (live : Option (Fin p))
    (final : Stacks (TeamSite.Port r k (m*g)))
    (run : StackRuns (replay (loopCode P lib weights)) steps
      ((.clock (some false) (.enter start.pc),Fintype.equivFin F acc), script)
      (installStacks TeamSite.Port.clock (base ∘ Endpoint.Port.site)
        (TeamLocalClock.bank pub start H (packed w (limit.val-elapsed.val)) elapsed max))
      ((.close sg live,Fintype.equivFin F accOut), rest) final)
    (finalClock : ∀ i, final (.clock i) = banks pub z.logged (chargeRegisters block' left' elapsed' 0) max stamp i) :
    ∃ t ≤ Startup.budget r w + 1 + steps + (7*r+40)*(w+1), ∃ out,
      StackRuns (replay (endpointCode P lib weights)) t ((.startup last (Startup.entry p r),Fintype.equivFin F acc),script) base
        ((finishLabel sg (valid (closeMode live) last z.reg elapsed' (base .outgoing)),Fintype.equivFin F accOut),rest) out ∧
      ∀ i, out (.site i) = final i := by
  let f := Frame.live (packed w start.pc.val) start.reg elapsed
  let decoded := Startup.decoded pub f H (packed w (limit.val-elapsed.val)) max suffix
  let mid := installStacks startup base decoded
  obtain ⟨t, ht, first⟩  := FieldProcessor.predecessor_run P lib weights acc last fits pub f H limit max suffix script base ready
  have hv : (packed w start.pc.val).val = start.pc.val := packed_val (lt_of_lt_of_le start.pc.isLt fits)
  have hl : TeamLocalClockPC.lookup p start.pc.val = .live start.pc := by
    simpa only [hv] using TeamLocalClockPC.lookup_packed start.pc fits
  simp only [f, Startup.result, Frame.elapsed, safe, ite_true, hl,
    afterStartup, Startup.remaining, hv, start.pc.isLt, and_self] at first
  have hmid := startup_site base pub start.pc (packed w start.pc.val) start.reg H
    (packed w (limit.val-elapsed.val)) elapsed max suffix
  have body := FieldProcessor.loop_segment P lib weights last run mid hmid
  let endBank := installStacks Endpoint.Port.site mid final
  have aux (i : Endpoint.Port r k (m*g)) (h : ∀ u, Endpoint.Port.site u ≠ i) : endBank i = mid i :=
    installStacks_outside mid final h
  have temp : endBank .tmp = [] := (aux _ (fun _ => by simp)).trans
    (installStacks_at startup_injective base decoded Startup.Port.tmp)
  have stream : endBank .outgoing = base .outgoing := (aux _ (fun _ => by simp)).trans
    (installStacks_outside base decoded (fun u => by cases u <;> simp [startup]))
  have empty : endBank .payload = [] := (aux _ (fun _ => by simp)).trans
    ((installStacks_outside base decoded (fun u => by cases u <;> simp [startup])).trans payload)
  have site (i : TeamSite.Port r k (m*g)) : endBank (.site i) = final i :=
    installStacks_at (fun _ _ h => Endpoint.Port.site.inj h) mid final i
  obtain ⟨time, hb, out, endRun, preserve⟩ := close_run P lib sg live last pub z.logged block' left'
    elapsed' max stamp rest endBank (fun i => (site (.clock i)).trans (finalClock i)) empty temp
  rw [stream] at endRun
  exact ⟨t+steps+time, by omega, out, (first.trans body).trans (close_lift P lib weights accOut endRun), fun i => (preserve i).trans (site i)⟩

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyOperandExprProof

/-! # Arithmetic correctness and word bounds for compact tally descriptors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open RoutingISA

variable (f : Frame) (k : Kind) {w : ℕ} (fit : f.Fits k w)
include fit

/-- Every expression for a reference uses a positive divisor exactly when it is executed. -/
theorem refExpr_correct (pub : Arg → ℕ) (z : NatState) (i : ℕ) (h : i<f.nrefs k)
    (load : f.Loaded z.reg) (idx : z.reg 40=i) (unit : z.reg 43=1) :
    (refExpr k).safeReadOnly w pub z.mem z.reg ∧
      (refExpr k).evalNat pub z.mem z.reg 50=f.refValue k i := by
  have hend := fit.externalEnd
  obtain ⟨_,_,width,_,_,_,ext,_,_,_⟩ := load
  cases k with
  | unary =>
    simp [refExpr,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,Frame.refValue,ext,idx]
    omega
  | count =>
    change i<f.gadgets*f.width at h
    change f.external+f.gadgets*f.width<2^w at hend
    have hp : 0<f.width := by
      by_contra! hz
      have e : f.width=0 := by omega
      simp [e] at h
    have modlt := Nat.mod_lt i hp
    have modle := Nat.mod_le i f.width
    have divlt := (Nat.div_lt_iff_lt_mul hp).mpr h
    have prod := Nat.mul_le_mul_right f.width (Nat.succ_le_of_lt divlt)
    rw [Nat.succ_mul] at prod
    have split := Nat.div_add_mod' i f.width
    simp [refExpr,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
      idx,unit,width,ext,Frame.refValue]
    omega

/-- The physical row contains exactly the five fields expected by the operand
materializer, including the last cursor, on all marked copies and all gadgets. -/
theorem fieldExpr_correct (pub : Arg → ℕ) (z : NatState) (i : ℕ) (h : i<5*f.nrows k)
    (load : f.Loaded z.reg) (idx : z.reg 40=i) (unit : z.reg 43=1) :
    (fieldExpr k).safeReadOnly w pub z.mem z.reg ∧
      (fieldExpr k).evalNat pub z.mem z.reg 50=f.field k i := by
  obtain ⟨par,_,width,zeroAddr,side,copies,_,_,refs,_⟩ := load
  have hsmall := fit.small
  have sBound := fit.sideEnd
  have rBound := fit.refsEnd
  have cBound := fit.coordinateEnd
  have row : i/5<f.nrows k := by omega
  cases k with
  | unary =>
    change i/5<f.marked*f.copies at row
    change f.refs+f.marked*f.copies<2^w at rBound
    have hp : 0<f.copies := by
      by_contra! hz
      have e : f.copies=0 := by omega
      simp [e] at row
    have source : i/5/f.copies<f.marked := (Nat.div_lt_iff_lt_mul hp).mpr row
    by_cases c0 : i%5=0 <;> by_cases c1 : i%5=1 <;> by_cases c2 : i%5=2 <;> by_cases c3 : i%5=3 <;>
      simp [fieldExpr,Frame.field,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
        idx,unit,copies,side,refs,c0,c1,c2,c3] <;> omega
  | count =>
    change i/5<f.gadgets at row
    change f.refs+f.gadgets*f.width<2^w at rBound
    have prod := Nat.mul_le_mul_right f.width (Nat.succ_le_of_lt row)
    rw [Nat.succ_mul] at prod
    by_cases c0 : i%5=0 <;> by_cases c1 : i%5=1 <;> by_cases c2 : i%5=2 <;> by_cases c3 : i%5=3 <;>
      simp [fieldExpr,Frame.field,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
        idx,unit,width,zeroAddr,par,refs,c0,c1,c2,c3] <;> omega

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyPacketEvidence

/-! # Interpreting the emitted references at an owned cube vertex -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacketEmit

open VPVNP.BurstRAM RoutingISA Cube Cube.Tally VPVNP.MotifBase DiagonalTallyGather
open DiagonalTallyMaterialize (digitRefsAt)

variable {n b h K s D w : ℕ}

/-- The selected packet term and the physical assignment at one owned vertex.
Only attached ends and incident edges are required by the native execution. -/
structure Visit (n b h K s : ℕ) where
  /-- Runtime address of this packet’s bit bank. -/
  base : ℕ
  /-- Selected cube summand supplied to all incident groups. -/
  selector : Selector n K h
  /-- Cube vertex owned by the current processor group. -/
  vertex : Vertex (n+1)
  /-- Demand-end words of the assigned packet. -/
  ends : Ends n → Fin (h*b) → Bool
  /-- One shared assignment for each directed supply edge. -/
  supply : (e : Edge (n+1)) → Fin (payload (onEdge s) selector.2 e) → Bool

/-- The row of the genuine cube table for this visit. -/
def Visit.entry (v : Visit n b h K s) (D : ℕ) : TableEntry n b h K s :=
  packetEntry D b s v.selector v.vertex v.ends v.supply

/-- The reference vector with its physical addresses and the bits reached in the source bank. -/
noncomputable def Visit.request (v : Visit n b h K s) (f : Frame) (m : ℕ → ℕ) (i : ℕ) :
    DiagonalTallyPacket.Request :=
  ⟨f.refs+i*f.width,(recipe v.selector v.vertex b s).map fun r =>
    let a := r.address v.base f.zeroAddr f.oneAddr
    (a,decide (m a = 1))⟩

/-- The three runtime words written by the physical packet ownership scan. -/
def Visit.tripleAt (v : Visit n b h K s) (m : ℕ → ℕ) (p : ℕ) : Prop :=
  m p=v.base ∧ m (p+1)=(selectorOrder n K h v.selector).val ∧
    m (p+2)=(vertexOrder (n+1) v.vertex).val

/-- A single fixed relative recipe table shared by all packet instances and input lengths. -/
def Frame.recipeAt (f : Frame) (m : ℕ → ℕ) (n b h K s : ℕ) : Prop :=
  f.width = argumentWidth n b h K s ∧ f.vertices = Fintype.card (Vertex (n+1)) ∧
    ∀ (u : Selector n K h) (v : Vertex (n+1)) (j : ℕ) (hj : j<(recipe u v b s).length),
      m (f.recipes+((selectorOrder n K h u).val*f.vertices+(vertexOrder _ v).val)*f.width+j) =
        ((recipe u v b s)[j]).code

private theorem resolve_code (f : Frame) (base : ℕ) (r : Reference) :
    f.resolve base r.code = r.address base f.zeroAddr f.oneAddr := by
  cases r with
  | literal b => cases b <;> rfl
  | packet k =>
    simp [Frame.resolve,Reference.code,Reference.address,show k+2≠1 by omega]

/-- The generated pointer is the relocation of the fixed recipe for this selector and vertex. -/
theorem Visit.generatedRef (v : Visit n b h K s) (f : Frame) (m : ℕ → ℕ) (i : ℕ)
    (hFrame : f.recipeAt m n b h K s) (ht : v.tripleAt m (f.triples+3*i)) {j : ℕ} (hj : j<f.width) :
    f.refValue m (i*f.width+j) = ((recipe v.selector v.vertex b s)[j]'(by rw [recipe_length,← hFrame.1]; exact hj)).address
      v.base f.zeroAddr f.oneAddr := by
  have hw : 0<f.width := Nat.zero_lt_of_lt hj
  have hd : (i*f.width+j)/f.width = i := by
    simp [Nat.mul_comm i f.width,Nat.mul_add_div hw,Nat.div_eq_of_lt hj]
  have hm : (i*f.width+j)%f.width = j := by simp [Nat.add_mod,Nat.mod_eq_of_lt hj]
  obtain ⟨hb,hs,hv⟩ := ht
  simp only [Frame.refValue,Frame.recipeAddr,hd,hm,hb,hs,hv]
  rw [hFrame.2.2 _ _ _ (by rw [recipe_length,← hFrame.1]; exact hj),resolve_code]

private theorem data_as_bits (xs : List ℕ) (ys : List Bool) (he : xs=ys.map Bool.toNat) :
    xs.map (fun a => decide (a=1)) = ys ∧ ∀ a ∈ xs, a=(decide (a=1)).toNat := by
  subst xs
  constructor
  · simp only [List.map_map]
    convert List.map_id ys
    funext b
    cases b <;> rfl
  · intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl

/-- Every generated request has exactly the physical selected-ID lookup index. -/
theorem Visit.request_index (v : Visit n b h K s) (f : Frame) (m : Memory w) (i : ℕ)
    (hb : VertexAt m v.base v.selector v.vertex v.ends v.supply)
    (hzero : (m f.zeroAddr).val=0) (hone : (m f.oneAddr).val=1) (D : ℕ) :
    (v.request f (readings m) i).index = lookupIndex (selectorOrder n K h) (vertexOrder _) (v.entry D) := by
  have he := recipe_reads_at (D := D) m v.base f.zeroAddr f.oneAddr v.selector v.vertex v.ends v.supply hb hzero hone
  have h := (data_as_bits _ _ he).1
  simp only [List.map_map,Function.comp_def] at h
  rw [DiagonalTallyPacket.Request.index,Visit.request]
  simp only [List.map_map,Function.comp_def,readings]
  exact (congrArg (readDigits 0) h).trans (lookupDigits_index _ _ _)

private theorem refsAt_of_index (m : Memory w) (p : ℕ) (xs : List (ℕ × Bool))
    (h : ∀ j, (hj : j<xs.length) → (m (p+j)).val=xs[j].1 ∧ (m xs[j].1).val=xs[j].2.toNat) :
    digitRefsAt m p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    have head := h 0 (by simp)
    refine ⟨by simpa using head.1,by simpa using head.2,ih (p+1) ?_⟩
    intro j hj
    have hx := h j.succ (by simpa using hj)
    rw [List.getElem_cons_succ] at hx
    simpa only [Nat.add_assoc,Nat.add_comm 1 j] using hx

/-- The concrete descriptor and digit vector written by the finite emitter satisfy the
full input predicate of the native lookup loop, with actual local vertex bits. -/
theorem Visit.resident_after_emit (v : Visit n b h K s) (f : Frame) (m m' : Memory w) (i : ℕ)
    (hi : i<f.count) (hFrame : f.recipeAt (readings m) n b h K s)
    (ht : v.tripleAt (readings m) (f.triples+3*i))
    (hb : VertexAt m v.base v.selector v.vertex v.ends v.supply)
    (hz : (m f.zeroAddr).val=0) (ho : (m f.oneAddr).val=1)
    (hbelow : ∀ r ∈ recipe v.selector v.vertex b s, r.address v.base f.zeroAddr f.oneAddr<f.descriptors)
    (hSep : f.descriptors+2*f.count ≤ f.refs) (he : readings m'=f.image (readings m)) :
    (v.request f (readings m) i).resident m' (f.descriptors+2*i) := by
  have len : (v.request f (readings m) i).digits.length = f.width := by
    simp [Visit.request,recipe_length,← hFrame.1]
  have hstart : readings m' (f.descriptors+2*i) = f.refs+i*f.width := by
    rw [he,f.image_descriptor _ hSep (2*i) (by omega)]
    simp [Frame.descValue]
  have hstop : readings m' (f.descriptors+2*i+1) = f.refs+i*f.width+f.width := by
    rw [he, Nat.add_assoc,f.image_descriptor _ hSep (2*i+1) (by omega)]
    simp [Frame.descValue,Nat.mul_add_div (by decide : 0<2),Nat.add_mul,Nat.add_assoc]
  refine ⟨hstart,?_,refsAt_of_index m' _ _ ?_⟩
  · rw [len]; exact hstop
  intro j hj
  rw [len] at hj
  have hlen : j<(recipe v.selector v.vertex b s).length := by rw [recipe_length,← hFrame.1]; exact hj
  let r := (recipe v.selector v.vertex b s)[j]
  have rmem : r ∈ recipe v.selector v.vertex b s := List.getElem_mem hlen
  let addr := r.address v.base f.zeroAddr f.oneAddr
  have hidx : i*f.width+j < f.count*f.width := by
    have h := Nat.mul_le_mul_right f.width hi
    rw [Nat.succ_mul] at h; omega
  have first : readings m' (f.refs+i*f.width+j) = addr := by
    rw [he,Nat.add_assoc,f.image_ref _ _ hidx,v.generatedRef f _ i hFrame ht hj]
  have current : readings m' addr = readings m addr := by
    rw [he,f.image_before _ (by omega) _ (hbelow r rmem)]
  have eq := recipe_reads_at (D := 0) m v.base f.zeroAddr f.oneAddr v.selector v.vertex v.ends v.supply hb hz ho
  have hv := (data_as_bits _ _ eq).2 (readings m addr) (List.mem_map.mpr ⟨r,rmem,rfl⟩)
  simp only [Visit.request,List.getElem_map]
  exact ⟨first,current.trans hv⟩

end DiagonalTallyPacketEmit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAHeaderDecode

/-! # The complete native common-header declaration decoder

The program reads the coordinate and the packed upper-triangular words, writes
the full claimed table, and computes the ordinary column sums in a separate
array. Its success predicate checks every source word in its actual bit range.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open VPVNP.BurstRAM Cube.DeclarationBits Cube.SelectorRead Finset

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem begin_run (l : Layout) (old : ℕ → ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hs : Initial l old (.ofWords s m))
    (rank : readings s 43 = (decoded old l.source l.cw).val) :
    BoundedRun pub mac beginRows s m beginRows.slots (State l old 0) := by
  let z := NatState.ofWords s m
  have v20 : z.reg 20 = l.cw := hs.fixed.cw
  have v21 : z.reg 21 = l.rw := hs.fixed.rw
  have v22 : z.reg 22 = l.header+5 := hs.fixed.chosen
  have v23 : z.reg 23 = 0 := hs.cursor
  have v24 : z.reg 24 = l.source := hs.source
  have v25 : z.reg 25 = 1 := hs.fixed.one
  have v34 : z.reg 34 = l.cap := hs.fixed.cap
  have v43 : z.reg 43 = (decoded old l.source l.cw).val := rank
  have hm : z.mem = old := hs.memory
  have end0 : l.source+l.cw = l.start 0 := by simp [Layout.start,fieldStart,fieldsBefore]
  have small : l.source+l.cw < 2^w := end0 ▸ (l.start_mono (Nat.zero_le _)).trans_lt room.stream
  have safe : beginRows.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [beginRows,Code.block,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,
      Code.evalNat,addressOpFits,v20,v24,v25,v34,small,room.bound]
  apply (beginRows.runFixed pub mac s m safe).mono le_rfl
  rintro t ht
  rw [ht]
  change State l old 0 (beginRows.fixedEval (readings pub) z)
  have keep (j : Reg) (hj : j ≠ 24 ∧ j ≠ 41 ∧ j ≠ 42) :
      (beginRows.fixedEval (readings pub) z).reg j = z.reg j := by
    simp [beginRows,Code.block,Code.fixedEval,Code.evalNat,hj.1,hj.2.1,hj.2.2]
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k⟩ := hs.fixed
  refine ⟨⟨(keep 20 (by decide)).trans a,(keep 21 (by decide)).trans b,(keep 22 (by decide)).trans c,
    (keep 25 (by decide)).trans d,(keep 28 (by decide)).trans e,(keep 29 (by decide)).trans f,
    (keep 30 (by decide)).trans g,(keep 31 (by decide)).trans h,(keep 32 (by decide)).trans i,
    (keep 33 (by decide)).trans j,(keep 34 (by decide)).trans k⟩,(keep 23 (by decide)).trans v23,?_,?_,?_,?_⟩
  · simp (config := {decide := true}) [beginRows,Code.block,Code.fixedEval,Code.evalNat,addressOp,v24,v20,end0]
  · simp (config := {decide := true}) [beginRows,Code.block,Code.fixedEval,Code.evalNat,v21]
  · simp (config := {decide := true}) [beginRows,Code.block,Code.fixedEval,Code.evalNat,addressOp,v25,v34]
  · funext x
    by_cases hx : x = l.header+5 <;>
      simp [beginRows,Code.block,Code.fixedEval,Code.evalNat,Layout.image,v22,v43,hm,hx]

private theorem coordinate_run (l : Layout) (old : ℕ → ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hs : Initial l old (.ofWords s m)) :
    TestRun pub mac reader s m (Cube.SelectorRead.init.slots+l.cw*(Cube.SelectorRead.step.slots+1)+1+(requireLt 43 42).slots)
      (Cube.SelectorRead.Valid old l.source l.cw l.a)
      (fun z => Initial l old z ∧ z.reg 43 = (decoded old l.source l.cw).val) := by
  have end0 : l.source+l.cw = l.start 0 := by simp [Layout.start,fieldStart,fieldsBefore]
  have fit := (end0 ▸ (l.start_mono (Nat.zero_le _)).trans room.stream.le : l.source+l.cw ≤ 2^w)
  have hm : readings m = old := hs.memory
  apply (reader_run (pub := pub) (mac := mac) s m l.source l.cw l.a hs.source hs.width hs.bound
    room.small room.coordWidth fit).mono le_rfl (by rw [hm]) ?_
  rintro z ⟨mem,rank,keep⟩
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k⟩ := hs.fixed
  refine ⟨⟨⟨(keep 20 (by simp [Scratch])).trans a,(keep 21 (by simp [Scratch])).trans b,
    (keep 22 (by simp [Scratch])).trans c,(keep 25 (by simp [Scratch])).trans d,(keep 28 (by simp [Scratch])).trans e,
    (keep 29 (by simp [Scratch])).trans f,(keep 30 (by simp [Scratch])).trans g,(keep 31 (by simp [Scratch])).trans h,
    (keep 32 (by simp [Scratch])).trans i,(keep 33 (by simp [Scratch])).trans j,(keep 34 (by simp [Scratch])).trans k⟩,
    (keep 23 (by simp [Scratch])).trans hs.cursor,(keep 24 (by simp [Scratch])).trans hs.source,
    (keep 41 (by simp [Scratch])).trans hs.width,(keep 42 (by simp [Scratch])).trans hs.bound,
    mem.trans hm⟩,hm ▸ rank⟩

/-- Cost of the coordinate reader and every entry in the rectangular scan. -/
def cost (l : Layout) := setup.slots + (Cube.SelectorRead.init.slots+l.cw*(Cube.SelectorRead.step.slots+1)+1+
  (requireLt 43 42).slots + (beginRows.slots + (l.entries*(entryCost l.rw+1)+1)))

/-- Exact native decoding of every compact field, including rejection of spare
binary codes. The declared table and coordinate are the only changed words. -/
theorem decode_run (l : Layout) (s : Bank w) (m : Memory w) (room : Fits l w)
    (frame : AtFrame l (readings pub) (readings m)) (primary : readings pub 0+63 < 2^w) (header : l.header+12 < 2^w) :
    TestRun pub mac decode s m (cost l) (Valid l (readings m)) (State l (readings m) l.entries) := by
  let old := readings m
  let first := (setup_run pub mac s m l frame room primary header).asTest (by decide)
  let good k := upper l.d l.a k → Cube.SelectorRead.Valid old (l.start k) l.rw (l.cap+1)
  have loop (t : Bank w) (mt : Memory w) (hs : State l old 0 (.ofWords t mt)) :=
    test_counted_loop (pub := pub) (macros := mac) 23 29 step l.entries (fun _ => entryCost l.rw) good (State l old)
      (fun _ _ hz => ⟨hz.cursor,hz.fixed.count⟩)
      (fun k hk u mu hz => step_test l old k u mu room hk hz) 0 (Nat.zero_le _) t mt hs
  apply (first.seq fun t mt hz => (coordinate_run l old t mt room hz).seq fun u mu hp =>
    ((begin_run l old u mu room hp.1 hp.2).asTest (by decide)).seq loop).mono
  · simp [cost]
  · simp [Valid,good,old]
  · exact fun _ hp => hp

/-- Compact decoding followed by the genuine column-total materialization pass. -/
def program : Code := .seq decode HeaderTotals.program

/-- Complete output image of the decoded coordinate, dense claim, and derived totals. -/
def Layout.finalImage (l : Layout) (mem : ℕ → ℕ) :=
  HeaderTotals.image (l.image mem l.entries) l.dense l.totals l.a (l.d*l.d) l.a

/-- The whole decoder including totals returns exactly on valid compact words. It
computes every total in native word operations, bounded by the public cap. -/
theorem program_run (l : Layout) (s : Bank w) (m : Memory w) (room : Fits l w)
    (frame : AtFrame l (readings pub) (readings m)) (primary : readings pub 0+63 < 2^w) (header : l.header+12 < 2^w)
    (totalsRoom : l.totals+l.a ≤ 2^w) (different : l.dense+l.entries ≤ l.totals ∨ l.totals+l.a ≤ l.dense)
    (sumRoom : l.d*l.d*l.cap < 2^w) :
    TestRun pub mac program s m (cost l + HeaderTotals.cost l.a (l.d*l.d)) (Valid l (readings m))
      (fun z => z.mem = l.finalImage (readings m)) := by
  let old := readings m
  have dec := decode_run (pub := pub) (mac := mac) l s m room frame primary header
  have strengthened : TestRun pub mac decode s m (cost l) (Valid l old)
      (fun z => State l old l.entries z ∧ Valid l old) := by
    exact ⟨fun ok => (dec.complete ok).mono le_rfl (fun _ hp => ⟨hp,ok⟩),
      fun r => ⟨(dec.sound r).1,(dec.sound r).2,(dec.sound r).1⟩⟩
  apply (strengthened.seq (b := HeaderTotals.program) (cb := HeaderTotals.cost l.a (l.d*l.d))
    (ob := True) (Q := fun z => z.mem = l.finalImage old) ?_).mono le_rfl (by simp [old]) (fun _ hp => hp)
  rintro t mt ⟨hs,valid⟩
  have hm : readings mt = l.image old l.entries := hs.memory
  have bounded (j : ℕ) (hj : j < l.a) (k : ℕ) (hk : k < l.d*l.d) :
      readings mt (l.dense+k*l.a+j) ≤ l.cap := by
    have key : k*l.a+j < l.entries := by
      calc _ < (k+1)*l.a := by rw [Nat.add_mul]; omega
           _ ≤ _ := Nat.mul_le_mul_right _ hk
    rw [hm]
    have inside : l.dense ≤ l.dense+k*l.a+j ∧ l.dense+k*l.a+j < l.dense+l.entries := by omega
    simp only [Layout.image,ite_eq_left inside,show l.dense+k*l.a+j-l.dense = k*l.a+j by omega,Layout.value]
    split
    · exact Nat.le_of_lt_succ ((valid.2 _ key ‹_›).2)
    · exact Nat.zero_le _
  apply ((HeaderTotals.run pub mac t mt l.dense l.totals l.a (l.d*l.d) l.cap hs.fixed.dense hs.fixed.totals
    hs.fixed.a hs.fixed.rows (by have := room.small; omega) room.denseEnd totalsRoom different sumRoom bounded).asTest (by decide)).mono
    le_rfl Iff.rfl
  intro z hz
  simpa only [hm,Layout.finalImage] using hz

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyCubeSuffix

/-! # Building cube tally operands from the chosen ID array -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCubeSuffix

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM
open DiagonalTallyPacketEmit (written written_before written_at written_step)

/-- Dimensions and physical addresses of the append operation. -/
structure Frame where
  /-- Number of existing private-cell operands. -/
  prior : ℕ
  /-- Number of actual owned cube vertices. -/
  count : ℕ
  /-- Beginning of the five-word operand table. -/
  descriptors : ℕ
  /-- Actual output of the selected cube ID reader. -/
  ids : ℕ
  /-- Source word holding zero. -/
  zeroAddr : ℕ
  /-- Number of parameter coordinates before the gadget bank. -/
  parameters : ℕ

/-- Actual frame seeds supplied by the cell pass and packet-vertex pass. -/
def Frame.resident (f : Frame) (d : ℕ) (m : ℕ → ℕ) : Prop :=
  m (d+35)=f.prior ∧ m (d+46)=f.count ∧ m (d+44)=f.descriptors ∧
    m (d+71)=f.ids ∧ m (d+81)=f.zeroAddr ∧ m (d+95)=f.parameters

/-- Start of the cube suffix following all previously checked cell summaries. -/
def Frame.start (f : Frame) : ℕ := f.descriptors+5*f.prior

/-- Runtime descriptor fields. The frame word at slot 82 already contains the address
of a true literal word and is therefore a one-element reference vector. -/
def Frame.field (f : Frame) (d i : ℕ) : ℕ :=
  let k := i%5
  if k=0 then f.parameters else if k=1 then f.ids+i/5 else if k=2 then d+82 else if k=3 then d+83 else f.zeroAddr

/-- Complete suffix writes and final update of the dynamic operand count. -/
def Frame.image (f : Frame) (d : ℕ) (m : ℕ → ℕ) : ℕ → ℕ :=
  Function.update (written f.start (f.field d) m (5*f.count)) (d+35) (f.prior+f.count)

/-- Read the old count and public addresses, prepare the suffix cursor and directory
addresses, and compute the final count. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 3,.constant 4 5,
  readFrame 5 62 63 35,readFrame 6 62 63 46,readFrame 7 62 63 44,readFrame 8 62 63 71,
  readFrame 9 62 63 81,readFrame 10 62 63 95,.publicWord 11 0,.constant 12 82,
  .binary .add 11 11 12,.binary .add 12 11 1,.binary .mul 13 4 5,.binary .add 13 7 13,
  .copy 14 6,.binary .add 15 5 6,.copy 16 0]

/-- Write the five words for a single vertex, including a dynamic ID pointer and
the directory word serving as a one-element vector of literal-bit addresses. -/
def step : Code := .block [.binary .mul 19 4 16,.binary .add 20 13 19,.binary .add 18 8 16,
  .store 20 10,.binary .add 20 20 1,.store 20 18,.binary .add 20 20 1,.store 20 11,
  .binary .add 20 20 1,.store 20 12,.binary .add 20 20 1,.store 20 9,.binary .add 16 16 1]

/-- Write every cube operand and install the total cell-plus-cube record count. -/
def appendCubeOperands : Code := .block [setup,.whileLt 16 14 step,writeFrame 15 62 63 35]

private structure State (f : Frame) (d i : ℕ) (orig : ℕ → ℕ) (z : NatState) : Prop where
  z0 : z.reg 0=0
  z1 : z.reg 1=1
  z2 : z.reg 2=2
  z3 : z.reg 3=3
  z4 : z.reg 4=5
  ids : z.reg 8=f.ids
  zeroAddr : z.reg 9=f.zeroAddr
  parameters : z.reg 10=f.parameters
  oneRef : z.reg 11=d+82
  oneEnd : z.reg 12=d+83
  start : z.reg 13=f.start
  count : z.reg 14=f.count
  total : z.reg 15=f.prior+f.count
  cursor : z.reg 16=i
  mem : z.mem=written f.start (f.field d) orig (5*i)

variable {w : ℕ}

private theorem step_runs (f : Frame) (d : ℕ) (orig : ℕ → ℕ) (i : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (hi : i<f.count) (hroom : f.start+5*f.count<2^w) (hid : f.ids+f.count<2^w)
    (hs : State f d i orig (.ofWords s m)) :
    BoundedRun pub mac step s m step.slots (State f d (i+1) orig) := by
  let z := NatState.ofWords s m
  change State f d i orig z at hs
  have init := hs
  obtain ⟨z0,z1,z2,z3,z4,idb,zAddr,par,oRef,oEnd,start,count,total,cursor,mem⟩ := hs
  have safe : step.fixedSafe w (readings pub) z := by
    simp [step,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,addressOp,z1,z4,idb,start,cursor]
    omega
  apply (step.runFixed pub mac s m safe).mono le_rfl
  intro z' eq
  rw [eq]
  change State f d (i+1) orig (step.fixedEval (readings pub) z)
  constructor
  case cursor => simp [step,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,cursor,z1]
  case mem =>
    simp [step,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,z1,z4,idb,zAddr,par,
      oRef,oEnd,start,cursor,mem]
    rw [show 5*(i+1) = 5*i+1+1+1+1+1 by omega]
    conv_rhs => rw [← written_step,← written_step,← written_step,← written_step,← written_step]
    simp [Frame.field,Nat.mul_add_div (by decide : 0<5),Nat.add_assoc]
  all_goals
    rwa [Code.fixedEval_protected step _ z (show step.protects 16 = true by decide) _ (by decide)]

/-- Exact native assembly of the cube suffix. The preceding cell descriptors survive
when the frame and operand banks occupy disjoint intervals. -/
theorem appendCubeOperands_runs (f : Frame) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hr : f.resident (pub 0).val (readings m))
    (hdir : (pub 0).val+95<2^w) (hspace : f.start+5*f.count<2^w)
    (hids : f.ids+f.count<2^w) :
    ∃ es t mt, Runs pub mac appendCubeOperands s m es t mt ∧
      traceCost es ≤ setup.slots+f.count*(step.slots+1)+1+(writeFrame 15 62 63 35).slots ∧
      readings mt=f.image (pub 0).val (readings m) ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) := by
  obtain ⟨prior,count,desc,ids,zeroAddr,param⟩ := hr
  simp only [readings] at prior count desc ids zeroAddr param
  change f.descriptors+5*f.prior+5*f.count<2^w at hspace
  have hw : w≠0 := by rintro rfl; simp at hdir
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [setup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
      readings,Function.update,addressOpFits,addressOp,hw,prior,count,desc] at ⊢
    omega
  obtain ⟨a,t,ra,ha,ht⟩ := setup.runReadOnly pub mac m s safe
  have init : State f (pub 0).val 0 (readings m) (.ofWords t m) := by
    constructor
    case mem => funext j; simp [written,NatState.ofWords]
    all_goals
      change readings t _ = _
      rw [ht]
      simp (config := {decide := true}) [setup,readFrame,Code.block,Code.evalNat,readings,Function.update,addressOp,
        prior,count,desc,ids,zeroAddr,param,Frame.start]
  obtain ⟨b,u,mu,rb,hb,hu⟩ := run_counted_loop pub mac 16 14 step f.count step.slots
    (fun i => State f (pub 0).val i (readings m)) (fun _ _ h => ⟨h.cursor,h.count⟩)
    (fun i hi su mu h => step_runs f _ _ i pub mac su mu hi hspace hids h) 0 (by omega) t m init
  let z := NatState.ofWords u mu
  have endSafe : (writeFrame 15 62 63 35).fixedSafe w (readings pub) z := by
    simp [writeFrame,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,readings]; omega
  obtain ⟨c,y,my,rc,hc,hy⟩ := (writeFrame 15 62 63 35).runFixed pub mac u mu endSafe
  have run := ra.seq (rb.seq rc)
  refine ⟨_,_,_,run,?_,?_,DiagonalTallyRAM.ordinary_run (show DiagonalTallyRAM.ordinary appendCubeOperands = true by decide) run⟩
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+traceCost c) ≤ _
    simp only [Nat.sub_zero] at hb
    omega
  · have h := congrArg NatState.mem hy
    change readings my=((writeFrame 15 62 63 35).fixedEval (readings pub) z).mem at h
    rw [h]
    change State f (pub 0).val f.count (readings m) z at hu
    simp [writeFrame,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,Frame.image,
      hu.total,hu.mem,readings]

end DiagonalTallyCubeSuffix

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedScatterPacket

/-! # Native callback scattering one selected packet in the owned-row traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.VertexIndex VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

variable {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Common, choice-free part of every path through an owned packet. -/
def ownedPrefix (n K h : ℕ) : Code := .seq (copySelectors n K h) decodeOwner

/-- Full native callback at a valid packet trial. -/
def ownedPacket (n b h K s : ℕ) : Code := .seq (ownedPrefix n K h) (scatterPacket n b h K s)

/-- Tick allowance for a packet callback with its actual radix table and reserved rectangle. -/
def ownedPacketCost (n b h K s : ℕ) : ℕ :=
  4 * selectorWidth n K h + 3 + decodeOwnerCost n (selectorWidth n K h) +
  (2 * (Fintype.card (Selector n K h) + (n+1)) + 4 * bodyWidth n b h s + 4)

/-- The physical copy of a selector stores the bits expected by the ordinary reader. -/
theorem selectorImage_stored (m : Memory w) (base : ℕ) (u : Selector n K h) (one : 1 < 2^w) :
    SelectorRead.Stored (readings (image (selectorPositions u) base m)) base u := by
  intro j
  let bit := VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
    (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ j
  have hit := image_at (selectorPositions u) base m
    ⟨j.val, by simpa only [selectorPositions,List.length_ofFn] using j.isLt⟩ (b := bit)
    (by simp [bit,selectorPositions,Position.value])
  exact (congrArg Fin.val hit).trans (word_val _ _ (bit.toNat_le.trans_lt one))

/-- The prefix contains neither nondeterministic bits nor private calls. -/
theorem ownedPrefix_deterministic : (ownedPrefix n K h).deterministic = true := by
  have prog (k : ℕ) : (program (List.replicate k .selector)).deterministic = true := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ,program,Code.deterministic,ih,Bool.and_true]
      decide
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide,prog _⟩,by decide⟩

/-- Every valid prefix returns the real selector and owner keys, leaving the two routed
cursors at the end of the selector copy and the beginning of the crossing stream. -/
theorem ownedPrefix_run (src : Set ℕ) (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (u : Selector n K h) (c : Cursor) (r : Bank w) (m : Memory w)
    (entry : OwnerInput (K := K) (h := h) p i high r) (sel : r 36 = word w c.selector)
    (cross : r 37 = word w c.crossing) (addr : readings r 24 = c.dest)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (room : c.dest + selectorWidth n K h ≤ 2^w)
    (input : Prepared src (selectorPositions u) c m) :
    ∃ t es, Runs pub mac (ownedPrefix n K h) r m es t (image (selectorPositions u) c.dest m) ∧
      TraceOK es [] es.length ∧ traceCost es ≤ 4*selectorWidth n K h+3+decodeOwnerCost n (selectorWidth n K h) ∧
      (advance (selectorPositions u) c).loaded t ∧ t 43 = word w (selectorOrder n K h u).val ∧
      t 44 = word w (2^i.val) ∧ t 45 = wordBit w (ownerBit i p.1.2 high) ∧
      ∀ j : Reg, j.val < 36 → t j = r j := by
  have base : r 24 = word w c.dest :=
    Fin.ext (addr.trans (word_val _ _ (addr ▸ (r 24).isLt)).symm)
  obtain ⟨a,es,copy,copied,cost,loaded,keep⟩ := copySelectors_run pub mac src u c r m sel cross base input
  let bank := image (selectorPositions u) c.dest m
  have one : 1 < 2^w := (Nat.one_le_pow (n+1) 2 (by decide)).trans_lt ((le_max_right ..).trans_lt fit)
  have safe (j : Reg) (hj : j.val < 36) : a j = r j :=
    keep j ((by decide : ∀ j : Reg, j.val < 36 → j ∉ ([36,37,38,59,60] : List Reg)) j hj)
  have owner : OwnerInput (K := K) (h := h) p i high a := by
    rcases entry with ⟨hu,ho,hg,ha,hn,hw,hk⟩
    exact ⟨(congrArg Fin.val (safe 15 (by decide))).trans hu,(congrArg Fin.val (safe 25 (by decide))).trans ho,
      (congrArg Fin.val (safe 3 (by decide))).trans hg,(congrArg Fin.val (safe 4 (by decide))).trans ha,
      (congrArg Fin.val (safe 5 (by decide))).trans hn,(congrArg Fin.val (safe 8 (by decide))).trans hw,
      (congrArg Fin.val (safe 9 (by decide))).trans hk⟩
  obtain ⟨t,fs,decode,clear,budget,key,place,side,frame⟩ := decodeOwner_run
    (pub := pub) (mac := mac) p i high u a bank c.dest owner
    ((congrArg Fin.val (safe 24 (by decide))).trans addr) (selectorImage_stored m c.dest u one) fit room
  have untouched (j : Reg) (hj : j.val < 39 ∨ j = 59) : t j = a j :=
    frame j ((by decide : ∀ j : Reg, j.val < 39 ∨ j = 59 → j ∉ decodeScratch) j hj)
  refine ⟨t,es++fs,copy.seq decode,by simpa using copied.append clear,
    (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cost budget),?_,key,place,side,
    fun j hj => (untouched j (.inl (by omega))).trans (safe j hj)⟩
  exact ⟨(untouched 36 (by decide)).trans loaded.1,(untouched 37 (by decide)).trans loaded.2.1,
    (untouched 38 (by decide)).trans loaded.2.2.1,(untouched 59 (by decide)).trans loaded.2.2.2⟩

/-- A complete selected-packet execution produces the prescribed two-stage bank image.
Only locally owned positions consume choices; every other event has positive sign as well.
All low registers survive for the enclosing trial and symbol-row loops. -/
theorem ownedPacket_run (src : Set ℕ) (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (u : Selector n K h) (c : Cursor) (r : Bank w) (m : Memory w)
    (entry : OwnerInput (K := K) (h := h) p i high r) (sel : r 36 = word w c.selector)
    (cross : r 37 = word w c.crossing) (addr : readings r 24 = c.dest)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (room : c.dest + selectorWidth n K h ≤ 2^w)
    (input : Prepared src (selectorPositions u) c m)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool)
    (body : Prepared src (bodyPositions u i (ownerBit i p.1.2 high) x z) (advance (selectorPositions u) c)
      (image (selectorPositions u) c.dest m)) :
    let ps := bodyPositions u i (ownerBit i p.1.2 high) x z
    let mid := advance (selectorPositions u) c
    ∃ t es, Runs pub mac (ownedPacket n b h K s) r m es t (image ps mid.dest (image (selectorPositions u) c.dest m)) ∧
      TraceOK es ((ps.map Position.digit).flatMap Digit.choices) es.length ∧
      traceCost es ≤ ownedPacketCost n b h K s ∧ (advance ps mid).loaded t ∧
      ∀ j : Reg, j.val < 36 → t j = r j := by
  intro ps mid
  obtain ⟨a,es,pre,clear,hcost,loaded,key,place,side,keep⟩ :=
    ownedPrefix_run (pub := pub) (mac := mac) src p i high u c r m entry sel cross addr fit room input
  obtain ⟨t,fs,run,trace,budget,hfinal,frame⟩ := scatterPacket_run pub mac src u i (ownerBit i p.1.2 high) a
    (image (selectorPositions u) c.dest m) mid loaded key place side fit x z body
  refine ⟨t,es++fs,pre.seq run,by simpa using clear.append trace,
    (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hcost budget),hfinal,?_⟩
  intro j hj
  exact (frame j ((by decide : ∀ j : Reg, j.val < 36 → j ∉ ([36,37,38,58,60] : List Reg)) j hj)).trans (keep j hj)

/-- Given its deterministic prefix, every native return has precisely the digit realization
of the dispatched owner, including the exact chronology of the prefix and the digit actions. -/
theorem ownedPacket_iff {u : Selector n K h} {i : Fin (n+1)} {owner : Bool} {r a : Bank w}
    {m ma : Memory w} {pre} (preRun : Runs pub mac (ownedPrefix n K h) r m pre a ma)
    (one : a 59 = 1) (key : a 43 = word w (selectorOrder n K h u).val)
    (place : a 44 = word w (2^i.val)) (side : a 45 = wordBit w owner)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w) {es t mt} :
    Runs pub mac (ownedPacket n b h K s) r m es t mt ↔
      ∃ ds : List Digit, ds.map Digit.mode = bodyModes b s u i owner ∧
        let e := result ds (Function.update a (58 : Reg) 0) ma
        es = pre ++ (List.replicate (dispatchTicks (selectorOrder n K h u) i owner) (tick w) ++ e.trace) ∧
          t = e.bank ∧ mt = e.mem := by
  constructor
  · intro whole
    obtain ⟨ls,fs,y,my,htr,head,tail⟩ := Runs.seq_iff.mp whole
    obtain ⟨rfl,rfl,rfl⟩ := head.unique_of_deterministic ownedPrefix_deterministic preRun
    obtain ⟨ds,modes,ht,bank,mem⟩ := (scatterPacket_iff u i owner _ _ one key place side fit).mp tail
    exact ⟨ds,modes,htr.trans (congrArg (_ ++ ·) ht),bank,mem⟩
  · rintro ⟨ds,modes,rfl,rfl,rfl⟩
    exact preRun.seq ((scatterPacket_iff u i owner _ _ one key place side fit).mpr ⟨ds,modes,rfl,rfl,rfl⟩)

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedScatterSingleRow

/-! # Actual native scatter through the full singleton-candidate row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.SingleRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned VPVNP.BurstRAM DiagonalResidueRAM Finset

variable {w n d len : ℕ} (D : SingleRowData n d len)

/-- Fixed ABI of the singleton-row loop on entry. -/
structure Entry (s : Bank w) : Prop where
  /-- Constant zero. -/
  zero : readings s 0 = 0
  /-- Unit word used by the trial counter. -/
  one : readings s 1 = 1
  /-- Symbol alphabet. -/
  radix : readings s 10 = d
  /-- Number of complete tails after fixing one coordinate. -/
  tails : readings s 11 = d^n
  /-- Place value of the grouping symbol. -/
  place : readings s 12 = d^D.axis.val
  /-- Ordered source symbol. -/
  left : readings s 14 = D.left.val
  /-- Ordered destination symbol. -/
  right : readings s 15 = D.right.val
  /-- Starting trial index. -/
  start : readings s 18 = 0
  /-- Number of ordered pair trials. -/
  bound : readings s 19 = singlePairTrials n d
  /-- Width of one singleton interval. -/
  width : readings s 21 = len
  /-- Routed selector cursor at row entry. -/
  selector : s 36 = word w D.selector
  /-- Routed crossing cursor at row entry. -/
  crossing : s 37 = word w D.crossing

/-- Physical state reached after the first `k` ordered label candidates. -/
structure At (initial : Bank w) (mem : Memory w) (k : ℕ) (s : Bank w) (m : Memory w) : Prop where
  /-- All persistent low registers survive except the actual trial counter. -/
  low : ∀ j : Reg, j.val < 24 → j ≠ 18 → s j = initial j
  /-- Word-sized trial cursor. -/
  trial : readings s 18 = k
  /-- The singleton scan consumes no selector words. -/
  selector : s 36 = word w D.selector
  /-- Crossing consumption of exactly the preceding selected off-diagonal intervals. -/
  crossing : s 37 = word w (D.before mem k).1
  /-- Exact sequence of writes from all prior accepted families. -/
  memory : m = (D.before mem k).2

private theorem bump {initial s : Bank w} {mem m : Memory w} {k : ℕ} (one : readings s 1 = 1)
    (trial : readings s 18 = k) (cap : k+1 < 2^w) (low : ∀ j : Reg, j.val < 24 → j ≠ 18 → s j = initial j)
    (sel : s 36 = word w D.selector) (cross : s 37 = word w (D.before mem (k+1)).1)
    (hm : m = (D.before mem (k+1)).2) : D.At initial mem (k+1) (bumpBank s 18) m := by
  have fits : (s 18).val + (s 1).val < 2^w := by
    change readings s 18 + readings s 1 < _
    rwa [trial,one]
  refine ⟨fun j hj hn => (Function.update_of_ne hn ..).trans (low j hj hn),?_,sel,cross,hm⟩
  change ((Function.update s 18 (s 18 + s 1)) 18).val = k+1
  rw [Function.update_self,Fin.val_add_eq_of_add_lt fits]
  exact congrArg₂ Nat.add trial one

/-- Private bits consumed by one family: all its singleton bits on the diagonal, none across
distinct groups. -/
def localBits (t : Fin (singlePairTrials n d)) :=
  ((D.positions t).map Position.digit).flatMap Digit.choices

/-- Whole native singleton-row scan. Rejected candidates consume no private bit. Every selected
pair scatters the prescribed bits at its real mixed-radix address, advancing the shared stream
only for distinct groups. The complete bound charges the bit loop only at selected pairs. -/
theorem scatterRow_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (initial : Bank w) (m₀ : Memory w) (entry : D.Entry initial)
    (prepared : D.PreparedRow src m₀) (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m₀ ((pub 0).val+56) = d^(n+1)) (bankAt : readings m₀ ((pub 0).val+88) = D.bank)
    (frameFit : (pub 0).val+88 < 2^w) (keys : d^(n+1)*d^(n+1) ≤ 2^w)
    (allocation : D.bank+d^(n+1)*d^(n+1)*len < 2^w) :
    TraceRun pub mac (rowLoop (singleCandidate n) scatterSingle) initial m₀
      (rowChoices D.selected D.localBits)
      ((∑ t : Fin (singlePairTrials n d), (6*n+17+3 + if D.selected t then startSingle.slots+5*len+2 else 1))+1)
      (D.At initial m₀ (singlePairTrials n d)) := by
  let N := singlePairTrials n d
  let I := D.At initial m₀
  let P (t : Fin N) (r : Bank w) (m : Memory w) := I t.val r m ∧
    readings r 24 = (D.codes t).1 ∧ readings r 25 = (D.codes t).2 ∧
    readings r 40 = if D.selected t then 1 else 0
  have cap : N < 2^w := by
    change singlePairTrials n d < _
    rw [← entry.bound]
    exact (initial 19).isLt
  have regs k r m (hi : I k r m) : readings r 18 = k ∧ readings r 19 = N :=
    ⟨hi.trial,(congrArg Fin.val (hi.low 19 (by decide) (by decide))).trans entry.bound⟩
  have prepare (t : Fin N) r m (hi : I t.val r m) :
      TraceRun pub mac (singleCandidate n) r m [] (6*n+17) (P t) := by
    have low (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := congrArg Fin.val (hi.low j hj hn)
    obtain ⟨fitL,fitR,_,_⟩ := D.fits t keys allocation
    obtain ⟨es,y,my,run,cost,addrL,addrR,flag,keep,unchanged⟩ := singleCandidate_run pub mac r m D.axis D.left D.right t
      ((low 0 (by decide) (by decide)).trans entry.zero) ((low 1 (by decide) (by decide)).trans entry.one)
      ((low 10 (by decide) (by decide)).trans entry.radix) ((low 11 (by decide) (by decide)).trans entry.tails)
      ((low 12 (by decide) (by decide)).trans entry.place) ((low 14 (by decide) (by decide)).trans entry.left)
      ((low 15 (by decide) (by decide)).trans entry.right) hi.trial fitL fitR
    have frame := singleCandidate_frame n
    have events := run.unsigned_events frame.1
    refine ⟨es,y,my,run,⟨rfl,List.flatMap_eq_nil_iff.mpr (fun e he => (events e he).1),
      fun e he => (events e he).2⟩,cost,?_,addrL,addrR,flag⟩
    exact ⟨fun j hj hn => (Fin.ext (keep j hj)).trans (hi.low j hj hn),(keep 18 (by decide)).trans hi.trial,
      (run.keepsReg frame.2.1).trans hi.selector,(run.keepsReg frame.2.2).trans hi.crossing,
      (funext fun j => Fin.ext (congrFun unchanged j)).trans hi.memory⟩
  have flag t r m (hp : P t r m) : r 40 = r 1 ↔ D.selected t := by
    obtain ⟨hi,_,_,flag⟩ := hp
    have unit : readings r 1 = 1 := (congrArg Fin.val (hi.low 1 (by decide) (by decide))).trans entry.one
    rw [Fin.ext_iff]
    change readings r 40 = readings r 1 ↔ _
    by_cases h : D.selected t <;> simp [flag,unit,h]
  have visit (t : Fin N) (yes : D.selected t) r m (hp : P t r m) :
      TraceRun pub mac scatterSingle r m (D.localBits t) (startSingle.slots+5*len+2)
        (fun y my => I (t.val+1) (bumpBank y 18) my) := by
    obtain ⟨hi,left,right,_⟩ := hp
    have low (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := congrArg Fin.val (hi.low j hj hn)
    have same : decide (r 14 = r 15) = decide (D.left = D.right) := by
      rw [decide_eq_decide,Fin.ext_iff,Fin.ext_iff]
      change readings r 14 = readings r 15 ↔ _
      rw [show readings r 14 = D.left.val from (low 14 (by decide) (by decide)).trans entry.left,
        show readings r 15 = D.right.val from (low 15 (by decide) (by decide)).trans entry.right]
    have width : (D.bits t).length = len := List.length_ofFn
    have source (j : ℕ) (hj : j ∈ src) : m j = m₀ j :=
      (congrFun hi.memory j).trans (D.before_source m₀ prepared t.val j hj)
    have ready := prepared_congr _ _ _ _ source (prepared t yes)
    obtain ⟨_,_,keyFit,allocFit⟩ := D.fits t keys allocation
    have destFit : singleBase D.bank (d^(n+1)) (D.bits t).length (D.codes t).1 (D.codes t).2+(D.bits t).length < 2^w := by
      simpa only [width,address] using allocFit
    have input : Prepared src (singlePositions (decide (r 14 = r 15)) (D.bits t))
        ⟨D.selector,(D.before m₀ t.val).1,singleBase D.bank (d^(n+1)) (D.bits t).length (D.codes t).1 (D.codes t).2⟩ m := by
      simpa only [same,width,positions,address] using ready
    obtain ⟨y,es,run,trace,cost,cursor,stable⟩ := scatterSingle_run pub mac src (D.bits t) D.bank (d^(n+1))
      (D.codes t).1 (D.codes t).2 D.selector (D.before m₀ t.val).1 r m left right
      ((low 21 (by decide) (by decide)).trans (entry.width.trans width.symm)) hi.selector hi.crossing
      ((congrArg Fin.val (source _ frameZ)).trans zAt) ((congrArg Fin.val (source _ frameBank)).trans bankAt)
      frameFit keyFit destFit input
    have keep (j : Reg) (hj : j.val < 24) : y j = r j :=
      stable j ((by decide : ∀ j : Reg, j.val < 24 → j ∉ ([36,37,38,55,56,57,59,60,62,63] : List Reg)) j hj)
    rw [single_advance,same,width] at cursor
    refine ⟨es,y,_,run,by simpa only [localBits,positions,same] using trace,by simpa only [width] using cost,?_⟩
    apply D.bump ((congrArg Fin.val (keep 1 (by decide))).trans ((low 1 (by decide) (by decide)).trans entry.one))
      ((congrArg Fin.val (keep 18 (by decide))).trans hi.trial) (Nat.succ_le_of_lt t.isLt |>.trans_lt cap)
      (fun j hj hn => (keep j hj).trans (hi.low j hj hn)) cursor.1
    · rw [D.before_visit m₀ t yes]
      simpa only [crossWords,decide_eq_true_eq] using cursor.2.1
    · rw [D.before_visit m₀ t yes]
      simp only [same,width,positions,address,hi.memory]
  have skip (t : Fin N) (no : ¬D.selected t) r m (hp : P t r m) : I (t.val+1) (bumpBank r 18) m := by
    have hi := hp.1
    apply D.bump ((congrArg Fin.val (hi.low 1 (by decide) (by decide))).trans entry.one) hi.trial
      (Nat.succ_le_of_lt t.isLt |>.trans_lt cap) hi.low hi.selector
    · simpa only [D.before_skip m₀ t no] using hi.crossing
    · simpa only [D.before_skip m₀ t no] using hi.memory
  exact traceRow_run (singleCandidate n) scatterSingle (6*n+17) D.selected D.localBits
    (fun _ => startSingle.slots+5*len+2) I P regs prepare flag visit skip initial m₀
    ⟨fun _ _ _ => rfl,entry.start,entry.selector,entry.crossing,rfl⟩

end Cube.Scatter.SingleRowData

end BorderVNP
end Computability
end OAI

end
