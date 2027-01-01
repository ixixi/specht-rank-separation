module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0141
public import OAI.Computability.BorderVNP.PlaneProof.S0252
public import OAI.Computability.BorderVNP.PlaneProof.S0253
public import OAI.Computability.BorderVNP.PlaneProof.S0131
public import OAI.Computability.BorderVNP.PlaneProof.S0098
public import OAI.Computability.BorderVNP.PlaneProof.S0177
public import OAI.Computability.BorderVNP.PlaneProof.S0101
public import OAI.Computability.BorderVNP.PlaneProof.S0159
public import OAI.Computability.BorderVNP.PlaneProof.S0168
public import OAI.Computability.BorderVNP.PlaneProof.S0217

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPadding

/-! # Exact native check of all padding owned by the executing team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM HostScatter Finset

/-- A single owned endpoint stages the actual metadata and verifies its unused interval. -/
def endpoint (side : Bool) : Code :=
  .seq (ownerStep side) (.ifEq 33 29 (.seq (cacheStep side) bits) .nop)

/-- Complete finite instruction fragment from the published frame. -/
def verify : Code := .seq setup (forPairs endpoint)

/-- This fixed constant covers the two metadata stages, owner branch and bit-loop initialization. -/
def overhead := 64

/-- The physical time is linear in the number of candidate pairs plus actual assigned slots. -/
def Layout.budget (l : Layout) (m : ℕ → ℕ) :=
  setup.slots+2+l.count*(2*overhead+2)+bitCost*∑ i ∈ range l.count, (l.assigned m i false+l.assigned m i true)

private theorem keptReady {l : Layout} {a b : NatState} (h : l.Ready a) (keep : Kept a.reg b.reg) : l.Ready b := by
  unfold Layout.Ready at *
  repeat' apply And.intro
  all_goals exact (keep _ (by decide) (by decide)).trans (by tauto)

private theorem branch {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {x y : Reg} {s : Bank w} {m : Memory w} {a b : Code} {cost ok post}
    (test : TestRun pub mac (if s x=s y then a else b) s m cost ok post) :
    TestRun pub mac (.ifEq x y a b) s m (1+cost) ok post := by
  constructor
  · intro good
    obtain ⟨es,t,mt,run,bound,after⟩ := test.complete good
    exact ⟨_,t,mt,Runs.ifEq run,Nat.add_le_add_left bound _,after⟩
  · intro es t mt run
    obtain ⟨_,_,ht⟩ := CellDispatch.eq_split run
    exact test.sound ht

private def good (l : Layout) (before : ℕ → ℕ) (i : ℕ) (side : Bool) :=
  l.owner before i side = l.team → ∀ j < (l.fields before i side).width, before ((l.fields before i side).source j)=0

/-- Nonowned endpoints pay only the owner lookup. Owned endpoints read precisely
their own unused physical slots. All original RAM words survive each test. -/
theorem test_endpoint {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) {i : ℕ} (hi : i<l.count) (side : Bool) (s : Bank w) (m : Memory w)
    (fit : l.Fits w (readings m)) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val=i) :
    TestRun pub mac (endpoint side) s m (overhead+bitCost*l.assigned (readings m) i side)
      (good l (readings m) i side) (fun z => l.Ready z ∧ z.reg 13=i ∧ z.mem=readings m) := by
  let owned := l.owner (readings m) i side = l.team
  let f := l.fields (readings m) i side
  let charge := if owned then (cacheStep side).slots+(2+f.width*bitCost) else 1
  have read := (run_ownerStep pub mac l hi side s m fit ready idx).asTest (by cases side <;> decide)
  apply (read.seq (cb := 1+charge) (ob := good l (readings m) i side) ?_).mono ?_ (by simp) (fun _ => id)
  · intro t mt h
    obtain ⟨rd,ix,who,mem⟩ := h
    have team : (t 29).val=l.team := by unfold Layout.Ready at rd; tauto
    change (t 33).val = l.owner (readings m) i side at who
    change readings mt = readings m at mem
    have actual : t 33=t 29 ↔ owned := by change _ ↔ _ = _; rw [Fin.ext_iff,who,team]
    apply branch
    by_cases yes : owned
    · rw [ite_eq_left (actual.mpr yes)]
      change TestRun _ _ _ _ _ (if owned then _ else _) _ _
      rw [ite_eq_left yes]
      have fit' : l.Fits w (readings mt) := mem.symm ▸ fit
      have load := (run_cacheStep pub mac l hi side t mt fit' rd ix).asTest (by cases side <;> decide)
      apply (load.seq (cb := 2+f.width*bitCost) (ob := ∀ j < f.width, readings m (f.source j)=0) ?_).mono le_rfl ?_ (fun _ => id)
      · intro u mu h
        obtain ⟨rd',ix',cached,same⟩ := h
        have fm : readings mu=readings m := same.trans mem
        rw [mem] at cached
        have cached' : f.Ready (.ofWords u mu) := cached
        have checked := run_bits pub mac f (fit.bits _ hi _ yes) u mu cached'
        refine checked.mono le_rfl (by rw [fm]) ?_
        rintro z ⟨keep,hmem⟩
        exact ⟨keptReady rd' keep,(keep 13 (by decide) (by decide)).trans ix',hmem.trans fm⟩
      · simp [good,f,show l.owner (readings m) i side = l.team from yes]
    · rw [ite_eq_right (fun h => yes (actual.mp h))]
      change TestRun _ _ _ _ _ (if owned then _ else _) _ _
      rw [ite_eq_right yes]
      have pass := ((Code.nop.runFixed pub mac t mt trivial).asTest (by decide))
      refine pass.mono le_rfl (by simp [good,show l.owner (readings m) i side ≠ l.team from yes]) ?_
      rintro z rfl
      exact ⟨rd,ix,mem⟩
  · by_cases yes : owned
    · simp only [charge,yes,ite_true,Layout.assigned,show l.owner (readings m) i side = l.team from yes,f]
      rw [Nat.mul_comm bitCost]
      cases side <;> change _ ≤ 64+_ <;> norm_num [ownerStep,cacheStep,Code.block,Code.slots] <;> omega
    · simp [charge,yes,Layout.assigned,show l.owner (readings m) i side ≠ l.team from yes]
      cases side <;> decide

/-- The complete instruction table accepts exactly when both ends of every owned
padding slot are zero, within the explicit candidate-and-assigned-slot time. -/
theorem test_verify {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame : ℕ) (atFrame : readings pub 0=frame)
    (header : HeaderFits w frame (readings m))
    (fit : (Layout.fromFrame frame (readings m)).Fits w (readings m)) :
    let l := Layout.fromFrame frame (readings m)
    TestRun pub mac verify s m (l.budget (readings m)) (l.Valid (readings m)) (fun z => z.mem=readings m) := by
  intro l
  let stable (z : NatState) := l.Ready z ∧ z.mem=readings m
  let costs i side := overhead+bitCost*l.assigned (readings m) i side
  have init := (run_setup pub mac s m frame atFrame header).asTest (by decide)
  apply (init.seq (cb := pairBudget l.count costs) (ob := l.Valid (readings m)) (Q := fun z => z.mem=readings m) ?_).mono ?_ (by simp) (fun _ => id)
  · intro t mt h
    refine (test_forPairs pub mac endpoint l.count costs (good l (readings m)) stable ?_ ?_ ?_ t mt h).mono le_rfl Iff.rfl (fun _ hz => hz.1.2)
    · intro z hz; exact ⟨hz.1.1,hz.1.2.1,hz.1.2.2.2.2.2.1⟩
    · intro z v hz; refine ⟨?_,hz.2⟩
      simpa (config := {decide := true}) [Layout.Ready] using hz.1
    · intro i hi side u mu h ix
      have mem := h.2
      change readings mu = readings m at mem
      have pass := test_endpoint pub mac l hi side u mu (mem.symm ▸ fit) h.1 ix
      rw [mem] at pass
      exact pass.mono le_rfl Iff.rfl (fun _ z => ⟨⟨z.1,z.2.2⟩,z.2.1⟩)
  · exact (Nat.add_le_add_left (pairBudget_le l.count overhead bitCost costs (l.assigned (readings m)) (fun _ _ _ => le_rfl)) _).trans_eq (by simp [Layout.budget,Nat.add_assoc])

/-- The verifier has no branching instructions that introduce choices or signed factors. -/
theorem verify_unsigned : verify.unsigned = true := by decide

/-- Its native rows have at most one complete return trace, including all guard events. -/
theorem verify_deterministic : verify.deterministic = true := by decide

/-- A complete successful physical scan has a unique positive trace. Every event
consumes the empty choice string. The returned memory is exactly its original image. -/
theorem verify_iff_unique {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame : ℕ) (atFrame : readings pub 0=frame)
    (header : HeaderFits w frame (readings m))
    (fit : (Layout.fromFrame frame (readings m)).Fits w (readings m)) :
    let l := Layout.fromFrame frame (readings m)
    l.Valid (readings m) ↔ ∃! es, ∃ t mt, Runs pub mac verify s m es t mt ∧
      traceCost es ≤ l.budget (readings m) ∧ readings mt = readings m ∧
      ∀ v ∈ es, v.choices = [] ∧ v.sign = .plus := by
  intro l
  have test := test_verify pub mac s m frame atFrame header fit
  constructor
  · intro good
    obtain ⟨es,t,mt,run,time,mem⟩ := test.complete good
    refine ⟨es,⟨t,mt,run,time,mem,?_⟩,?_⟩
    · exact run.unsigned_events verify_unsigned
    · rintro other ⟨u,mu,h,_,_,_⟩
      exact (h.unique_of_deterministic verify_deterministic run).1
  · rintro ⟨es,⟨t,mt,run,_,_,_⟩,_⟩
    exact (test.sound run).1

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedVertexCallback

/-! # Restoring static selector widths inside the owned packet scan

The persistent loop bank carries the selector width and range in registers
8 and 9. Two copies install them for the checked reader before the callback.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.VertexIndex VPVNP.BurstRAM

/-- Copy the preserved selector dimensions to the selector reader's registers. -/
def selectorShape : Code := .seq (.copy 41 8) (.copy 42 9)

/-- Full owned-row callback with the static width and count restored. -/
def vertexCallback : Code := .seq selectorShape emitPacket

/-- Reading, validating and emitting the selected vertices costs two width
copies in addition to the selector-and-writer cost. The output bank starts at
the old cursor, and all persistent words other than the new cursor survive. -/
theorem vertexCallback_run {w n d blocks : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool) (s : Bank w) (m : Memory w)
    {bank out width count : ℕ}
    (upper : readings s 15 = (p.1.1 i).val.2.val) (ori : readings s 25 = p.1.2.toNat)
    (group : readings s 3 = (groupSymbol p i high).val) (coord : readings s 4 = i.val)
    (dim : readings s 5 = n) (base : readings s 24 = bank) (cursor : readings s 7 = out)
    (bits : readings s 8 = width) (choices : readings s 9 = count)
    (word : width ≤ w) (input : bank+width ≤ 2^w) (fit : out+3*2^n < 2^w)
    (indices : 2^(n+1) ≤ 2^w) (small : 3 < 2^w) :
    TestRun pub macros vertexCallback s m (2+emitPacketCost n width)
      (SelectorRead.Valid (readings m) bank width count) fun z =>
        z.reg 7 = out+3*2^n ∧
        z.mem = image out bank (SelectorRead.decoded (readings m) bank width).val
          (2^i.val) (ownerBit i p.1.2 high).toNat (readings m) (2^n) ∧
        ∀ j : Reg, j.val < 24 → j ≠ 7 → z.reg j = readings s j := by
  have init := (selectorShape.runFixed pub macros s m ⟨trivial,trivial⟩).asTest (by decide)
  have tail u mu (h : NatState.ofWords u mu = selectorShape.fixedEval (readings pub) (.ofWords s m)) :
      TestRun pub macros emitPacket u mu (emitPacketCost n width)
        (SelectorRead.Valid (readings m) bank width count) fun z =>
        z.reg 7 = out+3*2^n ∧
        z.mem = image out bank (SelectorRead.decoded (readings m) bank width).val
          (2^i.val) (ownerBit i p.1.2 high).toNat (readings m) (2^n) ∧
        ∀ j : Reg, j.val < 24 → j ≠ 7 → z.reg j = readings s j := by
    have keep j (hj : j.val < 41) : readings u j = readings s j :=
      (congrArg (fun z : NatState => z.reg j) h).trans (selectorShape.fixedEval_protected _ _ (by decide) j hj)
    have data : (NatState.ofWords u mu).reg 41 = width ∧ (NatState.ofWords u mu).reg 42 = count ∧
        (NatState.ofWords u mu).mem = readings m := by
      rw [h]
      simp (config := {decide := true}) [selectorShape,Code.fixedEval,Code.evalNat,NatState.ofWords,bits,choices]
    have hm : readings mu = readings m := data.2.2
    have run := emitPacket_run (pub := pub) (macros := macros) p i high u mu ((keep 15 (by decide)).trans upper)
      ((keep 25 (by decide)).trans ori) ((keep 3 (by decide)).trans group)
      ((keep 4 (by decide)).trans coord) ((keep 5 (by decide)).trans dim)
      ((keep 24 (by decide)).trans base) ((keep 7 (by decide)).trans cursor)
      data.1 data.2.1 word input fit indices small
    apply run.mono le_rfl (by rw [hm])
    rintro z ⟨hz,img,stable,_,_⟩
    exact ⟨hz,hm ▸ img,fun j hj hne => (stable j hj hne).trans (keep j (by omega))⟩
  exact (init.seq tail).mono le_rfl (by simp) (fun _ h => h)

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPacket

/-! # Native scatter of an actual selected cube packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

variable {n b h K s w : ℕ}

/-- Initialize the packet-bank cursor and the constant needed by both scatter calls. -/
def startPacket : Code := .block [.copy 38 24,.constant 59 1]

/-- The first call copies the complete common selector into its reserved prefix. -/
def copySelectors (n K h : ℕ) : Code :=
  .seq startPacket (program (List.replicate (selectorWidth n K h) .selector))

private theorem selectorModes (u : Selector n K h) :
    (selectorPositions u).map (fun p => p.digit.mode) = List.replicate (selectorWidth n K h) .selector := by
  simp only [selectorPositions,List.map_ofFn,Function.comp_def,Position.digit,Digit.mode,List.ofFn_const]

/-- The reserved selector prefix has one position per selector digit. -/
theorem selectors_advance (u : Selector n K h) (c : Cursor) :
    advance (selectorPositions u) c = ⟨c.selector+selectorWidth n K h,c.crossing,c.dest+selectorWidth n K h⟩ := by
  rw [advance_counts]
  let bs := List.ofFn fun j : Fin (selectorWidth n K h) =>
    VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
      (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ j
  have eq : selectorPositions u = bs.map Position.selector := by simp [selectorPositions,bs,Function.comp_def]
  have fields (l : List Bool) : (l.map Position.selector).filterMap Position.selectorBit = l ∧
      (l.map Position.selector).filterMap Position.crossBit = [] := by
    induction l with
    | nil => exact ⟨rfl,rfl⟩
    | cons b l ih => simp [List.filterMap_cons,Position.selectorBit,Position.crossBit,ih]
  rw [eq,(fields bs).1,(fields bs).2]
  simp [bs]

/-- Copy the selector from routed source words before the ordinary selector reader decodes its radix index. -/
theorem copySelectors_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (u : Selector n K h) (c : Cursor) (r : Bank w) (m : Memory w)
    (sel : r 36 = word w c.selector) (cross : r 37 = word w c.crossing) (base : r 24 = word w c.dest)
    (input : Prepared src (selectorPositions u) c m) :
    ∃ t es, Runs pub mac (copySelectors n K h) r m es t (image (selectorPositions u) c.dest m) ∧
      TraceOK es [] es.length ∧ traceCost es ≤ 4*selectorWidth n K h+3 ∧
      (advance (selectorPositions u) c).loaded t ∧
      ∀ j : Reg, j ∉ ([36,37,38,59,60] : List Reg) → t j = r j := by
  let pre := effect false r m startPacket
  have runs := effect_runs pub mac false r m startPacket (by decide)
  have hm : pre.mem = m := rfl
  have hc : c.loaded pre.bank := by
    simp (config := {decide := true}) [pre,startPacket,Code.block,effect,Cursor.loaded,Function.update,sel,cross,base]
    rfl
  let ps := selectorPositions u
  let ds := ps.map Position.digit
  let tail := result ds pre.bank m
  have rt := program_run pub mac ds pre.bank m
  have modes : ds.map Digit.mode = List.replicate (selectorWidth n K h) .selector := by
    simpa [ds,ps,List.map_map,Function.comp_def] using selectorModes u
  rw [modes] at rt
  obtain ⟨ready,mem,keep⟩ := result_image src ps c pre.bank m hc input
  have trace := result_trace ds pre.bank m
  have empty : ds.flatMap Digit.choices = [] := by simp [ds,ps,selectorPositions,Position.digit,Digit.choices]
  have len : ds.length = selectorWidth n K h := by simp [ds,ps,selectorPositions]
  have head : TraceOK pre.trace [] pre.trace.length := by simp [pre,startPacket,Code.block,effect,TraceOK,tick]
  have cost : traceCost pre.trace = 2 := rfl
  refine ⟨tail.bank,pre.trace++tail.trace,?_,?_,?_,ready,?_⟩
  · exact mem ▸ runs.seq (hm ▸ rt)
  · simpa [tail,empty] using head.append trace.1
  · change VPVNP.RAMBuckets.cost _ _ ≤ _
    rw [VPVNP.RAMBuckets.cost_append]
    change traceCost pre.trace + traceCost tail.trace ≤ _
    dsimp only [tail]
    rw [cost]
    have bound := trace.2
    rw [len] at bound
    omega
  · intro j hj
    simp at hj
    have eq := keep j (by simp [hj])
    exact eq.trans (by simp [pre,startPacket,Code.block,effect,Function.update,hj])

/-- A fixed table of opcode sequences for every finite selector, axis and owned bit. -/
def scatterPacket (n b h K s : ℕ) : Code :=
  dispatch (fun k i owner => program (bodyModes b s ((selectorOrder n K h).symm k) i owner))

/-- Running the actual finite dispatcher, followed by its selected opcode list, realizes
the prescribed owned packet with exactly the local private bits and the indicated word budget. -/
theorem scatterPacket_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (u : Selector n K h) (i : Fin (n+1)) (owner : Bool) (r : Bank w) (m : Memory w)
    (c : Cursor) (hc : c.loaded r) (key : r 43 = word w (selectorOrder n K h u).val)
    (place : r 44 = word w (2^i.val)) (side : r 45 = wordBit w owner)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool)
    (input : Prepared src (bodyPositions u i owner x z) c m) :
    let ps := bodyPositions u i owner x z
    ∃ t es, Runs pub mac (scatterPacket n b h K s) r m es t (image ps c.dest m) ∧
      TraceOK es ((ps.map Position.digit).flatMap Digit.choices) es.length ∧
      traceCost es ≤ 2*(Fintype.card (Selector n K h)+(n+1))+4*bodyWidth n b h s+4 ∧
      (advance ps c).loaded t ∧ ∀ j : Reg, j ∉ ([36,37,38,58,60] : List Reg) → t j = r j := by
  intro ps
  let u' := Function.update r (58 : Reg) 0
  have reg : c.loaded u' := by simpa (config := {decide := true}) [u',Cursor.loaded,Function.update] using hc
  let ds := ps.map Position.digit
  let tail := result ds u' m
  have rt := program_run pub mac ds u' m
  have modes : ds.map Digit.mode = bodyModes b s u i owner := by
    simpa [ds,ps,List.map_map,Function.comp_def] using bodyModes_eq u i owner x z
  rw [modes] at rt
  obtain ⟨ready,mem,keep⟩ := result_image src ps c u' m reg input
  obtain ⟨trace,cost⟩ := result_trace ds u' m
  let k := selectorOrder n K h u
  let pre := List.replicate (dispatchTicks k i owner) (tick w)
  have head : TraceOK pre [] pre.length := by simp [pre,TraceOK,tick]
  have repCost (j : ℕ) : traceCost (List.replicate j (tick w)) = j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change 1+traceCost (List.replicate j (tick w)) = j+1
      omega
  have headcost : traceCost pre = dispatchTicks k i owner := repCost _
  have len : ds.length = bodyWidth n b h s := by simp [ds,ps,bodyPositions]
  refine ⟨tail.bank,pre++tail.trace,?_,?_,?_,ready,?_⟩
  · apply (dispatch_iff _ _ _ hc.2.2.2 fit).mpr
    refine ⟨k,i,owner,key,place,side,tail.trace,rfl,?_⟩
    have ht : tail.mem = image ps c.dest m := mem
    rw [← ht]
    simpa only [k,Equiv.symm_apply_apply] using rt
  · simpa [tail] using head.append trace
  · change VPVNP.RAMBuckets.cost _ _ ≤ _
    rw [VPVNP.RAMBuckets.cost_append]
    change traceCost pre + traceCost tail.trace ≤ _
    have h := dispatchTicks_le k i owner
    rw [headcost]
    dsimp only [tail]
    rw [len] at cost
    omega
  · intro j hj
    simp at hj
    simpa [u',Function.update,hj] using keep j (by simp [hj])

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedVertexFold

/-! # The packed directory after each owned packet trial

A successful row trial appends exactly one half-cube at the current cursor.
Failed digit trials leave both the cursor and the directory alone. The
resulting initial segment preserves every word below the output bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.Owned Cube.Physical.VertexIndex

variable {n d blocks : ℕ}

/-- Bank address of the actual packet at its globally stable ordinal. -/
def bankAt (base stride : ℕ) (p : Packet n d blocks) := base + packetIndex p * stride

/-- Optional local trial, also defined past the end of the finite counter for
the natural prefix recursion. -/
def packetAtNat (i : Fin (n+1)) (pair : Symbols d) (k : ℕ) : Option (Packet n d blocks) :=
  if hk : k < packetTrials n d blocks then packetTrial i pair ⟨k,hk⟩ else none

/-- Append one packet using the original selector bank and the directory
memory accumulated from earlier packets. -/
def appendPacket (i : Fin (n+1)) (high : Bool) (base stride width : ℕ) (initial : ℕ → ℕ)
    (p : Packet n d blocks) (z : ℕ × (ℕ → ℕ)) : ℕ × (ℕ → ℕ) :=
  let bank := bankAt base stride p
  let selector := (SelectorRead.decoded initial bank width).val
  (z.1+3*2^n, image z.1 bank selector (2^i.val) (ownerBit i p.1.2 high).toNat z.2 (2^n))

/-- Cursor and physical shared memory after the first `k` local row trials. -/
def rowImage (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride width out : ℕ)
    (initial : ℕ → ℕ) : ℕ → ℕ × (ℕ → ℕ)
  | 0 => (out,initial)
  | k+1 =>
    let z := rowImage i pair high base stride width out initial k
    match packetAtNat (blocks := blocks) i pair k with
    | some p => appendPacket i high base stride width initial p z
    | none => z

/-- An owned row's cursor advances monotonically, and the input bank below
the output interval retains all its words. -/
theorem rowImage_frame (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride width out : ℕ)
    (initial : ℕ → ℕ) (k : ℕ) :
    let z := rowImage (blocks := blocks) i pair high base stride width out initial k
    out ≤ z.1 ∧ ∀ addr < out, z.2 addr = initial addr := by
  induction k with
  | zero => exact ⟨le_rfl,fun _ _ => rfl⟩
  | succ k ih =>
    dsimp only at ih ⊢
    rw [rowImage]
    cases h : packetAtNat (blocks := blocks) i pair k with
    | none => exact ih
    | some p =>
      refine ⟨Nat.le_add_right_of_le ih.1, fun a ha => ?_⟩
      exact (image_outside _ _ _ _ _ _ _ a (.inl (ha.trans_le ih.1))).trans (ih.2 a ha)

/-- Addresses past the current append cursor retain the original word. -/
theorem rowImage_above (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride width out : ℕ)
    (initial : ℕ → ℕ) (k : ℕ) :
    let z := rowImage (blocks := blocks) i pair high base stride width out initial k
    ∀ addr, z.1 ≤ addr → z.2 addr = initial addr := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    dsimp only at ih ⊢
    rw [rowImage]
    cases h : packetAtNat (blocks := blocks) i pair k with
    | none => exact ih
    | some p =>
      intro a ha
      exact (image_outside _ _ _ _ _ _ _ a (.inr ha)).trans (ih a ((Nat.le_add_right ..).trans ha))

/-- Once a packet is selected its row order, orientation and global bank address
agree with the arithmetic callback inputs at that counter. -/
theorem selected_fields (i : Fin (n+1)) (pair : Symbols d)
    (t : Fin (packetTrials n d blocks)) (h : packetTrialValid t) :
    let p := (packetRowEquiv i pair ⟨t,h⟩).val
    packetAtNat i pair t.val = some p ∧ p.1.1 i = pair ∧
    p.1.2.toNat = t.val/blocks%2 ∧
    trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val t.val = packetIndex p := by
  refine ⟨by simp [packetAtNat,packetTrial,t.isLt,h],(packetRowEquiv i pair ⟨t,h⟩).property,?_,
    trialPacketIndex_eq i pair ⟨t,h⟩⟩
  change (packetDigits n d blocks t).1.2.toNat = _
  rw [(packetDigits_values t).2.1]
  have hr := Nat.mod_lt (t.val / blocks) (by decide : 0 < 2)
  by_cases he : t.val/blocks%2 = 1
  · simp [he]
  · simp [he]; omega

/-- Selectors in any unchanged prefix have the same validity test and decoded rank. -/
theorem selector_read_congr {x y : ℕ → ℕ} {base width count : ℕ}
    (agree : ∀ j < width, x (base+j) = y (base+j)) :
    SelectorRead.decoded x base width = SelectorRead.decoded y base width ∧
    (SelectorRead.Valid x base width count ↔ SelectorRead.Valid y base width count) := by
  have val : SelectorRead.decoded x base width = SelectorRead.decoded y base width := by
    unfold SelectorRead.decoded
    apply congrArg
    funext j
    rw [agree j.val j.isLt]
  refine ⟨val,?_⟩
  unfold SelectorRead.Valid
  rw [val]
  exact and_congr_left' (forall_congr' fun j => imp_congr_right fun hj => by rw [agree j hj])

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterSingletonRun

/-! # Complete singleton callback and uniqueness of the physical guess trace -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Positions in the actual bank interval, using the current row's group equality. -/
def singlePositions (same : Bool) (bs : List Bool) : List Position :=
  bs.map (if same then Position.localBit else Position.crossing)

/-- A diagonal singleton family consumes no routed crossing bits. An off-diagonal
family consumes its full width, in endpoint-label order. -/
theorem single_advance (same : Bool) (bs : List Bool) (c : Cursor) :
    advance (singlePositions same bs) c =
      ⟨c.selector,c.crossing+(if same then 0 else bs.length),c.dest+bs.length⟩ := by
  rw [advance_counts]
  cases same <;> induction bs with
    | nil => simp [singlePositions]
    | cons x xs ih =>
      simp [singlePositions] at ih
      simp [singlePositions,List.filterMap_cons,Position.selectorBit,Position.crossBit]

/-- Complete singleton execution, including two actual frame reads, destination
arithmetic, the public diagonal test and all guessed or copied bit stores. -/
theorem scatterSingle_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ) (bs : List Bool)
    (bank alphabet u v sel cross : ℕ) (r : Bank w) (m : Memory w)
    (ru : readings r 24 = u) (rv : readings r 25 = v) (rl : readings r 21 = bs.length)
    (rsel : r 36 = word w sel) (rcross : r 37 = word w cross)
    (alphabetAt : readings m ((pub 0).val+56) = alphabet) (bankAt : readings m ((pub 0).val+88) = bank)
    (frameFit : (pub 0).val+88 < 2^w) (keyFit : u*alphabet+v < 2^w)
    (destFit : singleBase bank alphabet bs.length u v+bs.length < 2^w)
    (input : Prepared src (singlePositions (decide (r 14 = r 15)) bs)
      ⟨sel,cross,singleBase bank alphabet bs.length u v⟩ m) :
    let ps := singlePositions (decide (r 14 = r 15)) bs
    let c : Cursor := ⟨sel,cross,singleBase bank alphabet bs.length u v⟩
    ∃ t es, Runs pub mac scatterSingle r m es t (image ps c.dest m) ∧
      TraceOK es ((ps.map Position.digit).flatMap Digit.choices) es.length ∧
      traceCost es ≤ startSingle.slots+5*bs.length+2 ∧ (advance ps c).loaded t ∧
      ∀ j : Reg, j ∉ ([36,37,38,55,56,57,59,60,62,63] : List Reg) → t j = r j := by
  intro ps c
  obtain ⟨pre,t0,run,cost,h38,h57,h59,keep⟩ :=
    startSingle_run pub mac r m bank alphabet bs.length u v ru rv rl alphabetAt bankAt frameFit keyFit destFit
  let ds := ps.map Position.digit
  let final := result ds t0 m
  let path := walkTrace ds t0 m
  have hc : c.loaded t0 := ⟨(keep 36 (by decide)).trans rsel,(keep 37 (by decide)).trans rcross,h38,h59⟩
  have modes : ds.map Digit.mode =
      List.replicate bs.length (if t0 14 = t0 15 then Mode.privateBit else Mode.crossing) := by
    rw [keep 14 (by decide),keep 15 (by decide)]
    by_cases eq : r 14 = r 15 <;> simp [ds,ps,singlePositions,eq,List.map_map,Function.comp_def,Position.digit,Digit.mode]
  obtain ⟨ready,img,regs⟩ := result_image src ps c t0 m hc input
  have body : Runs pub mac singleBody t0 m (tick w::path) final.bank final.mem :=
    (singleBody_iff bs.length c.dest t0 m h59 h38 h57 destFit).mpr ⟨ds,modes,rfl,rfl,rfl⟩
  have headEvents := run.unsigned_events (by decide)
  have head : TraceOK pre [] pre.length := ⟨rfl,by
    apply List.flatMap_eq_nil_iff.mpr
    exact fun e he => (headEvents e he).1, fun e he => (headEvents e he).2⟩
  obtain ⟨trace,bound⟩ := walk_cost ds t0 m
  have len : ds.length = bs.length := by simp [ds,ps,singlePositions]
  refine ⟨final.bank,pre++(tick w::path),img ▸ run.seq body,?_,?_,ready,?_⟩
  · simpa [path] using head.append trace.cons_tick
  · change VPVNP.RAMBuckets.cost _ _ ≤ _
    rw [VPVNP.RAMBuckets.cost_append]
    change traceCost pre + (1+traceCost path) ≤ _
    change traceCost path ≤ 5*ds.length+1 at bound
    rw [len] at bound
    omega
  · intro j hj
    simp at hj
    exact (regs j (by simp [hj])).trans (keep j (by simp [hj]))

/-- Even for arbitrary returning runs, a fixed sequence of private bits fixes the
registers, memory and all probe events of the entire singleton callback. -/
theorem scatterSingle_unique {r : Bank w} {m : Memory w} {bank alphabet u v len : ℕ}
    (ru : readings r 24 = u) (rv : readings r 25 = v) (rl : readings r 21 = len)
    (alphabetAt : readings m ((pub 0).val+56) = alphabet) (bankAt : readings m ((pub 0).val+88) = bank)
    (frameFit : (pub 0).val+88 < 2^w) (keyFit : u*alphabet+v < 2^w)
    (destFit : singleBase bank alphabet len u v+len < 2^w) {es fs t mt t' mt'}
    (he : Runs pub mac scatterSingle r m es t mt) (hf : Runs pub mac scatterSingle r m fs t' mt')
    (choices : es.flatMap TeamRAM.Event.choices = fs.flatMap TeamRAM.Event.choices) :
    es = fs ∧ t = t' ∧ mt = mt' := by
  obtain ⟨pre,t0,run,_,h38,h57,h59,_⟩ :=
    startSingle_run pub mac r m bank alphabet len u v ru rv rl alphabetAt bankAt frameFit keyFit destFit
  obtain ⟨_,_,_,_,rfl,p₁,b₁⟩ := Runs.seq_iff.mp he
  obtain ⟨rfl,rfl,rfl⟩ := run.unique_of_deterministic (by decide) p₁
  obtain ⟨_,_,_,_,rfl,p₂,b₂⟩ := Runs.seq_iff.mp hf
  obtain ⟨rfl,rfl,rfl⟩ := run.unique_of_deterministic (by decide) p₂
  obtain ⟨xs,hxs,rfl,rfl,rfl⟩ := (singleBody_iff len _ _ _ h59 h38 h57 destFit).mp b₁
  obtain ⟨ys,hys,rfl,rfl,rfl⟩ := (singleBody_iff len _ _ _ h59 h38 h57 destFit).mp b₂
  have a := (walk_cost xs t0 m).1.2.1
  have b := (walk_cost ys t0 m).1.2.1
  simp only [List.flatMap_append,List.flatMap_cons,List.append_cancel_left_eq] at choices
  have eq := choices_injective (hxs.trans hys.symm) (a.symm.trans (choices.trans b))
  subst ys
  exact ⟨rfl,rfl,rfl⟩

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterVisits

/-! # The ordered packet and singleton streams of a declaration row

Packets appear in the order of the native mixed-radix trial counter. Each
accepted singleton pair contributes its bit offsets in increasing order
before the next pair starts. The two orientations of a strict row have
disjoint singleton streams.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Owned
open scoped BigOperators

variable {n d : ℕ}

/-- The packet stream emitted by the ascending counter for this strict row. -/
def packetVisits (blocks : ℕ) (i : Fin (n+1)) (s : Symbols d) : List (Packet n d blocks) :=
  (List.finRange (packetTrials n d blocks)).filterMap (packetTrial i s)

/-- The two nested ascending native loops for one orientation of a singleton row. -/
def singleVisits (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) : List (SingleSlot n d blocks width) :=
  (List.finRange (singlePairTrials n d)).flatMap fun t =>
    (List.finRange (blocks*width)).filterMap (singleTrial i a b t)

/-- The counter obtained from the packet's remaining symbol pairs, orientation and block. -/
def packetOrdinal {blocks : ℕ} (i : Fin (n+1)) (p : Packet n d blocks) : Fin (packetTrials n d blocks) :=
  (packetDigits n d blocks).symm (((fun j => (p.1.1 (i.succAbove j)).val),p.1.2),p.2)

/-- The pair counter reconstructed by removing the grouping coordinate from the two labels. -/
def singleCounter {blocks width : ℕ} (i : Fin (n+1)) (z : SingleSlot n d blocks width) : Fin (singlePairTrials n d) :=
  (singleOtherLabels n d).symm (i.removeNth z.1.val.1,i.removeNth z.1.val.2)

/-- The linear ordinal of the singleton in its two nested loops, with the bit offset varying fastest. -/
def singleOrdinal {blocks width : ℕ} (i : Fin (n+1)) (z : SingleSlot n d blocks width) : ℕ :=
  (singleCounter i z).val*(blocks*width)+z.2.val

private theorem packet_hit {blocks : ℕ} (i : Fin (n+1)) (s : Symbols d) (t : Fin (packetTrials n d blocks))
    (p : Packet n d blocks) (h : packetTrial i s t = some p) : p.1.1 i = s ∧ packetOrdinal i p = t := by
  unfold packetTrial at h
  split at h
  · rename_i ht
    cases Option.some.inj h
    exact ⟨(packetRowEquiv i s ⟨t,ht⟩).property,congrArg Subtype.val ((packetRowEquiv i s).symm_apply_apply ⟨t,ht⟩)⟩
  · contradiction

private theorem single_hit {blocks width : ℕ} (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d))
    (j : Fin (blocks*width)) (z : SingleSlot n d blocks width) (h : singleTrial i a b t j = some z) :
    (z.1.val.1 i = a ∧ z.1.val.2 i = b) ∧ singleCounter i z = t ∧ z.2 = j := by
  obtain ⟨hx,hj⟩ := (singleTrial_some_iff i a b t j z).mp h
  have hs := (singleOrderedPairs i a b t).property
  rw [hx] at hs
  refine ⟨hs,?_,hj.symm⟩
  change (singleOrderedPairs i a b).symm ⟨z.1.val,hs⟩ = t
  rw [← (show singleOrderedPairs i a b t = ⟨z.1.val,hs⟩ from Subtype.ext hx), Equiv.symm_apply_apply]

/-- A packet is emitted exactly on the strict row of its grouping symbols. -/
theorem mem_packetVisits (blocks : ℕ) (i : Fin (n+1)) (s : Symbols d) (p : Packet n d blocks) :
    p ∈ packetVisits blocks i s ↔ p.1.1 i = s := by
  simp only [packetVisits,List.mem_filterMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨t,ht⟩; exact (packet_hit i s t p ht).1
  · intro hp
    exact ((packetTrial_exactly_once (width := 0) i s p).mpr ((packet_itemRow_eq_iff i s p).mpr hp)).exists

/-- The ordered singleton scan emits precisely the slots with its designated source and destination symbols. -/
theorem mem_singleVisits (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) (z : SingleSlot n d blocks width) :
    z ∈ singleVisits blocks width i a b ↔ z.1.val.1 i = a ∧ z.1.val.2 i = b := by
  simp only [singleVisits,List.mem_flatMap,List.mem_filterMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨t,j,h⟩; exact (single_hit i a b t j z h).1
  · intro hz
    let x := (singleOrderedEquiv blocks width i a b).symm ⟨z,hz⟩
    have hx : singleOrderedEquiv blocks width i a b x = ⟨z,hz⟩ := Equiv.apply_symm_apply ..
    exact ⟨x.1.val,x.2,by simp only [singleTrial,dite_eq_left x.1.property,hx]⟩

/-- Every successive packet in the emitted list has a strictly larger actual trial ordinal. -/
theorem packetVisits_sorted (blocks : ℕ) (i : Fin (n+1)) (s : Symbols d) :
    (packetVisits blocks i s).Pairwise (fun p q => packetOrdinal i p < packetOrdinal i q) := by
  apply (List.pairwise_lt_finRange _).filterMap
  intro t u h p hp q hq
  rw [(packet_hit i s t p hp).2,(packet_hit i s u q hq).2]; exact h

/-- Both the outer pair counter and the inner bit scan preserve strict linear order. -/
theorem singleVisits_sorted (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) :
    (singleVisits blocks width i a b).Pairwise (fun z y => singleOrdinal i z < singleOrdinal i y) := by
  unfold singleVisits
  rw [List.pairwise_flatMap]
  constructor
  · intro t _
    apply (List.pairwise_lt_finRange _).filterMap
    intro j k hj z hz y hy
    obtain ⟨_,ht,hj'⟩ := single_hit i a b t j z hz
    obtain ⟨_,hu,hk'⟩ := single_hit i a b t k y hy
    simp only [singleOrdinal,ht,hu,hj',hk',Nat.add_lt_add_iff_left]
    exact hj
  · apply (List.pairwise_lt_finRange _).imp
    intro t u htu z hz y hy
    obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hz
    obtain ⟨k,_,hk⟩ := List.mem_filterMap.mp hy
    obtain ⟨_,ht,hj'⟩ := single_hit i a b t j z hj
    obtain ⟨_,hu,hk'⟩ := single_hit i a b u k y hk
    simp only [singleOrdinal,ht,hu,hj',hk']
    have hm := Nat.mul_le_mul_right (blocks*width) (show t.val+1 ≤ u.val from htu)
    rw [Nat.succ_mul] at hm
    exact (Nat.add_lt_add_left j.isLt _).trans_le (hm.trans (Nat.le_add_right ..))

/-- No packet can be emitted twice. -/
theorem packetVisits_nodup (blocks : ℕ) (i : Fin (n+1)) (s : Symbols d) : (packetVisits blocks i s).Nodup :=
  (packetVisits_sorted blocks i s).imp fun h e => (ne_of_lt h) (congrArg (packetOrdinal i) e)

/-- No physical singleton bit can be emitted twice. -/
theorem singleVisits_nodup (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) : (singleVisits blocks width i a b).Nodup :=
  (singleVisits_sorted blocks width i a b).imp fun h e => (ne_of_lt h) (congrArg (singleOrdinal i) e)

/-- The two orientations taken together emit exactly the singletons of the unordered row. -/
theorem mem_singleVisits_append (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) (z : SingleSlot n d blocks width) :
    z ∈ singleVisits blocks width i a b ++ singleVisits blocks width i b a ↔
      itemRow i (.inr z : Item n d blocks width) = Sym2.mk a b := by
  rw [List.mem_append,mem_singleVisits,mem_singleVisits]
  exact Sym2.eq_iff.symm

/-- On a strict row the two orientations visit disjoint slots, so concatenating
both lists retains uniqueness. -/
theorem singleVisits_append_nodup (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) (hab : a ≠ b) :
    (singleVisits blocks width i a b ++ singleVisits blocks width i b a).Nodup := by
  refine List.nodup_append.mpr ⟨singleVisits_nodup ..,singleVisits_nodup ..,?_⟩
  intro z hz y hy e
  subst y
  exact hab (((mem_singleVisits ..).mp hz).1.symm.trans ((mem_singleVisits ..).mp hy).1)

private theorem visitSum {X R : Type*} [Fintype X] [DecidableEq X] [AddCommMonoid R]
    (xs : List X) (row : X → Prop) [DecidablePred row] (nd : xs.Nodup) (mem : ∀ x, x ∈ xs ↔ row x) (f : X → R) :
    (xs.map f).sum = ∑ x : {x // row x}, f x.val := by
  have hs : xs.toFinset = Finset.univ.filter row := by ext x; simp [mem x]
  rw [← List.sum_toFinset f nd,hs,Finset.sum_subtype (p := row) _ (fun _ => by simp) f]

/-- An additive observable on the emitted packet list equals its sum on the physical row subtype. -/
theorem packetVisits_sum {R : Type*} [AddCommMonoid R] (blocks : ℕ) (i : Fin (n+1)) (s : Symbols d)
    (f : Packet n d blocks → R) :
    ((packetVisits blocks i s).map f).sum = ∑ p : {p : Packet n d blocks // p.1.1 i = s}, f p.val :=
  visitSum _ _ (packetVisits_nodup blocks i s) (mem_packetVisits blocks i s) f

/-- An additive observable on the emitted singleton list equals its sum on the ordered physical row subtype. -/
theorem singleVisits_sum {R : Type*} [AddCommMonoid R] (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d)
    (f : SingleSlot n d blocks width → R) :
    ((singleVisits blocks width i a b).map f).sum =
      ∑ z : {z : SingleSlot n d blocks width // z.1.val.1 i = a ∧ z.1.val.2 i = b}, f z.val :=
  visitSum _ _ (singleVisits_nodup blocks width i a b) (mem_singleVisits blocks width i a b) f

/-- The three consecutive strict-row streams contribute precisely the physical
row subtotal at every proposed cut coordinate. -/
theorem strictVisits_subtotal {blocks h K : ℕ} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) (sym : Symbols d) :
    ((packetVisits blocks i sym).map fun p => crossCount b s select (.inl p) j).sum +
      ((singleVisits blocks (h*b) i sym.val.1 sym.val.2).map fun z => crossCount b s select (.inr z) j).sum +
      ((singleVisits blocks (h*b) i sym.val.2 sym.val.1).map fun z => crossCount b s select (.inr z) j).sum =
      subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) j := by
  rw [← RowAccum.strictRow_subtotal b s select i j sym,packetVisits_sum,singleVisits_sum,singleVisits_sum,
    Nat.add_assoc,Fintype.sum_sum_type]
  congr 1
  · exact (Equiv.sum_comp (packetRowEquiv (blocks := blocks) i sym)
      (fun p => crossCount b s select (.inl p.val) j)).symm
  · exact congrArg₂ (· + ·)
      (Equiv.sum_comp (singleOrderedEquiv blocks (h*b) i sym.val.1 sym.val.2)
        (fun z => crossCount b s select (.inr z.val) j)).symm
      (Equiv.sum_comp (singleOrderedEquiv blocks (h*b) i sym.val.2 sym.val.1)
        (fun z => crossCount b s select (.inr z.val) j)).symm

/-- One ordered singleton stream gives the entire diagonal-row subtotal. -/
theorem diagonalVisits_subtotal {blocks h K : ℕ} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) (a : Fin d) :
    ((singleVisits blocks (h*b) i a a).map fun z => crossCount b s select (.inr z) j).sum =
      subtotals itemRow (crossCount b s select) i (Sym2.mk a a) j := by
  rw [← RowAccum.diagonalRow_subtotal b s select i j a,singleVisits_sum]
  exact (Equiv.sum_comp (singleOrderedEquiv blocks (h*b) i a a)
    (fun z => crossCount b s select (.inr z.val) j)).symm

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAPacketTallyPrefix

/-! # Actual crossing contributions over prefixes of the owned packet scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PacketTally

open Physical Physical.Owned Finset

variable {n d blocks : ℕ}

/-- One contribution at a mixed-radix counter. Skipped counters contribute zero. -/
def atTrial (i : Fin (n+1)) (sym : Symbols d) (f : Packet n d blocks → Fin (n+1) → ℕ)
    (k : ℕ) (j : Fin (n+1)) : ℕ :=
  if hk : k < packetTrials n d blocks then
    ((packetTrial i sym ⟨k,hk⟩).map (fun p => f p j)).getD 0
  else 0

/-- Sum at one direction after scanning a prefix of the local candidates. -/
def rowPrefix (i : Fin (n+1)) (sym : Symbols d) (f : Packet n d blocks → Fin (n+1) → ℕ)
    (k : ℕ) (j : Fin (n+1)) : ℕ := ∑ t ∈ range k, atTrial i sym f t j

/-- At a valid counter the new summand is precisely the associated physical packet. -/
theorem prefix_valid (i : Fin (n+1)) (sym : Symbols d) (f : Packet n d blocks → Fin (n+1) → ℕ)
    (t : Fin (packetTrials n d blocks)) (good : packetTrialValid t) (j : Fin (n+1)) :
    rowPrefix i sym f (t.val+1) j = rowPrefix i sym f t.val j + f (packetRowEquiv i sym ⟨t,good⟩).val j := by
  simp [rowPrefix,sum_range_succ,atTrial,t.isLt,packetTrial,good]

/-- The row receives no update at a rejected mixed-radix candidate. -/
theorem prefix_skip (i : Fin (n+1)) (sym : Symbols d) (f : Packet n d blocks → Fin (n+1) → ℕ)
    (t : Fin (packetTrials n d blocks)) (bad : ¬packetTrialValid t) (j : Fin (n+1)) :
    rowPrefix i sym f (t.val+1) j = rowPrefix i sym f t.val j := by
  simp [rowPrefix,sum_range_succ,atTrial,t.isLt,packetTrial,bad]

/-- All visited packets together give the physical sum over the one owned unordered row. -/
theorem prefix_full (i : Fin (n+1)) (sym : Symbols d) (f : Packet n d blocks → Fin (n+1) → ℕ)
    (j : Fin (n+1)) :
    rowPrefix i sym f (packetTrials n d blocks) j = ∑ p : {p : Packet n d blocks // p.1.1 i = sym}, f p.val j := by
  let val (t : Fin (packetTrials n d blocks)) := atTrial i sym f t.val j
  calc
    _ = ∑ t : Fin (packetTrials n d blocks), val t := (Fin.sum_univ_eq_sum_range ..).symm
    _ = ∑ t, if packetTrialValid t then val t else 0 := sum_congr rfl fun t _ => by
      by_cases ht : packetTrialValid t <;> simp [ht,val,atTrial,packetTrial]
    _ = ∑ t : {t : Fin (packetTrials n d blocks) // packetTrialValid t}, val t.val := by
      rw [← sum_filter, sum_subtype (p := packetTrialValid) (univ.filter packetTrialValid) (fun _ => by simp) val]
    _ = _ := Fintype.sum_equiv (packetRowEquiv i sym) _ _ fun t => by
      simp [val,atTrial,packetTrial,t.property]

/-- The true physical crossing width from a valid selector, in any coordinate,
is at most the number of edge slots times the edge width. -/
theorem contribution_le (K h b s : ℕ) (mem : ℕ → ℕ) (base : ℕ) (p : Packet n d blocks) (j : Fin (n+1)) :
    contribution K h b s mem base p j ≤ h*s := by
  unfold contribution
  split
  · omega
  · rw [RowAccum.packet_direction_sum]
    simpa using (sum_le_sum (s := (univ : Finset (Fin h))) (g := fun _ => s) (fun k _ =>
      show (if _ then s else 0) ≤ s by split <;> omega))

/-- A public per-packet width bound limits every intermediate row count. -/
theorem prefix_le (i : Fin (n+1)) (sym : Symbols d) (f : Packet n d blocks → Fin (n+1) → ℕ)
    (B : ℕ) (bound : ∀ p j, f p j ≤ B) (k : ℕ) (j : Fin (n+1)) :
    rowPrefix i sym f k j ≤ k*B := by
  have point (t : ℕ) : atTrial i sym f t j ≤ B := by
    unfold atTrial
    split
    · cases packetTrial i sym _ with
      | none => simp
      | some p => exact bound p j
    · omega
  simpa [rowPrefix] using (sum_le_sum (s := range k) (g := fun _ => B) (fun t _ => point t))

end Cube.PacketTally

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISASingleTallyImage

/-! # Exact memory image of a row's accepted singleton intervals

The prefix sum ranges over the numeric trials of one ordered row. A failed
trial contributes zero; an accepted pair contributes all scalar offsets in
its padded interval. These are exactly the physical singleton slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SingleTally

open Cube Cube.Physical Cube.RowAccum Cube.Physical.Owned Finset

variable {n d : ℕ} (i : Fin (n+1)) (a b : Fin d)

/-- The two full packed labels decoded at this ordered row trial. -/
def labels (t : Fin (singlePairTrials n d)) : ℕ × ℕ :=
  let u := (singleOrderedPairs i a b t).val
  ((finFunctionFinEquiv u.1).val, (finFunctionFinEquiv u.2).val)

/-- Contribution of one accepted trial to an individual addressed memory word. -/
def contribution (base bits : ℕ) (t : Fin (singlePairTrials n d)) (addr : ℕ) : ℕ :=
  if singleTrialValid i a b t then
    familyImage (fun _ => 0) base (n+1) d (labels i a b t).1 (labels i a b t).2 bits addr
  else 0

/-- Memory after processing the first `k` numeric trials. -/
def prefixImage (base bits : ℕ) (before : ℕ → ℕ) (k x : ℕ) : ℕ :=
  before x + ∑ t ∈ range k, if ht : t < singlePairTrials n d then
    contribution i a b base bits ⟨t,ht⟩ x else 0

/-- Every earlier memory subtotal is bounded by every later one. -/
theorem prefix_le (base bits : ℕ) (before : ℕ → ℕ) {k l : ℕ} (h : k ≤ l) (x : ℕ) :
    prefixImage i a b base bits before k x ≤ prefixImage i a b base bits before l x :=
  Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_mono h)) _

/-- A valid trial applies exactly the aggregate native family update. -/
theorem prefix_visit (base bits : ℕ) (before : ℕ → ℕ) (t : Fin (singlePairTrials n d))
    (hv : singleTrialValid i a b t) :
    prefixImage i a b base bits before (t.val+1) =
      familyImage (prefixImage i a b base bits before t.val) base (n+1) d (labels i a b t).1
        (labels i a b t).2 bits := by
  funext x
  simp [prefixImage, sum_range_succ, t.isLt, contribution, hv, familyImage, Nat.add_assoc]

/-- Failed label pairs consume no scalar-interval work and make no memory change. -/
theorem prefix_skip (base bits : ℕ) (before : ℕ → ℕ) (t : Fin (singlePairTrials n d))
    (hv : ¬singleTrialValid i a b t) :
    prefixImage i a b base bits before (t.val+1) = prefixImage i a b base bits before t.val := by
  funext x
  simp [prefixImage, sum_range_succ, t.isLt, contribution, hv]

/-- At a row word, the last prefix is the starting word plus the sum of
the actual physical crossing counts in this orientation. -/
theorem final_cut {blocks h K : ℕ} (base B s : ℕ) (before : ℕ → ℕ)
    (select : Packet n d blocks → Selector n K h) (j : Fin (n+1)) :
    prefixImage i a b base (blocks*(h*B)) before (singlePairTrials n d) (base+j) =
      before (base+j) + ∑ k : SingleScan blocks (h*B) i a b,
        crossCount B s select (.inr (singleOrderedEquiv blocks (h*B) i a b k).val) j := by
  classical
  rw [prefixImage, ← Fin.sum_univ_eq_sum_range, Fintype.sum_prod_type]
  congr 1
  simp only [Fin.is_lt, dite_true, Fin.eta, contribution, ← Finset.sum_filter]
  rw [Finset.sum_subtype (p := singleTrialValid i a b) (Finset.univ.filter (singleTrialValid i a b)) (fun _ => by simp)]
  apply Finset.sum_congr rfl
  intro t _
  simp only [familyImage, zero_add, Nat.le_add_right, Nat.add_lt_add_iff_left,j.isLt,and_self,
    ite_true, Nat.add_sub_cancel_left]
  let f := fun k : Fin (blocks*(h*B)) => crossCount B s select (.inr (singleOrderedEquiv blocks (h*B)
    i a b (t,k)).val) j
  have he (k : Fin (blocks*(h*B))) : f k = unequalDigit d (labels i a b t.val).1 (labels i a b t.val).2 j :=
    (unequalDigit_crossCount B s select (singleOrderedEquiv blocks (h*B) i a b (t,k)).val j).symm
  change _ = ∑ k, f k
  simp [he]

/-- Memory words outside the declared row are invariant under the whole ordered pass. -/
theorem final_outside (base bits : ℕ) (before : ℕ → ℕ) (k x : ℕ) (hx : x < base ∨ base+(n+1) ≤ x) :
    prefixImage i a b base bits before k x = before x := by
  apply Nat.add_eq_left.mpr
  apply sum_eq_zero
  intro t _
  split
  · simp [contribution, familyImage, show ¬(base ≤ x ∧ x < base+(n+1)) by omega]
  · rfl

end RoutingISA.SingleTally

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedPrivateCallback

/-! # The complete metered physical burst callback, including signed resumption -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM TeamPrivateFragment
open RAMSerialization (WordRecord)
variable {Q Γ : Type} {p reg k routines m g w H N : ℕ}

/-- The real processor gathers the declared interval, executes its trusted metered routine,
multiplies the sign, and resumes with the new record suffix and restored external frame. -/
theorem private_callback (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → Macro Q Γ m g)
    (mark : Fin routines → Γ) (last : Bool) (sg : Option Bool) (j : Fin routines) (addr len : Fin reg)
    (pc : Fin p) {hw : 2 ≤ w+1} {rs : List (WordRecord (w+1))}
    {base : Stacks (TeamClocked.Port (Layout.Port reg k ((m+1)*g)))}
    (work : Work.Ready hw H rs (base ∘ loopPort)) (meter : MeterReady base N)
    (start length tick cap : Word w)
    (address : base (loopPort (isa (.reg addr))) = wordBits start)
    (count : base (loopPort (isa (.reg len))) = wordBits length)
    (stamp : base (loopPort (.clock .stamp)) = wordBits tick)
    (maxBurst : base (loopPort (.clock .maxBurst)) = wordBits cap)
    (legal : length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)
    (free : rs.length+2*length.val ≤ 4*H) (vs : List (Word w)) (hv : vs.length = length.val)
    {steps bits sign tracks}
    (native : Run ((lib j).timedTable (mark j)) steps (lib j).start ((lib j).timedInitial (mark j) N vs)
      bits sign tracks) (hn : steps ≤ N) (suffix : List Bool) :
    ∃ t out, t ≤ 1+TeamBurstCallback.entryCost w length.val+TeamBurstProbe.loopTime w length.val 0+
      TimedBudget.meterCoefficient m g*(N+1+vs.length*w)+1 ∧
      StackRuns (replay (code P lib mark)) t
        (loopLabel last (.clock sg (.exit (.callback (.call j addr len pc)))),TeamBurstProbe.choices vs++bits++suffix) base
        (loopLabel last (Loop.resume (Loop.times sg sign) pc),suffix) out ∧
      Work.Ready hw H (rs++TeamBurstProbe.records start tick vs) (out ∘ loopPort) ∧
      out ∘ loopPort ∘ Port.clock = base ∘ loopPort ∘ Port.clock ∧ Framed base out := by
  obtain ⟨t,stage,ht,gather,hbank,hclock,hframe⟩ := burst_gather P lib mark last sg j addr len pc work
    start length tick cap address count stamp maxBurst legal free vs hv (bits++suffix)
  have frame : Framed base stage := hframe
  let bs := TeamPrivateCall.inputBits vs
  have inputs := ready_of_site bs (frame.meter meter) hbank.privateInput
  have call := run_call P lib mark last sg j pc bs N native suffix stage inputs
  let out := installStacks (TeamPrivateMeterCall.wired reg k m g) stage (TeamPrivateMeterCall.finished N)
  have back : StackRuns (replay (code P lib mark)) 1
      (loopLabel last (.privateCall sg j pc (.result sign)),suffix) out
      (loopLabel last (Loop.resume (Loop.times sg sign) pc),suffix) out := .cons (.goto rfl) (.nil ..)
  have cost := TimedBudget.meter_steps (lib j) (mark j) bs N native (by omega)
  rw [show bs.length = vs.length*w from TeamPrivateCall.inputBits_length vs] at cost
  refine ⟨t+(TeamPrivateMeterCall.steps bs N steps tracks+2)+1,out,?_,?_,?_,?_,frame.trans (returned_frame (frame.meter meter))⟩
  · exact Nat.add_le_add_right (Nat.add_le_add ht cost) 1
  · simpa only [List.append_assoc] using (gather.trans call).trans back
  · rw [show out ∘ loopPort = Work.clearPrivate (stage ∘ loopPort) from returned_loop stage N]
    exact hbank.clearPrivate
  · change (out ∘ loopPort) ∘ Port.clock = _
    rw [show out ∘ loopPort = Work.clearPrivate (stage ∘ loopPort) from returned_loop stage N]
    exact hclock

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end
