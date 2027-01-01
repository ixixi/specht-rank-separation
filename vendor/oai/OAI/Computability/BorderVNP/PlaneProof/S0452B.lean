module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0422
public import OAI.Computability.BorderVNP.PlaneProof.S0445B
public import OAI.Computability.BorderVNP.PlaneProof.S0416
public import OAI.Computability.BorderVNP.PlaneProof.S0245
public import OAI.Computability.BorderVNP.PlaneProof.S0443
public import OAI.Computability.BorderVNP.PlaneProof.S0437
public import OAI.Computability.BorderVNP.PlaneProof.S0390
public import OAI.Computability.BorderVNP.PlaneProof.S0440
public import OAI.Computability.BorderVNP.PlaneProof.S0446

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISACubeArenaPreservePadding

/-! # The actual padding verifier's field and table reads after native owned-group execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM Transmission Evaluator BorderVNP.Cube BorderVNP.Cube.Tally
open BorderVNP.Cube.Padding BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources

/-- Padding metadata lies above the *end* of the vertex output directory. -/
theorem Layout.padding_range (L : Layout) {a : ℕ} (hit : (arenaPointers L).Metadata L.n L.header.d a) :
    L.publicBase ≤ a ∧ a < L.records := by
  obtain ⟨_,_,_,_,wi,_,power,g,t,o,p,_⟩ := L.group_order
  constructor
  · rcases hit with h | h | h
    all_goals dsimp only [arenaPointers] at h; omega
  · exact (arena_metadata_range L _ hit).2

/-- The immutable lookup installer writes at and above the end of the entire cube arena. -/
theorem Layout.constants_before (L : Layout) (f : DiagonalTallyPacketEmit.Frame)
    (id : TableEntry L.n L.b L.h L.K L.s → ℕ) (m : ℕ → ℕ) {x : ℕ} (hx : x < L.stop) :
    CubeConstants.image (CubeConstants.inArena f L.stop L.n L.b L.h L.K L.s)
      (CubeConstants.idBase L.stop L.n L.b L.h L.K L.s) id m x = m x := by
  apply CubeConstants.image_outside
  · exact hx.ne
  · change x ≠ L.stop+1; omega
  · left; change x < L.stop+2; omega
  · left; unfold CubeConstants.idBase; omega

/-- One physical word across all stages following the public pair-directory
writer. The route lower-region equality comes from `route_before_records`;
the owned return is the native traversal's checked output, including its actual
vertex-count publication. -/
theorem Layout.padding_word {w : ℕ} (L : Layout) (pub : Arg → Word w) (emit : DataWriter.Layout)
    {g : SharedRows.Layout} {m preRoute postRoute installed final : Memory w}
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) (readings preRoute))
    (primary : g.frame = (pub 0).val) (records : g.records=emit.output) (arena : emit.output=L.records)
    (routed : ∀ x < L.records, postRoute x = preRoute x)
    (f : DiagonalTallyPacketEmit.Frame) (id : TableEntry L.n L.b L.h L.K L.s → ℕ)
    (written : readings installed = CubeConstants.image (CubeConstants.inArena f L.stop L.n L.b L.h L.K L.s)
      (CubeConstants.idBase L.stop L.n L.b L.h L.K L.s) id (readings postRoute))
    {scanner : TeamRowPrepare.Layout} {blocks : ℕ}
    {A : Data L.n scanner.d blocks L.b L.h L.K L.s} {owner : Fin scanner.d → ℕ}
    (returned : FiniteEvaluator.CubeTriple.Readback A owner L.powerBase L.vertexBase L.publicBase installed final)
    {x : ℕ} (below : x < L.records) (count : x ≠ (pub 0).val+13)
    (keep : (x ∈ source scanner L.powerBase L.n ∧ x ≠ scanner.frame+46) ∨ L.publicBase ≤ x) :
    final x = m x := by
  have own : final x = installed x := keep.elim (fun h => returned.sourceWords _ h.1 h.2) (returned.above x)
  have endAt : L.records ≤ L.stop := by
    unfold Layout.stop Layout.cellBank Layout.pairBase TableLayout.reserveEnd; omega
  apply own.trans
  apply Fin.ext
  change readings installed x = readings m x
  rw [written,L.constants_before f id (readings postRoute) (below.trans_le endAt)]
  exact (congrArg Fin.val (routed x below)).trans
    (emitted_before_records emit pub m shared primary records x (arena ▸ below) count)

/-- All eight literal operands and the three primary header controls are
in the protected input portion of the actual owned-row scan. -/
theorem primary_padding_read {scanner : TeamRowPrepare.Layout} {power n k : ℕ}
    (hk : k = 0 ∨ k ∈ fixedFields) :
    scanner.frame+k ∈ source scanner power n ∧ scanner.frame+k ≠ scanner.frame+46 ∧
    scanner.frame+k ≠ scanner.frame+13 := by
  have bounds : k < 112 ∧ k ≠ 46 ∧ k ≠ 13 := by
    rcases hk with rfl | h
    · decide
    · simp [fixedFields] at h
      omega
  exact ⟨primary bounds.1,by omega,by omega⟩

/-- The three metadata arrays written by genuine native producers survive
the routing, cube constants and the entire owned traversal in the actual
memory that enters `Padding.verify`. -/
theorem Layout.padding_tables {w : ℕ} (L : Layout) (pub : Arg → Word w) (emit : DataWriter.Layout)
    {g : SharedRows.Layout} {m preRoute postRoute installed final : Memory w}
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) (readings preRoute))
    (primary : g.frame=(pub 0).val) (records : g.records=emit.output) (arena : emit.output=L.records)
    (routed : ∀ x < L.records, postRoute x = preRoute x)
    (f : DiagonalTallyPacketEmit.Frame) (id : TableEntry L.n L.b L.h L.K L.s → ℕ)
    (written : readings installed = CubeConstants.image (CubeConstants.inArena f L.stop L.n L.b L.h L.K L.s)
      (CubeConstants.idBase L.stop L.n L.b L.h L.K L.s) id (readings postRoute))
    {scanner : TeamRowPrepare.Layout} {blocks : ℕ}
    {A : Data L.n scanner.d blocks L.b L.h L.K L.s} {owner : Fin scanner.d → ℕ}
    (returned : FiniteEvaluator.CubeTriple.Readback A owner L.powerBase L.vertexBase L.publicBase installed final)
    {team : TeamNative.Layout} {interval : NativeIntervals.Layout} {pair : PairDirectory.Layout}
    {scheduled widths table : ℕ → ℕ}
    (metadata : TableReadback (arenaPointers L) L.header.d L.n (readings m) team scheduled interval widths pair table)
    (low : (pub 0).val+112 ≤ L.header.header) :
    TableReadback (arenaPointers L) L.header.d L.n (readings final) team scheduled interval widths pair table := by
  apply metadata.transfer
  intro x hit
  obtain ⟨hi,lo⟩ := L.padding_range hit
  have hx : (pub 0).val+112 ≤ x := low.trans (L.group_order.1.trans hi)
  exact congrArg Fin.val (L.padding_word pub emit shared primary records arena routed f id written returned
    lo (by omega) (Or.inr hi))

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedCheckedWords

/-! # Capacity and scanner metadata on the actual checked schedule

The physical histogram, greedy owner writes and native capacity comparisons
all run on the memory returned by the minimum check. Their returning traces
supply both the scheduled arrays and the scanner's public operands.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM

/-- From an actual checked frame, the native schedule returns precisely when
the loads it computes meet the per-team and aggregate limits. -/
theorem checked_test_of_frame {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (wl : Layout) (tl : TeamNative.Layout) (X : ℕ)
    (base : readings pub 0 = wl.frame) (frame : CheckedFrame wl tl (readings m) w X)
    (sumFits : ∑ k ∈ Finset.range wl.groups, wl.weight (readings m) k < 2^w) :
    let budget : TeamBudget.Layout := ⟨tl.r+1,X,tl.totals⟩
    TestRun pub mac checkedSchedule r m
      (ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(tl.r+1)*(TeamBudget.row.slots+1)+1))
      ((∀ j, TeamNative.loads tl.r (wl.weight (readings m)) wl.groups j ≤ budget.teamLimit) ∧
        (∑ k ∈ Finset.range wl.groups, wl.weight (readings m) k) ≤ budget.totalLimit)
      (fun z => ScheduleResult wl tl (readings m) z.mem) := by
  intro budget
  have scheduled := run_schedule pub mac wl tl r m base frame.fields frame.setup frame.fits frame.allocated
    frame.frameFit frame.frame frame.groups frame.weights frame.keepAssign sumFits
  exact checked_test pub mac wl tl r m X scheduled budget rfl
    (base ▸ frame.budgetFields) (base ▸ frame.budgetFits) (base ▸ frame.keepBudget)

end Cube.GroupWeights

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical LocalRow CubeHeaderInstall TeamContraction.ProcessorSlots

/-- Every returning checked schedule produces its real greedy owner array and all
scanner words for this team. Conversely, meeting the two native capacity limits
gives an execution with these same outputs at the indicated clock bound. -/
theorem Layout.checkedScanner_test {w : ℕ} (a : Layout) (pub : Arg → Word w)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    {bits : List Bool} {orig : Memory w}
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits orig)
    (decl : Broadcast a.n a.header.d a.header.cap)
    {bootRegs : Bank w} {bootMem : Memory w}
    (decoded : DecodedRows a (readings pub) f.dst decl (readings orig) (.ofWords bootRegs bootMem))
    {mac : TeamOpcode.Macros w 8} {es minRegs minMem}
    (minimum : Runs pub mac CubeLengths.minimum bootRegs bootMem es minRegs minMem)
    (wl : GroupWeights.Layout) (tl : TeamNative.Layout) (X : ℕ)
    (base : readings pub 0 = wl.frame) (frame : GroupWeights.CheckedFrame wl tl (readings minMem) w X)
    (sumFits : ∑ k ∈ Finset.range wl.groups, wl.weight (readings minMem) k < 2^w)
    (groups : wl.groups = a.header.d) (weights : wl.weights = a.groupWeights)
    (totals : tl.totals = a.teamTotals) (owners : tl.owners = a.ownerBase)
    (axes : a.header.a = a.n+1) (primary : (pub 0).val+112 ≤ a.header.header)
    (positive : 0 < a.header.d) (stopFit : a.stop < 2^w) (labelsFit : a.alphabet < 2^w) :
    let budget : TeamBudget.Layout := ⟨tl.r+1,X,tl.totals⟩
    TestRun pub mac GroupWeights.checkedSchedule minRegs minMem
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(tl.r+1)*(TeamBudget.row.slots+1)+1))
      ((∀ j, TeamNative.loads tl.r (wl.weight (readings minMem)) wl.groups j ≤ budget.teamLimit) ∧
        (∑ k ∈ Finset.range wl.groups, wl.weight (readings minMem) k) ≤ budget.totalLimit)
      (fun z => GroupWeights.ScheduleResult wl tl (readings minMem) z.mem ∧
        a.ScannerWords (readings pub 0) f.team (readCode (a.n+1) decl.1)
          (fun g => (TeamNative.owner tl.r (wl.weight (readings minMem)) g.val).val)
          (readings pub) z.mem (fun p j => readCode (a.header.cap+1) (decl.2 p j))) := by
  intro budget
  apply (GroupWeights.checked_test_of_frame pub mac minRegs minMem wl tl X base frame sumFits).mono le_rfl Iff.rfl
  exact fun z hz => ⟨hz,a.scannerWords_of_schedule pub f old fresh profile gates outputs width off ell
    pins decl decoded minimum wl tl hz groups weights totals owners axes primary positive stopFit labelsFit⟩

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeTripleInverse

/-! # Public vertex lookup column on every passing native team history

Every complete native return, with any admitted private choices, recovers
exactly the publicly selected packet, vertex and bank address at each
chronological row. Its attached private data can depend on those choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.TeamRowSources BorderVNP.Cube.Tally VPVNP.BurstRAM RoutingISA
open scoped Classical

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {original m mt : Memory w} {r t : Bank w} {es : List (TeamRAM.Event w)}
variable (P : PhysicalSetup A owner power base stop actual claimed rows pub original)

include P in
private theorem role_return (v : Fin l.d × Fin l.d) (own : owner v.1=l.teamID) (same : ∀ a ∈ source l power n, m a=original a)
    (old : Past (l := l) A owner base (key v) m) (cur : readings r 7=base+3*vertexPrefix l (wordOwner owner) n blocks (key v))
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key v) (.ofWords r m))
    (run : Runs pub mac (if v.1=v.2 then diagonalRole n b h K s else strictRole n b h K s) r m es t mt) :
    StepReturn A owner power base stop v r m t mt := by
  rcases v with ⟨x,y⟩
  change Runs pub mac (if x=y then _ else _) _ _ _ _ _ at run
  rcases lt_trichotomy x y with less | rfl | greater
  · rw [ite_eq_right less.ne] at run
    exact strict_step_sound P ⟨(x,y),less⟩ false own same old cur prep run
  · rw [ite_eq_left rfl] at run
    obtain ⟨_,vert,idx,lim,_,_,src,keep⟩ := P.diagonal_role_sound x same prep run
    let q := finProdFinEquiv (x,x)
    have pair : pairAt l.d q=(x,x) := finProdFinEquiv.symm_apply_apply _
    have baseLe : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
    exact ⟨old.diagonal q (by rw [pair]) (fun a lo _ => keep a lo),src,fun a top => keep a (baseLe.trans top),
      by simpa only [ite_true,Nat.add_zero] using vert,idx,lim⟩
  · rw [ite_eq_right greater.ne'] at run
    exact strict_step_sound P ⟨(y,x),greater⟩ true own same old cur prep run

/-- Public directory and immutable data at the output of an arbitrary successful
native traversal. Each position names a concrete entry of the assigned team list. -/
structure PublicColumn (A : Data n l.d blocks b h K s) (owner : Fin l.d → ℕ) (power base stop : ℕ)
    (original mem : Memory w) : Prop where
  count : readings mem (l.frame+46)=(CubeVisits.teamList A.axis blocks owner l.teamID).length
  pointer : readings mem (l.frame+78)=base
  triples : ∀ i, (visits (l := l) A owner i).tripleAt (readings mem) (base+3*i.val)
  sourceWords : ∀ a ∈ source l power n, a ≠ l.frame+46 → mem a=original a
  above : ∀ a, stop ≤ a → mem a=original a

include P in
/-- Invert the complete native program, carrying an additional RAM invariant
through each physically owned role up to the last count publication. -/
theorem native_return_induction (J : Memory w → Prop) (initial : J original)
    (advance : ∀ (v : Fin l.d × Fin l.d) (u : Bank w) (mu : Memory w) (fs : List (TeamRAM.Event w)) (z : Bank w) (mz : Memory w),
      owner v.1=l.teamID → (∀ a ∈ source l power n, mu a=original a) →
      readings u 7=base+3*vertexPrefix l (wordOwner owner) n blocks (key v) →
      TeamRowPrepare.ReadyRow l (readings mu) (key v) (.ofWords u mu) →
      Runs pub mac (if v.1=v.2 then diagonalRole n b h K s else strictRole n b h K s) u mu fs z mz → J mu → J mz)
    (run : Runs pub mac (ownedGroups n b h K s) r original es t mt) :
    ∃ H : OwnedReturnTrace pub mac l n b h K s r original es t mt,
      DiagonalResidueRAM.TraceOK es (H.rows.flatMap (List.flatMap TeamRAM.Event.choices)) es.length ∧
        PublicColumn (l := l) A owner power base stop original mt ∧ J H.pre ∧
        mt=publishVertexCount H.pre l.frame (vertexPrefix l (wordOwner owner) n blocks (l.d*l.d)) := by
  let I (q : ℕ) (mu : Memory w) :=
    (∀ a ∈ source l power n, mu a=original a) ∧ Past (l := l) A owner base q mu ∧
      (∀ a, stop ≤ a → mu a=original a) ∧ J mu
  have start : I 0 original := ⟨fun _ _ => rfl,past_zero A owner base original,fun _ _ => rfl,initial⟩
  have digits (q : Fin (l.d*l.d)) : wordOwner owner (q.val/l.d)=owner (pairAt l.d q).1 := by
    have lower : q.val/l.d < l.d := (pairAt l.d q).1.isLt
    simp only [wordOwner,dite_eq_left lower]; rfl
  have skip (q : ℕ) (hq : q<l.d*l.d) (miss : wordOwner owner (q/l.d)≠l.teamID)
      (mu : Memory w) (old : I q mu) : I (q+1) mu := by
    let pos : Fin (l.d*l.d) := ⟨q,hq⟩
    exact ⟨old.1,old.2.1.skip pos ((digits pos) ▸ miss),old.2.2⟩
  have step (q : ℕ) (hq : q<l.d*l.d) (own : wordOwner owner (q/l.d)=l.teamID)
      (u : Bank w) (mu : Memory w) (old : I q mu) (cur : readings u 7=base+3*vertexPrefix l (wordOwner owner) n blocks q)
      (prep : TeamRowPrepare.ReadyRow l (readings mu) q (.ofWords u mu)) (fs : List (TeamRAM.Event w)) (z : Bank w) (mz : Memory w)
      (row : Runs pub mac (if q/l.d=q%l.d then diagonalRole n b h K s else strictRole n b h K s) u mu fs z mz) :
      I (q+1) mz ∧ readings z 7=readings u 7+(if q/l.d=q%l.d then 0 else 3*strictVertices n l.d blocks) ∧
        readings z 22=q ∧ readings z 23=l.d*l.d := by
    let pos : Fin (l.d*l.d) := ⟨q,hq⟩
    let v := pairAt l.d pos
    have vk : key v=q := congrArg Fin.val (finProdFinEquiv.apply_symm_apply pos)
    have same : (q/l.d=q%l.d)=(v.1=v.2) := propext (show v.1.val=v.2.val ↔ _ from Fin.val_inj)
    have rr : Runs pub mac (if v.1=v.2 then diagonalRole n b h K s else strictRole n b h K s) u mu fs z mz := by
      by_cases hit : v.1=v.2
      · simpa only [ite_eq_left hit,ite_eq_left (same.mpr hit)] using row
      · simpa only [ite_eq_right hit,ite_eq_right (fun h => hit (same.mp h))] using row
    have ret := role_return P v ((digits pos) ▸ own) old.1 (vk.symm ▸ old.2.1) (vk.symm ▸ cur) (vk.symm ▸ prep) rr
    exact ⟨⟨fun a inSrc => (ret.sourceWords a inSrc).trans (old.1 a inSrc),vk ▸ ret.next,
      fun a top => (ret.above a top).trans (old.2.2.1 a top),
      advance v u mu fs z mz ((digits pos) ▸ own) old.1 (vk.symm ▸ cur) (vk.symm ▸ prep) rr old.2.2.2⟩,by simpa only [same] using ret.vertex,ret.cursor.trans vk,ret.bound⟩
  obtain ⟨H,_,⟨src,past,above,invariant⟩,cur,pubEq,_⟩ := ownedGroups_return_induction n blocks b h K s l (wordOwner owner) I base
    P.fits P.seed.frame start (fun _ _ hi => P.inventory hi.1) skip step run
  have ptr := (P.inventory src).2.1
  obtain ⟨count,here,triples⟩ := published A owner base H.pre t past ptr (frame_before P) cur
  refine ⟨H,H.traceOK,?_,invariant,pubEq⟩
  rw [pubEq]
  refine ⟨count,here,triples,fun a inSrc ne => (publishVertexCount_other _ _ _ _ ne).trans (src a inSrc),?_⟩
  intro a top
  have before := frame_before P
  have room : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
  exact (publishVertexCount_other _ _ _ _ (by omega)).trans (above a top)

include P in
/-- Every native traversal recovers its field-46 and field-78 readback,
selector and vertex column, and exact chronological private word. -/
theorem native_return (run : Runs pub mac (ownedGroups n b h K s) r original es t mt) :
    ∃ H : OwnedReturnTrace pub mac l n b h K s r original es t mt,
      DiagonalResidueRAM.TraceOK es (H.rows.flatMap (List.flatMap TeamRAM.Event.choices)) es.length ∧
        PublicColumn (l := l) A owner power base stop original mt := by
  obtain ⟨H,ok,col,_,_⟩ := native_return_induction P (fun _ => True) trivial (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) run
  exact ⟨H,ok,col⟩

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeBanksNative

/-! # Preparing every routed field visit with the actual owned-group program

The physical traversal reads its delivered row inputs, makes the exact private
choices of the finite path, publishes the number of genuine vertices and
retains the static deck. Its returned memory and the length-only allocation
supply all lookup hypotheses needed before the field cell evaluator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical Padding.Banks TeamRowSources
open VPVNP.BurstRAM RoutingISA DiagonalTallyPacketEmit

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop : ℕ} {initial final : Memory w}

/-- Any allocated frame word except the owned count is unchanged after the physical traversal. -/
theorem Readback.field (h : Readback (l:=l) A owner power base stop initial final) (j : ℕ) (hj : j<112) (other : j≠46) :
    readings final (l.frame+j)=readings initial (l.frame+j) :=
  congrArg Fin.val (h.sourceWords _ (primary hj) (by omega))

/-- The primary frame becomes the genuine cube lookup frame when the count is published.
The original arbitrary count word is immaterial. -/
theorem Readback.resident (h : Readback (l:=l) A owner power base stop initial final) (f : Frame)
    {pub : Arg → Word w} (ptr : readings pub 0=l.frame)
    (count : f.count=(CubeVisits.teamList A.axis blocks owner l.teamID).length)
    (initialFrame : Frame.resident {f with count:=readings initial (l.frame+46)} (readings pub) (readings initial)) :
    f.resident (readings pub) (readings final) := by
  dsimp only [Frame.resident] at initialFrame ⊢
  rw [ptr] at initialFrame ⊢
  obtain ⟨_,tr,rec,ref,ds,z,o,wd,vt⟩ := initialFrame
  exact ⟨h.count.trans count.symm,(h.field 78 (by decide) (by decide)).trans tr,(h.field 79 (by decide) (by decide)).trans rec,
    (h.field 80 (by decide) (by decide)).trans ref,(h.field 45 (by decide) (by decide)).trans ds,
    (h.field 81 (by decide) (by decide)).trans z,(h.field 82 (by decide) (by decide)).trans o,
    (h.field 83 (by decide) (by decide)).trans wd,(h.field 84 (by decide) (by decide)).trans vt⟩

end FiniteEvaluator.CubeTriple

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally Padding.Banks
open FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (t : Fin (R+1))

/-- Place the paper's finite packet plan in the native length-only routing arena.
The secondary header starts immediately after the supplied geometry allocation. -/
def planArena (L : FieldPacketPlan N F) (R header profile cells cables maxRows stride : ℕ) : CubeArena.Layout :=
  ⟨⟨header,L.alphabet,L.dimension+1,L.blocks,profile,declarationCap L.dimension L.alphabet L.blocks L.bitWidth L.copies L.supply⟩,
    L.dimension,L.bitWidth,L.copies,L.alternatives,L.supply,cells,cables,maxRows,R+1,stride⟩

variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (B : DiagonalTallyAllocation.Bounds) (l : TypedTaskBuilder.Layout) (sw bw : ℕ)
variable (pub : Arg → Word w)

local notation "arena" => planArena L R header profile cells cables maxRows stride
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "number" => Fin.val ∘ V.owners R (Sigma.fst (Prod.fst raw))
local notation "packetBase" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header arena)
local notation "singleBase" => CubeArena.Layout.singleBank arena
local notation "A" => bankData V R raw packetBase singleBase
local notation "scan" => CubeArena.Layout.scanner arena (Fin.val (pub 0)) (Fin.val t) (Fin.val axis) (CubeArena.Layout.rowSelectorBits arena)
local notation "vBase" => CubeArena.Layout.vertexBase arena
local notation "publicBase" => CubeArena.Layout.publicBase arena
local notation "power" => CubeArena.Layout.powerBase arena
local notation "fresh" => CubeArena.Layout.stop arena
local notation "f" => CubeAllocation.frame arena table B l sw bw (List.length (teamPairs V R raw t))
local notation "dst" => DiagonalTallyAllocation.AfterTasks.ids (CubeAllocation.after arena table B l sw bw)
local notation "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "Y" => cubeInputs V R raw t packetBase f rfl table fresh dst

/-- Original cube precondition and allocated sources at any genuine readback,
also for an inverse-reconstructed physical history. -/
theorem cube_ready_of_readback (initial mem : Memory w)
    (h : CubeTriple.Readback (l:=scan) A number power vBase publicBase initial mem)
    (boot : CubeDeck.At table f fresh (readings initial))
    (initialFrame : Frame.resident {f with count:=readings initial ((pub 0).val+46)} (readings pub) (readings initial))
    (tableWord : readings initial ((pub 0).val+47)=ptr) (dstWord : readings initial ((pub 0).val+71)=dst)
    (first : (pub 0).val+112 ≤ header) (word : (CubeAllocation.after arena table B l sw bw).packed ≤ 2^w) :
    CubePacket.Prepared Y pub mem ∧ CubePacket.Sources Y (CubeAllocation.tasks arena table B l sw bw) := by
  have ordered := V.numbered_pairs R raw t
  have cap := CubeAllocation.team_count arena axis number t.val
  have length := congrArg List.length ordered
  have bounded : (V.teamPairs R raw t).length ≤ (arena).vertexCap := length.symm ▸ cap
  have place : publicBase ≤ fresh := by
    have ss := (arena).separated
    have pair : (arena).pairBase ≤ (arena).cellBank := Nat.le_add_right ..
    exact ss.2.2.2.1.trans (pair.trans ss.2.2.2.2.2)
  have triple := V.team_triples R raw t packetBase singleBase vBase mem h.triples
  have views x (who : V.owners R raw.1.1 (x.row axis).1=t) := h.views x (congrArg Fin.val who)
  have deck := h.deck table f f fresh place boot
  have frame := h.resident f (pub:=pub) rfl length.symm initialFrame
  have room := CubeAllocation.rooms arena table B l sw bw A rfl bounded first word
  obtain ⟨frameRoom,deckRoom,tripleRoom,bankRoom,descs,refs,endWord⟩ := room
  have regions := CubeAllocation.sources arena table B l sw bw A rfl bounded
  exact ⟨V.cubeInputs_original R raw t packetBase f rfl table fresh dst singleBase deck frame triple views
    ((h.field 47 (by decide) (by decide)).trans tableWord) ((h.field 71 (by decide) (by decide)).trans dstWord)
    frameRoom deckRoom tripleRoom (fun j => bankRoom ((V.teamPairs R raw t).get j).1) descs refs endWord,
    V.cubeInputs_sources R raw t packetBase f rfl table fresh dst _ regions.1 regions.2.1
      (fun j => regions.2.2 ((V.teamPairs R raw t).get j).1)⟩

/-- The native outer loop consumes the original private routed word and returns
with the actual cube inputs ready for evaluation in shared memory. Both the
pre-cell lookup precondition and all regions protected during the cell stage
come from this run and the jointly allocated address space. -/
theorem owned_cube_ready (mac : TeamOpcode.Macros w 8) (r : Bank w) (initial : Memory w)
    (actual claimed : ℕ) (rows : Sym2 (Fin L.alphabet) → Fin (L.dimension+1) → ℕ)
    (setup : TeamRows.PhysicalSetup (l:=scan) A number power vBase publicBase actual claimed rows pub initial)
    (boot : CubeDeck.At table f fresh (readings initial))
    (initialFrame : Frame.resident {f with count:=readings initial ((pub 0).val+46)} (readings pub) (readings initial))
    (tableWord : readings initial ((pub 0).val+47)=ptr) (dstWord : readings initial ((pub 0).val+71)=dst)
    (first : (pub 0).val+112 ≤ header) (word : (CubeAllocation.after arena table B l sw bw).packed ≤ 2^w) :
    let tape := (((Scatter.nativeWordsEquiv L.bitWidth L.supply raw.1.1 axis (V.owners R raw.1.1)) raw.1.2).2 t).val
    Owned.TraceRun pub mac (TeamRows.ownedGroups L.dimension L.bitWidth L.copies L.alternatives L.supply)
      r initial tape (4+(TeamRows.ticks scan (TeamRows.wordOwner number)
        (TeamRows.physicalCostAt scan L.blocks L.bitWidth L.copies L.alternatives L.supply axis)+11))
      (fun _ mem => CubePacket.Prepared Y pub mem ∧ CubePacket.Sources Y (CubeAllocation.tasks arena table B l sw bw)) := by
  intro tape
  have run := CubeTriple.native_run setup mac r
  have script := V.team_tape R raw t scan rfl rfl packetBase singleBase
  rw [show tape = _ from script]
  apply run.mono le_rfl
  intro _ mem h
  exact V.cube_ready_of_readback R raw t header profile cells cables maxRows stride table B l sw bw pub
    initial mem h boot initialFrame tableWord dstWord first word

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkBottomPrepPlan

/-! # A public width initializer shared by all private wired witnesses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.PhysicalEpochs Packing.Inherited Packing.Inherited.WorkWords Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open Shortening.PreparedBins TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar SelectedSchedule
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1200000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring teams r time pins link inner n Edge}

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*TeamScales.logWidth r n
local notation "B" => boundary S (d+1)
local notation "O" => Pins S (d+1) B w 0
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "dB" => seedDescriptionWidth n r axes d (headerFactor*TeamScales.logWidth r n) (BottomGridBank.bodyBudget cap)
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "header" => WorkWords.grouped tiles extent

variable {σ : Type} [Fintype σ] (base : Frame σ (Pins S (d+1) (boundary S (d+1)) (60*TeamScales.logWidth r n) 0))

/-- Pre-evaluate the actual joint public seed circuit on its fixed all-zero input. Every
published output wire selects one of two constants. Only the public frame is used to choose
these wires, before the private factor lists and field tables are supplied. -/
noncomputable def staticSeedWidthFrame : Frame σ (OuterWidthPins S (d+1) B w 0) :=
  (constants σ).select (Sum.inr ∘ (seedWidthFrame S plan base).eval (fun _ => false))

theorem staticSeedWidthFrame_size : (staticSeedWidthFrame S plan base).size ≤ 2 := by
  simpa only [staticSeedWidthFrame,Frame.select_size] using constants_size σ

/-- Every literal is the corresponding output bit of the public width computation. -/
theorem staticSeedWidthFrame_eval (x : σ → Bool) : (staticSeedWidthFrame S plan base).eval x =
    (seedWidthFrame S plan base).eval (fun _ => false) := by
  funext j
  simp [staticSeedWidthFrame,constants_eval]

omit [NeZero D] in
/-- The actual total record budget for the seed pays both its work and incidence slab. -/
theorem seedBirth_room_of_mass (room : mass < 2^w) : copies*(2*cap) < 2^w := by
  apply lt_of_le_of_lt _ room
  change copies*(2*cap) ≤ baseMass _ cap _ copies dB
  unfold baseMass
  exact (Nat.mul_le_mul_left copies (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))).trans
    (Nat.le_add_left _ _)

variable (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Choose the shared physical seed before the private witnesses. For each private verifier
the original computed geometry is admissible, the two width words match its native birth
lineages, and the grouped port rows read the correct attachment and width. -/
theorem exists_seedWidth_frame (σ : Type) [Fintype σ] (room : mass < 2^w) :
    ∃ base : Frame σ O, base.size ≤ 2 ∧
    ∀ {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
      (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
      (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
      (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
      (x : σ → Bool), let a := seedState S G d order position copies table (base.eval x)
      Good (boundaryBudget S mass) 0 a ∧
      WidthReads a (seedBirthPrograms S order position W tag sites edges ports table (base.eval x))
        ((seedWidthFrame S plan base).eval x) ∧ (header).Reads a.pack.layout a.rows.site (Function.Embedding.refl _) ∧
      let fields := seedBirthFields W position tag sites edges ports copies dB
      SiteCap a.route (fields false) false (seedPublicBase (Fintype.card (DeckGrid.Direction axes))) ∧
        SiteCap a.route (fields true) true mass := by
  have cap₀ : mass ≤ 1+boundaryBudget S mass 0 := by rw [boundary_zero]; omega
  obtain ⟨f,hf,h⟩ := exists_seed_birth_frame (d := d) (G := G) (order := order) («w» := w)
    S position copies dB σ plan.fits plan.small (boundaryBudget S mass) cap₀
  refine ⟨f,hf,?_⟩
  intro g len state W tag ns ne np sites edges ports table x a
  have good := (h W tag sites edges ports table x).1
  have read := seedWidthFrame_reads S plan f order position W tag sites edges ports table x (boundaryBudget S mass)
    good (seedBirth_room_of_mass (D := D) room)
  exact ⟨good,read.1,read.2,(h W tag sites edges ports table x).2⟩

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end
