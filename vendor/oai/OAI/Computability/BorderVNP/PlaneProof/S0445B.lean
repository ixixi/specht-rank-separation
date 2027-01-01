module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0439
public import OAI.Computability.BorderVNP.PlaneProof.S0426B
public import OAI.Computability.BorderVNP.PlaneProof.S0238
public import OAI.Computability.BorderVNP.PlaneProof.S0439B
public import OAI.Computability.BorderVNP.PlaneProof.S0434
public import OAI.Computability.BorderVNP.PlaneProof.S0360
public import OAI.Computability.BorderVNP.PlaneProof.S0433
public import OAI.Computability.BorderVNP.PlaneProof.S0428
public import OAI.Computability.BorderVNP.PlaneProof.S0437
public import OAI.Computability.BorderVNP.PlaneProof.S0361
public import OAI.Computability.BorderVNP.PlaneProof.S0440
public import OAI.Computability.BorderVNP.PlaneProof.S0408B
public import OAI.Computability.BorderVNP.PlaneProof.S0422
public import OAI.Computability.BorderVNP.PlaneProof.S0148

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomSeed

/-! # Concrete original-site roster and one-copy sidecar capacity -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA.CubeArena _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0238 (log_width)

private theorem header_word_polynomial {n r : ℕ} (hn : 1≤n) (hr : 1≤r) :
    2^(60*logWidth r n) ≤ (4*(r*n+1))^60 := by
  have pos : 1 < 2*n*r := by
    have h := Nat.mul_le_mul_right (2*n) hr
    rw [one_mul,Nat.mul_comm r (2*n)] at h; omega
  have before := Nat.pow_pred_clog_lt_self (b:=2) (by decide) pos
  have power : 2^Nat.clog 2 (2*n*r) ≤ 4*(r*n+1) := by
    have step : Nat.clog 2 (2*n*r) = Nat.clog 2 (2*n*r)-1+1 := by
      have := Nat.clog_pos (by decide : 1<2) pos; omega
    conv_lhs => rw [step,pow_succ]
    have adjusted : (2:ℕ)^(Nat.clog 2 (2*n*r)-1)<2*n*r := before
    have right : 2*n*r = 2*(r*n) := by ring
    have raw := Nat.mul_le_mul_right 2 adjusted.le
    omega
  rw [log_width,Nat.mul_comm 60,pow_mul]
  exact Nat.pow_le_pow_left power _

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ}

/-- The public seed's actually installed channel width has a polynomial
ceiling before any private routing choices are made. -/
theorem channel_room_of_seed {a : ℕ} (scales : EpochScales S a extra) {n r header : ℕ}
    (hn : 1≤n) (hr : 1≤r) (seed : Nonempty (SeedPlan S n r (CoverScale.initialDepth (Epoch.Cube D) r n-1)
      (epochs scales.τ n) (TeamScales.width n scales.α) header Q)) :
    DeckGrid.seedChannelWidth n r (Fintype.card (Epoch.Cube D))
        (CoverScale.initialDepth (Epoch.Cube D) r n-1) ≤ (4*(r*n+1))^60 := by
  obtain ⟨plan⟩ := seed
  have copies : 1≤width n scales.α := by
    have real : 1≤(n:ℝ) := by exact_mod_cast hn
    exact Nat.le_floor (by simpa using Real.one_le_rpow real (by exact_mod_cast scales.alpha_pos.le))
  have size := plan.small
  have channel := (Nat.le_mul_of_pos_left _ copies).trans size.le
  exact channel.trans (header_word_polynomial hn hr)

/-- The actual nonempty seed plan supplies the one-copy mark ceiling. This
polynomial estimate uses only its already fitted physical channel and holds
for every original-tile placement and every accepted history. -/
theorem mark_room_of_seed {a : ℕ} (scales : EpochScales S a extra) {n r header : ℕ}
    (hn : 1≤n) (hr : 1≤r) (seed : Nonempty (SeedPlan S n r (CoverScale.initialDepth (Epoch.Cube D) r n-1)
      (epochs scales.τ n) (TeamScales.width n scales.α) header Q)) :
    DeckGrid.seedSiteCapacity n r (Fintype.card (Epoch.Cube D))
        (CoverScale.initialDepth (Epoch.Cube D) r n-1) ≤ 2*(4*(r*n+1))^60 :=
  (DeckGrid.seed_capacity_le n r _ _).2.trans (Nat.mul_le_mul_left 2 (channel_room_of_seed scales hn hr seed))

/-- Primitive bounds for the exact selected cube and the global number of
retained original bundle rows. The geometry end is the real allocated end of
the decoder preceding the cube. -/
theorem JointSchedule.eventually_signed_source_sizes {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let W := b.physical.word n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      ∀ (dir : Directory.Layout) (next profile gates outputs width : ℕ),
        let base := GeometryAdvice.Allocation.stop (next+7*dir.candidates) profile gates outputs width W
        base ≤ 2*r*n →
        (selectedSizes base symbols X cells cables dir.candidates R r n profile).Le (4*(r*n+1)^2) ∧
          (epochCopies S)^T*V ≤ r*n+1 := by
  filter_upwards [b.eventually_cube_primitives cube,eventually_compiled_dimensions S s,eventually_ge_atTop 1]
    with n primitive geometry hn
  intro r R W X symbols start V T cells cables dir next profile gates outputs width base baseFit
  have hr := stretch_one b.ρ n
  have bounds := (geometry r hr).2.2.1
  have teams := (b.sizes hn).1
  change R=TeamScales.teams s.α s.τ (S.fanIn^S.rounds) n at teams
  rw [←teams] at bounds
  change routingRows (boundary S start T) cells ((epochCopies S)^T*V) (R*V)≤r*n at bounds
  unfold routingRows CellAddressCircuit.count at bounds
  refine ⟨selectedSizes_bound hr baseFit primitive.2.1 primitive.2.2.2.2.1 (by omega)
    (by dsimp only [cables]; omega) (candidates_le_geometry_stop dir next profile gates outputs width W) primitive.2.2.1,by omega⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRoutePinnedFrame

/-! # Routing-array pointers in the ordinary signed boot bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction TeamContraction.ProcessorSlots Packing RoutingOutputs

/-- The five scheduler pointers supplied by the fixed scalar bank. The count is produced later by the two writers. -/
structure TablePointers (tab : TableLayout) (mem : ℕ → ℕ) : Prop where
  records : mem (tab.frame+12) = tab.records
  widths : mem (tab.frame+16) = tab.widths
  offsets : mem (tab.frame+17) = tab.offsets
  used : mem (tab.frame+18) = tab.used
  ordinals : mem (tab.frame+20) = tab.ordinals

/-- Install the routing and task operands in the caller's public bank. The geometry and packet
encoders subsequently supply their own ordinary fields. -/
noncomputable def _root_.OAI.Computability.BorderVNP.RoutingISA.SignedTaskArena.Layout.routeBank {w : ℕ} (l : SignedTaskArena.Layout)
    (frame : ℕ) (other : Arg → Word w) (j : Arg) : Word w :=
  (l.bootOperand frame j.val).elim (other j) (TeamTapeInputEmit.word w)

variable {w : ℕ}

/-- At the five scheduler pointer positions the complete public argument bank has the
actual cube-arena values, even after the geometry and reference-packet encoders. -/
theorem pinnedTablePointers (arena : SignedTaskArena.Layout) (B : PacketOperands) (frame count : ℕ)
    (other : Arg → Word w) (origin edges cells : ℕ) (m : Memory w)
    (room : arena.cube.stop < 2^w) :
    let pub := B.bank (core (arena.routeBank frame other) origin edges cells)
    (∀ j ∈ [12,16,17,18,20], m (frame+j) = pub (Fin.ofNat 32 (j+1))) →
      TablePointers (arena.cube.table frame count) (readings m) := by
  intro pub hw
  let tab := arena.cube.table frame count
  have endRoom : arena.cube.pairBase < 2^w := by
    have low : arena.cube.pairBase ≤ arena.cube.stop := by
      unfold CubeArena.Layout.stop CubeArena.Layout.cellBank
      omega
    exact low.trans_lt room
  have fit : tab.records < 2^w ∧ tab.widths < 2^w ∧ tab.offsets < 2^w ∧ tab.used < 2^w ∧ tab.ordinals < 2^w := by
    dsimp only [tab,CubeArena.Layout.table,TableLayout.reserve]
    dsimp only [CubeArena.Layout.pairBase,TableLayout.reserveEnd] at endRoom
    omega
  have atArg (j : ℕ) (hj : j ∈ [12,16,17,18,20]) (ptr : ℕ)
      (key : arena.bootOperand frame (j+1) = some ptr) (bound : ptr < 2^w) :
      readings m (frame+j) = ptr := by
    have h := congrArg Fin.val (hw j hj)
    have lo : 7 ≤ (Fin.ofNat 32 (j+1)).val := by simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide
    have hi : (Fin.ofNat 32 (j+1)).val ≤ 21 := by simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide
    change (m (frame+j)).val = _
    rw [h,show pub _ = core (arena.routeBank frame other) origin edges cells (Fin.ofNat 32 (j+1)) from
      B.bank_passthrough _ _ lo hi]
    have no : core (arena.routeBank frame other) origin edges cells (Fin.ofNat 32 (j+1)) =
        arena.routeBank frame other (Fin.ofNat 32 (j+1)) := by
      simp at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> rfl
    have val : (Fin.ofNat 32 (j+1)).val = j+1 := Nat.mod_eq_of_lt (by simp at hj; omega)
    rw [no,SignedTaskArena.Layout.routeBank,val,key]
    exact Nat.mod_eq_of_lt bound
  exact ⟨atArg 12 (by decide) _ rfl fit.1,atArg 16 (by decide) _ rfl fit.2.1,
    atArg 17 (by decide) _ rfl fit.2.2.1,atArg 18 (by decide) _ rfl fit.2.2.2.1,
    atArg 20 (by decide) _ rfl fit.2.2.2.2⟩

/-- The allocated startup's complete pin/profile computation preserves all five encoded
pointers in the genuine reached RAM. -/
theorem pinnedTablePointers_of_profile {d : ℕ} (task : SignedTaskArena.Layout) (start : StartupArena)
    (team : Fin start.teams) (slot count : ℕ) (p : ReferencePacket w d) (other : Arg → Word w)
    (origin edges cells : ℕ) (guess : ℕ → Bool) {f : BroadcastFrame} {advice : AdviceLayout}
    {bits : List Bool} {bank : Bank w} {saved after : Memory w} (room : task.cube.stop < 2^w) :
    let B := start.operands team slot p
    let pub := B.bank (core (task.routeBank start.frame other) origin edges cells)
    B.Fits w → ∀ {F : Pins.ProcessorFields B.layout}, JointHeader.BootHeaderState F f advice p pub bits bank saved →
      (∀ j < start.next, after j = Pins.preparedMemory B.layout guess saved B.layout.count j) →
        TablePointers (task.cube.table start.frame count) (readings after) := by
  intro B pub fitted F boot resident
  have base : (pub 0).val = start.frame := B.frameBase_word _ fitted
  have kept := (PackedHistoryCircuit.resident_frames start team slot p guess base boot resident).1
  apply pinnedTablePointers task B start.frame count other origin edges cells after room
  intro j hj
  have hj' : j < 31 := by simp at hj; omega
  simpa only [base] using kept ⟨j,hj'⟩

/-- Only the five indicated addresses are needed when a later native pass overwrites other core fields. -/
theorem TablePointers.transfer {tab : TableLayout} {m m' : ℕ → ℕ} (p : TablePointers tab m)
    (keep : ∀ j ∈ [12,16,17,18,20], m' (tab.frame+j) = m (tab.frame+j)) : TablePointers tab m' :=
  ⟨(keep 12 (by decide)).trans p.records,(keep 16 (by decide)).trans p.widths,
    (keep 17 (by decide)).trans p.offsets,(keep 18 (by decide)).trans p.used,(keep 20 (by decide)).trans p.ordinals⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyCubeOperands

/-! # Materializer inputs after the selected cube ID suffix is appended -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCubeSuffix

open VPVNP.BurstRAM RoutingISA DiagonalTallyMaterialize DiagonalTallyRAM DiagonalTallyCellReports
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0252 (supplied_unchanged)

/-- Actual source words reached by a prepared list lie below its declared exclusive bound. -/
theorem reads_below {w : ℕ} (m : Memory w) (limit p : ℕ) (os : List Operand)
    (valid : supplied m limit p os) (j : ℕ) (read : operandReads p os j) : j<limit := by
  induction os generalizing p with
  | nil => exact False.elim read
  | cons o os ih =>
    obtain ⟨hp,ho,_,_,ht⟩ := valid
    obtain ⟨off,place,digits,refs⟩ := ho
    rcases read with h | h | h | h | ⟨r,hr,eq⟩ | h
    · omega
    · simpa [h] using off
    · simpa [h] using place
    · omega
    · exact eq ▸ refs r hr
    · exact ih (p+5) ht h

/-- Concatenation of consecutive, physically validated descriptor arrays. -/
theorem supplied_append {w : ℕ} (m : Memory w) (limit p : ℕ) (xs ys : List Operand)
    (hx : supplied m limit p xs) (hy : supplied m limit (p+5*xs.length) ys) :
    supplied m limit p (xs++ys) := by
  induction xs generalizing p with
  | nil => simpa using hy
  | cons x xs ih =>
    obtain ⟨a,b,c,d,t⟩ := hx
    refine ⟨a,b,c,d,ih (p+5) t ?_⟩
    simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hy

/-- The one-unit operands for the actual sequence of selected table IDs. -/
def Frame.packetOperands (f : Frame) (dir trueAddr : ℕ) (ids : Fin f.count → ℕ) :=
  List.ofFn fun i => packetOperand f.parameters (f.ids+i.val) f.zeroAddr (dir+82) trueAddr (ids i)

/-- The genuine suffix write updates the total count and supplies all the cell and cube operands
together. The earlier cell descriptors and their named source words remain readable. -/
theorem Frame.supplied_after_append {w : ℕ} (f : Frame) (m mt : Memory w)
    (dir limit trueAddr : ℕ) (cells : List Operand) (ids : Fin f.count → ℕ)
    (image : readings mt=f.image dir (readings m)) (length : cells.length=f.prior)
    (old : supplied m f.start f.descriptors cells)
    (noCountRead : ∀ a, operandReads f.descriptors cells a → a≠dir+35)
    (dirRoom : dir+95<f.start) (idStart : dir+35<f.ids) (idRoom : f.ids+f.count ≤ f.start)
    (zeroRoom : f.zeroAddr<f.start) (trueRoom : trueAddr<f.start)
    (zeroFrame : f.zeroAddr≠dir+35) (trueFrame : trueAddr≠dir+35)
    (literalPtr : (m (dir+82)).val=trueAddr) (zeroValue : (m f.zeroAddr).val=0) (trueValue : (m trueAddr).val=1)
    (selected : ∀ i : Fin f.count,(m (f.ids+i.val)).val=ids i)
    (rowRoom : f.start+5*f.count ≤ limit) (coordFit : ∀ i, f.parameters+ids i<2^w)
    (wpos : 0<w) :
    supplied mt limit f.descriptors (cells++f.packetOperands dir trueAddr ids) ∧
      (mt (dir+35)).val=cells.length+(f.packetOperands dir trueAddr ids).length := by
  have old' := supplied_unchanged m mt f.descriptors f.start cells old (by
    intro j hj
    apply Fin.ext
    change readings mt j=readings m j
    rw [image,f.image_before _ _ (reads_below m f.start f.descriptors cells old j hj) (noCountRead j hj)])
  have each (i : Fin f.count) :
      (packetOperand f.parameters (f.ids+i.val) f.zeroAddr (dir+82) trueAddr (ids i)).resident mt
        (f.start+5*i.val) := by
    rw [← selected i]
    exact f.packetOperand_resident dir m mt image i.val i.isLt dirRoom idRoom zeroRoom trueAddr
      trueRoom (by omega) zeroFrame trueFrame literalPtr zeroValue trueValue
  have res := residents_ofFn mt f.start _ each
  have lim : f.start ≤ limit := by omega
  have new : supplied mt limit f.start (f.packetOperands dir trueAddr ids) := by
    apply supplied_of_residents mt f.start limit _ res (by simpa [packetOperands] using rowRoom)
    intro o ho
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ho
    constructor
    · simp only [Operand.before,packetOperand,List.length_cons,List.length_nil,Nat.zero_add,
        List.mem_singleton,forall_eq]
      have hi := i.isLt
      omega
    · rw [Operand.fits,packetOperand_pair]
      refine ⟨coordFit i,wpos,?_⟩
      change 1<2^w
      exact Nat.one_lt_two_pow wpos.ne'
  refine ⟨supplied_append mt limit f.descriptors cells _ (supplied_mono mt lim _ _ old') ?_,?_⟩
  · simpa only [length,Frame.start] using new
  · change readings mt (dir+35)=_
    rw [image]
    simp [Frame.image,length,packetOperands]

end DiagonalTallyCubeSuffix

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeTripleNative

/-! # The field lookup directory returned by the complete native team traversal

The team receives the installed fixed deck above the mutable vertex arena.
The actual strict and diagonal callbacks thread the complete triple column
through every ordered role. The publication returns both its length and each
owned vertex's physical input bank in the same memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.TeamRowSources BorderVNP.Cube.Tally VPVNP.BurstRAM RoutingISA RoutingISA.Owned
open DiagonalTallyPacketEmit (Visit Frame)
open scoped Classical

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} (A : Data n l.d blocks b h K s)
variable (owner : Fin l.d → ℕ)

local notation "vertices" => CubeVisits.teamList A.axis blocks owner l.teamID
local notation "reading" => visit A.packetBase (bankWidth n b h K s) A.select A.demand A.supply

/-- Concrete chronological visits and their actual field lookup inputs on this team. -/
noncomputable def visits (i : Fin (vertices).length) : Visit n b h K s := reading ((vertices).get i)

/-- Physical readout returned to the cube lookup and the subsequent cell routines. -/
structure Readback (power base stop : ℕ) (original mem : Memory w) : Prop where
  count : readings mem (l.frame+46)=(vertices).length
  pointer : readings mem (l.frame+78)=base
  triples : ∀ i, (visits (l := l) A owner i).tripleAt (readings mem) (base+3*i.val)
  views : ∀ x : View n l.d blocks (h*b), owner (x.row A.axis).1=l.teamID → A.Holds mem x
  sourceWords : ∀ a ∈ source l power n, a ≠ l.frame+46 → mem a=original a
  above : ∀ a, stop ≤ a → mem a=original a

variable {A owner} {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {original mem : Memory w}
variable (P : PhysicalSetup A owner power base stop actual claimed rows pub original)

include P in
/-- The real `ownedGroups` program executes on its physical length advice and
routed packet input. Its actual returned memory contains every triple in the
team's chronological list and every incident bank, and retains the fixed deck
placed above the column. -/
theorem native_run (mac : TeamOpcode.Macros w 8) (r : Bank w) :
    TraceRun pub mac (ownedGroups n b h K s) r original (choices l (wordOwner owner) (A.privateTapeAt l))
      (4+(ticks l (wordOwner owner) (physicalCostAt l blocks b h K s A.axis)+11))
      (fun _ mt => Readback A owner power base stop original mt) := by
  let J (q : ℕ) (mu : Memory w) := Past (l := l) A owner base q mu ∧ ∀ a, stop ≤ a → mu a=original a
  have start : J 0 original := ⟨past_zero A owner base original,fun _ _ => rfl⟩
  have skip (v : Fin l.d × Fin l.d) (miss : owner v.1 ≠ l.teamID) (mu : Memory w) (old : J (key v) mu) :
      J (key v+1) mu := by
    let q := finProdFinEquiv v
    have pair : pairAt l.d q = v := finProdFinEquiv.symm_apply_apply _
    exact ⟨old.1.skip q (pair ▸ miss),old.2⟩
  have step (v : Fin l.d × Fin l.d) (own : owner v.1 = l.teamID) (u : Bank w) (mu : Memory w) (t : Bank w) (mt : Memory w)
      (old : J (key v) mu) (cursor : readings u 7=base+3*vertexPrefix l (wordOwner owner) n blocks (key v))
      (stages : PhysicalStages A power actual pub u mu t mt v) : J (key v+1) mt :=
    ⟨stage P v own cursor old.1 stages,fun a upper => (stage_above P v own cursor stages a upper).trans (old.2 a upper)⟩
  apply (P.physical_run_induction mac r J start skip step).mono le_rfl
  intro t mt done
  obtain ⟨pre,⟨past,above⟩,rfl⟩ := done.publication
  have ptr : readings pre (l.frame+78)=base := by
    have same := done.sourceWords _ (primary (by decide : 78<112)) (by omega)
    rw [publishVertexCount_other _ _ _ _ (by omega)] at same
    exact (congrArg Fin.val same).trans P.directory
  obtain ⟨count,here,triples⟩ := published A owner base pre t past ptr (frame_before P) done.vertex
  refine ⟨count,here,triples,done.views,done.sourceWords,?_⟩
  intro a upper
  have before := frame_before P
  have stopRoom : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
  exact (publishVertexCount_other _ _ _ _ (by omega)).trans (above a upper)

/-- Every selected triple's vertex input is available at its physical local bank. -/
theorem Readback.banks (done : Readback (l := l) A owner power base stop original mem) (i : Fin (vertices).length) :
    let v := visits (l := l) A owner i
    VertexAt mem v.base v.selector v.vertex v.ends v.supply := by
  let pv := (vertices).get i
  let x : View n l.d blocks (h*b) := .vertex pv.1 pv.2
  have owns := (CubeVisits.mem_teamList A.axis blocks owner l.teamID pv).mp (List.get_mem vertices i)
  apply done.views x
  exact (View.vertex_row_owner A.axis pv.1 pv.2) ▸ owns

/-- The genuine fixed field deck survives the entire row traversal and publication.
The final frame may use its newly computed directory count. -/
theorem Readback.deck {F : Type*} [Fintype F] (done : Readback (l := l) A owner power base stop original mem)
    (table : TableEntry n b h K s → F) (before after : Frame) (fresh : ℕ) (place : stop ≤ fresh)
    (boot : CubeDeck.At table before fresh (readings original)) : CubeDeck.At table after fresh (readings mem) :=
  CubeDeck.At.preserve table before fresh boot after fun a lo _ => congrArg Fin.val (done.above a (place.trans lo))

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedScheduledWords

/-! # Scanner metadata in the returned native group schedule

The decoder writes the claimed row array and its chosen coordinate. The
minimum check is read-only. The group schedule writes only the three arrays
beginning at the end of the powers table. Consequently every earlier
scanner operand retains its decoded or pinned value, and the owner array
contains exactly the schedule's greedy owners.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open LocalRow CubeHeaderInstall TeamContraction.ProcessorSlots

/-- Addresses below the weight array precede each of the three arrays written
by the native group schedule. -/
theorem Layout.schedule_before (a : Layout) {wl : GroupWeights.Layout} {tl : TeamNative.Layout}
    {before after : ℕ → ℕ} (run : GroupWeights.ScheduleResult wl tl before after)
    (weights : wl.weights = a.groupWeights) (totals : tl.totals = a.teamTotals)
    (owners : tl.owners = a.ownerBase) {x : ℕ} (hx : x < a.groupWeights) : after x = before x := by
  have ht : a.groupWeights ≤ a.teamTotals := Nat.le_add_right ..
  have ho : a.teamTotals ≤ a.ownerBase := Nat.le_add_right ..
  apply run.other
  · intro k _; rw [weights]; omega
  · intro k; rw [totals]; omega
  · intro k _; rw [owners]; omega

private theorem primary_image (a : Layout) (saved : ℕ) (orig : ℕ → ℕ) {x : ℕ}
    (hx : x < a.header.header) : powerHeaderImage a saved orig x = orig x := by
  have ex := arenaExtents a
  have hp : a.header.header ≤ a.header.packetBase := by unfold Inputs.packetBase; omega
  have bank : a.header.packetBase ≤ a.packetEnd := ex.1
  have power : a.packetEnd+8+a.h ≤ a.powerBase := ex.2.1
  unfold powerHeaderImage
  rw [headerImage_outside _ _ _ _ _ _ (.inl hx)]
  simp [CubePowers.image,show ¬ a.powerBase ≤ x by omega]

/-- The exact native boot postcondition and the subsequent minimum and group
schedule returns supply every word needed by the team scanner. Rows and coordinate
are the actual raw broadcast readings, even before identifying a passing tuple. -/
theorem Layout.scannerWords_of_schedule {w : ℕ} (a : Layout) (pub : Arg → Word w)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    {bits : List Bool} {orig : Memory w}
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits orig)
    (decl : Broadcast a.n a.header.d a.header.cap)
    {bootRegs : Bank w} {bootMem : Memory w}
    (decoded : DecodedRows a (readings pub) f.dst decl (readings orig) (.ofWords bootRegs bootMem))
    {mac : TeamOpcode.Macros w 8} {es minRegs minMem}
    (minimum : Runs pub mac CubeLengths.minimum bootRegs bootMem es minRegs minMem)
    (wl : GroupWeights.Layout) (tl : TeamNative.Layout) {final : ℕ → ℕ}
    (scheduled : GroupWeights.ScheduleResult wl tl (readings minMem) final)
    (groups : wl.groups = a.header.d) (weights : wl.weights = a.groupWeights)
    (totals : tl.totals = a.teamTotals) (owners : tl.owners = a.ownerBase)
    (axes : a.header.a = a.n+1) (primary : (pub 0).val+112 ≤ a.header.header)
    (positive : 0 < a.header.d) (stopFit : a.stop < 2^w) (labelsFit : a.alphabet < 2^w) :
    a.ScannerWords (readings pub 0) f.team (readCode (a.n+1) decl.1)
      (fun g => (TeamNative.owner tl.r (wl.weight (readings minMem)) g.val).val) (readings pub) final
      (fun p j => readCode (a.header.cap+1) (decl.2 p j)) := by
  have same : minMem = bootMem := minimum.memory_eq_of_storeFree (by decide)
  subst minMem
  obtain ⟨image,loaded,actual,claimed,axis,rows,_⟩ := decoded
  change readings bootMem = powerHeaderImage a f.dst (readings orig) at image
  have keep (x : ℕ) (hx : x < a.groupWeights) : final x = readings bootMem x :=
    a.schedule_before scheduled weights totals owners hx
  have dec := a.declaration_before_schedule axes
  have denseEnd : a.header.header+13+a.header.entries+a.header.d*a.header.d*(a.n+1) ≤ a.groupWeights :=
    dec.trans (min_le_left ..)
  have primaryKeep (k : ℕ) (hk : k < 112) : final ((pub 0).val+k) = readings bootMem ((pub 0).val+k) :=
    keep _ (by omega)
  have fieldKeep (k : ℕ) (hk : k < 13) : final (a.header.header+k) = readings bootMem (a.header.header+k) :=
    keep _ (by omega)
  have prim (k : ℕ) (hk : k < 112) : final ((pub 0).val+k) = readings orig ((pub 0).val+k) := by
    rw [primaryKeep k hk,image]
    exact primary_image _ _ _ (by omega)
  obtain ⟨_,single,vertex,publicLe,cell,stop⟩ := a.separated
  have vpub : a.vertexBase ≤ a.publicBase := Nat.le_add_right ..
  have views : a.pairBase ≤ a.stop := (Nat.le_add_right ..).trans (cell ▸ stop)
  have own : a.ownerBase ≤ a.pairBase := (Nat.le_add_right ..).trans a.source_order.2.2
  have strideBound : a.pairStride ≤ a.stop := by
    have lo := Nat.le_mul_of_pos_right a.pairStride (pow_pos positive 2)
    exact lo.trans ((Nat.le_add_left ..).trans a.orderedViews_before_tables)
  have pinned (k v : ℕ) (hk : k < 112) (operand : a.operand k = some v) (fits : v < 2^w) :
      final ((pub 0).val+k) = v := (prim k hk).trans
    (pins.arenaOperand a old fresh profile gates outputs width off ell operand fits)
  have setup : (rowLayout a.header a.b a.h a.powerBase).Loaded a.n (readings pub) final :=
    ⟨(primaryKeep 59 (by decide)).trans loaded.d,(primaryKeep 60 (by decide)).trans loaded.axes,
      (primaryKeep 61 (by decide)).trans loaded.bc,(primaryKeep 62 (by decide)).trans loaded.power,
      (primaryKeep 63 (by decide)).trans loaded.header,(fieldKeep 7 (by decide)).trans loaded.blocks,
      (fieldKeep 8 (by decide)).trans loaded.bank,fun j hj => (keep (a.powerBase+j) (by
        change a.powerBase+j < a.powerBase+(a.n+1); omega)).trans (loaded.powers j hj)⟩
  have static : readings bootMem (a.header.header+6) = a.rowSelectorBits := by
    rw [image,powerHeaderImage,headerImage_field _ _ _ _ _ _ (by decide) (by decide)]
    rfl
  refine ⟨rfl,setup,(fieldKeep 0 (by decide)).trans actual,(fieldKeep 1 (by decide)).trans claimed,?_,
    (prim 0 (by decide)).trans pins.team,pinned 56 _ (by decide) rfl labelsFit,
    pinned 77 _ (by decide) rfl (own.trans_lt (views.trans_lt stopFit)),
    pinned 78 _ (by decide) rfl ((vpub.trans publicLe).trans_lt (views.trans_lt stopFit)),
    pinned 85 _ (by decide) rfl (views.trans_lt stopFit),pinned 86 _ (by decide) rfl (strideBound.trans_lt stopFit),
    pinned 88 _ (by decide) rfl ((single.trans (vpub.trans publicLe)).trans_lt (views.trans_lt stopFit)),
    (fieldKeep 5 (by decide)).trans axis,(fieldKeep 6 (by decide)).trans static,?_⟩
  · intro x y j
    let k := (CubeLengths.entryOrder a.header.d (a.n+1) ((x,y),j)).val
    have hk : k < a.header.d*a.header.d*(a.n+1) := (CubeLengths.entryOrder _ _ ((x,y),j)).isLt
    exact (keep (a.header.header+13+a.header.entries+k) (by omega)).trans (rows x y j)
  · intro g
    rw [← owners]
    exact scheduled.owners g.val (g.isLt.trans_le groups.ge)

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0091 (read_write)

private theorem canonicalRead {n d blocks b h K s cap : ℕ}
    (select : Packet n d blocks → Selector n K h) (decl : Broadcast n d cap)
    (size : cap = declarationCap n d blocks b h s)
    (spelling : (size ▸ decl : Broadcast n d (declarationCap n d blocks b h s)) = broadcast b s select) :
    readCode (n+1) decl.1 = (chosen b s select).val ∧
    (fun p j => readCode (cap+1) (decl.2 p j)) = subtotals itemRow (crossCount b s select) (chosen b s select) := by
  subst cap
  change decl = broadcast b s select at spelling
  subst decl
  simp only [broadcast,read_write,and_self]

/-- On the canonical passing broadcast, the words available at the end of scheduling
give the physical chosen coordinate and the complete array of true subtotals. -/
theorem Layout.ScannerWords.of_canonicalBroadcast (a : Layout) {frame team : ℕ}
    {owner : Fin a.header.d → ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (select : Packet a.n a.header.d a.header.blocks → Selector a.n a.K a.h)
    (decl : Broadcast a.n a.header.d a.header.cap)
    (size : a.header.cap = declarationCap a.n a.header.d a.header.blocks a.b a.h a.s)
    (spelling : (size ▸ decl : Broadcast a.n a.header.d
      (declarationCap a.n a.header.d a.header.blocks a.b a.h a.s)) = broadcast a.b a.s select)
    (words : a.ScannerWords frame team (readCode (a.n+1) decl.1) owner pub mem
      (fun p j => readCode (a.header.cap+1) (decl.2 p j))) :
    a.ScannerWords frame team (Physical.chosen a.b a.s select).val owner pub mem
      (subtotals itemRow (crossCount a.b a.s select) (Physical.chosen a.b a.s select)) := by
  obtain ⟨axis,rows⟩ := canonicalRead select decl size spelling
  rwa [axis,rows] at words

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end
