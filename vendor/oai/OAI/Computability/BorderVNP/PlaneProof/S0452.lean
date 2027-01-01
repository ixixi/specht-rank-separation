module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0439
public import OAI.Computability.BorderVNP.PlaneProof.S0445
public import OAI.Computability.BorderVNP.PlaneProof.S0427B
public import OAI.Computability.BorderVNP.PlaneProof.S0369
public import OAI.Computability.BorderVNP.PlaneProof.S0445B
public import OAI.Computability.BorderVNP.PlaneProof.S0290
public import OAI.Computability.BorderVNP.PlaneProof.S0434
public import OAI.Computability.BorderVNP.PlaneProof.S0439B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCubeStartupWorkspace

/-! # The selected cube's public workspace before routing the actual descriptors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA.CubeArena
open TeamContraction.ProcessorSlots _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {a extra E dlog Q A B j : ℕ}

/-- The complete common prefix alone fits a rounded physical link before any
route table or private payload is formed. -/
theorem JointSchedule.eventually_startup_header {s : EpochScales S a extra}
    (b : JointSchedule.{u} s E dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      ∀ len : ℕ, (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) → len ≤ r*b.physical.link n := by
  have pos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have fit := Routing.eventually_fit_block (α := s.α) (ξ := (s.τ:ℝ)/5) (by positivity)
    (by linarith only [s.tau_small,s.alpha_small])
  filter_upwards [b.eventually_lengths 0,fit,eventually_ge_atTop 1] with n lengths small hn
  intro r len header
  let R := b.physical.teamsPred n+1
  have hR : 2 < R := lengths.teams.1
  let zero : Fin R → Fin R → ℕ := fun _ _ => 0
  let team : Fin R := ⟨0,by omega⟩
  have bound := small r R len hR (stretch_one ..) lengths.teams.2 header zero
    (fun u => by simp [Routing.demand,zero]) team team
  have eq : b.physical.link n = TeamScales.link ((s.τ:ℝ)/5) R n := by
    dsimp only [R]
    rw [(b.sizes hn).1]
    rfl
  rw [eq]
  omega

set_option maxRecDepth 4000 in
/-- The startup arena, true seven-word demand reservation, compiled geometry
scratch, and selected cube arena fit at one threshold. Only the physical slot
and geometry-packet inputs enter the estimate. The budget precedes every
actual geometry output or data placement. -/
theorem JointSchedule.eventually_cube_startup_workspace {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let ξ := (s.τ:ℝ)/5
      let X := R*exterior ξ r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      ∀ (dir : Directory.Layout) (len copied slots profile gates outputs width : ℕ),
        (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) → copied ≤ r → 0 < slots → r*literal s.α n ≤ slots →
        slots ≤ r*n → dir.teams = R → dir.processors = r → dir.entries = (epochCopies S)^T*V →
        dir.fields ≤ 2 → dir.block = blockWidth slots V → dir.literal = literal s.α n → 1 ≤ width →
        GeometryAdviceRate.packetWords gates profile outputs width*w ≤ r*TeamScales.width n (95/100:ℝ) →
        let initial : StartupArena := ⟨R,r,literal s.α n,b.physical.link n,len,copied⟩
        let base := GeometryAdvice.Allocation.stop (initial.next+7*dir.candidates) profile gates outputs width w
        let sizes := selectedSizes base symbols X cells cables dir.candidates R r n profile
        let arena := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        initial.frame+112 ≤ initial.next ∧ base ≤ 2*r*n ∧ 0 < arena.header.d ∧ 0 < arena.header.blocks ∧
          1000000 < 2^w ∧ 1000000*X < 2^w ∧ arena.stop < 2^w ∧
          ∀ pp lp, (dir.directory pp lp).length+symbols.choose 2 ≤ arena.maxRows := by
  have ha : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have ht : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have space := eventually_cover_workspace_fields (Epoch.Cube D) ha s.alpha_small ht s.tau_small
    (epochCopies_pos S) s.copy_rate
  filter_upwards [b.eventually_startup_header,b.eventually_selected_cube_workspace cube,space,
    b.eventually_word_capacity 1 1,eventually_ge_atTop 1] with n headerRoom cubeRoom cover word hn
  intro r R w ξ X symbols start V T cells cables dir len copied slots profile gates outputs width lenFit
    copiedFit slotsPos slotsLo slotsHi nt nr ne nf nb nl widthPos charged initial base sizes arena
  have hr := stretch_one b.ρ n
  have count := (b.sizes hn).1
  change R = TeamScales.teams s.α s.τ (epochCopies S) n at count
  have hl : b.physical.link n = TeamScales.link ξ R n := by rw [count]; rfl
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have blockExp : 0 ≤ 1-ξ/3 := by dsimp only [ξ]; linarith only [s.tau_small,s.alpha_small]
  have blockPos : 1 ≤ block ξ n := Nat.le_floor (by simpa using Real.one_le_rpow one blockExp)
  have positiveW : 1 ≤ w := by
    have wide := word.2.2.1
    change 1*(r*n+1)^1 < 2^w at wide
    by_contra! bad
    rw [show w = 0 by omega,pow_zero,pow_one,one_mul] at wide
    omega
  let actual : StartupArena := ⟨TeamScales.teams s.α s.τ (epochCopies S) n,r,literal s.α n,
    TeamScales.link ξ (TeamScales.teams s.α s.τ (epochCopies S) n) n,len,copied⟩
  have identical : initial = actual := by dsimp only [initial,actual]; rw [hl,count]
  have enough : len ≤ r*actual.link := by simpa only [actual,← count,← hl] using headerRoom len lenFit
  have support := cover r len copied w slots profile gates outputs width dir hr slotsPos slotsLo slotsHi
    (nt.trans count) nr ne nf nb nl enough (copiedFit.trans (Nat.le_mul_of_pos_right _ blockPos)) word.1
    widthPos positiveW charged
  change actual.frame+112 ≤ actual.next ∧ GeometryAdvice.Allocation.stop (actual.next+7*dir.candidates)
    profile gates outputs width w ≤ 2*r*n ∧ _ at support
  rw [← identical] at support
  exact ⟨support.1,support.2.1,cubeRoom dir initial.next profile gates outputs width support.2.1⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedSelectedRoom

/-! # A single physical word for all selected signed-stage memory addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Tally Filter

/-- Common scalar bounds for the true report dimensions, sparse encodings
and final residue circuit, independent of the observed operand counts. -/
structure Layout.ScalarRoom (l : Layout) (W u v gates S : ℕ) : Prop where
  /-- All report maxima, including full source slots and checked owned vertices. -/
  reports : l.p.report.Le S
  /-- Curve parameter count. -/
  parameters : l.p.parameters ≤ S
  /-- Private argument scratch stride, also bounding the sparse exterior encoding. -/
  scratch : l.p.scratchStride ≤ S
  /-- Maximum private burst window. -/
  burst : l.p.burstStride ≤ S
  /-- Machine word width. -/
  word : W ≤ S
  /-- Number of input pins in the selected residue circuit. -/
  query : u ≤ S
  /-- Number of free residue choices. -/
  choices : v ≤ S
  /-- Number of actual supplied Boolean gates. -/
  gates : gates ≤ S

/-- Every native stage through the final actual residue reader has its entire
address space below the physical word bound. The same cutoff works for all
batch sizes and length-only public layouts at the selected geometric and
curve-size ceilings. -/
theorem eventually_signed_word (n b h K s C D E : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let S := C*(r*t+1)^D
      ∀ (p : CubeArena.Sizes) (l : Layout) (W u v gates : ℕ), p.Le S →
        l.cube = p.selected n b h K s → l.ScalarRoom W u v gates S →
        l.endAddress W u v gates < 2^((TeamScales.logWidth r t)^(E+2)) := by
  obtain ⟨e,he⟩ := CubeArena.uniform_exponent n b h K s
  let table := 2+(CubeConstants.recipes n b h K s).length+2^(argumentWidth n b h K s)
  let A := (C+2)^e+table+192*(C+1)^3
  let F := max (D*e) (D*3)
  filter_upwards [Diagonal.eventually_polynomial_words A F E] with t room
  intro r hr S p l W u v gates sizes geometry fit
  let z := r*t+1
  let P := z^D
  have zp : 0 < z := by dsimp [z]; omega
  have hp : 1 ≤ P := Nat.one_le_pow _ _ zp
  have xs : S+2 ≤ (C+2)*P := by change C*P+2 ≤ _; rw [Nat.add_mul]; omega
  have ys : S+1 ≤ (C+1)*P := by change C*P+1 ≤ _; rw [Nat.add_mul]; omega
  have cubed : l.cube.stop ≤ (C+2)^e*z^F := by
    rw [geometry]
    have q := (he S p sizes).trans (Nat.pow_le_pow_left xs e)
    rw [mul_pow] at q
    exact q.trans (Nat.mul_le_mul_left _ (show P^e≤z^F by
      dsimp only [P,F]; rw [← pow_mul]; exact Nat.pow_le_pow_right zp (le_max_left _ _)))
  have cost : 192*(S+1)^3 ≤ (192*(C+1)^3)*z^F := by
    have q := Nat.pow_le_pow_left ys 3
    rw [mul_pow] at q
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (q.trans (Nat.mul_le_mul_left _ (show P^3≤z^F by
      dsimp only [P,F]; rw [← pow_mul]; exact Nat.pow_le_pow_right zp (le_max_right _ _))))
  have shapes : l.cube.n=n ∧ l.cube.b=b ∧ l.cube.h=h ∧ l.cube.K=K ∧ l.cube.s=s := by
    rw [geometry]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  have size : CubeConstants.arenaEnd l.cube.stop l.id = l.cube.stop+table := by
    simp only [CubeConstants.arenaEnd,CubeConstants.idBase,CubeConstants.ids,List.length_ofFn,
      shapes.1,shapes.2.1,shapes.2.2.1,shapes.2.2.2.1,shapes.2.2.2.2,table,Nat.add_assoc]
  have counts : l.cube.cells ≤ S ∧ l.cube.teams ≤ S ∧ l.cube.cables ≤ S ∧ l.cube.maxRows ≤ S := by
    rw [geometry]; exact ⟨sizes.2.2.2.1,sizes.2.2.2.2.2.2.1,sizes.2.2.2.2.1,sizes.2.2.2.2.2.1⟩
  have actual := l.end_le W u v gates S fit.reports counts.1 counts.2.1 counts.2.2.1 counts.2.2.2
    fit.parameters fit.scratch fit.burst fit.word fit.query fit.choices fit.gates
  rw [size] at actual
  have constant : table ≤ table*z^F := Nat.le_mul_of_pos_right _ (Nat.pow_pos zp)
  apply (actual.trans _).trans_lt (room r hr)
  change _ ≤ A*z^F
  dsimp only [A]
  rw [Nat.add_mul,Nat.add_mul]
  omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteProfileDataFrame

/-! # Actual scalar operands at private placement and demand publication

The pin layout, raw-delivery base and scheduler-record pointer arrive through
the ordinary public bank. The cell directory arrives through the selected
extended packet. Private placement writes above the complete boot frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing Packing.RoutingOutputs DiagonalResidueRAM GeometryAdvice CubeHeaderInstall

variable {w d : ℕ}

/-- The demand writer uses public argument nine while the routing table occupies
other arguments. The same public bank can therefore be used for both pinned-frame
theorems, in either allocation order. -/
theorem routeBank_withDemandBase (task : SignedTaskArena.Layout) (frame base : ℕ) (other : Arg → Word w) :
    task.routeBank frame (withDemandBase other base) = withDemandBase (task.routeBank frame other) base := by
  funext j
  by_cases same : j = 9
  · subst j
    change withDemandBase other base 9 = withDemandBase (task.routeBank frame other) base 9
    simp [withDemandBase]
  · simp [SignedTaskArena.Layout.routeBank,withDemandBase,Function.update_of_ne same]

/-- Slot 72 is the host-directory pointer in the genuine joint geometry and cube
extension. Both overlay stages leave its cube-arena operand in place. -/
theorem joint_hostWord (ar : CubeArena.Layout) (old : Fin 81 → Word w)
    (fresh profile gates outputs width off ell : ℕ) (fit : ar.hostDirectory < 2^w) :
    (jointFields (ar.extension old) fresh profile gates outputs width off ell ar.header.d ar.n
      ar.header.blocks ar.b ar.h ar.s (41 : Fin 81)).val = ar.hostDirectory := by
  unfold jointFields
  rw [Allocation.fields_other _ _ _ _ _ _ _ _ 41 (by decide),
    pinFields_other _ _ _ _ _ _ _ _ 41 (by decide)]
  change (TeamTapeInputEmit.word w ar.hostDirectory).val = ar.hostDirectory
  exact Nat.mod_eq_of_lt fit

/-- The signed tally allocator also forwards this cube operand in its reference
extension. Both stored unsigned words represent the same physical address. -/
theorem signed_hostWord (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (raw team subtotalWidth : ℕ) (fit : task.cube.hostDirectory < 2^w) :
    (task.extension raw team subtotalWidth old (41 : Fin 81)).val = task.cube.hostDirectory := by
  change (TeamTapeInputEmit.word w ((TeamTapeInputEmit.word w task.cube.hostDirectory).val)).val = _
  exact (Nat.mod_eq_of_lt (Fin.isLt _)).trans (Nat.mod_eq_of_lt fit)

/-- The pack-history routing, private-directory and geometry overlays preserve the
underlying host word in the literal selected by the signed startup. -/
theorem routed_hostWord (old : Fin 81 → Word w) (D : Directory.Layout)
    (origin edges cells live fresh reserve gates outputs width off ell : ℕ) :
    Allocation.fields (controlsExtension (directoryFields old D) origin edges cells D.entries live)
      fresh reserve gates outputs width off ell (41 : Fin 81) = old 41 := by
  rw [Allocation.fields_other _ _ _ _ _ _ _ _ 41 (by decide),
    controlsExtension_other _ _ _ _ _ _ 41 (by decide),extension_other _ _ _ _ _ 41 (by decide)]
  rfl

/-- The four data compiler inputs at the returned private-slot memory. The selected
substitution and broadcast have already run. Their writes cannot change the ordinary
pin fields or the three physical directory pointers. -/
theorem slotted_dataFrame (task : SignedTaskArena.Layout) (start : StartupArena)
    (team : Fin start.teams) (slot : ℕ) (packet : ReferencePacket w d) (other : Arg → Word w)
    (origin edges cells entries desc gap : ℕ) {f : BroadcastFrame} {A : AdviceLayout} {bits : List Bool}
    {z : Bank w} {saved profile slotted : Memory w} (guess : ℕ → Bool)
    (room : start.next ≤ origin) (nextFit : start.next < 2^w) (outFit : task.cube.records < 2^w)
    (host : (packet.extension (41 : Fin 81)).val = task.cube.hostDirectory) :
    let B := start.operands team slot packet
    let args := core (withDemandBase (task.routeBank start.frame other) start.next) origin edges cells
    let pub := B.bank args
    B.Fits w → ∀ {F : Pins.ProcessorFields B.layout},
      JointHeader.BootHeaderState F f A packet pub bits z saved →
      (∀ j < start.next, profile j = Pins.preparedMemory B.layout guess saved B.layout.count j) →
      (privateLayout start.frame origin edges cells entries desc gap).Image (readings profile) entries (readings slotted) →
      Pins.Frame B.layout (readings pub) (readings slotted) ∧
      readings slotted (start.frame+8) = start.next ∧ readings slotted (start.frame+12) = task.cube.records ∧
      readings slotted (start.frame+72) = task.cube.hostDirectory := by
  intro B args pub fit F boot resident place
  have base : (pub 0).val = start.frame := B.frameBase_word args fit
  obtain ⟨ordinary,extended⟩ := resident_frames start team slot packet guess base boot resident
  have low := (routeInput_room start team slot packet F).2.1
  have kept (k : ℕ) (hk : k < 112) : slotted (start.frame+k) = profile (start.frame+k) :=
    Fin.ext (private_before_ends place _ (by dsimp [bases]; omega))
  have written (i : Fin 31) : slotted ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1)) := by
    have h := kept i.val (by have := i.isLt; omega)
    rw [← base] at h
    exact h.trans (ordinary i)
  have frameEq (i : ℕ) (hi : i < 31) :
      frameField (readings pub) (readings slotted) i = frameField (readings pub) (readings saved) i :=
    congrArg Fin.val ((written ⟨i,hi⟩).trans (boot.core ⟨i,hi⟩).symm)
  have field8 := written 8
  have field12 := written 12
  have field72 := extended (41 : Fin 81)
  rw [base] at field8 field12 field72
  refine ⟨(boot.frame.congr frameEq).pins,?_,?_,?_⟩
  · refine (congrArg Fin.val field8).trans ?_
    change (B.bank args 9).val = start.next
    rw [B.bank_passthrough args 9 (by decide) (by decide)]
    change (withDemandBase _ start.next 9).val = start.next
    rw [withDemandBase,Function.update_self,word_val _ _ nextFit]
  · refine (congrArg Fin.val field12).trans ?_
    change (B.bank args 13).val = task.cube.records
    rw [B.bank_passthrough args 13 (by decide) (by decide)]
    change (withDemandBase (task.routeBank start.frame other) start.next 13).val = _
    rw [withDemandBase,Function.update_of_ne (by decide : (13 : Arg) ≠ 9)]
    exact Nat.mod_eq_of_lt outFit
  · have h : profile (start.frame+72) = packet.extension 41 := by simpa only [Nat.add_assoc,show 31+(41 : Fin 81).val = 72 by decide] using field72
    exact (congrArg Fin.val ((kept 72 (by decide)).trans h)).trans host

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyAllocatedCellSource

/-! # Reading the native sparse input stream from its actual physical allocations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyRAM DiagonalTallyMaterialize DiagonalTallyAllocation

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

/-- The first address following the genuine compact cell descriptor stream. -/
def cellEnd {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) := q.descriptors+5*(cellOperands cs q).length

theorem cellEnd_fold {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    (cs.foldl (fun a c => c.after a) q).descriptors=cellEnd cs q := by
  induction cs generalizing q with
  | nil => simp [cellEnd,cellOperands]
  | cons c cs ih =>
    simp [cellEnd,cellOperands,List.foldl_cons,ih,c.after_descriptors,Nat.mul_add,Nat.add_assoc]

/-- The literal and the finite cube tables between the host receiving banks and the
pre-task scratch are untouched by every actual report store. -/
theorem ReportAllocation.fixedWord (h : ReportAllocation pre post banks l cs q)
    (z : ℕ) (lower : banks.bankStart+banks.cells*banks.stride ≤ z) (to_ : z<pre.start) :
    ∀ s∈prepareWrites cs q,z<s.address ∨ s.address+s.data.length ≤ z := by
  intro s hs
  rw [prepareWrites,List.mem_append] at hs
  rcases hs with hw|last
  · rcases cellWrites_range cs q s hw with stream|⟨c,hc,cell⟩
    · have pp : pre.start ≤ pre.limit := by rw [pre.footprint]; omega
      have rr : post.packed ≤ post.refs := by unfold AfterTasks.refs; omega
      have dd : post.refs ≤ post.descriptors := by unfold AfterTasks.descriptors; omega
      have ss : post.start ≤ post.packed := by
        simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
      have e := h.preBefore
      simp only [cursorRange,ReportWrite.within,h.initial] at stream
      omega
    · obtain ⟨base,room⟩ := h.receiving c hc
      have num : c.number<banks.cells := h.bankNumber c hc
      have bound := Nat.mul_le_mul_right banks.stride num
      rw [Nat.succ_mul] at bound
      have s₁ : pre.start ≤ pre.supplement := Nat.le_add_right ..
      have s₂ : pre.supplement ≤ pre.counters := Nat.le_add_right ..
      simp only [cellRange,ReportWrite.within,base,CellBanks.Layout.bank,h.widths,BeforeTasks.tailWidths,
        h.supplement,h.counters] at cell
      omega
  · obtain rfl := List.mem_singleton.mp last
    right
    have earlier := h.frameBefore
    simp
    omega

/-- Any actual cell operand word is past the frame, outside the typed-task windows and
cube-ID outputs, and strictly below the first word of the subsequently appended cube suffix. -/
theorem ReportAllocation.read_extent (h : ReportAllocation pre post banks l cs q)
    (zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr) (zeroHi : l.zeroAddr<pre.start)
    {a : ℕ} (read : operandReads q.descriptors (cellOperands cs q) a) :
    banks.bankStart ≤ a ∧ (a<pre.merged ∨ post.packed ≤ a) ∧ a<cellEnd cs q := by
  have p₁ : pre.start ≤ pre.merged := by
    simp only [BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]; omega
  have p₂ : pre.merged ≤ pre.limit := by
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four]; omega
  have p₃ : post.start ≤ post.descriptors := by
    simp only [AfterTasks.descriptors,AfterTasks.refs,AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,
      AfterTasks.lookupRows]; omega
  have p₄ : post.descriptors ≤ cellEnd cs q := by simp [cellEnd,h.initial]
  have between := h.preBefore
  rcases cell_reads_covered cs q a read with ⟨s,hs,lo,hi⟩|rfl
  · have before := h.aboveBankStart s hs
    have middle := h.outsideMiddle s hs
    have end_ := h.write_zone s hs
    rw [cellEnd_fold] at end_
    omega
  · omega

/-- Immediately after real report preparation, the entire consecutive input is valid up
to its own first unused descriptor address. Only the actual immutable field and place
bounds enter the calculation of shifted increments. -/
theorem ReportAllocation.supplied (h : ReportAllocation pre post banks l cs q)
    {w : ℕ} (m mt : Memory w)
    (image : readings mt=Function.update (cellImages cs q (readings m)) (l.frame+35) (cellOperands cs q).length)
    (zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr) (zeroHi : l.zeroAddr<pre.start)
    (zero : (m l.zeroAddr).val=0) (wpos : 0<w) (dim : l.parameters+l.gadgets ≤ 2^w) (width : l.countWidth ≤ w)
    (source : ∀ c∈cs,∀ b∈c.bundles,∀ p∈b.positions,p.parameter<2^w ∧ p.place<w) :
    DiagonalTallyMaterialize.supplied mt (cellEnd cs q) q.descriptors (cellOperands cs q) := by
  obtain ⟨_,refs,_⟩ := h.ends
  have desc : post.descriptors ≤ cellEnd cs q := by simp [cellEnd,h.initial]
  have before := before_of_read_extent cs q (cellEnd cs q) (fun _ r => (h.read_extent zeroLo zeroHi r).2.2)
    (refs.le.trans desc)
  exact supplied_after_prepare cs q m mt _ image h.prepareWrites_pairwise zero (h.fixedWord l.zeroAddr zeroLo zeroHi)
    le_rfl (fun o mem => ⟨before o mem,cell_fits cs q w wpos dim width source o mem⟩)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end
