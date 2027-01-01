module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0440
public import OAI.Computability.BorderVNP.PlaneProof.S0425
public import OAI.Computability.BorderVNP.PlaneProof.S0437
public import OAI.Computability.BorderVNP.PlaneProof.S0394
public import OAI.Computability.BorderVNP.PlaneProof.S0374
public import OAI.Computability.BorderVNP.PlaneProof.S0126
public import OAI.Computability.BorderVNP.PlaneProof.S0438
public import OAI.Computability.BorderVNP.PlaneProof.S0209
public import OAI.Computability.BorderVNP.PlaneProof.S0334
public import OAI.Computability.BorderVNP.PlaneProof.S0439
public import OAI.Computability.BorderVNP.PlaneProof.S0259
public import OAI.Computability.BorderVNP.PlaneProof.S0279

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeTeamRawArenaInputs

/-! # Arena inputs for native row scans before the payload is validated -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources BorderVNP.Cube.TeamRows
open BorderVNP.Cube.Scatter CubeHeaderInstall

/-- A layout-only assignment used to address the native arrays and the single scalar
orientation of a diagonal. No selector or crossing bit is read back from this value. -/
def Layout.addressData (a : Layout) (axis : Fin (a.n+1)) (copies : 1 ≤ a.K) :
    Data a.n a.header.d a.header.blocks a.b a.h a.K a.s :=
  ⟨axis,a.header.packetBase,a.singleBank,fun _ => (⟨0,copies⟩,fun _ => (0,0)),
    fun _ _ _ => false,fun _ _ _ => false,fun _ _ => false⟩

/-- Operands supplied by the actual header, owner vector and physical address allocation,
before any selector or row declaration has been validated. -/
structure Layout.RawInputs (a : Layout) {w : ℕ} (frame team : ℕ)
    (decl : LengthDeclaration a.n a.header.d) (copies : 1 ≤ a.K)
    (owner : Fin a.header.d → ℕ) (pub : Arg → Word w) (m : Memory w) : Prop where
  seed : Seed (a.addressData decl.1 copies) (a.scanner frame team decl.1.val a.rowSelectorBits) a.powerBase pub m
  allocation : Allocation (a.addressData decl.1 copies) (a.scanner frame team decl.1.val a.rowSelectorBits)
    a.powerBase a.vertexBase a.publicBase w
  fits : (a.scanner frame team decl.1.val a.rowSelectorBits).Fits w
  fields : (a.scanner frame team decl.1.val a.rowSelectorBits).Fields (readings m)
  directory : readings m (frame+78) = a.vertexBase
  owners : ∀ g : Fin a.header.d, readings m (a.ownerBase+g.val) = owner g
  capacity : a.vertexBase+3*vertexPrefix (a.scanner frame team decl.1.val a.rowSelectorBits) (wordOwner owner)
    a.n a.header.blocks (a.header.d*a.header.d) ≤ a.publicBase
  image : CheckImage (LocalRow.rowLayout a.header a.b a.h a.powerBase)
    (source (a.scanner frame team decl.1.val a.rowSelectorBits) a.powerBase a.n) a.n
    (a.header.header+13) (a.header.header+13+a.header.entries) decl.2 m
  checker : LocalRow.Space (LocalRow.rowLayout a.header a.b a.h a.powerBase) w a.n a.b a.h a.K a.s
    (readings pub 0) (a.header.header+13) (a.header.header+13+a.header.entries)
  labelsFit : a.header.d^(a.n+1) ≤ 2^w
  packetFit : packetTrials a.n a.header.d a.header.blocks*(a.h*a.s) < 2^w
  capFit : declarationCap a.n a.header.d a.header.blocks a.b a.h a.s < 2^w
  afterScratch : LocalRow.head (LocalRow.rowLayout a.header a.b a.h a.powerBase) a.n a.b a.h a.K a.s+8+a.h ≤ a.singleBank
  checkSafe : ∀ x ∈ source (a.scanner frame team decl.1.val a.rowSelectorBits) a.powerBase a.n,
    LocalRow.Protected a.n a.h (a.header.header+13)
      (LocalRow.head (LocalRow.rowLayout a.header a.b a.h a.powerBase) a.n a.b a.h a.K a.s) x

/-- True readbacks of the initial machine image and one ordered arena give all raw scan operands. -/
theorem Layout.rawInputs_of_words (a : Layout) {w : ℕ} (frame team : ℕ)
    (decl : LengthDeclaration a.n a.header.d) (copies : 1 ≤ a.K)
    (owner : Fin a.header.d → ℕ) (pub : Arg → Word w) (m : Memory w)
    (axes : a.header.a = a.n+1) (alphabet : 0 < a.header.d)
    (payload : 0 < a.header.blocks*(a.h*a.b)) (positive : 0 < bankWidth a.n a.b a.h a.K a.s)
    (primary : frame+112 ≤ a.header.header) (stopFit : a.stop < 2^w)
    (fixedFit : LocalRow.templateLimit a.n a.b a.h a.K a.s < 2^w)
    (capFit : declarationCap a.n a.header.d a.header.blocks a.b a.h a.s < 2^w)
    (words : a.ScannerWords frame team decl.1.val owner (readings pub) (readings m) decl.2) :
    a.RawInputs frame team decl copies owner pub m := by
  let A := a.addressData decl.1 copies
  let l := a.scanner frame team decl.1.val a.rowSelectorBits
  let row := TeamRowSources.rowLayout A l a.powerBase
  have eqLayout : row = LocalRow.rowLayout a.header a.b a.h a.powerBase := rfl
  have hblocks : 0 < a.header.blocks := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at payload
  have sp := LocalRow.space_of_arena a w frame axes alphabet hblocks (by omega) stopFit fixedFit positive
  have hdr : LocalRow.head row a.n a.b a.h a.K a.s = a.packetEnd := by
    rw [eqLayout,LocalRow.head_eq]
    rfl
  have sc := sp.1
  have finiteCube : max (Fintype.card (Selector a.n a.K a.h)) (2^(a.n+1)) < 2^w := by
    have edges : Fintype.card (Edge (a.n+1)) < 2^w := sc.edges
    simp [Edge,Vertex] at edges
    have lv : 2^(a.n+1) ≤ 2^(a.n+1)*(a.n+1) := Nat.le_mul_of_pos_right _ (by omega)
    exact max_lt sc.count (lv.trans_lt edges)
  have seed : Seed A l a.powerBase pub m :=
    ⟨words.frameBase,rfl,rfl,a.rowSelectorBits_eq,(by change row.Loaded a.n _ _; rw [eqLayout]; exact words.setup),words.labelCount,words.singleBase⟩
  have ff : l.Fields (readings m) := by
    have fr := words.frameBase
    have sd := words.setup.d
    have sh := words.setup.header
    change readings m (readings pub 0+59) = a.header.d at sd
    change readings m (readings pub 0+63) = a.header.header at sh
    rw [fr] at sd sh
    exact ⟨words.teamID,sd,sh,words.ownersBase,words.views,words.spacing,words.chosen,words.selectorCount⟩
  refine ⟨seed,a.scanner_allocation frame team decl.1.val a.rowSelectorBits w A rfl rfl primary axes
    alphabet payload positive stopFit finiteCube,a.scanner_fits w frame team decl.1.val primary stopFit sc.frameFit.square,
    ff,words.triples,words.owners,a.scanner_capacity frame team decl.1.val a.rowSelectorBits (wordOwner owner),
    a.checkImage frame team decl.1.val a.rowSelectorBits A m _ axes words.actual words.claimed words.table,
    ?_,sp.2.1.le,sp.2.2,capFit,?_,?_⟩
  · rw [words.frameBase]; exact sc
  · change LocalRow.head row a.n a.b a.h a.K a.s+8+a.h ≤ a.singleBank
    rw [hdr]
    rfl
  · intro x hx
    change LocalRow.Protected a.n a.h (a.header.header+13) (LocalRow.head row a.n a.b a.h a.K a.s) x
    rw [hdr]
    exact a.scanner_checker_protected frame team decl.1.val a.rowSelectorBits primary axes alphabet hx

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedReplaySetup

/-! # Instantiating the owned bytecode from its decoded common inputs

The private fiber can vary freely. The scalar layout and every shared word
read by the traversal depend only on the recovered declaration, the true
scheduler, and the two actual directed receiver buffers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows
open TeamRowSources Scatter Assignment Padding.Banks Tally

/-- Literal received lists, before splitting them into selector and crossing parts. -/
def Layout.RawViews (ar : Layout) {w : ℕ} (frame team axis : ℕ) (owner : Fin ar.header.d → ℕ)
    (raw : Symbols ar.header.d → List Bool) (m : Memory w) : Prop :=
  let l := ar.scanner frame team axis ar.rowSelectorBits
  ∀ (p : Symbols ar.header.d) (high : Bool), owner (oriented p high).1 = team →
    Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m (l.view (key (oriented p high))) (raw p)

/-- Numeric resource bounds of the concrete post-geometry arena. -/
structure Layout.ReplayRoom (ar : Layout) (w frame : ℕ) : Prop where
  axes : ar.header.a = ar.n+1
  alphabet : 0 < ar.header.d
  payload : 0 < ar.header.blocks*(ar.h*ar.b)
  positive : 0 < bankWidth ar.n ar.b ar.h ar.K ar.s
  primary : frame+112 ≤ ar.header.header
  stopFit : ar.stop < 2^w
  fixedFit : LocalRow.templateLimit ar.n ar.b ar.h ar.K ar.s < 2^w
  capFit : declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s < 2^w

variable {Team : Type*}
variable (ar : Layout)
variable (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Team)

/-- The actual shared emission of a routed assignment is the selector prefix and
the physical crossing words of its native packet and singleton data. -/
theorem shared_bankData (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) (p : Symbols ar.header.d) :
    let A := bankData q.2 ar.header.packetBase ar.singleBank
    sharedWords (Routed.trueDeclaration ar.b ar.s q.1) (Routed.physicalShared owners q) p =
      commonSelectors A.select A.axis p ++ commonCrossings ar.b A.axis p A.select A.supply (fun z => A.value z.1.val z.2) := by
  intro A
  have singles : (fun z : SingleSlot ar.n ar.header.d ar.header.blocks (ar.h*ar.b) => A.value z.1.val z.2) =
      (fun z => lookup q.2 (.inl z)) := by
    funext z
    exact SingleRowData.extendSlots_apply (fun v => lookup q.2 (.inl v)) z
  rw [singles,commonCrossings_eq_keys]
  rfl

/-- The receiver's original raw buffers, not a presumed private execution, suffice
to initialize the real roles for any assignment with that common emission. -/
theorem Layout.replaySetup {w : ℕ} (code : Team ↪ ℕ) (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners)
    (u : Team) (pub : Arg → Word w) (m : Memory w) (decl : LengthDeclaration ar.n ar.header.d)
    (raw : Symbols ar.header.d → List Bool)
    (shape : Routed.trueDeclaration ar.b ar.s q.1 = decl)
    (emits : sharedWords (Routed.trueDeclaration ar.b ar.s q.1) (Routed.physicalShared owners q) = raw)
    (room : ar.ReplayRoom w (readings pub 0))
    (words : ar.ScannerWords (readings pub 0) (code u) decl.1.val (code ∘ owners q.1) (readings pub) (readings m) decl.2)
    (received : ar.RawViews (readings pub 0) (code u) decl.1.val (code ∘ owners q.1) raw m) :
    let l := ar.scanner (readings pub 0) (code u) decl.1.val ar.rowSelectorBits
    let A := bankData q.2 ar.header.packetBase ar.singleBank
    PhysicalSetup (l := l) A (code ∘ owners q.1) ar.powerBase ar.vertexBase ar.publicBase
      (ar.header.header+13) (ar.header.header+13+ar.header.entries) decl.2 pub m := by
  subst decl
  intro l A
  apply ar.physicalSetup_of_words (readings pub 0) (code u) A (code ∘ owners q.1) pub m
    rfl rfl rfl room.axes room.alphabet room.payload room.positive room.primary room.stopFit room.fixedFit room.capFit words
  intro p high own
  let addr := l.view (key (oriented p high))
  let sel := commonSelectors A.select A.axis p
  let cut := commonCrossings ar.b A.axis p A.select A.supply (fun z => A.value z.1.val z.2)
  have read : Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m addr (sel++cut) := by
    have spell : raw p = sel++cut := (congrFun emits p).symm.trans (shared_bankData ar owners q p)
    exact spell ▸ received p high own
  change Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m addr sel ∧
    Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m (addr+sel.length) cut
  exact ⟨by simpa only [List.length_nil,Nat.add_zero] using Resident.slice [] sel cut (by simpa only [List.nil_append] using read),
    Resident.slice sel cut [] (by simpa only [List.append_nil] using read)⟩

end RoutingISA.CubeArena

namespace Cube.TeamRows

open RoutingISA

/-- Every fetched instruction of a complete owned-group stage is native, including
the positive binary choices. Thus a common extension of two finite tapes forces
identical full runs from the same entry state. -/
theorem ownedGroups_native (n b h K s : ℕ) : ∀ pc, (ownedGroups n b h K s).program.tag pc = .native := by
  apply Code.program_tag_native
  have st := (LocalRow.strictChecked n b h K s).nativeOnly_of_unsigned (LocalRow.strictChecked_unsigned ..)
  have dt := (LocalRow.diagonalChecked n b h K s).nativeOnly_of_unsigned (LocalRow.diagonalChecked_unsigned ..)
  simp only [ownedGroups,scan,body,select,strictRole,diagonalRole,OwnedStages.diagonalSide,Code.block,Code.nativeOnly,
    OwnedStages.strictSide_nativeOnly,OwnedStages.singleStage_nativeOnly,st,dt,Bool.and_self]
  rfl

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockSparse

/-! # The physical sparse exterior directory clock

The fragment producer rereads both cable endpoints and the actual compacted
delivery directory. The stable bucket scans one quadruple per occupied span
and a header for each cell. Their combined clock is bounded by the descriptor
charge at the same row counts, including vacant cable and delivery rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Diagonal.ExternalSew.Fragments

/-- The actual public fragment and bucket loop bounds. -/
def fragmentDirectoryTicks (f : FragmentRows.Layout) (m : ℕ → ℕ) :=
  256*(2*f.host.count+f.count+1)+(31+19*f.cells+38*(f.stream m).length)

/-- Each physical input row and occupied stream row fits a constant number
of the original descriptor scan's steps. -/
theorem fragmentDirectory_le (f : FragmentRows.Layout) (m : ℕ → ℕ)
    (l : LabelIndex.Layout) (before : ℕ → ℕ) (z a : ℕ) (g : GroupWeights.Layout) (t : TeamNative.Layout)
    (cables : f.host.count ≤ l.cableCount) (rows : f.count ≤ l.deliveryCount) (cells : f.cells ≤ l.cells) :
    fragmentDirectoryTicks f m ≤ 32*descriptorTicks l before z a g t := by
  have compact : (f.stream m).length ≤ 2*f.host.count+f.count := by
    simpa only [FragmentRows.Layout.stream,List.length_map,List.length_range] using
      stream_length f.host m (fun c => m (f.supplied+c)) ((List.range f.count).map (f.row m))
  unfold fragmentDirectoryTicks descriptorTicks
  change _ ≤ 32*(LabelIndex.directoryTicks l z before+
    (28+(4*l.labels^2+2)+(2+l.cableCount*23))+_+_+_+
    (CellBanks.setup.slots+l.cells*15+1)+_+(41+l.deliveryCount*43+5)+_)
  omega

/-- The two passes use the physically emitted quadruple bank. The tag of
each occupied row comes from that bank, and the second pass starts at the
exact memory produced by the first. -/
theorem fragmentDirectory_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : FragmentRows.Layout) (b : FragmentBucket.Layout) (ctl : ℕ)
    (layout : f=FragmentRows.Layout.fromFrame (readings pub 0) (readings m))
    (fit : f.Fits w (readings m)) (base : b.quads=f.quads) (rows : b.rows=(f.stream (readings m)).length)
    (cells : b.cells=f.cells) (room : b.Fits w)
    (header : b.Header (readings pub 0) ctl (f.image (readings m)))
    (frame : readings pub 0+92 < 2^w) (control : ctl+33 < 2^w) :
    BoundedRun pub mac (.seq FragmentRows.program FragmentBucket.program) s m (fragmentDirectoryTicks f (readings m))
      (fun _ => True) := by
  let tag := f.bucketTag fit b rows cells
  let fields := fun i => FragmentRows.fieldValue (f.bucketRow (readings m) b rows i)
  have first := FragmentRows.program_run pub mac s m f layout fit
  have finish (u : Bank w) (mu : Memory w) (image : readings mu=f.image (readings m)) :=
    FragmentBucket.program_runs pub mac u mu b tag fields (readings pub 0) ctl room
      (image ▸ f.bucket_input fit b base rows cells) rfl (image ▸ header) frame control
  apply (first.seq (Q:=fun _ => True) (t:=31+19*b.cells+38*b.rows)
    (fun u mu image => (finish u mu image).mono le_rfl (fun _ _ => True.intro))).mono
  · simp only [fragmentDirectoryTicks,cells,rows,le_refl]
  · exact fun _ _ => True.intro

/-- The charged event stream is the unique returned stream of both native passes. -/
theorem fragmentDirectory_return {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt}
    {f : FragmentRows.Layout} (real : BoundedRun pub mac (.seq FragmentRows.program FragmentBucket.program) s m
      (fragmentDirectoryTicks f (readings m)) (fun _ => True))
    (run : Runs pub mac (.seq FragmentRows.program FragmentBucket.program) s m es t mt) :
    traceCost es ≤ fragmentDirectoryTicks f (readings m) := by
  obtain ⟨fs,u,mu,replay,cost,_⟩ := real
  exact (run.unique_of_deterministic (by decide) replay).1 ▸ cost

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCubeHistogramRoom

/-! # Word room for every candidate histogram on the selected geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA.CubeArena _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ}

set_option maxRecDepth 4000 in
/-- Uniform accumulator room for all raw in-range declarations, including candidates that the
capacity or subsequent row checks reject. The independent data budget is the three live source
fields of the literal directory. -/
theorem JointSchedule.eventually_selected_histogram_room {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      ∀ (dir : Directory.Layout) (next profile gates outputs width : ℕ),
        let base := GeometryAdvice.Allocation.stop (next+7*dir.candidates) profile gates outputs width w
        base ≤ 2*r*n →
        let sizes := selectedSizes base symbols X cells cables dir.candidates R r n profile
        let arena := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        1000000*(arena.stop+3*R*(r*n))+2*arena.stop < 2^w := by
  obtain ⟨e,fit⟩ := uniform_exponent cube.pred cube.b cube.h cube.copies cube.width
  let degree := max (2*e) 2
  let factor := 1000002*6^e+3000000
  filter_upwards [b.eventually_cube_primitives cube,eventually_compiled_dimensions S s,
    b.eventually_word_capacity factor degree,eventually_ge_atTop 1] with n scalars geometry words hn
  intro r R w X symbols start V T cells cables dir next profile gates outputs width base baseFit sizes arena
  have hr := stretch_one b.ρ n
  have bounds := geometry r hr
  have small := bounds.2.2.1
  have teams := (b.sizes hn).1
  change R = TeamScales.teams s.α s.τ (S.fanIn^S.rounds) n at teams
  rw [← teams] at small
  change routingRows (boundary S start T) cells ((S.fanIn^S.rounds)^T*V) (R*V) ≤ r*n at small
  unfold routingRows CellAddressCircuit.count at small
  have cellFit : cells ≤ r*n := by omega
  have cableFit : cables ≤ r*n := by dsimp only [cables]; omega
  have tuple : sizes.Le (4*(r*n+1)^2) :=
    selectedSizes_bound hr baseFit scalars.2.1 scalars.2.2.2.2.1 cellFit cableFit
      (candidates_le_geometry_stop dir next profile gates outputs width w) scalars.2.2.1
  let z := r*n+1
  have zz : 1 ≤ z^2 := Nat.one_le_pow _ _ (by omega)
  have six : 4*z^2+2 ≤ 6*z^2 := by omega
  have ar : arena.stop ≤ 6^e*z^(2*e) := by
    have p := (fit _ sizes tuple).trans (Nat.pow_le_pow_left six e)
    simpa only [mul_pow,← pow_mul] using p
  have roomE : z^(2*e) ≤ z^degree := Nat.pow_le_pow_right (by dsimp only [z]; omega) (le_max_left ..)
  have roomD : z^2 ≤ z^degree := Nat.pow_le_pow_right (by dsimp only [z]; omega) (le_max_right ..)
  have rb : R ≤ z := (scalars.2.2.1).trans ((Nat.le_mul_of_pos_left _ hr).trans (Nat.le_succ _))
  have product : R*(r*n) ≤ z^2 := by rw [pow_two]; exact Nat.mul_le_mul rb (Nat.le_succ _)
  have stop := ar.trans (Nat.mul_le_mul_left _ roomE)
  have data := product.trans roomD
  apply lt_of_le_of_lt _ words.2.2.1
  dsimp only [factor]
  rw [Nat.add_mul]
  calc
    _ = 1000002*arena.stop+3000000*(R*(r*n)) := by ring
    _ ≤ 1000002*(6^e*z^degree)+3000000*z^degree := Nat.add_le_add (Nat.mul_le_mul_left _ stop) (Nat.mul_le_mul_left _ data)
    _ = _ := by ring

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedFrame

/-! # Ordinary length-only operands of the complete signed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction.ProcessorSlots TeamContraction.JointHeader

/-- The preselected ordinary words for the seven-word demand and routing
directories, private calls, and physical residue-entry bank. All remaining
ordinary operands are initialized by the existing signed site-data encoder. -/
noncomputable def Layout.ordinary {w : ℕ} (l : Layout) (A : StartupArena)
    (cable plan u v k : ℕ) (old : Arg → Word w) (j : Arg) : Word w :=
  let own := l.bootOperand A.frame j.val
  let value := own.orElse fun _ => match j.val with
    | 7 => some cable | 8 => some l.cube.cables | 9 => some A.next | 10 => some 0
    | 11 => some plan | 12 => some l.cube.cells | 20 => some (l.entry w u v k) | _ => none
  value.elim (old j) (TeamTapeInputEmit.word w)

/-- The ordinary entry source in the actual packet-operand bank is its
length-only absolute address, and all three geometric and call pointers
agree with the genuine allocated output arrays. -/
theorem Layout.ordinary_receipts {w : ℕ} (l : Layout) (A : StartupArena) (B : PacketOperands)
    (cable plan u v k : ℕ) (old : Arg → Word w) :
    let pub := B.bank (l.ordinary A cable plan u v k old)
    pub 7 = TeamTapeInputEmit.word w cable ∧ pub 9=TeamTapeInputEmit.word w A.next ∧
      pub 13=TeamTapeInputEmit.word w l.cube.records ∧ pub 15=TeamTapeInputEmit.word w l.before.limit ∧
      pub 16=TeamTapeInputEmit.word w l.cube.cells ∧ pub 20=TeamTapeInputEmit.word w (l.entry w u v k) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The allocations installed by the two overlays agree on each extended
word outside the report-specific fields. -/
theorem Layout.report_other (l : Layout) (raw team subt : ℕ) (old : ℕ → ℕ) (i : ℕ)
    (other : i ∉ ([33,34,35,36,38,39,40,44,45,46,71,80,89,90,95] : List ℕ)) :
    l.reportFields raw team subt old i = old i := by
  simp only [reportFields,DiagonalTallyAllocation.AfterTasks.frameFields]
  split
  all_goals first | exact (other (by decide)).elim | skip
  split <;> first | exact (other (by decide)).elim | rfl

/-- A report-unclaimed word comes directly from the geometric cube overlay. -/
theorem Layout.extension_cube {w : ℕ} (l : Layout) (raw team subt : ℕ) (old : Fin 81 → Word w)
    (i : Fin 81) (report : 31+i.val ∉ ([33,34,35,36,38,39,40,44,45,46,71,80,89,90,95] : List ℕ)) :
    l.extension raw team subt old i = l.cube.extension old i := by
  let prev : ℕ → ℕ := fun k ↦ (l.cube.extension old ⟨min (k-31) 80,by omega⟩).val
  change TeamTapeInputEmit.word w (l.reportFields raw team subt prev (31+i.val)) = _
  rw [l.report_other raw team subt prev _ report]
  have idx : (⟨min (31+i.val-31) 80,by omega⟩ : Fin 81)=i := by
    apply Fin.ext
    have := i.isLt
    dsimp
    omega
  dsimp only [prev]
  rw [idx]
  exact Fin.ext (by simp [TeamTapeInputEmit.word])

/-- Physical words belonging to the geometry, header, or residue packet
survive both overlays. -/
theorem Layout.extension_other {w : ℕ} (l : Layout) (raw team subt : ℕ) (old : Fin 81 → Word w)
    (i : Fin 81) (cube : l.cube.operand (31+i.val)=none)
    (report : 31+i.val ∉ ([33,34,35,36,38,39,40,44,45,46,71,80,89,90,95] : List ℕ)) :
    l.extension raw team subt old i = old i :=
  (l.extension_cube raw team subt old i report).trans (l.cube.extension_other old i cube)

/-- Every genuine static cube operand surviving the report overlay has the
announced physical value on the installed 81-word startup. -/
theorem Layout.read_cube_operand {w : ℕ} (l : Layout) (raw team subt : ℕ) (old : Fin 81 → Word w)
    (m : ℕ → ℕ) (frame : ℕ)
    (resident : ∀ j : Fin 81,m (frame+31+j.val) = (l.extension raw team subt old j).val)
    {k x : ℕ} (bounds : 31 ≤ k ∧ k ≤ 111) (operand : l.cube.operand k=some x)
    (report : k ∉ ([33,34,35,36,38,39,40,44,45,46,71,80,89,90,95] : List ℕ)) (fit : x<2^w) :
    m (frame+k)=x := by
  let i : Fin 81 := ⟨k-31,by omega⟩
  have eq : 31+i.val=k := by dsimp [i]; omega
  have hr := resident i
  rw [Nat.add_assoc,eq,l.extension_cube raw team subt old i (eq ▸ report)] at hr
  simpa [CubeArena.Layout.extension,eq,operand,TeamTapeInputEmit.word,Nat.mod_eq_of_lt fit] using hr

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end
