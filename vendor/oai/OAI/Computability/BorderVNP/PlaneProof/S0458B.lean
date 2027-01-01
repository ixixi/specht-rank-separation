module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0452B
public import OAI.Computability.BorderVNP.PlaneProof.S0416
public import OAI.Computability.BorderVNP.PlaneProof.S0422
public import OAI.Computability.BorderVNP.PlaneProof.S0370
public import OAI.Computability.BorderVNP.PlaneProof.S0452
public import OAI.Computability.BorderVNP.PlaneProof.S0239

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedPublicPrefix

/-! # Public preparation through the actual checked greedy group schedule

The seven consecutive native stages compute the physical label table, its
intervals, powers, declaration, minimum, and team owners. A passing path
produces the actual scalar and declaration words consumed by the subsequent
writers and by the owned-row machine.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader

private theorem sequenceWithRun {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {a b : Code} {r : Bank w} {m : Memory w} {ca cb : ℕ} {oa ob : Prop} {P Q : NatState → Prop}
    (first : TestRun pub mac a r m ca oa P)
    (next : ∀ es u mu, Runs pub mac a r m es u mu → P (.ofWords u mu) → TestRun pub mac b u mu cb ob Q) :
    TestRun pub mac (.seq a b) r m (ca+cb) (oa ∧ ob) Q := by
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨es,u,mu,ra,wa,pa⟩ := first.complete p
    obtain ⟨fs,v,mv,rb,wb,pb⟩ := (next es u mu ra pa).complete q
    exact ⟨_,v,mv,ra.seq rb,(by rw [traceCost,VPVNP.RAMBuckets.cost_append]; exact Nat.add_le_add wa wb),pb⟩
  · intro es u mu run
    obtain ⟨v,mv,fs,gs,_,ra,rb⟩ := Runs.seq_iff.mp run
    have ha := first.sound ra
    have hb := (next fs v mv ra ha.2).sound rb
    exact ⟨⟨ha.1,hb.1⟩,hb.2⟩

private theorem joinBlocks {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (a b : List Code) (ha : a ≠ []) (hb : b ≠ []) {r : Bank w} {m : Memory w}
    {ticks : ℕ} {ok : Prop} {P : NatState → Prop}
    (ret : TestRun pub mac (.seq (.block a) (.block b)) r m ticks ok P) :
    TestRun pub mac (.block (a++b)) r m ticks ok P := by
  constructor
  · intro passed
    obtain ⟨es,t,mt,run,cost,p⟩ := ret.complete passed
    exact ⟨es,t,mt,(Runs.block_append_iff ha hb).mpr run,cost,p⟩
  · intro es t mt run
    exact ret.sound ((Runs.block_append_iff ha hb).mp run)

/-- Actual seven-stage prefix of the evaluator's public group scheduler. -/
def groupPrefix (n width : ℕ) : Code := .block [LabelIndex.directoryProgram,NativeIntervals.prepare,
  CubePowers.install,install n width,HeaderDecode.program,CubeLengths.minimum,GroupWeights.checkedSchedule]

/-- The two numerical acceptance conditions of the native checked group assignment. -/
def capacities (wl : GroupWeights.Layout) (tl : TeamNative.Layout) (X : ℕ) (input : ℕ → ℕ) : Prop :=
  let budget : TeamBudget.Layout := ⟨tl.r+1,X,tl.totals⟩
  (∀ j, TeamNative.loads tl.r (wl.weight input) wl.groups j ≤ budget.teamLimit) ∧
    (∑ j ∈ Finset.range wl.groups, wl.weight input j) ≤ budget.totalLimit

/-- Reached RAM after the real label and interval phase determines the entire
scheduler input. All further successful returns have the true checked owner
and declaration arrays. The three success predicates use the actual parsed
fields, least-minimizer convention and load budget. -/
theorem groupPrefix_pinned {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ)
    (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap) :
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s
    let labelTicks := labelPrefixCost (pub 0).val (readings m)
    BootPins pub f ext raw m → a.header = physical → (pub 0).val+112 ≤ a.header.header →
      f.dst+raw.length ≤ a.header.header → 0 < a.header.d → 0 < a.header.blocks →
      0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits (pub 0).val w (readings m) →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) r m tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ BootPins pub f ext raw selected ∧
        ∀ (wl : GroupWeights.Layout) (tl : TeamNative.Layout) (X : ℕ),
        let input := powerHeaderImage a f.dst (readings selected)
        let groupNo := fun g : Fin a.header.d => (TeamNative.owner tl.r (wl.weight input) g.val).val
        let rows := fun p j => readCode (a.header.cap+1) (decl.2 p j)
        readings pub 0 = wl.frame → GroupWeights.CheckedFrame wl tl input w X →
          (∑ k ∈ Finset.range wl.groups, wl.weight input k) < 2^w → wl.groups = a.header.d →
          wl.weights = a.groupWeights → tl.totals = a.teamTotals → tl.owners = a.ownerBase →
          TestRun pub mac (groupPrefix a.n (selectorWidth a.n a.K a.h)) r m
            ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
              (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
                (TeamBudget.setup.slots+(tl.r+1)*(TeamBudget.row.slots+1)+1))))
            (declarationInRange decl ∧ declaredMinimum decl ∧ capacities wl tl X input)
            (fun z => GroupWeights.ScheduleResult wl tl input z.mem ∧
              a.ScannerWords (readings pub 0) f.team (readCode (a.n+1) decl.1) groupNo (readings pub) z.mem rows ∧
              ∀ x < a.header.header, z.mem x = readings m x) := by
  intro raw physical ext labelTicks pins phys primary copied alphabet blocks stride high fitted
  obtain ⟨es,t,mt,label,cost,belowLabel,atLabel,first⟩ := labelBoot_pinned pub f a old fresh gates outputs width off ell
    mac r m G claims pad decl pins phys primary copied alphabet blocks stride high fitted
  refine ⟨es,t,mt,label,cost,atLabel,?_⟩
  intro wl tl X input groupNo rows base frame sumFit groups weights totals owners
  let firstFive := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
    install a.n (selectorWidth a.n a.K a.h),HeaderDecode.program]
  let finalTwo := [CubeLengths.minimum,GroupWeights.checkedSchedule]
  have axes : a.header.a = a.n+1 := by rw [phys]; rfl
  have labelsFit : a.alphabet < 2^w := by
    have ch := LocalRow.arenaExtents a
    have above : a.alphabet ≤ a.packetEnd := by
      have low : a.header.d ≤ a.header.d*a.header.d := Nat.le_mul_of_pos_right _ alphabet
      have cells := Nat.pow_le_pow_left low (a.n+1)
      have raw : (a.header.d*a.header.d)^(a.n+1) ≤ (a.header.d*a.header.d)^(a.n+1)*2*a.header.blocks*
          bankWidth a.n a.b a.h a.K a.s := by
        calc _ ≤ _*2 := by omega
             _ ≤ _*a.header.blocks := Nat.le_mul_of_pos_right _ blocks
             _ ≤ _*bankWidth a.n a.b a.h a.K a.s := Nat.le_mul_of_pos_right _ stride
      exact cells.trans (raw.trans (Nat.le_add_left _ _))
    have en : a.packetEnd+8+a.h ≤ a.powerBase := ch.2.1
    omega
  change TestRun pub mac (.block (firstFive++finalTwo)) r m _ _ _
  apply joinBlocks firstFive finalTwo (by simp [firstFive]) (by simp [finalTwo])
  apply first.seq
  intro bootRegs bootMem decoded
  have guard := DecodedRows.minimum_run pub mac a f.dst decl (readings mt) bootRegs bootMem decoded axes primary high
  apply sequenceWithRun guard
  intro fs minRegs minMem minimum kept
  have image : readings minMem = input := kept.1.trans decoded.1
  have actual := a.checkedScanner_test pub f old fresh G.length gates outputs width off ell atLabel decl
    decoded minimum wl tl X base (image ▸ frame) (image ▸ sumFit) groups weights totals owners axes
    primary alphabet high labelsFit
  have classified := actual
  rw [image] at classified
  apply classified.mono le_rfl Iff.rfl
  rintro z ⟨schedule,words⟩
  refine ⟨schedule,words,?_⟩
  intro x hx
  have hb := header_le_publicBase a
  have hp := a.source_order.1
  have wg : a.powerBase ≤ a.groupWeights := Nat.le_add_right _ _
  have tt : a.groupWeights ≤ a.teamTotals := Nat.le_add_right _ _
  have ow : a.teamTotals ≤ a.ownerBase := Nat.le_add_right _ _
  have final := schedule.other x (fun j _ => by rw [weights]; omega)
    (fun j => by rw [totals]; omega) (fun j _ => by rw [owners]; omega)
  rw [final]
  change headerImage a.header a.n _ _ (CubePowers.image a.header.d a.powerBase (a.n+1) (readings mt)) x = _
  rw [headerImage_outside _ _ _ _ _ _ (.inl hx)]
  have skip : ¬ a.powerBase ≤ x := by omega
  simp only [CubePowers.image,skip,false_and,ite_false]
  exact belowLabel x (hx.trans_le hb)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeTripleBoot

/-! # Installed finite-field cube deck followed by the genuine owned-group scan

The code first installs the entire fixed finite table beyond the true inputs
and output reservations. It then runs the native team traversal on exactly
that memory. Both directions preserve the actual lookup deck and the published
column, without a preloaded table or an assumed inter-stage transfer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.TeamRowSources BorderVNP.Cube.Tally BorderVNP.Cube.Scatter
open VPVNP.BurstRAM RoutingISA RoutingISA.Owned
open DiagonalTallyPacketEmit (Frame)
open scoped Classical

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {original mem : Memory w}
variable (P : PhysicalSetup A owner power base stop actual claimed rows pub original)

/-- First word following every routed input, immutable source and vertex
reservation, even if an owner, powers or view array follows the vertex column. -/
def deckStart (l : TeamRowPrepare.Layout) (power n stop : ℕ) :=
  max stop (max (l.ownerBase+l.d) (max (power+n+1) (l.viewBase+l.stride*(l.d*l.d))))

private theorem stop_before : stop ≤ deckStart l power n stop := le_max_left ..

include P in
private theorem source_before (a : ℕ) (ha : a ∈ source l power n) : a < deckStart l power n stop := by
  have before : A.packetBase ≤ stop := (Nat.le_add_right ..).trans (P.allocation.orderPackets.trans
    ((Nat.le_add_right ..).trans (P.allocation.orderSingles.trans ((Nat.le_add_right ..).trans P.capacity))))
  have hi := stop_before (l:=l) (power:=power) (n:=n) (stop:=stop)
  unfold deckStart
  rcases ha with (decl|owners)|(((frame|header)|powers)|views)
  · exact (decl.2.trans_le P.allocation.declaration).trans_le (before.trans hi)
  · exact owners.2.trans_le ((le_max_left ..).trans (le_max_right ..))
  · exact (frame.2.trans_le P.allocation.frame).trans_le (before.trans hi)
  · exact (header.2.trans_le P.allocation.header).trans_le (before.trans hi)
  · exact powers.2.trans_le ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)))
  · exact views.2.trans_le ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))

include P in
private theorem setup_transfer (keep : ∀ a ∈ source l power n, mem a=original a) :
    PhysicalSetup A owner power base stop actual claimed rows pub mem := by
  obtain ⟨frame,dir,owners⟩ := P.inventory keep
  have views (a : ℕ) (ha : a ∈ Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) : mem a=original a :=
    keep a (Or.inr (Or.inr ha))
  have own (g : Fin l.d) : readings mem (l.ownerBase+g.val)=owner g := by
    simpa only [wordOwner,dite_eq_left g.isLt] using owners g.val g.isLt
  exact { P with
    seed := P.seed.transfer keep
    fields := frame
    directory := dir
    owners := own
    image := P.image.transfer keep
    selectorWords := fun p h here => (P.selectorWords p h here).congr views
    crossingWords := fun p h here => (P.crossingWords p h here).congr views }

variable {F : Type*} [Fintype F] (table : TableEntry n b h K s → F) (f : Frame)
variable (fresh : ℕ)
local notation "ptr" => CubeConstants.idBase fresh n b h K s

/-- The actual two consecutive source fragments in the finite-field branch. -/
noncomputable def installGroups : Code := .seq (CubeDeck.install table) (ownedGroups n b h K s)

include P in
/-- Every physical lookup operand of the native installer is provided by the
pointer words. Its return transfers the entire routed input setup. -/
theorem install_groups_run (r : Bank w) (mac : TeamOpcode.Macros w 8)
    (place : deckStart l power n stop ≤ fresh)
    (address : CubeConstants.arenaEnd fresh (CubeDeck.entry table)<2^w)
    (wide : CubeDeck.minimumWidth F n b h K s ≤ w)
    (fields : CubeConstants.Fields (CubeConstants.inArena f fresh n b h K s) (pub 0).val ptr (readings original)) :
    TraceRun pub mac (installGroups table) r original (choices l (wordOwner owner) (A.privateTapeAt l))
      ((CubeDeck.install table).slots+(4+(ticks l (wordOwner owner) (physicalCostAt l blocks b h K s A.axis)+11)))
      (fun _ mt => CubeDeck.At table f fresh (readings mt) ∧
        (∃ start, Readback (l := l) A owner power base stop start mt ∧ ∀ a ∈ source l power n, start a=original a)) := by
  have start := (stop_before (l := l) (power := power) (n := n) (stop := stop)).trans place
  have before : (pub 0).val+112 ≤ fresh := by
    have frame : (pub 0).val=l.frame := P.seed.frame
    have fa := P.allocation.frame
    have pack := P.allocation.orderPackets
    have single := P.allocation.orderSingles
    have vc := P.capacity
    omega
  let ready (m : Memory w) := CubeDeck.At table f fresh (readings m) ∧ ∀ a ∈ source l power n, m a=original a
  have boot : TraceRun pub mac (CubeDeck.install table) r original [] (CubeDeck.install table).slots (fun _ m => ready m) := by
    obtain ⟨xs,t,mt,run,cost,atDeck,unchanged,clean⟩ := CubeDeck.install_run table f fresh pub mac r original before address wide fields
    exact ⟨xs,t,mt,run,⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (clean e he).1,fun e he => (clean e he).2⟩,
      cost,atDeck,fun a ha => unchanged a ((source_before P a ha).trans_le place)⟩
  change TraceRun pub mac (.seq _ _) _ _ ([]++_) _ _
  apply boot.seq
  intro t mt loaded
  have actual := setup_transfer P loaded.2
  exact (native_run actual mac t).mono le_rfl fun _ after ret =>
    ⟨ret.deck table f f fresh start loaded.1,mt,ret,loaded.2⟩

include P in
/-- The same fixed table and selected vertex list are present on every native
return of the linked two-stage program, with its genuinely recovered group
history and the real intermediate input memory. -/
theorem install_groups_sound {r t : Bank w} {es mt}
    (place : deckStart l power n stop ≤ fresh)
    (address : CubeConstants.arenaEnd fresh (CubeDeck.entry table)<2^w)
    (wide : CubeDeck.minimumWidth F n b h K s ≤ w)
    (fields : CubeConstants.Fields (CubeConstants.inArena f fresh n b h K s) (pub 0).val ptr (readings original))
    (run : Runs pub mac (installGroups table) r original es t mt) :
    CubeDeck.At table f fresh (readings mt) ∧ ∃ xs u start ys,
      es=xs++ys ∧ Runs pub mac (CubeDeck.install table) r original xs u start ∧
        Nonempty (OwnedReturnTrace pub mac l n b h K s u start ys t mt) ∧
        PublicColumn (l := l) A owner power base stop start mt ∧ ∀ a ∈ source l power n, start a=original a := by
  have startRoom := (stop_before (l := l) (power := power) (n := n) (stop := stop)).trans place
  have before : (pub 0).val+112 ≤ fresh := by
    have frame : (pub 0).val=l.frame := P.seed.frame
    have fa := P.allocation.frame
    have pack := P.allocation.orderPackets
    have single := P.allocation.orderSingles
    have vc := P.capacity
    omega
  obtain ⟨xs,u,start,ys,rfl,installed,groups⟩ := RoutingISA.CellDispatch.seq_split run
  obtain ⟨xs',u',m',boot,_,atDeck,keep,_⟩ := CubeDeck.install_run table f fresh pub mac r original before address wide fields
  have det (c : Code) (yes : c.unsigned=true) : c.deterministic=true := by induction c <;> simp_all [Code.unsigned,Code.deterministic]
  obtain ⟨rfl,rfl,rfl⟩ := installed.unique_of_deterministic (det _ (CubeConstants.install_unsigned _).1) boot
  have same (a : ℕ) (ha : a ∈ source l power n) : start a=original a := keep a ((source_before P a ha).trans_le place)
  obtain ⟨H,_,observed⟩ := native_return (setup_transfer P same) groups
  refine ⟨CubeDeck.At.preserve table f fresh atDeck f (fun a lo _ => congrArg Fin.val (observed.above a (startRoom.trans lo))),xs,u,start,ys,rfl,installed,⟨H⟩,observed,same⟩

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeReadLocation

/-! # Every live cube operand in the length-only allocation

A later host or task write can affect the cube only at an actual lookup frame
word, an address in the packet/triple region, or a word in the installed
fixed field deck. The physical receiving-cell bank lies between the last
two intervals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open VPVNP.BurstRAM RoutingISA DiagonalTallyAllocation DiagonalTallyPacketEmit
open BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0390 (packet_end_le)

variable {F : Type*} [Fintype F] {w : ℕ} (a : CubeArena.Layout)
variable (table : TableEntry a.n a.b a.h a.K a.s → F) (B : Bounds) (l : TypedTaskBuilder.Layout) (sw bw : ℕ)

local notation "deckEnd" => CubeConstants.arenaEnd a.stop (CubeDeck.entry table)
local notation "width" => bankWidth a.n a.b a.h a.K a.s

omit [Fintype F] in
/-- Lookup addresses depend only on the physical vertex triples and the shape of the
fixed deck. The stored words may encode arbitrary scalar positions. -/
theorem read_location_numbered (ids : TableEntry a.n a.b a.h a.K a.s → ℕ) (f : Frame) (dst : ℕ) (tripleBase : f.triples=a.vertexBase)
    (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (placed : A.packetBase=a.header.packetBase) (cap : f.count ≤ a.vertexCap)
    (visits : Fin f.count → Visit a.n a.b a.h a.K a.s) (banks : ∀ i, ∃ p, (visits i).base=A.packetAddr p)
    (demand : ℕ) (pub : Arg → Word w) {addr : ℕ}
    (read : CubePacket.ReadAt
      (CubeDeck.inputs table f a.stop visits dst demand) pub addr) :
    (∃ j ∈ CubePacket.frameWords, addr=(pub 0).val+j) ∨
      (a.header.packetBase ≤ addr ∧ addr<a.cellBank) ∨ (a.stop ≤ addr ∧ addr<CubeConstants.arenaEnd a.stop ids) := by
  have deck : (CubeConstants.arenaEnd a.stop ids) = a.stop+2+(CubeConstants.recipes a.n a.b a.h a.K a.s).length + 2^argumentWidth a.n a.b a.h a.K a.s := by
    simp only [CubeConstants.arenaEnd,CubeConstants.idBase,CubeConstants.ids,List.length_ofFn]
  have positive := Nat.two_pow_pos (argumentWidth a.n a.b a.h a.K a.s)
  have sep := a.separated
  have pack : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right ..
  have packets : a.packetEnd ≤ a.singleBank := by unfold CubeArena.Layout.singleBank; omega
  have publicBelow : a.publicBase ≤ a.cellBank := sep.2.2.2.1.trans (Nat.le_add_right ..)
  have tops : a.vertexBase+3*f.count ≤ a.publicBase := Nat.add_le_add_left (Nat.mul_le_mul_left _ cap) _
  cases read with
  | frame j hj => exact .inl ⟨j,hj,rfl⟩
  | zero =>
    apply Or.inr ∘ Or.inr
    change a.stop ≤ a.stop ∧ a.stop < (CubeConstants.arenaEnd a.stop ids)
    omega
  | one =>
    apply Or.inr ∘ Or.inr
    change a.stop ≤ a.stop+1 ∧ a.stop+1 < (CubeConstants.arenaEnd a.stop ids)
    omega
  | recipe j bound =>
    apply Or.inr ∘ Or.inr
    change a.stop ≤ a.stop+2+j ∧ a.stop+2+j<(CubeConstants.arenaEnd a.stop ids)
    omega
  | value j bound =>
    apply Or.inr ∘ Or.inr
    change a.stop ≤ CubeConstants.idBase a.stop a.n a.b a.h a.K a.s+j ∧
      CubeConstants.idBase a.stop a.n a.b a.h a.K a.s+j < (CubeConstants.arenaEnd a.stop ids)
    unfold CubeConstants.idBase
    omega
  | triple j bound =>
    apply Or.inr ∘ Or.inl
    change a.header.packetBase ≤ f.triples+j ∧ f.triples+j<a.cellBank
    rw [tripleBase]
    change j < 3*f.count at bound
    omega
  | bank i j bound =>
    apply Or.inr ∘ Or.inl
    change a.header.packetBase ≤ (visits i).base+j ∧ (visits i).base+j<a.cellBank
    obtain ⟨p,hp⟩ := banks i
    rw [hp]
    have upper := packet_end_le A p
    rw [placed] at upper
    change A.packetAddr p+width ≤ a.packetEnd at upper
    have lo : A.packetBase ≤ A.packetAddr p := Nat.le_add_right ..
    rw [placed] at lo
    omega

/-- The only three regions reached by the actual allocated finite-field cube lookup. -/
theorem read_location_frame (f : Frame) (dst : ℕ) (tripleBase : f.triples=a.vertexBase)
    (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (placed : A.packetBase=a.header.packetBase) (cap : f.count ≤ a.vertexCap)
    (visits : Fin f.count → Visit a.n a.b a.h a.K a.s) (banks : ∀ i, ∃ p, (visits i).base=A.packetAddr p)
    (demand : ℕ) (pub : Arg → Word w) {addr : ℕ}
    (read : CubePacket.ReadAt
      (CubeDeck.inputs table f a.stop visits dst demand) pub addr) :
    (∃ j ∈ CubePacket.frameWords, addr=(pub 0).val+j) ∨
      (a.header.packetBase ≤ addr ∧ addr<a.cellBank) ∨ (a.stop ≤ addr ∧ addr<deckEnd) :=
  read_location_numbered a table (CubeDeck.entry table) f dst tripleBase A placed cap visits banks demand pub read

/-- The original contiguous task reservation is a specialization of the same lookup read geometry. -/
theorem read_location (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (placed : A.packetBase=a.header.packetBase) {count : ℕ} (cap : count ≤ a.vertexCap)
    (visits : Fin count → Visit a.n a.b a.h a.K a.s) (banks : ∀ i, ∃ p, (visits i).base=A.packetAddr p)
    (demand : ℕ) (pub : Arg → Word w) {addr : ℕ}
    (read : CubePacket.ReadAt
      (CubeDeck.inputs table (frame a table B l sw bw count) a.stop visits (after a table B l sw bw).ids demand) pub addr) :
    (∃ j ∈ CubePacket.frameWords, addr=(pub 0).val+j) ∨
      (a.header.packetBase ≤ addr ∧ addr<a.cellBank) ∨ (a.stop ≤ addr ∧ addr<deckEnd) :=
  read_location_frame a table (frame a table B l sw bw count) (after a table B l sw bw).ids rfl A placed cap visits banks demand pub read

end FiniteEvaluator.CubeAllocation

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical FiniteEvaluator RoutingISA VPVNP.BurstRAM
open scoped Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (t : Fin (R+1))
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (B : DiagonalTallyAllocation.Bounds) (l : TypedTaskBuilder.Layout) (sw bw : ℕ) (pub : Arg → Word w)

local notation "arena" => planArena L R header profile cells cables maxRows stride
local notation "packetBase" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header arena)
local notation "fresh" => CubeArena.Layout.stop arena
local notation "f" => CubeAllocation.frame arena table B l sw bw (List.length (teamPairs V R raw t))
local notation "dst" => DiagonalTallyAllocation.AfterTasks.ids (CubeAllocation.after arena table B l sw bw)
local notation "Y" => cubeInputs V R raw t packetBase f rfl table fresh dst

/-- This three-way classification holds at every authentic raw word assignment,
using the native team count and true packet addresses. -/
theorem cubeRead_location {addr : ℕ} (read : CubePacket.ReadAt Y pub addr) :
    (∃ j ∈ CubePacket.frameWords, addr=(pub 0).val+j) ∨
      (packetBase ≤ addr ∧ addr < (arena).cellBank) ∨ (fresh ≤ addr ∧ addr < CubeConstants.arenaEnd fresh (CubeDeck.entry table)) := by
  let A := V.bankData R raw packetBase (arena).singleBank
  have count := CubeAllocation.team_count arena (chosen L.bitWidth L.supply raw.1.1) (Fin.val ∘ V.owners R raw.1.1) t.val
  have bounded : (V.teamPairs R raw t).length ≤ (arena).vertexCap :=
    (congrArg List.length (V.numbered_pairs R raw t)).symm ▸ count
  exact CubeAllocation.read_location arena table B l sw bw A rfl bounded (V.teamVisit R raw packetBase t)
    (fun i => ⟨((V.teamPairs R raw t).get i).1,rfl⟩) D pub read

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedBlankLayout

/-! # Choosing the signed header before the private routed payload and the live pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Branch Crossing VPVNP TeamScales TeamContraction JointHeader Routing
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {extra E dlog Q A B j : ℕ} (cube : FixedCube K) {s : EpochScales S (cube.pred+1) extra}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

/-- The same fixed header fits every chart reader at all sufficiently large
lengths. A preliminary layout has zero traffic and this positive header
extent, fixed before either input pin or a routed private assignment. Every
later true routing layout of this extent yields exactly the same header-only
exterior on the original physical wires. -/
theorem JointSchedule.eventually_blank_signed_layout (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (adv : ℕ → ℕ) (poly : PolynomiallyBounded adv) (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let T := adv (adviceScale b.σ b.ρ n)
      let symbols := alphabet s.α n
      let X := (R+1)*exterior ((s.τ:ℝ)/5) r n
      let blocks := blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1))
      let cap := declarationCap cube.pred symbols blocks cube.b cube.h cube.width
      let reserve := SeedPlan.profileReserve r n
      let tally := b.physical.tally n
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {C : CommonField e aux q l size ord} (chart : AdvisedBranch C)
        [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
        (reader : ChosenReader chart (R+1) r (b.physical.multBits n) tally (b.physical.word n) (T+6)),
        reader.charge ≤ c*(T+1)^k →
        let dim := pairedTableParameters (l+1) size+Fintype.card (e.Entry ⊕ ι)
        let len := PositiveFields.width reserve cube.pred symbols cap (R+1) dim tally
        ∃ blank : WireLayout (R+1) r (b.physical.link n),
          blank.header = len ∧ 0<blank.header ∧ blank.width=(fun _ _ => 0) ∧
          ∀ (later : WireLayout (R+1) r (b.physical.link n)) (same : later.header=blank.header)
            (bits : List Bool) (old : bits.length=blank.header),
            exterior blank bits old (fun _ _ _ => false) =
              exterior later bits (old.trans same.symm) (fun _ _ _ => false) := by
  filter_upwards [b.eventually_lengths 0,b.eventually_startup_header,
    b.eventually_common_route_header (aux := aux) (q := q) cube adv poly c k] with n bounds fits header
  intro r R T symbols X blocks cap reserve tally l size ord C chart _ _ reader paid dim len
  have actual := header.2 chart reader paid
  have room : len ≤ r*b.physical.link n := fits _ actual.2.1
  let blank := headerOnly (List.replicate len false) bounds.teams.1 (by simpa using room)
  have length : blank.header=len := List.length_replicate
  refine ⟨blank,length,length.symm ▸ actual.1,rfl,?_⟩
  intro later same bits old
  exact (exterior_zero blank bits old).trans (exterior_zero later bits (old.trans same.symm)).symm

end Diagonal

end BorderVNP
end Computability
end OAI

end
