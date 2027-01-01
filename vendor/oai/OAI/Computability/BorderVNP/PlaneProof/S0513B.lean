module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0492B
public import OAI.Computability.BorderVNP.PlaneProof.S0469B
public import OAI.Computability.BorderVNP.PlaneProof.S0507B
public import OAI.Computability.BorderVNP.PlaneProof.S0506B
public import OAI.Computability.BorderVNP.PlaneProof.S0403B
public import OAI.Computability.BorderVNP.PlaneProof.S0465
public import OAI.Computability.BorderVNP.PlaneProof.S0470
public import OAI.Computability.BorderVNP.PlaneProof.S0508
public import OAI.Computability.BorderVNP.PlaneProof.S0506
public import OAI.Computability.BorderVNP.PlaneProof.S0468

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPublishedSourceWindows

/-! # The uniform phase windows on the actual signed publication and arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow ScheduleClock _root_.OAI.Computability.BorderVNP.Cube CubeArena
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra}

set_option maxRecDepth 5000 in
/-- The real four published size words, selected cube address space, and the
physical packet and reader charges put all five signed phases within their
uniform budgets. The history, cell descriptions and actual route image are
chosen only after the length threshold. -/
theorem JointSchedule.eventually_published_source_windows (b : JointSchedule s (E+1) d Q A B j)
    (degree fixed emitted H : ℕ) (exponent : E+2≤degree) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let ξ := (s.τ:ℝ)/5
      let X := exterior ξ r n
      let a := cube.pred+1
      let bitWidth := Tally.selectorWidth cube.pred cube.copies cube.h
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      let J := (epochCopies S)^T*V
      let P := RoutingISA.Evaluator.publicWork a s.α r n R
      let windows := s.signedWindows degree (512*(a+bitWidth+1)) fixed emitted H n r
      ∀ (desc base reserve k outputs field : ℕ),
        let dir := ExternalSew.freeDirectory (b.physical.teamsPred n) r (literal s.α n) (b.physical.link n)
          V (blockWidth (r*n) V) J desc
        let sizes := selectedSizes base (Cube.alphabet s.α n) (R*X) cells cables dir.candidates R r n reserve
        let ar := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        ∀ pp lp, ∀ (frame saved axis words core powers rectangle reader : ℕ) (after : ℕ → ℕ),
          let rows := dir.directory pp lp
          let l := LabelIndex.layout frame after
          let g := weightLayout ar frame axis
          let t := teamLayout ar (b.physical.teamsPred n)
          let h := ar.header.decoder saved
          let geo := GeometryAdviceRate.ticks k reserve outputs field w
          let costs := phaseCharges core geo fixed R V J cells J (descriptorTicks l after (ar.alphabet-1) a g t)
            (declarationTicks h cube.pred bitWidth) cables (ar.alphabet^2+X+1) emitted H w words powers X rectangle reader
          ar.stop < 2^w → l.cells=ar.cells → l.cableCount=ar.cables → l.deliveryCount=rows.length → l.labels=ar.alphabet →
          (w+1)*words≤⌈P⌉₊ → outputs≤⌈P⌉₊ → (geo:ℝ)≤P → cells≤outputs → J≤outputs →
          powers≤r*logWidth r n → rectangle+reader≤r →
          core≤2048*(X+(R+1)^3+(rows.length+ar.header.d.choose 2)+r+1) →
          costs.core≤windows.core ∧ costs.before≤windows.before ∧ costs.argumentsCalls≤windows.argumentsCalls ∧
            costs.finish≤windows.finish ∧ costs.reader≤windows.reader := by
  let bits := Tally.selectorWidth cube.pred cube.copies cube.h
  have paid := b.eventually_signed_source_windows degree bits (signedRowConstant D) fixed emitted H exponent
  filter_upwards [b.eventually_signed_schedule_counts,b.eventually_cube_primitives cube,b.eventually_lengths 0,paid]
    with n counts primitive sizes₀ run
  intro r R w ξ X a bitWidth start V T cells cables J P windows desc base reserve k outputs field dir sizes ar
    pp lp frame saved axis words core powers rectangle reader after rows l g t h geo costs room
    nativeCells nativeCables nativeDeliveries nativeLabels wordCost outputCost geometry capCells capJ
    paidPowers paidReader paidRoute
  let Z := Routing.labelCount a s.α n
  obtain ⟨_,_,_,_,_,jCap,nTeams,all⟩ := counts
  have labels : l.labels=Z := nativeLabels
  have symbols : 2 ≤ ar.header.d := (show 2 ≤ R from (Nat.le_succ 2).trans sizes₀.teams.1).trans nTeams
  have sys : 1 ≤ Z := Nat.one_le_pow _ _ (show 1 ≤ ar.header.d from by omega)
  have included : g.groups≤l.labels := by
    rw [nativeLabels]
    change ar.header.d ≤ ar.header.d^a
    exact Nat.le_self_pow (by change cube.pred+1≠0; omega) _
  have decoder := PackedHistoryCircuit.signed_decoder_widths ar saved symbols primitive.2.2.2.2.2.1 rfl room
  have total := (all desc).2 pp lp
  have actual := run words k reserve outputs field J cells J core powers rectangle reader l after g t h
    (by rw [nativeCells,nativeCables,nativeDeliveries]; exact total) labels sys nativeCells.symm rfl nTeams included
    rfl rfl decoder.1 decoder.2 wordCost outputCost geometry jCap capCells capJ paidPowers paidReader
    (by rw [nativeDeliveries]; exact paidRoute)
  rw [nativeCables] at actual
  exact actual

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockFinitePrefix

/-! # The finite field processor's physical clock before the private suffix

The eleven group-schedule fragments use the frame left by the delivery
publication. The subsequent transmission loop charges each incident row,
including local ones, and the two-hop validators use the rounded link capacity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical LocalRow Transmission TeamScales Filter Finset
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0470 (groups_deterministic)

/-- The precise clock returned by the real pinned schedule on a candidate declaration. -/
def rawScheduleTicks (a : CubeArena.Layout) (frame saved index R dataCount : ℕ) (before : ℕ → ℕ) :=
  ((labelPrefixCost frame before+publicBootCost a saved)+(minimumCost a.n+
    (GroupWeights.ticks (weightLayout a frame index)+TeamNative.assignmentTicks (teamLayout a R)+
      (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame+writerTicks dataCount a.header.d

/-- The actual decoded cell count, number of product labels, populated demands,
and header coordinate count identify each native loop with its calibrated charge. -/
theorem rawScheduleTicks_eq (a : CubeArena.Layout) (frame saved index R dataCount : ℕ) (before : ℕ → ℕ)
    (cells : before (frame+11)=a.cells) (labels : before (frame+56)=a.alphabet) (rows : before (frame+9)=dataCount)
    (axes : a.header.a=a.n+1) :
    let l := LabelIndex.layout frame before
    rawScheduleTicks a frame saved index R dataCount before =
      descriptorTicks l before (l.labels-1) (a.n+1) (weightLayout a frame index) (teamLayout a R)+
      declarationTicks (a.header.decoder saved) a.n (Tally.selectorWidth a.n a.K a.h) := by
  intro l
  have c : l.cells=a.cells := cells
  have z : l.labels=a.alphabet := labels
  have d : l.deliveryCount=dataCount := rows
  change l.labels=a.header.d^(a.n+1) at z
  simp only [rawScheduleTicks,labelPrefixCost,publicBootCost,minimumCost,directoryTicks,writerTicks,
    descriptorTicks,declarationTicks,GroupWeights.checkedTicks,teamLayout,CubeHeaderInstall.Inputs.cost,
    CubeHeaderInstall.Inputs.decoder,CubeArena.Layout.pairWriter,PairDirectory.Layout.count,PairDirectory.Layout.Z]
  change _=LabelIndex.directoryTicks l (l.labels-1) before+_+_+_+_+(CellBanks.setup.slots+l.cells*15+1)+
    (30+(l.labels*l.labels)*(24+27*(a.n+1)))+(DataWriter.setup.slots+l.deliveryCount*(DataWriter.step.slots+1)+5)+
    SharedRows.budget a.header.d+_
  rw [c,d,z,axes]
  simp only [l,HeaderDecode.cost]
  ring

/-- The schedule run used in the finite return fiber is charged by the same
physical allowance on every returning path from these published words. -/
theorem rawSchedule_return {w R : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration a.n a.header.d} {group : Fin a.header.d → Fin (R+1)} {pins : Pins.Layout}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w} {pass : Prop} (saved index : ℕ)
    (clocked : PublicSchedule a D pp lp owner decl group pins pub mac s m
      (rawScheduleTicks a (pub 0).val saved index R (D.directory pp lp).length (readings m)) pass)
    (cells : readings m ((pub 0).val+11)=a.cells) (labels : readings m ((pub 0).val+56)=a.alphabet)
    (rows : readings m ((pub 0).val+9)=(D.directory pp lp).length) (axes : a.header.a=a.n+1)
    (z : Returns (scheduleGroups a.n (Tally.selectorWidth a.n a.K a.h)) pub mac s m) :
    let l := LabelIndex.layout (pub 0).val (readings m)
    traceCost z.val.1 ≤ descriptorTicks l (readings m) (l.labels-1) (a.n+1) (weightLayout a (pub 0).val index) (teamLayout a R)+
      declarationTicks (a.header.decoder saved) a.n (Tally.selectorWidth a.n a.K a.h) := by
  obtain ⟨_,_,_,history,_,charge⟩ := clocked.1 (clocked.2 z.property).1
  rw [(z.property.unique_of_deterministic (groups_deterministic ..) history.runs).1]
  exact charge.trans_eq (rawScheduleTicks_eq a _ _ _ _ _ _ cells labels rows axes)

/-- Bound the actual route setup and full endpoint transmission allowance.
Nonlocal traffic is bounded by the same scheduled source table used for
the real local and remote transmission bits. -/
theorem finiteRouteTicks_le {w base n : ℕ} {ξ : ℝ} (f : BroadcastFrame) (l : TableLayout) (row : ℕ → TableRow)
    (actual : ℕ → Range w) (self : Word w) (u : Fin l.teams) (fit : f.Fits w base) (same : f.teams=l.teams)
    (link : f.link=TeamScales.link ξ f.teams n) (labels : ∀ i<l.count, (row i).first<l.teams ∧ (row i).second<l.teams)
    (sent : ℕ) (outgoing : 256*sent ≤ exterior ξ f.processors n)
    (endpoints : ∀ v : Fin l.teams, (∑ i ∈ range l.count, endpointWidth (row i) v.val) ≤ sent+exterior ξ f.processors n/256)
    (readback : (∑ i ∈ range l.count, (actual i).incident self) = ∑ i ∈ range l.count, endpointWidth (row i) u.val) :
    routeSetupBudget l row f+256*(1+l.count+∑ i ∈ range l.count, (actual i).incident self) ≤
      2048*(exterior ξ f.processors n+(l.teams+1)^3+l.count+1) := by
  let X := exterior ξ f.processors n
  have demand (v : Fin l.teams) : ∑ j, Routing.demand (l.widthMatrix row) v j ≤ X/64 := by
    rw [l.demand_sum_eq row labels]
    have le : (∑ i ∈ range l.count, (row i).exteriorWidth v.val) ≤ ∑ i ∈ range l.count, endpointWidth (row i) v.val := by
      apply sum_le_sum
      intro i _
      unfold TableRow.exteriorWidth endpointWidth
      split_ifs <;> omega
    have cap := le.trans (endpoints v)
    dsimp only [X]
    omega
  have checked := routingCheckTicks_le f l row fit same ξ n link demand
  have setup : routeSetupBudget l row f ≤ routingCheckTicks f l row := by unfold routeSetupBudget routingCheckTicks; omega
  have real := endpoints u
  rw [readback]
  omega

/-- Measured startup, geometry, publication and the native schedule/route leave
at least half the original integer clock for the private field computation. -/
theorem finitePrefix_remaining {front publication schedule route ticks : ℕ}
    (startup : 4*front ≤ ticks) (published : 8*publication ≤ ticks) (routed : 8*(schedule+route) ≤ ticks) :
    schedule+route ≤ ticks-(front+publication) ∧
      ticks/2 ≤ (ticks-(front+publication))-(schedule+route) := by omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalBootedJointClock

/-! # Measuring the profile and route of one actual supported signed prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM TeamScales Transmission TeamContraction ProcessorSlots Filter Finset

/-- The route estimate at one length, uniform over all choices of the actual
row range, width, packet, mutable memory and team at that length. -/
def CoreAt (α ξ : ℝ) (n : ℕ) : Prop :=
  ∀ {w : ℕ} (base count : ℕ) (f : BroadcastFrame) (l : TableLayout) (row : ℕ → TableRow)
      (orig : ℕ → ℕ) (m : Memory w) (self : Word w) (u : Fin l.teams),
      l.Image row orig (readings m) → l.Allocated w → l.recordsMatch row orig →
      (∀ i < l.count, (row i).first<l.teams ∧ (row i).second<l.teams) →
      self.val=u.val → f.Fits w base → (f).teams=l.teams → f.link=TeamScales.link ξ (f).teams n →
      (f).literal ≤ literal α n → w≤count → count≤(f).processors →
      (∀ v : Fin l.teams, (∑ i ∈ range l.count, endpointWidth (row i) v.val) ≤
        3*(f).processors*literal α n+exterior ξ (f).processors n/256) →
      coreTicks count f l row (tableRange l m) self ≤ 2048*(exterior ξ (f).processors n+(l.teams+1)^3+l.count+(f).processors+1)

/-- The cutoff for the route estimate is chosen before all physical inputs. -/
theorem eventually_core_at {α ξ : ℝ} (gap : ξ < α/3) : ∀ᶠ n in atTop, CoreAt α ξ n :=
  eventually_core_of_scheduled_endpoints gap

end RoutingISA.Evaluator.ScheduleClock

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0470 (groups_deterministic)

/-- The actual eleven-stage writer and its measured charge pay for every group
schedule from these same published words. -/
theorem ReturnedWriters.publicSchedule {n R w : ℕ} {ar : CubeArena.Layout} {dir : Packing.Directory.Layout}
    {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d}
    {group : Fin ar.header.d → Fin (R+1)} {pins : Pins.Layout}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s t : Bank w} {m mt : Memory w}
    {es : List (TeamRAM.Event w)}
    {W : WriterHistory ar.n (Tally.selectorWidth ar.n ar.K ar.h) pub mac s m es t mt}
    (returned : ReturnedWriters ar dir pp lp owner decl group pins W) (cost : traceCost es≤n) :
    PublicSchedule ar dir pp lp owner decl group pins pub mac s m n True := by
  refine ⟨fun _ => ⟨es,t,mt,W,returned,cost⟩,?_⟩
  intro tr z memory run
  obtain ⟨rfl,rfl,rfl⟩ := run.unique_of_deterministic (groups_deterministic ..) W.runs
  exact ⟨True.intro,W,returned⟩

end RoutingISA.Evaluator

namespace TeamContraction

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock RoutingISA.Transmission
open Routing TeamScales Finset ProcessorSlots

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w} {before : Fin (R+1) → Memory w}
    {dst ib hb sb : Fin (R+1) → ℕ} {guess : Fin (R+1) → ℕ → Bool}

/-- Apply the uniform length estimate to the very team, row memory and physical
wire layout that actually returned on this instance. -/
theorem SharedRoutePrepared.core_at {α ξ : ℝ} {length : ℕ} (bound : CoreAt α ξ length)
    (ready : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (u : Fin (R+1)) (count : ℕ) (mt : Memory w) (image : tab.Image row (readings (before u)) (readings mt))
    (linkEq : link=TeamScales.link ξ (R+1) length) (lit : G.program.length+t ≤ literal α length)
    (wc : w≤count) (cr : count≤r) (load : ∀ v : Fin (R+1), (∑ i ∈ range tab.count, endpointWidth (row i) v.val) ≤
      3*r*literal α length+exterior ξ r length/256) :
    coreTicks count (G.transferFrame u L.header (dst u)) tab row (tableRange tab mt) (directoryFrame (pub u) mt 0) ≤
      2048*(exterior ξ r length+(R+1+1)^3+tab.count+r+1) := by
  let frame := G.transferFrame u L.header (dst u)
  let team : Fin tab.teams := Fin.cast ready.teams u
  have state := image.broadcast_of_ordered ready.ordered (ready.base u) (ready.frame u)
  have teamNum : (directoryFrame (pub u) mt 0).val=team.val := by
    simpa [directoryFrame,frameField,team,readings,Wiring.transferFrame] using state.1
  have bounds := bound (pub u 0).val count frame tab row (readings (before u)) mt (directoryFrame (pub u) mt 0) team
    image ready.allocated (ready.records u) (fun i hi => (ready.rowFit.labels i hi).2) teamNum
    (ready.fit u) ready.teams linkEq lit wc cr (fun v => load (Fin.cast ready.teams.symm v))
  simpa only [frame,Wiring.transferFrame,←ready.teams] using bounds


end TeamContraction

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock RoutingISA.Transmission
open Routing PackedHistoryCircuit TeamScales Packing _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical Finset
open RoutingISA.CompactMachine CellMacro.Generator
open scoped BigOperators Classical
set_option maxRecDepth 5500
set_option maxHeartbeats 1100000

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {args : Fin (R+1) → UnitAddresses} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {ar : CubeArena.Layout} (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun u => (B u).start))
    (u : Fin (R+1))
local notation3 (prettyPrint := false) "vst(" i ")" => PinStart.visits id (fun k => (B k).start) (a i)
local notation3 (prettyPrint := false) "pins" => (B u).pins
local notation3 (prettyPrint := false) "mac" => install SparseExterior.driver n (B u).start.routines
local notation3 (prettyPrint := false) "f" => G.transferFrame u (args u).header (args u).dst
local notation3 (prettyPrint := false) "F" => G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase

/-- Charge the actual chosen prefix, including its original pin substitution,
published demand array and group schedule, and the working route table produced
on this very exterior. Every private report later rejected by a tally check is
still covered by the same two length-only windows. -/
theorem early_on_joint_prefix {α ξ : ℝ} (bound : CoreAt α ξ n)
    {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {tab : TableLayout} {row : ℕ → TableRow} {guess : Fin (R+1) → ℕ → Bool}
    (ready : SharedRoutePrepared G pin ext wire dir pp lp owner origin stride tab row pub
      (fun v => (vst(v)).profile.val.2.2) (fun v => (args v).dst) (fun v => (args v).ibase)
      (fun v => (args v).hbase) (fun v => (args v).starbase) guess)
    (profile : (Fin (B u).start.guessWidth → Bool) ≃ Returns (withStartup pinGeometry)
      (pub u) mac (reg u) (processorMemory F w))
    (spelling : ∀ b, (profile b).val.1.flatMap TeamRAM.Event.choices=List.ofFn b)
    (geometry count sites : ℕ)
    (paid : traceCost (profile (a u).1).val.1 ≤ jointBudget count w+(f).readTicks+2+
      (pinSetup.slots+17*((f).processors*(f).literal)+1)+geometry)
    (directory : Returns (.seq PrivatePlacement.program Directory.ISA.program) (pub u) mac
      (profile (a u).1).val.2.1 (profile (a u).1).val.2.2)
    (scan : traceCost directory.val.1 ≤ deliveryScanTicks dir.entries (R+1) sites)
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)} {pass : Prop}
    (scheduled : ℕ) (layout : Pins.Layout)
    (clocked : PublicSchedule ar dir pp lp owner decl group layout (pub u) mac directory.val.2.1 directory.val.2.2
      scheduled pass)
    (header : (args u).header=wire.header) (teamNum : (f).teams=tab.teams)
    (linkEq : link=TeamScales.link ξ (R+1) n) (lit : G.program.length+t ≤ literal α n)
    (wc : w≤count) (countFit : count≤r)
    (load : ∀ v : Fin (R+1), (∑ i ∈ range tab.count, endpointWidth (row i) v.val) ≤
      3*r*literal α n+exterior ξ r n/256)
    (budget : PhaseCharges)
    (coreRoom : 2048*(exterior ξ r n+(R+1+1)^3+tab.count+r+1) ≤ budget.core)
    (beforeRoom : geometry+beforeDirectory (R+1) sites dir.entries+
      scheduled ≤ budget.before) :
    (B u).used+traceCost (pins (a u).1).val.1+traceCost (vst(u)).profile.val.1+traceCost (vst(u)).routing.val.1 ≤
      budget.core+budget.before := by
  have boot := (B u).boot
  rw [siteLibrary_installed SparseExterior.driver n] at boot
  have front := profile_route_visit_charge f boot (B u).stable (B u).positive pins (fun b => ((B u).outputs b).1)
    profile spelling (a u).1 geometry count (R+1) sites ar dir layout _ paid directory scan clocked
    (vst(u)).profile (vst(u)).routing tab row ready.allocated ready.ordered ready.rowFit (ready.base u) (ready.fields u)
    (ready.records u) (header ▸ ready.frame u) (header ▸ ready.fit u) teamNum
    (fun i j => header ▸ ready.capacity u i j) (ready.written u).route
  obtain ⟨mt,image,time⟩ := front
  have core := ready.core_at bound u count mt image linkEq lit wc countFit load
  rw [header] at time
  exact time.trans (Nat.add_le_add (core.trans coreRoom) beforeRoom)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOwnedVisitReconstruction

/-! # Chronological readback of a rebuilt signed preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube

variable {w dim b h K s : ℕ} (id : TableEntry dim b h K s → ℕ)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {start : Bank w} {initial : Memory w}

/-- Replaying a fitted public schedule, the original routed RAM and the
owned reconstruction returns exactly the seven physical visits, including
their complete intermediate register files and memories. -/
theorem visits_rebuilt (sched : Returns (schedule dim K h) pub mac start initial)
    (empty : sched.val.1.flatMap TeamRAM.Event.choices=[])
    (r : Returns route pub mac sched.val.2.1 sched.val.2.2)
    (c : Returns (CubeConstants.install id) pub mac r.val.2.1 r.val.2.2)
    (o : Returns (TeamRows.ownedGroups dim b h K s) pub mac c.val.2.1 c.val.2.2)
    (tail : LocalTail pub mac o.val.2.1 o.val.2.2) :
    (visitsEquiv id pub mac start initial).symm
      ((fixedScheduleEquiv id sched empty) ⟨r,(inputCut id pub mac c).symm ⟨o,tail⟩⟩) =
      ⟨sched,r,c,o,tail.1,tail.2.1,tail.2.2⟩ := by
  apply (visitsEquiv id pub mac start initial).injective
  rw [Equiv.apply_symm_apply]
  rfl

/-- The projected route and owned-run state omit the dependent type of the
following reports. They suffice for transporting the public scanner receipts. -/
theorem visits_rebuilt_observation (sched : Returns (schedule dim K h) pub mac start initial)
    (empty : sched.val.1.flatMap TeamRAM.Event.choices=[])
    (r : Returns route pub mac sched.val.2.1 sched.val.2.2)
    (c : Returns (CubeConstants.install id) pub mac r.val.2.1 r.val.2.2)
    (o : Returns (TeamRows.ownedGroups dim b h K s) pub mac c.val.2.1 c.val.2.2)
    (tail : LocalTail pub mac o.val.2.1 o.val.2.2) :
    let full := (fixedScheduleEquiv id sched empty) ⟨r,(inputCut id pub mac c).symm ⟨o,tail⟩⟩
    let vis := (visitsEquiv id pub mac start initial).symm full
    (vis.routing.val,vis.constants.val,vis.owned.val)=(r.val,c.val,o.val) :=
  congrArg (fun v : Visits id pub mac start initial => (v.routing.val,v.constants.val,v.owned.val))
    (visits_rebuilt id sched empty r c o tail)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
