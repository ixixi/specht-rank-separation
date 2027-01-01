module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0489
public import OAI.Computability.BorderVNP.PlaneProof.S0373
public import OAI.Computability.BorderVNP.PlaneProof.S0493
public import OAI.Computability.BorderVNP.PlaneProof.S0491B
public import OAI.Computability.BorderVNP.PlaneProof.S0396
public import OAI.Computability.BorderVNP.PlaneProof.S0389
public import OAI.Computability.BorderVNP.PlaneProof.S0148
public import OAI.Computability.BorderVNP.PlaneProof.S0493B
public import OAI.Computability.BorderVNP.PlaneProof.S0225
public import OAI.Computability.BorderVNP.PlaneProof.S0293
public import OAI.Computability.BorderVNP.PlaneProof.S0316

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNamedOutput

/-! # Full tape readback on the actual named inner histogram -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows
open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes) (base : Format)
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (edgeRect : ∀ i : Fin b, E (i.val+1) = edgeCapacity e (k*E i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w) (hm : 0 < m)
local notation3 (prettyPrint := false) "fmt" j => ProgramSchemas.inner src last high k E np w base j
local notation3 (prettyPrint := false) "geo" j => src.StatePins last high V E w j
local notation3 (prettyPrint := false) "pins" j => Format.Output (fmt j) (geo j) (V j) w w
variable (seeds : ∀ i : Fin b, ProgramSchemas.Seeds src last high i → ℕ) (number : e.Entry → ℕ)
    (bound : ℕ → ℕ) (widths : (PortTable.mk np leaf header).Widths bits w)
    (positive : ∀ i : Fin b, 0 < bound i.val)
    (growth : ∀ i : Fin b, loadMultiplier e*(src.pattern i).record*k*bound i.val ≤ bound (i.val+1))
    (word : ∀ i : Fin b, 2*bound (i.val+1) < 2^w)
    (hookRoom : ∀ i : Fin b, HookTape.sourceRoom e (0,false)
      (loadMultiplier e*(src.pattern i).record*k*bound i.val)
      ((measured_population_cap (I := Cube D) (B := (src.pattern i).bins.Bin) e H).choose*
        ((src.pattern i).record*k*bound i.val)) < 2^w)
local notation3 (prettyPrint := false) "at₀" => NamedState.Admissible (src.NamedGood last high V E w cap keep) 0
local notation3 (prettyPrint := false) "frames" => steps r base header leaf rect edgeRect fits hm

include widths positive growth word hookRoom in
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4500 in
/-- Executing the fixed flat inner circuit on the genuine histogram returns
the complete geometry, widths and frozen chronology of the original replay. -/
theorem flat_read (flat : Fin (k^b) → at₀) (prior : ∀ i, Site.Programs (flat i).val.placed.pack.layout)
    (x : Fin (k^b) × (pins 0) → Bool)
    (start : ∀ i, Read header leaf bound 0 (fmt 0) (flat i) (prior i) (fun z => x (i,z)))
    (q : r.program.Hist flat) :
    let codec := r.program.codec r.fits
    let nested := nestedPrivatePrograms (fun z : at₀ => z.val.placed.pack) b flat prior
    let state := (flatChoice r.program.system flat).term q
    let replay := r.program.replayPrivatePrograms r.saveNames (r.privateSiteRows leaf seeds) number
      b le_rfl (leavesEquiv k _ b flat) nested q
    Read header leaf bound b (fmt b) state replay
      (fun z => (flatEpoch frames).eval (Sum.elim x (flatWord codec flat q)) (.inl z)) := by
  let read j := Read (path := src) (keep := keep) (last := last) (high := high) (cap := cap)
    (V := V) (E := E) (w := w) (Extra := Extra) header leaf bound j (fmt j)
  apply r.program.private_flat_output r.saveNames (r.privateSiteRows leaf seeds) number
    (r.program.codec r.fits) frames read _ flat prior x start q
  intro i c q prior y previous
  apply steps_read_of_node r base header leaf rect edgeRect fits hm seeds number bound i c q prior y
  exact node_read r i (fmt i.val) header leaf rect edgeRect fits hm c q prior y seeds number bound previous
    widths positive growth word (hookRoom i)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteCompletedPreparation

/-! # Joint route preparation from completed native schedules -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical PackedHistoryCircuit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
variable {frame : ℕ} {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}
local notation "entries" => List.length (D.directory pp lp)
local notation "sharedLayout" => ar.sharedRows frame (Fin.val (Prod.fst decl)) (List.length (D.directory pp lp))
local notation "tab" => ar.table frame (List.length (D.directory pp lp)+ar.header.d.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "PF" => fun u => G.processorFields u pin ext (ib u) (hb u) (sb u)
local notation "BF" => fun u => G.transferFrame u wire.header (dst u)

/-- The native pre-scheduler certificate and the actual source words required by both
directions of the transmission theorem. All writer-entry fields come from the recovered histories. -/
theorem SharedRoutePrepared.of_complete_schedules
    (H : ∀ u, WriterHistory ar.n (Tally.selectorWidth ar.n ar.K ar.h) (pub u) (mac u)
      (startReg u) (initial u) (log u) (endReg u) (final u))
    (done : ∀ u, ReturnedWriters ar D pp lp owner decl group ((PL) u) (H u))
    (teamCount : R+1 = ar.teams) (enough : 2 < ar.teams) (widths : wire.width = tableWidth tab row teamCount)
    (space : entries+ar.header.d.choose 2 ≤ ar.maxRows) (arenaFit : ar.stop < 2^w) (rowFit : (tab).RowsFit w row)
    (capacity : ∀ u x y, wire.header+legLoad enough ((tab).widthMatrix row) x y+
      legLoad enough ((tab).widthMatrix row) y x ≤ ((BF) u).capacity)
    (low : frame+112 ≤ ar.header.header) (base : ∀ u, (pub u 0).val = frame)
    (pointers : ∀ u, TablePointers tab (readings (initial u)))
    (sources : ∀ u, ProfileRouteInputs ((PF) u) ((BF) u) (pub u) (guess u) (initial u))
    (inputRoom : ∀ u, ((PF) u).header.length ≤ frame)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+((PL) u).count ≤ ar.header.header)
    (frameFit : ∀ u, ((BF) u).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (width : I → ℕ)
    (placement : Packing.Directory.BankPlacement D pp lp I cell id width) (bounds : D.DestinationBounds)
    (slabs : ∀ c, Packing.Directory.DataSlabs.size cell width c ≤ ar.cellStride)
    (processors : D.processors = r) (literal : D.literal = G.program.length+t) :
    SharedRoutePrepared G pin ext wire D pp lp owner ar.cellBank ar.cellStride tab row pub final dst ib hb sb guess ∧
      ∀ u, Runs (pub u) (mac u) (scheduleGroups ar.n (Tally.selectorWidth ar.n ar.K ar.h))
        (startReg u) (initial u) (log u) (endReg u) (final u) ∧
        (sharedLayout).Emitted (readings (H u).sharedInput) (readings (final u)) ∧
        (sharedLayout).Fits w (readings (H u).sharedInput) ∧
        SymbolFrame sharedLayout (readings (H u).sharedInput) ar.header.blocks ar.K ar.h decl group := by
  have atWriter (u : Fin (R+1)) :
      (sharedLayout).Fields (readings (H u).sharedInput) ∧ (sharedLayout).Fits w (readings (H u).sharedInput) ∧
      SymbolFrame sharedLayout (readings (H u).sharedInput) ar.header.blocks ar.K ar.h decl group := by
    have eqn := (H u).dataImage (done u).emission.demand.ready
    rw [eqn,← base u]
    exact ⟨(done u).emission.sharedFields,(done u).emission.sharedFit,(done u).emission.symbols⟩
  obtain ⟨ready,rs⟩ := SharedRoutePrepared.of_scheduled_writers H (fun u => (done u).emission.demand)
    teamCount enough widths space arenaFit rowFit capacity low base (fun u => (done u).low) pointers sources inputRoom subRoom
    frameFit (fun u => (atWriter u).1) (fun u => (atWriter u).2.1) (fun u => (atWriter u).2.2)
    (fun u => (done u).emission.pinLayout) cell id width placement bounds slabs processors literal
  exact ⟨ready,fun u => ⟨(rs u).1,(rs u).2,(atWriter u).2⟩⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteScheduledGuard

/-! # The actual checked-budget subtrace of the returned group program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open BorderVNP.Cube VPVNP.BurstRAM

variable {w n bits : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}

/-- The physical check runs on the same RAM that the group prefix returns. Its event
stream is a genuine chronological suffix of the group's public event stream. -/
theorem groupPrefix_budget_return (run : Runs pub mac (LocalRow.groupPrefix n bits) r m es t mt) :
    ∃ prior tail u, es = prior++tail ∧ Runs pub mac TeamBudget.check u mt tail t mt := by
  let first := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
    CubeHeaderInstall.install n bits,HeaderDecode.program,CubeLengths.minimum]
  change Runs pub mac (.block (first++[GroupWeights.checkedSchedule])) r m es t mt at run
  obtain ⟨v,mv,fs,gs,h,_,group⟩ := Runs.seq_iff.mp
    ((Runs.block_append_iff (List.cons_ne_nil _ _ : first ≠ []) (by decide : [GroupWeights.checkedSchedule] ≠ [])).mp run)
  obtain ⟨u,mu,ds,hs,k,_,guard⟩ := Runs.seq_iff.mp group
  have back := guard.memory_eq_of_storeFree (by decide)
  subst mu
  exact ⟨fs++ds,hs,u,by rw [h,k,List.append_assoc],guard⟩

/-- The actual group, capacity check and directory continuation within a return of the entire schedule. -/
theorem WriterHistory.groupBudget (H : WriterHistory n bits pub mac r m es t mt) :
    ∃ v mv first rest u prior guard,
      H.prefixTrace = first++rest ∧ Runs pub mac (LocalRow.groupPrefix n bits) r m first v mv ∧
      first = prior++guard ∧ Runs pub mac TeamBudget.check u mv guard v mv ∧
      Runs pub mac (.seq CellBanks.install PairDirectory.directory) v mv rest H.dataRegs H.dataInput := by
  let ps := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
    CubeHeaderInstall.install n bits,HeaderDecode.program,CubeLengths.minimum,GroupWeights.checkedSchedule]
  have split : Runs pub mac (.block (ps++[CellBanks.install,PairDirectory.directory])) r m H.prefixTrace H.dataRegs H.dataInput :=
    H.prefixRun
  obtain ⟨v,mv,fs,gs,whole,first,tail⟩ := Runs.seq_iff.mp
    ((Runs.block_append_iff (List.cons_ne_nil _ _ : ps ≠ []) (by decide : [CellBanks.install,PairDirectory.directory] ≠ [])).mp split)
  obtain ⟨prev,guard,u,sub,pass⟩ := groupPrefix_budget_return (n := n) (bits := bits) first
  exact ⟨v,mv,fs,gs,u,prev,guard,whole,first,sub,pass,tail⟩

/-- Numeric room and the physical frame of the guard on the actual post-assignment memory. -/
theorem scheduled_budget_frame {l : GroupWeights.Layout} {team : TeamNative.Layout} {X : ℕ}
    {orig : ℕ → ℕ} (checked : GroupWeights.CheckedFrame l team orig w X)
    (assigned : GroupWeights.ScheduleResult l team orig (readings mt)) (base : (pub 0).val = l.frame) :
    let budget : TeamBudget.Layout := ⟨team.r+1,X,team.totals⟩
    budget.Fields (readings pub 0) (readings mt) ∧ budget.Fits (readings pub 0) w := by
  intro budget
  change budget.Fields (pub 0).val (readings mt) ∧ budget.Fits (pub 0).val w
  rw [base]
  have keep (j : ℕ) (hj : j ∈ [1,31,76]) : readings mt (l.frame+j) = orig (l.frame+j) :=
    assigned.other _ (checked.keepBudget j hj).1 (checked.keepBudget j hj).2.1 (checked.keepBudget j hj).2.2
  exact ⟨⟨(keep 1 (by decide)).trans checked.budgetFields.teams,(keep 31 (by decide)).trans checked.budgetFields.X₀,
    (keep 76 (by decide)).trans checked.budgetFields.totals⟩,checked.budgetFits⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteExteriorOwners

/-! # Canonical owner tables across arbitrary exterior and team indices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube LocalRow CubeArena CubeHeaderInstall Crossing Physical MeanChoice LabelIndex

/-- The native public prefix on every indexed exterior/team input computes one common group and cell assignment
from the actual compacted network. All label and demand words and their table bases
are read from the corresponding native histories. -/
theorem packed_exterior_owners {R w D : ℕ} {T : Type*} (team : T → Fin (R+1)) (ref : T) (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    (pub : T → Arg → Word w) (mac : T → TeamOpcode.Macros w 8)
    (banks afterLabels : T → Bank w) (mem selected : T → Memory w)
    (trace : T → List (TeamRAM.Event w)) (final : T → ℕ → ℕ)
    (f : T → BroadcastFrame) (old : T → Fin 81 → Word w)
    (fresh profile gates outputs bits off ell : ℕ) (raw : List Bool)
    (pins : ∀ u, BootPins (pub u) (f u) (jointFields (a.extension (old u)) fresh profile gates outputs bits off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw (mem u))
    (fit : ∀ u, LabelPrefixFits (pub u 0).val w (readings (mem u)))
    (labelRun : ∀ u, Runs (pub u) (mac u) (.seq LabelIndex.directoryProgram NativeIntervals.prepare)
      (banks u) (mem u) (trace u) (afterLabels u) (selected u))
    (count : ∀ u, readings (mem u) ((pub u 0).val+11)=a.cells) (room : a.stop < 2^w)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) (axes : a.header.a=a.n+1) (positive : 0 < a.header.d)
    {P : Type*} {pinWidth : P → ℕ} (N : Network D P pinWidth) (cell : N.Site → Fin a.cells)
    {A : Type*} [Fintype A] (recv : A → Fin a.cells) (width : A → ℕ) :
    let dir := fun u => LabelIndex.layout (pub u 0).val (readings (mem u))
    let cells := fun u => finCongr ((count u).symm : a.cells=(dir u).cells)
    let input := fun u => powerHeaderImage a (f u).dst (readings (selected u))
    let group := fun u (g : Fin a.header.d) => TeamNative.owner R ((weightLayout a frame axis.val).weight (input u)) g.val
    let owner := fun u => a.receivingOwner frame axis R (input u)
    ∀ (edges : ∀ u, N.CrossingEdge cell ↪ Fin (dir u).cableCount) (data : ∀ u, A ↪ Fin (dir u).deliveryCount),
      (∀ u, RowPlacement (networkRows N cell recv width) (fromTables (dir u) (readings (mem u)) (fit u).endpoints)
        (cells u) ((edges u).sumMap (data u))) →
      (∀ u, NativeEntry a frame controls axis R (input u) (readings (mem u)) (final u)) →
      (∀ u, DirectorySources a frame controls axis (fun m => a.ScannerWords frame (team u).val axis.val
        (fun g => (group u g).val) (readings (pub u)) m rows) w (final u)) →
      ∀ u, group u=group ref ∧ ∀ c < a.cells, owner u c=owner ref c := by
  intro dir cells input group owner edges data place native sources
  obtain ⟨_,lab,grp,own,pair,host,rec,stop⟩ := a.writer_order
  obtain ⟨_,labelsEnd,startData,dataEnd,widthBase⟩ := arena_label_arrays a
  have powEnd : a.powerBase+a.n+1=a.groupWeights := by simp only [CubeArena.Layout.groupWeights,Nat.add_assoc]
  have alph : a.alphabet ≤ a.alphabet^2 := by
    rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos positive _)
  have f48 (u : T) := (pins u).arenaOperand a (old u) fresh profile gates outputs bits off ell
    (k:=48) (value:=a.publicBase) rfl (by omega)
  have f51 (u : T) := (pins u).arenaOperand a (old u) fresh profile gates outputs bits off ell
    (k:=51) (value:=a.demands) rfl (by omega)
  have f56 (u : T) := (pins u).arenaOperand a (old u) fresh profile gates outputs bits off ell
    (k:=56) (value:=a.alphabet) rfl (by omega)
  have f57 (u : T) := (pins u).arenaOperand a (old u) fresh profile gates outputs bits off ell
    (k:=57) (value:=a.widthBase) rfl (by omega)
  have asc {k l : ℕ} (h : k=l) : (List.finRange l).map (finCongr h).symm=List.finRange k := by
    subst l; simp
  have same := GroupWeights.common_selected_words N cell recv width pub mac banks mem selected trace afterLabels labelRun fit
    (a.alphabet-1) (List.finRange a.cells) cells edges data place (fun u => asc _) (fun u => congrArg (·-1) (f56 u)) (fun u => by
      change (dir u).data+(dir u).cells ≤ readings (mem u) ((pub u 0).val+57)
      have d51 : (dir u).data=a.demands := f51 u
      have d11 : (dir u).cells=a.cells := count u
      have d57 : readings (mem u) ((pub u 0).val+57)=a.widthBase := f57 u
      rw [d51,d11,d57]; exact dataEnd)
  apply native_exterior_owners team ref a frame controls axis (fun u => (f u).dst) (fun u => readings (selected u))
    (fun u => readings (mem u)) final (fun u => readings (pub u)) rows axes positive native sources
  intro u c hc
  have word := same u ref ⟨c,hc⟩
  change readings (selected u) (readings (mem u) ((pub u 0).val+48)+c) =
      readings (selected ref) (readings (mem ref) ((pub ref 0).val+48)+c) ∧
      readings (selected u) ((dir u).data+c)=readings (selected ref) ((dir ref).data+c) at word
  have label (t : T) : readings (mem t) ((pub t 0).val+48)=a.publicBase := f48 t
  have demand (t : T) : (dir t).data=a.demands := f51 t
  rwa [label,label,demand,demand] at word

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteProfileSlottedNetwork

/-! # Genuine seven-word receiving slots on a finite candidate's selected network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open PackedHistoryCircuit Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank
open scoped Classical

private theorem private_size_le {C E : ℕ} {A : Type*} [Fintype A] (sc : A → Fin C) (sw : A → ℕ)
    (old : Fin E → Fin C) (gap desc : ℕ) (c : Fin C) :
    DataSlabs.size (Sum.elim (Sum.elim sc id) old)
      (Sum.elim (Sum.elim sw (fun _ : Fin C => gap)) (fun _ : Fin E => desc)) c ≤
        DataSlabs.size sc sw c+gap+E*desc := by
  let cell := Sum.elim sc (id : Fin C → Fin C)
  let width := Sum.elim sw (fun _ : Fin C => gap)
  change DataSlabs.size (Sum.elim cell old) (Sum.elim width (fun _ => desc)) c ≤ _
  rw [←reservedSize sc sw gap c]
  change (∑ i : (A ⊕ Fin C) ⊕ Fin E, if Sum.elim cell old i = c then Sum.elim width (fun _ => desc) i else 0) ≤ _
  rw [Fintype.sum_sum_type]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : Fin E, desc := Finset.sum_le_sum fun i _ => by
      simp only [Sum.elim_inr]
      by_cases h : old i = c <;> simp [h]
    _ = E*desc := by simp

variable {R r lit link inner n w o nt ng : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (L : Routing.WireLayout (R+1) r link) (u : Fin (R+1))
variable (ext : Exterior R r link → Bool) (bank : Bank w)
variable (lib : Fin 8 → TeamSite.Macro Q Γ nt ng) (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
/-- At a reached finite profile, derive all writer operands from actual network
representation, geometry output and native private placement. The slot model includes
the report gap and every retained original private description. -/
noncomputable def FrontReceipt.slottedNetwork {D s p depth k b : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {σ : Type*} [Fintype σ] (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (N : Network D P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c, (F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ t, bits (live t)=dir.block)
    (other : Arg → Word w) (extra : Fin 81 → Word w) (start pinClock fresh origin gap : ℕ)
    (headerBits : List Bool) (words : Fin o → ℕ) :
    let A := ProfileArena.arena G L ([] : List (Word w))
    let B := ProfileArena.operands G L ([] : List (Word w)) extra Fin.elim0 start u
    let pub := B.bank (core (withDemandBase (task.routeBank A.frame other) A.next) origin task.cube.cables task.cube.cells)
    let fields := G.processorFields u Fin.elim0 ext A.ibase A.hbase A.dense
    let pl := privateLayout A.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
    let lo := (bases origin task.cube.cables task.cube.cells dir.entries).livePairs
    let sc := Sum.elim (fun x : SuppliedWord N cell => x.1) (id : Fin task.cube.cells → Fin task.cube.cells)
    let sw := Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
    let si := reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)
    B.Fits w → A.next ≤ fresh → A.next ≤ origin → A.next < 2^w → task.cube.stop < 2^w →
    (extra 41).val=task.cube.hostDirectory → A.next+7*dir.candidates ≤ task.cube.header.header →
    dir.teams=R+1 → dir.processors=r → dir.literal=G.program.length+lit → 0<dir.fields →
    dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) → dir.DestinationBounds →
    (∀ c, suppliedSize N cell c+gap+dir.entries*dir.description ≤ task.cube.cellStride) →
    ∀ (z : Returns profileFront pub (TeamSiteEvents.macros lib fuel) bank (processorMemory fields w)),
      FrontReceipt G u ext A.ibase A.hbase A.dense L.header A.broadcastBase pub bank lib ret fuel z A.copied extra
        headerBits pinClock fresh origin words →
      Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings z.val.2.2) →
      pl.Fits w (readings z.val.2.2) →
      ∀ mid : Memory w, pl.Image (readings z.val.2.2) dir.entries (readings mid) →
      SlottedWriter task.cube dir (ISA.placement (readings mid) pl.raw) (ISA.placement (readings mid) lo)
        B.layout pub mid A.next (Sum.elim sc (cell ∘ original)) (numbered si)
        (Sum.elim sw (fun _ => dir.description)) := by
  intro A B pub fields pl lo sc sw si fits freshLo originLo nextFit cubeFit host rawRoom dt dp dl active
    tail bound cap z receipt img fit mid place
  have pointers := receipt.slotted_frame G L u ext bank lib ret fuel task dir other extra start pinClock
    fresh origin gap headerBits words fits freshLo originLo nextFit cubeFit host z mid place
  have placed := img.networkPlacement N cell aux siteID edgeID portID F net ids wireFit dir original live liveWidth
    A.frame origin gap (readings z.val.2.2) (readings mid) place fit
  have sep := task.cube.separated
  have headLow : task.cube.header.header ≤ task.cube.packetEnd := by
    unfold CubeArena.Layout.packetEnd CubeHeaderInstall.bankStop CubeHeaderInstall.Inputs.packetBase; omega
  have upto : A.next ≤ task.cube.pairBase := by omega
  have ht : B.layout.stride=A.stride := by
    dsimp only [B,ProfileArena.operands,operandsAtSite,Wiring.pinLayout,A,ProfileArena.arena,Pins.Layout.stride,
      Pins.Layout.offset,StartupArena.stride]
    omega
  have lower : A.frame+112 ≤ A.next := by
    dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]; omega
  refine ⟨pointers.1,pointers.2.2,?_,?_,dt,active,tail,Nat.zero_lt_succ _,dp,dl,?_,?_,placed,bound,?_⟩
  · have base : (pub 0).val=A.frame := B.frameBase_word _ fits
    rw [base]; exact lower
  · have len := dir.directory_length_le (ISA.placement (readings mid) pl.raw) (ISA.placement (readings mid) lo)
    omega
  · rw [ht]; exact (show r*A.stride ≤ A.next by change A.frame ≤ A.next; omega).trans upto
  · change A.ibase+A.count ≤ task.cube.pairBase
    exact (show A.ibase+A.count ≤ A.next by unfold StartupArena.next StartupArena.hbase; omega).trans upto
  · intro c
    apply (private_size_le _ _ _ gap dir.description c).trans
    simpa only [dataSlabs_size] using cap c

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorScalarReportDirectory

/-! # Native finite matrices at the allocated owned cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation DiagonalResidueRAM

/-- The true scalar report start and receiving banks at the output of the
control publisher, including any unused global cell reservations. -/
structure Directory {w : ℕ} (pub : Arg → Word w) (m : Memory w) (pre : BeforeTasks) (banks : CellBanks.Layout)
    (ctl : CellControlRows.Layout) (source : ℕ → ℕ) (scalars digits : ℕ) : Prop where
  start : Start pub m (allocatedLayout pre ctl.frame ctl.control scalars digits) (controlRows ctl source scalars digits)
  inBank : ∀ i : Fin (controlRows ctl source scalars digits).length, (controlRows ctl source scalars digits)[i].InBank banks
  cells : banks.cells ≤ pre.bound.cells
  before : banks.bankStart+banks.cells*banks.stride ≤ pre.start

variable {w scalars digits : ℕ} {pub : Arg → Word w} {m : Memory w} {pre : BeforeTasks} {banks : CellBanks.Layout}
variable {ctl : CellControlRows.Layout} {source : ℕ → ℕ} {s : Bank w} {mac : TeamOpcode.Macros w 8}
variable (d : Directory pub m pre banks ctl source scalars digits) (F : Type*) [Fintype F] (fields : scalars=Fintype.card F)
local notation "rows" => controlRows ctl source scalars digits
local notation "hist" => Returns prepareReports pub mac s m

/-- All native finite report returns are the actual chronological bit-major
matrices. Each returned cell records the exact public tail length, both cleared
counters, and the bit at every allocated scalar address. -/
theorem Directory.matrix_returns :
    let E := d.start.matrixEquiv mac s F fields
    (∀ x : hist, let values := E.symm x
      TraceOK x.val.1 ((TaskReadback.matrixEquiv F digits (rows) (d.start.bit_length F fields)) values).val x.val.1.length ∧
        traceCost x.val.1 ≤ setup.slots+ticks (rows) ∧
        ∀ i : Fin (rows).length,
          ((rebit (rows) (x.val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits = FiniteScalarRounds.stream F (values i)) ∧
    (∀ (x : hist) (i : Fin (rows).length), let mt := readings x.val.2.2
      let r := rows[i]
      mt (pre.tailWidths+r.number)=digits*Fintype.card F ∧ mt (pre.counters+2*r.number)=0 ∧
        mt (pre.counters+2*r.number+1)=0 ∧
          ∀ v k, mt (r.start+(finProdFinEquiv (k,v)).val)=((E.symm x) i v k).toNat) := by
  intro E
  constructor
  · intro x values
    have result := d.start.matrixEquiv_spec mac s F fields values
    have he : d.start.matrixEquiv mac s F fields values=x := Equiv.apply_symm_apply E x
    simp only [he] at result
    exact ⟨result.1,result.2.1,fun i => d.start.matrixEquiv_recover mac s F fields x i⟩
  · exact control_matrix_readback d.start d.inBank d.cells d.before F fields

include d

/-- An arbitrary report return retains the whole primary, geometry and owner
region below the receiving banks, including owners of other teams. -/
theorem Directory.low (x : hist) (a : ℕ) (ha : a < banks.bankStart) :
    readings x.val.2.2 a=readings m a := control_matrix_low d.start d.inBank d.before x a ha

/-- The six native header words and every later reserved directory word survive
the scalar report return. -/
theorem Directory.directory_word (x : hist) (a : ℕ) (ha : pre.four ≤ a) :
    readings x.val.2.2 a=readings m a := control_matrix_directory d.start d.inBank d.cells d.before x a ha

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end
