module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0465
public import OAI.Computability.BorderVNP.PlaneProof.S0243
public import OAI.Computability.BorderVNP.PlaneProof.S0409B
public import OAI.Computability.BorderVNP.PlaneProof.S0468
public import OAI.Computability.BorderVNP.PlaneProof.S0466B
public import OAI.Computability.BorderVNP.PlaneProof.S0453B
public import OAI.Computability.BorderVNP.PlaneProof.S0423
public import OAI.Computability.BorderVNP.PlaneProof.S0447B
public import OAI.Computability.BorderVNP.PlaneProof.S0422
public import OAI.Computability.BorderVNP.PlaneProof.S0150
public import OAI.Computability.BorderVNP.PlaneProof.S0253
public import OAI.Computability.BorderVNP.PlaneProof.S0460

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalJoinedPrivateBank

/-! # The private bits and checked observations of the physically owned cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.JoinedCells

open VPVNP.BurstRAM TeamContraction CellDispatch CellMacro.Generator CellSparse
open scoped BigOperators Classical

variable {teams w n : ℕ} {gen : Fragment IO} {Prefix : Fin teams → Type}
    {pub : Fin teams → Arg → Word w} {mem : ∀ u, Prefix u → Memory w}
    {rows : ∀ u a, GeneratedCells gen n (pub u) (mem u a)} {pre : ∀ u, Prefix u}
    (J : JoinedCells pub mem rows pre)

/-- Identify the private bits of every issued native call with the actual
flat bank at the corresponding cell. The width includes both its internal
cables and the staged site words. -/
def bankEquiv {Cell : Type} (number : J.Cell ≃ Cell) (size : Cell → ℕ)
    (width : ∀ c, (J.cells c).privateWires = size (number c)) :
    J.Private ≃ ((c : Cell) → Fin (size c) → Bool) :=
  Equiv.piCongr number fun c => Equiv.arrowCongr (finCongr (width c)) (Equiv.refl Bool)

/-- Reading a transported bank digit gives the corresponding literal
private choice at its true cell and offset. -/
theorem bankEquiv_read {Cell : Type} (number : J.Cell ≃ Cell) (size : Cell → ℕ)
    (width : ∀ c, (J.cells c).privateWires = size (number c))
    (z : J.Private) (c : J.Cell) (i : Fin (J.cells c).privateWires) :
    J.bankEquiv number size width z (number c) (Fin.cast (width c) i) = z c i := by
  rw [bankEquiv,Equiv.piCongr_apply_apply]
  rfl

/-- The addressed physical word sequence presented to one signed sparse
checker, including the guessed private bank followed by the delivered
external data and its reported subtotals. -/
def bankAt (z : J.Private) (c : J.Cell) : ℕ → Bool :=
  lookup (List.ofFn (z c) ++ (J.cells c).external)

/-- Joint passing is exactly one successful guarded observation list
and truthful report for each actual cell. -/
theorem privateWeight_ne_zero_iff (free : ∀ c, (J.cells c).directory.SignFree) (z : J.Private) :
    J.privateWeight z ≠ 0 ↔ ∀ c, ∃ os, (J.cells c).directory.guardedObservations (J.bankAt z c) = some os ∧
      countsValid (J.bankAt z c) (J.cells c).directory.reportedCounts os := by
  unfold privateWeight
  rw [Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ,forall_const]
  apply forall_congr' fun c => ?_
  rw [(free c).weight_guarded]
  change (if _ then (1:ℤ) else 0) ≠ 0 ↔ _
  split_ifs with h <;> simp_all [bankAt]

/-- Every passing physical assignment has unit sign, regardless of the
field scalar identified by any one of its selected table positions. -/
theorem privateWeight_one (free : ∀ c, (J.cells c).directory.SignFree) (z : J.Private)
    (passed : J.privateWeight z ≠ 0) : J.privateWeight z = 1 := by
  have all := (J.privateWeight_ne_zero_iff free z).mp passed
  apply Finset.prod_eq_one
  intro c _
  exact ((free c).weight_guarded _).trans (ite_eq_left (all c))

end RoutingISA.Evaluator.JoinedCells

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveExteriorPrepare

/-! # The exterior and route cut on the original signed preparation program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Scatter Cube.Tally

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge) (L : WireLayout (R+1) r link)
variable (tab : TableLayout) (row : ℕ → TableRow) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
variable (guess : Fin (R+1) → ℕ → Bool) (g : SharedRows.Layout)
variable {axes groups blocks K h b symbols : ℕ} (decl : LengthDeclaration axes groups)
variable (fixed : Block (R+1)) (header : List Bool) (len : header.length = L.header)
variable (id : TableEntry axes b h K symbols → ℕ)

local notation "Input" => signedInputs id (TeamRows.ownedGroups axes b h K symbols)
local notation "Prepared" => prepareExpansion epochPlacement (scheduleGroups axes (selectorWidth axes K h)) Input
local notation "Domain" => HeaderExterior L header
set_option quotPrecheck false in
local notation "Raw" => {z : Symbols groups → List Bool // ∀ p, (z p).length = SharedRows.reserved blocks K h decl p}

/-- At a fixed source header, the complete joint signed preparation on every
physical exterior is equivalent to its shared row words and the remaining native
input builders on the unique routed exterior. All chronological branch and
post-route memory dependencies of the original signed program are retained. -/
noncomputable def exteriorPreparedEquiv {pin : Fin d → Bool} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {dst ib hb sb : Fin (R+1) → ℕ} {src : HeaderExterior L header → Fin (R+1) → ℕ → ℕ}
    {group : Fin groups → Fin (R+1)} {anchor : Fin (R+1)}
    (pub : Domain → Fin (R+1) → Arg → Word w) (mac : Domain → Fin (R+1) → TeamOpcode.Macros w 8)
    (bank : Domain → Fin (R+1) → Bank w) (mem : Domain → Fin (R+1) → Memory w)
    (schedule : ∀ x u, Returns (SignedPrep.schedule axes K h) (pub x u) (mac x u) (bank x u) (mem x u))
    (empty : ∀ x u, (schedule x u).val.1.flatMap TeamRAM.Event.choices = [])
    (initialized : ∀ x : Domain, SharedRoutePrepared G pin x.val L D pp lp owner origin stride tab row (pub x)
      (fun u => (schedule x u).val.2.2) dst ib hb sb guess)
    (copies : ∀ x : Domain, ReturnedHeaders G pin x.val L w)
    (emitted : ∀ x u, g.Emitted (src x u) (readings (schedule x u).val.2.2)) (fitted : ∀ x u, g.Fits w (src x u))
    (records : tab.records = g.records) (count : tab.count = g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length = g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : ∀ x, SymbolFrame g (src x anchor) blocks K h decl group) :
    let E := exteriorNativeRoutesEquiv G L tab row D pp lp guess g decl fixed header len pub mac
      (fun x u => (schedule x u).val.2.1) (fun x u => (schedule x u).val.2.2) initialized copies
      emitted fitted records count dataCount room frame
    (Σ x : Domain, ∀ u, Returns Prepared (pub x u) (mac x u) (bank x u) (mem x u)) ≃
      Σ z : Raw, let replay := E.symm z
        ∀ u, Returns Input (pub replay.1 u) (mac replay.1 u) (replay.2 u).val.2.1 (replay.2 u).val.2.2 := by
  intro E
  let routes (x : Domain) := ∀ u, Returns route (pub x u) (mac x u) (schedule x u).val.2.1 (schedule x u).val.2.2
  let rest (x : Domain) (z : routes x) := ∀ u, Returns Input (pub x u) (mac x u) (z u).val.2.1 (z u).val.2.2
  let cut := Equiv.sigmaCongrRight fun x : Domain => SignedPrep.jointRouteCut id (schedule x) (empty x)
  exact cut.trans ((Equiv.sigmaAssoc rest).symm.trans (Equiv.sigmaCongrLeft' E))

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRoutePreparedEntry

/-! # The checked group prefix and the genuine native transmission-data entry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open BorderVNP.Cube CubeHeaderInstall LocalRow CubeArena VPVNP.BurstRAM Transmission Packing.Directory

variable {w R X ticks width : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {s : Bank w} {m : Memory w} {ok : Prop}

/-- All five remaining operands for the cell and pair writers, measured at the raw directory publication. -/
structure DirectoryPointers (a : CubeArena.Layout) (frame controls : ℕ) (m : ℕ → ℕ) : Prop where
  host : m (frame+72)=a.hostDirectory
  pair : m (frame+91)=a.pairDirectory
  controlsAt : m (frame+92)=controls
  bank : m (controls+9)=a.cellBank
  stride : m (controls+10)=a.cellStride

/-- The two actual fixed public operands are read from the joint boot extension. The control
pointer and its two target words are supplied by the published geometry output. -/
theorem DirectoryPointers.of_boot (a : CubeArena.Layout) (old : Fin 81 → Word w)
    (fresh profile gates outputs bits off ell controls : ℕ) {f : BroadcastFrame} {raw : List Bool}
    (h : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs bits off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw m)
    (control : readings m ((pub 0).val+92)=controls ∧ readings m (controls+9)=a.cellBank ∧
      readings m (controls+10)=a.cellStride) (room : a.stop < 2^w) :
    DirectoryPointers a (pub 0).val controls (readings m) := by
  obtain ⟨_,_,_,_,pair,host,rec,stop⟩ := a.writer_order
  exact ⟨h.arenaOperand a old fresh profile gates outputs bits off ell rfl (by omega),
    h.arenaOperand a old fresh profile gates outputs bits off ell rfl (by omega),control.1,control.2.1,control.2.2⟩

/-- The two native directory runs preserve the reached schedule and its exact relation
to the original raw rows, including the physical receiving teams and absolute cell addresses. -/
structure NativeEntry (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1)) (R : ℕ)
    (input original after : ℕ → ℕ) : Prop where
  /-- Actual owner and label-pair images of an intermediate team schedule. -/
  image : ∃ scheduled, GroupWeights.ScheduleResult (weightLayout a frame axis.val) (teamLayout a R) input scheduled ∧
    DirectoryImage a frame controls axis R input scheduled after
  /-- Every protected raw demand and public scalar word comes from the original memory. -/
  low : ∀ j < a.header.header, after j=original j

/-- Both intermediate word memories of the physical directory installers, retaining
the verified property of the checked schedule's returned memory. -/
def DirectorySources (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    (P : (ℕ → ℕ) → Prop) (w : ℕ) (after : ℕ → ℕ) : Prop :=
  let banks := a.cellWriter frame controls axis
  let pairs := a.pairWriter frame
  ∃ scheduled cells : Memory w, P (readings scheduled) ∧
    readings cells=banks.written (readings scheduled) banks.cells ∧
    PairDirectory.Image pairs (readings cells) pairs.count after

/-- Compose the actual seven-stage checked grouping program with the two directory programs.
The nine-stage code is exactly the prefix executed by the signed evaluator. -/
theorem beforeWriters_test (a : CubeArena.Layout) (controls : ℕ) (axis : Fin (a.n+1)) (input : ℕ → ℕ) (P : (ℕ → ℕ) → Prop)
    (checked : GroupWeights.CheckedFrame (weightLayout a (pub 0).val axis.val) (teamLayout a R) input w X)
    (first : TestRun pub mac (groupPrefix a.n width) s m ticks ok (fun z =>
      GroupWeights.ScheduleResult (weightLayout a (pub 0).val axis.val) (teamLayout a R) input z.mem ∧
      P z.mem ∧ ∀ x < a.header.header, z.mem x=readings m x))
    (pointers : DirectoryPointers a (pub 0).val controls (readings m))
    (two : 2 ≤ a.header.d) (bank : 0 < Cube.Tally.bankWidth a.n a.b a.h a.K a.s)
    (low : (pub 0).val+112 ≤ a.header.header) (ctl : controls+10 < a.header.header) (room : a.stop < 2^w) :
    TestRun pub mac (.block (beforeWriters a.n width)) s m
      (ticks+((CellBanks.setup.slots+a.cells*15+1)+(30+(a.pairWriter (pub 0).val).count*(24+27*(a.n+1)))))
      ok (fun z => NativeEntry a (pub 0).val controls axis R input (readings m) z.mem ∧
        DirectorySources a (pub 0).val controls axis P w z.mem) := by
  let codes := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,CubeHeaderInstall.install a.n width,
    HeaderDecode.program,CubeLengths.minimum,GroupWeights.checkedSchedule]
  let tail := [CellBanks.install,PairDirectory.directory]
  let post := fun z : NatState => NativeEntry a (pub 0).val controls axis R input (readings m) z.mem
    ∧ DirectorySources a (pub 0).val controls axis P w z.mem
  have combined := first.seq (b:=Code.block tail) (ob:=True) (Q:=post) (fun t mt hs => by
    obtain ⟨schedule,property,keep⟩ := hs
    have fs := a.writer_fields (pub 0).val controls axis checked schedule low
      ((keep _ (by omega)).trans pointers.host) ((keep _ (by omega)).trans pointers.pair)
      ((keep _ (by omega)).trans pointers.controlsAt) ((keep _ (by omega)).trans pointers.bank)
      ((keep _ ctl).trans pointers.stride)
    have written := a.directoryPass_run (pub 0).val controls axis R pub mac t mt input schedule rfl fs.1 fs.2 two bank low ctl room
    obtain ⟨es,u,mu,run,cost,img⟩ := written
    obtain ⟨c,mc,_,_,_,rc,rp⟩ := Runs.seq_iff.mp run
    have cell := ((CellBanks.install_run pub mac (a.cellWriter (pub 0).val controls axis) t mt rfl fs.1
      (a.cellWriter_fits (pub 0).val controls axis (by omega) low ctl room)).asTest (by decide)).sound rc
    have im := img.pairRows
    have cm := cell.2
    change readings mc = _ at cm
    rw [← cm] at im
    have bounded : BoundedRun pub mac (.block tail) t mt _ post :=
      ⟨es,u,mu,run,cost,⟨⟨readings mt,schedule,img⟩,fun j hj => (img.beforeHeader j hj).trans (keep j hj)⟩,
        mt,mc,property,cm,im⟩
    exact bounded.asTest (by decide))
  change TestRun pub mac (.block (codes++tail)) s m _ ok post
  constructor
  · intro good
    obtain ⟨es,t,mt,run,cost,out⟩ := combined.complete ⟨good,trivial⟩
    exact ⟨es,t,mt,(Runs.block_append_iff (by simp [codes]) (by simp [tail])).mpr run,cost,out⟩
  · intro es t mt run
    obtain ⟨h,out⟩ := combined.sound ((Runs.block_append_iff (by simp) (by simp [tail])).mp run)
    exact ⟨h.1,out⟩

/-- The actual input state of any returning nine-stage prefix satisfies the native data compiler's
complete arithmetic and column specification. The same statement applies to the forward return. -/
theorem NativeEntry.demand (a : CubeArena.Layout) (controls : ℕ) (axis : Fin (a.n+1)) (input : ℕ → ℕ)
    (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (L : Pins.Layout) (slotted entry : Memory w) (base : ℕ)
    (native : NativeEntry a (pub 0).val controls axis R input
      (readings (Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp))) (readings entry))
    (pinFrame : Pins.Frame L (readings pub) (readings slotted))
    (pointers : readings slotted ((pub 0).val+8) = base ∧ readings slotted ((pub 0).val+12) = a.records ∧
      readings slotted ((pub 0).val+72) = a.hostDirectory)
    (low : (pub 0).val+112 ≤ base) (endRaw : base+(D.directory pp lp).length*7 ≤ a.header.header)
    (sameTeams : D.teams=L.teams) (fields : 0<D.fields) (tails : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (rows : (D.directory pp lp).length ≤ a.maxRows) (room : a.stop < 2^w)
    (teams : 0 < L.teams) (processors : D.processors = L.processors) (literal : D.literal = L.literal)
    (inputLow : L.processors*L.stride ≤ a.pairBase) (sub : L.ibase+L.count ≤ a.pairBase)
    {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {widths : I → ℕ}
    (place : BankPlacement D pp lp I cell id widths) (bound : D.DestinationBounds)
    (fitBank : ∀ c, DataSlabs.size cell widths c ≤ a.cellStride) :
    DemandInput a D pp lp (a.receivingOwner (pub 0).val axis R input) pub entry ∧
    (DataWriter.layout (readings pub) (readings entry)).pins=L := by
  obtain ⟨_,_,actual⟩ := native.image
  exact DemandInput.of_publication a L slotted entry base _ pinFrame pointers native.low actual.hostRows low endRaw
    sameTeams fields tails rows room teams processors literal inputLow sub place bound fitBank

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterRawArenaDelivery

/-! # Initializing the raw native traversal from the genuine delivered words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRowSources
open DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}

/-- The whole delivered row survives the actual constant installation on either owner,
without requiring its prefix or declaration to have passed any check. -/
theorem SharedWriters.raw_arena_views (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (team : Fin (R+1)) (template : Frame) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (banks : g.banks = ar.pairBase) (spacing : g.stride = ar.pairStride) :
    let hist := H team
    let frame := CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
    let idBase := CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s
    CubeConstants.Fits frame w (readings hist.pub 0) idBase id →
      CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2) →
      ∀ {es out mem}, Runs hist.pub hist.macros (CubeConstants.install id) hist.history.val.2.1 hist.history.val.2.2 es out mem →
        ar.RawViews (readings hist.pub 0) team.val decl.1.val (fun x => (group x).val) (f.receivedRows g group) mem := by
  intro hist frame idBase fit fields es out mem install p high owned
  let l := ar.scanner (readings hist.pub 0) team.val decl.1.val ar.rowSelectorBits
  have destination : (if high then group p.val.2 else group p.val.1) = team := by cases high <;> exact Fin.ext owned
  let base := if high then g.view p.val.2 p.val.1 else g.view p.val.1 p.val.2
  obtain ⟨_,_,_,lower,upper⟩ := writer.declaredRows symbols p
  have read : Resident (pairRegion g) hist.history.val.2.2 base (f.receivedRows g group p) := by
    change Resident _ (H team).history.val.2.2 _ _
    rw [←destination]
    cases high <;> first | exact lower | exact upper
  have arena : g.banks+g.stride*g.groups^2 ≤ frame.zeroAddr := by
    simpa only [banks,spacing,symbols.groups,frame,CubeConstants.inArena] using ar.orderedViews_before_tables
  have preserve x (hx : x ∈ pairRegion g) := TeamHistory.install_before hist frame idBase id fit fields install x (hx.2.trans_le arena)
  have region : Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d)) = pairRegion g := by
    simp only [l,CubeArena.Layout.scanner,pairRegion,banks,spacing,symbols.groups,pow_two]
  have pointer : l.view (key (oriented p high)) = base := by
    have shared : l.view (key (oriented p high)) = (TeamRowPrepare.Layout.ofShared g team.val).view (key (oriented p high)) := by
      simp only [l,CubeArena.Layout.scanner,TeamRowPrepare.Layout.view,TeamRowPrepare.Layout.ofShared,banks,spacing]
    rw [shared,TeamRowPrepare.Layout.ofShared_view,symbols.groups,(key_digits (oriented p high)).1,(key_digits (oriented p high)).2]
    cases high <;> rfl
  change Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) mem (l.view (key (oriented p high))) _
  rw [region,pointer]; exact read.congr preserve

/-- The raw directed rows yield the exact selector slices read by the native candidate loop. -/
theorem SharedWriters.raw_arena_prefixes (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group) (team : Fin (R+1))
    (mem : Memory w)
    (views : ar.RawViews (readings (H team).pub 0) team.val decl.1.val (fun x => (group x).val) (f.receivedRows g group) mem) :
    ar.RawPrefixes (readings (H team).pub 0) team.val decl (fun x => (group x).val)
      (fun p => (f.receivedRows g group p).take (rowSelectorBits ar.n ar.header.d ar.header.blocks ar.K ar.h decl.1 (Sym2.mk p.val.1 p.val.2))) mem := by
  intro p high owned
  let u := if high then group p.val.2 else group p.val.1
  let width := rowSelectorBits ar.n ar.header.d ar.header.blocks ar.K ar.h decl.1 (Sym2.mk p.val.1 p.val.2)
  have count := (writer.raw_prefix symbols p high ar.powerBase (H u).history.val.2.2 (fun _ _ => rfl)).1
  have read := resident_views (power := ar.powerBase) (n := ar.n) (views p high owned)
  exact ⟨count,by simpa only [rawChunk,List.drop_zero,Nat.add_zero] using read.chunk 0 width (Nat.zero_le _)⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorOwnedControlReturns

/-! # Native control returns and the two physical padding pins

At the return of the owned packet scans the signed evaluator runs the same
four instructions as the finite evaluator. Across all teams, this part of a
preparation has a unique returning chronology exactly when both ends of every
unused physical slot are zero. Its output is the memory on which the private
bottom-report stage actually starts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OpenSuffix

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator BorderVNP.Cube DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {start : Bank w} {mem : Memory w}

/-- The trace consumes no private choices, carries only positive signs, fits the
physical cost bound, and returns the actual host, bundle and control writes. -/
def Inputs.ReturnImage (H : Inputs) (ret : Returns SignedPrep.controls pub mac start mem) : Prop :=
  TraceOK ret.val.1 [] ret.val.1.length ∧ traceCost ret.val.1 ≤ H.cost (pub 0).val (readings mem) ∧
    readings ret.val.2.2 = H.image (pub 0).val (readings mem)

/-- Equality of the event stream, final register bank and complete RAM of two
returning executions of the four native control stages. -/
theorem control_return_unique (p q : Returns SignedPrep.controls pub mac start mem) : p=q := by
  have eqn := p.property.unique_of_deterministic (by decide) q.property
  exact Subtype.ext (Prod.ext eqn.1 (Prod.ext eqn.2.1 eqn.2.2))

variable (H : Inputs) (ready : Ready H (pub 0).val (readings mem) w)

include ready in
/-- The native four-stage return exists and is unique exactly when the padding
test on its starting word memory passes. -/
theorem unique_return_iff_valid :
    (∃! ret : Returns SignedPrep.controls pub mac start mem, H.ReturnImage ret) ↔
      (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem) := by
  constructor
  · rintro ⟨ret,_,_⟩
    exact ((run H ready).sound ret.property).1
  · intro valid
    obtain ⟨es,r,m,path,clean,cost,words⟩ := Owned.traceRun_unsigned
      ((run (s := start) H ready).complete valid) (by decide)
    exact ⟨⟨(es,r,m),path⟩,⟨clean,cost,words⟩,fun other _ => control_return_unique other _⟩

include ready in
/-- Any actual return, including one extracted from a longer preparation, passes
the local guard and has the indicated trace, cost and complete post-control memory. -/
theorem control_return_facts (ret : Returns SignedPrep.controls pub mac start mem) :
    (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem) ∧ H.ReturnImage ret := by
  have valid := ((run H ready).sound ret.property).1
  obtain ⟨p,hp,_⟩ := (unique_return_iff_valid (start := start) H ready).2 valid
  exact ⟨valid,control_return_unique p ret ▸ hp⟩

section ControlFamily

variable {Team : Type*}

/-- Simultaneous returns from the real post-ownership banks, including every
team's complete event stream, final registers and word memory. -/
abbrev TeamControls (pub : Team → Arg → Word w) (mac : Team → TeamOpcode.Macros w 8)
    (reg : Team → Bank w) (mem : Team → Memory w) :=
  ∀ u, Returns SignedPrep.controls (pub u) (mac u) (reg u) (mem u)

/-- The exact relation of the native controls to a given physical condition.
Every returning family satisfies the image description, including families
extracted from longer preparations with arbitrary subsequent report choices. -/
structure ControlFamily (program : Team → Inputs) (pub : Team → Arg → Word w)
    (mac : Team → TeamOpcode.Macros w 8) (reg : Team → Bank w) (mem : Team → Memory w)
    (pins : Prop) : Prop where
  /-- Unique successful family including its physical trace and output conditions. -/
  unique : (∃! ret : TeamControls pub mac reg mem, ∀ u, (program u).ReturnImage (ret u)) ↔ pins
  /-- A simultaneous return exists exactly on the admitted physical assignments. -/
  returns : Nonempty (TeamControls pub mac reg mem) ↔ pins
  /-- Every returning family computes the specified outputs at all report inputs. -/
  images : ∀ ret : TeamControls pub mac reg mem, ∀ u, (program u).ReturnImage (ret u)

/-- On the actual four-stage entry operands, any returning family is the one
physical family singled out by the success condition. -/
theorem ControlFamily.of_ready {program : Team → Inputs} {publicWord : Team → Arg → Word w}
    {macros : Team → TeamOpcode.Macros w 8} {reg : Team → Bank w} {ram : Team → Memory w}
    {pins : Prop} (readyTeam : ∀ u, Ready (program u) (publicWord u 0).val (readings (ram u)) w)
    (unique : (∃! ret : TeamControls publicWord macros reg ram, ∀ u, (program u).ReturnImage (ret u)) ↔ pins) :
    ControlFamily program publicWord macros reg ram pins := by
  have images (ret : TeamControls publicWord macros reg ram) (u : Team) :=
    (control_return_facts (program u) (readyTeam u) (ret u)).2
  refine ⟨unique,⟨?_,?_⟩,images⟩
  · rintro ⟨ret⟩
    exact unique.mp ⟨ret,images ret,fun other _ => funext fun u => control_return_unique (other u) (ret u)⟩
  · intro passed
    exact ⟨(unique.mpr passed).exists.choose⟩

end ControlFamily

open VPVNP.MotifBase HostAddress Crossing Physical NativeIntervals

variable {Team : Type*} {n d blocks b h K s D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
variable {N : Network D P bits} {cell : N.Site → Cell} {interval : NativeIntervals.Layout}
variable {before dir : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin interval.count}
variable {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {hz : d^(n+1) = interval.alphabet}
variable (rows : PhysicalRows N cell interval before ord row cells label (productCode n d interval.alphabet hz))
variable (image : interval.Image before interval.count dir)
variable (cap : ∀ p, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) p ≤ blocks*(h*b))
variable {i : Fin (n+1)} {group : Fin d → Team} {number : Team ↪ ℕ}
variable {single : SingleSlot n d blocks (h*b) → Bool} {ends : Packet n d blocks → Ends n → Fin (h*b) → Bool}

section Teams

variable (program : Team → Inputs) (publicWord : Team → Arg → Word w)
variable (macros : Team → TeamOpcode.Macros w 8) (reg : Team → Bank w) (ram : Team → Memory w)

variable (readyTeam : ∀ t, Ready (program t) (publicWord t 0).val (readings (ram t)) w)
variable (banks : EndBanks i group (fun t => (Padding.Layout.fromFrame (publicWord t 0).val (readings (ram t))).packets)
  (fun t => (Padding.Layout.fromFrame (publicWord t 0).val (readings (ram t))).singles)
  (fun t => readings (ram t)) single ends K s)
variable (headers : ∀ t, Padding.TailHeader i group number t
  (Padding.Layout.fromFrame (publicWord t 0).val (readings (ram t))) (readings (ram t))
  (fun k => dir (interval.widths+k)) blocks b h K s)

include rows image readyTeam banks headers in
/-- A simultaneous returning control path exists precisely when the two physical
pins vanish on every unused slot. This path is unique as a dependent family
of actual traces, final register banks and word memories. -/
theorem team_returns_iff_pins :
    (∃! ret : ∀ t, Returns SignedPrep.controls (publicWord t) (macros t) (reg t) (ram t),
      ∀ t, (program t).ReturnImage (ret t)) ↔
    ∀ q ∉ Set.range (packedSlotEmbedding N cell ord label blocks (h*b) cap),
      readEnd single ends false q = false ∧ readEnd single ends true q = false := by
  have physical := Padding.valid_iff_pins (layout := fun t => Padding.Layout.fromFrame (publicWord t 0).val (readings (ram t)))
    rows image cap banks headers
  constructor
  · rintro ⟨ret,_,_⟩
    exact physical.mp fun t => (control_return_facts (program t) (readyTeam t) (ret t)).1
  · intro pins
    have valid := physical.mpr pins
    choose ret result using fun t => ((unique_return_iff_valid (start := reg t) (mac := macros t)
      (program t) (readyTeam t)).mpr (valid t)).exists
    exact ⟨ret,result,fun other _ => funext fun t => control_return_unique (other t) (ret t)⟩

end Teams

section Visits

variable (id : TableEntry n b h K s → ℕ) (program : Team → Inputs)
variable (publicWord : Team → Arg → Word w) (macros : Team → TeamOpcode.Macros w 8)
variable {initial : Team → Bank w} {input : Team → Memory w}
variable (v : ∀ t, SignedPrep.Visits id (publicWord t) (macros t) (initial t) (input t))

variable (readyTeam : ∀ t, Ready (program t) (publicWord t 0).val (readings (v t).owned.val.2.2) w)
variable (banks : EndBanks i group (fun t => (Padding.Layout.fromFrame (publicWord t 0).val (readings (v t).owned.val.2.2)).packets)
  (fun t => (Padding.Layout.fromFrame (publicWord t 0).val (readings (v t).owned.val.2.2)).singles)
  (fun t => readings (v t).owned.val.2.2) single ends K s)
variable (headers : ∀ t, Padding.TailHeader i group number t
  (Padding.Layout.fromFrame (publicWord t 0).val (readings (v t).owned.val.2.2)) (readings (v t).owned.val.2.2)
  (fun k => dir (interval.widths+k)) blocks b h K s)

include rows image readyTeam banks headers in
/-- Extract both zero pins from arbitrary returning signed preparations and identify
the precise memory, empty tape and positive trace at every actual report input. -/
theorem visits_control_pins :
    (∀ q ∉ Set.range (packedSlotEmbedding N cell ord label blocks (h*b) cap),
      readEnd single ends false q = false ∧ readEnd single ends true q = false) ∧
    ∀ t, (program t).ReturnImage (v t).controls := by
  have fact (t : Team) := control_return_facts (program t) (readyTeam t) (v t).controls
  have physical := Padding.valid_iff_pins
    (layout := fun t => Padding.Layout.fromFrame (publicWord t 0).val (readings (v t).owned.val.2.2))
    rows image cap banks headers
  exact ⟨physical.mp (fun t => (fact t).1),fun t => (fact t).2⟩

end Visits
end FiniteEvaluator.OpenSuffix

end BorderVNP
end Computability
end OAI

end
