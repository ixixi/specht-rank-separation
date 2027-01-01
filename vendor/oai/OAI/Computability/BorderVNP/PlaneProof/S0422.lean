module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0343
public import OAI.Computability.BorderVNP.PlaneProof.S0415B
public import OAI.Computability.BorderVNP.PlaneProof.S0177
public import OAI.Computability.BorderVNP.PlaneProof.S0141
public import OAI.Computability.BorderVNP.PlaneProof.S0232
public import OAI.Computability.BorderVNP.PlaneProof.S0416
public import OAI.Computability.BorderVNP.PlaneProof.S0377
public import OAI.Computability.BorderVNP.PlaneProof.S0149

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISACubeArenaPreserveGroups

/-! # Public words surviving the complete native grouping schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube

/-- All public group tables start after the secondary header, packet and vertex banks. -/
theorem Layout.group_order (a : Layout) :
    a.header.header ≤ a.publicBase ∧ a.publicBase ≤ a.heads ∧ a.publicBase ≤ a.cableMean ∧
    a.publicBase ≤ a.dataMean ∧ a.publicBase ≤ a.widthBase ∧ a.publicBase ≤ a.ordinalBase ∧
    a.publicBase ≤ a.powerBase ∧ a.powerBase+(a.n+1) ≤ a.groupWeights ∧
    a.groupWeights ≤ a.teamTotals ∧ a.teamTotals ≤ a.ownerBase ∧
    a.ownerBase ≤ a.pairDirectory ∧ a.pairDirectory ≤ a.hostDirectory ∧ a.hostDirectory ≤ a.records := by
  dsimp only [Layout.publicBase,Layout.vertexBase,Layout.singleBank,Layout.packetEnd,
    CubeHeaderInstall.bankStop,CubeHeaderInstall.Inputs.packetBase,Layout.heads,Layout.nodes,Layout.demands,
    Layout.cableMean,Layout.dataMean,Layout.widthBase,Layout.ordinalBase,Layout.powerBase,Layout.groupWeights,
    Layout.teamTotals,Layout.ownerBase,Layout.pairDirectory,Layout.hostDirectory,Layout.records]
  omega

/-- Label initialization and every assignment preserve the whole region below
the label output, including both the raw demand directory and pin array. -/
theorem label_before (L : Layout) (l : LabelIndex.Layout) (p : LabelTrial.Frame)
    (before : ℕ → ℕ) (z c : ℕ) (rows : ℕ → List LabelTrial.Incident)
    (alloc : LabelIndex.Allocated l) (endpoints : LabelIndex.Endpoints l before)
    (heads : l.heads=L.heads) (labels : p.labels=L.publicBase) (bins : p.cables=L.cableMean ∧ p.data=L.dataMean)
    {x : ℕ} (hx : x < L.publicBase) :
    p.prefix z rows (LabelIndex.image l before).mem c x = before x := by
  obtain ⟨_,hh,hc,hd,_⟩ := L.group_order
  rw [p.prefix_off z rows _ c x]
  · exact (LabelIndex.image_view l before alloc endpoints).input x (heads ▸ hx.trans_le hh)
  · intro i _ eq
    unfold LabelTrial.Frame.cacheAddr at eq
    split at eq <;> omega
  · intro j _; rw [labels]; omega

/-- The directed-interval pass, positional powers, static declaration, dynamic
declaration and read-only minimum check all preserve the old low input. -/
theorem declaration_before (L : Layout) {l : NativeIntervals.Layout} {old directed : ℕ → ℕ}
    (image : l.Image old l.count directed) (wi : l.widths=L.widthBase) (oi : l.ordinals=L.ordinalBase)
    (bits broadcast : ℕ) {x : ℕ} (hx : x < L.header.header) :
    (L.header.decoder broadcast).finalImage (L.header.image L.n bits
      (CubePowers.image L.header.d L.powerBase (L.n+1) directed)) x = old x := by
  obtain ⟨low,_,_,_,hw,ho,hp,_⟩ := L.group_order
  rw [(L.header.decoder broadcast).finalOutside]
  · simp only [CubeHeaderInstall.Inputs.image,ite_eq_right (show ¬(L.header.header ≤ x ∧ x < L.header.header+13) by omega),
      CubePowers.image,ite_eq_right (show ¬(L.powerBase ≤ x ∧ x - L.powerBase < L.n+1) by omega)]
    apply image.outside <;> omega
  · change x ≠ L.header.header+5; omega
  · left; change x < L.header.header+13+L.header.entries; omega
  · left; change x < L.header.header+13+2*L.header.entries; omega

/-- Greedy scheduling, the two-word cell-bank installer and the pair-directory
traversal retain all earlier arrays, including the complete power table. -/
theorem scheduled_before (L : Layout) {g : GroupWeights.Layout} {team : TeamNative.Layout}
    {c : CellBanks.Layout} {p : PairDirectory.Layout} {old scheduled table : ℕ → ℕ}
    (weights : GroupWeights.ScheduleResult g team old scheduled)
    (pairs : PairDirectory.Image p (c.written scheduled c.cells) p.count table)
    (fields : g.weights=L.groupWeights ∧ team.totals=L.teamTotals ∧ team.owners=L.ownerBase ∧
      c.dest=L.hostDirectory ∧ p.table=L.pairDirectory) {x : ℕ} (hx : x < L.groupWeights) :
    table x = old x := by
  obtain ⟨_,_,_,_,_,_,_,_,tot,own,pair,cell,_⟩ := L.group_order
  obtain ⟨ws,ts,os,cs,ps⟩ := fields
  rw [pairs.outside x (.inl (by omega)),c.written_outside scheduled c.cells x (.inl (by omega))]
  exact weights.other x (fun _ _ => by omega) (fun _ => by omega) (fun _ _ => by omega)

/-- A word below the secondary header survives every native stage from
entry of the label chooser through the published pair directory, immediately
before the transmission data writer. -/
theorem before_data (L : Layout) (lab : LabelIndex.Layout) (choice : LabelTrial.Frame)
    (orig : ℕ → ℕ) (z : ℕ) (rows : ℕ → List LabelTrial.Incident)
    (alloc : LabelIndex.Allocated lab) (endpoints : LabelIndex.Endpoints lab orig)
    (heads : lab.heads=L.heads) (labels : choice.labels=L.publicBase)
    (bins : choice.cables=L.cableMean ∧ choice.data=L.dataMean)
    {interval : NativeIntervals.Layout} {directed : ℕ → ℕ}
    (image : interval.Image (choice.prefix z rows (LabelIndex.image lab orig).mem lab.cells) interval.count directed)
    (wi : interval.widths=L.widthBase) (oi : interval.ordinals=L.ordinalBase) (bits broadcast : ℕ)
    {g : GroupWeights.Layout} {team : TeamNative.Layout} {c : CellBanks.Layout} {p : PairDirectory.Layout}
    {scheduled table : ℕ → ℕ}
    (weights : GroupWeights.ScheduleResult g team ((L.header.decoder broadcast).finalImage
      (L.header.image L.n bits (CubePowers.image L.header.d L.powerBase (L.n+1) directed))) scheduled)
    (pairs : PairDirectory.Image p (c.written scheduled c.cells) p.count table)
    (fields : g.weights=L.groupWeights ∧ team.totals=L.teamTotals ∧ team.owners=L.ownerBase ∧
      c.dest=L.hostDirectory ∧ p.table=L.pairDirectory) {x : ℕ} (hx : x < L.header.header) :
    table x = orig x := by
  obtain ⟨low,_,_,_,_,_,power,group,_⟩ := L.group_order
  rw [scheduled_before L weights pairs fields (by omega),declaration_before L image wi oi bits broadcast hx]
  exact label_before L lab choice orig z lab.cells rows alloc endpoints heads labels bins (hx.trans_le low)

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterArenaDelivered

/-! # The delivered declaration and row streams at the actual owned scanner's ABI -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube CubeHeaderInstall

/-- The decoded secondary declaration array precedes all three arrays written by
the weight and group-owner passes. This gives the concrete separation for
reading the declared widths from the shared writer's source RAM. -/
theorem Layout.declaration_before_schedule (a : Layout) (axes : a.header.a = a.n+1) :
    a.header.header+13+a.header.entries+a.header.d*a.header.d*(a.n+1) ≤
      min a.groupWeights (min a.teamTotals a.ownerBase) := by
  have stat : a.header.header+13+a.header.entries+a.header.d*a.header.d*(a.n+1) ≤ a.header.packetBase := by
    simp only [Inputs.packetBase,Inputs.entries,axes]; omega
  have bp : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right _ _
  obtain ⟨scratch,single,_,_,_,_⟩ := a.separated
  obtain ⟨power,_,_⟩ := a.source_order
  have vert : a.vertexBase ≤ a.publicBase := Nat.le_add_right _ _
  unfold Layout.groupWeights Layout.teamTotals Layout.ownerBase
  simp only [Layout.teamTotals,Layout.groupWeights]
  omega

/-- A length-only cube lookup arena installed at the first fresh address cannot
overwrite any of the actual directed symbol pair views. -/
theorem Layout.orderedViews_before_tables (a : Layout) :
    a.pairBase+a.pairStride*a.header.d^2 ≤ a.stop := by
  rw [Nat.mul_comm a.pairStride]
  exact a.separated.2.2.2.2.1.le.trans a.separated.2.2.2.2.2

end RoutingISA.CubeArena

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {a q blocks K h b s : ℕ}

/-- Every word needed by the row invariant survives the real signed installer,
using the same arena as the row's packet, singleton, and vertex directories. -/
theorem TeamHistory.install_scanner_source (hist : TeamHistory w) (ar : CubeArena.Layout)
    (team axis selectors : ℕ) (template : Frame) (id : TableEntry a b h K s → ℕ)
    (frameLow : readings hist.pub 0+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1) :
    let frame := CubeConstants.inArena template ar.stop a b h K s
    let idBase := CubeConstants.idBase ar.stop a b h K s
    let scan := ar.scanner (readings hist.pub 0) team axis selectors
    CubeConstants.Fits frame w (readings hist.pub 0) idBase id →
      CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2) →
      ∀ {es out mem}, Runs hist.pub hist.macros (CubeConstants.install id)
        hist.history.val.2.1 hist.history.val.2.2 es out mem →
      ∀ j ∈ TeamRowSources.source scan ar.powerBase ar.n, mem j = hist.history.val.2.2 j := by
  intro frame idBase scan fit fields es out mem run j hj
  exact TeamHistory.install_before hist frame idBase id fit fields run j
    (ar.scanner_source_lt _ team axis selectors frameLow axes hj)

variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
  {src : Fin (R+1) → ℕ → ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- Exact initial selector and crossing residency in the full protected source set
used by the physical strict-side program. This applies to either oriented view
of a co-located or remotely delivered symbol pair. -/
theorem SharedWriters.owned_sources (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) blocks K h decl group)
    (select : Packet a q blocks → Selector a K h) (pass : passesLengths b s select decl)
    (supply : (p : Packet a q blocks) → (e : Cube.Edge (a+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot a q blocks (h*b) → Bool)
    (emits : sharedWords decl ⟨⟨select,pass⟩,fun _ => rowCrossValue supply single⟩ = f.receivedRows g group)
    (p : Symbols q) (high : Bool) (ar : CubeArena.Layout) (template : Frame) (id : TableEntry a b h K s → ℕ)
    (banks : g.banks = ar.pairBase) (spacing : g.stride = ar.pairStride) (groups : g.groups = ar.header.d) :
    let team := if high then group p.val.2 else group p.val.1
    let base := if high then g.view p.val.2 p.val.1 else g.view p.val.1 p.val.2
    let hist := H team
    let sel := commonSelectors select decl.1 p
    let frame := CubeConstants.inArena template ar.stop a b h K s
    let idBase := CubeConstants.idBase ar.stop a b h K s
    let protectedWords := TeamRowSources.source (TeamRowPrepare.Layout.ofShared g team.val) ar.powerBase a
    CubeConstants.Fits frame w (readings hist.pub 0) idBase id →
      CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2) →
      ∀ {es out mem}, Runs hist.pub hist.macros (CubeConstants.install id)
        hist.history.val.2.1 hist.history.val.2.2 es out mem →
        Resident protectedWords mem base sel ∧
        Resident protectedWords mem (base+sel.length) (commonCrossings b decl.1 p select supply single) := by
  intro team base hist sel frame idBase protectedWords fit fields es out mem run
  have arena : g.banks+g.stride*g.groups^2 ≤ frame.zeroAddr := by
    simpa only [banks,spacing,groups,frame,CubeConstants.inArena] using ar.orderedViews_before_tables
  obtain ⟨sels,cross⟩ := writer.scanner_streams symbols select pass supply single emits p high frame idBase id
    arena fit fields run
  have lift {ptr : ℕ} {bs : List Bool} (read : Resident (pairRegion g) mem ptr bs) : Resident protectedWords mem ptr bs := by
    apply TeamRowSources.resident_views
    simpa only [pairRegion,TeamRowPrepare.Layout.ofShared,pow_two] using read
  exact ⟨lift sels,lift cross⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowBootMinimum

/-! # Native least-coordinate check on the physical public declaration

The six secondary words read by the minimum program come from the actual
powers and header image. Its comparisons use the column sums of the received
words, with strict inequality for every earlier coordinate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally CubeHeaderInstall

/-- Every claimed count on any returning range check fits the public cap. -/
theorem declarationInRange.row_le {n d cap : ℕ} {decl : Broadcast n d cap}
    (test : declarationInRange decl) (p : Sym2 (Fin d)) (j : Fin (n+1)) :
    readCode (cap+1) (decl.2 p j) ≤ cap := Nat.le_of_lt_succ (test.2 p j)

/-- The claimed coordinate equals the first minimizer of the actual declared column sums. -/
def declaredMinimum {n d cap : ℕ} (decl : Broadcast n d cap) : Prop :=
  readCode (n+1) decl.1 = (firstMinimum (fun j => ∑ p, readCode (cap+1) (decl.2 p j))).val

/-- Clock of the native least-coordinate verifier for a cube of dimension `n+1`. -/
def minimumCost (n : ℕ) :=
  CubeLengths.minSetup.slots+CubeLengths.pivot.slots+(n+1)*(CubeLengths.minBody.slots+1)+2

/-- All six words addressed by the minimum verifier, including the raw chosen coordinate. -/
theorem DecodedRows.minimumLayout (a : CubeArena.Layout) (p : Arg → ℕ) (saved : ℕ)
    (decl : Broadcast a.n a.header.d a.header.cap) (before : ℕ → ℕ) (z : NatState)
    (decoded : DecodedRows a p saved decl before z) (axes : a.header.a = a.n+1) :
    CubeLengths.layout p z.mem =
      ⟨a.header.header+13,a.header.header+13+a.header.entries,a.header.entries,
       a.header.header+13+2*a.header.entries,a.n+1,readCode (a.n+1) decl.1⟩ := by
  obtain ⟨image,loaded,actual,claimed,index,_⟩ := decoded
  have entry (j : ℕ) (hj : j < 13) (hk : j ≠ 5) :
      z.mem (a.header.header+j) = a.header.value a.n (selectorWidth a.n a.K a.h) j := by
    rw [image,powerHeaderImage,headerImage_field _ _ _ _ _ _ hj hk]
  have header : frameField p z.mem 63 = a.header.header := loaded.header
  simp only [CubeLengths.layout,header,Nat.add_zero]
  rw [actual,claimed,entry 2 (by decide) (by decide),
    entry 3 (by decide) (by decide),entry 4 (by decide) (by decide),index]
  simp only [Inputs.value,axes]

/-- The sixth instruction of public scheduling tests precisely the claimed first
minimum, preserving the entire decoded declaration and all addresses. -/
theorem DecodedRows.minimum_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (a : CubeArena.Layout) (saved : ℕ) (decl : Broadcast a.n a.header.d a.header.cap)
    (before : ℕ → ℕ) (r : Bank w) (m : Memory w)
    (decoded : DecodedRows a (readings pub) saved decl before (.ofWords r m))
    (axes : a.header.a = a.n+1) (primary : (pub 0).val+112 ≤ a.header.header) (room : a.stop < 2^w) :
    TestRun pub mac CubeLengths.minimum r m (minimumCost a.n) (declaredMinimum decl)
      (CubeLengths.Kept (readings r) (readings m)) := by
  let l := CubeLengths.layout (readings pub) (readings m)
  have fields : l = _ := decoded.minimumLayout a (readings pub) saved decl before _ axes
  have dim : l.coordinates = a.n+1 := congrArg CubeLengths.Layout.coordinates fields
  have sums : l.totals = (a.header.decoder saved).totals := congrArg CubeLengths.Layout.totals fields
  have choose : l.chosen = readCode (a.n+1) decl.1 := congrArg CubeLengths.Layout.chosen fields
  have bank := (arenaExtents a).1
  have tail := (arenaExtents a).2.1
  have stop := (arenaExtents a).2.2
  change a.packetEnd+8+a.h ≤ a.powerBase at tail
  change a.header.header+13+2*a.header.entries+a.header.a ≤ a.packetEnd at bank
  have head : frameField (readings pub) (readings m) 63 = a.header.header := decoded.2.1.header
  have fit : CubeLengths.Fits w (readings pub) (readings m) := by
    refine ⟨by change (pub 0).val+63 < _; omega,by rw [head]; omega,?_,?_,?_⟩
    · change l.actual+l.entries ≤ _
      rw [fields]; dsimp only; omega
    · change l.claimed+l.entries ≤ _
      rw [fields]; dsimp only; omega
    · change l.totals+l.coordinates ≤ _
      rw [fields]; dsimp only; omega
  have actual : (fun j : Fin (a.n+1) => readings m (l.totals+j.val)) =
      fun j => ∑ p, readCode (a.header.cap+1) (decl.2 p j) := by
    funext j
    rw [sums]
    exact decoded.2.2.2.2.2.2 j
  apply (CubeLengths.minimum_run (mac := mac) r m fit).mono
  · change _+l.coordinates*_+2 ≤ _
    rw [dim]
    exact le_rfl
  · change CubeLengths.Least l _ ↔ _
    rw [CubeLengths.least_iff_first _ _ dim,choose,actual]
    rfl
  · exact fun _ h => h

/-- Both native public tests succeed on the canonical coordinate and local rows of
every physical selector tuple. -/
theorem broadcast_passes_minimum {n d blocks h K : ℕ} (b s : ℕ)
    (select : Packet n d blocks → Selector n K h) :
    declarationInRange (broadcast b s select) ∧ declaredMinimum (broadcast b s select) := by
  let decl := broadcast b s select
  have checked : passesBroadcast b s select decl := (passesBroadcast_iff b s select decl).mpr rfl
  obtain ⟨i,code,correct⟩ := checked
  let D : LengthDeclaration n d := (i,fun p j => readCode _ (decl.2 p j))
  have rows : passesLengths b s select D := correct
  have bounds (p : Sym2 (Fin d)) (j : Fin (n+1)) : D.2 p j ≤ declarationCap n d blocks b h s :=
    (declared_entry_le b s select D rows p j).trans (cutWidth_le_cap b s select j)
  exact ⟨⟨code.trans_lt i.isLt,fun p j => Nat.lt_succ_of_le (bounds p j)⟩,code.trans (congrArg Fin.val rows.2)⟩

/-- Append the minimum instruction at its real block boundary. Both tests reflect
exactly the raw fields, and the returned memory still has the complete decoded row image. -/
theorem append_minimum {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (a : CubeArena.Layout) (saved : ℕ) (decl : Broadcast a.n a.header.d a.header.cap)
    (before : ℕ → ℕ) (r : Bank w) (m : Memory w) (front : List Code) (cost : ℕ) (valid : Prop)
    (started : TestRun pub mac (.block front) r m cost valid (DecodedRows a (readings pub) saved decl before))
    (nonempty : front ≠ []) (axes : a.header.a = a.n+1) (primary : (pub 0).val+112 ≤ a.header.header)
    (room : a.stop < 2^w) :
    TestRun pub mac (.block (front++[CubeLengths.minimum])) r m (cost+minimumCost a.n)
      (valid ∧ declaredMinimum decl) (DecodedRows a (readings pub) saved decl before) := by
  have run := started.seq (b := CubeLengths.minimum) (cb := minimumCost a.n) (ob := declaredMinimum decl)
    (Q := DecodedRows a (readings pub) saved decl before) (fun t mt d => by
      apply (d.minimum_run pub mac a saved decl before t mt axes primary room).mono le_rfl Iff.rfl
      intro z kept
      change DecodedRows a (readings pub) saved decl before ⟨z.reg,z.mem⟩
      rw [kept.1]
      exact d)
  refine ⟨?_,fun h => run.sound ((Runs.block_append_iff nonempty (List.cons_ne_nil _ _)).mp h)⟩
  intro good
  obtain ⟨es,t,mt,path,clock,h⟩ := run.complete good
  exact ⟨es,t,mt,(Runs.block_append_iff nonempty (List.cons_ne_nil _ _)).mpr path,clock,h⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryHistorySource

/-! # Physical upstream inputs to the sorted sparse packet geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape ParseBatchSort ParseBatchLookup ParseBatchCounts PackedHistogram
open VPVNP.VerifierNetwork LiveWords
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0377 (readScalar)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0260 (zero_value)

variable {σ : Type}

private def extend {z s : ℕ} (h : s≤z) (zero : σ) (f : Fin s → σ) (j : Fin z) : σ :=
  prepend (fun _ : Fin (z-s) => zero) f (j.cast (by omega))

private theorem extend_value {z s : ℕ} (h : s≤z) (zero : σ) (f : Fin s → σ) (x : σ → Bool)
    (hz : x zero = false) : value (fun j => x (extend h zero f j)) = value (x ∘ f) := by
  have cast_value {n m : ℕ} (he : n=m) (v : Fin m → Bool) : value (v ∘ Fin.cast he)=value v := by
    cases he; rfl
  have e := prepend_map x (fun _ : Fin (z-s) => zero) f
  have hc := cast_value (show z=s+(z-s) by omega) (x ∘ prepend (fun _ : Fin (z-s) => zero) f)
  exact hc.trans ((congrArg value e).trans (by simp [value_prepend,Function.comp_def,hz,zero_value]))

variable {a C cap k w d t q : ℕ} {R B U V E : Type} [Fintype σ] [Fintype E]
variable (S : Schema R B) (L : Schema U V) (A₀ : Access R B U V E σ a d t k w)
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
variable (hs : ∀ r, S.width r ≤ w) (hl : ∀ u, L.width u ≤ w)

private def oneScalar {T X : Type} {m : ℕ} (f : Pins T X m → σ) (zero : σ) (schema : Schema T X)
    (bound : ∀ r, schema.width r ≤ w) (r : T) (j : Fin cap) : Fin w → σ :=
  if h : j.val < (schema.tags r).length then extend (bound r) zero (fun b => f (.inr (schema.pin r ⟨j.val,h⟩ b)))
  else fun _ => zero

private def scalarPin (row : Slot a R U) (j : Fin cap) : Fin w → σ :=
  match row with
  | .inr (some (.inl r)) => oneScalar A₀.history A₀.zero S hs r j
  | .inr (some (.inr u)) => oneScalar A₀.binding A₀.zero L hl u j
  | _ => fun _ => A₀.zero

omit [Fintype σ] in
private theorem one_value {T X : Type} {m : ℕ} (f : Pins T X m → σ) (zero : σ) (schema : Schema T X)
    (bound : ∀ r, schema.width r ≤ w) (x : σ → Bool) (hz : x zero = false) (r : T) (j : Fin cap) :
    value (fun b => x (oneScalar f zero schema bound r j b)) = readScalar schema (x ∘ f) r j.val := by
  by_cases h : j.val < (schema.tags r).length
  · simp only [oneScalar,h,dite_true,extend_value _ _ _ _ hz,readScalar]
    rfl
  · simp [oneScalar,h,readScalar,hz,zero_value]

private def selectPin : Base (roster a S L).length k w E (Field cap) → σ ⊕ (Fin (roster a S L).length × Column k w)
  | .inl (.inl (i,j)) => .inr (i,.inl j)
  | .inl (.inr (.inl ej)) => .inl (A₀.field ej)
  | .inl (.inr (.inr ())) => .inl A₀.valid
  | .inr (i,.inl b,j) => .inr (i,.inr (b,j))
  | .inr (i,.inr f,j) => .inl (scalarPin S L A₀ hs hl ((roster a S L).get i) f j)

/-- Every frozen scalar, including zero extension and unused scalar pins, is
selected from existing wires. The one batched site lookup is the only gate cost. -/
noncomputable def source : Frame σ (Base (roster a S L).length k w E (Field cap)) :=
  (sites S L A₀ hd ht room croom).withInput.select (selectPin S L A₀ hs hl)

/-- The public anchor bus used by the stable site sort. -/
noncomputable def anchors : Frame σ (Fin (roster a S L).length × Fin q) :=
  (Frame.initial (id : σ → σ)).step fun z => request A₀ hd ht room ((roster a S L).get z.1) z.2

theorem source_size : (source (cap := cap) S L A₀ hd ht room croom hs hl).size ≤ siteCost a (roster a S L).length q k w := by
  simpa only [source,Frame.select_size,Frame.withInput_size] using sites_size S L A₀ hd ht room croom

omit [Fintype E] in
theorem anchors_size : (anchors S L A₀ hd ht room).size ≤ (roster a S L).length*q*8 := by
  simpa only [anchors,Frame.initial_size,Fintype.card_prod,Fintype.card_fin,zero_add] using
    Frame.step_size_le (Frame.initial (id : σ → σ)) (fun z : Fin (roster a S L).length × Fin q =>
      request A₀ hd ht room ((roster a S L).get z.1) z.2) 8 (fun z => request_size A₀ hd ht room _ _)

variable (x : σ → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
variable (old : ∀ r ∈ S.rows, x (A₀.history (.inl (r,.inl ()))) = true → owner (x ∘ A₀.history) r < a)
variable (last : ∀ u ∈ L.rows, x (A₀.binding (.inl (u,.inl ()))) = true → owner (x ∘ A₀.binding) u < a)
local notation3 "F₀" => source (cap := cap) S L A₀ hd ht room croom hs hl

include old last in
omit [Fintype E] in
theorem anchors_value (i : Fin (roster a S L).length) : value (fun j => (anchors S L A₀ hd ht room).eval x (i,j)) =
    (anchor S L (x ∘ A₀.history) (x ∘ A₀.binding) i).val := by
  have e : (Frame.initial (id : σ → σ)).eval x = x := funext fun j => Frame.initial_eval ..
  simpa only [anchors,Frame.step_eval,e,wordValue] using request_value A₀ hd ht room S L x old last i

include old last in
theorem source_cell (values : ∀ s, value (fun j => x (A₀.table s (.inl j))) = (cells s).val)
    (i : Fin (roster a S L).length) : value (fun j => (F₀).eval x (.inl (.inl (i,j)))) =
      (cellOf S L (x ∘ A₀.history) (x ∘ A₀.binding) cells i).val := by
  simp only [source,selectPin,Frame.select_eval,Frame.withInput_eval_inr,sites_bits S L A₀ hd ht room croom x old last,Sum.elim_inl,cellOf]
  cases siteOf (x ∘ A₀.history) (x ∘ A₀.binding) ((roster a S L).get i) with
  | none => exact value_encode _
  | some s => exact values s

include old last in
theorem source_scalar (hz : x A₀.zero = false)
    (starts : ∀ s b, value (fun j => x (A₀.table s (.inr (b,j)))) = (if b then box else off) s)
    (i : Fin (roster a S L).length) (g : Field cap) :
    value (fun j => (F₀).eval x (.inr (i,g,j))) =
      scalarArgs S L (x ∘ A₀.history) (x ∘ A₀.binding) off box ((roster a S L).get i) g := by
  rcases g with b | field
  · simp only [source,selectPin,Frame.select_eval,Frame.withInput_eval_inr,sites_bits S L A₀ hd ht room croom x old last,Sum.elim_inr,scalarArgs]
    cases siteOf (x ∘ A₀.history) (x ∘ A₀.binding) ((roster a S L).get i) with
    | none => exact zero_value
    | some s => exact starts s b
  · simp only [source,selectPin,Frame.select_eval,Frame.withInput_eval_inl]
    rcases (roster a S L).get i with j | _ | r | u
    · simp [scalarArgs,scalarPin,hz,zero_value]
    · simp [scalarArgs,scalarPin,hz,zero_value]
    · exact one_value A₀.history A₀.zero S hs x hz r field
    · exact one_value A₀.binding A₀.zero L hl x hz u field

theorem source_field (e : E) (j : Fin w) : (F₀).eval x (.inl (.inr (.inl (e,j)))) = x (A₀.field (e,j)) := by
  simp [source,selectPin]

theorem source_valid : (F₀).eval x (.inl (.inr (.inr ()))) = x A₀.valid := by
  simp [source,selectPin]

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end
