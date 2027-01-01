module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0489
public import OAI.Computability.BorderVNP.PlaneProof.S0470B
public import OAI.Computability.BorderVNP.PlaneProof.S0452
public import OAI.Computability.BorderVNP.PlaneProof.S0436B
public import OAI.Computability.BorderVNP.PlaneProof.S0487
public import OAI.Computability.BorderVNP.PlaneProof.S0490
public import OAI.Computability.BorderVNP.PlaneProof.S0428

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenBoot

/-! # The signed profile and the native private placement supply the open-suffix frame

The primary team and cell counts are ordinary packet operands. The actual
reference extension supplies the live, bundle, control and cell-bank fields.
The native demand publication preserves these words and the two physical sort
banks while populating its own seven-word directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA Evaluator Packing RoutingOutputs GeometryAdvice DiagonalResidueRAM
open TeamContraction ProcessorSlots

variable {w d : ℕ}

/-- Recover every frame operand of the two directory writers from a genuine
selected-profile boot return with the pinned scalar bank and signed reference. -/
theorem BootResidence.open_fields (t : SignedTaskArena.Layout) (a : StartupArena) (team : Fin a.teams)
    (slot : ℕ) (p : ReferencePacket w d) (D : Directory.Layout) (other : Arg → Word w) (old : Fin 81 → Word w)
    (origin raw subtotal fresh profile gates outputs width off ell : ℕ)
    (teams : D.teams=a.teams)
    (selected : p.extension = signedProfileExtension t old D origin t.cube.cables t.cube.cells raw team.val
      subtotal fresh profile gates outputs width off ell) {f : BroadcastFrame} {A : AdviceLayout}
    {mac : TeamOpcode.Macros w 8} {bits : List Bool} {bank : Bank w} {initial after : Memory w}
    {k b : ℕ} {g : Fin k → Bool} :
    let B := a.operands team slot p
    let args := core (withDemandBase (t.routeBank a.frame other) a.next) origin t.cube.cables t.cube.cells
    let pub := B.bank args
    let table := bases origin t.cube.cables t.cube.cells D.entries
    let control := controlsBase origin t.cube.cables t.cube.cells D.entries (D.teams*D.sites)
    B.Fits w → ∀ {F : Pins.ProcessorFields B.layout},
      BootResidence (F:=F) a team slot p f A pub mac bits initial bank g after →
      t.OpenRoom a.frame table.ends control table.livePairs (D.teams*D.sites) D.entries (2^b) w →
      t.OpenFields team.val a.frame table.ends control table.livePairs (D.teams*D.sites) D.entries (readings after) := by
  intro B args pub table control fits F path room
  obtain ⟨_,_,_,_,boot,resident⟩ := path
  have fp : (pub 0).val=a.frame := B.frameBase_word args fits
  obtain ⟨ordinary,extended⟩ := resident_frames a team slot p (Pins.extendGuess g) fp boot resident
  rw [fp] at ordinary extended
  have val (i : Fin 31) : readings after (a.frame+i.val)=(pub (Fin.ofNat 32 (i.val+1))).val :=
    congrArg Fin.val (ordinary i)
  have ext (i : Fin 81) : readings after (a.frame+(31+i.val)) =
      (signedProfileExtension t old D origin t.cube.cables t.cube.cells raw team.val subtotal fresh profile
        gates outputs width off ell i).val := by
    rw [←Nat.add_assoc,readings,extended,selected]
  have teamFit : a.teams < 2^w := fits B.layout.teams (by simp [PacketOperands.values])
  have teamBound := team.isLt.trans teamFit
  have ⟨_,host,pre⟩ := t.open_table_order
  have controlFit := room.bundle_fit.controlEnd
  change control+21 < 2^w at controlFit
  have top := room.top
  have post : t.before.start ≤ t.before.limit := by rw [DiagonalTallyAllocation.BeforeTasks.footprint]; omega
  have hdir : t.cube.hostDirectory < 2^w := by omega
  have cells : t.cube.cells < 2^w := by omega
  have sizes := room.markers
  have endSort := room.bundle_fit.rankEnd
  have entries : D.entries < 2^w := by omega
  have offBound : table.ends < 2^w := by dsimp [table,control,controlsBase,bases] at controlFit ⊢; omega
  have liveBound : table.livePairs < 2^w := by dsimp [table,control,controlsBase,bases] at controlFit ⊢; omega
  have liveFit : D.teams*D.sites ≤ control := by dsimp [control,controlsBase,bases]; omega
  have positive : 1 ≤ D.teams := by rw [teams]; have := team.isLt; omega
  have sites : D.sites < 2^w := by
    have h := Nat.mul_le_mul_right D.sites positive
    rw [Nat.one_mul] at h; omega
  have cables : t.cube.cables < 2^w := by dsimp [control,controlsBase,bases] at controlFit; omega
  have proc : readings after a.frame=team.val := by
    have e := val 0
    exact e.trans (Nat.mod_eq_of_lt teamBound)
  have nr : readings after (a.frame+1)=D.teams :=
    (val 1).trans ((Nat.mod_eq_of_lt teamFit).trans teams.symm)
  have c72 := ext 41
  rw [signedProfileExtension_taskWord t old D origin t.cube.cables t.cube.cells raw team.val subtotal fresh profile gates outputs width off ell 41 (by decide)] at c72
  refine ⟨proc,(val 15).trans (Nat.mod_eq_of_lt cells),(ext 35).trans (Nat.mod_eq_of_lt entries),
    c72.trans (signed_hostWord t old raw team.val subtotal hdir),
    (ext 56).trans (Nat.mod_eq_of_lt offBound),(val 7).trans (Nat.mod_eq_of_lt cables),
    (ext 34).trans (Nat.mod_eq_of_lt liveBound),?_,(ext 61).trans (Nat.mod_eq_of_lt (by omega : control < 2^w))⟩
  rw [nr,show readings after (a.frame+67)=D.sites from (ext 36).trans (Nat.mod_eq_of_lt sites)]

/-- Both parts of the emitted literal control vector are read from the same
geometry return, before the private placement and directory stores. -/
theorem profile_open_controlWords {S Z : Type*} [Fintype S] [Fintype Z]
    {s edges n cells e k b J ports o origin : ℕ} (t : SignedTaskArena.Layout)
    (fits : ∀ i : Fin 37, t.controls i.val < 2^b)
    (F : CellAddressCircuit.Fields s edges n cells e k b (S ⊕ Bool)) (hk : k ≤ b)
    (old : Fin J → Fin s) (live : Fin ports → Fin n)
    (rest : VerifierNetwork.Frame (S ⊕ Bool) (GeometryFrameEncoding.Outputs o b))
    (source : VerifierNetwork.Frame Z S) (input : Z → Bool) (width : b ≤ w) (profile : Memory w) :
    let vector := allTaskControls t b fits
    let head := fun i : Fin 28 => vector (i.castAdd 9)
    let tail := fun i : Fin 9 => vector (Fin.natAdd 28 i)
    (∀ i, readings profile (origin+i.val)=ParseBatchSort.value (fun j =>
      (controlEmitter F hk old live (withControls tail rest) source head).eval input (i,j))) →
    ∀ i : Fin 37, readings profile (controlsBase origin edges cells J ports+i.val)=t.controls i.val := by
  intro vector head tail output
  obtain ⟨primary,extra,_⟩ := sparse_argument_controls F hk old live rest source head tail input origin profile width output
  refine Fin.addCases (m:=28) (n:=9) (fun i => primary i) (fun j => ?_)
  have h : readings profile (controlsBase origin edges cells J ports+28+j.val)=t.controls (28+j.val) := extra j
  simpa only [Fin.val_natAdd,Nat.add_assoc] using h

/-- The stable marker certificate and signed directory fields survive the real
private-prefix stores and publication of the demand records before the geometry. -/
theorem open_directory_published {t : SignedTaskArena.Layout} {D : Directory.Layout} {frame origin next gap team b : ℕ}
    {m placed : Memory w} (pp lp : ℕ → ℕ × ℕ)
    (owner : Fin D.entries → Fin t.cube.cells) (header : Fin D.entries → BottomReports.BundleHeader)
    (rect : t.cube.cells+6*D.entries+t.cube.cells ≤ 2^b)
    (place : (privateLayout frame origin t.cube.cables t.cube.cells D.entries D.description gap).Image
      (readings m) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin) :
    let control := controlsBase origin t.cube.cables t.cube.cells D.entries (D.teams*D.sites)
    let table := bases origin t.cube.cables t.cube.cells D.entries
    let fields := t.OpenFields team frame table.ends control table.livePairs (D.teams*D.sites) D.entries
    let published := readings (Directory.ISA.publish placed frame next (D.directory pp lp))
    fields (readings m) → (∀ i : Fin 37, readings m (control+i.val)=t.controls i.val) →
      BottomReports.BundleSort.SectionSpec rect owner header (readings m) t.p.bundlePayload → control ≤ t.p.bundlePayload →
      fields published ∧ (∀ i : Fin 37, published (control+i.val)=t.controls i.val) ∧
      BottomReports.BundleSort.SectionSpec rect owner header published t.p.bundlePayload := by
  intro control table fields published frameOk controls sort payload
  have row := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
  have geometry (addr : ℕ) (hi : control ≤ addr) : published addr=readings m addr := by
    have eq : addr=control+(addr-control) := by omega
    rw [eq]
    exact congrArg Fin.val (directoryPublished_control (live:=D.teams*D.sites) (D.directory pp lp)
      place low (by omega) (addr-control))
  refine ⟨frameOk.transfer t (fun i hi => ?_),fun i => (geometry _ (Nat.le_add_right ..)).trans (controls i),
    sort.transfer (fun addr lo _ => geometry _ (payload.trans lo))⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  exact congrArg Fin.val (directoryPublished_low (D.directory pp lp) place (by omega) _ (by omega) (by omega))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorProgramCharge

/-! # The signed cell clock on the native sparse call and report programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open BorderVNP.Cube Cube.Physical Cube.TeamRowClock Crossing Packing.CellAddresses Packing.Directory
open CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacketGeometry
open DiagonalTallyCellReports Diagonal.ExternalSew.Fragments VPVNP.BurstRAM

/-- Identify the native compact task ordinals with the global cells selected by
the actual group-schedule owner words. -/
noncomputable def programOrder {C : ℕ} (l : CellControlRows.Layout) (mem : ℕ → ℕ)
    (owner : Fin C → ℕ) (team : ℕ) (cellCount : l.cells=C) (teamId : l.team=team)
    (owners : ∀ c : Fin C, l.owner mem c.val=owner c) :
    Fin (l.before mem l.cells) ≃ {c : Fin C // owner c=team} :=
  (TypedTaskBuilder.ownedOrder l.toLayout mem).symm.trans ((finCongr cellCount).subtypeEquiv
    (fun c => by change l.owner mem c.val=l.team ↔ owner (Fin.cast cellCount c)=team
                 rw [←owners,teamId]; rfl))

/-- The numeric ordinal used by the exterior encoder and the report scan is the
global cell returned by the seven-word row producer. -/
theorem programOrder_val {C : ℕ} (l : CellControlRows.Layout) (mem : ℕ → ℕ)
    (owner : Fin C → ℕ) (team : ℕ) (cellCount : l.cells=C) (teamId : l.team=team)
    (owners : ∀ c : Fin C, l.owner mem c.val=owner c) (i : Fin (l.before mem l.cells)) :
    ((programOrder l mem owner team cellCount teamId owners i).val).val =
      TypedTaskBuilder.globalCell l.toLayout mem i.val := by
  rw [TypedTaskBuilder.globalCell,dite_eq_left i.isLt]
  rfl

/-- Bound the three native argument passes, the probes of their published bursts,
and report preparation in the true compact cell order. All encoded and expanded
loads are charged to the crossing ends, installed deliveries and original power slots. -/
theorem programCharge_le {Site E I A P : Type} [Fintype A] [Fintype P]
    {s dim blocks b K h z ne np nc : ℕ} {bits : P → ℕ}
    {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
    {D : LengthDeclaration dim g.groups} {label : Fin g.cells → Label (dim+1) g.groups}
    {recv : A → Fin g.cells} {incoming : A → ℕ}
    (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (X w description : ℕ) (hw : 0 < w) (positive : 1 ≤ description)
    (pass : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256)
    (N : Network z P bits) (host : N.Site → Fin g.cells) (edgeID : N.Edge ↪ Fin ne)
    (portID : P ↪ Fin np) (ord : N.CrossingEdge host ≃ Fin nc)
    (cables : HostScatter.Layout) (bank supplied : ℕ → ℕ) (rows : List Row) (data : ℕ → ℕ → Bool)
    (rect : CableRows N host edgeID portID cables bank)
    (installed : RowLocations rows (Fin.val : Fin g.cells → ℕ) recv incoming)
    (cap : ∀ pair, load (cablePair ord (crossSrc N host) (crossDst N host) label)
      (crossWidth N host ∘ ord.symm) pair ≤ blocks*(h*b))
    (l : CellControlRows.Layout) (mem : ℕ → ℕ) (sl : Layout) (cells : ℕ → Owned)
    (places : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (cellCount : l.cells=g.cells) (teamId : l.team=team.val) (rowCount : sl.count=l.before mem l.cells)
    (source : ∀ c : Fin g.cells, assigned (teams.owners+(label c D.1).val)=team.val → (cells c.val).field.spans=spans (stream cables bank supplied rows) data c.val)
    (ordered : ∀ c : Fin g.cells, assigned (teams.owners+(label c D.1).val)=team.val → Ordered (cells c.val).field.width 0 (cells c.val).field.spans)
    (width : ∀ c : Fin g.cells, assigned (teams.owners+(label c D.1).val)=team.val → (cells c.val).field.width<2^w)
    (T : LiveWords.Template E I Site s (g.cells+1)) (site : Fin s → Fin (g.cells+1)) (arg : E → ℕ)
    (fields : Fin s → I → ℕ)
    (shape : TypedBatch.SourceFootprint (fun c => places c.val) (T.directory site arg fields))
    (p d : ℕ) (pf : (g.cells+1)+T.atoms.length+(g.cells+1) ≤ 2^p)
    (df : (g.cells+1)+(Schema.coords T.chunkLabels.length).length+(g.cells+1) ≤ 2^d)
    (rl : ReportLayout) (r : Fin g.cells → ReportCell rl) (cursor : Fin g.cells → LocalReportCursor)
    (bundleBase : Fin g.cells → ℕ) (memory : Fin g.cells → ℕ → ℕ)
    (rc : ∀ c : Fin g.cells, (places c.val).reports.length=rl.gadgets)
    (digits : ∀ c : Fin g.cells, ∀ v ∈ (places c.val).reports, v.length=rl.countWidth)
    (tail : ∀ c : Fin g.cells, assigned (teams.owners+(label c D.1).val)=team.val → (cells c.val).field.tail.length=(r c).tailWidth)
    (hidden : BitDelivery (fun j : (c : Fin g.cells) × Fin ((places c.val).boxes.filterMap Sum.getRight?).length => j.1)
      (fun _ => description) recv incoming)
    (bundles : BitDelivery (fun j : (c : Fin g.cells) × Fin (r c).bundles.length => j.1)
      (fun _ => description) recv incoming)
    (pub : Arg → Word w) (m mt : Memory w) (frameCount : (CellDispatch.Frame.ofMemory pub m).count=g.cells)
    (stored : ∀ i < l.before mem l.cells, (supplementalRow l mem sl cells places geom extra i).typed.cell.Stored m)
    (body : ∀ c < l.cells, l.owner mem c=l.team → ∀ j,
      (places c).headerWidth+(boxBody ((places c).factors j)).length ≤ description)
    (R H B : ℕ) (q : ReportCursor) (base : ℕ) (reportMem : ℕ → ℕ) :
    let owner := fun c : Fin g.cells => assigned (teams.owners+(label c D.1).val)
    ∀ owners : ∀ c : Fin g.cells, l.owner mem c.val=owner c,
    let order := programOrder l mem owner team.val cellCount teamId owners
    let reportRows := List.ofFn (fun i => r (order i).val)
    let os := fun i => cells (TypedTaskBuilder.globalCell l.toLayout mem i)
    let tasks := fun i => (supplementalRow l mem sl cells places geom extra i).typed
    (∀ c, owner c=team.val → extra c.val=bindingRows (r c).bundles (cursor c)) →
    (∀ c, owner c=team.val → bundleInputs w rl description (r c).bundles (cursor c) (bundleBase c) (memory c)) →
    (((c : {c : Fin g.cells // owner c=team.val}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) →
    cellInputs w description reportRows q base reportMem →
    Evaluator.ScheduleClock.sparseCallTicks sl os tasks (CellDispatch.Frame.ofMemory pub m) mt (l.before mem l.cells)+
      (prepareSetup.slots+cellTicks reportRows q+(writeFrame 32 60 61 35).slots) ≤
      5000*((w+1)*(2^p+2^d))+700000000*((w+1)*X)+500*(R*(H*B)) := by
  intro owner owners order reportRows os tasks bindings bundleInput original reportInput
  let field (c : Fin g.cells) := (cells c.val).field
  let volume := 2*(1000000*X/256)+X
  let limit := assignedSum owner team.val (fun c => (field c).prefix.length)
  have spansEq (c : Fin g.cells) (hc : owner c=team.val) : (field c).spans = _ := source c hc
  have active : assignedSum owner team.val (fun c => activeWidth (field c).spans) ≤ volume := by
    apply le_trans _ (active_load N host edgeID portID ord cables bank supplied rows data rect installed schedule image team X pass cap)
    rw [TypedBatch.assigned_eq_sum,TypedBatch.assigned_eq_sum]
    exact Finset.sum_le_sum fun c hc => (congrArg activeWidth (spansEq c (Finset.mem_filter.mp hc).2)).le
  have pos (c : Fin g.cells) (hc : owner c=team.val) (s : Span) (hs : s ∈ (field c).spans) : 0 < s.bits.length :=
    stream_positive cables bank supplied rows data c.val s (spansEq c hc ▸ hs)
  have prefixBound := team_prefix owner team.val w volume field ordered width pos active
  obtain ⟨publicWords,_⟩ := TypedBatch.real_geometry_counts_of_footprint T site arg fields places shape pf df owner team.val
  have tails : assignedSum owner team.val (fun c => (field c).tail.length) ≤ 2^p+R*(H*B) := by
    change assignedSum owner team.val (fun c => (cells c.val).field.tail.length) ≤ _
    apply le_trans _ (team_tails owner team.val order rl r (fun c => places c.val) rc digits publicWords original)
    rw [TypedBatch.assigned_eq_sum,TypedBatch.assigned_eq_sum]
    exact Finset.sum_le_sum fun c hc => (tail c (Finset.mem_filter.mp hc).2).le
  have rowFields (i : Fin (l.before mem l.cells)) : (os i.val).field=field (order i).val := by
    dsimp only [os,field]
    rw [programOrder_val l mem owner team.val cellCount teamId owners i]
  have compression := team_prepare owner team.val w volume (2^p+R*(H*B)) order field os rowFields pos active tails
  have native := prepared_nativeCharge_le schedule image team X w description hw positive pass l mem sl cells places geom
    extra cellCount teamId T site arg fields shape p d pf df rl r cursor bundleBase memory rc digits tail hidden bundles
    (CellDispatch.Frame.ofMemory pub m) m mt stored body limit R H B owners le_rfl bindings bundleInput original
  rw [frameCount] at native
  have incomingLoad := (assigned_input_bounds schedule image team X pass).1
  have reports := occurrence_charge owner team.val w description X positive order rl r recv incoming incomingLoad bundles
    (fun c => places c.val) publicWords rc digits R H B original q base reportMem reportInput
  have charged := Evaluator.sparse_cell_charge (by omega : g.cells≤2^p)
    ((l.before_le mem l.cells).trans_eq cellCount) prefixBound le_rfl native compression reports
  have actual : tasks = fun i => (os i).typed sl (Supplement.Batch.produced l mem places geom extra i).typed := rfl
  rw [actual,Evaluator.ScheduleClock.sparseCallTicks_eq_nativeCharge sl os (Supplement.Batch.produced l mem places geom extra),
    rowCount]
  exact charged

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedPointerReportRead

/-! # The signed source operand after a real native report on the selected packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Packing Packing.Inherited CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork RoutingISA

variable {σ Orig Port : Type} [Fintype σ] [Fintype Port]
    {s m n d k w entries D : ℕ} {bits : Port → ℕ} (a : SignedTaskArena.Layout)
    (F : Fields s m n a.cube.cells d k w σ) (boxes : Fin s → List (Source.Box Orig)) (entry : Fin entries → Fin s)
    (N : Network D Port bits) (cell : N.Site → Fin a.cube.cells) (state : N.Site → Site)
    (sites : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : Port ↪ Fin n)
    (x : σ → Bool) (physical : Represents N cell (fun v => (state v).size) sites edge port F x)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^w)
    (host : Fin entries → N.Site) (hosts : ∀ i, entry i=sites (host i))
    (old : ℕ → ℕ) (owners : ∀ i, old i.val=(cell (host i)).val)

open VPVNP.BurstRAM RoutingISA.Evaluator DiagonalTallyCellReports CellSparse.Packet.Source

include physical sizeFit hosts owners in
/-- The emitted original-site operand still points to the verifier body after
a complete native signed report. The selected quadratic gap absorbs every
charged report in this cell and every other cell uses its own stride. -/
theorem returned_pointer_body {order desc gadgets digits : ℕ} (hn : 1≤order)
    (wordFit : a.cube.stop < 2^w)
    (capacity : ∀ c, suppliedSize N cell c+order^2+
      (∑ j : Fin entries, if cell (host j)=c then desc else 0) ≤ a.cube.cellStride)
    (i : Fin entries) {frameBase ctl : ℕ} {axis : Fin (a.cube.n+1)}
    {l : ReportLayout} {reports : List (ReportCell l)} {q : ReportCursor} {mount : ℕ}
    {mem : Memory w} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : RoutingISA.Bank w}
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter frameBase ctl axis) l reports q)
    (seed : PreparedReportInput pub mem reports q mount) (r : Returns prepareCellReports pub mac reg mem)
    (tails : ∀ row∈reports, row.number=(cell (host i)).val → row.supplied=suppliedSize N cell (cell (host i)) ∧
      row.supplied+row.tailWidth≤TeamScales.width order (1/4))
    (hdr : ℕ) (fs : List Factor) :
    let slot := value (fun j => (frame F boxes entry a.cube.cellBank a.cube.cellStride (order^2) desc gadgets digits).eval x (.inr i,j))
    Delivered (description:=desc) (readings mem) slot hdr fs →
      Delivered (description:=desc) (readings r.val.2.2) slot hdr fs := by
  intro slot arrived
  let c := cell (host i)
  let bank := (a.cube.cellWriter frameBase ctl axis).bank c.val
  let start := slot-bank
  have limits := pointer_report_gap a F boxes entry N cell state sites edge port x physical sizeFit host hosts old owners
    (order^2) desc gadgets digits wordFit capacity i
  have low (t : ℕ) (ht : t≤order^2) : bank+suppliedSize N cell c+t ≤ slot := by
    simpa only [bank,CellBanks.Layout.bank,CubeArena.Layout.cellWriter,Nat.mul_comm c.val a.cube.cellStride] using limits.1 t ht
  have top : slot+desc≤bank+a.cube.cellStride := by
    simpa only [bank,CellBanks.Layout.bank,CubeArena.Layout.cellWriter,Nat.mul_comm c.val a.cube.cellStride] using limits.2.1
  have baseWord := low 0 (Nat.zero_le _)
  have address : bank+start=slot := by dsimp only [start]; omega
  have quart : TeamScales.width order (1/4) ≤ order := Nat.floor_le_of_le (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ (order:ℝ)) (by norm_num : (1/4:ℝ)≤1))
  have budget : order≤order^2 := by nlinarith
  have reserved (row : ReportCell l) (member : row∈reports) (same : row.number=c.val) :
      row.supplied+row.tailWidth ≤ start := by
    obtain ⟨width,charge⟩ := tails row member same
    change row.supplied=suppliedSize N cell c at width
    have enough := low row.tailWidth (by omega)
    omega
  have read : Delivered (description:=desc) (readings mem) (bank+start) hdr fs := address ▸ arrived
  have save := returned_opaque alloc seed r c start hdr fs (by change start+desc≤a.cube.cellStride; omega) reserved read
  change Delivered (description:=desc) (readings r.val.2.2) (bank+start) hdr fs at save
  rwa [address] at save

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI

end
