module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0537B
public import OAI.Computability.BorderVNP.PlaneProof.S0512B
public import OAI.Computability.BorderVNP.PlaneProof.S0519
public import OAI.Computability.BorderVNP.PlaneProof.S0472B
public import OAI.Computability.BorderVNP.PlaneProof.S0459B
public import OAI.Computability.BorderVNP.PlaneProof.S0492
public import OAI.Computability.BorderVNP.PlaneProof.S0524B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedNativeSources

/-! # Restoring the native source and its certified report and geometry together -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val



local notation3 (prettyPrint := false) "front(" f ")" => routedBareTuple routed f
local notation3 (prettyPrint := false) "Inputs(" z ")" =>
  ∀ u, PinStart.SparseSource id (fun j => (B (Sigma.fst z) j).start) (Sigma.snd z u)

set_option maxHeartbeats 900000 in
/-- Retain the exact data chosen at the routed report and the evidence about
its marker rows, signed private width and published report. This operation is
defined on every original bare visit, including arbitrarily chosen reports. -/
noncomputable def PreparedHistoryDecoder.issuedSources
    (Data : (z : Bare) → (Inputs(z)) → Type*)
    (make : ∀ f : Issued, Σ source : Inputs(front(f)), Data (front(f)) source)
    (z : Bare) : Σ source : Inputs(z), Data z source :=
  decoder.issuedNative routed (fun a => Σ source : Inputs(a), Data a source) make z

/-- At a source tuple, all the original sparse inputs and the proofs about
the actual geometric arrays are recovered at once. -/
theorem PreparedHistoryDecoder.issuedSources_routed
    (Data : (z : Bare) → (Inputs(z)) → Type*)
    (make : ∀ f : Issued, Σ source : Inputs(front(f)), Data (front(f)) source)
    (f : Issued) : decoder.issuedSources routed Data make (front(f)) = make f :=
  decoder.issuedNative_routed routed (fun a => Σ source : Inputs(a), Data a source) make f

set_option maxHeartbeats 900000 in
/-- On the positive jointly supported part, the same family of inputs is
available before choosing a private continuation. The retained certificate
is indexed by these precise inputs and their reached team memories. -/
noncomputable def PreparedHistoryDecoder.supportedIssuedSources
    (Data : (z : Bare) → (Inputs(z)) → Type*)
    (make : ∀ f : Issued, Σ source : Inputs(front(f)), Data (front(f)) source)
    (x : {ext // PositiveExterior G args pin w ext ∧ active ext})
    (p : PinStart.JointPrefix id (fun u => (B ⟨x.val,x.property.1⟩ u).start)) :
    let z : Bare := ⟨⟨x.val,x.property.1⟩,p⟩
    Σ source : Inputs(z), Data z source :=
  decoder.issuedSources routed Data make ⟨⟨x.val,x.property.1⟩,p⟩

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeOwnerBank

/-! # Physical receiving-team words at the signed task builder

The two-word cell directory precedes the transfer records, the private receiving
banks and the signed fragment arrays. Its owner column survives every report
choice and the subsequent stable fragment bucket.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports
open FragmentRows

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}

/-- Every signed report return leaves the lower region intact apart from the
single descriptor count. The actual tape is recovered from the return, so the
claim applies to arbitrary digits, use flags, and empty owner lists. -/
theorem report_return_before_cells {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub m cs q description) (alloc : ReportAllocation pre post banks l cs q)
    (r : Returns prepareCellReports pub mac s m) {x : ℕ} (low : x<banks.bankStart) (ne : x≠l.frame+35) :
    r.val.2.2 x=m x := by
  let E := reportReturnEquiv seed mac s
  let tape := E.symm r
  have eq : E tape=r := E.apply_symm_apply r
  have im := (reportReturnEquiv_spec seed mac s tape).2.2
  rw [prepareWrites_image] at im
  have allocated : ReportAllocation pre post banks l (cellsOfTape cs tape) q := alloc.tape _ _
  rw [←eq]
  exact ReaderKept.afterReports_word allocated im x low ne

variable {a : SignedTaskArena.Layout} {ctl u v k : ℕ}
local notation "head" => readings pub 0
local notation "f" => FragmentRows.Layout.fromFrame head (readings m)

/-- The emitter publishes only its occupied count at control slot 29 below the
fragment arena. The following bucket retains every other word below the cells. -/
theorem fragment_return_before_cells (fit : (f).Fits w (readings m)) (ptr : readings m (head+92)=ctl)
    (words : ∀ i : Fin 37, readings m (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (cables : (f).host.count=a.cube.cables)
    (raw : readings m (head+9) ≤ a.cube.maxRows) (cells : readings m (head+11)=a.cube.cells)
    (high : a.endAddress w u v k < 2^w)
    (r : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m)
    {x : ℕ} (low : x<a.cube.cellBank) (ne : x≠ctl+29) : readings r.val.2.2 x=readings m x := by
  have order := a.sparse_order place.cells
  have below : ctl+37 ≤ a.fragments.quads := place.beforeBank.trans (order.1.trans order.2.1)
  obtain ⟨e,_,out⟩ := emission_of_return pub mac s m a fit ptr words place.beforeControl below cables raw cells high r.property
  rw [←out]
  have control : (f).control=ctl := ptr
  exact e.original x (control ▸ ne) (.inl (low.trans_le (order.1.trans order.2.1)))

variable {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    {R team offsets live ports bundles b : ℕ} {axis : Fin (a.cube.n+1)}
    {input orig written : ℕ → ℕ} {l : ReportLayout} {q : ReportCursor}
    {cs : List (ReportCell l)} {description : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)

local notation "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local notation "banks" => a.cube.cellWriter head ctl axis
local notation "weights" => LocalRow.weightLayout a.cube head axis.val
local notation "teams" => LocalRow.teamLayout a.cube R

/-- The exact word input of the real task builder on a complete signed return
is the owner column published by the actual checked team schedule. The owned
handoff supplies the protected public tables, and all following word images
are recovered from the consecutive native returns. -/
theorem owner_bank_on_visits (V : SignedPrep.Visits id pub mac s m)
    (entry : NativeEntry a.cube head ctl axis R input orig written)
    (kept : CubeAllocation.HostRetention a.cube head orig written (readings V.owned.val.2.2))
    (openRoom : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after banks l cs q)
    (place : a.SparsePlacement head ctl)
    (fit : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (words : ∀ i : Fin 37, readings V.reports.val.2.2 (ctl+i.val)=a.controls i.val)
    (cables : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).host.count=a.cube.cables)
    (raw : readings V.reports.val.2.2 (head+9) ≤ a.cube.maxRows)
    (cells : readings V.reports.val.2.2 (head+11)=a.cube.cells) (high : a.endAddress w u v k < 2^w) :
    let parts := (argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
    ∃ scheduled, GroupWeights.ScheduleResult weights teams input scheduled ∧
      ∀ c : Fin a.cube.cells, readings parts.1.val.2.2 ((banks).dest+2*c.val)=
        (banks).written scheduled (banks).cells ((banks).dest+2*c.val) := by
  intro parts
  obtain ⟨scheduled,actual,dir⟩ := entry.image
  refine ⟨scheduled,actual,fun c => ?_⟩
  let x := a.cube.hostDirectory+2*c.val
  obtain ⟨hh,lab,gw,ow,pair,host,_,_⟩ := a.cube.writer_order
  have lt := c.isLt
  have bankEnd := a.open_table_order.2.1
  have floor := kept.primary
  have lower : a.cube.publicBase ≤ x := by dsimp only [x]; omega
  have records : x<a.cube.records := by dsimp only [x]; omega
  have inside : x<a.cube.cellBank := by dsimp only [x]; omega
  have gt : head+112 ≤ x := by omega
  have above : ctl+37 ≤ x := by have := openRoom.controlEnd; omega
  have cut := fragment_return_before_cells fit ptr words place cables raw cells high parts.1 inside (by omega)
  have frame : l.frame=head := seed.framePointer.symm
  have reports := report_return_before_cells seed alloc V.reports (x:=x) inside (by omega)
  have img : readings V.controls.val.2.2=(H).image head (readings V.owned.val.2.2) :=
    ((OpenSuffix.run (H) ready).sound V.controls.property).2
  have clear := a.open_image_low owner header position x inside (by omega)
  have pairEnd : (a.cube.pairWriter head).table+3*(a.cube.pairWriter head).count=a.cube.hostDirectory := by
    change a.cube.pairDirectory+3*(a.cube.alphabet*a.cube.alphabet)=a.cube.pairDirectory+3*a.cube.alphabet^2
    rw [pow_two]
  exact cut.trans ((congrArg Fin.val reports).trans ((congrFun img x).trans (clear.trans
    ((kept.tables x lower records).trans (dir.pairRows.outside x (.inr (by dsimp only [x]; omega)))))))

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveCoreSignedDirectory

/-! # Global original-cell ordinals at the actual signed arena's host and bundle boundaries -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory Cube.Physical.NativeAssignments

variable (t : Layout) {frame offsets control live ports bundles b T : ℕ}
    (host : Fin bundles → Fin t.cube.cells) (source : Fin T → Fin bundles → ReportBundle)
    (m : Fin T → ℕ → ℕ)

local notation3 "D" => t.bundleLayout frame control bundles
local notation3 "rows" u => t.controlRows (Fin.val u) frame offsets control live ports
local notation3 "before" u => OpenSuffix.hostImage frame (m u)
local notation3 "report" => reportLayout t.before t.after frame control t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop

variable (place : ∀ u : Fin T, OpenSuffix.Placement
    (t.openInputs u.val frame offsets control live ports bundles b host (fun j => (source u j).header))
    t.cube t.before frame (m u))

include place in
/-- The first word of the installed host-directory record survives the cable
scatter and stable bundle publication. It is the exact owner word read while
enumerating the compact report rows. -/
theorem Layout.receivedOwnerWord (u : Fin T) (c : Fin t.cube.cells) :
    (rows u).owner (grouped D host (source u) (before u)) c.val = m u (t.cube.hostDirectory+2*c.val) := by
  let address := t.cube.hostDirectory+2*c.val
  have limit : address<t.cube.cellBank := by
    have := t.open_table_order.2.1
    have := c.isLt
    dsimp [address]
    omega
  exact t.open_bundle_low (team:=u.val) (b:=b) host (fun j => (source u j).header) (place u) address limit

variable (team : Fin t.cube.cells → Fin T) (installed : ∀ u (c : Fin t.cube.cells),
    m u (t.cube.hostDirectory+2*c.val)=(team c).val)
    (digits : Fin T → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)

/-- The actual signed report layout on all teams, including empty owned rows,
with its global bijection derived from the original physical owner column. -/
noncomputable def Layout.receivedRows : ReceivedRows (fun _ : Fin T => report) t.cube.cells :=
  ReceivedRows.ofDirectories _ (fun _ => D) (fun u => rows u) (fun _ => host) source (fun u => before u)
    digits team (fun _ => rfl) (fun _ => rfl)
    (fun u c => (t.receivedOwnerWord host source m place u c).trans (installed u c))

local notation3 (prettyPrint := false) "actualRows" => t.receivedRows (b:=b) (frame:=frame) (offsets:=offsets) (control:=control) (ports:=ports) (live:=live) host source m place team installed digits

/-- The compact ordinal on this actual arena belongs to its executing team. -/
theorem Layout.receivedRows_owner (u : Fin T) (i : Fin ((actualRows).cells u).length) :
    team ((actualRows).order ⟨u,i⟩)=u :=
  ReceivedRows.ofDirectories_owner (fun _ : Fin T => report) (fun _ => D) (fun u => rows u) (fun _ => host)
    source (fun u => before u) digits team (fun _ => rfl) (fun _ => rfl)
    (fun u c => (t.receivedOwnerWord host source m place u c).trans (installed u c)) u i

/-- The actual stable producer chooses the original one-copy sources of this
global cell in their source order. -/
theorem Layout.receivedRows_bundles (u : Fin T) (i : Fin ((actualRows).cells u).length) :
    (((actualRows).cells u).get i).bundles =
      (Packing.BundleDirectory.sourceRows host ((actualRows).order ⟨u,i⟩).val).map (source u) :=
  ReceivedRows.ofDirectories_bundles (fun _ : Fin T => report) (fun _ => D) (fun u => rows u) (fun _ => host)
    source (fun u => before u) digits team (fun _ => rfl) (fun _ => rfl)
    (fun u c => (t.receivedOwnerWord host source m place u c).trans (installed u c)) u i

/-- The owner's value on the owned traversal's output comes from the actual
directory entry computed by the native schedule, at the same global cell. -/
theorem Layout.retainedOwner {R : ℕ} {axis : Fin (t.cube.n+1)} {input initial written returned : ℕ → ℕ}
    (entry : Evaluator.NativeEntry t.cube frame control axis R input initial written)
    (retention : CubeAllocation.HostRetention t.cube frame initial written returned) (c : Fin t.cube.cells) :
    returned (t.cube.hostDirectory+2*c.val)=(t.cube.receivingOwner frame axis R input c.val).val := by
  obtain ⟨_,_,directory⟩ := entry.image
  obtain ⟨_,labels,weights,owners,pair,host,_,_⟩ := t.cube.writer_order
  have bound := c.isLt
  have saved := retention.tables (t.cube.hostDirectory+2*c.val) (by omega) (by omega)
  exact saved.trans (by simpa only [Nat.mul_comm c.val 2] using (directory.hostRows c.val bound).1)

/-- Construct the global row bijection directly on the installed receiving
owner of the native header and its actual retained host-table words. -/
noncomputable def Layout.receivedEntryRows {R : ℕ} (axis : Fin (t.cube.n+1))
    (payload : Fin (R+1) → Fin bundles → ReportBundle)
    (returned initial written : Fin (R+1) → ℕ → ℕ) (input : ℕ → ℕ)
    (placed : ∀ u, OpenSuffix.Placement (t.openInputs u.val frame offsets control live ports bundles b host
      (fun j => (payload u j).header)) t.cube t.before frame (returned u))
    (entry : ∀ u, Evaluator.NativeEntry t.cube frame control axis R input (initial u) (written u))
    (retention : ∀ u, CubeAllocation.HostRetention t.cube frame (initial u) (written u) (returned u))
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool) :
    ReceivedRows (fun _ : Fin (R+1) => report) t.cube.cells :=
  t.receivedRows host payload returned placed (fun c => t.cube.receivingOwner frame axis R input c.val)
    (fun u => t.retainedOwner (entry u) (retention u)) counts

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end
