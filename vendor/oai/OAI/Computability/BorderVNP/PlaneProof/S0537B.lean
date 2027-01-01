module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0528
public import OAI.Computability.BorderVNP.PlaneProof.S0445
public import OAI.Computability.BorderVNP.PlaneProof.S0513B
public import OAI.Computability.BorderVNP.PlaneProof.S0530
public import OAI.Computability.BorderVNP.PlaneProof.S0529
public import OAI.Computability.BorderVNP.PlaneProof.S0446B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarFrontRates

/-! # Uniform route and header bounds on each selected calendar reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Epoch Packing Diagonal.ExternalSew PackedHistoryCircuit.Normalized
open Filter TeamScales TeamContraction ProcessorSlots RoutingISA RoutingISA.Evaluator.ScheduleClock
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar Cover

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} (cube : FixedCube K) {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1))
    (φ : K →+* F) (q : ℕ) {hm : 0 < m} {adv : ℕ → ℕ}

/-- The actual common-header width and the native path estimate for all readers of this batch. -/
def CalendarPrefixRatesAt (c charge n : ℕ) : Prop :=
  CoreAt scales.α ((scales.τ:ℝ)/5) n ∧
      ∀ {l : ℕ}, n=l+1 → ∀ {header C A₀ a B₀ b₀ J j coeff addr power cut factor : ℕ}
        (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))
        {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
        (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
          (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
          (adv (adviceScale b.σ b.ρ (l+1))+6))
        (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge),
        ((cal.frozenLayout chart reader chargeFit).header:ℝ) ≤ stretch b.ρ (l+1)*((l+1:ℕ):ℝ)^(24/25:ℝ)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 500000 in
/-- One cutoff controls the true link header and the route evaluator for all physical
calendar readers at every later length. -/
theorem JointSchedule.eventually_calendar_prefix_rates (poly : PolynomiallyBounded adv) (c charge : ℕ) :
    ∀ᶠ n : ℕ in atTop, CalendarPrefixRatesAt cube b φ q (hm:=hm) (adv:=adv) c charge n := by
  have positive : 0 < (scales.α:ℝ) := by exact_mod_cast scales.alpha_pos
  have route := eventually_core_at (α:=(scales.α:ℝ)) (ξ:=(scales.τ:ℝ)/5) (by linarith [scales.tau_small])
  filter_upwards [route,b.eventually_common_route_header (aux:=φ ∘ cube.table) (q:=q) cube adv poly c charge] with n core fit
  unfold CalendarPrefixRatesAt
  refine ⟨core,?_⟩
  intro l eqn header C A₀ a B₀ b₀ J j coeff addr power cut factor cal ord common chart prime alg reader chargeFit
  subst n
  rw [(cal.frozenLayout_fields chart reader chargeFit).1]
  exact (fit.2 chart reader chargeFit).2.1

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalRoutedIssuedInputs

/-! # Native sources on the actual restored broadcast, pins and reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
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
  (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val


/-- Original complete tuple from the routed report inverse. In particular the
public bank, register file and final report memory of each team are those of
the actual pinned return. -/
noncomputable def routedBareTuple (f : Issued) : Bare :=
  let i := f.1
  let q := f.2.1
  let v := f.2.2.1
  let claim := f.2.2.2.1
  let rows := f.2.2.2.2
  let source := (routed i q claim).symm ⟨v,rows⟩
  let x := (headers).symm ⟨(⟨code q,source.1,claim⟩ : Fields),source.2.1⟩
  ⟨x,fun u => ⟨(G.jointGuess ib hb sb).symm i u,source.2.2 u⟩⟩

/-- Rewrite the bare decoder inverse to the original physical return even
when the cell directories and their dependent witnesses vary with history. -/
theorem PreparedHistoryDecoder.bare_eq_routed (f : Issued) :
    (decode).symm f = routedBareTuple routed f := by
  rcases f with ⟨i,q,v,claim,reports⟩
  exact PreparedHistoryDecoder.bare_restored gen id G pub reg pin L headerWidth code args fixed hw size base fit B routed decoder i q v claim reports

/-- Read every issued field from the same bare tuple and use the actual
native routed returns as the definitional inverse. -/
noncomputable def PreparedHistoryDecoder.issuedEquiv : Bare ≃ Issued where
  toFun := decode
  invFun := routedBareTuple routed
  left_inv z := (decoder.bare_eq_routed routed ((decode) z)).symm.trans ((decode).symm_apply_apply z)
  right_inv f := (congrArg (decode) (decoder.bare_eq_routed routed f).symm).trans ((decode).apply_symm_apply f)

/-- Assemble native input data on each source tuple, before any team crosses
into a private cell. This covers fields as well as ownership receipts whose
types mention the actual final RAM. -/
noncomputable def PreparedHistoryDecoder.issuedNative (Data : Bare → Sort*)
    (build : ∀ f : Issued, Data (routedBareTuple routed f)) (z : Bare) : Data z :=
  (Equiv.piCongrLeft' Data (decoder.issuedEquiv routed)).symm build z

/-- Reading the recovered tuple returns exactly the physical source payload. -/
theorem PreparedHistoryDecoder.issuedNative_routed (Data : Bare → Sort*)
    (build : ∀ f : Issued, Data (routedBareTuple routed f)) (f : Issued) :
    decoder.issuedNative routed Data build (routedBareTuple routed f) = build f :=
  congrFun ((Equiv.piCongrLeft' Data (decoder.issuedEquiv routed)).apply_symm_apply build) f

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentTaskDirectoryReturn

/-! # Typed input fields and numerical room on each native stable-bucket return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM FragmentRows

variable {w u v k ctl team offsets live ports : ℕ} (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (a : SignedTaskArena.Layout)
local notation "head" => readings pub 0
local notation "mem" => readings m
local notation "f" => FragmentRows.Layout.fromFrame head mem
local notation "task" => a.tasks team head offsets ctl

/-- Every native return of the joined fragment emitter and bucket has the
exact field loads and numeric room used by the next task builder. The two
predicates refer to the actual output memory of that particular return. -/
theorem task_inputs_of_return_owned (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (cables : (f).host.count = a.cube.cables)
    (raw : mem (head+9) ≤ a.cube.maxRows) (cellCount : mem (head+11)=a.cube.cells)
    (high : a.endAddress w u v k < 2^w)
    (outer : (a.controlRows team head offsets ctl live ports).Fields mem)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(task).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem (some team))
    (x : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m) :
    (task).Fields (readings x.val.2.2) ∧ (task).Room (readings x.val.2.2) w := by
  have order := a.sparse_order place.cells
  have below : ctl+37 ≤ a.fragments.quads := place.beforeBank.trans (order.1.trans order.2.1)
  obtain ⟨e,_,out⟩ := emission_of_return pub mac s m a fit ptr words place.beforeControl below
    cables raw cellCount high x.property
  rw [←out]
  exact ⟨e.task_fields ptr place outer calls tasks words,e.task_room_owned ptr place geometry high⟩

/-- A source bounded at every cell supplies the same native task-builder input. -/
theorem task_inputs_of_return (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (cables : (f).host.count = a.cube.cables)
    (raw : mem (head+9) ≤ a.cube.maxRows) (cellCount : mem (head+11)=a.cube.cells)
    (high : a.endAddress w u v k < 2^w)
    (outer : (a.controlRows team head offsets ctl live ports).Fields mem)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(task).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem)
    (x : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m) :
    (task).Fields (readings x.val.2.2) ∧ (task).Room (readings x.val.2.2) w :=
  task_inputs_of_return_owned pub mac s m a fit ptr words place cables raw cellCount high outer calls tasks (geometry.atTeam team) x

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveCoreDirectories

/-! # Enumerating the original cell banks from the compact native report directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open RoutingISA TypedTaskBuilder DiagonalTallyCellReports ReportDirectory Packing.BundleDirectory
open Packing.BottomReports CellSparse
open scoped Classical

variable {T C : ℕ} (layout : Fin T → ReportLayout)
    (d : Fin T → Packing.BundleDirectory.Layout) (rows : Fin T → CellControlRows.Layout)
    (host : ∀ u, Fin (d u).bundles → Fin (d u).cells) (source : ∀ u, Fin (d u).bundles → ReportBundle)
    (prior : Fin T → ℕ → ℕ) (digits : ∀ u, ℕ → Fin (layout u).gadgets → Fin (layout u).countWidth → Bool)
    (team : Fin C → Fin T)
    (size : ∀ u,(rows u).cells=C) (nativeTeam : ∀ u,(rows u).team=u.val)
    (stored : ∀ u (c : Fin C),(rows u).owner (grouped (d u) (host u) (source u) (prior u)) c.val=(team c).val)

local notation3 "middle" u => grouped (d u) (host u) (source u) (prior u)
local notation3 "directory" u => directoryCells (d u) (rows u) (layout u) (host u) (source u) (middle u) (digits u)

private theorem atDirectory (u : Fin T) (i : Fin (directory u).length) :
    (directory u).get i = directoryCell (d u) (rows u) (layout u) (host u) (source u)
      (middle u) (digits u) (globalCell (rows u).toLayout (middle u) i.val) :=
  List.get_ofFn _ i

private noncomputable def localOrder (u : Fin T) :
    Fin (directory u).length ≃ {c : Fin C // team c=u} := by
  refine (finCongr (List.length_ofFn)).trans ((ownedOrder (rows u).toLayout (middle u)).symm.trans
    (Equiv.subtypeEquiv (finCongr (size u)) ?_))
  intro j
  change (rows u).owner (middle u) j.val=(rows u).team ↔ team (Fin.cast (size u) j)=u
  rw [nativeTeam u,← Fin.val_inj,← stored u (Fin.cast (size u) j)]
  rfl

/-- The actual marker-free grouped directory and compact native owner scan
enumerate every original cell exactly once, using their global cell numbers.
Only the stored owner words and team frame numbers enter this proof. -/
noncomputable def ofDirectories : ReceivedRows layout C where
  cells := fun u => directory u
  order := (Equiv.sigmaCongrRight (localOrder layout d rows host source prior digits team size nativeTeam stored)).trans
    (Equiv.sigmaFiberEquiv team)
  number := by
    intro u i
    have lim : i.val < (rows u).before (middle u) (rows u).cells := by
      simpa only [directoryCells,List.length_ofFn] using i.isLt
    change ((directory u).get i).number=(localOrder layout d rows host source prior digits team size nativeTeam stored u i).val.val
    rw [atDirectory layout d rows host source prior digits u i]
    change globalCell (rows u).toLayout (middle u) i.val=_
    rw [globalCell,dite_eq_left lim]
    rfl

local notation3 "received" => ofDirectories layout d rows host source prior digits team size nativeTeam stored

/-- The grouped native directory presents this cell on its actual owning team. -/
theorem ofDirectories_owner (u : Fin T) (i : Fin ((received).cells u).length) :
    team ((received).order ⟨u,i⟩)=u :=
  (localOrder layout d rows host source prior digits team size nativeTeam stored u i).property

/-- At its global numeral the emitted row has precisely the stable filter of
all original bundle source ordinals, even if the filter is empty. -/
theorem ofDirectories_bundles (u : Fin T) (i : Fin ((received).cells u).length) :
    (((received).cells u).get i).bundles =
      (sourceRows (host u) ((received).order ⟨u,i⟩).val).map (source u) := by
  rw [← (received).number u i]
  change ((directory u).get i).bundles=(sourceRows (host u) ((directory u).get i).number).map (source u)
  rw [atDirectory layout d rows host source prior digits u i]
  rfl

/-- On the actual one-copy physical payload, the stable group has exactly the
marked copy count required by the native private validator. Its uses may be
resampled on any candidate report tape. -/
theorem ofDirectories_useCount (u : Fin T) (i : Fin ((received).cells u).length)
    (bundle : Fin (d u).bundles → Bundle) (body : Fin (d u).bundles → List Factor)
    (bank : Fin (d u).bundles → ℕ → Bool)
    (payload : ∀ j,source u j=physicalBundle (bundle j).header (body j) (bundle j).factors (bank j))
    (tape : ℕ → Bool) (offset : ℕ) :
    ((tapeBundles tape offset (((received).cells u).get i).bundles).map ReportBundle.useCount).sum=
      (((sourceRows (host u) ((received).order ⟨u,i⟩).val).map bundle).map Bundle.useBits).sum := by
  rw [ofDirectories_bundles]
  simp only [tapeBundles_useCount,List.map_map,Function.comp_def,payload,physicalBundle,ReportBundle.useCount,
    positions_length,Bundle.useBits]

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end
