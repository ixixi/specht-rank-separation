module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0523B
public import OAI.Computability.BorderVNP.PlaneProof.S0513
public import OAI.Computability.BorderVNP.PlaneProof.S0402B
public import OAI.Computability.BorderVNP.PlaneProof.S0461
public import OAI.Computability.BorderVNP.PlaneProof.S0491B
public import OAI.Computability.BorderVNP.PlaneProof.S0524
public import OAI.Computability.BorderVNP.PlaneProof.S0488
public import OAI.Computability.BorderVNP.PlaneProof.S0474B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorSignedRouteValue

/-! # Exact field contraction after the distributed routing return

The genuine installer and owned-group paths exhaust the private words over
the received common broadcast. Their local continuation clocks begin at the
actual returned memory. An unused slot with a nonzero end kills its whole
team product. On the remaining paths, the local validators and the scalar
calls compute the corresponding public word's field value.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout.SignedRouteReceipt

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter
open Padding.Banks NativeIntervals FiniteEvaluator RoutingISA VPVNP.BurstRAM
open scoped BigOperators Classical

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable {V : FieldRawLayout L S} {R : ℕ} {raw : V.Raw R} {codec : Cells.Codec} (a : SignedRouteReceipt V R raw codec)

local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "group" => V.owners R (Sigma.fst (Prod.fst raw))
local notation "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis group
local notation "Choice" => CubeTriple.Fiber (Sigma.snd (Prod.fst raw))
local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock (SignedRouteReceipt.length a)

/-- One genuine return of the installed field deck and owned-group traversal per team. -/
abbrev Returns := (u : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups a.table)
  (a.pub u) a.macros (a.regs u) (a.original u)

/-- The returned physical history for a particular private assignment, including
the actual choice bits, charged local clock, signed input addresses and native bank words. -/
structure Reached (f : Choice) (paths : a.Returns) : Prop where
  trace : ∀ u, DiagonalResidueRAM.TraceOK (paths u).val.1 (((enc f.val).2 u).val) (paths u).val.1.length
  cost : ∀ u, traceCost (paths u).val.1 ≤ (CubeDeck.install a.table).slots+
    V.ownedTicks R raw a.header a.profile a.cells a.cables a.maxRows a.stride a.pub u
  prepared : ∀ u, CubePacket.Prepared (a.inputs f u) (a.pub u) (paths u).val.2.2
  sources : ∀ u, CubePacket.Sources (a.inputs f u) (a.signedArena.tasks u.val (readings (a.pub u) 0) (a.offsets u) (a.control u))
  views : ∀ u x, group (x.row axis).1=u →
    (V.bankData R (V.withPrivate R raw f) a.arena.header.packetBase a.arena.singleBank).Holds (paths u).val.2.2 x

variable (interval : NativeIntervals.Layout) (dir : ℕ → ℕ)
variable (paths : a.Returns)
local notation "ram" => fun u : Fin (R+1) => Prod.snd (Prod.snd (Subtype.val (paths u)))
local notation "pad" => fun u : Fin (R+1) => Padding.Layout.fromFrame (Fin.val (SignedRouteReceipt.pub a u 0)) (readings (ram u))

/-- Input words checked by the padding guards even on rejecting paths. They
are independent of the existence of a passing report or cell-call continuation. -/
structure PaddingReads where
  /-- Actual inputs of the four opening instructions at each team. -/
  stage : Fin (R+1) → OpenSuffix.Inputs
  ready : ∀ u, OpenSuffix.Ready (stage u) (a.pub u 0).val (readings (ram u)) a.w
  packets : ∀ u, (pad u).packets=a.arena.header.packetBase
  singles : ∀ u, (pad u).singles=a.arena.singleBank
  header : ∀ u, Padding.TailHeader axis group Fin.valEmbedding u (pad u) (readings (ram u))
    (fun j => dir (interval.widths+j)) L.blocks L.bitWidth L.copies L.alternatives L.supply

variable {row : Fin L.count ↪o Fin interval.count} {cells : L.Cell ↪ ℕ} {hz : L.alphabet^(L.dimension+1)=interval.alphabet}
variable {before : ℕ → ℕ}
variable (physical : PhysicalRows N L.cell interval before L.order row cells L.label (productCode L.dimension L.alphabet interval.alphabet hz))
variable (widths : interval.Image before interval.count dir)
variable (bank : Ports bits) (prep : Code)

local notation "assembled" => Code.seq (openCells (SignedRouteReceipt.table a)) (Code.seq prep privateReturns)

/-- Native per-team source records required only once every unused bit of the
recovered public assignment passes. The record carries the report-path
bijection, operand reads, call budgets and finite field labels. -/
noncomputable abbrev TeamPreparation (f : Choice) (u : Fin (R+1)) :=
  OwnedContinuation.PreparedTeam V R (V.withPrivate R raw f) bank (V.publicFiberEquiv R raw f).val u
    a.header a.profile a.cells a.cables a.maxRows a.stride a.table a.params codec prep (a.pub u)
    (paths u).val.2.1 (paths u).val.2.2 a.length (a.ticks u-traceCost (paths u).val.1) a.burst a.clock

include physical widths in
/-- The product at this reached native family is the public word's value,
including vanishing when a nonzero padded end fails at its responsible team. -/
theorem private_product (f : Choice) (reach : a.Reached f paths) (head : a.PaddingReads interval dir paths) (hw : 0<a.w)
    (passing : FieldSiteDirectory.pinsPass L (V.owners R) (V.withPrivate R raw f).1 →
      ∀ u, Nonempty (a.TeamPreparation paths bank prep f u)) :
    (∏ u, boundedWeight (a.pub u) lib ret fuel (OwnedContinuation.codeFor prep) (paths u).val.2.1 (paths u).val.2.2
      (a.ticks u-traceCost (paths u).val.1) a.burst a.clock)=V.publicValue R bank (V.publicFiberEquiv R raw f).val := by
  let next := V.withPrivate R raw f
  let z := (V.publicFiberEquiv R raw f).val
  have decode : V.readPublic R z=next.1 := V.readPublic_fiber R raw f
  have seen (u : Fin (R+1)) (v : View L.dimension L.alphabet L.blocks (L.copies*L.bitWidth))
      (owns : group (v.row axis).1=u) : (V.bankData R next (pad u).packets (pad u).singles).Holds (ram u) v := by
    rw [head.packets u,head.singles u]
    exact reach.views u v owns
  have guards := V.padding_valid_iff R next physical widths a.pub ram hw seen head.header
  rw [V.public_eq_owned R a.table a.fixed bank z,decode]
  by_cases ok : FieldSiteDirectory.pinsPass L (V.owners R) next.1
  · rw [ite_eq_left ok]
    apply Finset.prod_congr rfl
    intro u _
    obtain ⟨team⟩ := passing ok u
    exact team.passing_public a.fixed decode (reach.prepared u) ((guards.mpr ok) u)
  · rw [ite_eq_right ok]
    obtain ⟨u,fail⟩ := not_forall.mp (mt guards.mp ok)
    exact Finset.prod_eq_zero (Finset.mem_univ u) (OwnedContinuation.rejected_stage (F:=F) (a.pub u) a.length
      (paths u).val.2.1 (paths u).val.2.2 codec prep (head.stage u) (head.ready u) (a.ticks u-traceCost (paths u).val.1)
      a.burst a.clock fail)

/-- Reindex the complete reached history family by the accepted word fiber.
The attained prefix certifies the exact memory and residual clock at each team. -/
theorem sum_reached
    (localValue : ∀ f (h : a.Returns), a.Reached f h →
      (∏ u, boundedWeight (a.pub u) lib ret fuel (OwnedContinuation.codeFor prep) (h u).val.2.1 (h u).val.2.2
        (a.ticks u-traceCost (h u).val.1) a.burst a.clock)=V.publicValue R bank (V.publicFiberEquiv R raw f).val) :
    letI := Fintype.ofEquiv _ (V.publicFiberEquiv R raw)
    (∏ u, boundedWeight (a.pub u) lib ret fuel assembled (a.regs u) (a.original u) (a.ticks u) a.burst a.clock)=
      ∑ z : V.PublicFiber R raw, V.publicValue R bank z.val := by
  let := Fintype.ofEquiv _ (V.publicFiberEquiv R raw)
  obtain ⟨E,actual,value⟩ := a.product_stage prep
  rw [value]
  refine (Finset.sum_congr rfl fun f _ => ?_).trans ((V.publicFiberEquiv R raw).sum_comp (fun z => V.publicValue R bank z.val))
  have cut := (actual f).1
  exact localValue f (E f) ⟨fun u => (cut u).1,fun u => (cut u).2.1,fun u => (cut u).2.2.1,
    fun u => (cut u).2.2.2.1,fun u => (cut u).2.2.2.2⟩

include physical widths in
/-- The all-team field weight of the remaining actual native program is the
sum over exactly the checked public words with this declaration and these
transmitted common lists. The theorem applies to the executed preparation
code and its selected slot-zero decoder. -/
theorem value_stage (hw : 0<a.w)
    (padding : ∀ f (h : a.Returns), a.Reached f h → Nonempty (a.PaddingReads interval dir h))
    (passing : ∀ f (h : a.Returns), a.Reached f h → FieldSiteDirectory.pinsPass L (V.owners R) (V.withPrivate R raw f).1 →
      ∀ u, Nonempty (a.TeamPreparation h bank prep f u)) :
    letI := Fintype.ofEquiv _ (V.publicFiberEquiv R raw)
    (∏ u, boundedWeight (a.pub u) lib ret fuel assembled (a.regs u) (a.original u) (a.ticks u) a.burst a.clock)=
      ∑ z : V.PublicFiber R raw, V.publicValue R bank z.val := by
  apply a.sum_reached bank prep
  intro f h reached
  obtain ⟨head⟩ := padding f h reached
  exact a.private_product interval dir h physical widths bank prep f reached head hw (passing f h reached)

include physical widths in
/-- On the program's actual entry point the chosen cell decoder fixes its
preparation instructions. In particular, the sparse driver uses its native
fragment collection, bucketing and physical exterior encoder. -/
theorem value_for (hw : 0<a.w)
    (padding : ∀ f (h : a.Returns), a.Reached f h → Nonempty (a.PaddingReads interval dir h))
    (passing : ∀ f (h : a.Returns), a.Reached f h → FieldSiteDirectory.pinsPass L (V.owners R) (V.withPrivate R raw f).1 →
      ∀ u, Nonempty (a.TeamPreparation h bank (prepareTasksFor codec) f u)) :
    letI := Fintype.ofEquiv _ (V.publicFiberEquiv R raw)
    (∏ u, boundedWeight (a.pub u) lib ret fuel (.seq (openCells a.table) (.seq (prepareTasksFor codec) privateReturns))
      (a.regs u) (a.original u) (a.ticks u) a.burst a.clock)=∑ z : V.PublicFiber R raw, V.publicValue R bank z.val :=
  a.value_stage interval dir physical widths bank (prepareTasksFor codec) hw padding passing

end FiniteDiagonal.FieldRawLayout.SignedRouteReceipt

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveCoreReceived

/-! # Original private banks at their physical report ordinals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs CellSparse
open DiagonalTallyCellReports
open scoped Classical

/-- The owned rows in native visitation order, with their published global cell
numbers. Empty teams and cells with empty bundle inventories are included. -/
structure ReceivedRows {T : ℕ} (layout : Fin T → ReportLayout) (C : ℕ) where
  /-- The physically published compact report rows of each team. -/
  cells : ∀ u, List (ReportCell (layout u))
  /-- The global numeral for every compact team-local ordinal. -/
  order : (Σ u : Fin T, Fin (cells u).length) ≃ Fin C
  number : ∀ u i, ((cells u).get i).number=(order ⟨u,i⟩).val

variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle)
    (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

local notation3 "key" => (fun v => (cell v).val)
local notation3 "progs" => (fun v => (state v).program)
local notation3 "size" => placedSize N state
local notation3 "guessed" c => privateWires N cell size c (raw c)
local notation3 "staged" c => privateStaging N cell size c (raw c)
local notation3 "supplied" c => pathSupply N cell edgeID portID owners slot ports q c
local notation3 "originalBank" c => bank N cell c size (guessed c) (staged c) (supplied c)

/-- Native addresses of all report count bits at the team which visits the cell. -/
noncomputable def ReceivedRows.countReports (c : Fin C) : List (List ℕ) :=
  let l := layout (R.order.symm c).1
  countFields (FinalCell.countBase N key progs c.val) l.gadgets l.countWidth

local notation3 "fields" => R.countReports N cell state
local notation3 "initial" c => FinalCell.directory owner N key siteID edgeID portID progs (Fin.val c) (fields c)

/-- Attach the routed supply and the original private bank to the physical row.
The observation payload uses the actual guard result even before acceptance
has been checked. -/
noncomputable def ReceivedRows.assignedAt (u : Fin T) (i : Fin (R.cells u).length) : AssignedCell (layout u) :=
  let c := R.order ⟨u,i⟩
  let widths := Packing.FinalReports.bank_sizes N cell progs c
  FinalCell.assignedReport N key c.val siteID edgeID portID owner progs ((R.cells u).get i)
    ((guessed c) ∘ Fin.cast widths.1) ((staged c) ∘ Fin.cast widths.2.1)
    ((supplied c) ∘ Fin.cast widths.2.2) (bottom c)
    (((initial c).guardedObservations (lookup (originalBank c))).getD [])

local notation3 "row" => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw

/-- The directory is assembled at the published global number of this very row. -/
theorem ReceivedRows.assignedAt_directory (u : Fin T) (i : Fin (R.cells u).length) :
    (row u i).initial=initial (R.order ⟨u,i⟩) := by
  simp only [assignedAt,FinalCell.assignedReport,countReports,Equiv.symm_apply_apply]

/-- The compact validator receives the original guessed, staged and supplied
bits consecutively, with precisely the same ordering under the native numeral. -/
theorem ReceivedRows.assignedAt_pre (u : Fin T) (i : Fin (R.cells u).length) :
    (row u i).pre=originalBank (R.order ⟨u,i⟩) := by
  let c := R.order ⟨u,i⟩
  let widths := Packing.FinalReports.bank_sizes N cell progs c
  let g := (guessed c) ∘ Fin.cast widths.1
  let a := (staged c) ∘ Fin.cast widths.2.1
  let x := (supplied c) ∘ Fin.cast widths.2.2
  change List.ofFn (Fin.append g a) ++ List.ofFn x=originalBank c
  rw [List.ofFn_fin_append,List.append_assoc]
  exact FinalTies.bank_nat N cell c progs (guessed c) (staged c) (supplied c)

/-- A successful original guard supplies the actual observation list in the
received cell, including the case of a successful empty observation list. -/
theorem ReceivedRows.assignedAt_observed (u : Fin T) (i : Fin (R.cells u).length)
    (passed : ∃ os, (initial (R.order ⟨u,i⟩)).guardedObservations
      (lookup (originalBank (R.order ⟨u,i⟩)))=some os) :
    (row u i).initial.guardedObservations (lookup (row u i).pre)=some (row u i).observations := by
  obtain ⟨os,ok⟩ := passed
  rw [R.assignedAt_directory,R.assignedAt_pre,ok]
  change some os=some (((initial (R.order ⟨u,i⟩)).guardedObservations
    (lookup (originalBank (R.order ⟨u,i⟩)))).getD [])
  rw [ok]
  rfl

/-- All physical private assignments on one team, in the visit order of
its frozen report rows. -/
noncomputable def ReceivedRows.assigned (u : Fin T) : List (AssignedCell (layout u)) :=
  List.ofFn (row u)

local notation3 "allRows" => R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw

/-- The native report-stage input is exactly the immutable row list on which
the assignment was constructed. -/
theorem ReceivedRows.assigned_report (u : Fin T) :
    (allRows u).map AssignedCell.report=R.cells u := by
  simp [assigned,assignedAt,FinalCell.assignedReport,List.map_ofFn,Function.comp_def]

/-- Every original cell occurs once at its actual local ordinal. This
receipt is defined on arbitrary original banks, including failed guards. -/
noncomputable def OriginalRows.ofReceived (unsigned : ∀ v,(state v).program.SignFree) :
    OriginalRows N cell siteID edgeID portID state owners slot ports owner fields q raw allRows := by
  let ordinal (c : Fin C) : Σ u : Fin T, Fin (allRows u).length :=
    let j := R.order.symm c
    ⟨j.1,Fin.cast (List.length_ofFn (f:=row j.1)).symm j.2⟩
  have dir (c : Fin C) : ((allRows (ordinal c).1).get (ordinal c).2).initial=initial c := by
    let j := R.order.symm c
    have h := R.assignedAt_directory N cell siteID edgeID portID state owners slot ports owner bottom q raw j.1 j.2
    change (row j.1 j.2).initial=initial (R.order j) at h
    rw [show R.order j=c from R.order.apply_symm_apply c] at h
    simpa [ordinal,ReceivedRows.assigned,j] using h
  refine ⟨ordinal,dir,?_,?_⟩
  · intro c
    let j := R.order.symm c
    have h := R.assignedAt_pre N cell siteID edgeID portID state owners slot ports owner bottom q raw j.1 j.2
    change (row j.1 j.2).pre=originalBank (R.order j) at h
    rw [show R.order j=c from R.order.apply_symm_apply c] at h
    simpa [ordinal,ReceivedRows.assigned,j] using h
  · intro c
    rw [dir c]
    exact sortedDirectory_signFree N key siteID edgeID portID owner progs c.val (fields c) unsigned

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPreparedCandidate

/-! # Installing the original native prefix and private bits in the report and claim checks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction ProcessorSlots CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical

variable {R n w dim width axes b h K s : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    {X Raw Hist : Type} {Route : Hist → Type} {Bank : Hist → Type} {Report : (i : Raw) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (J : ∀ x (p : (u : Fin (R+1)) → (S x u).Prefix),
      JoinedCells (fun u => (S x u).pub) (fun u => (S x u).postMemory) (fun u => (S x u).generated) p)
local notation "Claim" => (Fin ((R+1)*dim*width) → Bool)
variable (prep : JointBeforeCells S ≃ PreparedFields Raw Hist (Fin ((R+1)*dim*width) → Bool) Route Report)
    (banks : ∀ f : PreparedFields Raw Hist (Fin ((R+1)*dim*width) → Bool) Route Report,
      (J (prep.symm f).1 (prep.symm f).2).Private ≃ Bank f.2.1)
    (i : Raw) (q : Hist) (v : Route q × Bank q) {layout : Fin (R+1) → ReportLayout}
    (assigned : ∀ u,List (AssignedCell (layout u))) (rmap : Report i q v.1 ≃ NativeReports assigned)

local notation3 (prettyPrint := false) "fields(" rr "," cc ")" =>
  (⟨i,q,v.1,cc,rmap.symm rr⟩ : PreparedFields Raw Hist (Fin ((R+1)*dim*width) → Bool) Route Report)
local notation3 (prettyPrint := false) "prefix(" rr "," cc ")" => prep.symm fields(rr,cc)

/-- At every report and shared subtotal proposal, the genuine call row reads
the corresponding registered bits from the restored native private bank. -/
abbrev PreparedReportImage :=
  ∀ (rr : NativeReports assigned) (cc : Fin ((R+1)*dim*width) → Bool),
    (J (prefix(rr,cc)).1 (prefix(rr,cc)).2).ReportImage ((banks fields(rr,cc)).symm v.2) assigned rr

/-- The unchecked candidate uses the actual shared exterior, each physical
team's original full return, and that prefix's addressed private core. -/
noncomputable def preparedUnchecked (image : PreparedReportImage S J prep banks i q v assigned rmap) :
    UncheckedCandidate id gen n w (R+1) dim width where
  layout := layout
  assigned := assigned
  team rr cc := S (prefix(rr,cc)).1
  joined rr cc := J (prefix(rr,cc)).1
  candidate rr cc := sourceCandidate S J prep banks i q v (rmap.symm rr) cc
  image := image

/-- The renaming of true owned report rows preserves the complete original
positive predicate on each proposal. No returning finish or report values
are assumed in this transport. -/
noncomputable def preparedReportsEquiv (image : PreparedReportImage S J prep banks i q v assigned rmap) :
    let A := preparedUnchecked S J prep banks i q v assigned rmap image
    (Σ r : Report i q v.1, {c : Claim // sourcePass S J prep banks i q v r c}) ≃
      Σ rr : NativeReports assigned, {c : Claim // positivePass (A.team rr c) (A.joined rr c) (A.candidate rr c)} :=
  Equiv.sigmaCongrLeft' (β:=fun r => {c : Claim // sourcePass S J prep banks i q v r c}) rmap

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveCoreReadback

/-! # Exact readback on the genuine native memory of an initially unchecked assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.UncheckedCandidate

open VPVNP.BurstRAM TeamContraction.JointHeader DiagonalTallyCellReports CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube
open DiagonalResidueRAM
open scoped BigOperators Classical

variable {axes box lanes selectors symbols T n w reserve groups cap dim width : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {p : PositiveFields reserve axes groups cap T dim width}
    (X : UncheckedCandidate id gen n w T dim width) (H : X.Completion p)
    (r : NativeReports X.assigned) (raw : Fin (T*dim*width) → Bool)
    (ok : positivePass (X.team r raw) (X.joined r raw) (X.candidate r raw))

include H ok in
/-- On a physically accepted term each true private validator has positive
sign. In particular the integer factor of the joint private sum is exactly
one even if the subsequent lead coefficient is zero. -/
theorem Completion.privateWeight_one :
    (X.joined r raw (X.candidate r raw).1).privateWeight (X.candidate r raw).2=1 := by
  apply JoinedCells.privateWeight_one _ _ _ ok.1
  intro c
  let image := X.image r raw
  obtain ⟨⟨u,i⟩,rfl⟩ := image.number.surjective c
  rw [image.directory u i]
  exact (H.core u ((X.assigned u).get i) (List.get_mem _ _)).unsigned

/-- The actual `PositiveTeam.finish` on an arbitrary returning original
assignment has written the true source sums at its selected output address. -/
theorem Completion.finish_output (u : Fin T) (c : Fin dim) (j : ℕ) (hj : j<w) :
    let input := H.input raw u
    ((X.team r raw u).finish ((X.candidate r raw).1 u) (ok.2 u)).val.2.2
      (input.post.localBase+dim+T*dim+dim+dim+1+(c.val*w+j)) = word w (((∑ t,H.rows t c).testBit j).toNat) := by
  have same := (((X.completed H).pass_iff r raw).mp ok).1
  subst r
  exact (X.completed H).atReports.finish_output raw ok u c j hj

/-- Read the same physical bank in the typed tally order used by the true
lead reader. Physical owner rows need only agree with the original tally
after summation over their owners. -/
theorem Completion.tally_readback {parameters scalars B : ℕ}
    (tally : Diagonal.Tally (Fin T) (Fin parameters) (Fin scalars) B)
    (index : Fin (parameters+scalars) ≃ Fin dim) (ordered : ∀ i,(index i).val=i.val)
    (totals : ℕ) (u : Fin T) (base : (H.input raw u).post.localBase+dim+T*dim+dim+dim+1=totals)
    (original : ∀ c, ∑ t,H.rows t (index c)=∑ t,DiagonalTallyRAM.tallyRow tally t c)
    (c : Fin (parameters+scalars)) (j : ℕ) (hj : j<w) :
    ((X.team r raw u).finish ((X.candidate r raw).1 u) (ok.2 u)).val.2.2 (totals+(c.val*w+j)) =
      word w (((∑ t,DiagonalTallyRAM.tallyRow tally t c).testBit j).toNat) := by
  have h := Completion.finish_output X H r raw ok u (index c) j hj
  simpa only [base,ordered,original] using h

end RoutingISA.Evaluator.UncheckedCandidate

end BorderVNP
end Computability
end OAI

end
