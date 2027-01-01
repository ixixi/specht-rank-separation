module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0605
public import OAI.Computability.BorderVNP.PlaneProof.S0587B
public import OAI.Computability.BorderVNP.PlaneProof.S0625B
public import OAI.Computability.BorderVNP.PlaneProof.S0626B
public import OAI.Computability.BorderVNP.PlaneProof.S0555B
public import OAI.Computability.BorderVNP.PlaneProof.S0603B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarFundedRoster

/-! # The funded sparse roster on the original calendar decoder

For every installed calendar column, its original supported preparation runs
with the same routed inputs, rows and report choices as the funded bare launch.
The proof specializes the general supported roster observer to the calendar
decoder, its actual two public budgets and its registered route family.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term
open TeamContraction TeamContraction.ProcessorSlots

/-- Pair the arguments of a fully applied declaration with their binder names.
Looking up the live pin and the decoder indices this way retains the exact
instances and the dependent memory layouts from the two source declarations. -/
private def namedArguments (e : Expr) : MetaM (Array (Name × Expr)) := do
  let some name := e.getAppFn.constName? | throwError "expected a declaration"
  let mut type := (← getConstInfo name).type
  let mut args := #[]
  for x in e.getAppArgs do
    unless type.isForall do throwError "unexpected extra argument to {name}"
    args := args.push (type.bindingName!, x)
    type := type.bindingBody!.instantiate1 x
  return args

private def asApplication (e : Expr) (name : Name) : MetaM Expr := do
  let some applied ← whnfUntil e name | throwError "expected an application of {name}"
  return applied

/-- Use precisely the argument types of the compiled routed input, including
the matrices' network and the receiving history. The right-hand sigma of the
route determines the two dependent indexing families of the public decoder.
The term produced here is a single application of `fundedRouteObserver`. -/
private def frozenRosterProof : MetaM Expr := do
  let route ← mkConstWithLevelParams ``SignedCalendarAt.frozenRoutedInputs
  forallTelescope (← inferType route) fun xs rawEquiv => do
    let values ← xs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `values)
    let some values := values | throwError "the routed input has no matrix family"
    let external := xs.extract (xs.size-3) xs.size
    let original := xs.extract 0 (xs.size-3)
    let sides := (← asApplication rawEquiv ``Equiv).getAppArgs
    let source := (← asApplication sides[0]! ``Sigma).getAppArgs
    let target := (← asApplication sides[1]! ``Sigma).getAppArgs
    let routes ← mkLambdaFVars #[external[1]!] target[0]!
    let reports ← mkLambdaFVars #[external[0]!,external[1]!] target[1]!
    lambdaTelescope source[1]! fun _ parsed => do
      let fields ← namedArguments (← asApplication parsed ``ParsedPreCall)
      let some pin := fields.toList.lookup `live | throwError "missing live wire pin"
      let decoder := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuedHistoryDecoder)
        ((xs.extract 0 (values+1)).push pin)
      let sites := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSites) (xs.extract 0 values)
      let limit ← mkAppM ``Fin.val #[← mkAppM ``SiteData.limit #[sites]]
      let burst ← mkAppM ``Fin.val #[← mkAppM ``SiteData.burst #[sites]]
      let room := mkApp (mkConst ``Nat.le_refl) burst
      let decoderType ← asApplication (← inferType decoder) ``BootedPinStart.PreparedHistoryDecoder
      let indices ← namedArguments decoderType
      -- The funded observer specializes the generator to the sparse driver.
      let inputs := (indices.filter (fun entry => entry.1 != `gen)).map Prod.snd
      let observer := mkAppN (← mkConstWithLevelParams ``BootedPinStart.PreparedHistoryDecoder.fundedRouteObserver)
        (inputs ++ #[decoder,limit,burst,room])
      forallBoundedTelescope (← inferType observer) (some 1) fun continuation _ => do
        let routed ← mkLambdaFVars external (mkAppN route xs)
        let observed := mkAppN observer (continuation ++ #[routes,reports,routed])
        mkLambdaFVars (original ++ continuation) observed

local elab "frozenRosterStatement%" : term => do
  inferType (← frozenRosterProof)

/-- The full roster assertion on the frozen supported route, quantified over
the installed calendar, its original source family and its physical returns. -/
abbrev SignedCalendarAt.FundedRoutedRoster : Prop := frozenRosterStatement%

/-- Every funded sparse launch on the original column supplies its own placed
roster and row data on the supported team's physical argument visits. -/
theorem SignedCalendarAt.frozenRosterOnRoute : SignedCalendarAt.FundedRoutedRoster := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← frozenRosterProof)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedIssuedSaved

/-! # Retaining the actual emitted placement together with its issued cell input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K Gadget : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pins link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation3 (prettyPrint := false) "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation3 (prettyPrint := false) "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "C" => plan.compiled
local notation3 (prettyPrint := false) "mass" => initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "budget" => boundaryBudget S mass
local notation3 (prettyPrint := false) "word₀" => 60*logWidth r (k+1)
local notation3 (prettyPrint := false) "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local notation3 (prettyPrint := false) "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation3 (prettyPrint := false) "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q

open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)

variable (parameters : RoutingISA.SignedTaskArena.Parameters)
local notation3 (prettyPrint := false) "gap" => parameters.privateGap
local notation3 (prettyPrint := false) "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local notation3 (prettyPrint := false) "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((lastState).route.origin v))
local notation3 (prettyPrint := false) "edge" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local notation3 (prettyPrint := false) "port" => (finProdFinEquiv.toEmbedding : FreeBlock R tiles ↪ Fin ((R+1)*tiles))
local notation3 (prettyPrint := false) "original" => originalDescriptionRows M leaf q deliveries rfl order
local notation3 (prettyPrint := false) "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local notation3 (prettyPrint := false) "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q
local notation3 (prettyPrint := false) "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (frame u)
    (RoutingOutputs.controlsBase (origin u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop
local notation3 (prettyPrint := false) "home" => fun j : Fin (deliveries).entries => (B).cell (original j)
local notation3 (prettyPrint := false) "charges" => placedSize net (B).programs
local notation3 (prettyPrint := false) "supply" =>
  fun c : ℕ => suppliedSize net (fun v => ((B).cell v).val) c
local notation3 (prettyPrint := false) "wire" => fun c : ℕ =>
  guessedSize net (fun v => ((B).cell v).val) c+siteSize net (fun v => ((B).cell v).val) c charges
local notation3 (prettyPrint := false) "sourceSlot" => fun j : Fin (deliveries).entries =>
  (arena).cellBank+(home j).val*(arena).cellStride+
    (RoutingOutputs.NativeDemands.destination net cell edge port deliveries original live gap (.inl j)).2
local notation3 (prettyPrint := false) "boxStart" => fun j : Fin (deliveries).entries =>
  siteBase net (B).cell (home j) (B).siteID charges (Subtype.mk (original j) rfl)
local notation3 (prettyPrint := false) "bundleIdx" => descriptionOrder (leaf).val.pack ((fan S)^T) tiles (deliveries).entries rfl order
local notation3 (prettyPrint := false) "ch" => (groupedGridRows G₀ axes d order position copies).edge
local notation3 (prettyPrint := false) "gp" => (Equiv.refl (Fin tiles)).toEmbedding
local notation3 (prettyPrint := false) "bundle" => fun j : Fin (deliveries).entries =>
  W.seedUseBundle position code sites edges ports ch gp ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies (fun _ => false)


local notation3 (prettyPrint := false) "received" =>
  plan.signedReceivedRows p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits frame origin
local notation3 (prettyPrint := false) "bottom" =>
  plan.signedCellBundles p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits
local notation3 (prettyPrint := false) "coreBundle" =>
  plan.signedReportCoreBundles p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits
local notation3 (prettyPrint := false) "body" => fun j : Fin (deliveries).entries =>
  W.seedStored position code sites edges ports ch gp (bundleIdx j).2

open BurstRAM CellDispatch CompactMachine SparseExterior CellMacro.Generator
open Site.Programs
local notation3 (prettyPrint := false) "keyN" => fun v => ((B).cell v).val
local notation3 (prettyPrint := false) "progs" => fun v => ((B).programs v).program




open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History CellPacketGeometry.History.Native

/-- The positive-prefix sparse witness retains both the original public placement
and every decoded cell of the same candidate. The actual returned geometry
supplies the two scalar bounds and sorted directory at the native global ordinal;
the held compact fields supply the restored port and report bits. -/
theorem issuedSavedAt (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    (pin : Ports (fun _ : FreeBlock R tiles => seedBlock)) (owners published : Fin (B).siteRows → ℕ)
    (agree : ∀ v, owners ((B).siteID v)=published ((B).siteID v))
    (src : ∀ t,ReportAssignments ((received v).cells t))
    {ns hdr : ℕ} (directory : SiteWords.Directory (Fin ns) (Fin (deliveries).entries) (cells+1))
    (pl : Fin (cells+1) → CellPacket.Placed (Fin (deliveries).entries))
    (emitted : TypedBatch.SourceShape pl directory) (factors : ∀ c : Fin cells,(pl c.castSucc).factors=body)
    (placed : ℕ → CellPacket.Placed (Fin (deliveries).entries)) (moved : placed=Terminal.placeAt pl)
    (extra : ℕ → List CellSparse.Record) (field : ℕ → SparseExterior.Field) {q₀ : ReportCursor} {banks : CellBanks.Layout}
    (allocation : ReportAllocation (task).before (task).after banks (charts u) ((received v).cells u) q₀)
    (supp : extra=seedExtras ((received v).cells u) q₀)
    (returned : ∀ c : Fin cells,
      (directory.privateWires c.castSucc=FinalCell.privateBits net keyN progs c.val ∧
        directory.reports c.castSucc=countFields (FinalCell.countBase net keyN progs c.val) (charts u).gadgets
          (charts u).countWidth) ∧
      ∀ addr pb db eb scratch burst bytes, (directory.placed c.castSucc hdr addr body pb db eb scratch burst bytes).directory=
        FinalCell.directory published net keyN (B).siteID (B).edgeID (B).portID progs c.val (directory.reports c.castSucc)) :
    let rr := received v
    let endSignal := pathSupply net (B).cell (B).edgeID (B).portID (B).owners (B).slot pin v
    let native := rr.physicalReportEquiv net (B).cell (B).siteID (B).edgeID (B).portID (B).programs (B).owners
      (B).slot pin owners bottom v (fun _ _ => false) rr.cells (fun _ => rfl) src
    (∀ i : Fin (rr.cells u).length, let c := rr.order ⟨u,i⟩
      (field c.val).values=List.ofFn (endSignal c)++((src u).val.get (Fin.cast (src u).length.symm i)).bits) →
    (∃ originalPlacement, TypedBatch.SourceShape originalPlacement directory ∧ placed=Terminal.placeAt originalPlacement) ∧
    ∀ i : Fin (rr.cells u).length, let c := rr.order ⟨u,i⟩
      SparseExterior.logicalCell (placed c.val) (extra c.val) (field c.val)=rr.sourceCall net (B).cell (B).siteID (B).edgeID
        (B).portID (B).programs (B).owners (B).slot pin owners bottom v (fun _ _ => false) native u i := by
  intro rr endSignal native restored
  refine ⟨⟨pl,emitted,moved⟩,?_⟩
  apply plan.issuedSparseSource p fit W position code sites edges ports table words good seeds free count pos num hp q
    cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u pin owners src placed extra field
    allocation supp _ restored
  intro c
  have atCell : placed c.val=pl c.castSucc := moved ▸ congrArg pl (Fin.ext (Nat.min_eq_left c.isLt.le))
  rw [atCell]
  obtain ⟨⟨width,counts⟩,sorted⟩ := returned c
  exact (B).placedAtReceivedCell directory body hdr pl emitted owners published agree (charts u) c (factors c) width counts
    (sorted (fun _ => 0) 0 0 0 0 0 [])

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPublishedReachedRows

/-! # Source packet markers and sparse cells on one signed typed return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open CellSparse CellSparse.Packet CellSparse.Packet.Source SiteWords CellPacket CellPacket.Supplement
open TypedTaskBuilder FragmentRows SignedTaskArena DiagonalTallyCellReports DiagonalTallyAllocation

variable {w n p d H description ctl offsets length : ℕ} {a : SignedTaskArena.Layout} {O E : Type}
    (G : SiteWords.Directory (Fin n) O (a.cube.cells+1)) (ptr : O → E) (base : ℕ → ℕ) (slot : O → ℕ)
    (fs : O → List Factor) {pub : Arg → Word w} {m : Memory w} {s : RoutingISA.Bank w} {mac : TeamOpcode.Macros w 8}
    {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {q : ReportCursor}
    (r : Returns prepareCellReports pub mac s m) {team live ports : ℕ}
set_option quotPrecheck false
local notation "head" => readings pub 0
local notation "mem" => readings r.val.2.2
local notation "f" => FragmentRows.Layout.fromFrame head mem
local notation "R" => a.controlRows team head offsets ctl live ports
local notation "top" => descriptorBank (ctl+37) p
local notation "pubRoom" => a.cube.cells+1+G.words.length+(a.cube.cells+1)≤2^p
local notation "descRoom" => a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length+(a.cube.cells+1)≤2^d


set_option maxHeartbeats 1600000 in
/-- The original packet arrays, their selected sparse rows and the paid typed
source are recovered together on the actual compact builder RAM. -/
theorem Published.reached_report_fields {args : E → ℕ} (out : Published G p d (ctl+37) H ptr args base)
    (addresses : ∀ i, args (ptr i)=slot i) (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q description)
    (fit : (f).Fits w mem) (pointer : mem (head+92)=ctl)
    (place : a.SparsePlacement head ctl) (gp : SparseGeometry a f offsets ctl)
    (cc : mem (head+11)=a.cube.cells) {u v k : ℕ} (limit : a.endAddress w u v k<2^w)
    (geometry : TaskSourceGeometry a head offsets ctl mem (some team))
    (fromControls : ∀ z, ctl+37≤z → z<a.cube.header.header → readings m z=base z)
    (physical : banks.bankStart=a.cube.cellBank) (frameEq : rl.frame=head)
    (sorted : (R).sorted=top) (padded : (R).padded=2^d)
    (stops : (R).stops=a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length)
    (tableRoom : top+2*(2^d)≤a.cube.header.header)
    (ranks : ∀ j : Fin (2^d), base (top+(2^d+j.val))<2^d)
    (ordered : DescriptorRanks (a.cube.cells+1) (R).stops d (R).sorted base)
    {source : ℕ → ℕ} (controls : (R).Room w) (image : readings m=(R).published source)
    (fitBefore : a.before.limit<2^w)
    (numeric : ∀ i, a.cube.cellBank ≤ slot i ∧ slot i+description≤a.cube.stop)
    (body : ∀ i, H+(boxBody (fs i)).length≤description) (widths : ∀ i, (boxBody (fs i)).length<2^H)
    (reportsAt : ∀ c : Fin a.cube.cells, ∃ b, G.reports c.castSucc=countFields b a.before.bound.gadgets a.before.bound.countWidth)
    (hn : 1≤length) (hw : 0<w) (hW : w≤length)
    (scratch : scratchWindow length≤a.p.scratchStride) (burst : burstWindow length≤a.p.burstStride)

    (e : SparseEmission a f r.val.2.2 fit cc.symm)
    (size : (R).before (readings e.output) (R).cells=reports.length)
    (ordinal : ∀ j : Fin reports.length, reports[j].number=globalCell (R).toLayout (readings e.output) j.val)
    (bodiesAt : ∀ c : Fin a.cube.cells, (R).owner (readings e.output) c.val=(R).team →
      ∀ i, Sum.inr i∈G.cellBoxes c.castSucc → Delivered (description:=description) mem (slot i) H (fs i))
    {data : ℕ → ℕ → Bool} (rows : (i : Fin ((R).before (readings e.output) (R).cells)) →
      SparseCell a f r.val.2.2 data i.val)
    (rowOrder : ∀ i, (rows i).number.val=globalCell (R).toLayout (readings e.output) i.val)
    (paid : ∀ (hf : pubRoom) (hs : descRoom),
      let places := Terminal.placeAt (signedPlaces (ctl:=ctl) (H:=H) G ptr base slot fs (R) (readings e.output) hf hs)
      let fields := SparseEmission.globalCells (team:=team) (frame:=head) (offsets:=offsets) (ctl:=ctl)
        (live:=live) (ports:=ports) e rows
      ∀ c < (R).cells, (R).owner (readings e.output) c=(R).team →
        let logical := SparseExterior.logicalCell (places c) (seedExtras reports q c) (fields c).field
        (CompactFrame.pack w (Packet.input logical.directory logical.privateWires (fields c).field.bytes)).length ≤
          TeamScales.width length (1/2) ∧ logical.directory.ProfileWidths ∧ SparseExterior.clock w logical.directory
            logical.privateWires (fields c).field≤length^25)
    (next : Returns TypedTaskBuilder.program pub mac e.bank e.output)
    (built : readings next.val.2.2=(R).toLayout.published (readings e.output)) :
    ∃ (hf : pubRoom) (hs : descRoom),
      let pl := signedPlaces (ctl:=ctl) (H:=H) G ptr base slot fs (R) (readings e.output) hf hs
      TypedBatch.SourceShape pl G ∧
      ∃ patch : SparsePatch (w:=w) O (R) (readings e.output),
        patch.built=next.val.2.2 ∧ patch.placed=Terminal.placeAt pl ∧ patch.extra=seedExtras reports q ∧
        ReachedReportCells (n:=length) e patch rows description := by
  have fitDesc : descRoom := out.choose_spec.choose
  have marker : (R).stops+(a.cube.cells+1)≤2^d := stops ▸ fitDesc
  have rank := signed_fragment_descriptor_order alloc seed r e place gp base fromControls physical frameEq
    (R) rfl padded (by rw [sorted]; exact Nat.le_add_right ..)
    (by rwa [sorted,padded]) marker ordered
  obtain ⟨hf,hs,shaped,prepare⟩ := out.signed_reached_cells G ptr base slot fs addresses alloc seed r e place gp fromControls
    physical frameEq sorted padded stops tableRoom ranks controls image fitBefore size ordinal numeric body widths
    reportsAt bodiesAt hn hw hW scratch burst rank
  have taskRoom := e.task_room_owned (team:=team) pointer place geometry limit
  obtain ⟨patch,result,moved,_,extras,sourceRows⟩ := prepare next.val.2.2 built taskRoom
  exact ⟨hf,hs,shaped,patch,result,moved,extras,sourceRows data rows rowOrder (paid hf hs)⟩

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end
