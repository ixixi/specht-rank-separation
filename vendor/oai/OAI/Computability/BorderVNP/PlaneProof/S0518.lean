module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0497
public import OAI.Computability.BorderVNP.PlaneProof.S0513
public import OAI.Computability.BorderVNP.PlaneProof.S0512
public import OAI.Computability.BorderVNP.PlaneProof.S0469B
public import OAI.Computability.BorderVNP.PlaneProof.S0438
public import OAI.Computability.BorderVNP.PlaneProof.S0095
public import OAI.Computability.BorderVNP.PlaneProof.S0476
public import OAI.Computability.BorderVNP.PlaneProof.S0507
public import OAI.Computability.BorderVNP.PlaneProof.S0512B
public import OAI.Computability.BorderVNP.PlaneProof.S0486B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorSignedRouteProduct

/-! # Native field contraction at a returned physical routing assignment

All teams read the actual common transmission words. Their constant installers
and owned-group scans identify the distributed private payload fiber. Each
remaining field continuation starts in its own verified memory, on the
fragment-inclusive task allocation and the true residual clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open BorderVNP.Cube.TeamRows FiniteEvaluator RoutingISA RoutingISA.Transmission TeamContraction Routing
open VPVNP VPVNP.BurstRAM Diagonal.Layout DiagonalTallyPacketEmit
open scoped BigOperators Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (params : SignedTaskArena.Parameters)
local notation "ar" => planArena L R header profile cells cables maxRows stride
local notation "sa" => signedPlanArena L R header profile cells cables maxRows stride table params
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "group" => V.owners R (Sigma.fst (Prod.fst raw))
local notation "number" => Fin.val ∘ group
local notation "decl" => Assignment.Routed.trueDeclaration L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis group
local notation "fresh" => CubeArena.Layout.stop ar
local notation "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "packet" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header ar)
local notation "single" => CubeArena.Layout.singleBank ar

variable {r t d link inner n : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin sendStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {delivery : ReturnedDelivery G pin ext wire dir pp lp owner origin sendStride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
local notation "pub" => fun u : Fin (R+1) => TeamHistory.pub (H u)
local notation "mac" => fun u : Fin (R+1) => TeamHistory.macros (H u)
local notation "regs" => fun u : Fin (R+1) => Prod.fst (Prod.snd (Subtype.val (TeamHistory.history (H u))))
local notation "original" => fun u : Fin (R+1) => Prod.snd (Prod.snd (Subtype.val (TeamHistory.history (H u))))

variable (length : ℕ) (ticks : Fin (R+1) → ℕ) (burst clock : ℕ)
local notation "lib" => Cells.library F
local notation "ret" => Cells.terminals F
local notation "fuel" => CompactMachine.nativeClock length
local notation "actual" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "whole" => Code.seq (openCells table) (Code.seq prepareTasks privateReturns)

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000

section Codec

variable (codec : Cells.Codec)
local notation "clib" => Cells.library F codec
local notation "cret" => Cells.terminals F codec
local notation "cactual" => TeamSiteEvents.macros (w:=w) clib fuel

section Preparation

variable (prep : Code)
local notation "assembled" => Code.seq (openCells table) (Code.seq prep privateReturns)

set_option maxHeartbeats 1800000 in
/-- Codec-specific physical product of bounded field-program values after the returned routing
prefix. The attained private assignment index determines every continuation
and all actual signed-arena lookup operands at the same time. -/
theorem signed_route_product_stage
    (writer : SharedWriters delivery g src)
    (symbols : SymbolFrame g (src anchor) L.blocks L.alternatives L.copies decl group)
    (emits : sharedWords decl (Assignment.Routed.physicalShared (V.owners R) raw.1) = delivery.receivedRows g group)
    (count : ℕ) (offsets control : Fin (R+1) → ℕ)
    (banks : g.banks=(ar).pairBase) (spacing : g.stride=(ar).pairStride)
    (tab : ∀ u, delivery.table=(ar).table (readings ((pub) u) 0) count) (frame : ∀ u, g.frame=readings ((pub) u) 0)
    (room : ∀ u, (ar).ReplayRoom w (readings ((pub) u) 0))
    (scanner : ∀ u, (ar).ScannerWords (readings ((pub) u) 0) u.val (axis).val number (readings ((pub) u)) (src u) (decl).2)
    (pointers : ∀ u, LookupPointers ((sa).lookupFrame (V.teamPairs R raw u).length) (sa).after.ids
      (readings ((pub) u) 0) (src u))
    (fields : ∀ u, let f := (sa).lookupFrame (V.teamPairs R raw u).length
      CubeConstants.Fields (CubeConstants.inArena f fresh L.dimension L.bitWidth L.copies L.alternatives L.supply)
        (readings ((pub) u) 0) ptr (src u))
    (wide : CubeDeck.minimumWidth F L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ w)
    (word : (sa).after.packed ≤ 2^w) (reportCap : ∀ u, (V.teamPairs R raw u).length ≤ params.report.vertices)
    (digits : argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ params.report.cubeWidth)
    (fixed : ∀ p, L.table p=table)
    (model : ∀ u, (H u).macros=cactual)
    (roomTicks : ∀ u, (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ≤ ticks u)
    (choice : 1 ≤ clock) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ ((u : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups table)
        ((pub) u) cactual ((regs) u) ((original) u)),
      ((∀ f, let next := V.withPrivate R raw f
        let Y := fun u => V.signedInputs R next u header profile cells cables maxRows stride table params
        (∀ u, let out := E f u
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 u).val) out.val.1.length ∧
            traceCost out.val.1 ≤ (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ∧
            CubePacket.Prepared (Y u) ((pub) u) out.val.2.2 ∧
            CubePacket.Sources (Y u) ((sa).tasks u.val (readings ((pub) u) 0) (offsets u) (control u)) ∧
            ∀ x, group (x.row axis).1=u → (V.bankData R next packet single).Holds out.val.2.2 x) ∧
          (∏ u, ∏ i, (Y u).scalar i)=cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2) ∧
      (∏ u, boundedWeight ((pub) u) clib cret fuel assembled ((regs) u) ((original) u) (ticks u) burst clock) =
        ∑ f : CubeTriple.Fiber raw.1.2, ∏ u, let z := E f u
          boundedWeight ((pub) u) clib cret fuel (OwnedContinuation.codeFor prep) z.val.2.1 z.val.2.2 (ticks u-traceCost z.val.1) burst clock) := by
  obtain ⟨E,hE⟩ := V.signed_route_dictionary R raw header profile cells cables maxRows stride table params
    writer symbols emits count offsets control banks spacing tab frame room scanner pointers fields wide word reportCap digits fixed
  let cast (u : Fin (R+1)) : Evaluator.Returns (CubeTriple.installGroups table) ((pub) u) ((mac) u) ((regs) u) ((original) u) ≃
      Evaluator.Returns (CubeTriple.installGroups table) ((pub) u) cactual ((regs) u) ((original) u) :=
    Equiv.subtypeEquivRight fun _ => by change Runs _ (H u).macros _ _ _ _ _ _ ↔ Runs _ cactual _ _ _ _ _ _; rw [model u]
  let live := E.trans (Equiv.piCongrRight cast)
  refine ⟨live,?_,?_⟩
  · intro f
    obtain ⟨hs,prod⟩ := hE f
    exact ⟨fun u => ⟨(hs u).1,(hs u).2.1,(hs u).2.2.1,(hs u).2.2.2.1,(hs u).2.2.2.2.1⟩,prod⟩
  · exact OwnedContinuation.routed_product_stage table length codec prep pub regs original ticks burst clock live
      (fun f u => ((hE f).1 u).2.1.trans (roomTicks u)) choice

end Preparation

set_option maxHeartbeats 1800000 in
/-- Codec-specific physical product of bounded field-program values after the returned routing
prefix. The attained private assignment index determines every continuation
and all actual signed-arena lookup operands at the same time. -/
theorem signed_route_product_for
    (writer : SharedWriters delivery g src)
    (symbols : SymbolFrame g (src anchor) L.blocks L.alternatives L.copies decl group)
    (emits : sharedWords decl (Assignment.Routed.physicalShared (V.owners R) raw.1) = delivery.receivedRows g group)
    (count : ℕ) (offsets control : Fin (R+1) → ℕ)
    (banks : g.banks=(ar).pairBase) (spacing : g.stride=(ar).pairStride)
    (tab : ∀ u, delivery.table=(ar).table (readings ((pub) u) 0) count) (frame : ∀ u, g.frame=readings ((pub) u) 0)
    (room : ∀ u, (ar).ReplayRoom w (readings ((pub) u) 0))
    (scanner : ∀ u, (ar).ScannerWords (readings ((pub) u) 0) u.val (axis).val number (readings ((pub) u)) (src u) (decl).2)
    (pointers : ∀ u, LookupPointers ((sa).lookupFrame (V.teamPairs R raw u).length) (sa).after.ids
      (readings ((pub) u) 0) (src u))
    (fields : ∀ u, let f := (sa).lookupFrame (V.teamPairs R raw u).length
      CubeConstants.Fields (CubeConstants.inArena f fresh L.dimension L.bitWidth L.copies L.alternatives L.supply)
        (readings ((pub) u) 0) ptr (src u))
    (wide : CubeDeck.minimumWidth F L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ w)
    (word : (sa).after.packed ≤ 2^w) (reportCap : ∀ u, (V.teamPairs R raw u).length ≤ params.report.vertices)
    (digits : argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ params.report.cubeWidth)
    (fixed : ∀ p, L.table p=table)
    (model : ∀ u, (H u).macros=cactual)
    (roomTicks : ∀ u, (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ≤ ticks u)
    (choice : 1 ≤ clock) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ ((u : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups table)
        ((pub) u) cactual ((regs) u) ((original) u)),
      ((∀ f, let next := V.withPrivate R raw f
        let Y := fun u => V.signedInputs R next u header profile cells cables maxRows stride table params
        (∀ u, let out := E f u
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 u).val) out.val.1.length ∧
            traceCost out.val.1 ≤ (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ∧
            CubePacket.Prepared (Y u) ((pub) u) out.val.2.2 ∧
            CubePacket.Sources (Y u) ((sa).tasks u.val (readings ((pub) u) 0) (offsets u) (control u)) ∧
            ∀ x, group (x.row axis).1=u → (V.bankData R next packet single).Holds out.val.2.2 x) ∧
          (∏ u, ∏ i, (Y u).scalar i)=cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2) ∧
      (∏ u, boundedWeight ((pub) u) clib cret fuel whole ((regs) u) ((original) u) (ticks u) burst clock) =
        ∑ f : CubeTriple.Fiber raw.1.2, ∏ u, let z := E f u
          boundedWeight ((pub) u) clib cret fuel OwnedContinuation.code z.val.2.1 z.val.2.2 (ticks u-traceCost z.val.1) burst clock) :=
  V.signed_route_product_stage (codec:=codec) (prep:=prepareTasks) R raw header profile cells cables maxRows stride table params
    length ticks burst clock writer symbols emits count offsets control banks spacing tab frame room scanner pointers fields
    wide word reportCap digits fixed model roomTicks choice

end Codec

set_option maxHeartbeats 1800000 in
/-- Physical product of bounded field-program values after the returned routing
prefix. The attained private assignment index determines every continuation
and all actual signed-arena lookup operands at the same time. -/
theorem signed_route_product
    (writer : SharedWriters delivery g src)
    (symbols : SymbolFrame g (src anchor) L.blocks L.alternatives L.copies decl group)
    (emits : sharedWords decl (Assignment.Routed.physicalShared (V.owners R) raw.1) = delivery.receivedRows g group)
    (count : ℕ) (offsets control : Fin (R+1) → ℕ)
    (banks : g.banks=(ar).pairBase) (spacing : g.stride=(ar).pairStride)
    (tab : ∀ u, delivery.table=(ar).table (readings ((pub) u) 0) count) (frame : ∀ u, g.frame=readings ((pub) u) 0)
    (room : ∀ u, (ar).ReplayRoom w (readings ((pub) u) 0))
    (scanner : ∀ u, (ar).ScannerWords (readings ((pub) u) 0) u.val (axis).val number (readings ((pub) u)) (src u) (decl).2)
    (pointers : ∀ u, LookupPointers ((sa).lookupFrame (V.teamPairs R raw u).length) (sa).after.ids
      (readings ((pub) u) 0) (src u))
    (fields : ∀ u, let f := (sa).lookupFrame (V.teamPairs R raw u).length
      CubeConstants.Fields (CubeConstants.inArena f fresh L.dimension L.bitWidth L.copies L.alternatives L.supply)
        (readings ((pub) u) 0) ptr (src u))
    (wide : CubeDeck.minimumWidth F L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ w)
    (word : (sa).after.packed ≤ 2^w) (reportCap : ∀ u, (V.teamPairs R raw u).length ≤ params.report.vertices)
    (digits : argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ params.report.cubeWidth)
    (fixed : ∀ p, L.table p=table)
    (model : ∀ u, (H u).macros=actual)
    (roomTicks : ∀ u, (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ≤ ticks u)
    (choice : 1 ≤ clock) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ ((u : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups table)
        ((pub) u) actual ((regs) u) ((original) u)),
      ((∀ f, let next := V.withPrivate R raw f
        let Y := fun u => V.signedInputs R next u header profile cells cables maxRows stride table params
        (∀ u, let out := E f u
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 u).val) out.val.1.length ∧
            traceCost out.val.1 ≤ (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ∧
            CubePacket.Prepared (Y u) ((pub) u) out.val.2.2 ∧
            CubePacket.Sources (Y u) ((sa).tasks u.val (readings ((pub) u) 0) (offsets u) (control u)) ∧
            ∀ x, group (x.row axis).1=u → (V.bankData R next packet single).Holds out.val.2.2 x) ∧
          (∏ u, ∏ i, (Y u).scalar i)=cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2) ∧
      (∏ u, boundedWeight ((pub) u) lib ret fuel whole ((regs) u) ((original) u) (ticks u) burst clock) =
        ∑ f : CubeTriple.Fiber raw.1.2, ∏ u, let z := E f u
          boundedWeight ((pub) u) lib ret fuel OwnedContinuation.code z.val.2.1 z.val.2.2 (ticks u-traceCost z.val.1) burst clock) :=
  V.signed_route_product_for (codec:=.dense) R raw header profile cells cables maxRows stride table params length ticks burst clock
    writer symbols emits count offsets control banks spacing tab frame room scanner pointers fields wide word reportCap digits
    fixed model roomTicks choice

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenReportBundleRoom

/-! # Original signed seed bundles in the frozen report reservation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing Packing.DeckGrid PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal.ExternalSew Diagonal.CellEntries BorderVNP.Epoch
open TeamScales TeamContraction ParseBatch ParseBatchVerifier Prewire RoutingISA RoutingISA.SignedTaskArena
open DiagonalTallyAllocation DiagonalTallyCellReports VPVNP
open scoped Classical BigOperators BorderVNP.Epoch.Cube

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {sc : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} sc (E+1) dlog Q A B j)
    {k size R r t pins link inner depth J leaves copies : ℕ}
    {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner (k+1) Edge}
    {order : Fin (GridHosts.tileCount (Fintype.card (Epoch.Cube D)) depth) ≃ (Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2))}
    {state : ParseTable.State (Fin (k+1) × Bool) size}
    (W : WiredWitness G (Fin.last k) D (Fintype.card (Epoch.Cube D)) depth order state)
variable (position : (Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖≤1})
    (origin : Fin J ≃ Fin leaves × (Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2)))
    (code : PairedParameters k size ↪ ℕ) {ns ne np qe qa : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (channels : ((Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2)) × Direction (Fintype.card (Epoch.Cube D))) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount (Fintype.card (Epoch.Cube D)) depth) ↪ Fin qa)
    (slot base : Fin J → ℕ) (bank : Fin J → ℕ → Bool)
    (initial : TeamContraction.ProcessorSlots.StartupArena) (dir : Directory.Layout)
    (headerFactor profile ceiling outputs field : ℕ) (dirs : GeometryDirectories)
local notation3 (prettyPrint := false) "source" => fun j : Fin J =>
  W.seedUseBundle position code sites edges ports channels groups (origin j).2 (slot j) (base j) copies (bank j)
local notation3 (prettyPrint := false) "task" =>
  b.frozenSignedTask cube (k+1) k size headerFactor initial dir profile ceiling outputs field dirs

/-- The actual seed rows fit the three source-side reserves of the frozen task.
Every leaf contributes a full set of unary uses even when several originals share a destination. -/
theorem JointSchedule.frozenReportBundle_room
    (length : r=stretch b.ρ (k+1))
    (chart : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=depth+1)
    (history : leaves=(epochCopies S)^epochs sc.τ (k+1))
    (teams : leaves*copies=b.physical.teamsPred (k+1)+1)
    {C : ℕ} (owner : Fin J → Fin C) :
    (∀ c : Fin C, supplementWords ((BundleDirectory.sourceRows owner c.val).map source) ≤ (task).p.report.supplementStride) ∧
    (∀ j, (source j).positions.length ≤ (task).p.report.marked) ∧
    (∑ j, (source j).useCount) = (task).p.report.uses := by
  let pars := pairedTableParameters (k+1) size
  have labelCount : Fintype.card (PairedParameters k size)=pars :=
    (Fintype.card_congr (ParseTable.numberedLabelEquiv (ParseTable.pairedNumbering (k+1)) k size)).trans (Fintype.card_fin _)
  have reports := b.frozenSignedTask_reports cube (k+1) k size headerFactor initial dir profile ceiling outputs field dirs
  have shape := reports.2.2.2.1
  have uses := reports.2.2.2.2.1
  rw [←length,chart,Nat.add_sub_cancel,←history,←seedPortCount (D:=D) depth] at shape
  rw [←length,←teams] at uses
  obtain ⟨count,marks,total⟩ := WiredWitness.physicalReportInventory (copies:=copies) (fun _ : Fin leaves => W)
    position origin code (fun _ => sites) (fun _ => edges) ports channels groups slot base bank
  rw [←count] at shape
  refine ⟨fun c => ?_,?_,?_⟩
  · rw [shape]
    apply report_supplement
    exact marks
  · rw [shape]
    exact marks
  · change (∑ j, (source j).useCount) = _ at total
    change (∑ j, (source j).useCount) = leaves*Fintype.card (PairedParameters k size)*Nat.clog 2 (r*(2*k+1)+1)*copies at total
    rw [total,labelCount,uses]
    dsimp only [pars]
    ring

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveReportClaimFiber

/-! # The simultaneous report and subtotal fiber on all unscreened native assignments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

variable {T w n : ℕ} {layout : Fin T → ReportLayout}

/-- Every count digit and use flag on the original frozen per-team rows,
with arbitrary proposed values. -/
abbrev NativeReports (ss : ∀ u, List (AssignedCell (layout u))) :=
  (u : Fin T) → ReportAssignments ((ss u).map AssignedCell.report)

/-- The one report family realized by the true fixed core's native returns. -/
noncomputable def canonicalReports (ss : ∀ u, List (AssignedCell (layout u)))
    (ok : ∀ u s, s ∈ ss u → s.Passing w n) : NativeReports ss :=
  fun u => (reportChoice_unique (ss u) (ok u)).choose.val.1

/-- This is an iff on arbitrary physical report data. It includes all cells,
including teams without any owned rows. -/
theorem nativeReports_iff (ss : ∀ u, List (AssignedCell (layout u)))
    (ok : ∀ u s, s ∈ ss u → s.Passing w n) (r : NativeReports ss) :
    (∀ u, ∃ ts, BatchReturns w n (ss u) (r u).val ts) ↔ r=canonicalReports ss ok := by
  constructor
  · intro returned
    funext u
    obtain ⟨ts,ret⟩ := returned u
    let z : ReportChoice w n (ss u) := ⟨(r u,ts),ret⟩
    exact congrArg (fun x : ReportChoice w n (ss u) => x.val.1)
      ((reportChoice_unique (ss u) (ok u)).choose_spec.2.2 z)
  · rintro rfl u
    let z := (reportChoice_unique (ss u) (ok u)).choose
    exact ⟨z.val.2,z.property⟩

end DiagonalTallyCellReports

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction TeamContraction.JointHeader CompactMachine CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube
open DiagonalTallyCellReports
open scoped BigOperators Classical

variable {axes box lanes selectors symbols T n w reserve groups cap dim width : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {p : PositiveFields reserve axes groups cap T dim width}

/-- Fixed public routing and one original private core, with all its physically
possible report and shared-claim bits. Native arithmetic receipts are required
only after the actual private checker accepts the reports. -/
structure NativeReportCandidate (id : TableEntry axes box lanes selectors symbols → ℕ)
    (gen : Fragment IO) (n w : ℕ) (p : PositiveFields reserve axes groups cap T dim width) where
  /-- The fixed native report layout at each team. -/
  layout : Fin T → ReportLayout
  /-- Original checked cells in native row order. -/
  assigned : ∀ u, List (AssignedCell (layout u))
  core : ∀ u s, s ∈ assigned u → s.Passing w n
  /-- Natural subtotals counted by the present physical owners. -/
  rows : Fin T → Fin dim → ℕ
  /-- The genuine positive machine at the proposed report and claim. -/
  team : NativeReports assigned → (Fin (T*dim*width) → Bool) → Fin T → PositiveTeam id gen n w
  /-- The actual global cell enumeration at those native prefixes. -/
  joined : ∀ r raw (a : (u : Fin T) → (team r raw u).Prefix),
    JoinedCells (fun u => (team r raw u).pub) (fun u => (team r raw u).postMemory) (fun u => (team r raw u).generated) a
  /-- Each team’s native preparation and the physical private choices. -/
  candidate : ∀ r raw, PositiveAssignment (team r raw) (joined r raw)
  /-- The genuine input bits at all the addressed private cells. -/
  image : ∀ r raw, (joined r raw (candidate r raw).1).ReportImage (candidate r raw).2 assigned r
  /-- Native selected operands at the accepted report bytes and arbitrary claim. -/
  input : ∀ raw u, let r := canonicalReports assigned core
    let S := team r raw u
    let a := (candidate r raw).1 u
    let mac := install gen n S.routines
    PositiveFields.FinishInput u rows width S.pub mac (cellBank S.pub mac a.2.val.2.1 a.2.val.2.2) a.2.val.2.2
      (p.withSubtotals raw).tallyWords
  widthFit : width ≤ w
  rowFit : ∀ u c, rows u c < 2^width
  sumFit : ∀ c, ∑ u,rows u c < 2^w

namespace NativeReportCandidate

variable (X : NativeReportCandidate id gen n w p)

/-- Specialize the native claim check to the actual passing report producer.
The private and public state are those from the same physical prefix. -/
noncomputable def atReports : PositiveClaimCandidate id gen n w p where
  rows := X.rows
  team := X.team (canonicalReports X.assigned X.core)
  joined := X.joined (canonicalReports X.assigned X.core)
  candidate := X.candidate (canonicalReports X.assigned X.core)
  input := X.input
  widthFit := X.widthFit
  rowFit := X.rowFit
  sumFit := X.sumFit

/-- The exact predicate used in the positive sum, on all raw report and
subtotal proposals, accepts precisely the two prescribed physical fields. -/
theorem pass_iff (r : NativeReports X.assigned) (raw : Fin (T*dim*width) → Bool) :
    positivePass (X.team r raw) (X.joined r raw) (X.candidate r raw) ↔
      r=canonicalReports X.assigned X.core ∧ raw=PositiveFields.canonicalSubtotals width X.rows := by
  have cells := ((X.joined r raw (X.candidate r raw).1).privateWeight_reports
    (X.candidate r raw).2 X.assigned r (X.image r raw) X.core).trans (nativeReports_iff X.assigned X.core r)
  constructor
  · rintro ⟨privateOK,tallies⟩
    have same := cells.mp privateOK
    subst r
    exact ⟨rfl,(X.atReports.tallyReturns_iff raw).mp tallies⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨cells.mpr rfl,(X.atReports.tallyReturns_iff _).mpr rfl⟩

/-- The true unscreened dependent sigma, filtered only by the original
native positive predicate, has exactly one element per routed passing
original private candidate. The inverse emits the actual native reports and
the physical owner rows' subtotal bits. -/
noncomputable def sourceEquiv {Source : Type*} (A : Source → NativeReportCandidate id gen n w p) :
    (Σ a : Source, Σ r : NativeReports (A a).assigned, {raw : Fin (T*dim*width) → Bool //
      positivePass ((A a).team r raw) ((A a).joined r raw) ((A a).candidate r raw)}) ≃ Source where
  toFun := Sigma.fst
  invFun a := ⟨a,canonicalReports (A a).assigned (A a).core,PositiveFields.canonicalSubtotals width (A a).rows,
    ((A a).pass_iff _ _).mpr ⟨rfl,rfl⟩⟩
  left_inv := by
    rintro ⟨a,r,raw,accepted⟩
    obtain ⟨rfl,rfl⟩ := ((A a).pass_iff r raw).mp accepted
    rfl
  right_inv _ := rfl

end NativeReportCandidate
end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalBootedRouteDecoding

/-! # The pre-call decoder on the physical signed bodies of all supported teams -/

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

/-- The pre-call decoder fixes the entire joint native start before the
post-call clocks, generated cells and paid reader have been chosen. -/
structure PreparedHistoryDecoder where
  /-- Decode and restore the physical exterior and each bare prefix. -/
  bare :
    ∀ (Route : Hist → Type) (Report : (Fin d → Bool) → (q : Hist) → Route q → Type)
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth U ib hb sb guess id i ⟨code q,c,claim⟩) ≃
          Σ v : Route q,Report i q v),
    {decode : ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id)) ≃
      PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report //
      ∀ i q v claim report,
        let z := decode.symm ⟨i,q,v,claim,report⟩
        let recovered := (routed i q claim).symm ⟨v,report⟩
        z.1.val=recovered.2.1.val ∧ ∀ u : Fin (R+1),
          (z.2 u).2.val=(recovered.2.2 u).val ∧ List.ofFn (z.2 u).1=List.ofFn ((G.jointGuess ib hb sb).symm i u)}

section Support

variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}

/-- Retain precisely the same joint decoder when the returning teams have
been certified. Its physical-support reindexing only forgets the now witnessed
fact that each team can return. -/
noncomputable def PreparedHistoryDecoder.supported
    (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B) :
  ∀ (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (Route : Hist → Type) (Report : (Fin d → Bool) → (q : Hist) → Route q → Type)
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth U ib hb sb guess id i ⟨code q,c,claim⟩) ≃
          Σ v : Route q,Report i q v),
    {decode : JointBeforeCells (supportedTeam id B limit burst room next) ≃
      PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report //
      ∀ i q v claim report,
        let z := decode.symm ⟨i,q,v,claim,report⟩
        let recovered := (routed i q claim).symm ⟨v,report⟩
        z.1.val=recovered.2.1.val ∧ ∀ u : Fin (R+1),
          (z.2 u).2.val=(recovered.2.2 u).val ∧ List.ofFn (z.2 u).1=List.ofFn ((G.jointGuess ib hb sb).symm i u)}

 := by
  intro limit burst room next Route Report routed
  let team := supportedTeam id B limit burst room next
  have membership (y : {ext // PositiveExterior G args pin w ext}) :=
    PinStart.preCallSupport_iff (id := id) U y.val y.property
  let start := supportedTeam_start id B limit burst room next
  let before := PinStart.positivePrefixes U membership team start
  let bare := decoder.bare Route Report routed
  refine ⟨before.trans bare.val,?_⟩
  intro i q v claim r
  let issued := bare.val.symm ⟨i,q,v,claim,r⟩
  have fields := bare.property i q v claim r
  exact ⟨(PinStart.positivePrefixes_symm_wire U membership team start issued).trans fields.1,
    fun u => ⟨(PinStart.positivePrefixes_symm_return U membership team start issued u).trans ((fields.2 u).1),
      (PinStart.positivePrefixes_symm_digits U membership team start issued u).trans ((fields.2 u).2)⟩⟩

/-- Reading a supported tuple first forgets the certificate that all teams
can return, then invokes the original pre-call decoder. -/
theorem PreparedHistoryDecoder.supported_apply
    (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth U ib hb sb guess id i ⟨code q,c,claim⟩) ≃
          Σ v : Route q,Report i q v)
    (z : JointBeforeCells (supportedTeam id B limit burst room next)) :
    (decoder.supported limit burst room next Route Report routed).val z =
      (decoder.bare Route Report routed).val
        (PinStart.positivePrefixes U (fun y => PinStart.preCallSupport_iff (id := id) U y.val y.property)
          (supportedTeam id B limit burst room next) (supportedTeam_start id B limit burst room next) z) := rfl

end Support

/-- Recognition on one actual booted team's native preparation decides the
whole published history. The remaining routing inversion works independently
at every valid decoded history, raw pin and proposed subtotal. -/
noncomputable def decodePreparedHistory
    (recognize : ∀ (p : Fields) (z : HeaderExterior L p.bits) (u : Fin (R+1))
      (node : BootedPinStart gen G pub reg args pin z.val u), node.start.Prefix id → ∃ q, code q=p.profile) :
    PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B := by
  constructor
  intro Route Report routed
  have accepted (raw : Fin d → Bool) (p : Fields) (run : ParsedPreCall G args pin L fixed hw size base fit
      headerWidth U ib hb sb guess id raw p) : ∃ q, code q=p.profile := by
    let headers := positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
    let y := headers.symm ⟨p,run.1⟩
    let node := B y 0
    exact recognize p run.1 0 node ⟨(G.jointGuess ib hb sb).symm raw 0,run.2 0⟩
  refine ⟨jointPreparedFields G args pin L fixed hw size base fit headerWidth U ib hb sb guess code accepted routed,?_⟩
  intro i q v claim report
  let prep := jointPreparedFields G args pin L fixed hw size base fit headerWidth U ib hb sb guess code accepted routed
  let z := prep.symm ⟨i,q,v,claim,report⟩
  have row := jointPreparedFields_symm_wire G args pin L fixed hw size base fit headerWidth U ib hb sb guess
    code accepted routed i q v claim report
  refine ⟨row,fun u => ⟨jointPreparedFields_symm_return G args pin L fixed hw size base fit headerWidth U ib hb sb
    guess code accepted routed i q v claim report u,?_⟩⟩
  have digits := jointPreparedFields_symm_pin G args pin L fixed hw size base fit headerWidth U ib hb sb guess
    code accepted routed i q v claim report u
  exact congrArg List.ofFn digits

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedReaderFinish

/-! # Addressed reader sources on the chosen positive team's native finish -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM CompactMachine CellMacro.Generator BorderVNP.Cube SignedTaskArena
open TeamContraction.ProcessorSlots DiagonalTallyRAM DiagonalTallyMaterialize DiagonalResidueRAM
open scoped BigOperators

variable {dim b h K s n w : ℕ} {id : TableEntry dim b h K s → ℕ} {gen : Fragment IO}

/-- From the supplied records and their local subtotal, the actual positive
team's chosen returning bank keeps the original reader operands and contains
the global sums of the same physical rows. The suffix has no guess tape. -/
theorem reader_finish (S : PositiveTeam id gen n w) (p : S.Prefix) (ok : S.tallyReturns p)
    (l : SignedTaskArena.Layout) (A : StartupArena) (entryCount pins raw d teams team width : ℕ)
    (os : List Operand) (rows : Fin teams → Fin d → ℕ)
    (bank : Bank w) (selected : Memory w) (events : List (TeamRAM.Event w))
    (pd : l.dim=d) (pt : l.cube.teams=teams) :
    let mac := install gen n S.routines
    let r := cellBank S.pub mac p.2.val.2.1 p.2.val.2.2
    let ar := l.after.arenaFor os.length raw d teams team width
    Runs S.pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      r p.2.val.2.2 events bank selected →
    (∀ k < l.after.start, k ≠ (S.pub 0).val+35 → selected k=p.2.val.2.2 k) →
    ∀ input : AlignedAllocationInput ar S.pub selected os (broadcast width rows) l.after.descriptors,
    (∀ c : Fin d, ar.localRow os c.val=rows ⟨team,input.fit.team⟩ c) →
    (∀ i c, rows i c<2^width) → (∀ c, ∑ i,rows i c<2^w) →
    (S.pub 0).val=A.frame → entryCount*w ≤ A.copied → pins ≤ A.count →
    A.next ≤ l.cube.header.header → os.length ≤ l.after.bound.operands →
    ReaderKept A entryCount pins S.memory (S.pins p.1).val.2.2 p.2.val.2.2 →
      ReaderKept A entryCount pins S.memory (S.pins p.1).val.2.2 (S.finish p ok).val.2.2 ∧
      ∀ c : Fin d,∀ j<w, (S.finish p ok).val.2.2 (l.tallyBits+(c.val*w+j)) =
        word w (((∑ i,rows i c).testBit j).toNat) := by
  intro mac r ar prep keep input localCounts rowFit sumFit frame packet ix geom cap before
  obtain ⟨es,t,mt,run,_,_,sum⟩ := signedFinish_runs ar S.pub mac r bank p.2.val.2.2 selected events
    os l.after.descriptors (traceCost events) rows prep le_rfl input localCounts rowFit sumFit
  have saved := ReaderKept.after_finish A entryCount pins l raw d teams team width S.pub mac
    r bank S.memory (S.pins p.1).val.2.2 p.2.val.2.2 selected events os (broadcast width rows)
    prep keep input run frame packet ix geom cap before
  rw [(S.finish_matches p ok run).2.2]
  refine ⟨saved,?_⟩
  have dst : (ar.bitFrame w).dst=l.tallyBits := by
    simpa only [pd,pt] using l.tallyBits_actual cap raw team width w
  intro c j hj
  rw [←dst]
  exact sum c j hj

end RoutingISA.Evaluator.PositiveTeam

end BorderVNP
end Computability
end OAI

end
