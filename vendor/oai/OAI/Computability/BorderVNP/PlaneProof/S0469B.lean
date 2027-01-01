module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0458
public import OAI.Computability.BorderVNP.PlaneProof.S0409B
public import OAI.Computability.BorderVNP.PlaneProof.S0461B
public import OAI.Computability.BorderVNP.PlaneProof.S0454B
public import OAI.Computability.BorderVNP.PlaneProof.S0448B
public import OAI.Computability.BorderVNP.PlaneProof.S0446B
public import Mathlib.Data.List.Forall2
public import OAI.Computability.BorderVNP.PlaneProof.S0457B
public import OAI.Computability.BorderVNP.PlaneProof.S0214
public import OAI.Computability.BorderVNP.PlaneProof.S0037
public import OAI.Computability.BorderVNP.PlaneProof.S0408B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomReportRows

/-! # Source rows and unary uses in the selected signed report allocation

Original bundle ordinals enumerate a leaf and a seed-grid tile. The one-copy
mark list is the sidecar read from that tile's true compact packet. Repeating
those marks for every genuine original copy counts exactly one occurrence for
each batch, grammar label and exponent place before filtering by final owner.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports DiagonalTallyAllocation RoutingISA.SignedTaskArena
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical BigOperators

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    {N leaves copies : ℕ}
    (wits : Fin leaves → WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (origin : Fin N ≃ Fin leaves × (Fin q → Deck (depth+2)))
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : ∀ i, ((wits i).routedFine position).Site ↪ Fin s)
    (edges : ∀ i, ((wits i).routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    (slot base : Fin N → ℕ) (bank : Fin N → ℕ → Bool)

local notation "V" => (Fin q → Deck (depth+2))
local notation "marked" => seedSiteCapacity n r q depth
local notation "expBits" => Nat.clog 2 (r*(2*d.val+1)+1)
local notation "Label" => GrammarLabel (Fin n × Bool) (Fin g) n

/-- Each actual source ordinal carries its original leaf's own routed seed
box, opaque factor body, sidecar, repetition and receiving-bank bits. -/
noncomputable abbrev physicalReportRow (j : Fin N) : ReportBundle :=
  let i := (origin j).1
  (wits i).seedUseBundle position code (sites i) (edges i) ports channels groups (origin j).2
    (slot j) (base j) copies (bank j)

local notation "source" => physicalReportRow (copies:=copies) wits position origin code sites edges
  ports channels groups slot base bank

/-- The original bundle count, the one-copy mark bound, and the global
expanded use count hold for independent choices of every leaf witness. -/
theorem physicalReportInventory :
    N = leaves*GridHosts.tileCount q depth ∧ (∀ j, (source j).positions.length ≤ marked) ∧
    (∑ j, (source j).useCount) = leaves*Fintype.card Label*expBits*copies := by
  have count : N=leaves*GridHosts.tileCount q depth := by
    simpa only [Fintype.card_prod,Fintype.card_fin,GridHosts.tileCount] using Fintype.card_congr origin
  refine ⟨count,fun j => (wits (origin j).1).seedPositions_length position code (sites _) (edges _) ports _,?_⟩
  let next (i : Fin leaves) (v : V) := 3*marked + Inherited.incoming ((wits i).seedGrouped position) v
  let uses (z : Fin leaves × V) :=
    ((wits z.1).sidecarPositions position code (sites z.1) (edges z.1) ports z.2 (next z.1 z.2)).length*copies
  change (∑ j, uses (origin j)) = _
  rw [origin.sum_comp uses,Fintype.sum_prod_type]
  exact sidecar_total_witnesses position code ports leaves copies wits sites edges next

variable (arena : RoutingISA.CubeArena.Layout) {H : ℕ}
    (teamNumbers : Fin leaves × Fin copies ↪ Fin arena.teams) (params : GrammarLabel (Fin n × Bool) (Fin g) n ↪ Fin H)
    (gadgets word : ℕ)
local notation "bound" => reportBounds arena (leaves*GridHosts.tileCount q depth) marked H expBits gadgets word

include teamNumbers params in
/-- All source-side premises of the native report allocator hold for the
actual seed rows and the selected physical reservation. In particular every
retained bundle contributes its six fixed supplemental words even if empty. -/
theorem physicalReportRows_room (owner : Fin N → Fin arena.cells) :
    N=(bound).bundles ∧ (∀ j, (source j).positions.length ≤ (bound).marked) ∧
    (∑ j, (source j).useCount) ≤ (bound).uses ∧
    ∀ cell : Fin arena.cells, supplementWords ((BundleDirectory.sourceRows owner cell.val).map source) ≤
      (bound).supplementStride := by
  obtain ⟨count,marks,total⟩ := physicalReportInventory (copies:=copies) wits position origin code sites
    edges ports channels groups slot base bank
  have teams : leaves*copies ≤ arena.teams := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_embedding teamNumbers
  have pars : Fintype.card Label ≤ H := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding params
  refine ⟨count,marks,?_,?_⟩
  · rw [total]
    calc
      leaves*Fintype.card Label*expBits*copies = (leaves*copies)*(Fintype.card Label*expBits) := by ring
      _ ≤ arena.teams*(H*expBits) := Nat.mul_le_mul teams (Nat.mul_le_mul_right _ pars)
  · intro cell
    have supp := report_supplement arena N marked H expBits gadgets word owner cell source marks
    change _ ≤ (leaves*GridHosts.tileCount q depth)*(9*marked+6)
    change _ ≤ N*(9*marked+6) at supp
    exact count ▸ supp

include teamNumbers params in
/-- The physical signed layout and retained original row directory supply the
report scanner's complete allocation certificate. The receiving hypothesis
is the actual bank width of each named local cell. -/
theorem physicalReportAllocation (task : Layout) (geometry : task.cube=arena)
    (chosen : task.p.report=bound) (banks : RoutingISA.CellBanks.Layout)
    (bankCells : banks.cells=arena.cells) (bankBase : banks.bankStart=arena.cellBank)
    (bankWidth : banks.stride=arena.cellStride) (frame control header body zeroAddr : ℕ)
    (lower : frame+96 ≤ arena.cellBank) (owner : Fin N → Fin arena.cells)
    (team : Fin arena.cells → ℕ) (current : ℕ)
    (cs : List (ReportCell (reportLayout task.before task.after frame control H header body zeroAddr)))
    (cells : Fin cs.length ≃ {v : Fin arena.cells // team v=current})
    (numbers : ∀ i, cs[i].number=(cells i).val.val)
    (grouped : ∀ i : Fin cs.length, cs[i].bundles=(BundleDirectory.sourceRows owner (cells i).val.val).map source)
    (receive : ∀ c∈cs, c.external=banks.bank c.number ∧ c.supplied+c.tailWidth ≤ banks.stride) :
    ReportAllocation task.before task.after banks (reportLayout task.before task.after frame control H header body zeroAddr)
      cs task.after.reportCursor := by
  obtain ⟨cnt,marks,uses,supp⟩ := physicalReportRows_room wits position origin code sites edges ports
    channels groups slot base bank arena teamNumbers params gadgets word owner
  have cellsEq : task.before.bound.cells=arena.cells := congrArg Bounds.cells chosen
  have before : banks.bankStart+banks.cells*banks.stride ≤ task.before.start := by
    rw [bankBase,bankCells,bankWidth]
    change arena.stop ≤ _
    rw [← geometry]
    apply LE.le.trans _ task.constants_le_before
    unfold RoutingISA.CubeConstants.arenaEnd RoutingISA.CubeConstants.idBase
    omega
  have after : task.before.limit ≤ task.after.start := by
    change _ ≤ task.before.limit+3*task.cube.cells+7*task.cube.cells+
      task.p.scratchStride*task.cube.cells+task.p.burstStride*task.cube.cells
    omega
  apply ReportAllocation.of_sourceRows task.before task.after banks frame control H header body zeroAddr cs
    cellsEq.ge owner team current cells source numbers grouped (bankCells.trans cellsEq.symm) rfl
    (bankBase.symm ▸ lower) before after receive
  · rw [show task.before.bound=bound from chosen]; exact supp
  · rw [show task.after.bound=bound from chosen]; exact cnt.le
  · rw [show task.after.bound=bound from chosen]; exact marks
  · rw [show task.after.bound=bound from chosen]; exact uses

/-- Instantiate the original power-slot injection for the canonical single
seed witness and the actual stable final-owner enumeration. No report bits
are spent a second time when several seeds end in the same final cell. -/
noncomputable def retainedOwnedPowerEmbedding
    (W : WiredWitness G d D q depth order state)
    (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (owner : Fin N → Fin arena.cells) (team : Fin arena.cells → ℕ) (current : ℕ)
    {l : ReportLayout} (cs : List (ReportCell l)) (cells : Fin cs.length ≃ {v : Fin arena.cells // team v=current})
    (ordered : ∀ i : Fin cs.length, cs[i].bundles = (BundleDirectory.sourceRows owner (cells i).val.val).map
      (W.retainedBundle (copies:=copies) position origin code siteID edgeID ports channels groups slot base bank)) :
    ((v : {v : Fin arena.cells // team v=current}) × UsePositions ((BundleDirectory.sourceRows owner v.val.val).map
      (W.retainedBundle (copies:=copies) position origin code siteID edgeID ports channels groups slot base bank))) ↪
      PowerSlot (Fin arena.teams) (Fin H) expBits :=
  W.ownedPowerEmbedding position origin code siteID edgeID ports (W.retainedReportStart position origin)
    (W.retainedBundle (copies:=copies) position origin code siteID edgeID ports channels groups slot base bank)
    (fun _ => rfl) owner team current cs cells ordered (fun _ => rfl) teamNumbers params
    (fun v => (BundleDirectory.sourceRows owner v.val).map
      (W.retainedBundle (copies:=copies) position origin code siteID edgeID ports channels groups slot base bank)) ordered

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCompiledGuardedDirectory

/-! # The concrete cell directory of the selected signed evaluator

The public seed plan fixes the original rows, the compiler, the physical
program and the packet. A pin fills the already placed free words. A
complete guarded choice then reconstructs its original verifier witnesses
and one passing path of that very packet. -/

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

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m} {S : SiteSchedule e}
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
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "baseProg" => Boundary.wiredSeedStatePrograms S W position code sites edges ports copies table words
local notation3 (prettyPrint := false) "source" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf rfl
local notation3 (prettyPrint := false) "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "rows" => (C).privateSiteRows key seeds
local notation3 (prettyPrint := false) "oldPorts" => privatePorts S key
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
local notation3 (prettyPrint := false) "lastProgs" => (C).machine.terminalPrivatePrograms rows (num ∘ pos) leaf baseProg q
local notation3 (prettyPrint := false) "programs" => enrichedSewnPrograms G₁ axes d order position count M leaf rfl (Flat.portRows T (oldPorts T))
  hp q lastProgs
local notation3 (prettyPrint := false) "slabs" => fun j : Fin ((fan S)^T) × (Fin axes → Deck (d+2)) => W.seedSlab position code sites edges ports j.2
local notation3 (prettyPrint := false) "hidden" => W.bottomChoicesEquiv position edges slabs (fun _ => rfl)

open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ)

local notation3 (prettyPrint := false) "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local notation3 (prettyPrint := false) "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((lastState).route.origin v))
local notation3 (prettyPrint := false) "edge" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local notation3 (prettyPrint := false) "port" => (finProdFinEquiv.toEmbedding : FreeBlock R tiles ↪ Fin ((R+1)*tiles))
local notation3 (prettyPrint := false) "original" => originalDescriptionRows M leaf q deliveries rfl order
local notation3 (prettyPrint := false) "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local notation3 (prettyPrint := false) "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q
local notation3 (prettyPrint := false) "allRows" => calibrated G₀ lit order position W code sites edges ports table words good
local notation3 (prettyPrint := false) "rowBudget" => (allRows).choose_spec q number edge port gap
local notation3 (prettyPrint := false) "demandRows" => RoutingOutputs.NativeDemands.rows net cell edge port deliveries original live gap
local notation3 (prettyPrint := false) "recv" => RoutingOutputs.NativeDemands.receiver net cell edge port deliveries original live gap (allRows).choose
local notation3 (prettyPrint := false) "weight" => fun z : Fin (demandRows).length => (demandRows)[z.val].width

/-- The selected machine's true named terminal cells, padded cube routing,
originally inherited work programs, and wire and free-port address spaces. -/
noncomputable def signedCoreDirectory :
    CoreDirectory net cube.pred (BorderVNP.Cube.alphabet α (k+1)) (packed).blocks cube.b cube.h cube.copies R :=
  checkedDirectory net cell (lastState).rows.site edge port programs deliveries original live gap (allRows).choose cube hd rowBudget

local notation3 (prettyPrint := false) "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "terms" => EnrichedTape.tags p fit W position free count M leaf rfl y hy pos hp.block q
local notation3 (prettyPrint := false) "guards" => signedSewn_wellFormed W position code sites edges ports table C words good seeds key
  (num ∘ pos) G₁ count hp rfl q

/-- Each originally retained or newly created program on this physical
history satisfies the signed private cell checks. -/
theorem signedCore_wellFormed (v : (net).Site) :
    let L := (B).programs v
    L.birth.Local ∧ L.program.Schema ∧ L.program.RelativeBoxes ∧ L.program.SignFree := guards v


/-- The directory's occupied pad bits are exactly the crossing slots of the
packet in the numbered expansion. -/
theorem signedCore_slot : (B).slot = (packed).slot := rfl

/-- The native greedy group owner is the corresponding original-team ordinal
of the selected packet. -/
theorem signedCore_team (sel : BorderVNP.Cube.Packet cube.pred (BorderVNP.Cube.alphabet α (k+1)) (packed).blocks →
      BorderVNP.Cube.Selector cube.pred cube.copies cube.h) (g : Fin (BorderVNP.Cube.alphabet α (k+1))) :
    SewnTape.teamNumber (fan S) T copies R count ((packed).team sel g) = (B).owners sel g :=
  (SewnTape.teamNumber (fan S) T copies R count).apply_symm_apply _

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveReportWeights

/-! # Recovering the accepted report choices from unscreened physical cell weights -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse FiniteDiagonal.CellTrace
open scoped Classical

variable {l : ReportLayout} {w order : ℕ}

/-- Integer weight of the actual guessed private bank and the delivered report
on its original cell. -/
noncomputable def AssignedCell.reportWeight (s : AssignedCell l) (r : ReportCell l) : ℤ :=
  s.augmented.weight (lookup (s.pre++r.bits))

/-- The true sign-free checker is nonzero on an arbitrary stream exactly when
there is a genuine native residual choice for that stream. -/
theorem AssignedCell.nonzero_iff_returns (s : AssignedCell l) (h : s.Passing w order)
    (a : ℕ → Bool) (p : ℕ) :
    s.reportWeight (s.report.withTape a p) ≠ 0 ↔ ∃ t,s.Returns w order (s.report.withTape a p) t := by
  let r := s.report.withTape a p
  obtain ⟨u,result⟩ := s.native w order h
  have len : s.pre.length=s.privateWires+s.boundary.length := by simp [AssignedCell.pre]
  have weight := checked_report_weight r s.initial s.pre s.bundles s.observations h.unsigned (len ▸ h.layout)
    (h.seen r.bits) h.core (by simpa only [r,ReportCell.withTape,tapeBundles_useCount] using h.uses) h.range h.fit
  dsimp only at weight
  rw [len] at weight
  change s.augmented.weight (lookup (s.pre++r.bits)) ≠ 0 ↔ _
  change s.augmented.weight (lookup (s.pre++r.bits)) = (if r.bits=s.spelling then 1 else 0) at weight
  rw [weight]
  by_cases same : r.bits=s.spelling
  · refine ⟨fun _ => ⟨(u,false),(result a p _).mpr ⟨same,rfl⟩⟩,fun _ => ?_⟩
    rw [ite_eq_left same]
    decide
  · constructor
    · intro nonzero
      exact (nonzero (ite_eq_right same)).elim
    · rintro ⟨t,ret⟩
      exact (same ((result a p t).mp ret).1).elim

private theorem tapeRows_iff (ss : List (AssignedCell l)) (ok : ∀ s ∈ ss,s.Passing w order)
    (a : ℕ → Bool) (p : ℕ) :
    let rows := tapeCells a p (ss.map AssignedCell.report)
    List.Forall₂ (fun s r => s.reportWeight r ≠ 0) ss rows ↔ ∃ ts, BatchReturns w order ss rows ts := by
  induction ss generalizing p with
  | nil => exact ⟨fun _ => ⟨[],trivial⟩,fun _ => .nil⟩
  | cons s ss ih =>
    let r := s.report.withTape a p
    let tail := tapeCells a (p+s.report.tailWidth) (ss.map AssignedCell.report)
    have check := s.nonzero_iff_returns (ok s List.mem_cons_self) a p
    have rest := ih (fun v hv => ok v (.tail s hv)) (p+s.report.tailWidth)
    change List.Forall₂ _ (s::ss) (r::tail) ↔ ∃ ts, BatchReturns w order (s::ss) (r::tail) ts
    constructor
    · intro pair
      obtain ⟨hv,ht⟩ := List.forall₂_cons.mp pair
      obtain ⟨t,rt⟩ := check.mp hv
      obtain ⟨ts,rs⟩ := rest.mp ht
      exact ⟨t::ts,rt,rs⟩
    · rintro ⟨_ | ⟨t,ts⟩,h⟩
      · exact h.elim
      · exact .cons (check.mpr ⟨t,h.1⟩) (rest.mpr ⟨ts,h.2⟩)

/-- An arbitrary physical report assignment has the frozen number of rows. -/
theorem assignedRows_length {ss : List (AssignedCell l)} (r : ReportAssignments (ss.map AssignedCell.report)) :
    r.val.length=ss.length := by
  have same := congrArg List.length r.property
  simpa only [eraseReportBits,tapeCells_length,List.length_map] using same

/-- Unscreened received report fields pass on their owned cell weights if
and only if actual native choices exist for every cell. -/
theorem assignedRows_iff (ss : List (AssignedCell l)) (ok : ∀ s ∈ ss,s.Passing w order)
    (r : ReportAssignments (ss.map AssignedCell.report)) :
    (∀ i : Fin ss.length, (ss.get i).reportWeight (r.val.get (Fin.cast (assignedRows_length r).symm i)) ≠ 0) ↔
      ∃ ts, BatchReturns w order ss r.val ts := by
  let tape := (reportAssignmentEquiv (ss.map AssignedCell.report)).symm r
  have rows : cellsOfTape (ss.map AssignedCell.report) tape = r.val :=
    congrArg Subtype.val ((reportAssignmentEquiv (ss.map AssignedCell.report)).apply_symm_apply r)
  have same := tapeRows_iff ss ok (fun i => if h : i<(reportBits (ss.map AssignedCell.report)).length then tape ⟨i,h⟩ else false) 0
  change List.Forall₂ _ ss (cellsOfTape _ tape) ↔ ∃ ts,BatchReturns w order ss (cellsOfTape _ tape) ts at same
  rw [rows,List.forall₂_iff_get] at same
  constructor
  · intro h
    exact same.mp ⟨(assignedRows_length r).symm,fun i hi _ => h ⟨i,hi⟩⟩
  · intro h i
    exact (same.mpr h).2 i.val i.isLt (i.isLt.trans_eq (assignedRows_length r).symm)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedScheduleCounts

/-! # Physical counts of the signed label and demand scheduler -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Cover Crossing Packing TeamScales Shortening Shortening.PublicCapacity
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F : Type} [Field F] {e : PaidIdentity F D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {extra a E dlog Q A B j : ℕ} {s : EpochScales S a extra}

/-- A constant depending only on the initial deck dimension, accounting for all
initial directed cables, the four sewn cable slots, and every data candidate. -/
noncomputable def signedRowConstant (D : ℕ) := Fintype.card (DeckGrid.Direction (Fintype.card (Epoch.Cube D)))+18

/-- Count the real terminal cells, padded internal and external cable slots, and
every emitted seven-word data row, before and after reading private placements.
The growth and multiplicity are exactly those used by the calibrated window. -/
theorem JointSchedule.eventually_signed_schedule_counts (b : JointSchedule s E dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let M := max ((epochGrowth S extra)^T) R
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      let J := (epochCopies S)^T*V
      1 ≤ r ∧ 1 ≤ R ∧ R ≤ M ∧ r ≤ V ∧ (V:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) ∧
      J ≤ R*V ∧ R ≤ Cube.alphabet s.α n ∧ ∀ desc,
        let dir := ExternalSew.freeDirectory (b.physical.teamsPred n) r (literal s.α n) (b.physical.link n)
          V (blockWidth (r*n) V) J desc
        dir.candidates ≤ 8*(R*V) ∧ ∀ pp lp,
        1+cells+cables+(dir.directory pp lp).length ≤ signedRowConstant D*(V+1)*(M+1) := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 ≤ (s.τ:ℝ) := by exact_mod_cast s.tau_pos.le
  have block := ExternalSew.eventually_block_fields (Epoch.Cube D) α0 s.alpha_small τ0 s.tau_small
    (epochCopies_pos S) s.copy_rate
  filter_upwards [b.eventually_lengths 0,b.eventually_directory_cover,block,
    eventually_compiled_dimensions S s,eventually_ranges S s (fun _ => 0) (fun _ => 0),
    eventually_ge_atTop 1] with n size cover slots dims range hn
  intro r R start V T M cells cables J
  let deg := Fintype.card (DeckGrid.Direction (Fintype.card (Epoch.Cube D)))
  have hr : 1 ≤ r := stretch_one ..
  have hR : 1 ≤ R := Nat.succ_pos _
  have leR : R ≤ M := le_max_right ..
  have vRoom : (V:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) := size.cover.2.2.2.1
  have original : J ≤ R*V := Nat.mul_le_mul_right V cover.2.2
  have realn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have abc : R ≤ Cube.alphabet s.α n := by
    have grow : (R:ℝ) ≤ (n:ℝ)^(3*(s.α:ℝ)) := size.teams.2.trans
      (Real.rpow_le_rpow_of_exponent_le realn (by linarith))
    exact (Nat.cast_le (α := ℝ)).mp (grow.trans (Nat.le_ceil _))
  refine ⟨hr,hR,leR,cover.1,vRoom,original,abc,?_⟩
  intro desc dir
  have short : literal s.α n ≤ n := Nat.floor_le_of_le (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le realn (show 1-(s.α:ℝ)/3 ≤ 1 by linarith))
  have aligned := slots r hr (r*n) (Nat.mul_pos hr hn) le_rfl
  have count := dir.candidates_le aligned.1 le_rfl ((Nat.mul_le_mul_left r short).trans aligned.2.1) cover.1 original
  refine ⟨count,?_⟩
  intro pp lp
  let old := boundary S start T
  let bot := bottom (D:=D) start
  have rows := epochRows_le e S.positiveFanIn S.rounds (interiors S) V (bins S) (seedCount S start)
    (range r hr).1 bot T
  change old.volume V ≤ (epochRowFactor S)^T*bot.volume V at rows
  have bots : bot.volume V ≤ (deg+3)*(V+1) := by
    change V+V*deg+V+1 ≤ (deg+3)*(V+1)
    nlinarith
  have grow : (epochRowFactor S)^T ≤ M+1 := ((Nat.pow_le_pow_left (epochGrowth_bounds S extra).2.2.2.2.1 T).trans
    (le_max_left _ _)).trans (Nat.le_succ M)
  let sizeBound := (V+1)*(M+1)
  have edges : old.edges ≤ (deg+3)*sizeBound := calc
    old.edges ≤ old.volume V := by unfold Shape.volume; omega
    _ ≤ (epochRowFactor S)^T*bot.volume V := rows
    _ ≤ (M+1)*((deg+3)*(V+1)) := Nat.mul_le_mul grow bots
    _ = (deg+3)*sizeBound := by dsimp only [sizeBound]; ring
  have live : R*V ≤ sizeBound :=
    (Nat.mul_le_mul (Nat.le_succ V) (leR.trans (Nat.le_succ M))).trans' (Nat.mul_comm R V).le
  have atLeast : V+1 ≤ sizeBound := Nat.le_mul_of_pos_right (V+1) (Nat.succ_pos M)
  have cellsLow : cells ≤ V := (dims r hr).1
  have emitted : (dir.directory pp lp).length ≤ 8*(R*V) := (dir.directory_length_le pp lp).trans count
  change 1+cells+(old.edges+4*(R*V))+(dir.directory pp lp).length ≤ (deg+18)*(V+1)*(M+1)
  rw [Nat.mul_assoc (deg+18)]
  change _ ≤ (deg+18)*sizeBound
  nlinarith [Nat.mul_le_mul_left 8 live,Nat.mul_le_mul_left 4 live]

end Diagonal

end BorderVNP
end Computability
end OAI

end
