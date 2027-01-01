module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0529
public import OAI.Computability.BorderVNP.PlaneProof.S0482B
public import OAI.Computability.BorderVNP.PlaneProof.S0488
public import OAI.Computability.BorderVNP.PlaneProof.S0403
public import OAI.Computability.BorderVNP.PlaneProof.S0474B
public import OAI.Computability.BorderVNP.PlaneProof.S0524
public import OAI.Computability.BorderVNP.PlaneProof.S0448
public import OAI.Computability.BorderVNP.PlaneProof.S0441
public import OAI.Computability.BorderVNP.PlaneProof.S0529B
public import OAI.Computability.BorderVNP.PlaneProof.S0501

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalAcceptedGuardedCores

/-! # Recovering the guarded original core from an entire positive execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction ProcessorSlots TeamContraction.JointHeader DiagonalTallyCellReports
open CellMacro.Generator BorderVNP.Cube
open scoped Classical

variable {R n w axes b h K s dim width : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    {X Raw Hist : Type} {Route : Hist → Type} {Bank : Hist → Type} {Report : (i : Raw) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (J : ∀ x (p : (u : Fin (R+1)) → (S x u).Prefix),
      JoinedCells (fun u => (S x u).pub) (fun u => (S x u).postMemory) (fun u => (S x u).generated) p)
    (prep : JointBeforeCells S ≃ PreparedFields Raw Hist (Fin ((R+1)*dim*width) → Bool) Route Report)
    (banks : ∀ f : PreparedFields Raw Hist (Fin ((R+1)*dim*width) → Bool) Route Report,
      (J (prep.symm f).1 (prep.symm f).2).Private ≃ Bank f.2.1)

local notation "Claim" => Fin ((R+1)*dim*width) → Bool

/-- The physical report-row numbering and observed cell bank for an arbitrary
proposed original core, before screening the reports or the subtotal word. -/
structure PreparedCellRows (i : Raw) (q : Hist) (v : Route q × Bank q) where
  /-- Layout at the team that actually receives the cell. -/
  layout : Fin (R+1) → ReportLayout
  /-- Ordered cell directory of each receiving team. -/
  cells : ∀ u, List (AssignedCell (layout u))
  /-- Physical report digits in the order of these cell rows. -/
  order : Report i q v.1 ≃ NativeReports cells
  /-- On every proposal the same pre-call RAM and private bits supply these rows. -/
  read : PreparedReportImage S J prep banks i q v cells order

section
variable {S J prep banks} {i : Raw} {q : Hist} {v : Route q × Bank q}

/-- The unchecked native execution built from this addressed report directory. -/
noncomputable abbrev PreparedCellRows.candidate (P : PreparedCellRows S J prep banks i q v) :=
  preparedUnchecked S J prep banks i q v P.cells P.order P.read

end

variable (rows : ∀ i q v, PreparedCellRows S J prep banks i q v)

variable {reserve groups cap : ℕ}
    (header : Raw → (q : Hist) → Route q × Bank q → PositiveFields reserve axes groups cap (R+1) dim width)
    (guard : Raw → (q : Hist) → Route q × Bank q → Prop)
    (sound : ∀ i q v r c, let A := (rows i q v).candidate
      (A.joined r c (A.candidate r c).1).privateWeight (A.candidate r c).2 ≠ 0 → guard i q v)
    (complete : ∀ i q v, guard i q v → ((rows i q v).candidate).Completion (header i q v))

/-- Decode the actual shared exterior and all native histories, transport the original
private banks, then check every proposed report and every subtotal. The resulting
fiber retains each guarded original core exactly once, including cores whose
later residue entry evaluates to zero. -/
noncomputable def acceptedGuardedEquiv :
    AcceptedExterior S J ≃ (Σ i : Raw, Σ q : Hist, {v : Route q × Bank q // guard i q v}) := by
  refine (acceptedPrefixBankEquiv S J prep banks).trans (Equiv.sigmaCongrRight fun i =>
    Equiv.sigmaCongrRight fun q => ?_)
  let proposals := Equiv.sigmaCongrRight fun v : Route q × Bank q =>
    preparedReportsEquiv S J prep banks i q v (rows i q v).cells (rows i q v).order (rows i q v).read
  exact proposals.trans (UncheckedCandidate.guardedSourceEquiv (fun v => (rows i q v).candidate)
    (header i q) (guard i q) (sound i q) (complete i q))

include sound complete in
/-- The raw pin, history, source route and original private bank are the ones obtained
before the guessed checks; eliminating reports changes none of these coordinates. -/
theorem acceptedGuardedEquiv_read (a : AcceptedExterior S J) :
    let old := acceptedPrefixBankEquiv S J prep banks a
    let decoded := acceptedGuardedEquiv S J prep banks rows header guard sound complete a
    (⟨decoded.1,decoded.2.1,decoded.2.2.val⟩ : Σ _ : Raw, Σ q : Hist, Route q × Bank q) =
      ⟨old.1,old.2.1,old.2.2.1⟩ := rfl


/-- Reconstruct the full physical positive assignment for a guarded source.
This emits the actual canonical report digits and the row subtotals checked
by each team at its own finishing addresses. -/
noncomputable def restoreGuarded (i : Raw) (q : Hist) (v : Route q × Bank q) (hv : guard i q v) :
    AcceptedExterior S J := by
  let A := (rows i q v).candidate
  let H := complete i q v hv
  let rr := canonicalReports A.assigned H.core
  let c := PositiveFields.canonicalSubtotals width H.rows
  let fields : PreparedFields Raw Hist Claim Route Report := ⟨i,q,v.1,c,(rows i q v).order.symm rr⟩
  exact ⟨(prep.symm fields).1,⟨A.candidate rr c,
    ((A.completed H).pass_iff rr c).mpr ⟨rfl,rfl⟩⟩⟩

/-- The inverse inserts the original private bank into the jointly prepared
prefix. In particular all later reads are from the very same execution that
appears in the integer sum. -/
theorem acceptedGuardedEquiv_symm (i : Raw) (q : Hist) (v : Route q × Bank q) (hv : guard i q v) :
    (acceptedGuardedEquiv S J prep banks rows header guard sound complete).symm ⟨i,q,v,hv⟩ =
      restoreGuarded S J prep banks rows header guard complete i q v hv := rfl

include sound complete in
/-- On a complete accepted execution the product of the signed private
validator returns is one, even when the lead residue computation vanishes. -/
theorem acceptedGuarded_privateWeight (a : AcceptedExterior S J) :
    (J a.1 a.2.val.1).privateWeight a.2.val.2 = 1 := by
  obtain ⟨⟨i,q,v,hv⟩,rfl⟩ := (acceptedGuardedEquiv S J prep banks rows header guard sound complete).symm.surjective a
  rw [acceptedGuardedEquiv_symm]
  let A := (rows i q v).candidate
  let H := complete i q v hv
  let rr := canonicalReports A.assigned H.core
  let c := PositiveFields.canonicalSubtotals width H.rows
  exact UncheckedCandidate.Completion.privateWeight_one A H rr c (((A.completed H).pass_iff rr c).mpr ⟨rfl,rfl⟩)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveOwnedReportInputs

/-! # Original private banks at the actual positive program's owned sparse calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine RoutingISA.CellDispatch DiagonalTallyCellReports
open scoped Classical

variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

local notation3 "size" => placedSize N state
local notation3 "key" => (fun v => (cell v).val)
local notation3 "progs" => (fun v => (state v).program)
local notation3 "atRow" => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw
local notation3 "allRows" => R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw
local notation3 (prettyPrint := false) "num" => (fun (u : Fin T) (i : Fin (R.cells u).length) => R.order ⟨u,i⟩)
local notation3 "supply" c => pathSupply N cell edgeID portID owners slot ports q c

private theorem castBits {m n : ℕ} (h : m=n) (a : Fin n → Bool) :
    List.ofFn (a ∘ Fin.cast h) = List.ofFn a := by
  subst n
  rfl

/-- The assignment attached to this original report cell consists of exactly
its original raw choices, including the staged bits after the cable lanes. -/
theorem assignedAt_privateBits (u : Fin T) (i : Fin (R.cells u).length) :
    List.ofFn ((atRow u i).assignment) = List.ofFn (raw (num u i)) := by
  let c := num u i
  let widths := Packing.FinalReports.bank_sizes N cell progs c
  let g := privateWires N cell size c (raw c)
  let st := privateStaging N cell size c (raw c)
  change List.ofFn (Fin.append (g ∘ Fin.cast widths.1) (st ∘ Fin.cast widths.2.1))=List.ofFn (raw c)
  rw [List.ofFn_fin_append,castBits,castBits,← List.ofFn_fin_append]
  exact congrArg List.ofFn Fin.append_castAdd_natAdd

/-- The boundary attached to the report row is the full supplied bit vector
of this very cell in the original routed assignment. -/
theorem assignedAt_boundary (u : Fin T) (i : Fin (R.cells u).length) :
    (atRow u i).boundary=List.ofFn (supply (num u i)) :=
  castBits (Packing.FinalReports.bank_sizes N cell progs (num u i)).2.2 _

/-- Recover the raw private bank width from the actual source assignment,
including cells having an empty private bank. -/
theorem assignedAt_width (u : Fin T) (i : Fin (R.cells u).length) :
    (atRow u i).privateWires=externalBase N cell (num u i) size := by
  have words := R.assignedAt_privateBits N cell siteID edgeID portID state owners slot ports owner bottom q raw u i
  simpa only [List.length_ofFn] using congrArg List.length words

variable (reports : NativeReports (R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw))

local notation3 (prettyPrint := false) "observed" => (fun (u : Fin T) (i : Fin (R.cells u).length) =>
  (reports u).val.get (Fin.cast (((assignedRows_length (reports u)).trans (List.length_ofFn (f := atRow u))).symm) i))

variable {dim box lanes selectors symbols w order : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    (S : Fin T → PositiveTeam id SparseExterior.driver order w) (p : ∀ u,(S u).Prefix)
    (team : Fin C → Fin T) (base : Fin T → ℕ)
    (table : ∀ u,OwnerTable (S u).pub ((S u).postMemory (p u)) ⟨u.val,base u,C⟩ (PositiveTeam.ownerWord team))
    (owned : ∀ u (i : Fin (R.cells u).length), team (R.order ⟨u,i⟩)=u)
local notation3 "J" => PositiveTeam.joinOwnedRows S p team base table

/-- The report checker's physical arguments before its private bit guesses.
The first equality comes from the native sparse translator at the final
typed return. The second equality identifies its original sorted packet,
the spliced binding rows and the decoded routed supply with the actual
frozen cell. These data can vary with every report and preparation. -/
structure NativeCallInputs where
  /-- Global sparse calls in the receiving team's real compact serializer. -/
  typed : Fin T → ℕ → CellInput
  /-- Actual generated cells at the particular final states of the preparations. -/
  published : ∀ u,((S u).generated (p u)).cell=typed u
  /-- The typed call from the restored original packet and its source-weight bindings. -/
  restored : ∀ u (i : Fin (R.cells u).length),
    typed u (num u i).val=⟨(atRow u i).augmented,(atRow u i).privateWires,
      (atRow u i).boundary++(observed u i).bits⟩

variable (X : NativeCallInputs R N cell siteID edgeID portID state owners slot ports owner bottom q raw reports S p)

include owned X in
/-- Locate the original row using the global owner word in the true final
dispatch table, then read its exact cell input on its receiving team. -/
theorem joined_cell_at (u : Fin T) (i : Fin (R.cells u).length) :
    (J).cells (num u i)=⟨(atRow u i).augmented,(atRow u i).privateWires,
      (atRow u i).boundary++(observed u i).bits⟩ := by
  rw [PositiveTeam.joined_owned_input,owned u i,X.published]
  exact X.restored u i

include owned X in
/-- Each actual positive private input has exactly as many digits as the
original source at that global cell number. -/
theorem joined_width (c : Fin C) : ((J).cells c).privateWires=externalBase N cell c size := by
  obtain ⟨⟨u,i⟩,rfl⟩ := R.order.surjective c
  exact (congrArg CellInput.privateWires (R.joined_cell_at N cell siteID edgeID portID state owners slot ports owner
    bottom q raw reports S p team base table owned X u i)).trans
      (R.assignedAt_width N cell siteID edgeID portID state owners slot ports owner bottom q raw u i)

local notation3 (prettyPrint := false) "widths" => R.joined_width N cell siteID edgeID portID state owners slot ports owner bottom q raw reports
  S p team base table owned X

include owned X in
/-- A bijection on all bit choices of the installed private generators and
all original raw cable/staging assignments, without checking the guards. -/
noncomputable def privateBankEquiv :
    (J).Private ≃ ((c : Fin C) → Fin (externalBase N cell c size) → Bool) :=
  (J).bankEquiv (Equiv.refl _) (fun c => externalBase N cell c size) widths

local notation3 (prettyPrint := false) "E" => R.privateBankEquiv N cell siteID edgeID portID state owners slot ports owner bottom q raw reports
  S p team base table owned X

/-- A physical inverse image contains every digit of the input raw assignment,
in its original order. -/
theorem privateBankEquiv_bits (a : (c : Fin C) → Fin (externalBase N cell c size) → Bool) (c : Fin C) :
    List.ofFn ((E).symm a c)=List.ofFn (a c) := by
  have seen (j : Fin ((J).cells c).privateWires) :=
    (J).bankEquiv_read (Equiv.refl _) (fun c => externalBase N cell c size) widths ((E).symm a) c j
  have same : (E).symm a c = a c ∘ Fin.cast (widths c) := by
    funext j
    have hj := seen j
    change (E) ((E).symm a) c (Fin.cast (widths c) j)=(E).symm a c j at hj
    rw [Equiv.apply_symm_apply] at hj
    exact hj.symm
  rw [same,castBits]

/-- The original candidate private bits and arbitrary physical report rows
give the joined input image on the genuine positive preparation endpoints.
The row numbering is precisely the compact directory's global enumeration. -/
noncomputable def reportImageOfNativeInputs : (J).ReportImage ((E).symm raw) allRows reports := by
  let number := (Equiv.sigmaCongrRight (fun u => finCongr (List.length_ofFn (f := atRow u)))).trans R.order
  have entry (u : Fin T) (i : Fin (allRows u).length) : (allRows u).get i=atRow u (Fin.cast List.length_ofFn i) :=
    List.get_ofFn _ _
  refine ⟨number,?_,?_,?_⟩
  · intro u i
    rw [entry]
    exact congrArg CellInput.directory (R.joined_cell_at N cell siteID edgeID portID state owners slot ports owner bottom q raw
      reports S p team base table owned X u (Fin.cast List.length_ofFn i))
  · intro u i
    rw [entry]
    exact (R.privateBankEquiv_bits N cell siteID edgeID portID state owners slot ports owner bottom q raw reports S p team
      base table owned X raw (number ⟨u,i⟩)).trans (R.assignedAt_privateBits N cell siteID edgeID portID state owners slot
        ports owner bottom q raw u (Fin.cast List.length_ofFn i)).symm
  · intro u i
    rw [entry]
    exact congrArg CellInput.external (R.joined_cell_at N cell siteID edgeID portID state owners slot ports owner bottom q raw
      reports S p team base table owned X u (Fin.cast List.length_ofFn i))

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReceivedCoreSound

/-! # Soundness on every physically assigned row before the private call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited CellMacro.Generator
open RoutingISA.Evaluator DiagonalTallyCellReports
open scoped Classical

variable {D C ns ne np n d blocks b h K s T dim digits word input : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle)
    (v : PinnedRaw (s:=s) N cell state owners slot)
    {id : TableEntry n b h K s → ℕ} {gen : Fragment IO} (A : UncheckedCandidate id gen input word T dim digits)
    (R : ReceivedRows A.layout C)
    (same : A.assigned = R.assigned N cell siteID edgeID portID state owners slot ports owner bottom v.1.val v.2)
    (stored : ∀ x, owner (siteID x)=(cell x).val)
    (schema : ∀ x, (state x).program.Schema) (locality : ∀ x, (state x).birth.Local)
    (relative : ∀ x, (state x).program.RelativeBoxes) (sign : ∀ x, (state x).program.SignFree)

include same stored schema locality relative sign in
/-- A nonzero product on arbitrary proposed report/tally fields forces every
original signed directory to have passed. Only the actual received-cell order
is required, and the hypothesis holds before the local reports have been
screened. Both endpoint padding tests come from the stored routed assignment. -/
theorem ReceivedRows.guarded_of_privateWeight (r : NativeReports A.assigned) (claim : Fin (T*dim*digits) → Bool)
    (weight : (A.joined r claim (A.candidate r claim).1).privateWeight (A.candidate r claim).2 ≠ 0) :
    GuardedCores N cell siteID edgeID portID state owners slot ports owner (R.countReports N cell state) v.1.val v.2 := by
  have rows : OriginalRows N cell siteID edgeID portID state owners slot ports owner (R.countReports N cell state)
      v.1.val v.2 A.assigned := by
    rw [same]
    exact OriginalRows.ofReceived R N cell siteID edgeID portID state owners slot ports owner bottom v.1.val v.2 sign
  exact OriginalRows.guarded_of_nonzero N cell siteID edgeID portID state owners slot ports owner
    (R.countReports N cell state) v.1.val v.2 A.assigned rows stored (fun x => (state x).size) schema
    (fun x => (state x).retention.locality (locality x)) relative
    (A.joined r claim (A.candidate r claim).1) (A.candidate r claim).2 r (A.image r claim)
    ((routedPins_iff N cell edgeID state owners slot v.1.val v.2).mp v.1.property) weight

section

variable {N} {teamsPred : ℕ} (B : CoreDirectory N n d blocks b h K teamsPred)
    (pin : Ports bits) (reportedOwner : Fin B.siteRows → ℕ) (originalBundles : Fin B.cells → List Bundle)
    (physical : ∀ x, reportedOwner (B.siteID x) = (B.cell x).val)
    (legal : ∀ x, (B.programs x).birth.Local ∧ (B.programs x).program.Schema ∧
      (B.programs x).program.RelativeBoxes ∧ (B.programs x).program.SignFree)

include physical in
/-- The normalized source guard and the received guard have identical
acceptance on every proposed private bank, before checking its report. -/
theorem CoreDirectory.guard_iff_received (v : B.Route s × B.Bank) (reports : Fin B.cells → List (List ℕ)) :
    B.Guard pin v ↔ GuardedCores N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot
      pin reportedOwner reports v.1.val v.2 :=
  guardedCores_congr_occupied N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot pin
    B.owner reportedOwner (fun x => (B.owner_site x).trans (physical x).symm)
    (fun _ => []) reports v.1.val v.2

include physical legal in
/-- A native nonzero product on the physically received rows forces the
fixed source guard, even if an empty published owner row was malformed or
the visiting team's count-field addresses depended on its chosen schedule. -/
theorem CoreDirectory.receivedSound (v : B.Route s × B.Bank)
    (A : UncheckedCandidate id gen input word (teamsPred+1) dim digits)
    (R : ReceivedRows A.layout B.cells)
    (same : A.assigned = R.assigned N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot
      pin reportedOwner originalBundles v.1.val v.2)
    (r : NativeReports A.assigned) (claim : Fin ((teamsPred+1)*dim*digits) → Bool)
    (weight : (A.joined r claim (A.candidate r claim).1).privateWeight (A.candidate r claim).2 ≠ 0) : B.Guard pin v := by
  have actual := R.guarded_of_privateWeight N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot pin
    reportedOwner originalBundles v A same physical (fun x => (legal x).2.1) (fun x => (legal x).1)
    (fun x => (legal x).2.2.1) (fun x => (legal x).2.2.2) r claim weight
  exact (B.guard_iff_received pin reportedOwner physical v (R.countReports N B.cell B.programs)).mpr actual

end

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedLocatedFrozenSemantics

/-! # Semantics and native output words of the table at its physical addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork TerminalCells GridHosts
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.LiveWords CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator GeometryAdvice GeometryFrameEncoding GeometryAdviceRate
open RoutingISA.Transmission TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {n r d T copies head Q : ℕ} (plan : SeedPlan S n r d T copies head Q)
    {R time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (cube : FixedCube K) {extra E degree qa aa bb jj : ℕ} {scale : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scale (E+1) degree qa aa bb jj) (initial : StartupArena) (l size A : ℕ)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "J" => (fan S)^T*tiles
local notation "live" => (R+1)*tiles
local notation "short" => 60*logWidth r n
local notation "w" => b.physical.word n
local notation "cells" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
local notation3 (prettyPrint := false) "sh" => boundaryShape S (d+1) T
local notation3 (prettyPrint := false) "cables" => (sh).edges+4*(R+1)*tiles
local notation "desc" => seedDescriptionWidth n r axes d (head*logWidth r n)
  (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (G.program.length+time) link tiles
  (GridHosts.inputBlockWidth r n axes d) J desc
local notation "profileCap" => profileReserve r n
local notation "ceiling" => geometryGateCeiling (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) r n
local notation "hooks" => Fintype.card (e.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local notation3 (prettyPrint := false) "num" => fun z : e.Entry => cube.scalarNumber e (.inl z)
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "epochFmt" => ProgramSchemas.epoch S (d+1) short fmt T
local notation3 (prettyPrint := false) "prep" => (epochFmt).schema.append (Sewn.schema (2*(sh).edges+6*(R+1)*tiles) short)
local notation3 (prettyPrint := false) "lastTape" => FinalTies.tieSchema cables live w

variable (count : (fan S)^T*copies=R+1)
    (hg : 0 < GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
    (shortLink : GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ≤ link)
    (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (inputs : SignedPacketInputBounds S (d+1) T (CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T))
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n) (b.physical.word n) (logWidth r n) E A
      (Fintype.card (e.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (Boundary.seedFormat G order position copies)
      {freeDirectory R r (G.program.length+time) link (GridHosts.tileCount (Fintype.card (Cube D)) d)
        (GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d) ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d)
        (seedDescriptionWidth n r (Fintype.card (Cube D)) d (head*logWidth r n)
        (BottomGridBank.bodyBudget (seedBoxCapacity n r (Fintype.card (Cube D)) d
          (Fintype.card (Direction (Fintype.card (Cube D))))))) with
        sites := GridHosts.tileCount (Fintype.card (Cube D)) d, entries := (fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d}
      rfl (fun z : e.Entry => cube.scalarNumber e (.inl z)))

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < «m») (paid : plan.TapeWithin S wr hm)
    (qpos : 1≤Q) (hpos : 1≤logWidth r n) (wordEq : b.physical.word n=(logWidth r n)^(E+2))
    (window : NativeGeometryWindow (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) n r (b.physical.word n) (R+1)
      (GridHosts.tileCount (Fintype.card (Cube D)) d) ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d)
      (routingRows (boundaryShape S (d+1) T) (CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T))
        ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d) ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)))
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c k factor : ℕ) (batch : r=stretch b.ρ n)
    (install : SignedReaderInstallAt (aux:=φ ∘ cube.table) (q:=q) cube b (cube.signedSiteProgram e) adv c k factor
      (4*(E+2)) (8*(11920000+1500000+16008100*A+37)) n)

local notation3 (prettyPrint := false) "located₁" => plan.locatedFrozenTable G order position W cube b initial l size A
  wr hm paid count qpos hpos wordEq hg shortLink sitePos inputs window φ q adv c k factor batch install
local notation3 (prettyPrint := false) "packet₁" late => locatedFrozenEmission G order position W cube b initial l size A
  count hg shortLink sitePos inputs late
local notation3 (prettyPrint := false) "width₁" => fun i => Fintype.card (Machine.Guess S (d+1) (fun _ _ => short) i)
local notation3 (prettyPrint := false) "slots₁" => fun i => Fintype.equivFin (Machine.Guess S (d+1) (fun _ _ => short) i)
local notation3 (prettyPrint := false) "input₁" => fun _ : Unit => false
local notation3 (prettyPrint := false) "base₁" => plan.frozenStart G order position Unit
local notation3 (prettyPrint := false) "header₁" => WorkWords.grouped (CoverScale.sites (Cube D) (d+1))
  (copies*GridHosts.inputBlockWidth r n axes d)
local notation3 (prettyPrint := false) "key₁" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "steps₁" => plan.compiled.tapeSteps fmt header₁ key₁ wr hm
local notation3 (prettyPrint := false) "hist₁" => compile steps₁ T le_rfl (repeatLeaf (fan S) base₁ T)
local notation3 (prettyPrint := false) "order₁" => broadcastOrder (fan S) width₁ slots₁ T
local notation3 (prettyPrint := false) "fit₁" => plan.profile_order_fits width₁ slots₁

/-- The public startup, directory pointers, physical task and gate lowering
are those of the original signed emitter before any live pin is supplied. -/
theorem locatedFrozenTable_source :
    (located₁).outputs=(packet₁ G).outputs ∧ (located₁).directories=(packet₁ G).directories ∧
      (packet₁ G).destination=Allocation.dest (initial.next+7*(dir).candidates) profileCap ceiling (located₁).outputs w ∧
      (packet₁ G).task=b.frozenSignedTask cube n l size head initial (dir) profileCap ceiling (located₁).outputs w
        (located₁).directories ∧
      (located₁).raw=geometryTable hist₁ order₁ fit₁ (packet₁ G).emitter input₁ := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

variable (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables F)
local notation3 (prettyPrint := false) "seed₁" => plan.frozenLeaf G order position W tag sites edges ports table input₁
local notation3 (prettyPrint := false) "geo₁" => (plan.execute G order position Unit).choose
local notation3 (prettyPrint := false) "code₁" => plan.compiled.machine.nativeCode seed₁ geo₁ input₁ rfl width₁ slots₁ fit₁

set_option maxHeartbeats 5000000 in
/-- Characterize all raw inputs of the actual installed table by the unique
original history, including every unused bit and each rejected profile. -/
theorem locatedFrozenTable_valid (raw : Fin (profileReserve r n) → Bool) :
    GeometryOutput.validBit ((located₁).raw.reserve ceiling) (Sum.elim raw Fin.elim0)=true ↔
      ∃! h : (packHistory seed₁ plan.compiled.machine.epoch T).Index,(code₁ h).val=raw := by
  exact plan.frozenProfile_valid G order position W tag sites edges ports table input₁ wr hm width₁ slots₁ fit₁
    (packet₁ G).emitter ceiling raw

set_option maxHeartbeats 6000000 in
/-- Read every actual output of the located table on an original history.
The same equality holds after installing the late literal into the template. -/
theorem locatedFrozenTable_words {latePins lateInner : ℕ} {Late : Type} (late : Wiring R r time latePins link lateInner n Late)
    (same : late.program=G.program) (h : (packHistory seed₁ plan.compiled.machine.epoch T).Index) :
    nativeTableWords ((located₁).raw.reserve ceiling) (code₁ h).val=fun i =>
      ParseBatchSort.value (fun j => (packet₁ late).emitter.eval (Sum.elim (Sum.elim input₁ (code₁ h).val)
        (output steps₁ T le_rfl (repeatLeaf (fan S) base₁ T) input₁ (plan.compiled.machine.packBits seed₁ T le_rfl h))) (i,j)) := by
  rw [locatedFrozenEmission_program G order position W cube b initial l size A count hg shortLink sitePos inputs late same]
  exact plan.frozenProfile_words G order position W tag sites edges ports table input₁ wr hm width₁ slots₁ fit₁
    (packet₁ G).emitter ceiling h

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
