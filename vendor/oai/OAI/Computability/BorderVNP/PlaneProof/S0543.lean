module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0536B
public import OAI.Computability.BorderVNP.PlaneProof.S0536
public import OAI.Computability.BorderVNP.PlaneProof.S0483
public import OAI.Computability.BorderVNP.PlaneProof.S0476
public import OAI.Computability.BorderVNP.PlaneProof.S0501B
public import OAI.Computability.BorderVNP.PlaneProof.S0493

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPreparedBankTransport

/-! # Choosing all issued cell bank widths before any private core is guessed -/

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
    (old new : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

local notation3 (prettyPrint := false) "ss(" a ")" => R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q a

/-- The proposal stays at the same actual owner and row when the private
core bits change. The received directory fixes its shape before dispatch. -/
def reportsAtCore (rr : NativeReports (ss(old))) : NativeReports (ss(new)) := fun u =>
  ⟨(rr u).val,(rr u).property.trans (congrArg eraseReportBits
    ((R.assigned_report N cell siteID edgeID portID state owners slot ports owner bottom q old u).trans
      (R.assigned_report N cell siteID edgeID portID state owners slot ports owner bottom q new u).symm))⟩

/-- Reindex the actual report returns by the original private inputs before
or after restoring the native report order. Both operations leave the
report byte stream of every issuing team exactly as received. -/
theorem reportsAtCore_physical (physical : ∀ u,List (ReportCell (layout u)))
    (same : ∀ u, eraseReportBits (physical u)=eraseReportBits (R.cells u))
    (r : (u : Fin T) → ReportAssignments (physical u)) :
    R.reportsAtCore N cell siteID edgeID portID state owners slot ports owner bottom q old new
      (R.physicalReportEquiv N cell siteID edgeID portID state owners slot ports owner bottom q old physical same r) =
      R.physicalReportEquiv N cell siteID edgeID portID state owners slot ports owner bottom q new physical same r := by
  funext u
  exact Subtype.ext rfl

variable (rr : NativeReports (R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q old))
    {dim box lanes selectors symbols w order : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    (S : Fin T → PositiveTeam id SparseExterior.driver order w) (p : ∀ u,(S u).Prefix)
    (team : Fin C → Fin T) (base : Fin T → ℕ)
    (table : ∀ u,OwnerTable (S u).pub ((S u).postMemory (p u)) ⟨u.val,base u,C⟩ (PositiveTeam.ownerWord team))
    (owned : ∀ u (i : Fin (R.cells u).length), team (R.order ⟨u,i⟩)=u)
    (X : NativeCallInputs R N cell siteID edgeID portID state owners slot ports owner bottom q old rr S p)

local notation3 (prettyPrint := false) "rr₁" =>
  R.reportsAtCore N cell siteID edgeID portID state owners slot ports owner bottom q old new rr

/-- The same receiving RAM and typed calls work at every choice of the core.
Only the separately issued private input vector will supply those digits. -/
def NativeCallInputs.atCore :
    NativeCallInputs R N cell siteID edgeID portID state owners slot ports owner bottom q new rr₁ S p where
  typed := X.typed
  published := X.published
  restored u i := X.restored u i

local notation3 (prettyPrint := false) "banks₀" =>
  R.privateBankEquiv N cell siteID edgeID portID state owners slot ports owner bottom q old rr S p team base table owned X

/-- The private-bank permutation and every finite coordinate cast can be
fixed at one preliminary vector, then used on the actual guessed vector,
with all report digits and the native state read from that same prefix. -/
noncomputable def reportImageAtCore :
    (PositiveTeam.joinOwnedRows S p team base table).ReportImage ((banks₀).symm new) (ss(new)) rr₁ :=
  R.reportImageOfNativeInputs N cell siteID edgeID portID state owners slot ports owner bottom q new rr₁ S p team base table
    owned (NativeCallInputs.atCore R N cell siteID edgeID portID state owners slot ports owner bottom q old new rr S p X)


include owned in
/-- Build the observed report image at an arbitrary candidate from the true
native calls at the all-zero private vector. The report proposal on both
sides is the physical pre-call proposal, and the public width proof can be
chosen before this private vector. -/
noncomputable def physicalReportImage (physical : ∀ u,List (ReportCell (layout u)))
    (same : ∀ u,eraseReportBits (physical u)=eraseReportBits (R.cells u))
    (r : (u : Fin T) → ReportAssignments (physical u))
    (hw : ∀ c : Fin C,(((S (team c)).generated (p (team c))).cell c.val).privateWires=externalBase N cell c (placedSize N state))
    (receipts : NativeCallInputs R N cell siteID edgeID portID state owners slot ports owner bottom q (fun _ _ => false)
      (R.physicalReportEquiv N cell siteID edgeID portID state owners slot ports owner bottom q (fun _ _ => false) physical same r) S p) :
    let dispatch := PositiveTeam.joinOwnedRows S p team base table
    dispatch.ReportImage ((dispatch.bankEquiv (Equiv.refl _)
      (fun c => externalBase N cell c (placedSize N state)) hw).symm new) (ss(new))
      (R.physicalReportEquiv N cell siteID edgeID portID state owners slot ports owner bottom q new physical same r) := by
  intro dispatch
  have observed := R.reportImageAtCore N cell siteID edgeID portID state owners slot ports owner bottom q (fun _ _ => false) new
    (R.physicalReportEquiv N cell siteID edgeID portID state owners slot ports owner bottom q (fun _ _ => false) physical same r)
    S p team base table owned receipts
  rw [reportsAtCore_physical] at observed
  exact observed

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPreparedColumnFiber

/-! # The live column on the original exterior and the decoded guarded paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueIndex TeamContraction ProcessorSlots TeamContraction.JointHeader
open RoutingISA RoutingISA.Evaluator CellMacro.Generator BorderVNP.Cube
open scoped Classical BigOperators

variable {F : Type} [Field F] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity F D m}
    {aux : ι → F} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField G aux q k s ord} {chart : AdvisedBranch C} [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pin exp : ℕ} (reader : ChosenReader chart (R+1) r mult tally w pin)

local notation "pdim" => pairedTableParameters (k+1) s
local notation "Idx" => Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin pdim) (chart.pinRadius (R+1) r)

variable {axes box lanes sel sym n dim width : ℕ} {id : TableEntry axes box lanes sel sym → ℕ} {gen : Fragment IO}
    {X Hist : Type} [Fintype X] [Fintype Hist] {Route : Hist → Type} {Bank : Hist → Type}
    {Report : (i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (J : ∀ x (p : (u : Fin (R+1)) → (S x u).Prefix),
      JoinedCells (fun u => (S x u).pub) (fun u => (S x u).postMemory) (fun u => (S x u).generated) p)
    (prep : JointBeforeCells S ≃ PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*dim*width) → Bool) Route Report)
    (banks : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*dim*width) → Bool) Route Report, (J (prep.symm f).1 (prep.symm f).2).Private ≃ Bank f.2.1)
    (rows : ∀ i z v, PreparedCellRows S J prep banks i z v)

variable {reserve groups cap : ℕ}
    (header : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (z : Hist) → Route z × Bank z → PositiveFields reserve axes groups cap (R+1) dim width)
    (guard : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (z : Hist) → Route z × Bank z → Prop)
    (sound : ∀ i z v rr c, let A := (rows i z v).candidate
      (A.joined rr c (A.candidate rr c).1).privateWeight (A.candidate rr c).2 ≠ 0 → guard i z v)
    (complete : ∀ i z v, guard i z v → ((rows i z v).candidate).Completion (header i z v))
    {Term : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Hist → Type}
    [∀ i z, Fintype (Term i z)]
    (decode : ∀ i z, {v : Route z × Bank z // guard i z v} ≃ Term i z)
    (assigned : ∀ i, (Σ z, Term i z) → Tally (Fin (R+1)) (Fin (pairedTableParameters (k+1) s)) (G.Entry ⊕ ι) exp)

local notation3 (prettyPrint := false) "restored(" i "," z "," v "," hv ")" =>
  restoreGuarded S J prep banks rows header guard complete i z v hv

set_option maxHeartbeats 1200000 in
/-- Combine the actual supported execution, its physical report checks and
the original per-history path decoders. Readback is needed only on canonical
inverse paths. The result handles every complete execution, including every
zero-valued matrix entry, with the original team numbers and reader input. -/
noncomputable def NativeColumnFiber.ofPrepared (j : Idx)
    (teamAt : ∀ i z v (hv : guard i z v) u, let a := restored(i,z,v,hv)
      ((S a.1 u).finish (a.2.val.1 u) (a.2.property.2 u)).val.2.2 ((S a.1 u).pub 0).val = u.val)
    (imageAt : ∀ i z v (hv : guard i z v), let a := restored(i,z,v,hv)
      let term := assigned i ⟨z,decode i z ⟨v,hv⟩⟩
      ReaderImage reader (S a.1 0).pub ((S a.1 0).finish (a.2.val.1 0) (a.2.property.2 0)).val.2.2 i
        ((boxPinCodec pdim reader.rankFits reader.boxFits).encode j) term.exponents (fun l => ∑ u,term.counts u l)) :
    NativeColumnFiber reader S J (fun i => Σ z, Term i z) assigned j := by
  let accepted := acceptedGuardedEquiv S J prep banks rows header guard sound complete
  let term := Equiv.sigmaCongrRight fun i => Equiv.sigmaCongrRight (decode i)
  refine ⟨accepted.trans term,acceptedGuarded_privateWeight S J prep banks rows header guard sound complete,?_,?_⟩
  · intro a u
    let z := accepted a
    have back : accepted.symm z=a := accepted.symm_apply_apply a
    rw [←back]
    exact teamAt z.1 z.2.1 z.2.2.val z.2.2.property u
  · intro a
    let z := accepted a
    let t := assigned z.1 ⟨z.2.1,decode z.1 z.2.1 z.2.2⟩
    let goal (a' : AcceptedExterior S J) := ReaderImage reader (S a'.1 0).pub
      ((S a'.1 0).finish (a'.2.val.1 0) (a'.2.property.2 0)).val.2.2 z.1
      ((boxPinCodec pdim reader.rankFits reader.boxFits).encode j) t.exponents (fun l => ∑ u,t.counts u l)
    change goal a
    exact Eq.mp (congrArg goal (accepted.symm_apply_apply a)) (imageAt z.1 z.2.1 z.2.2.val z.2.2.property)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveOwnedReportSource

/-! # The sparse typed source of a received original bank and its actual report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine RoutingISA.SparseExterior DiagonalTallyCellReports
open scoped Classical

variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    (reports : NativeReports (R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw))

local notation3 "key" => (fun v => (cell v).val)
local notation3 "progs" => (fun v => (state v).program)
local notation3 "atRow" => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw
local notation3 "allRows" => R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw
local notation3 (prettyPrint := false) "num" => (fun (u : Fin T) (i : Fin (R.cells u).length) => R.order ⟨u,i⟩)
local notation3 (prettyPrint := false) "supply" => pathSupply N cell edgeID portID owners slot ports q
local notation3 (prettyPrint := false) "reportAt" => (fun (u : Fin T) (i : Fin (R.cells u).length) =>
  (reports u).val.get (Fin.cast (((assignedRows_length (reports u)).trans (List.length_ofFn (f := atRow u))).symm) i))

variable {dim box lanes selectors symbols w order : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    (S : Fin T → PositiveTeam id SparseExterior.driver order w) (p : ∀ u,(S u).Prefix)
variable {Orig : Fin T → Type} (placed : ∀ u, ℕ → CellPacket.Placed (Orig u))
    (extra : Fin T → ℕ → List CellSparse.Record) (field : Fin T → ℕ → SparseExterior.Field)
    (cursor : ∀ u, Fin (R.cells u).length → ReportCursor)
local notation3 (prettyPrint := false) "binding" => (fun (u : Fin T) (i : Fin (R.cells u).length) =>
  bindingRows (reportAt u i).bundles ((reportAt u i).localStart (cursor u i)))

/-- Construct the row image from the global sparse typed arguments of the
actual positive preparations. The terminal geometry proof reads the sorted
private packet. The sparse restoration reads its routed supply and its own
guessed tail. The physical supplement writer is evaluated here on every
arbitrary report using the original sites in their delivered order. -/
noncomputable def NativeCallInputs.ofOwnedTerminal
    (published : ∀ u (i : Fin (R.cells u).length), let c := (num u i).val
      ((S u).generated (p u)).cell c = logicalCell (placed u c) (extra u c) (field u c))
    (spliced : ∀ u i, extra u (num u i).val=binding u i)
    (decoded : ∀ u i, (field u (num u i).val).values=List.ofFn (supply (num u i))++(reportAt u i).bits)
    (terminal : ∀ u i, let c := num u i
      (field u c.val).values=List.ofFn (supply c)++(reportAt u i).bits →
        logicalCell (placed u c.val) (binding u i) (field u c.val)=
          FinalCell.withWiring (FinalCell.cellInput N key siteID edgeID portID owner progs c.val (layout u).gadgets
            (layout u).countWidth (List.ofFn (supply c)++(reportAt u i).bits)) (binding u i))
    {Source : Type*} (origins : Fin C → List Source) (bundle : Source → Bundle)
    (body : Source → List CellSparse.Factor) (bank : Source → ℕ → Bool)
    (inventory : ∀ c, bottom c=(origins c).map bundle)
    (stored : ∀ u (i : Fin (R.cells u).length), ((R.cells u).get i).bundles =
      (origins (num u i)).map (fun j => physicalBundle (bundle j).header (body j) (bundle j).factors (bank j)))
    (stride : ∀ c j, j∈origins c → (bundle j).header.stride=bottomStride (bundle j).header.orig (bundle j).header.cap)
    (sizes : ∀ u (i : Fin (R.cells u).length), ((R.cells u).get i).privateWires+((R.cells u).get i).supplied =
      FinalCell.countBase N key progs (num u i).val) :
    NativeCallInputs R N cell siteID edgeID portID state owners slot ports owner bottom q raw reports S p := by
  refine ⟨fun u => ((S u).generated (p u)).cell,fun _ => rfl,?_⟩
  intro u i
  rw [published u i]
  let c := num u i
  let s := atRow u i
  have original := R.assigned_report N cell siteID edgeID portID state owners slot ports owner bottom q raw u
  let r : ReportAssignments (R.cells u) := ⟨(reports u).val, by
    rw [← original]
    exact (reports u).property⟩
  have binding_eq := assigned_physical_supplements r i (cursor u i) (origins c) bundle body bank (stored u i) (stride c)
  change binding u i = supplements (((R.cells u).get i).privateWires+((R.cells u).get i).supplied+
    (layout u).gadgets*(layout u).countWidth) ((origins c).map bundle) at binding_eq
  rw [sizes u i,← inventory] at binding_eq
  have external := R.assignedAt_boundary N cell siteID edgeID portID state owners slot ports owner bottom q raw u i
  have init : s.initial=(FinalCell.cellInput N key siteID edgeID portID owner progs c.val (layout u).gadgets
      (layout u).countWidth (List.ofFn (supply c)++(reportAt u i).bits)).directory := by
    rw [R.assignedAt_directory]
    simp only [ReceivedRows.countReports,c,Equiv.symm_apply_apply,FinalCell.cellInput]
  have start : s.privateWires+s.boundary.length=FinalCell.countBase N key progs c.val := by
    change FinalCell.privateBits N key progs c.val+(List.ofFn _).length=_
    rw [List.length_ofFn]
    rfl
  have bundles : s.bundles=bottom c := rfl
  have finish := terminal u i (decoded u i)
  rw [spliced u i,finish]
  change CellInput.mk (appendRows _ (binding u i)) _ (List.ofFn (supply c)++(reportAt u i).bits) =
    CellInput.mk (appendRows s.initial (supplements (s.privateWires+s.boundary.length+
      (layout u).gadgets*(layout u).countWidth) s.bundles)) _ (s.boundary++(reportAt u i).bits)
  rw [init,start,binding_eq,bundles,external]
  rfl

/-- Specialize the occupied-row constructor when the serializer presents the
whole array of original argument functions. -/
noncomputable abbrev NativeCallInputs.ofTerminal
    (published : ∀ u, ((S u).generated (p u)).cell =
      fun c => logicalCell (placed u c) (extra u c) (field u c)) :=
  NativeCallInputs.ofOwnedTerminal R N cell siteID edgeID portID state owners slot ports owner bottom q raw reports
    S p placed extra field cursor (fun u i => congrFun (published u) (num u i).val)

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end
