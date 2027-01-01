module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0537B
public import OAI.Computability.BorderVNP.PlaneProof.S0484B
public import OAI.Computability.BorderVNP.PlaneProof.S0535B
public import OAI.Computability.BorderVNP.PlaneProof.S0459B
public import OAI.Computability.BorderVNP.PlaneProof.S0539B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedObservedFields

/-! # The physical header of the restored source tuple -/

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


set_option maxRecDepth 6000
set_option maxHeartbeats 1100000

/-- The unfiltered issued header includes its actual raw declaration and all
announced subtotals as well as the padded history. -/
noncomputable def issuedHeader (f : Issued) : Fields :=
  ⟨code f.2.1,((routed f.1 f.2.1 f.2.2.2.1).symm ⟨f.2.2.1,f.2.2.2.2⟩).1,f.2.2.2.1⟩

/-- The native inverse returns exactly the bits of its original header. -/
theorem routedBareTuple.observed (f : Issued) (e : Block (R+1)) :
    JointHeader.observed L (routedBareTuple routed f).1.val e=(issuedHeader routed f).bits := by
  rcases f with ⟨i,q,v,claim,reports⟩
  exact ((routed i q claim).symm ⟨v,reports⟩).2.1.property e

/-- All three header fields of the restored source are the words on the
actual exterior before validating any later private choice. -/
theorem PreparedHistoryDecoder.issued_observed_fields (z : Bare) (p : Fields)
    (seen : ∀ e, JointHeader.observed L z.1.val e=p.bits) :
    p=issuedHeader routed (decoder.issuedEquiv routed z) := by
  let f := decoder.issuedEquiv routed z
  have back : routedBareTuple routed f=z := (decoder.issuedEquiv routed).symm_apply_apply z
  have stored := congrArg (fun x : Bare => JointHeader.observed L x.1.val fixed) back
  exact PositiveFields.bits_injective ((seen fixed).symm.trans (stored.symm.trans (routedBareTuple.observed routed f fixed)))

/-- The original history recovered before the nominal route is the very
history indexing the source, even if the chosen reports are inconsistent. -/
theorem PreparedHistoryDecoder.issued_history_of_profile (z : Bare) (p : Fields) (h : Hist)
    (seen : ∀ e, observed L z.1.val e=p.bits) (encoded : code h=p.profile) :
    (decoder.issuedEquiv routed z).2.1=h := by
  have actual := decoder.issued_observed_fields routed z p seen
  exact code.injective ((congrArg PositiveFields.profile actual).symm.trans encoded.symm)

/-- Recover a source payload indexed by the observed header and its
pre-call geometry history. Its native tuple retains the original banks and
memories, also for a report proposal whose eventual return is empty. -/
noncomputable def PreparedHistoryDecoder.issuedAtProfile (Data : Hist → Fields → Bare → Sort*)
    (build : ∀ f : Issued, Data f.2.1 (issuedHeader routed f) (routedBareTuple routed f))
    (z : Bare) (p : Fields) (h : Hist) (seen : ∀ e, JointHeader.observed L z.1.val e=p.bits)
    (encoded : code h=p.profile) : Data h p z := by
  let E := decoder.issuedEquiv routed
  let witness (a : Bare) := Data (E a).2.1 (issuedHeader routed (E a)) a
  have give (f : Issued) : witness (routedBareTuple routed f) := by
    change Data (E (routedBareTuple routed f)).2.1 (issuedHeader routed (E (routedBareTuple routed f))) _
    rw [show E (routedBareTuple routed f)=f from E.apply_symm_apply f]
    exact build f
  have result : Data (E z).2.1 (issuedHeader routed (E z)) z := decoder.issuedNative routed witness give z
  have profile : (E z).2.1=h := decoder.issued_history_of_profile routed z p h seen encoded
  have fields : p=issuedHeader routed (E z) := decoder.issued_observed_fields routed z p seen
  rw [profile,←fields] at result
  exact result

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSameReportVisits

/-! # Actual signed report visits on the source's immutable directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalResidueRAM DiagonalTallyAllocation DiagonalTallyCellReports
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0435B (redecode)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0453 (from_cells tape_Received)

variable {l k : ReportLayout} {cs : List (ReportCell l)} {ds : List (ReportCell k)}
    (same : SameReportCells cs ds) {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {q : ReportCursor} {w description : ℕ} {pub : Arg → Word w} {m : Memory w}

include same

/-- Resetting or guessing different counts and uses on an otherwise
identical directory leaves the genuine allocation valid. -/
theorem SameReportCells.source_allocation (alloc : ReportAllocation pre post banks l cs q) :
    ReportAllocation pre post banks k ds q := by
  obtain ⟨layout,clear⟩ := same
  subst k
  change eraseReportBits cs=eraseReportBits ds at clear
  let z : ReportAssignments cs := ⟨ds,clear.symm⟩
  let tape := (reportAssignmentEquiv cs).symm z
  have equal : cellsOfTape cs tape=ds := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply z)
  rw [←equal]
  exact alloc.tape _ _

/-- Every tape maps to identical chronological scanner inputs on the same
physical control RAM. The prepared source is valid before a report is chosen. -/
theorem SameReportCells.source_seed (seed : PreparedReportInput pub m cs q description) :
    PreparedReportInput pub m ds q description := by
  obtain ⟨layout,clear⟩ := same
  subst k
  change eraseReportBits cs=eraseReportBits ds at clear
  let z : ReportAssignments cs := ⟨ds,clear.symm⟩
  have length : ds.length=cs.length := z.length
  refine ⟨seed.framePointer,seed.first,by simpa only [length] using seed.seeded,seed.frameRoom,seed.controlRoom,
    by simpa only [length] using seed.headerRoom,seed.rawRoom,?_⟩
  intro a
  have equal : tapeCells a 0 cs=tapeCells a 0 ds :=
    (redecode a (fun _ => false) cs 0 0).symm.trans
      ((congrArg (tapeCells a 0) clear).trans (redecode a (fun _ => false) ds 0 0))
  exact equal ▸ seed.inputs a

/-- The sampled tail changes neither the immutable headers nor the occupied
site's delivered operand words and bounds. This also holds on failed proposals. -/
theorem SameReportCells.source_received (m₀ : ℕ → ℕ)
    (held : ∀ c∈cs, c.Received w description m₀) (source : ReportAssignments ds) :
    ∀ c∈source.val, c.Received w description m₀ := by
  obtain ⟨layout,clear⟩ := same
  subst k
  change eraseReportBits cs=eraseReportBits ds at clear
  let z : ReportAssignments cs := ⟨source.val,source.property.trans clear.symm⟩
  let tape := (reportAssignmentEquiv cs).symm z
  have eqn : cellsOfTape cs tape=source.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply z)
  intro c h
  rw [←eqn] at h
  obtain ⟨d,hd,offset,rfl⟩ := from_cells _ cs 0 h
  exact tape_Received (held d hd) _ offset

variable (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (src : ReportAssignments ds)

/-- The inverse report assignment on the physical rows returns exactly the
same trace and memory as running the source row assignment on that control
state. The bit equality is obtained from the program's choice stream. -/
theorem SameReportCells.source_return :
    assignedReportReturnEquiv seed mac s (same.equiv.symm src) =
      assignedReportReturnEquiv (same.source_seed seed) mac s src := by
  apply (reportReturnEquiv (same.source_seed seed) mac s).symm.injective
  apply List.ofFn_injective
  rw [←reportReturnEquiv_recover,←reportReturnEquiv_recover]
  have bits := same.equiv_bits (same.equiv.symm src)
  rw [Equiv.apply_symm_apply] at bits
  exact ((assignedReportReturnEquiv_spec seed mac s (same.equiv.symm src)).1.2.1.trans bits.symm).trans
    (assignedReportReturnEquiv_spec (same.source_seed seed) mac s src).1.2.1.symm

/-- On this actual report return the ledger's source tape is the exact
private report tape read by the machine, including unused or false bits. -/
theorem SameReportCells.returned_source_tape {z : Returns prepareCellReports pub mac s m}
    (ret : z=assignedReportReturnEquiv seed mac s (same.equiv.symm src)) :
    (reportReturnEquiv (same.source_seed seed) mac s).symm z=(reportAssignmentEquiv ds).symm src := by
  rw [ret,same.source_return seed mac s src]
  exact Equiv.symm_apply_apply _ _

/-- The ledger's cell list on that real native visit is exactly the source
proposal. This identifies the addresses, count bits, selections and order
together. -/
theorem SameReportCells.returned_source_rows {z : Returns prepareCellReports pub mac s m}
    (ret : z=assignedReportReturnEquiv seed mac s (same.equiv.symm src)) :
    cellsOfTape ds ((reportReturnEquiv (same.source_seed seed) mac s).symm z)=src.val := by
  rw [same.returned_source_tape seed mac s src ret]
  exact congrArg Subtype.val ((reportAssignmentEquiv ds).apply_symm_apply src)

/-- The binding records, supplemental counters and physical tail bits read
from the report output have the source candidate's exact contents. -/
theorem SameReportCells.returned_source_bindings (alloc : ReportAllocation pre post banks l cs q)
    {z : Returns prepareCellReports pub mac s m} (ret : z=assignedReportReturnEquiv seed mac s (same.equiv.symm src))
    (i : Fin src.val.length) :
    let previous := (src.val.take i.val).foldl (fun a c => c.after a) q
    src.val[i.val].BindingReadback previous (readings z.val.2.2) := by
  rw [ret,same.source_return seed mac s src]
  exact assignedReportReturn_bindingReadback (same.source_allocation alloc) (same.source_seed seed) mac s src i

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalReportReaders

/-! # The native count and use readers that identify a physical path subtotal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open Crossing Diagonal.CellEntries DiagonalTallyCellReports DiagonalTallyMaterialize
open scoped Classical

variable {D C n d blocks b h K s T B : ℕ} {P : Type} {bits : P → ℕ}
    {N : Network D P bits} {cell : N.Site → Fin C} {l : ReportLayout}
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry (Fin l.parameters) (Fin l.gadgets))) (x : Ports bits)
    (words : PowerWords (Fin T) (Fin l.parameters) (Fin l.gadgets) B N tags)
    (label : Fin C → Label (n+1) d) (team : Fin d → Fin T) (a : Path N cell n d blocks b h K s)
    (t : Fin T) (o : Orders tags words label team a t) (reports : Fin C → ReportCell l)
local notation3 (prettyPrint := false) "cs" => teamReports tags words label team a t o reports

/-- The actual passing sparse call of each cell supplies its complete checked
scalar rows in the native numbering and its observed report addresses. -/
structure ReportCellReaders (reports : Fin C → ReportCell l) where
  /-- The ordered count reader at each physically assigned cell. -/
  cells : ∀ c, CellRead {v : N.Site // cell v=c} l.gadgets
  siteID : ∀ c (v : {v : N.Site // cell v=c}) g, (((cells c).observed v).filterMap Prod.snd).count g.val =
    (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g
  fields : ∀ c,(cells c).directory.reportedCounts=countFields ((reports c).privateWires+(reports c).supplied)
    l.gadgets l.countWidth
  digits : ∀ c g j,(reports c).counts g j=(cells c).bank
    ((reports c).privateWires+(reports c).supplied+g.val*l.countWidth+j.val)

/-- All operands read from a real signed report table: physical selected-bit
addresses, per-cell scalar counts, and the chronological ownership bijection. -/
structure ReportReaders where
  /-- Pointers of the native unary occurrence at its owning report cursor. -/
  use : PowerSlot (Fin T) (Fin l.parameters) B → UseRead
  /-- The ordered count reader at each physically assigned cell. -/
  cells : ∀ c, CellRead {v : N.Site // cell v=c} l.gadgets
  /-- Native report occurrences in bijection with this team's original numbered powers. -/
  source : UseOccurrence cs ≃ {i // routedPowerOwner tags words label team a i=t}
  useBit : ∀ i, (use i).bit=words.localUse (pathEdges slot a) (fun _ p => x p.val) i.1 i.2.1 i.2.2
  align : ∀ row, let i := (source row).val
    occurrencePair cs row=(i.2.1.val,if (use i).bit then 2^i.2.2.val else 0)
  siteID : ∀ c (v : {v : N.Site // cell v=c}) g,(((cells c).observed v).filterMap Prod.snd).count g.val =
    (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g
  fields : ∀ c,(cells c).directory.reportedCounts=countFields ((reports c).privateWires+(reports c).supplied)
    l.gadgets l.countWidth
  digits : ∀ c g j,(reports c).counts g j=(cells c).bank
    ((reports c).privateWires+(reports c).supplied+g.val*l.countWidth+j.val)

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end
