module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0529
public import OAI.Computability.BorderVNP.PlaneProof.S0456
public import OAI.Computability.BorderVNP.PlaneProof.S0364
public import OAI.Computability.BorderVNP.PlaneProof.S0470B
public import OAI.Computability.BorderVNP.PlaneProof.S0462B
public import OAI.Computability.BorderVNP.PlaneProof.S0531B
public import OAI.Computability.BorderVNP.PlaneProof.S0510B
public import OAI.Computability.BorderVNP.PlaneProof.S0520B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalReceivedLedgerOrder

/-! # The signed operand order on the actual compact native report table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open DiagonalTallyCellReports

variable {T C : ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (owner : Fin C → Fin T) (stored : ∀ j, owner (R.order j) = j.1)

/-- Restrict the joint physical cell enumeration to the records visited by
one processor, in their actual memory order. -/
noncomputable def compactOrder (t : Fin T) :
    Fin (R.cells t).length ≃ {c : Fin C // owner c=t} := Equiv.ofBijective
  (fun i => ⟨R.order ⟨t,i⟩,stored ⟨t,i⟩⟩) (by
    constructor
    · intro i j eqn
      exact heq_iff_eq.mp ((Sigma.mk.inj_iff.mp (R.order.injective (congrArg Subtype.val eqn))).2)
    · rintro ⟨c,owned⟩
      obtain ⟨⟨v,i⟩,sameCell⟩ := R.order.surjective c
      have same : v=t := (stored ⟨v,i⟩).symm.trans ((congrArg owner sameCell).trans owned)
      subst v
      exact ⟨i,Subtype.ext sameCell⟩)

open Crossing Diagonal.CellEntries NativeLedger FiniteEvaluator BorderVNP.Cube.Tally
open scoped Classical

variable {D n d blocks b h K s B H U : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    {cell : N.Site → Fin C}
    (tags : N.Tables (Entry (Fin H) (Fin U))) (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
    (label : Fin C → Label (n+1) d) (team : Fin d → Fin T) (path : Path N cell n d blocks b h K s)
    (owners : ∀ j, pathCellOwner label team path (R.order j)=j.1)

/-- An order on the sources of a signed team. Cell ordinals come from
its real compact report table and cube ordinals from the signed vertex
scanner on this path. Unary slots have their complete finite enumeration. -/
noncomputable def ledgerOrder (t : Fin T) : Orders tags words label team path t where
  nUse := Fintype.card {i // routedPowerOwner tags words label team path i=t}
  uses := (Fintype.equivFin _).symm
  nCell := (R.cells t).length
  cells := R.compactOrder (pathCellOwner label team path) owners t
  nVertex := (CubeVisits.teamList (chosen b s path.2.2.2.1) blocks (Fin.val ∘ team) t.val).length
  vertices := nativeVertexOrder label team path t

variable {l : ReportLayout} (rc : ReceivedRows (fun _ : Fin T => l) C)

/-- Obtain the descriptor of a global cell at its actual publishing processor and
compact ordinal, including cells that have no private rows. -/
def nativeReport (c : Fin C) : ReportCell l :=
  let j := rc.order.symm c
  (rc.cells j.1).get j.2

variable (numTags : N.Tables (Entry (Fin l.parameters) (Fin l.gadgets)))
    (numWords : PowerWords (Fin T) (Fin l.parameters) (Fin l.gadgets) B N numTags)
    (hosts : ∀ j, pathCellOwner label team path (rc.order j) = j.1)

/-- The report cells passed to the signed subtotal routine are exactly the
list returned by this processor. The physical vertex ordering operation preserves
this equality. -/
theorem teamReports_native (t : Fin T) :
    let o := rc.ledgerOrder numTags numWords label team path hosts t
    teamReports numTags numWords label team path t (Orders.withNativeVertices numTags numWords label team path t o)
      rc.nativeReport = rc.cells t := by
  intro o
  change (List.ofFn fun j => rc.nativeReport (rc.order ⟨t,j⟩))=_
  let get (j : (t : Fin T) × Fin (rc.cells t).length) := (rc.cells j.1).get j.2
  exact (congrArg List.ofFn (funext fun i => congrArg get (rc.order.symm_apply_apply ⟨t,i⟩))).trans
    (List.ofFn_get (rc.cells t))

/-- The row for a global cell after the native count and use choices were
written onto its owner's actual compact report bank. -/
def reportedWithTape (stream : Fin T → ℕ → Bool) (start : Fin T → ℕ) (c : Fin C) : ReportCell l :=
  let j := rc.order.symm c
  let updated := tapeCells (stream j.1) (start j.1) (rc.cells j.1)
  updated.get (Fin.cast (tapeCells_length ..).symm j.2)

/-- A single source array works on every reported word of every team, at the
same report cursor and in the same native cell order as the signed suffix. -/
theorem teamReports_withTape (stream : Fin T → ℕ → Bool) (start : Fin T → ℕ) (t : Fin T) :
    let o := rc.ledgerOrder numTags numWords label team path hosts t
    teamReports numTags numWords label team path t (Orders.withNativeVertices numTags numWords label team path t o)
      (rc.reportedWithTape stream start) = tapeCells (stream t) (start t) (rc.cells t) := by
  intro o
  change (List.ofFn fun j => rc.reportedWithTape stream start (rc.order ⟨t,j⟩))=_
  let rows := fun t => tapeCells (stream t) (start t) (rc.cells t)
  let get (j : (t : Fin T) × Fin (rc.cells t).length) := (rows j.1).get (Fin.cast (tapeCells_length ..).symm j.2)
  refine (congrArg List.ofFn (funext fun i => congrArg get (rc.order.symm_apply_apply ⟨t,i⟩))).trans ?_
  apply List.ext_getElem
  · exact List.length_ofFn.trans (tapeCells_length ..).symm
  · intro i h h'
    simp only [List.getElem_ofFn]
    rfl

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveGuardedReports

/-! # Passing native reports of every genuinely guarded original routed core -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Filter Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open Site.Programs CellSparse DiagonalTallyCellReports TeamScales
open scoped Classical

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

/-- Source and size hypotheses for the actual retained, owner-numbered
directories and the genuine bottom bundles in each frozen received row. -/
structure ReceivedBounds {T C D ns : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ}
    {layout : Fin T → ReportLayout} (R : ReceivedRows layout C) (N : Network D P bits)
    (cell : N.Site → Fin C) (siteID : N.Site ↪ Fin ns) (owner : Fin ns → ℕ) (state : Site.Programs N)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J)
    (M E Z high table rows digitBound : ℕ) : Prop where
  ownerID : ∀ v,owner (siteID v)=(cell v).val
  incoming : ∀ v,(state v).program.incoming=Packing.Inherited.incoming N v
  schema : ∀ v,(state v).program.Schema
  locality : ∀ v,(state v).program.Local
  relative : ∀ v,(state v).program.RelativeBoxes
  unsigned : ∀ v,(state v).program.SignFree
  publicLoad : ∀ c : Fin C,Shortening.localRecords N false (fun v => (state v).program.staticNodes)
    (fun v => (state v).program.expandedLoad) (fun v => (cell v).val=c.val) ≤ M
  expandedLoad : ∀ c : Fin C,Shortening.localRecords N true (fun v => (state v).program.staticNodes)
    (fun v => (state v).program.expandedLoad) (fun v => (cell v).val=c.val) ≤ M
  gadgetCount : ∀ u,(layout u).gadgets ≤ M+1
  countWidth : ∀ u,(layout u).countWidth ≤ M+1
  widthBound : ∀ u,(layout u).countWidth ≤ digitBound
  digitFit : ∀ u,M < 2^(layout u).countWidth
  space : ∀ u,3*M+(layout u).gadgets*(layout u).countWidth ≤ E
  scalars : ∀ v,(state v).program.ScalarBound Z
  rowSize : ∀ v,(state v).program.RowBound rows
  tableSize : ∀ v,(state v).program.TableBound table
  split : ∀ v,(state v).program.SplitFields (4*(M+E+1)^3) high
  ids : ∀ u i v, v ∈ FinalCell.sites siteID owner (R.order ⟨u,i⟩).val →
    ∀ fs∈(state v).program.boxes,∀ f∈fs,f.IDRange (layout u).gadgets
  retained : RetainedBirths N (fun v => (cell v).val) (fun v => (state v).program) siteID host bundle
  unique : ∀ c,(origins c).Nodup
  belongs : ∀ c j,j ∈ origins c → (cell (host j)).val=c.val
  copies : ∀ c j,j ∈ origins c → 0<(bundle j).header.copies ∧ 0<(bundle j).header.stride
  uses : ∀ u i,(((R.cells u).get i).bundles.map ReportBundle.useCount).sum =
    (((origins (R.order ⟨u,i⟩)).map bundle).map Bundle.useBits).sum

/-- After the true native core guards pass, every real cell in its owner's
native report batch is passing. The private time bound applies to all
proposed report spellings and the radius and word-width schedule is uniform
over the core, the padding, and the choice of route. -/
theorem eventually_guarded_reports (table rows B j coeff k : ℕ) (enough : 9≤rows) :
    ∃ ω : ℝ,0<ω ∧ ∀ᶠ order : ℕ in atTop, ∀ r M E w Z high : ℕ,
      1≤r → (r:ℝ)≤2^((order:ℝ)^ω) → M≤TeamScales.width order (1/5) → E≤TeamScales.width order (1/4) →
      0<w → w≤order → high.size+1≤B*(logWidth r order+1)^j → 3*M+Z≤4*(M+E+1)^3 →
      ∀ {T C D ns ne np n d blocks b h K s : ℕ} {P J Team : Type} [Fintype P] [Fintype J]
        {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
        (N : Network D P bits) (cell : N.Site → Fin C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
        (portID : P ↪ Fin np) (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
        (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits) (owner : Fin ns → ℕ)
        (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J),
      ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table rows (coeff*(logWidth r order+1)^k) →
      ∀ (q : Routed (b:=b) (s:=s) owners) (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool),
      GuardedCores N cell siteID edgeID portID state owners slot ports owner (R.countReports N cell state) q raw →
      ∀ u A, A ∈ R.assigned N cell siteID edgeID portID state owners slot ports owner (fun c => (origins c).map bundle)
        q raw u → A.Passing w order := by
  obtain ⟨ω,pos,event⟩ := FinalCell.eventually_retained_passing table rows B j coeff k enough
  refine ⟨ω,pos,?_⟩
  filter_upwards [event] with order valid
  intro r M E w Z high hr hω hM hE hw hwn bound size T C D ns ne np n d blocks b h K s P J Team instP instJ
    bits layout R N cell siteID edgeID portID state owners slot ports owner host bundle origins good q raw guard u A inList
  let bottom := fun c => (origins c).map bundle
  let key := fun v => (cell v).val
  let progs := fun v => (state v).program
  let row := R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw
  change A ∈ List.ofFn (row u) at inList
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp inList
  let c := R.order ⟨u,i⟩
  let widths := FinalReports.bank_sizes N cell progs c
  let g := privateWires N cell (placedSize N state) c (raw c) ∘ Fin.cast widths.1
  let a := privateStaging N cell (placedSize N state) c (raw c) ∘ Fin.cast widths.2.1
  let x := pathSupply N cell edgeID portID owners slot ports q c ∘ Fin.cast widths.2.2
  have sg := sortedDirectory_signFree N key siteID edgeID portID owner progs c.val
    (countFields (FinalCell.countBase N key progs c.val) (layout u).gadgets (layout u).countWidth) good.unsigned
  have observed := R.assignedAt_observed N cell siteID edgeID portID state owners slot ports owner bottom q raw u i (guard.2 c)
  have pre : CellAddresses.bank N key c.val (fun v => (progs v).size) g a x = (row u i).pre := by
    change List.ofFn g ++ (List.ofFn a ++ List.ofFn x)=List.ofFn (Fin.append g a)++List.ofFn x
    rw [List.ofFn_fin_append,List.append_assoc]
  exact valid r M E w Z high hr hω hM hE hw hwn bound size N key siteID edgeID portID owner progs c.val
    ((R.cells u).get i) host bundle (origins c) good.ownerID good.incoming good.schema good.locality good.relative
    (good.publicLoad c) (good.expandedLoad c) (good.gadgetCount u) (good.countWidth u) (good.widthBound u)
    (good.digitFit u) (good.space u) (fun v _ => good.scalars v) (fun v _ => good.rowSize v) good.tableSize good.split
    (good.ids u i) good.retained (good.unique c) (good.belongs c) (good.copies c) (good.uses u i)
    g a x (row u i).observations sg (pre.symm ▸ observed)

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReceivedCellScalarRead

/-! # The returned scalar ledger at the selected native team and cell ordinal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries CellSparse
open DiagonalTallyCellReports
open scoped Classical

variable {D ns ne np C T : ℕ} {P J Param Gadget Team : Type} [Fintype P]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (shape : ∀ j,(state (host j)).birth.work=mult j*(slabs j).stride)
    {n d blocks b h K s : ℕ} (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (owner : Fin ns → ℕ) (ho : ∀ v, owner (siteID v)=(cell v).val)
    (birthLocal : ∀ v, (state v).birth.Local) (schema : ∀ v, (state v).program.Schema)
    (relative : ∀ v, (state v).program.RelativeBoxes)
    (bottom : Fin C → List Bundle) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (u : Fin T) (i : Fin (R.cells u).length)
    (param : Param ≃ Fin (layout u).parameters) (scalar : Gadget ≃ Fin (layout u).gadgets)
    (ok : ∀ z,TagModels N edgeID portID state (tags z) (scalar.toEmbedding.trans Fin.valEmbedding)
      (carryPred host (birthPredicate slabs mult z)))
local notation3 (prettyPrint := false) "src" => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw u i
local notation3 (prettyPrint := false) "atCell" => R.order ⟨u,i⟩
local notation3 (prettyPrint := false) "z₀" => extractBottom N cell siteID (placedSize N state) owners slabs mult
  (fun _ j => retainedLocation N state host slabs mult shape j) q raw
local notation3 (prettyPrint := false) "path" => rawPath N cell edgeID state owners q raw

include ho birthLocal schema relative ok in
/-- The private source prefix and count directory are those of the visited cell
in the actual report table. Canonical counted reports thus yield a scalar readout
for its decoded full path, with the same native report offsets. -/
theorem ReceivedRows.returned_scalar_operands {w order : ℕ} (pass : (src).Passing w order)
    (report : ReportCell (layout u)) (canonical : report.bits=(src).spelling) (refs : Fin (layout u).gadgets → ℕ)
    (size : report.privateWires+report.supplied=(src).privateWires+(src).boundary.length) :
    ∃ read : NativeLedger.CellRead {v : N.Site // cell v=atCell} (layout u).gadgets,
      read.directory=(src).initial ∧ read.bank=lookup ((src).pre++report.bits) ∧
      read.directory.reportedCounts=countFields (report.privateWires+report.supplied) (layout u).gadgets (layout u).countWidth ∧
      (∀ g k, report.counts g k=read.bank (report.privateWires+report.supplied+g.val*(layout u).countWidth+k.val)) ∧
      ∀ v g, ((read.observed v).filterMap Prod.snd).count g.val =
        (counters (numberTables param scalar (tags z₀) v.val (pathEdges slot path v.val) (fun a => ports a.val))).2 g := by
  have orig := R.assignedAt_directory N cell siteID edgeID portID state owners slot ports owner bottom q raw u i
  apply returned_scalar_read N cell siteID edgeID portID state host slabs mult shape owners slot ports tags q atCell raw
    owner ho birthLocal schema relative (layout u) src pass report canonical refs param scalar ok _ _ size
  · rw [orig]
    rfl
  · exact R.assignedAt_pre N cell siteID edgeID portID state owners slot ports owner bottom q raw u i

local notation3 (prettyPrint := false) "original" => (R.cells u).get i

/-- An individual returned private call on its actual assigned tape certifies
its own canonical spelling. This includes all zero count words and read bits. -/
theorem ReceivedRows.scalar_return_spelling {w order : ℕ} (pass : (src).Passing w order)
    (tape : ℕ → Bool) (start : ℕ) (ret : List Bool × Bool)
    (returns : (src).Returns w order ((original).withTape tape start) ret) :
    ((original).withTape tape start).bits=(src).spelling := by
  obtain ⟨_,classify⟩ := (src).native w order pass
  exact ((classify tape start ret).mp returns).1

include ho birthLocal schema relative ok in
/-- Read every scalar and all of its actual relative digit pointers on a genuine
return of the original runtime checker. The accepted tape supplies the report words. -/
theorem ReceivedRows.scalar_operands_of_return {w order : ℕ} (pass : (src).Passing w order)
    (tape : ℕ → Bool) (start : ℕ) (ret : List Bool × Bool)
    (returns : (src).Returns w order ((original).withTape tape start) ret)
    (refs : Fin (layout u).gadgets → ℕ)
    (extent : (original).privateWires+(original).supplied=(src).privateWires+(src).boundary.length) :
    let report := (original).withTape tape start
    ∃ read : NativeLedger.CellRead {v : N.Site // cell v=atCell} (layout u).gadgets,
      read.directory=(src).initial ∧ read.bank=lookup ((src).pre++report.bits) ∧
      read.directory.reportedCounts=countFields (report.privateWires+report.supplied) (layout u).gadgets (layout u).countWidth ∧
      (∀ g k, report.counts g k=read.bank (report.privateWires+report.supplied+g.val*(layout u).countWidth+k.val)) ∧
      ∀ v g, ((read.observed v).filterMap Prod.snd).count g.val=
        (counters (numberTables param scalar (tags z₀) v.val (pathEdges slot path v.val) (fun a => ports a.val))).2 g := by
  intro report
  exact R.returned_scalar_operands N cell siteID edgeID portID state host slabs mult shape owners slot ports tags owner
    ho birthLocal schema relative bottom q raw u i param scalar ok pass report
    (R.scalar_return_spelling N cell siteID edgeID portID state owners slot ports owner bottom q raw u i
      pass tape start ret returns) refs extent

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorReportedFragmentInput

/-! # The actual fragment directory on a finite report matrix return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator RoutingISA.Evaluator ScheduleClock BorderVNP.Cube Packing Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs GeometryAdvice

variable {W w s n d k D : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (pub : Arg → Word W) (reported : Memory W) (a : Layout)
    (N : Network D P bits) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cube.cables) (portID : P ↪ Fin n)
    (F : Fields s a.cube.cables n a.cube.cells d k w σ) {x : σ → Bool}
    (dir : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (raw profile gates words width tail : ℕ)

local notation "head" => readings pub 0
local notation "rows" => (dir.directory pp lp)
local notation "firstFree" => (raw+7*dir.candidates)
local notation "origin" => (Allocation.dest firstFree profile gates words width)
local notation "tables" => (bases origin a.cube.cables a.cube.cells dir.entries)
local notation "ctl" => (controlsBase origin a.cube.cables a.cube.cells dir.entries (dir.teams*dir.sites))

set_option maxHeartbeats 500000 in
/-- The fragment input on a real report exit, using the original physical
geometry, the private placement, and the retained directory of the native
writer. In particular all thirty-seven controls still read their emitted
values, and the fragment width field addresses the genuine cable table. -/
theorem ReportWords.fragment_input {signed : Bool} {geom placed : Memory W} {written input : ℕ → ℕ} {teams gap : ℕ}
    {original : Fin dir.entries → N.Site} {live : Fin (dir.teams*dir.sites) → P}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fits : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (stride : ∀ c, suppliedSize N cell c ≤ a.cube.cellStride)
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings geom))
    (place : (privateLayout head origin a.cube.cables a.cube.cells dir.entries dir.description gap).Image
      (readings geom) dir.entries (readings placed))
    {readerIn readerGuess readerGates : ℕ} (high : a.endAddress W readerIn readerGuess readerGates < 2^W)
    (cube : a.cube.header.header=Allocation.stop firstFree profile gates words width W)
    (complete : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells dir.entries (dir.teams*dir.sites)+
      ((a.cube.cells+(dir.entries+a.cube.cells))+(37+tail))) ≤ words)
    (base : head+112 ≤ raw) (rawAt : readings placed (head+8)=raw)
    (capacity : (rows).length+a.cube.header.d.choose 2 ≤ a.cube.maxRows)
    (controlWords : ∀ i : Fin 37, written (ctl+i.val)=a.controls i.val)
    (axis : Fin (a.cube.n+1)) :
    let initial := readings (Directory.ISA.publish placed head raw rows)
    Header head origin a.cube.cables a.cube.cells dir.entries initial →
    initial (head+92)=ctl → initial (head+72)=a.cube.hostDirectory →
    LabelIndex.Endpoints (LabelIndex.layout head initial) initial →
    NativeEntry a.cube head ctl axis teams input initial written →
    ReportWords a head initial written (readings reported) signed →
    ∃ fr : FragmentDirectoryInput pub reported,
      fr.bucket=a.fragments.bucket (fr.layout.stream (readings reported)).length ∧
      a.fragments.cells=fr.layout.cells ∧ fr.layout.host.count=a.cube.cables ∧ fr.layout.count≤a.cube.maxRows ∧
      fr.control=ctl ∧ (∀ i : Fin 37, readings reported (ctl+i.val)=a.controls i.val) ∧
      FragmentRows.SparseGeometry a fr.layout (tables).ends ctl := by
  intro initial header control bank endpoints entry retained
  have rawBound := dir.directory_length_le pp lp
  have start : firstFree ≤ origin := by dsimp only [Allocation.dest,Allocation.temp]; omega
  have before : ctl+37 ≤ a.cube.header.header :=
    cube ▸ FragmentRows.controls_before_header (fresh:=firstFree) (u:=profile) (k:=gates) (b:=width) (w:=W) complete
  have offsets : origin+5*a.cube.cables+a.cube.cells ≤ ctl ∧
      (tables).ends+2*a.cube.cables+a.cube.cells ≤ ctl := by
    dsimp only [controlsBase,bases]
    omega
  obtain ⟨startLimit,_,_,lastQuad⟩ := FragmentRows.arena_order a
  have limit := (FragmentRows.fragment_limit_le a W readerIn readerGuess readerGates).trans_lt high
  have countFits : (rows).length < 2^W := by omega
  have countAt : initial (head+9)=(rows).length := by
    change (Directory.ISA.publish placed head raw rows (head+9)).val=_
    rw [Directory.ISA.publish,Function.update_self]
    exact Nat.mod_eq_of_lt countFits
  have originalAt : initial (head+8)=raw :=
    (congrArg Fin.val (CableTriples.published_outside placed head raw rows (head+8) (by omega) (.inl (by omega)))).trans rawAt
  have saved (j : ℕ) (hj : j<112) (n13 : j≠13) (n46 : j≠46) (n90 : j≠90) (n35 : j≠35) :=
    retained.frame_word j hj n13 n46 n90 (fun _ => n35)
  have header' : Header head origin a.cube.cables a.cube.cells dir.entries (readings reported) :=
    ⟨(saved 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans header.cables,
     (saved 7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans header.edges,
     (saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans header.cells,
     (saved 64 (by decide) (by decide) (by decide) (by decide) (by decide)).trans header.privatePairs,
     (saved 65 (by decide) (by decide) (by decide) (by decide) (by decide)).trans header.livePairs,
     (saved 87 (by decide) (by decide) (by decide) (by decide) (by decide)).trans header.ends⟩
  have ctrl := (saved 92 (by decide) (by decide) (by decide) (by decide) (by decide)).trans control
  have host := (saved 72 (by decide) (by decide) (by decide) (by decide) (by decide)).trans bank
  have rawPtr := (saved 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans originalAt
  have rowCount := (saved 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans countAt
  have wordsKept (i : Fin 37) : readings reported (ctl+i.val)=a.controls i.val := by
    have hi := i.isLt
    exact (retained.geometry _ (by omega) (by omega)).trans
      ((entry.low _ (by omega)).symm.trans (controlWords i))
  have geomKept (z : ℕ) (lo : origin ≤ z) (hi : z<origin+5*a.cube.cables+a.cube.cells) :
      readings reported z=readings geom z :=
    (retained.geometry z (by omega) (by omega)).trans
      (published_geometry pp lp place base start z lo (by dsimp only [bases]; omega))
  have ep := retained.endpoints endpoints header.cables header.edges originalAt countAt
    (by omega) (by omega) base (by omega)
  obtain ⟨scheduled,_,assigned⟩ := entry.image
  let fr := FragmentDirectoryInput.ofPublication pub reported a N cell aux siteID edgeID portID F rep codes fits stride
    dir pp lp raw profile gates words width tail high cube complete header' ctrl wordsKept base rawPtr rowCount
    (by omega) host image geomKept axis assigned retained.banks ep
  have e : fr.layout.host.count=a.cube.cables := header'.edges
  have n : fr.layout.count≤a.cube.maxRows := rowCount.trans_le (by omega)
  have sup : fr.layout.supplied=(tables).ends+2*a.cube.cables := by
    change readings reported (head+87)+2*readings reported (head+7)=_
    rw [header'.ends,header'.edges]
  exact ⟨fr,rfl,header'.cells.symm,e,n,rfl,wordsKept,ctrl,before,host,sup,sup ▸ offsets.2⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end
