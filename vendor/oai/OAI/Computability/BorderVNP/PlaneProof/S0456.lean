module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0439B
public import OAI.Computability.BorderVNP.PlaneProof.S0444
public import OAI.Computability.BorderVNP.PlaneProof.S0364
public import OAI.Computability.BorderVNP.PlaneProof.S0445B
public import OAI.Computability.BorderVNP.PlaneProof.S0448B
public import OAI.Computability.BorderVNP.PlaneProof.S0354
public import OAI.Computability.BorderVNP.PlaneProof.S0442B
public import OAI.Computability.BorderVNP.PlaneProof.S0270
public import OAI.Computability.BorderVNP.PlaneProof.S0410
public import Mathlib.Data.List.NodupEquivFin

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeTallyClock

/-! # Charged time of returning signed tally paths for arbitrary common guesses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA
open DiagonalTallyMaterialize (Operand)
variable {w : ℕ}

/-- A real return forces the local subtotal check, even when the other teams' claims
are arbitrary. Its trace therefore has the measured runtime of the matching local row. -/
theorem allocated_return_cost (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : AllocationInput a pub m os xs p) {es t mt} (run : Runs pub mac allocateAndEvaluate s m es t mt) :
    traceCost es ≤ allocateTallies.slots+a.work w os := by
  obtain ⟨bs,u,mu,first,ha,image,dir,out,ptr⟩ := allocateTallies_runs a pub mac s m p h.seed h.fit h.frameFit
  have source := a.source_after_allocation pub m mu os xs p h.fit image dir out ptr h.operands h.operandsDisjoint
    h.broadcastDisjoint h.count h.coords h.sums h.raw h.number h.lengths
  obtain ⟨v,mv,pre,tail,rfl,alloc,exec⟩ := Runs.seq_iff.mp run
  obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic (by decide) alloc
  have matched := evaluateTallies_sound a pub mac u mu os xs p source exec
  obtain ⟨gs,z,mz,go,hg,_,_⟩ := evaluateTallies_runs a pub mac u mu os xs p source matched
  obtain ⟨eq,_,_⟩ := go.unique_of_deterministic (by decide) exec
  exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add ha (eq ▸ hg))

/-- The runtime record-pointer adjustment and both subsequent tally stages meet their actual
work bound on every admitted common prefix. -/
theorem aligned_return_cost (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : AlignedAllocationInput a pub m os xs p) {es t mt} (run : Runs pub mac alignedAllocateAndEvaluate s m es t mt) :
    traceCost es ≤ alignTallies.slots+allocateTallies.slots+a.work w os := by
  have room : (pub 0).val+35 < 2^w := (Nat.add_lt_add_left (by decide : 35<101) _).trans h.frameFit
  obtain ⟨bs,u,mu,first,ha,image,_⟩ := alignTallies_runs pub mac s m _ _ h.seed.2.1 h.seed.2.2.1 room
    (Nat.le_add_left _ _)
  change readings mu = Function.update (readings m) ((pub 0).val+34) (a.fresh+2*a.count-2*a.count) at image
  rw [Nat.add_sub_cancel] at image
  obtain ⟨v,mv,pre,tail,rfl,align,exec⟩ := Runs.seq_iff.mp run
  obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic (by decide) align
  have next := allocated_return_cost a pub mac u mu os xs p (h.after_align image) exec
  rw [show traceCost (bs++tail) = traceCost bs+traceCost tail from VPVNP.RAMBuckets.cost_append ..]
  omega

end DiagonalTallyRAM

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM DiagonalTallyRAM
open DiagonalTallyMaterialize (Operand)
variable {w : ℕ}

/-- The complete actual post-cell stage first resolves packet IDs, then appends the cube
operands, then runs the true aligned allocator and verifier. -/
theorem signedFinish_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt} :
    Runs pub mac (finishExpansion signedOccurrences) s m es t mt ↔
      Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs
        (.seq DiagonalTallyCubeSuffix.appendCubeOperands alignedAllocateAndEvaluate)) s m es t mt := by
  constructor
  · intro run
    obtain ⟨v,mv,pre,tail,rfl,occ,done⟩ := Runs.seq_iff.mp run
    obtain ⟨u,mu,bs,other,rfl,ids,next⟩ := Runs.seq_iff.mp occ
    obtain ⟨z,mz,gs,rest,rfl,app,prepare⟩ := Runs.seq_iff.mp next
    have final := alignedAllocateAndEvaluate_iff_finish.mpr (prepare.seq done)
    simpa only [List.append_assoc] using ids.seq (app.seq final)
  · intro run
    obtain ⟨u,mu,bs,other,rfl,ids,next⟩ := Runs.seq_iff.mp run
    obtain ⟨z,mz,gs,rest,rfl,app,go⟩ := Runs.seq_iff.mp next
    obtain ⟨v,mv,pre,tail,rfl,prepare,done⟩ := Runs.seq_iff.mp (alignedAllocateAndEvaluate_iff_finish.mp go)
    simpa only [finishExpansion,signedOccurrences,Code.block,List.append_assoc] using
      (ids.seq (app.seq prepare)).seq done

/-- Charge every real tally return from the measured ID and cube-operand prefixes and the
actual sparse arena, without assuming a correct common claim from the other teams. -/
theorem signedFinish_cost {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt}
    {ids args : List (TeamRAM.Event w)} {u mu v mv}
    (ident : Runs pub mac DiagonalTallyPacketEmit.producePacketIDs s m ids u mu)
    (append : Runs pub mac DiagonalTallyCubeSuffix.appendCubeOperands u mu args v mv)
    (a : Arena) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (ready : AlignedAllocationInput a pub mv os xs p) (run : Runs pub mac (finishExpansion signedOccurrences) s m es t mt) :
    traceCost es ≤ traceCost ids+traceCost args+alignTallies.slots+allocateTallies.slots+a.work w os := by
  obtain ⟨s₁,m₁,ps,rest,rfl,r₁,tail⟩ := Runs.seq_iff.mp (signedFinish_iff.mp run)
  obtain ⟨rfl,rfl,rfl⟩ := ident.unique_of_deterministic (by decide) r₁
  obtain ⟨s₂,m₂,qs,endTrace,rfl,r₂,go⟩ := Runs.seq_iff.mp tail
  obtain ⟨rfl,rfl,rfl⟩ := append.unique_of_deterministic (by decide) r₂
  have cost := aligned_return_cost a pub mac v mv os xs p ready go
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at cost ⊢
  omega

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalSignedVisitOrder

/-! # Actual owned-cube triple ranks for the signed path tally -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open Crossing Diagonal Diagonal.CellEntries RoutingISA FiniteEvaluator
open BorderVNP.Cube.Tally VPVNP.BurstRAM
open scoped Classical

variable {n d blocks b h K s D B T H U : ℕ} {P : Type*} {bits : P → ℕ}
    {Cell : Type} [DecidableEq Cell] {N : Network D P bits} {cell : N.Site → Cell}
    (tags : N.Tables (Entry (Fin H) (Fin U))) (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
    (label : Cell → Label (n+1) d) (team : Fin d → Fin T)
    (a : Path N cell n d blocks b h K s) (t : Fin T)

/-- The genuine vertex ordering of the team's native directed symbol-pair scan. The
grouping coordinate is chosen from this very path's packet selectors. -/
noncomputable def nativeVertexOrder :
    Fin (CubeVisits.teamList (chosen b s a.2.2.2.1) blocks (Fin.val ∘ team) t.val).length ≃
      {v // pathOwner label team a (.inr v)=t} :=
  (CubeVisits.teamEquiv (chosen b s a.2.2.2.1) blocks (Fin.val ∘ team) t.val).trans
    (Equiv.subtypeEquivRight fun _ => Fin.val_inj)

/-- Keep the proven cell and use orders and number the owned vertices by their
physical rank in the true generated three-word column. -/
noncomputable def Orders.withNativeVertices (o : Orders tags words label team a t) :
    Orders tags words label team a t :=
  { o with
    nVertex := (CubeVisits.teamList (chosen b s a.2.2.2.1) blocks (Fin.val ∘ team) t.val).length
    vertices := nativeVertexOrder label team a t }

/-- The packet selectors, incident words and edge assignments passed to the native
lookup are those of the same physical path. The singleton reservation is filled
from its actual singleton word at each legal lane. -/
noncomputable def pathBanks (base singles : ℕ) : Padding.Banks.Data n d blocks b h K s :=
  ⟨chosen b s a.2.2.2.1,base,singles,a.2.2.2.1,a.2.2.1,a.2.2.2.2,
    Scatter.SingleRowData.extendSlots a.2.1⟩

variable {d' : TeamRowPrepare.Layout} {NN : Network D P bits} {host : NN.Site → Cell}

omit [DecidableEq Cell] in
/-- Reading the actual triple at its finite native rank returns the table position
of that packet and vertex in the mathematical signed expansion. -/
theorem nativeVisit_id (base singles : ℕ) (owner : Fin d'.d → Fin T)
    (path : Path NN host n d'.d blocks b h K s) (labels : Cell → Label (n+1) d'.d)
    (thisTeam : Fin T) (same : d'.teamID=thisTeam.val) (id : TableEntry n b h K s → Fin U)
    (i : Fin (CubeVisits.teamList (chosen b s path.2.2.2.1) blocks (Fin.val ∘ owner) thisTeam.val).length) :
    id ((CubeTriple.visits (l:=d') (pathBanks path base singles) (Fin.val ∘ owner)
      (Fin.cast (by rw [same]; rfl) i)).entry D) =
      pathPacketID (fun _ => id) path ((nativeVertexOrder labels owner path thisTeam) i).val := by
  let line := fun v => CubeVisits.teamList (chosen b s path.2.2.2.1) blocks (Fin.val ∘ owner) v
  have get {A : Type} {xs ys : List A} (hxy : xs=ys) (j : Fin xs.length) :
      ys.get (Fin.cast (congrArg List.length hxy) j)=xs.get j := by subst ys; rfl
  have agree := get (congrArg line same.symm) i
  let atEntry := fun pv : Packet n d'.d blocks × Vertex (n+1) =>
    id (packetEntry D b s (path.2.2.2.1 pv.1) pv.2 (path.2.2.1 pv.1) (path.2.2.2.2 pv.1))
  exact congrArg atEntry agree

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReturnedReportBundles

/-! # Exact chronological source bundles of a returned physical cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Packing.BottomReports CellSparse
open scoped Classical

/-- Each source's restored selected-wire reads, in its original occurrence and
copy order, are exactly the bits prescribed by its private input prefix. -/
theorem physicalBundle_choiceList (b : Bundle) (body : List Factor) (pre : List Bool) :
    List.ofFn (physicalBundle b.header body b.factors (lookup pre)).uses = List.ofFn (b.useChoice pre) := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,physicalBundle,positions_length,Bundle.useBits]
    exact (List.length_ofFn (f := b.useChoice pre)).symm
  · intro i h₁ h₂
    simp only [List.getElem_ofFn]
    rfl

private theorem tapeBundles_choices {I : Type} (bs : I → Bundle) (body : I → List Factor)
    (old : I → ℕ → Bool) (pre : List Bool) (tape : ℕ → Bool) (rows : List I) (p : ℕ)
    (correct : (tapeBundles tape p (rows.map fun j => physicalBundle (bs j).header (body j) (bs j).factors
        (old j))).flatMap (fun b => List.ofFn b.uses) = useTape pre (rows.map bs)) :
    tapeBundles tape p (rows.map fun j => physicalBundle (bs j).header (body j) (bs j).factors (old j)) =
      rows.map fun j => physicalBundle (bs j).header (body j) (bs j).factors (lookup pre) := by
  induction rows generalizing p with
  | nil => rfl
  | cons j tail ih =>
    let make := physicalBundle (bs j).header (body j) (bs j).factors
    let first := (make (old j)).withTape tape p
    have parts := List.append_inj
      (show List.ofFn first.uses ++ _ = List.ofFn ((bs j).useChoice pre) ++ _ from correct)
      (by
        simp only [first,make,ReportBundle.withTape,List.length_ofFn,physicalBundle,positions_length,Bundle.useBits]
        exact (List.length_ofFn (f := (bs j).useChoice pre)).symm)
    have bits := List.ofFn_injective (parts.1.trans (physicalBundle_choiceList (bs j) (body j) pre).symm)
    have head : first=make (lookup pre) := congrArg
      (ReportBundle.mk (bs j).header (body j) (positions (bs j).header.orig (bs j).factors)) bits
    exact congrArg₂ List.cons head (ih _ parts.2)

/-- An actual passing native return makes every source bundle of this cell
equal to its physical bundle on the retained private bits: immutable header,
one-copy body, marked positions, and every guessed use bit. -/
theorem AssignedCell.returned_bundles {l : ReportLayout} (s : AssignedCell l) {w n : ℕ} (pass : s.Passing w n)
    {I : Type} (rows : List I) (bs : I → Bundle) (body : I → List Factor) (old : I → ℕ → Bool)
    (inventory : s.bundles = rows.map bs)
    (stored : s.report.bundles=rows.map fun j => physicalBundle (bs j).header (body j) (bs j).factors (old j))
    (tape : ℕ → Bool) (p : ℕ) (ret : List Bool × Bool)
    (returns : s.Returns w n (s.report.withTape tape p) ret) :
    (s.report.withTape tape p).bundles =
      rows.map (fun j => physicalBundle (bs j).header (body j) (bs j).factors (lookup s.pre)) := by
  obtain ⟨_,classify⟩ := s.native w n pass
  let row := s.report.withTape tape p
  have spell := ((classify tape p ret).mp returns).1
  have split := List.append_inj (show countPart row.counts ++ row.bundles.flatMap (fun b => List.ofFn b.uses) =
      countPart (observationCounts s.observations l.gadgets l.countWidth) ++ useTape s.pre s.bundles from spell)
    (by simp only [countPart_length])
  have chosen := split.2
  rw [inventory] at chosen
  change tapeBundles tape (p+l.gadgets*l.countWidth) s.report.bundles=_
  rw [stored]
  apply tapeBundles_choices bs body old s.pre tape rows _
  simpa only [row,ReportCell.withTape,stored] using chosen

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCheckedSeedReportRows

/-! # Read one original seed's report directly from the passing cell directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.AssignedCell

open Packing.BottomReports CellSparse
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0435B (append_checked)

/-- The uniquely spelled canonical report on a passing local core really
passes its augmented directory. This uses the cell's saved guard and ordered
bottom bundles before the global tally check or the lead reader runs. -/
theorem Passing.canonical_augmented {l : ReportLayout} {s : AssignedCell l} {w order : ℕ}
    (h : s.Passing w order) (out : ReportCell l)
    (uses : (out.bundles.map ReportBundle.useCount).sum=(s.bundles.map Bundle.useBits).sum)
    (correct : out.bits=s.spelling) :
    (appendRows s.initial (supplements (s.pre.length+l.gadgets*l.countWidth) s.bundles)).guardedObservations
      (lookup (s.pre++out.bits)) = some s.observations := by
  have length : s.pre.length=s.privateWires+s.boundary.length := by simp [pre]
  let extra := supplements (s.pre.length+l.gadgets*l.countWidth) s.bundles
  let D := appendRows s.initial extra
  let raw := lookup (s.pre++out.bits)
  have weight := checked_report_weight out s.initial s.pre s.bundles s.observations h.unsigned (length ▸ h.layout)
    (h.seen _) h.core uses h.range h.fit
  have good : D.weight raw=1 := weight.trans (ite_eq_left correct)
  have unsigned : D.SignFree := h.unsigned
  rw [unsigned.weight_guarded] at good
  split at good
  · rename_i accepted
    obtain ⟨os,seen,_⟩ := accepted
    have old := ((append_checked extra (supplements_wiring _ _) raw os).mp seen).1
    have identified := Option.some.inj (old.symm.trans (h.seen _))
    exact seen.trans (congrArg some identified)
  · contradiction

end DiagonalTallyCellReports.AssignedCell

namespace Packing.DeckGrid.WiredWitness

open CellSparse BottomReports Inherited DiagonalTallyCellReports
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0435B (append_checked)

/-- In a successful physical cell the copy's row tests belong to the actual
supplement at the cursor after the preceding report bundles. The report bits
are read directly after that cell's full private prefix and supply. -/
def SeedBirthReceipt.ofDirectory {copies base : ℕ} {layout : Slab} {birth : Site} {factors : List Factor}
    (report : ReportBundle) {l : ReportLayout} (out : ReportCell l) (before after : List ReportBundle)
    (parts : out.bundles=before++report::after) (pre : List Bool) (extent : pre.length=out.privateWires+out.supplied)
    (D : Directory) (previous rest : List Bundle) (source : Bundle)
    (header : source.header.boxBase=base ∧ source.header.orig=layout.orig ∧ source.header.cap=layout.capReport ∧
      source.header.copies=copies) (body : source.factors=factors)
    (prefixCount : (previous.map Bundle.useBits).sum=(before.map ReportBundle.useCount).sum)
    {obs : List (Bool × Option ℕ)}
    (accepted : (appendRows D (supplements (pre.length+l.gadgets*l.countWidth) (previous++source::rest))).guardedObservations
      (lookup (pre++out.bits))=some obs)
    (guess : Fin copies → Fin layout.guessed → Bool) (original : ℕ → Bool)
    (window : ∀ (i : Fin copies) (j : Fin layout.stride), lookup (pre++out.bits) (base+i.val*layout.stride+j.val)=
      original (i.val*layout.stride+j.val))
    (guesses : ∀ (i : Fin copies) (j : Fin layout.guessed), original (i.val*layout.stride+j.val)=guess i j)
    (seen : (birth.observe original).isSome=true) :
    SeedBirthReceipt copies base layout birth factors report (lookup (pre++out.bits)) guess l original := by
  refine ⟨D.boxes,out,before,after,parts,?_,window,guesses,seen,?_⟩
  · intro k hk
    rw [← extent]
    simp [lookup,List.head?_drop,hk]
  · have passed := ((append_checked _ (supplements_wiring _ _) _ _).mp accepted).2
    intro row hrow
    apply passed row
    rw [supplements_append,List.mem_append]
    right
    apply List.mem_append_left
    simpa only [nextCursor,extent,prefixCount,header.1,header.2.1,header.2.2.1,header.2.2.2,body] using hrow

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalReturnedCellRead

/-! # Scalar operands on the actual returned private count tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open Crossing CellSparse Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0435B (countPart_injective)
open scoped Classical

/-- The public site list, in increasing physical row order and with empty slots removed. -/
noncomputable def cellSiteOrder {V : Type} {C ns : ℕ} (cell : V → Fin C) (id : V ↪ Fin ns)
    (owner : Fin ns → ℕ) (ho : ∀ v, owner (id v)=(cell v).val) (c : Fin C) :
    Fin (FinalCell.sites id owner c.val).length ≃ {v // cell v=c} :=
  ((FinalCell.sites_nodup id owner c.val).getEquiv _).trans (Equiv.subtypeEquivRight fun v => by
    constructor
    · intro hv
      exact Fin.ext ((ho v).symm.trans (FinalCell.site_owner id owner hv))
    · intro hv
      exact FinalCell.mem_sites_of_owner id owner v c.val ((ho v).trans (congrArg Fin.val hv)))

/-- Observations in the passed directory occur in the same order as the native cell rows. -/
theorem cellSiteOrder_flatMap {V α : Type} {C ns : ℕ} (cell : V → Fin C) (id : V ↪ Fin ns)
    (owner : Fin ns → ℕ) (ho : ∀ v, owner (id v)=(cell v).val) (c : Fin C)
    (reads : {v // cell v=c} → List α) :
    (List.ofFn (cellSiteOrder cell id owner ho c)).flatMap reads =
      (FinalCell.sites id owner c.val).flatMap (fun v => if h : cell v=c then reads ⟨v,h⟩ else []) := by
  let l := FinalCell.sites id owner c.val
  let order := cellSiteOrder cell id owner ho c
  let chunk := fun v => if h : cell v=c then reads ⟨v,h⟩ else []
  have eq : (List.ofFn order).map Subtype.val = l := by
    rw [List.map_ofFn]
    exact List.ofFn_get l
  have part (v : {v // cell v=c}) : reads v = chunk v.val := by
    simp only [chunk,dite_eq_left v.property]
  calc
    _ = (List.ofFn order).flatMap (chunk ∘ Subtype.val) := congrArg (fun f => (List.ofFn order).flatMap f) (funext part)
    _ = ((List.ofFn order).map Subtype.val).flatMap chunk := by simp only [Function.comp_def,List.flatMap_map]
    _ = _ := congrArg (List.flatMap chunk) eq

variable {l : ReportLayout} {V : Type} {C ns w n : ℕ} (cell : V → Fin C) (id : V ↪ Fin ns)
    (owner : Fin ns → ℕ) (ho : ∀ v, owner (id v)=(cell v).val) (c : Fin C)
    (s : AssignedCell l) (pass : s.Passing w n) (r : ReportCell l)
    (canonical : r.bits=s.spelling) (seen : {v // cell v=c} → List (Bool × Option ℕ))
    (split : (FinalCell.sites id owner c.val).flatMap (fun v => if h : cell v=c then seen ⟨v,h⟩ else []) =
      s.observations) (refs : Fin l.gadgets → ℕ)

/-- A canonical native return checks every reported digit against the observations of
the original compact cell. The address is relative to its actual private and boundary
bit prefix, independently of the position of this cell in the outer report table. -/
noncomputable def returnedCellRead : CellRead {v // cell v=c} l.gadgets where
  count := (FinalCell.sites id owner c.val).length
  order := cellSiteOrder cell id owner ho c
  directory := s.initial
  bank := lookup (s.pre++r.bits)
  reportLength := (congrArg List.length pass.layout).trans (countFields_length ..)
  observed := seen
  reads := (Directory.guarded_some.mp (pass.seen r.bits)).2.trans (congrArg some
    (split.symm.trans (cellSiteOrder_flatMap cell id owner ho c seen).symm))
  pass := by
    have parts := List.append_inj (show countPart r.counts ++ (r.bundles.flatMap fun b => List.ofFn b.uses) =
      countPart (observationCounts s.observations l.gadgets l.countWidth) ++ useTape s.pre s.bundles from canonical)
      (by rw [countPart_length,countPart_length])
    have valid := (r.checkedCounts s.pre s.observations pass.range pass.fit).mpr (countPart_injective parts.1)
    have length : s.pre.length = s.privateWires+s.boundary.length := by simp [AssignedCell.pre]
    rw [length,←pass.layout] at valid
    rw [pass.unsigned.weight_guarded,ite_eq_left (show ∃ os, _ from ⟨_,pass.seen r.bits,valid⟩)]
    decide
  zeroAddr := l.zeroAddr
  references := refs

/-- The relative count fields checked by the sparse evaluator and the physical
digits read by the writer start at the same offset in this cell. -/
theorem returnedCellRead_fields (prefixSize : r.privateWires+r.supplied = s.privateWires+s.boundary.length) :
    let read := returnedCellRead cell id owner ho c s pass r canonical seen split refs
    read.directory.reportedCounts = countFields (r.privateWires+r.supplied) l.gadgets l.countWidth ∧
      ∀ g j, r.counts g j = read.bank (r.privateWires+r.supplied+g.val*l.countWidth+j.val) := by
  intro read
  rw [prefixSize]
  refine ⟨pass.layout,?_⟩
  intro g j
  have length : s.pre.length = s.privateWires+s.boundary.length := by simp [AssignedCell.pre]
  change r.counts g j = lookup (s.pre++r.bits) (s.privateWires+s.boundary.length+g.val*l.countWidth+j.val)
  rw [←length]
  exact ((r.bankRead s.pre).1 g j).symm

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end
