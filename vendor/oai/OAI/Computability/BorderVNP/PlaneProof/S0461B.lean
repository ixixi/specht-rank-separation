module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0438
public import OAI.Computability.BorderVNP.PlaneProof.S0454B
public import OAI.Computability.BorderVNP.PlaneProof.S0448
public import OAI.Computability.BorderVNP.PlaneProof.S0420B
public import OAI.Computability.BorderVNP.PlaneProof.S0391
public import OAI.Computability.BorderVNP.PlaneProof.S0435B
public import OAI.Computability.BorderVNP.PlaneProof.S0455
public import OAI.Computability.BorderVNP.PlaneProof.S0369
public import OAI.Computability.BorderVNP.PlaneProof.S0251
public import OAI.Computability.BorderVNP.PlaneProof.S0389
public import OAI.Computability.BorderVNP.PlaneProof.S0387
public import OAI.Computability.BorderVNP.PlaneProof.S0395
public import OAI.Computability.BorderVNP.PlaneProof.S0452
public import OAI.Computability.BorderVNP.PlaneProof.S0386
public import OAI.Computability.BorderVNP.PlaneProof.S0453B
public import OAI.Computability.BorderVNP.PlaneProof.S0208

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenSignedModels

/-! # The signed private program on the same frozen grid as the public compiler -/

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
    {R r pins link k d a regs rw ec width s copies T w : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) =>
      copies*GridHosts.inputBlockWidth r (k+1) (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Boundary.Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Boundary.Good budget 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := w) budget
local notation "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation "baseProg" => Boundary.wiredSeedStatePrograms S W position code sites edges ports copies table words
local notation "source" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf rfl
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation "M" => C.machine
local notation "rows" => C.privateSiteRows key seeds
local notation "oldPorts" => privatePorts S key
local notation "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      C.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
local notation3 (prettyPrint := false) "lastProgs" => C.machine.terminalPrivatePrograms rows (num ∘ pos) leaf baseProg q
local notation3 (prettyPrint := false) "programs" => enrichedSewnPrograms G₁ axes d order position count M leaf rfl (Flat.portRows T (oldPorts T))
  hp q lastProgs
local notation3 (prettyPrint := false) "slabs" => fun j : Fin ((fan S)^T) × (Fin axes → Deck (d+2)) => W.seedSlab position code sites edges ports j.2
local notation3 (prettyPrint := false) "hidden" => W.bottomChoicesEquiv position edges slabs (fun _ => rfl)

/-- Every original verifier's private work range is present at its physical
host, with exactly the copy multiplicity and stride used to extract it. -/
theorem frozenSigned_birthWidth (j : Fin ((fan S)^T) × (Fin axes → Deck (d+2))) :
    (programs (host j)).birth.work = copies*(slabs j).stride := by
  exact congrArg Site.work (C.machine.terminalPrivatePrograms_birth rows (num ∘ pos) leaf baseProg q j.1 j.2)

/-- The private programs produced from this frozen public initializer model
the exact signed tag at every sewn site and every local input. The predicate
on the retained work bank is the tuple of original verifier choices decoded
from its own physical copy slots. -/
theorem frozenSigned_tagModels (z : BottomChoices slabs (fun _ => copies)) :
    Site.Programs.TagModels net (FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge)
      finProdFinEquiv.toEmbedding programs
      (@Tracked.tags _ _ _ (Port (fan S) (Fin copies × Unit) T) (PairedParameters k s) Gadget
        (Replay.batchFinite (fan S) (Fin copies × Unit) T) inferInstance _ _ (EnrichedTape.tags p fit W position free count M leaf rfl y hy pos hp.block q (hidden z)))
      num (Site.Programs.carryPred host (birthPredicate slabs (fun _ => copies) z)) := by
  let cond := fun (h : Fin copies → W.Hidden position) c => W.seedBirthPredicate position code sites edges ports c h
  have seed (h : Fin copies → W.Hidden position) :
      Site.Programs.TagModels (leaf).val.pack.layout (leaf).val.rows.edge (oldPorts 0) baseProg (source h).tags num (cond h) := by
    let original := (Equiv.refl (Fin tiles)).toEmbedding
    have model := Boundary.wiredSeedStatePrograms_tagModels S W position code sites edges ports copies num h table words
    let outer := portFintype (k := fan S) (P := Fin tiles) (b := 0)
    exact @Site.Programs.TagModels.renumber _ _ _ _ outer _ _ _ (leaf).val.pack.layout
      (leaf).val.rows.edge original baseProg (source h).tags num (cond h) _ _ model _ (oldPorts 0) rfl
      (seedPortCount (D := D) d).symm (fun _ => rfl) (fun _ => rfl)
  have model := terminalSewnTagModels G₁ axes d order position count M leaf rfl hp q y hy pos source rows oldPorts
    (C.privateFieldRows key seeds) num baseProg cond seed (hidden z)
  intro v
  apply (model v).congrPred
  intro g
  constructor
  · intro h j hj
    exact (Boundary.seedBirthPredicate_bottomChoices W position code sites edges ports copies z j.1 j.2 _).mp
      (h ⟨j.1,j.2⟩ hj)
  · intro h j hj
    exact (Boundary.seedBirthPredicate_bottomChoices W position code sites edges ports copies z j.1 j.2 _).mpr
      (h (j.1,j.2) hj)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveReportChoices

/-! # Canonical physically received report fields and residual native choices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellSparse DiagonalResidueRAM
open scoped Classical

variable {w order : ℕ} {l : ReportLayout} (ss : List (AssignedCell l))
    (ok : ∀ v ∈ ss, v.Passing w order)

/-- All received counts and use flags and all residual private choices at the
fixed original assignments. The erased geometry is the received geometry. -/
abbrev ReportChoice (w order : ℕ) (ss : List (AssignedCell l)) :=
  {v : ReportAssignments (ss.map AssignedCell.report) × List (List Bool × Bool) //
    BatchReturns w order ss v.1.val v.2}

include ok in
/-- There is exactly one passing physically addressed assignment, including
the residual choice tapes of all its cells. Its native report stream consists
of the canonical count and use spellings, with positive signs throughout. -/
theorem reportChoice_unique : ∃ z : ReportChoice w order ss,
    reportBits z.val.1.val=ss.flatMap AssignedCell.spelling ∧
      (∀ t∈z.val.2, t.2=false) ∧ ∀ y : ReportChoice w order ss,y=z := by
  let cs := ss.map AssignedCell.report
  let spell := ss.flatMap AssignedCell.spelling
  have len := batch_spelling_length w order ss ok
  let tape : ReportTape cs := fun i => spell[i.val]'(i.isLt.trans_eq len.symm)
  have spelling : List.ofFn tape=spell := by
    apply List.ext_getElem
    · exact List.length_ofFn.trans len.symm
    · intro j hj _; simp [tape]
  obtain ⟨aux,haux⟩ := batch_native w order ss ok
  let rows := reportAssignmentEquiv cs tape
  let ret := aux.map fun u => (u,false)
  have actual (a : ReportTape cs) (r : List (List Bool × Bool)) :
      BatchReturns w order ss (cellsOfTape cs a) r ↔
      reportBits (cellsOfTape cs a)=spell ∧ r=ret :=
    haux (fun i => if h : i < (reportBits cs).length then a ⟨i,h⟩ else false) 0 r
  have image : reportBits rows.val=spell := (cellsOfTape_bits cs tape).trans spelling
  let z : ReportChoice w order ss := ⟨(rows,ret),(actual tape ret).mpr ⟨image,rfl⟩⟩
  refine ⟨z,image,?_,?_⟩
  · intro t ht
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
    rfl
  · intro y
    let b := (reportAssignmentEquiv cs).symm y.val.1
    have rowEq : reportAssignmentEquiv cs b = y.val.1 := Equiv.apply_symm_apply ..
    have rowVal : cellsOfTape cs b = y.val.1.val := congrArg Subtype.val rowEq
    have witnessed := (actual b y.val.2).mp (rowVal ▸ y.property)
    have same : b=tape := List.ofFn_injective ((cellsOfTape_bits cs b).symm.trans (witnessed.1.trans spelling.symm))
    exact Subtype.ext (Prod.ext (rowEq.symm.trans (congrArg (reportAssignmentEquiv cs) same)) witnessed.2)

include ok in
/-- Transport the sole checked report assignment into the actual report-stage
return. The chronological choices and every resulting memory word are retained. -/
theorem reportChoice_native {pub : Arg → Word w} {m : Memory w} {q : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub m (ss.map AssignedCell.report) q description)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (y : ReportChoice w order ss) :
    let a := assignedReportReturnEquiv seed mac s y.val.1
    TraceOK a.val.1 (ss.flatMap AssignedCell.spelling) a.val.1.length ∧
      readings a.val.2.2=Function.update (cellImages y.val.1.val q (readings m))
        (l.frame+35) (cellOperands y.val.1.val q).length ∧ ∀ t∈y.val.2,t.2=false := by
  obtain ⟨z,bits,sign,unique⟩ := reportChoice_unique ss ok
  rw [unique y]
  obtain ⟨trace,image⟩ := assignedReportReturnEquiv_spec seed mac s z.val.1
  exact ⟨bits ▸ trace,image,sign⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFinalAssignedReport

/-! # Passing report fibers on the genuine owner-sorted terminal program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing Shortening CellAddresses CellSparse DiagonalTallyCellReports BottomReports
open RoutingISA RoutingISA.TypedBatch FiniteDiagonal.CellTrace
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0343 (load)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

variable {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {l : ReportLayout}
    (N : Network D P bits) (cell : N.Site → ℕ) (c : ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
    (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (report : ReportCell l)
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c (fun v => (state v).size)) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) (bs : List Bundle) (obs : List (Bool × Option ℕ))

private noncomputable abbrev coreBank := CellAddresses.bank N cell c (fun v => (state v).size) g a x
private noncomputable abbrev reports := countFields (countBase N cell state c) l.gadgets l.countWidth
private noncomputable abbrev dir := directory owner N cell siteID edgeID portID state c (reports (l := l) N cell c state)

/-- The exact physical directory, wire choices and immutable weighted
metadata consumed by the native report-preparation uniqueness theorem. -/
noncomputable def assignedReport : AssignedCell l :=
  ⟨report,dir (l := l) N cell c siteID edgeID portID owner state,privateBits N cell state c,Fin.append g a,
    List.ofFn x,bs,obs⟩

/-- The actual sorted packed cell supplies the per-cell hypotheses of the
all-team native fiber. The original positive tag is checked once, before
guessing any reports. The actual tile visit bound controls every count word. -/
theorem assigned_passing (w order M : ℕ) (hw : 0<w) (howner : ∀ v, owner (siteID v)=cell v)
    (hin : ∀ v, (state v).incoming=incoming N v) (hs : ∀ v, (state v).Schema)
    (hlocal : ∀ v, (state v).Local) (hrel : ∀ v, (state v).RelativeBoxes)
    (unsigned : (dir (l := l) N cell c siteID edgeID portID owner state).SignFree)
    (observed : (dir (l := l) N cell c siteID edgeID portID owner state).guardedObservations
      (lookup (coreBank N cell c state g a x))=some obs)
    (ids : ∀ v ∈ sites siteID owner c, ∀ fs ∈ (state v).boxes, ∀ f ∈ fs, f.IDRange l.gadgets)
    (expanded : load N cell state c true ≤ M) (digits : M < 2^l.countWidth)
    (core : ∀ b ∈ bs, b.CorePass (coreBank N cell c state g a x))
    (sourceCounts : (report.bundles.map ReportBundle.useCount).sum=(bs.map Bundle.useBits).sum)
    (clock : ∀ z : Fin report.tailWidth → Bool,
      let task := withWiring (cellInput N cell siteID edgeID portID owner state c l.gadgets l.countWidth (List.ofFn x++List.ofFn z))
        (supplements (countBase N cell state c+l.gadgets*l.countWidth) bs)
      cellClock w task ≤ order^25) :
    (assignedReport N cell c siteID edgeID portID owner state report g a x bs obs).Passing w order := by
  let init := dir (l := l) N cell c siteID edgeID portID owner state
  let asg := assignedReport N cell c siteID edgeID portID owner state report g a x bs obs
  have pre : asg.pre=coreBank N cell c state g a x := by
    change List.ofFn (Fin.append g a) ++ List.ofFn x = List.ofFn g ++ (List.ofFn a ++ List.ofFn x)
    rw [List.ofFn_fin_append,List.append_assoc]
  have ps : asg.privateWires+asg.boundary.length=countBase N cell state c := by
    simp only [asg,assignedReport,List.length_ofFn,countBase]
  have stored (fs : List Factor) (hf : fs ∈ init.boxes) : ∀ f ∈ fs, f.IDRange l.gadgets := by
    obtain ⟨v,hv,here⟩ := List.mem_flatMap.mp hf
    exact ids v hv fs here
  obtain ⟨range,bounds⟩ := Directory.observed_range_counts stored _ observed
  have cap := (directory_load owner N cell siteID edgeID portID state c (reports (l := l) N cell c state)
    howner hs).2.2.2.trans expanded
  change asg.Passing w order
  refine ⟨hw,unsigned,?_,?_,?_,sourceCounts,range,fun i => ((bounds i.val).trans cap).trans_lt digits,?_,?_⟩
  · rw [ps]; rfl
  · intro tail
    rw [pre]
    exact (guarded_tail N cell c siteID edgeID portID owner state _ howner hin hs hlocal hrel g a x tail).trans observed
  · rw [pre]; exact core
  · exact directory_profileWidths owner N cell siteID edgeID portID state c _ (fun v _ => hs v)
  · intro z
    have bound := clock z
    change Copied.FitsClock (appendRows init (supplements (asg.privateWires+asg.boundary.length+l.gadgets*l.countWidth) bs))
      w order asg.privateWires (List.ofFn x++List.ofFn z)
    rw [ps]
    exact bound

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedSewnRetainedBirths

/-! # The original wired seed births retained by the selected sewn report program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter Boundary GridHosts
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n g d copies T w : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order pos copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) =>
      copies*inputBlockWidth r n (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Good budget 0 (seedState S G d order pos copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    {nc : ℕ} (ids : Fin (tileCount (Fintype.card (Cube D)) d) ↪ Fin nc)
    (number : e.Entry → ℕ)
    (real : Wiring R r t pins link inner n Edge)
    (count : (fan S)^T*copies = R+1)
    (hp : (fieldSewParams real (Fintype.card (Cube D)) d).Valid)
local notation "axes" => Fintype.card (Cube D)
local notation "adm" => Good (S := S) (start := d+1) (P := Fin (tileCount axes d))
  (bits := fun _ => copies*inputBlockWidth r n axes d) (shape := boundary S (d+1)) (w := w) budget
local notation "leaf" => (Subtype.mk (seedState S G d order pos copies table words) good : Admissible adm 0)
local notation "src" => wiredSeedStatePrograms S W pos tag sites edges ports copies table words
local notation "dir" => C.privateSiteRows ids seeds
local notation "lastPorts" => Flat.portRows T (privatePorts S ids T)

variable (placed : (seedState S G d order pos copies table words).pack.layout =
      (wiredGrid real (Fintype.card (Cube D)) d order pos).groupedRepeat
        (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => inputBlockWidth r n (Fintype.card (Cube D)) d) order copies)

open Packing.BottomReports Packing.CellAddresses Diagonal.ExternalSew.RowTrace

variable (q : (packHistory (Subtype.mk (seedState S G d order pos copies table words) good) C.machine.epoch T).Index)
local notation3 (prettyPrint := false) "net" => enrichedSewnLayout real axes d order pos count C.machine leaf placed q
local notation3 (prettyPrint := false) "st" => enrichedSewnPrograms real axes d order pos count C.machine leaf placed lastPorts hp q
  (C.machine.terminalPrivatePrograms dir number leaf src q)
local notation3 (prettyPrint := false) "chan" => (groupedGridRows G axes d order pos copies).edge
local notation3 (prettyPrint := false) "grp" => (Equiv.refl (Fin (tileCount axes d))).toEmbedding
local notation3 (prettyPrint := false) "original" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts C.machine leaf q).site)
variable {J : Type} (index : J ↪ Fin ((fan S)^T) × (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (cell : ((packHistory (Subtype.mk (seedState S G d order pos copies table words) good) C.machine.epoch T).term q).val.pack.layout.Site → ℕ)
    {ns₁ : ℕ} (siteID : ((packHistory (Subtype.mk (seedState S G d order pos copies table words) good) C.machine.epoch T).term q).val.pack.layout.Site ↪ Fin ns₁)
    (slot base : J → ℕ)
local notation3 (prettyPrint := false) "roster" => index.trans original
local notation3 (prettyPrint := false) "bodies" => fun j =>
  W.seedCoreBundle pos tag sites edges ports (index j).2 (slot j) (base j) copies

/-- Each row in the source roster is the retained actual verifier birth at
its selected sewn host. The supplied offset is its public site-base read
from the very same program bank. -/
theorem signedSewn_retainedBirths
    (address : ∀ j, base j=siteBase net cell (cell (roster j)) siteID (fun v => (st v).program.size) ⟨roster j,rfl⟩) :
    RetainedBirths net cell (fun v => (st v).program) siteID roster bodies := by
  intro j
  let target := st (roster j)
  let tile := (index j).2
  have saved : target.birth = (src tile).birth :=
    C.machine.terminalPrivatePrograms_birth dir number leaf src q (index j).1 tile
  let born := W.seedBorn pos tag sites edges ports chan grp tile copies
  have start : (src tile).birth = born := rfl
  have trueBirth := DeckGrid.WiredWitness.seedCoreBundle_birth (R:=R) (r:=r) (t:=t) (pins:=pins) (link:=link) (inner:=inner)
    (n:=n) (g:=g) (Edge:=Edge) (G:=G) (d:=len) (D:=D) (q:=axes) (depth:=d) (order:=order) (state:=key)
    W pos tag sites edges ports chan grp tile (slot j) (base j) copies
  refine ⟨address j,born,trueBirth,?_⟩
  exact ⟨(saved.trans start) ▸ target.retention⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedRouteTable

/-! # Cutoffs and ordered route tables in the actual signed packet allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA.CubeArena
open TeamContraction.ProcessorSlots _root_.OAI.Computability.BorderVNP.Cube.Physical
open RoutingISA RoutingISA.Evaluator
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {a extra E dlog Q A B j : ℕ}

/-- Address and throughput guarantees for the complete signed cube arena, including
the exact number of newly published data rows at any placement. -/
structure RouteTableInputs (arena : RoutingISA.CubeArena.Layout) (dir : Directory.Layout)
    (α ξ : ℝ) (n w frame link : ℕ) : Prop where
  /-- The paper's calibrated per-link traffic estimate. -/
  links : Cube.RouteRecords.FitsLinksAt α ξ n
  /-- At least three distinct teams can take the three routing roles. -/
  teams : 2 < arena.teams
  /-- The final public processor count at the selected scale. -/
  teamBound : (arena.teams:ℝ) ≤ (n:ℝ)^(2*α)
  /-- Actual exterior link width in processor words. -/
  physicalLink : link = TeamScales.link ξ arena.teams n
  /-- No router interval overwrites the bootstrap frame. -/
  frameBefore : frame+112 ≤ arena.header.header
  /-- The end sentinel is representable at the selected word width. -/
  ceiling : arena.stop < 2^w
  /-- Ordered table, ordinal and receiving array bounds on all demanded rows. -/
  tables : ∀ pp lp, let count := (dir.directory pp lp).length+arena.header.d.choose 2
    let tab := arena.table frame count
    count ≤ arena.maxRows ∧ tab.Allocated w ∧ tab.Ordered ∧
      tab.ordinals+tab.count ≤ arena.pairBase ∧ tab.ordinals+tab.count ≤ arena.cellBank

/-- One common threshold gives the real processor frame, separated storage for all
returned route tables, and link budgets for every admitted signed header. The
placement and live delivery counts are chosen after that threshold. -/
theorem JointSchedule.eventually_selected_route_table {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let ξ := (s.τ:ℝ)/5
      let X := R*exterior ξ r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      ∀ (dir : Directory.Layout) (len copied slots profile gates outputs width : ℕ),
        (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) → copied ≤ r → 0 < slots → r*literal s.α n ≤ slots →
        slots ≤ r*n → dir.teams = R → dir.processors = r → dir.entries = (epochCopies S)^T*V →
        dir.fields ≤ 2 → dir.block = blockWidth slots V → dir.literal = literal s.α n → 1 ≤ width →
        GeometryAdviceRate.packetWords gates profile outputs width*w ≤ r*TeamScales.width n (95/100:ℝ) →
        let initial : StartupArena := ⟨R,r,literal s.α n,b.physical.link n,len,copied⟩
        let base := GeometryAdvice.Allocation.stop (initial.next+7*dir.candidates) profile gates outputs width w
        let sizes := selectedSizes base symbols X cells cables dir.candidates R r n profile
        let arena := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        RouteTableInputs arena dir s.α ξ n w initial.frame (b.physical.link n) := by
  filter_upwards [b.eventually_cube_startup_workspace cube,s.eventually_routed_headers,
    b.eventually_lengths 0,eventually_ge_atTop 1] with n workspace capacity length hn
  intro r R w ξ X symbols start V T cells cables dir len copied slots profile gates outputs width headRoom
    packetRoom slotsPos slotsLo slotsHi nt nr ne nf nb nl widthPos charged initial base sizes arena
  obtain ⟨frame,_,_,_,_,_,arenaFit,rowFit⟩ := workspace dir len copied slots profile gates outputs width
    headRoom packetRoom slotsPos slotsLo slotsHi nt nr ne nf nb nl widthPos charged
  have fresh : initial.next ≤ base := by
    dsimp only [base,GeometryAdvice.Allocation.stop,GeometryAdvice.Allocation.packed,
      GeometryAdvice.Allocation.dense,GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp]
    omega
  have low : initial.frame+112 ≤ arena.header.header := frame.trans fresh
  have enough : 2 < arena.teams := length.teams.1
  have link : b.physical.link n=TeamScales.link ξ arena.teams n := by
    change b.physical.link n=TeamScales.link ξ R n
    dsimp only [R]
    rw [(b.sizes hn).1]
    rfl
  refine ⟨capacity.2,enough,length.teams.2,link,low,arenaFit,?_⟩
  intro pp lp count tab
  have room : count ≤ arena.maxRows := rowFit pp lp
  have fr : initial.frame+31 ≤ arena.records := (show initial.frame+31 ≤ arena.header.header by omega).trans
    (secondary_le_records arena)
  have full := arena.table_allocated enough fr room arenaFit
  exact ⟨room,full.1,TableLayout.reserve_ordered fr room,full.2,
    full.2.trans (Nat.le_add_right _ _)⟩

/-- Use the true two-field external encoding and every original processor slot.
The only variable description parameter is its immutable per-site word length. -/
theorem JointSchedule.eventually_signed_free_table {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let ξ := (s.τ:ℝ)/5
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      ∀ (desc len copied profile gates outputs width : ℕ),
        (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) → copied ≤ r → 1 ≤ width →
        GeometryAdviceRate.packetWords gates profile outputs width*w ≤ r*TeamScales.width n (95/100:ℝ) →
        let dir := ExternalSew.freeDirectory (b.physical.teamsPred n) r (literal s.α n) (b.physical.link n)
          V (blockWidth (r*n) V) ((epochCopies S)^T*V) desc
        let initial : StartupArena := ⟨R,r,literal s.α n,b.physical.link n,len,copied⟩
        let base := GeometryAdvice.Allocation.stop (initial.next+7*dir.candidates) profile gates outputs width w
        let sizes := selectedSizes base symbols (R*exterior ξ r n) cells cables dir.candidates R r n profile
        let arena := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        RouteTableInputs arena dir s.α ξ n w initial.frame (b.physical.link n) := by
  filter_upwards [b.eventually_selected_route_table cube,eventually_ge_atTop 1] with n chosen hn
  intro r R w ξ symbols start V T cells cables desc len copied profile gates outputs width headRoom copiedFit widthPos charge
    dir initial base sizes arena
  have hr : 1 ≤ r := stretch_one ..
  have pos : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have short : literal s.α n ≤ n := Nat.floor_le_of_le (by
    have h := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ))
      (show 1-(s.α:ℝ)/3 ≤ 1 by linarith)
    simpa only [Real.rpow_one] using h)
  exact chosen dir len copied (r*n) profile gates outputs width headRoom copiedFit (Nat.mul_pos hr hn)
    (Nat.mul_le_mul_left _ short) le_rfl rfl rfl rfl le_rfl rfl rfl widthPos charge

end Diagonal

end BorderVNP
end Computability
end OAI

end
