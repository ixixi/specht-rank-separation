module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0442B
public import OAI.Computability.BorderVNP.PlaneProof.S0529
public import OAI.Computability.BorderVNP.PlaneProof.S0507B
public import OAI.Computability.BorderVNP.PlaneProof.S0537
public import OAI.Computability.BorderVNP.PlaneProof.S0539B
public import OAI.Computability.BorderVNP.PlaneProof.S0436
public import OAI.Computability.BorderVNP.PlaneProof.S0456
public import OAI.Computability.BorderVNP.PlaneProof.S0476
public import OAI.Computability.BorderVNP.PlaneProof.S0520B
public import OAI.Computability.BorderVNP.PlaneProof.S0540
public import OAI.Computability.BorderVNP.PlaneProof.S0519B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalAssignedNativeCompletion

/-! # Actual assigned rows in the signed native finish -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance completionBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type}
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

open TeamScales Branch ResidueBox ResidueIndex BorderVNP.Cube.Physical Epoch.Round
attribute [local instance] portFintype


open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator
open TeamContraction.JointHeader DiagonalTallyCellReports

variable {F₀ : Type*} [Field F₀] (cube : FixedCube F₀)
    {extra E₀ d Q A B j : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{u} scales (E₀+1) d Q A B j)
    (room : ReaderTallyInputsAt cube b (k+1))
    (batchEq : r = stretch b.ρ (k+1)) (candidateEq : s = stretch b.σ (k+1))
    (teamsEq : R = b.physical.teamsPred (k+1)) (cubeEq : cn = cube.pred)
    (alphabetEq : cd = BorderVNP.Cube.alphabet scales.α (k+1))
    (fields : Epoch.Round.RecordData bottom.val.pack.layout) {B₀ : ℕ}
    (cover : (CoverScale.sites (Epoch.Cube D) start : ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+B₀ ≤ TeamScales.width (k+1) (1/2:ℝ)) (seedCap : PhysicalEpochs.SiteCap bottom.val.route fields true B₀)
    (time : T ≤ epochs scales.τ (k+1))
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (i : Pin)
    (u : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i)
    (occupied : ℝ) (occupied_le : occupied ≤ ((R+1)*exterior ((scales.τ:ℝ)/5) r (k+1):ℕ))
    (packed : (packet u.1).blocks = blocksFor occupied (cube.h*cube.b) (cd^(cn+1)))
    {U : ℕ} (scalar : Gadget ≃ Fin U)
    {reserve groups capacity : ℕ} {id : TableEntry cn cb ch cK cs → ℕ} {gen : Fragment IO}
    (X : UncheckedCandidate id gen (k+1) (b.physical.word (k+1)) (R+1) (parameterCount (2*(k+1)) k s+U)
      (b.physical.tally (k+1)))
    (header : PositiveFields reserve cn groups capacity (R+1) (parameterCount (2*(k+1)) k s+U)
      (b.physical.tally (k+1)))

local notation3 (prettyPrint := false) "sourceRows" => nativeRow p fit W position free count M bottom installed
  y hy pos hg packet cubePos bank ord scalar i u

variable
    (passing : ∀ t c, c ∈ X.assigned t → c.Passing (b.physical.word (k+1)) (k+1))
    (finish : ∀ raw t, let reports := canonicalReports X.assigned passing
      let S₀ := X.team reports raw t
      let a₀ := (X.candidate reports raw).1 t
      let mac := install gen (k+1) S₀.routines
      PositiveFields.FinishInput t (nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i u) (b.physical.tally (k+1)) S₀.pub mac
        (cellBank S₀.pub mac a₀.2.val.2.1 a₀.2.val.2.2) a₀.2.val.2.2 (header.withSubtotals raw).tallyWords)

include room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small seedCap time occupied_le packed passing finish

/-- Complete the physical report and subtotal tests on an actual term of (11.2).
The row at each team counts the occurrences it received on this term. Both the
row and its all-team sum fit the machine word on the selected schedule. -/
noncomputable def nativeCompletion :
    X.Completion header := by
  have bounds := native_reader_bounds p fit W position free count M bottom installed y hy pos hg packet cubePos bank cube
    scales b room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small seedCap time ord i u occupied occupied_le packed scalar 0
  have same : b.physical.tally (k+1) = b.physical.word (k+1) :=
    (b.sizes (Nat.succ_pos k)).2.2.2.1.trans (b.sizes (Nat.succ_pos k)).2.2.1.symm
  refine ⟨passing,sourceRows,finish,same.le,bounds.2.1,?_⟩
  exact same ▸ bounds.2.2.1

local notation3 (prettyPrint := false) "completedPath" => nativeCompletion p fit W position free count M bottom installed
  y hy pos hg packet cubePos bank cube scales b room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small
  seedCap time ord i u occupied occupied_le packed scalar X header passing finish

/-- The all-team input of the residue-reader ledger equals the selected
original term's column at every numbered parameter and scalar position. -/
theorem nativeCompletion_totals (c : Fin (parameterCount (2*(k+1)) k s+U)) :
    (∑ t,(completedPath).rows t c) =
      ∑ t,DiagonalTallyRAM.tallyRow ((assigned p fit W position free count M bottom installed
        y hy pos hg packet cubePos bank ord i u).numberScalars scalar) t c :=
  sum_nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i u c

open TeamContraction.ProcessorSlots

omit finish in
/-- Select each true native operand receipt once. The very same dependent
return completes the guarded source and certifies the low-memory protection
that the reader later needs. The selected rows are precisely those of the
original numbered history. -/
theorem exists_nativeProtectedCompletion
    (layout : Fin (R+1) → SignedTaskArena.Layout) (arena : Fin (R+1) → StartupArena)
    (physical : ∀ raw t, let rr := canonicalReports X.assigned passing
      let S₀ := X.team rr raw t
      let a₀ := (X.candidate rr raw).1 t
      let mac := install gen (k+1) S₀.routines
      ∃ receipt : PositiveFields.FinishInput t sourceRows (b.physical.tally (k+1)) S₀.pub mac
        (cellBank S₀.pub mac a₀.2.val.2.1 a₀.2.val.2.2) a₀.2.val.2.2 (header.withSubtotals raw).tallyWords,
      receipt.post=(layout t).after ∧ (∀ j<(layout t).after.start, j≠(S₀.pub 0).val+35 →
        receipt.selected j=a₀.2.val.2.2 j) ∧ (S₀.pub 0).val=(arena t).frame ∧ (arena t).next≤(layout t).cube.header.header) :
    ∃ H : X.Completion header, H.rows=sourceRows ∧
      (∀ raw t, H.Protected X raw t (layout t) (arena t)) ∧
      ∀ c, (∑ t,H.rows t c) = ∑ t,DiagonalTallyRAM.tallyRow ((assigned p fit W position free count M bottom installed
        y hy pos hg packet cubePos bank ord i u).numberScalars scalar) t c := by
  choose finish evidence using physical
  let H := nativeCompletion p fit W position free count M bottom installed y hy pos hg packet cubePos bank cube
    scales b room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small seedCap time ord i u
    occupied occupied_le packed scalar X header passing finish
  refine ⟨H,rfl,?_,?_⟩
  · intro raw t
    obtain ⟨base,kept,frame,place⟩ := evidence raw t
    exact ⟨base,kept,frame,place⟩
  · exact nativeCompletion_totals p fit W position free count M bottom installed y hy pos hg packet cubePos bank cube
      scales b room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small seedCap time ord i u occupied
      occupied_le packed scalar X header passing finish

variable (reports : NativeReports X.assigned) (raw : Fin ((R+1)*(parameterCount (2*(k+1)) k s+U)*b.physical.tally (k+1)) → Bool)

/-- Across all report guesses and all shared words the native checks recover
the current owner counts of this particular original assignment. -/
theorem nativeCompletion_fields :
    positivePass (X.team reports raw) (X.joined reports raw) (X.candidate reports raw) ↔
      reports = canonicalReports X.assigned passing ∧ raw = PositiveFields.canonicalSubtotals (b.physical.tally (k+1)) sourceRows :=
  (X.completed completedPath).pass_iff reports raw

/-- The actual chosen returning suffix on any passing proposal writes the
integer sum from the original numbered term at its physical output address. -/
theorem nativeCompletion_word (pass : positivePass (X.team reports raw) (X.joined reports raw) (X.candidate reports raw))
    (t : Fin (R+1)) (c : Fin (parameterCount (2*(k+1)) k s+U)) (j : ℕ) (hj : j<b.physical.word (k+1)) :
    let a := (X.candidate reports raw).1 t
    let out := ((X.team reports raw t).finish a (pass.2 t)).val.2.2
    out ((finish raw t).outputBase (header.withSubtotals raw)+(c.val*b.physical.word (k+1)+j)) =
      DiagonalResidueRAM.word (b.physical.word (k+1))
        (((∑ v, DiagonalTallyRAM.tallyRow (nativeTally p fit W position free count M bottom installed y hy pos hg
          packet cubePos bank ord scalar i u) v c).testBit j).toNat) := by
  have read := RoutingISA.Evaluator.UncheckedCandidate.Completion.finish_output X completedPath reports raw pass t c j hj
  exact read.trans (congrArg (fun z : ℕ => DiagonalResidueRAM.word (b.physical.word (k+1)) ((z.testBit j).toNat))
    (sum_nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i u c))

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReceivedReportExtent

/-! # The true sparse-call size on an arbitrary report spelling -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open Site.Programs CellSparse DiagonalTallyCellReports RoutingISA

variable {T C D ns : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ} {layout : Fin T → ReportLayout}
    (R : ReceivedRows layout C) (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (owner : Fin ns → ℕ) (state : Site.Programs N)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J)
    {M E Z high table rows digitBound : ℕ}
    (bound : ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table rows digitBound)
    (u : Fin T) (i : Fin (R.cells u).length)

include bound in
/-- Counts and expanded uses in the tail are allocated on the received cell before
their bits are guessed. Replacing the whole report tape, even by values which
subsequently fail the validator, preserves the full sparse call's resource bounds. -/
theorem ReceivedBounds.fieldInputs (field : SparseExterior.Field)
    (width : field.width=suppliedSize N (fun v => (cell v).val) (R.order ⟨u,i⟩).val)
    (len : field.tail.length=((R.cells u).get i).tailWidth) :
    let bs := (origins (R.order ⟨u,i⟩)).map bundle
    (bs.map (fun x => count x.factors)).sum+bs.length ≤ 2*(M+1) ∧
      field.width+field.tail.length ≤ E ∧
      field.tail.length=(layout u).gadgets*(layout u).countWidth+(bs.map Bundle.useBits).sum ∧
      ∀ x ∈ bs, count x.factors ≤ x.header.cap ∧ x.header.copies ≤ 4*(M+E+1)^3 ∧
        x.header.boxBase+x.header.orig+x.header.cap ≤ 4*(M+E+1)^3 := by
  intro bs
  let c := R.order ⟨u,i⟩
  have resource := retained_call_bounds N (fun v => (cell v).val) (fun v => (state v).program) siteID host bundle
    bound.retained c.val M E (layout u).gadgets (layout u).countWidth (origins c) (bound.unique c)
    (bound.belongs c) (bound.copies c) bound.incoming (bound.publicLoad c) (bound.expandedLoad c) (bound.space u)
  have size : field.tail.length=(layout u).gadgets*(layout u).countWidth+(bs.map Bundle.useBits).sum := by
    rw [len,ReportCell.tailWidth,bound.uses u i]
  refine ⟨resource.1,?_,size,resource.2.2⟩
  simpa only [width,size,←Nat.add_assoc] using resource.2.1

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReceivedReportUseReadback

/-! # The checked source bundles on the actual all-team report tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open DiagonalTallyCellReports Packing.BottomReports Packing.BundleDirectory CellSparse
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0476 (tapeCells_get)

variable {T C n w : ℕ} {l : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)
    (tape : Fin T → ℕ → Bool) (start : Fin T → ℕ)

/-- The count and use stream at a published global ordinal begins after every
earlier cell of its team. The same formula applies to each proposed report tape. -/
theorem reportedWithTape_at (t : Fin T) (i : Fin (R.cells t).length) :
    R.reportedWithTape tape start (R.order ⟨t,i⟩) =
      ((R.cells t).get i).withTape (tape t) (start t+(((R.cells t).take i.val).map ReportCell.tailWidth).sum) := by
  let get (j : (t : Fin T) × Fin (R.cells t).length) := (tapeCells (tape j.1) (start j.1) (R.cells j.1)).get
    (Fin.cast (tapeCells_length ..).symm j.2)
  exact (congrArg get (R.order.symm_apply_apply ⟨t,i⟩)).trans (tapeCells_get (tape t) (start t) (R.cells t) i)

variable (assigned : ((t : Fin T) × Fin (R.cells t).length) → AssignedCell l)
    (same : ∀ j,(assigned j).report=(R.cells j.1).get j.2)
    (passes : ∀ j,(assigned j).Passing w n)
    (returns : ∀ j, ∃ ret, (assigned j).Returns w n (R.reportedWithTape tape start (R.order j)) ret)
    {J : ℕ} (host : Fin J → Fin C) (bundles : Fin J → Bundle) (body : Fin J → List Factor)
    (before : Fin J → ℕ → Bool)
    (placed : ∀ j, (assigned j).bundles=(sourceRows host (R.order j).val).map bundles)
    (published : ∀ j,(assigned j).report.bundles=(sourceRows host (R.order j).val).map fun t =>
        physicalBundle (bundles t).header (body t) (bundles t).factors (before t))

/-- The source's chosen private bank is the one of its actual final host. -/
def reportSourceBank (j : Fin J) : ℕ → Bool :=
  lookup (assigned (R.order.symm (host j))).pre

include same passes returns placed published in
/-- Every returned native report lists exactly the source bundles of its
global cell, in their stable order and with flags read from the actual private
assignments. In particular the result is independent of the initial placeholder
values in the immutable source directory. -/
theorem reportedWithTape_bundles (c : Fin C) :
    (R.reportedWithTape tape start c).bundles = (sourceRows host c.val).map fun t =>
      physicalBundle (bundles t).header (body t) (bundles t).factors (R.reportSourceBank assigned host t) := by
  obtain ⟨j,rfl⟩ := R.order.surjective c
  let offset := start j.1+(((R.cells j.1).take j.2.val).map ReportCell.tailWidth).sum
  have row : R.reportedWithTape tape start (R.order j)=(assigned j).report.withTape (tape j.1) offset := by
    rw [same]
    exact R.reportedWithTape_at tape start j.1 j.2
  obtain ⟨ret,run⟩ := returns j
  rw [row] at run ⊢
  have phys := (assigned j).returned_bundles (passes j) (sourceRows host (R.order j).val)
    bundles body before (placed j) (published j) (tape j.1) offset ret run
  refine phys.trans (List.map_congr_left fun t ht => ?_)
  have owner : host t=R.order j := Fin.ext (mem_sourceRows.mp ht)
  simp only [reportSourceBank,owner,Equiv.symm_apply_apply]

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedHeaderWriterRun

/-! # Running the signed writer from the common geometric eligibility test -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing Packing Packing.Directory VPVNP.BurstRAM TeamContraction JointHeader
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.GroupWeights Cube.LabelIndex Cube.MeanChoice Cube.Tally LocalRow
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0232 (loads_congr)
open scoped Classical

variable {w R X : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w}
  {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp pp' lp' : ℕ → ℕ × ℕ} {pins : Pins.Layout}
  {slotted : Memory w} {base : ℕ} {I : Type*} [Fintype I] {host : I → Fin ar.cells}
  {id : I ↪ ℕ} {width : I → ℕ} (writer : SlottedWriter ar D pp lp pins pub slotted base host id width)
  (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ)
  (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)
  (room : PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=slotted) (base:=base)
    f old fresh gates outputs bitWidth off ell controls G claims pad word R X)
  {dim : ℕ} {P A : Type*} [Fintype A] {bits : P → ℕ}
  (N : Network dim P bits) (cell : N.Site → Fin ar.cells) (recv : A → Fin ar.cells) (size : A → ℕ)
local notation3 (prettyPrint := false) "ram" => ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "dir" => LabelIndex.layout (pub 0).val (readings ram)
local notation3 (prettyPrint := false) "ix" => readCode (ar.n+1) word.1
local notation3 (prettyPrint := false) "axis" => Fin.ofNat (ar.n+1) ix
local notation3 (prettyPrint := false) "decl" => Prod.mk axis (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) =>
  readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "hd" => (Nat.zero_lt_of_lt room.alphabet : 0 < ar.header.d)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange ar.cells) ar.n ar.header.d hd
local notation3 (prettyPrint := false) "wl" => weightLayout ar (pub 0).val ix
local notation3 (prettyPrint := false) "tl" => teamLayout ar R
local notation3 (prettyPrint := false) "input" m => powerHeaderImage ar f.dst (readings m)
local notation3 (prettyPrint := false) "labelTicks" => labelPrefixCost (pub 0).val (readings ram)
local notation3 (prettyPrint := false) "ticks" => ((labelTicks+publicBootCost ar f.dst)+(minimumCost ar.n+
  (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+
  directoryTicks ar (pub 0).val
local notation3 (prettyPrint := false) "charge" => declarationWeight ar.header.blocks ar.b ar.K ar.h decl label recv size
local notation3 (prettyPrint := false) "group" => fun j : Fin ar.header.d => TeamNative.owner R charge j.val
local notation3 (prettyPrint := false) "owner" => fun c : ℕ => if h : c < ar.cells then group (label ⟨c,h⟩ axis) else 0

set_option maxHeartbeats 2200000 in
/-- For each permitted raw declaration, execute the physical unsigned scheduling
prefix on this pin. Every actual receiver and symbol uses the same fixed
geometric weight and least-loaded owner. The resulting signed writer receipt
retains the reference directory, including the original live zero-width slots. -/
theorem geometric_header_writers {edgeOrd : N.CrossingEdge cell ↪ Fin (dir).cableCount}
    {dataOrd : A ↪ Fin (dir).deliveryCount}
    (placed : RowPlacement (networkRows N cell recv size) (fromTables dir (readings ram) room.labels.endpoints)
      (finCongr room.cells.symm) (edgeOrd.sumMap dataOrd))
    (valid : declarationInRange word)
    (allowed : broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h label recv size word)
    (ref : BankPlacement D pp' lp' I host id width) (same : ∀ k,writer.placement.key k=ref.key k) :
    ∃ es z selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg ram es z selected ∧
      traceCost es ≤ labelTicks ∧ (∀ j<ar.publicBase,readings selected j=readings ram j) ∧
      (∀ j : Fin ar.header.d, TeamNative.owner R ((wl).weight (input selected)) j.val = group j) ∧
      (∀ c : Fin ar.cells, ar.receivingOwner (pub 0).val axis R (input selected) c.val = owner c.val) ∧
      ∃ events endReg out, ∃ W : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg ram events endReg out,
        ReturnedWriters ar D pp' lp' owner decl group pins W ∧
        traceCost events ≤ ticks+writerTicks (D.directory pp' lp').length ar.header.d := by
  have get (p : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg ram) :=
    pinned_allowed_iff ar f old fresh gates outputs bitWidth off ell controls G claims pad word R X room N cell recv
      size hd placed valid reg p
  obtain ⟨es,z,m,run,paid,low,_,events,endReg,out,W,report,bound⟩ :=
    admitted_writers writer f old fresh gates outputs bitWidth off ell controls G claims pad word room valid
      allowed.1 (fun {es z m} run => ((get ⟨(es,z,m),run⟩).mp allowed).2)
  let p : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg ram := ⟨(es,z,m),run⟩
  have image := pinned_declaration_image ar f old fresh gates outputs bitWidth off ell controls G claims pad word
    R X room N cell recv size hd placed valid reg p
  have read : (axis).val=ix := Nat.mod_eq_of_lt valid.1
  let W₀ := weightLayout ar (pub 0).val (axis).val
  have groups (j : Fin ar.header.d) : TeamNative.owner R (W₀.weight (input m)) j.val = group j := by
    apply congrArg firstMinimum
    apply loads_congr
    intro i hi
    have h : i<ar.header.d := hi.trans j.isLt
    exact (image.weight_eq ⟨i,h⟩).trans (by simp only [declarationWeight,dite_eq_left h]; rfl)
  have owners (c : Fin ar.cells) : ar.receivingOwner (pub 0).val axis R (input m) c.val = owner c.val := by
    change TeamNative.owner R (W₀.weight (input m)) (W₀.symbol (input m) c.val) = if h : c.val < ar.cells then group (label ⟨c.val,h⟩ axis) else 0
    rw [dite_eq_left c.isLt]
    rw [image.symbol_eq c]
    exact groups _
  have equal := writer.placement.directory_eq ref same writer.destinations
  refine ⟨es,z,m,run,paid,low,?_,owners,events,endReg,out,W,?_,?_⟩
  · simpa only [W₀,read] using groups
  · apply report.congr_tables equal ref writer.destinations
    · intro c hc
      exact owners ⟨c,hc⟩
    · funext j
      simpa only [W₀,read] using groups j
  · simpa only [←equal] using bound

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
