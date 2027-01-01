module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0476
public import OAI.Computability.BorderVNP.PlaneProof.S0459B
public import OAI.Computability.BorderVNP.PlaneProof.S0258
public import OAI.Computability.BorderVNP.PlaneProof.S0474
public import OAI.Computability.BorderVNP.PlaneProof.S0345
public import OAI.Computability.BorderVNP.PlaneProof.S0436B
public import OAI.Computability.BorderVNP.PlaneProof.S0475B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeReportBindingReadback

/-! # Returned report words for the native supplemental cell splice

Each original bundle writes its binding record words at the advancing
supplement cursor. The complete traversal keeps them available, together
with their two counters and the same assignment's count and use bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyAllocation CellSparse CellSparse.Packet Packing.BottomReports
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0258 (append_words)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0421B (row_length)

private theorem writer_length (f : Writer.Frame) (rel : ℕ → ℕ) (n : ℕ) : (f.rows rel n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Writer.Frame.rows,ih]

private theorem final_rows (bs : List ReportBundle) (q : LocalReportCursor) :
    (bs.foldl LocalReportCursor.advance q).previousRows = q.previousRows+(bindingRows bs q).length := by
  induction bs generalizing q with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldl_cons,ih,bindingRows,List.length_append]
    simp only [LocalReportCursor.advance,ReportBundle.rows,List.length_append,List.length_singleton,writer_length]
    omega

/-- Contiguous readback across the separate native writes of the listed bundles. -/
private theorem bundle_words {l : ReportLayout} (bs : List ReportBundle) (q : LocalReportCursor)
    (mem : ℕ → ℕ) (resident : ∀ s ∈ bundleWrites l bs q, CellPacket.WordsAt mem s.address s.data) :
    CellPacket.WordsAt mem q.supplement ((bindingRows bs q).flatMap record) := by
  induction bs generalizing q with
  | nil => exact fun i => i.elim0
  | cons b bs ih =>
    rw [bindingRows,List.flatMap_append]
    have head := resident ⟨q.supplement,(b.rows q).flatMap record⟩ (by simp [bundleWrites,ReportBundle.writes])
    have rest := ih (q.advance b) (fun s hs => resident s (List.mem_append_right _ hs))
    apply append_words head
    simpa only [row_length,LocalReportCursor.advance,Nat.add_assoc] using rest

/-- At a given chronological ordinal the global cursors have traversed exactly the
preceding cells of this same assignment. -/
private theorem cell_writes_at {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (i : Fin cs.length) :
    let previous := (cs.take i.val).foldl (fun a c => c.after a) q
    ∀ s ∈ cs[i.val].writes previous, s ∈ cellWrites cs q := by
  induction cs generalizing q with
  | nil => exact i.elim0
  | cons c cs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact fun s hs => List.mem_append_left _ hs
    · intro previous s hs
      apply List.mem_append_right
      exact ih (c.after q) j s hs

/-- Values in the returned physical cell, with its actual record-list and word
counts, the complete list of encoded binding records, and the compact tail. -/
structure ReportCell.BindingReadback {l : ReportLayout} (r : ReportCell l) (q : ReportCursor)
    (mem : ℕ → ℕ) : Prop where
  recordCount : mem (l.counters+2*r.number) = (bindingRows r.bundles (r.localStart q)).length
  wordCount : mem (l.counters+2*r.number+1) = ((bindingRows r.bundles (r.localStart q)).flatMap record).length
  records : CellPacket.WordsAt mem (l.supplement+r.number*l.supplementStride)
    ((bindingRows r.bundles (r.localStart q)).flatMap record)
  width : mem (l.tailWidths+r.number) = r.tailWidth
  bits : CellPacket.WordsAt mem (r.external+r.supplied) (r.bits.map Bool.toNat)

private theorem ReportCell.bindingReadback {l : ReportLayout} (r : ReportCell l) (q : ReportCursor)
    (mem : ℕ → ℕ) (resident : ∀ s ∈ r.writes q, CellPacket.WordsAt mem s.address s.data) :
    r.BindingReadback q mem := by
  let start := r.localStart q
  let finish := r.localEnd q
  let addr := l.supplement+r.number*l.supplementStride
  have count : finish.previousRows = (bindingRows r.bundles start).length := by
    simpa only [finish,ReportCell.localEnd,start,ReportCell.localStart,Nat.zero_add] using
      final_rows r.bundles start
  have words : finish.supplement - addr = ((bindingRows r.bundles start).flatMap record).length := by
    have h := (bundle_fold_fields r.bundles start).2.2.2
    change finish.supplement=addr+supplementWords r.bundles at h
    rw [h,Nat.add_sub_cancel_left,binding_words,supplementWords]
  have size : finish.external-(r.external+r.supplied)=r.tailWidth := by
    rw [show finish.external=r.external+r.supplied+r.tailWidth from r.external_end q,Nat.add_sub_cancel_left]
  have counters := resident ⟨l.counters+2*r.number,[finish.previousRows,finish.supplement-addr]⟩ (by
    simp only [ReportCell.writes,List.mem_append,ReportCell.finalWrites,List.mem_cons]
    exact .inr (.inl rfl))
  have width := resident ⟨l.tailWidths+r.number,[finish.external-(r.external+r.supplied)]⟩ (by
    simp only [ReportCell.writes,List.mem_append,ReportCell.finalWrites,List.mem_cons]
    exact .inr (.inr (.inl rfl)))
  have bits := resident ⟨r.external+r.supplied,r.bits.map Bool.toNat⟩ (by simp [ReportCell.writes,ReportCell.finalWrites])
  refine ⟨?_,?_,?_,?_,bits⟩
  · simpa only [Nat.add_zero,List.getElem_cons_zero,count] using counters ⟨0,(by decide : 0<2)⟩
  · simpa only [List.getElem_cons_succ,List.getElem_cons_zero,words] using counters ⟨1,(by decide : 1<2)⟩
  · exact bundle_words r.bundles start mem (fun s hs => resident s
      (List.mem_append_left _ (List.mem_append_right _ hs)))
  · simpa only [Nat.add_zero,List.getElem_cons_zero,size] using width ⟨0,(by decide : 0<1)⟩

/-- The selected native report return provides all supplemental fields at the
physical global cell number, for every assignment on the actual received cells. -/
theorem assignedReportReturn_bindingReadback {w description : ℕ} {l : ReportLayout}
    {cs : List (ReportCell l)} {q : ReportCursor} {pub : Arg → Word w} {m : Memory w}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    (alloc : ReportAllocation pre post banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (rows : ReportAssignments cs) (i : Fin rows.val.length) :
    let mem := (assignedReportReturnEquiv seed mac s rows).val.2.2
    let previous := (rows.val.take i.val).foldl (fun a c => c.after a) q
    rows.val[i.val].BindingReadback previous (readings mem) := by
  intro mem previous
  let tape := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs tape = rows.val :=
    congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have assigned : ReportAllocation pre post banks l (cellsOfTape cs tape) q := alloc.tape _ _
  rw [same] at assigned
  have image := (assignedReportReturnEquiv_spec seed mac s rows).2
  rw [prepareWrites_image] at image
  apply ReportCell.bindingReadback
  intro z hz
  change CellPacket.WordsAt (readings (assignedReportReturnEquiv seed mac s rows).val.2.2) _ _
  rw [image]
  exact writes_readback _ _ assigned.prepareWrites_pairwise _
    (List.mem_append_left _ (cell_writes_at rows.val q i z hz))

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCompiledGuardedReadback

/-! # Original wires and cube path of the selected signed execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.CoreDirectory

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries
open scoped Classical

variable {D n d blocks b h K s r : ℕ} {P J Param Gadget Hidden : Type} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} (B : CoreDirectory N n d blocks b h K r)
    (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (widths : ∀ j, (B.programs (host j)).birth.work = mult j*(slabs j).stride)
    (hidden : BottomChoices slabs mult ≃ Hidden) (table : Hidden → N.Tables (Entry Param Gadget))
    (x : Ports bits) (pos : TableEntry n b h K s → Gadget)
    {Q : Hidden → Type} (view : ∀ z, B.Passing (table z) x pos ≃ Q z)

/-- Read the original and physical coordinates of a passing result through
the equivalence that presents each passing fiber to its consumer. -/
def ReadsThrough (decode : {u : B.Route s × B.Bank // B.Guard x u} ≃ Sigma Q)
    (v : {u : B.Route s × B.Bank // B.Guard x u}) : Prop :=
  let out := decode v
  B.Reads host slabs mult widths hidden v.val out.1 ((view out.1).symm out.2).val

/-- Changing the presentation of each passing fiber preserves the extracted
hidden bits and the native path in the originating bank. -/
theorem guardedPathEquiv_readsThrough (num : Gadget ↪ ℕ)
    (model : ∀ z, TagModels N B.edgeID B.portID B.programs (table (hidden z)) num
      (carryPred host (birthPredicate slabs mult z)))
    (legal : ∀ t, (B.programs t).birth.Local ∧ (B.programs t).program.Schema ∧ (B.programs t).program.RelativeBoxes)
    (v : {u : B.Route s × B.Bank // B.Guard x u}) :
    B.ReadsThrough host slabs mult widths hidden table x pos view
      ((B.guardedPathEquiv host slabs mult widths num hidden table model legal x pos).trans (Equiv.sigmaCongrRight view)) v := by
  let f := B.guardedPathEquiv host slabs mult widths num hidden table model legal x pos
  change B.Reads host slabs mult widths hidden v.val (f v).1 ((view (f v).1).symm (view (f v).1 (f v).2)).val
  rw [Equiv.symm_apply_apply]
  exact B.guardedPathEquiv_reads host slabs mult widths num hidden table model legal x pos v

end Cube.Physical.NativeAssignments.CoreDirectory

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
local notation3 (prettyPrint := false) "hidden" => W.bottomChoicesEquiv position edges (copies:=copies) slabs (fun _ => rfl)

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

-- Pass the frozen dimensions directly when selecting the named circuit.
local notation3 (prettyPrint := false) "atSeed(" f ")" => f
  (D:=D) (m:=m) (K:=K) (Gadget:=Gadget) (e:=e) (S:=S) (R:=R) (r:=r) (pins:=pins)
  (link:=link) (k:=k) (d:=d) (a:=a) (regs:=regs) (rw:=rw) (ec:=ec) (width:=width) (s:=s)
  (copies:=copies) (T:=T) (header:=header) (work:=work) (order:=order) (ns:=ns) (ne:=ne) (np:=np)
  (F:=F) (cells:=cells)

local notation3 (prettyPrint := false) "B" => atSeed(signedCoreDirectory) plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "terms" => EnrichedTape.tags (D:=D) (m:=m) (K:=K) (E:=E)
  (Gadget:=Gadget) (e:=e) (S:=S) (start:=d+1) (T:=T) (R:=R) (r:=r) (pins:=pins) (link:=link)
  (k:=k) («axes»:=Fintype.card (Cube D)) (gridDepth:=d) (a:=a) (regs:=regs) (rw:=rw) (ec:=ec)
  (width:=width) (s:=s) (copies:=copies) (order:=order) (good:=goodState) p fit W position free count M leaf rfl y hy pos hp.block q
local notation3 (prettyPrint := false) "guards" => signedSewn_wellFormed W position code sites edges ports table C words good seeds key
  (num ∘ pos) G₁ count hp rfl q

attribute [local instance] signedCoreBatchFinite
-- Keep the stored program and its binary count width symbolic during conversion.
attribute [local irreducible] CoreDirectory.ReadsThrough UniversalMachine.programPrefix Nat.clog
local notation3 (prettyPrint := false) "widthAt" => atSeed(signedCore_widths) plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "present" => atSeed(signedCore_passing) plan p fit W position code sites edges ports table
  words good seeds free count y hy pos num hp q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "decode" => atSeed(signedPinnedPaths) plan p fit W position code sites edges ports table
  words good seeds free count y hy pos num hp q cube α ξ calibrated lit hd number gap

local notation3 (prettyPrint := false) "originalBits" => Fin ((fan S)^T) → Fin copies → W.Hidden position

set_option maxHeartbeats 600000 in
/-- The change of presentation from the guarded cell predicate to the passing
subtype of the actual packet on this history. -/
noncomputable abbrev signedCorePassingView (z : originalBits)
    (cubePos : TableEntry cube.pred cube.b cube.h cube.copies cube.width → Gadget)
    (pin : Ports (fun _ : FreeBlock R (GridHosts.tileCount (Fintype.card (Cube D)) d) =>
      GridHosts.inputBlockWidth r (k+1) (Fintype.card (Cube D)) d)) :
    (B).Passing (terms z).tags pin cubePos ≃ (packed).Passing (terms z) pin cubePos :=
  Equiv.cast (present z cubePos pin)

local notation3 (prettyPrint := false) "actualView" => atSeed(signedCorePassingView) plan p fit W position code
  sites edges ports table words good seeds free count y hy pos num hp q cube α ξ calibrated lit hd number gap

/-- The checked presentation fixes the target fiber on the prewired network. -/
private abbrev presentedFiber {A Q : Type} (_ : A ≃ Q) := Q

set_option maxHeartbeats 1600000 in
/-- The inverse counting argument uses the same original hidden cable bits
and the same routed, shared and local path as the physical positive program. -/
theorem signedPinnedPaths_reads
    (cubePos : TableEntry cube.pred cube.b cube.h cube.copies cube.width → Gadget)
    (pin : Ports (fun _ : FreeBlock R (GridHosts.tileCount (Fintype.card (Cube D)) d) =>
      GridHosts.inputBlockWidth r (k+1) (Fintype.card (Cube D)) d))
    (v : {u : (B).Route cube.width × (B).Bank // (B).Guard pin u}) :
    (B).ReadsThrough (D:=D) (P:=FreeBlock R tiles)
      (bits:=fun _ => GridHosts.inputBlockWidth r (k+1) axes d) (N:=net)
      (n:=cube.pred) (d:=BorderVNP.Cube.alphabet α (k+1)) (blocks:=(packed).blocks) (b:=cube.b)
      (h:=cube.h) (K:=cube.copies) (s:=cube.width) (r:=R) (Param:=PairedParameters k s) (Gadget:=Gadget)
      (J:=Fin ((fan S)^T) × (Fin axes → Deck (d+2)))
      (Q:=fun z : originalBits => presentedFiber (actualView z cubePos pin))
      (Hidden:=Fin ((fan S)^T) → Fin copies → W.Hidden position) host slabs (fun _ => copies) widthAt hidden
      (fun z : originalBits => (terms z).tags) pin cubePos (fun z : originalBits => actualView z cubePos pin) (decode cubePos pin) v := by
  unfold signedPinnedPaths signedCorePassingView
  apply CoreDirectory.guardedPathEquiv_readsThrough

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalChosenPinPublication

/-! # Publishing the reached frozen profile after its own physical pin return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit Packing

variable {w k : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {initial : Memory w} {trace out saved} (f : BroadcastFrame)
    (boot : Runs pub mac JointHeader.bootHeader s initial trace out saved) (stable : f.Stable (readings out))
    (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin k → Bool) ≃ Pins.Return pub mac (Function.update out 10 (saved f.dst)) saved)
    (pinChoices : ∀ v, (pins v).val.1.flatMap TeamRAM.Event.choices = List.ofFn v)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub mac s initial)
    (readChoices : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices = List.ofFn v)

include boot stable positive pinChoices readChoices in
/-- Decompose the complete profile run on its selected Boolean pin. The
geometry finishes at exactly the returned RAM and registers, with its
entire clock accounted for before any group or private call. -/
theorem chosenGeometryAfterPin (v : Fin k → Bool) :
    ∃ geo : Returns GeometryAdvice.reconstruct pub mac (pins v).val.2.1 (pins v).val.2.2,
      geo.val.2 = (profile v).val.2 ∧ geo.val.1.flatMap TeamRAM.Event.choices=[] ∧
        traceCost (profile v).val.1 = traceCost trace+2+traceCost (pins v).val.1+traceCost geo.val.1 := by
  obtain ⟨z,m,pre,head,rfl,start,copy⟩ := Runs.seq_iff.mp boot
  obtain ⟨rest,shape,tail⟩ := (evaluation_startup_iff f pinGeometry start copy stable positive).mp (profile v).property
  obtain ⟨r,mem,ps,gs,split,prepare,read⟩ := Runs.seq_iff.mp tail
  let chosen : Pins.Return pub mac (Function.update out 10 (saved f.dst)) saved := ⟨(ps,r,mem),prepare⟩
  obtain ⟨a,ha⟩ := pins.surjective chosen
  have events : (pins a).val.1 = ps := congrArg (fun t => t.val.1) ha
  have exactPin : ps.flatMap TeamRAM.Event.choices = List.ofFn a := events ▸ pinChoices a
  have none : (dispatchPrefix f saved pre head).flatMap TeamRAM.Event.choices = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => List.length_eq_zero_iff.mp
      (Nat.eq_zero_of_le_zero ((dispatchPrefix_effects f start copy).1.choices e he))
  have stream := readChoices v
  rw [shape,split,List.flatMap_append,none,List.nil_append,List.flatMap_append,exactPin] at stream
  have len := congrArg List.length stream
  simp only [List.length_append,List.length_ofFn] at len
  have silent : gs.flatMap TeamRAM.Event.choices = [] := List.length_eq_zero_iff.mp (by omega)
  rw [silent,List.append_nil] at stream
  obtain rfl := List.ofFn_injective stream
  have pair : (pins a).val.2 = (r,mem) := congrArg (fun t => t.val.2) ha
  have actual : Runs pub mac GeometryAdvice.reconstruct (pins a).val.2.1 (pins a).val.2.2 gs
      (profile a).val.2.1 (profile a).val.2.2 := by
    rw [pair]
    exact read
  let geo : Returns GeometryAdvice.reconstruct pub mac (pins a).val.2.1 (pins a).val.2.2 :=
    ⟨(gs,(profile a).val.2),actual⟩
  exact ⟨geo,rfl,silent,(profile_at_pin_return f (start.seq copy) stable positive pins pinChoices profile readChoices a geo).2.2⟩

include boot stable positive pinChoices readChoices in
/-- A fitted placement and publication on the profile's output give the two
actual consecutive stage returns on that pin, with the same intermediate and
final RAM, even before the group scheduler has run. -/
theorem chosenPin_publication (v : Fin k → Bool) {es fs mid placed after published}
    (place : Runs pub mac PrivatePlacement.program (profile v).val.2.1 (profile v).val.2.2 es mid placed)
    (publish : Runs pub mac Directory.ISA.program mid placed fs after published) :
    ∃ epoch : Returns epochPlacement pub mac (pins v).val.2.1 (pins v).val.2.2,
    ∃ dir : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2,
      epoch.val.2=(mid,placed) ∧ dir.val=(fs,after,published) ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧ dir.val.1.flatMap TeamRAM.Event.choices=[] ∧
      traceCost trace+2+traceCost (pins v).val.1+traceCost epoch.val.1+traceCost dir.val.1 =
        traceCost (profile v).val.1+traceCost es+traceCost fs := by
  obtain ⟨geo,endState,silent,cost⟩ := chosenGeometryAfterPin f boot stable positive pins pinChoices profile readChoices v
  have first := geo.property
  change Runs pub mac GeometryAdvice.reconstruct _ _ geo.val.1 (geo.val.2).1 (geo.val.2).2 at first
  rw [endState] at first
  let epoch : Returns epochPlacement pub mac (pins v).val.2.1 (pins v).val.2.2 :=
    ⟨(geo.val.1++es,mid,placed),first.seq place⟩
  have ep : es.flatMap TeamRAM.Event.choices=[] := List.flatMap_eq_nil_iff.mpr fun a ha => (place.unsigned_events (by decide) a ha).1
  have de : fs.flatMap TeamRAM.Event.choices=[] := List.flatMap_eq_nil_iff.mpr fun a ha => (publish.unsigned_events (by decide) a ha).1
  refine ⟨epoch,⟨(fs,after,published),publish⟩,rfl,rfl,?_,de,?_⟩
  · change (geo.val.1++es).flatMap TeamRAM.Event.choices=[]
    simp only [List.flatMap_append,silent,ep,List.nil_append]
  · change _ + traceCost (geo.val.1++es) + traceCost fs = _
    rw [Transmission.cost_append,cost]
    omega

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorReportMatrices

/-! # Finite field matrices of native report returns

Flattening the actual chronological guesses bijects the report preparer's
returning histories with the tapes of the declared length. Splitting at the
owned-cell boundaries gives one bit-major field matrix per cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM TeamRAM
open TaskReadback (ReportTape Matrices)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0429B (rebit_inputs bits_rebit)

variable {w : ℕ} {pub : Arg → Word w} {m : Memory w} {l : Layout} {rows : List Row}
variable (start : Start pub m l rows) (mac : TeamOpcode.Macros w 8) (s : Bank w)
local notation "Hist" => Returns prepareReports pub mac s m

include start

private theorem cover (x : Hist) :
    let bs := x.val.1.flatMap Event.choices
    bs.length = capacity rows ∧ TraceOK x.val.1 bs x.val.1.length ∧
      traceCost x.val.1 ≤ setup.slots+ticks rows ∧ readings x.val.2.2 = image l (rebit rows bs) (readings m) :=
  prepare_cover pub mac s m l rows start.ptr start.seed start.frame start.control start.endHeaders
    start.headers start.rooms start.apart x.property

/-- Recover the chronological report guesses from a native return. Their length
is fixed by the owned-cell headers, including when the directory is empty. -/
def Start.returnTape (x : Hist) : ReportTape rows := ⟨_,(cover start mac s x).1⟩

private theorem bijective : Function.Bijective (start.returnTape mac s) := by
  constructor
  · intro x y eq
    obtain ⟨trace,bank,mem⟩ := prepare_unique x.property y.property (congrArg Subtype.val eq)
    exact Subtype.ext (Prod.ext trace (Prod.ext bank mem))
  · intro tape
    have len := rebit_length rows tape.val
    have input := rebit_inputs l l.headers rows (readings m) tape.val tape.property.symm.le
      start.headers start.rooms start.apart
    obtain ⟨es,t,mt,run,tr,_,_⟩ := prepare_run pub mac s m l (rebit rows tape.val)
      start.ptr (len ▸ start.seed) start.frame start.control (len ▸ start.endHeaders) input
    refine ⟨⟨(es,t,mt),run⟩,Subtype.ext ?_⟩
    change es.flatMap Event.choices = tape.val
    rw [tr.2.1,bits_rebit,List.take_of_length_le tape.property.le]

/-- Each tape of the physical length gives exactly one complete native return. -/
noncomputable def Start.tapeEquiv : ReportTape rows ≃ Hist :=
  (Equiv.ofBijective _ (bijective start mac s)).symm

variable (F : Type*) [Fintype F] (fields : l.scalars=Fintype.card F)

include fields

/-- Every owned header reserves all binary places of all the field labels. -/
theorem Start.bit_length (i : Fin rows.length) : rows[i].bits.length=l.digits*Fintype.card F := by
  simpa only [fields,Nat.mul_comm] using (start.rooms i).2.2.2.2

/-- All complete native returns, indexed by a bit-major field matrix at every
owned global cell. The return contains the chronological events, final bank
and final memory. -/
noncomputable def Start.matrixEquiv : Matrices F l.digits rows ≃ Hist :=
  (TaskReadback.matrixEquiv F l.digits rows (start.bit_length F fields)).trans (start.tapeEquiv mac s)

/-- The trace has exactly the matrix tape's choices, positive signs and the
native time bound. The output memory is the full chronological write image. -/
theorem Start.matrixEquiv_spec (c : Matrices F l.digits rows) :
    let x := start.matrixEquiv mac s F fields c
    let bs := (TaskReadback.matrixEquiv F l.digits rows (start.bit_length F fields) c).val
    TraceOK x.val.1 bs x.val.1.length ∧ traceCost x.val.1 ≤ setup.slots+ticks rows ∧
      readings x.val.2.2 = image l (rebit rows bs) (readings m) := by
  intro x bs
  have tape := (start.tapeEquiv mac s).symm_apply_apply
    (TaskReadback.matrixEquiv F l.digits rows (start.bit_length F fields) c)
  have eq : x.val.1.flatMap Event.choices = bs := congrArg Subtype.val tape
  simpa only [eq] using (cover start mac s x).2

/-- Read the matrix of any genuine report return directly from its own events,
in the chronological owned-row order seen by the field evaluator. -/
theorem Start.matrixEquiv_recover (x : Hist) (i : Fin rows.length) :
    ((rebit rows (x.val.1.flatMap Event.choices))[i.val]'(by simp)).bits =
      FiniteScalarRounds.stream F ((start.matrixEquiv mac s F fields).symm x i) := by
  let c := (start.matrixEquiv mac s F fields).symm x
  have eq := (start.matrixEquiv_spec mac s F fields c).1.2.1
  simp only [c,Equiv.apply_symm_apply] at eq
  simp only [eq]
  exact TaskReadback.matrixEquiv_read ..

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end
