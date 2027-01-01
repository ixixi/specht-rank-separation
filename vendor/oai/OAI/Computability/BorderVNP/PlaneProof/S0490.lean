module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0484B
public import OAI.Computability.BorderVNP.PlaneProof.S0477
public import OAI.Computability.BorderVNP.PlaneProof.S0473B
public import OAI.Computability.BorderVNP.PlaneProof.S0453
public import OAI.Computability.BorderVNP.PlaneProof.S0188
public import OAI.Computability.BorderVNP.PlaneProof.S0435
public import OAI.Computability.BorderVNP.PlaneProof.S0483
public import OAI.Computability.BorderVNP.PlaneProof.S0371

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPinnedPacketRow

/-! # Physical subtotals of the original packet decoded by the signed private guard -/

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
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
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

local notation3 (prettyPrint := false) "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q

local notation3 (prettyPrint := false) "atRowSeed(" f ")" => f
  (D:=D) (m:=m) (K:=K) (Gadget:=Gadget) (e:=e) (S:=S) (R:=R) (r:=r) (pins:=pins)
  (link:=link) (k:=k) (d:=d) (a:=a) (regs:=regs) (rw:=rw) (ec:=ec) (width:=width) (s:=s)
  (copies:=copies) (T:=T) (header:=header) (work:=work) (order:=order) (ns:=ns) (ne:=ne) (np:=np)
  (F:=F) (cells:=cells)

local notation3 (prettyPrint := false) "B" => atRowSeed(signedCoreDirectory) plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "terms" => EnrichedTape.tags p fit W position free count M leaf rfl y hy pos hp.block q

attribute [local instance] signedCoreBatchFinite
attribute [local irreducible] UniversalMachine.programPrefix Nat.clog

open BorderVNP.Cube BorderVNP.ParseTable

local notation3 (prettyPrint := false) "packets" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap
local notation3 (prettyPrint := false) "numbers" => SewnTape.teamNumber (fan S) T copies R count
local notation3 (prettyPrint := false) "widthAt" => atRowSeed(signedCore_widths) plan p fit W position code sites edges ports table
  words good seeds free count pos num hp q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "recovered" => (B).recoveredRow (N := net) (s := cube.width)
  host slabs (fun _ => copies) widthAt hidden (fun z => terms z)


include y hy in
/-- Physical unary and scalar rows from the untouched bank and route. The
original polynomial's coefficient interpretation and numbering are explicit. -/
noncomputable def signedRawPacketRow {U : ℕ}
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (scalar : Gadget ≃ Fin U)
    (cubePos : TableEntry cube.pred cube.b cube.h cube.copies cube.width → Gadget)
    (bank : Ports (fun _ : FreeBlock R tiles => GridHosts.inputBlockWidth r (k+1) axes d))
    (v : (B).Route cube.width × (B).Bank) : Fin (R+1) → Fin (Branch.parameterCount (2*(k+1)) k s+U) → ℕ :=
  recovered bank cubePos (packed).label numbers (numberedLabelEquiv ord k s) scalar v

/-- The physical owner computes the source row of exactly the term selected by
the guarded interpreter. Both the hidden cable digits and the routed cube words
are read from this return, before summing over the processing teams. -/
theorem signedPinnedPaths_nativeRow {Pin : Type} {U : ℕ}
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (scalar : Gadget ≃ Fin U)
    (cubePos : TableEntry cube.pred cube.b cube.h cube.copies cube.width → Gadget)
    (pin : Pin → Ports (fun _ : FreeBlock R tiles => GridHosts.inputBlockWidth r (k+1) axes d))
    (i : Pin) (v : {u : (B).Route cube.width × (B).Bank // (B).Guard (pin i) u}) :
    let out := atRowSeed(signedPinnedPaths) plan p fit W position code sites edges ports table words good seeds free count y hy pos num
      hp q cube α ξ calibrated lit hd number gap cubePos (pin i) v
    recovered (pin i) cubePos (packed).label numbers (numberedLabelEquiv ord k s) scalar v.val =
      (packed).nativeRow (terms out.1) (pin i) cubePos out.2 numbers (numberedLabelEquiv ord k s) scalar := by
  intro out
  have info := atRowSeed(signedPinnedPaths_reads) plan p fit W position code sites edges ports table words good seeds free
    count y hy pos num hp q cube α ξ calibrated lit hd number gap cubePos (pin i) v
  have fibers := atRowSeed(signedCore_passing) plan p fit W position code sites edges ports table words good seeds free
    count y hy pos num hp q cube α ξ calibrated lit hd number gap out.1 cubePos (pin i)
  have place := atRowSeed(signedCore_packetView) plan p fit W position code sites edges ports table words good seeds free
    count pos num hp q cube α ξ calibrated lit hd number gap
  exact (B).recoveredRow_on_packet host slabs (fun _ => copies) widthAt hidden (fun z => terms z)
    (pin i) cubePos (packed).label numbers (numberedLabelEquiv ord k s) scalar v.val (packed) place
    out.1 out.2 fibers info

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorReportMatrixReadback

/-! # Physical readback of the finite report matrices

At each owned global cell the returned memory contains the common report
length, two cleared supplemental counters, and one bit for every field label
and binary place. Later owned rows write disjoint physical locations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator TeamRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0429B (shape)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0284 (reportBits_eq)

private theorem image_readback_at (l : Layout) (rows : List Row) (mem : ℕ → ℕ) (i : Fin rows.length)
    (sep : rows[i].Separated l)
    (later : ∀ j : Fin rows.length, i < j → ∀ a, ¬ rows[i].Outside l a → rows[j].Outside l a) :
    let mt := image l rows mem
    let r := rows[i]
    mt (l.tails+r.number) = r.bits.length ∧ mt (l.counters+2*r.number) = 0 ∧
      mt (l.counters+2*r.number+1) = 0 ∧ ∀ k : Fin r.bits.length, mt (r.start+k.val) = r.bits[k].toNat := by
  have split : rows.take i.val ++ rows[i.val] :: rows.drop (i.val+1) = rows := by
    rw [List.getElem_cons_drop i.isLt,List.take_append_drop]
  have endAt := final_readback l (rows.take i.val) (rows.drop (i.val+1)) rows[i.val] mem sep
  rw [split] at endAt
  apply endAt
  intro z hz a h
  obtain ⟨j,rfl⟩ := List.get_of_mem hz
  have lim := j.isLt.trans_eq (show (rows.drop (i.val+1)).length = rows.length-(i.val+1) by simp)
  let k : Fin rows.length := ⟨i.val+1+j.val,by omega⟩
  have lt : i < k := by change i.val < i.val+1+j.val; omega
  simpa only [List.get_eq_getElem,List.getElem_drop,Fin.getElem_fin,k,Fin.val_mk] using later k lt a h

private theorem Row.SameShape.outside {r s : Row} (same : r.SameShape s) (l : Layout) (a : ℕ) :
    r.Outside l a ↔ s.Outside l a := by
  obtain ⟨number,base,canonical,length⟩ := same
  simp only [Row.Outside,Row.start,number,base,canonical,length]

private theorem Row.SameShape.separated {r s : Row} (same : r.SameShape s) (l : Layout) :
    r.Separated l ↔ s.Separated l := by
  obtain ⟨number,base,canonical,length⟩ := same
  simp only [Row.Separated,Row.start,number,base,canonical,length]

private theorem stream_at {F : Type*} [Fintype F] {d : ℕ} (c : FiniteScalarRounds.Index F → Fin d → Bool)
    (v : FiniteScalarRounds.Index F) (k : Fin d) :
    (FiniteScalarRounds.stream F c)[(finProdFinEquiv (k,v)).val]'(by
      rw [FiniteScalarRounds.stream_length]; exact (finProdFinEquiv (k,v)).isLt) = c v k := by
  have stream : FiniteScalarRounds.stream F c = List.ofFn fun j : Fin (d*Fintype.card F) =>
      c (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1 := reportBits_eq c
  simp only [stream,List.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply]

variable {w : ℕ} {pub : Arg → Word w} {m : Memory w} {l : Layout} {rows : List Row}

/-- An arbitrary real return preserves every address outside the public row
footprints. Report guesses can alter the words inside each footprint only. -/
theorem Start.output_outside (start : Start pub m l rows) {mac : TeamOpcode.Macros w 8} {s : Bank w}
    (x : Returns prepareReports pub mac s m) (a : ℕ) (outside : ∀ i : Fin rows.length, rows[i].Outside l a) :
    readings x.val.2.2 a = readings m a := by
  let tape := start.returnTape mac s x
  have result := prepare_cover pub mac s m l rows start.ptr start.seed start.frame start.control
    start.endHeaders start.headers start.rooms start.apart x.property
  rw [result.2.2.2]
  apply image_outside
  intro r hr
  obtain ⟨j,rfl⟩ := List.get_of_mem hr
  let i := Fin.cast (rebit_length rows tape.val) j
  exact ((shape rows tape.val tape.property.symm.le i).outside l a).mp (outside i)

/-- The actual output bank of a matrix-indexed return, at the exact physical
addresses belonging to the selected owned cell. The separation hypotheses
concern only the addresses and lengths in the original public rows. -/
theorem Start.matrixEquiv_readback (start : Start pub m l rows) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (F : Type*) [Fintype F] (fields : l.scalars=Fintype.card F) (c : TaskReadback.Matrices F l.digits rows)
    (i : Fin rows.length) (sep : rows[i].Separated l)
    (later : ∀ j : Fin rows.length, i < j → ∀ a, ¬ rows[i].Outside l a → rows[j].Outside l a) :
    let mt := readings (start.matrixEquiv mac s F fields c).val.2.2
    let r := rows[i]
    mt (l.tails+r.number) = l.digits*Fintype.card F ∧ mt (l.counters+2*r.number) = 0 ∧
      mt (l.counters+2*r.number+1) = 0 ∧ ∀ v k, mt (r.start+(finProdFinEquiv (k,v)).val) = (c i v k).toNat := by
  let tape := TaskReadback.matrixEquiv F l.digits rows (start.bit_length F fields) c
  let fresh := rebit rows tape.val
  have len : fresh.length = rows.length := rebit_length ..
  let idx := Fin.cast len.symm i
  have same (j : Fin rows.length) := shape rows tape.val tape.property.symm.le j
  have head : rows[i].SameShape fresh[idx] := same i
  have separated := (head.separated l).mp sep
  have later' (j : Fin fresh.length) (lt : idx < j) (a : ℕ) (h : ¬ fresh[idx].Outside l a) : fresh[j].Outside l a :=
    ((same (Fin.cast len j)).outside l a).mp (later (Fin.cast len j) lt a (fun old => h ((head.outside l a).mp old)))
  have read := image_readback_at l fresh (readings m) idx separated later'
  have bits : fresh[idx].bits = FiniteScalarRounds.stream F (c i) :=
    TaskReadback.matrixEquiv_read F l.digits rows (start.bit_length F fields) c i
  intro mt r
  have output : mt = image l fresh (readings m) := (start.matrixEquiv_spec mac s F fields c).2.2
  rw [output]
  change image l fresh (readings m) (l.tails+rows[i].number) = _ ∧ _
  have num : r.number = fresh[idx].number := head.1
  have beg : r.start = fresh[idx].start := congrArg₂ Nat.add head.2.1 head.2.2.1
  refine ⟨(congrArg (fun n => image l fresh (readings m) (l.tails+n)) num).trans
    (read.1.trans (head.2.2.2.symm.trans (start.bit_length F fields i))),?_,?_,?_⟩
  · rw [num]; exact read.2.1
  · rw [num]; exact read.2.2.1
  · intro v k
    let j := finProdFinEquiv (k,v)
    have size : j.val < fresh[idx].bits.length := by rw [bits,FiniteScalarRounds.stream_length]; exact j.isLt
    have bit := read.2.2.2 ⟨j.val,size⟩
    rw [beg,bit]
    have value := congrArg (fun bs : List Bool => bs[j.val]?) bits
    rw [List.getElem?_eq_getElem size,List.getElem?_eq_getElem (by rw [FiniteScalarRounds.stream_length]; exact j.isLt)] at value
    exact congrArg Bool.toNat ((Option.some.inj value).trans (stream_at (c i) v k))

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedReportPacketMemory

/-! # The published original cell packet at each actual signed report return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation DiagonalTallyCellReports
open CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source

variable {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : RoutingISA.Bank w}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}

/-- A public packet occupies the same addresses in any later RAM that
preserves its ordinary and reserved descriptor interval. -/
theorem CellMemory.at_checkpoint {O : Type} {cell : Placed O} {geometry last lo hi : ℕ}
    {old newMem : ℕ → ℕ} (memory : CellMemory cell geometry last old)
    (descriptors : lo≤cell.descriptorBase ∧ last≤hi)
    (words : lo≤cell.publicBase ∧ cell.publicBase+((Supplement.prefixParts cell).flatMap Part.publicBuffer).length≤hi)
    (geom : lo≤geometry ∧ geometry+(fieldList record cell.rows++fieldList vector cell.reports).length≤hi)
    (keep : ∀ addr, lo≤addr → addr<hi → newMem addr=old addr) :
    CellMemory cell geometry last newMem := by
  have retain (a : ℕ) (xs : List ℕ) (h₁ : lo≤a) (h₂ : a+xs.length≤hi) (stored : WordsAt old a xs) :
      WordsAt newMem a xs := by
    intro i
    exact (keep (a+i.val) (h₁.trans (Nat.le_add_right ..)) ((Nat.add_lt_add_left i.isLt a).trans_le h₂)).trans (stored i)
  have limits := memory.endAddress
  refine ⟨retain _ _ descriptors.1 (by have := descriptors.2; omega) memory.prefixDescriptors,
    retain _ _ words.1 words.2 memory.prefixWords,retain _ _ geom.1 geom.2 memory.geometry,?_,?_,limits⟩
  · apply (keep _ geom.1 ?_).trans memory.count
    have endAt := geom.2
    simp only [List.length_append,fieldList,List.length_cons] at endAt
    omega
  · apply retain _ _ (descriptors.1.trans (Nat.le_add_right ..)) _ memory.tail
    change cell.descriptorBase+(CellPacket.descriptors (Supplement.prefixChunks cell)).length+12≤hi
    exact limits ▸ descriptors.2


/-- Reading the original published packet through the count/use guesser gives
the same descriptor, public payload, geometry count and four reserved triples.
The proof applies to every native report return, including arbitrary count guesses. -/
theorem CellMemory.report_return {O : Type} {cell : Placed O} {geometry last lo hi : ℕ}
    (memory : CellMemory cell geometry last (readings m))
    (allocation : ReportAllocation pre post banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (r : Returns prepareCellReports pub mac s m)
    (envelope : l.frame+35<lo ∧ hi≤banks.bankStart)
    (descriptors : lo≤cell.descriptorBase ∧ last≤hi)
    (words : lo≤cell.publicBase ∧ cell.publicBase+((Supplement.prefixParts cell).flatMap Part.publicBuffer).length≤hi)
    (geom : lo≤geometry ∧ geometry+(fieldList record cell.rows++fieldList vector cell.reports).length≤hi) :
    CellMemory cell geometry last (readings r.val.2.2) := by
  let equiv := reportReturnEquiv seed mac s
  let tape := equiv.symm r
  have image := (reportReturnEquiv_spec seed mac s tape).2.2
  rw [show reportReturnEquiv seed mac s tape=r from equiv.apply_symm_apply r,prepareWrites_image] at image
  have keep (addr : ℕ) (lower : lo≤addr) (upper : addr<hi) : readings r.val.2.2 addr=readings m addr := by
    rw [image]
    exact (allocation.tape _ _).prepare_geometry_word _ addr (upper.trans_le envelope.2) (by have := envelope.1; omega)
  exact memory.at_checkpoint descriptors words geom keep

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedOpaqueReportRetention

/-! # Received original descriptions survive arbitrary signed report choices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation CellPacket CellSparse CellSparse.Packet.Source

variable {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}

/-- Every report store is disjoint from an original descriptor byte following
the sampled tail in the receiving cell. The allocation places every other
cell's stores in its own stride; a cell without a report also satisfies this. -/
theorem ReportAllocation.opaque_word (alloc : ReportAllocation pre post banks l cs q)
    (c : Fin banks.cells) (start : ℕ) (j : ℕ) (room : start+j<banks.stride)
    (reserved : ∀ row∈cs, row.number=c.val → row.supplied+row.tailWidth ≤ start) :
    ∀ z∈prepareWrites cs q, banks.bank c.val+start+j<z.address ∨ z.address+z.data.length≤banks.bank c.val+start+j := by
  have lim := Nat.mul_le_mul_right banks.stride c.isLt
  rw [Nat.succ_mul] at lim
  have before := alloc.bankBefore
  have loc : banks.bank c.val+start+j<pre.start := by dsimp only [CellBanks.Layout.bank]; omega
  have frame := alloc.frameBefore
  have mid : pre.start≤pre.limit := by rw [pre.footprint]; omega
  have packed : post.start≤post.packed ∧ post.packed≤post.refs ∧ post.refs≤post.descriptors := by
    simp only [AfterTasks.descriptors,AfterTasks.refs,AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]
    omega
  intro z hz
  rw [prepareWrites,List.mem_append] at hz
  rcases hz with body|last
  · rcases cellWrites_range cs q z body with stream|⟨other,ho,hc⟩
    · simp only [cursorRange,ReportWrite.within,alloc.initial] at stream
      left
      have := alloc.preBefore
      omega
    · rcases hc with supp|counters|width|tail
      · left
        have bound := supp.1
        rw [alloc.supplement] at bound
        simp only [BeforeTasks.supplement,BeforeTasks.tailWidths] at bound
        omega
      · left
        have bound := counters.1
        rw [alloc.counters] at bound
        simp only [BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths] at bound
        omega
      · left
        have bound := width.1
        rw [alloc.widths] at bound
        change pre.start+other.number≤z.address at bound
        omega
      · obtain ⟨left,right⟩ := tail
        obtain ⟨addr,size⟩ := alloc.receiving other ho
        rcases lt_trichotomy other.number c.val with early|same|later
        · have ord := Nat.mul_le_mul_right banks.stride early
          rw [Nat.succ_mul] at ord
          simp only [CellBanks.Layout.bank] at addr ⊢
          right; omega
        · have tailLength := reserved other ho same
          rw [same] at addr
          right; omega
        · have ord := Nat.mul_le_mul_right banks.stride later
          rw [Nat.succ_mul] at ord
          simp only [CellBanks.Layout.bank] at addr ⊢
          left; omega
  · obtain rfl := List.mem_singleton.mp last
    right
    change l.frame+35+1≤banks.bank c.val+start+j
    simp only [CellBanks.Layout.bank]
    omega

/-- Every actual returning count/use history retains the opaque verifier
header and body already delivered into this receiver's bank. -/
theorem returned_opaque {w description packet : ℕ} {pub : Arg → Word w} {m : Memory w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub m cs q description) (r : Returns prepareCellReports pub mac s m)
    (c : Fin banks.cells) (start head : ℕ) (fs : List Factor)
    (room : start+packet≤banks.stride)
    (tail : ∀ row∈cs, row.number=c.val → row.supplied+row.tailWidth ≤ start)
    (delivered : Delivered (description:=packet) (readings m) (banks.bank c.val+start) head fs) :
    Delivered (description:=packet) (readings r.val.2.2) (banks.bank c.val+start) head fs := by
  let equiv := assignedReportReturnEquiv seed mac s
  let rows := equiv.symm r
  let bits := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs bits=rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have actual : ReportAllocation pre post banks l rows.val q := same ▸ alloc.tape _ _
  have tailsFit (row : ReportCell l) (member : row ∈ rows.val) (number : row.number=c.val) : row.supplied+row.tailWidth ≤ start := by
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp member
    let i : Fin cs.length := Fin.cast rows.length j
    have eqn := rows.row_eq i
    have hn := congrArg ReportCell.number eqn
    have hw := congrArg ReportCell.supplied eqn
    have ht := congrArg ReportCell.tailWidth eqn
    simp only [ReportCell.withTape_tailWidth] at ht
    exact (congrArg₂ Nat.add hw ht).le.trans (tail cs[i.val] (List.getElem_mem _) (hn.symm.trans number))
  have image := (assignedReportReturnEquiv_spec seed mac s rows).2
  rw [show assignedReportReturnEquiv seed mac s rows=r from equiv.apply_symm_apply r,prepareWrites_image] at image
  intro j used
  rw [image]
  exact (writes_outside _ _ _ (actual.opaque_word c start j.val (by have := j.isLt; omega) tailsFit)).trans (delivered j used)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedOpaquePointerRange

/-! # The stored original-description pointer and its two protected native source regions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.PrivatePlacement

open scoped Classical

/-- The occupied prefix ending at this real original lies in the complete
description allocation of its own receiving cell. -/
theorem prefixCounts_entry {C J : ℕ} (actual : Fin J → Fin C) (old : ℕ → ℕ)
    (owners : ∀ i, old i.val=(actual i).val) (desc : ℕ) (i : Fin J) :
    prefixCounts old desc i.val (actual i).val + desc ≤
      ∑ j : Fin J, if actual j=actual i then desc else 0 := by
  let x := fun j => if old j=(actual i).val then desc else 0
  have finish : prefixCounts old desc i.val (actual i).val + desc = ∑ j ∈ Finset.range (i.val+1), x j := by
    rw [Finset.sum_range_succ]
    simp only [prefixCounts,x,owners i,ite_true]
  have whole : (∑ j ∈ Finset.range J, x j) = ∑ j : Fin J, if actual j=actual i then desc else 0 := by
    rw [←Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by simp only [x,owners j,Fin.val_inj]
  rw [finish,←whole]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono i.isLt) (fun _ _ _ => Nat.zero_le _)

end RoutingISA.PrivatePlacement

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Packing Packing.Inherited CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork RoutingISA

variable {σ Orig Port : Type} [Fintype σ] [Fintype Port]
    {s m n d k w entries D : ℕ} {bits : Port → ℕ} (a : SignedTaskArena.Layout)
    (F : Fields s m n a.cube.cells d k w σ) (boxes : Fin s → List (Source.Box Orig)) (entry : Fin entries → Fin s)
    (N : Network D Port bits) (cell : N.Site → Fin a.cube.cells) (state : N.Site → Site)
    (sites : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : Port ↪ Fin n)
    (x : σ → Bool) (physical : Represents N cell (fun v => (state v).size) sites edge port F x)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^w)
    (host : Fin entries → N.Site) (hosts : ∀ i, entry i=sites (host i))
    (old : ℕ → ℕ) (owners : ∀ i, old i.val=(cell (host i)).val)

include physical sizeFit hosts owners in
/-- The genuine original-description address lies beyond the actual supplied
region and every bit of a returning report's reserved tail, while the whole
allocated description stays inside this same physical cell stride. -/
theorem pointer_report_gap (gap desc gadgets digits : ℕ)
    (wordFit : a.cube.stop < 2^w)
    (capacity : ∀ c, suppliedSize N cell c + gap +
      (∑ j : Fin entries, if cell (host j)=c then desc else 0) ≤ a.cube.cellStride)
    (i : Fin entries) :
    let slot := value (fun j => (frame F boxes entry a.cube.cellBank a.cube.cellStride gap desc gadgets digits).eval x (.inr i,j))
    let c := cell (host i)
    let bank := a.cube.cellBank+a.cube.cellStride*c.val
    (∀ tail ≤ gap, bank+suppliedSize N cell c+tail ≤ slot) ∧ slot+desc ≤ bank+a.cube.cellStride ∧
      slot=bank+suppliedSize N cell c+gap+PrivatePlacement.prefixCounts old desc i.val c.val := by
  intro slot c bank
  let who := fun j : Fin entries => cell (host j)
  let head := a.cube.cellBank+a.cube.cellStride*c.val+suppliedSize N cell c+gap
  let prior := PrivatePlacement.prefixCounts old desc i.val c.val
  have bnd : prior+desc ≤ ∑ j, if who j=c then desc else 0 := PrivatePlacement.prefixCounts_entry who old owners desc i
  have cap := capacity c
  change suppliedSize N cell c+gap+(∑ j, if who j=c then desc else 0) ≤ a.cube.cellStride at cap
  have last := Nat.mul_le_mul_right a.cube.cellStride c.isLt
  rw [Nat.succ_mul,Nat.mul_comm c.val a.cube.cellStride] at last
  have ending : head+prior+desc ≤ a.cube.stop := by
    change _ ≤ a.cube.cellBank+a.cube.cells*a.cube.cellStride
    dsimp only [head]
    omega
  have byCell (b : Fin a.cube.cells) : (∑ j, if cell (host j)=b then desc else 0) < 2^w := by
    have h := capacity b
    have stride := (Nat.le_mul_of_pos_left a.cube.cellStride (Nat.zero_lt_of_lt c.isLt)).trans
      (Nat.le_add_left (a.cube.cells*a.cube.cellStride) a.cube.cellBank)
    change a.cube.cellBank+a.cube.cells*a.cube.cellStride < _ at wordFit
    omega
  have limit : head+prior < 2^w := ((Nat.le_add_right _ desc).trans ending).trans_lt wordFit
  have eqn : slot = head+prior := pointer_read F boxes entry a.cube.cellBank a.cube.cellStride gap desc gadgets digits
    N cell state sites edge port x physical sizeFit host hosts old owners (by omega) byCell i limit
  rw [eqn]
  refine ⟨fun tail le => ?_,?_,rfl⟩
  · change bank+suppliedSize N cell c+tail ≤ bank+suppliedSize N cell c+gap+prior
    omega
  · change bank+suppliedSize N cell c+gap+prior+desc ≤ bank+a.cube.cellStride
    omega

include physical sizeFit hosts owners in
/-- The actual frozen scalar-field producer places every opaque pointer and
its whole allocated description before the sparse external writer. Its source
range is disjoint from the marker and new merged-count control words. Only
the descriptions owned by each cell enter its stride inequality. -/
theorem pointer_bank (frameBase ctl gap desc gadgets digits : ℕ) (safe : a.SparsePlacement frameBase ctl)
    (wordFit : a.cube.stop < 2^w)
    (capacity : ∀ c, suppliedSize N cell c + gap +
      (∑ j : Fin entries, if cell (host j)=c then desc else 0) ≤ a.cube.cellStride)
    (i : Fin entries) :
    let slot := value (fun j => (frame F boxes entry a.cube.cellBank a.cube.cellStride gap desc gadgets digits).eval x (.inr i,j))
    a.cube.cellBank ≤ slot ∧ slot+desc ≤ a.fragments.external ∧
      ∀ addr ≥ slot, addr ≠ frameBase+90 ∧ addr ≠ ctl+29 := by
  intro slot
  let c := cell (host i)
  let bank := a.cube.cellBank+a.cube.cellStride*c.val
  have inside := pointer_report_gap a F boxes entry N cell state sites edge port x physical sizeFit host hosts old owners
    gap desc gadgets digits wordFit capacity i
  have last := Nat.mul_le_mul_right a.cube.cellStride c.isLt
  rw [Nat.succ_mul,Nat.mul_comm c.val a.cube.cellStride] at last
  have bankEnd : bank+a.cube.cellStride ≤ a.cube.stop := by
    change a.cube.cellBank+a.cube.cellStride*c.val+a.cube.cellStride ≤ a.cube.cellBank+a.cube.cells*a.cube.cellStride
    omega
  have ending : slot+desc ≤ a.cube.stop := inside.2.1.trans bankEnd
  have st := (a.sparse_order safe.cells).2.1
  have external : a.fragments.start ≤ a.fragments.external := by
    unfold FragmentArena.Layout.external FragmentArena.Layout.cursors FragmentArena.Layout.triples FragmentArena.Layout.pairs FragmentArena.Layout.quads
    omega
  have low : a.cube.cellBank ≤ slot := by
    have keep := inside.1 0 (Nat.zero_le gap)
    change bank+suppliedSize N cell c+0 ≤ slot at keep
    dsimp only [bank] at keep
    omega
  exact ⟨low,ending.trans (st.trans external),fun addr below => by
    have before := safe.beforeControl
    have after := safe.beforeBank
    omega⟩

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI

end
