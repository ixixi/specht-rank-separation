module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0483
public import OAI.Computability.BorderVNP.PlaneProof.S0498
public import OAI.Computability.BorderVNP.PlaneProof.S0496B
public import OAI.Computability.BorderVNP.PlaneProof.S0469
public import OAI.Computability.BorderVNP.PlaneProof.S0452B
public import OAI.Computability.BorderVNP.PlaneProof.S0378
public import OAI.Computability.BorderVNP.PlaneProof.S0441B
public import OAI.Computability.BorderVNP.PlaneProof.S0391
public import OAI.Computability.BorderVNP.PlaneProof.S0339
public import OAI.Computability.BorderVNP.PlaneProof.S0476B
public import OAI.Computability.BorderVNP.PlaneProof.S0486
public import OAI.Computability.BorderVNP.PlaneProof.S0498B
public import OAI.Computability.BorderVNP.PlaneProof.S0497B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockProducedHeader

/-! # Control and width words retained by the actual supplemental writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellPacket CellSparse CellPacket.Supplement.Batch TypedTaskBuilder

variable {w : ℕ} {Site : Type} (l : CellControlRows.Layout) (raw : ℕ → ℕ) (p : ℕ → Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List Record) (m : Memory w) (room : l.toLayout.Room raw w)
    (span : ∀ c < l.cells, raw (l.sorted+l.padded+(l.stops+c))-raw (l.sorted+l.padded+c)-1=3*((p c).parts.length+3))

include room span

set_option quotPrecheck false

local notation "count" => l.before raw l.cells
local notation "owned" => produced l raw p geom extra
local notation "patched" => written m (fun j => (owned j).cell) count

/-- The native prepass and exterior encoder both load their actual public
controls and the published owned count. The occupied-count word written by
the earlier fragment emitter is outside this list of scalar inputs. -/
theorem produced_headers (a : SignedTaskArena.Layout) (fields : l.toLayout.Fields raw)
    (image : readings m=l.toLayout.published raw) (width : raw (l.frame+30)=w)
    (table : l.tasks=(a.tasks 0 0 0 0).tasks) (four : l.four=a.before.four)
    (controller : ∀ k ∈ [11,17,31,32,34,35,36], raw (l.control+k)=a.controls k)
    (frameLow : l.frame+112 ≤ l.sorted ∧ l.frame+112 ≤ l.merged)
    (controlLo : l.frame+112 ≤ l.control) (controlHi : l.control+37 ≤ l.calls ∧ l.control+37 ≤ l.tasks)
    (ctrlSorted : l.control+37 ≤ l.sorted ∨ l.sorted+l.padded ≤ l.control)
    (ctrlMerged : l.control+37 ≤ l.merged ∨ l.merged+l.cells ≤ l.control) :
    let sl := SparseExterior.batchLayout a l.frame l.control count
    readings m (l.frame+92)=l.control ∧ readings m (l.frame+89)=sl.tasks ∧ readings m (l.frame+90)=count ∧
    readings m (l.control+11)=l.four ∧ sl.Loaded (readings patched) ∧ readings patched (l.frame+30)=w := by
  intro sl
  let patch : SignedTaskArena.SparsePatch (w:=w) Site l raw := ⟨m,p,geom,extra,room,image,span⟩
  have frameRead (j : ℕ) (hj : j<112) (ne : j≠90) : readings m (l.frame+j)=raw (l.frame+j) := by
    rw [image]; exact l.toLayout.published_field raw room ne hj
  have frameSame (j : ℕ) (hj : j<112) : readings patched (l.frame+j)=readings m (l.frame+j) :=
    patch.preserved (l.frame+j) (.inl (by omega)) (.inl (by omega))
  have ctrlRead (j : ℕ) (hj : j<37) : readings m (l.control+j)=raw (l.control+j) := by
    rw [image,TypedTaskBuilder.Layout.published,Function.update_of_ne (by omega : l.control+j≠l.frame+90)]
    apply l.toLayout.image_outside raw _ le_rfl
    rintro (ha|⟨c,_,ha⟩|ha)
    · change l.tasks ≤ l.control+j ∧ _ at ha; omega
    · change l.control+j=l.calls+3*c at ha; omega
    · change l.control+j=l.frame+90 at ha; omega
  have ctrlSame (j : ℕ) (hj : j<37) : readings patched (l.control+j)=readings m (l.control+j) :=
    patch.preserved (l.control+j)
      (ctrlSorted.elim (fun _ => Or.inl (by omega)) (fun _ => Or.inr (by omega)))
      (ctrlMerged.elim (fun _ => Or.inl (by omega)) (fun _ => Or.inr (by omega)))
  have get (j : ℕ) (hj : j ∈ [11,17,31,32,34,35,36]) : readings patched (l.control+j)=a.controls j := by
    have lt : j<37 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hj; omega
    exact (ctrlSame j lt).trans ((ctrlRead j lt).trans (controller j hj))
  obtain ⟨_,_,_,_,_,_,taskBase,pointer⟩ := fields.outer
  have ptr := (frameRead 92 (by decide) (by decide)).trans pointer
  have tab : readings m (l.frame+89)=sl.tasks := (frameRead 89 (by decide) (by decide)).trans (taskBase.trans table)
  have num : readings m (l.frame+90)=count := by rw [image]; exact Function.update_self ..
  refine ⟨ptr,tab,num,(ctrlRead 11 (by decide)).trans ((controller 11 (by decide)).trans four.symm),?_,
    (frameSame 30 (by decide)).trans ((frameRead 30 (by decide) (by decide)).trans width)⟩
  exact ⟨(frameSame 90 (by decide)).trans num,(frameSame 89 (by decide)).trans tab,(frameSame 92 (by decide)).trans ptr,
    get 17 (by decide),get 31 (by decide),get 32 (by decide),get 34 (by decide),get 35 (by decide),get 36 (by decide)⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyGadgetReadback

/-! # Raw gadget position lookup from the signed evaluator's owned cube receipts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks DiagonalTallyPacketEmit
open VPVNP.BurstRAM FiniteEvaluator

variable {w : ℕ} (a : Layout) (pub : Arg → Word w) (owner : Fin a.cube.header.d → ℕ) (team demand : ℕ)
variable (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)

local notation "cnt" => List.length (CubeVisits.teamList A.axis a.cube.header.blocks owner team)
local notation "scan" => a.cube.scanner (Fin.val (pub 0)) team A.axis.val a.cube.rowSelectorBits
local notation "fr" => a.lookupFrame cnt
local notation "actual" => CubeTriple.visits (l:=scan) A owner
local notation "ptr" => CubeConstants.idBase a.cube.stop a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s

/-- The natural-word input stores each gadget's actual position ID and the three words
for each visited corner in the team's native order. -/
noncomputable def gadgetLookup : CubePacket.Inputs a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s ℕ :=
  CubeDeck.inputs a.id fr a.cube.stop actual a.after.ids demand

/-- Read the true finite recipe and arbitrary gadget ID words installed by the native
constant program. Every owned-vertex argument is provided by the same physical
return, in the exact order in which its triples were written. -/
theorem wordPrepared_after_owned (original out : Memory w)
    (receipt : CubeTriple.Readback (l:=scan) A owner a.cube.powerBase a.cube.vertexBase a.cube.publicBase original out)
    (installed : CubeDeck.WordsAt fr a.cube.stop a.id (readings original))
    (initial : DiagonalTallyPacketEmit.Frame.resident {fr with count:=readings original ((pub 0).val+46)}
      (readings pub) (readings original))
    (tablePtr : (original ((pub 0).val+47)).val=ptr) (idPtr : (original ((pub 0).val+71)).val=a.after.ids)
    (packet : A.packetBase=a.cube.header.packetBase) (capacity : cnt ≤ a.cube.vertexCap)
    (reserved : cnt ≤ a.p.report.vertices)
    (digits : argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s ≤ a.p.report.cubeWidth)
    (primary : (pub 0).val+112 ≤ a.cube.header.header) (word : a.after.packed ≤ 2^w) :
    CubePacket.WordPrepared (gadgetLookup a pub owner team demand A) a.id pub out := by
  have place : a.cube.publicBase ≤ a.cube.stop := by
    have parts := a.cube.separated
    have pairs : a.cube.pairBase ≤ a.cube.cellBank := Nat.le_add_right ..
    exact parts.2.2.2.1.trans (pairs.trans parts.2.2.2.2.2)
  have deck := CubeDeck.WordsAt.preserve fr a.cube.stop a.id installed fr
    (fun k lo _ => congrArg Fin.val (receipt.above k (place.trans lo)))
  have resident := receipt.resident fr (pub:=pub) rfl rfl initial
  obtain ⟨frameRoom,tableRoom,tripleRoom,bankRoom,outputRoom,separate,idRoom⟩ :=
    a.lookup_rooms A packet capacity reserved digits primary word
  apply CubeDeck.wordPrepared a.id fr a.cube.stop a.id actual a.after.ids demand pub out deck resident
    receipt.triples receipt.banks ((receipt.field 47 (by decide) (by decide)).trans tablePtr)
    ((receipt.field 71 (by decide) (by decide)).trans idPtr) frameRoom tableRoom tripleRoom _ outputRoom separate idRoom
  intro i
  exact bankRoom ((CubeVisits.teamList A.axis a.cube.header.blocks owner team).get i).1

/-- Both the task and private-call stages transport the actual raw gadget deck via the
address footprint. Private signs and choice bits have no shared-memory effects. -/
theorem wordPrepared_after_calls {P : CubePacket.Inputs a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s ℕ}
    {initial before : Memory w} (prepared : CubePacket.WordPrepared P a.id pub initial)
    (preparation : ∀ k,CubePacket.ReadAt P pub k → before k=initial k)
    {mac : TeamOpcode.Macros w 8} {s es t mt} (run : Runs pub mac callOwnedCells s before es t mt) :
    CubePacket.WordPrepared P a.id pub mt := by
  rw [CellDispatch.memory_after_owned_calls run]
  exact CubePacket.WordPrepared.transfer P prepared preparation

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorReturnedRowOperands

/-! # The finite scalar cell's actual word counts and seven-word launch operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.FiniteFields

open Crossing Packing Packing.Inherited FrozenTape CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork FinalReports FiniteEvaluator RoutingISA
open scoped Classical BigOperators

variable {a m n C k w d entries : ℕ} {σ O : Type} [Fintype σ]
    (F : Fields a m n C d k w σ) (boxes : Fin a → List (Source.Box O)) (entry : Fin entries → Fin a)
    (arena stride gap desc g digits : ℕ)
    {D : ℕ} {P A : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → A) (number : A ≃ Fin C) (state : N.Site → Site)
    (sid : N.Site ↪ Fin a) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)
local notation "placedCell" => number ∘ cell
local notation3 (prettyPrint := false) "widths" => fun v => (state v).size
local notation3 (prettyPrint := false) "rowSite" c => Merged.site N cell c sid edges ports state

/-- Reindexing the cell names changes none of the native merged work, incoming, or
total widths; both enumerations are compared to the same natural slot number. -/
theorem numbered_bank_words (c : A) :
    guessedSize N placedCell (number c)+siteSize N placedCell (number c) widths = (rowSite c).work ∧
    suppliedSize N placedCell (number c) = (rowSite c).incoming := by
  let code := number.toEmbedding.trans Fin.valEmbedding
  have numeric := Merged.CellKey.bankSizes N placedCell Fin.valEmbedding (number c) state
  have original := Merged.CellKey.bankSizes N cell code c state
  exact ⟨congrArg₂ (·+·) (numeric.1.symm.trans original.1) (numeric.2.1.symm.trans original.2.1),
    numeric.2.2.symm.trans original.2.2⟩

variable {x : σ → Bool} (physical : Represents N (number ∘ cell) (fun v => (state v).size) sid edges ports F x)
    (sizeFit : ∀ c, guessedSize N (number ∘ cell) c+siteSize N (number ∘ cell) c (fun v => (state v).size)+
      suppliedSize N (number ∘ cell) c < 2^w)
    {cap h t : ℕ} {R B U V : Type} (S : Schema R B) (L : Schema U V)
    (sh : ∀ r, (S.tags r).length ≤ cap) (lh : ∀ r, (L.tags r).length ≤ cap)
    (sx : Pins R B h → Bool) (ly : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 (prettyPrint := false) "args" => operand F boxes entry arena stride gap desc g digits (x:=x)
local notation3 (prettyPrint := false) "dir" => History.directory S L boxes sh lh (priv g digits) (rep g digits)
  args sx ly cells off box

include physical sizeFit in
/-- The actual transposed finite-field report emitter writes precisely the named
cell's private work count and its bit-major scalar count positions. -/
theorem directory_named (c : A) (room : (rowSite c).size+digits*g ≤ 2^w) :
    (dir).privateWires (number c).castSucc=(rowSite c).work ∧
      (dir).reports (number c).castSucc=Reports.fields (rowSite c).size g digits := by
  obtain ⟨work,input⟩ := numbered_bank_words N cell number state sid edges ports c
  have size := congrArg₂ (·+·) work input
  change _ = (rowSite c).size at size
  have info := directory_real F boxes entry arena stride gap desc g digits N placedCell state sid edges ports
    physical sizeFit S L sh lh sx ly cells off box (number c) (size ▸ room)
  exact ⟨info.1.trans work,info.2.trans (congrArg (fun n => Reports.fields n g digits) size)⟩

end CellPacketGeometry.History.Native.FiniteFields

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.Inherited CellSparse Packet CellPacketGeometry CellPacketGeometry.SiteWords
open RoutingISA RoutingISA.CellPacket RoutingISA.CellPacket.Supplement RoutingISA.TypedTaskBuilder
open scoped Classical

variable {D C s e p slots : ℕ} {P A Orig : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → A) (number : A ≃ Fin C)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin e) (portID : P ↪ Fin p) (state : N.Site → Site)
    (owners : Fin s → Fin C) (aligned : ∀ v, owners (siteID v)=number (cell v))
    (D₀ : SiteWords.Directory (Fin slots) Orig (C+1)) (places : ℕ → Placed Orig)
    (shape : TypedBatch.SourceShape (fun c : Fin (C+1) => places c.val) D₀)
    (fs : Orig → List Factor) (g digits : ℕ) (c : A)
local notation3 (prettyPrint := false) "row" => site N cell c siteID edgeID portID state

include shape aligned in
/-- After the physical task scan chooses this global cell number, the rebasing of
the descriptor, external, scratch and burst pointers preserves the exact sparse
directory and work count consumed by the finite validator. The single directory
readback is the canonical row supplied by the terminal geometry return. -/
theorem produced_row_operands (l : CellControlRows.Layout) (mem : ℕ → ℕ) (geom : ℕ → ℕ)
    (i : ℕ) (ordinal : globalCell l.toLayout mem i=(number c).val)
    (orig : (places (number c).val).factors=fs)
    (actual : (D₀.placed (number c).castSucc 0 (fun _ => 0) fs 0 0 0 0 0 []).directory =
      FinalCell.directory (fun j => (owners j).val) N (fun v => (number (cell v)).val)
        siteID edgeID portID state (number c).val (D₀.reports (number c).castSucc))
    (fields : D₀.privateWires (number c).castSucc=(row).work ∧
      D₀.reports (number c).castSucc=Reports.fields (row).size g digits) :
    let owned := Batch.produced l mem places geom (fun _ => []) i
    owned.placed.directory=Placement.packet N cell c siteID edgeID portID state (Reports.fields (row).size g digits) ∧
      owned.placed.privateWires=(row).work := by
  have h := shape.privateWires (number c).castSucc
  have same : (places (number c).val).directory =
      (D₀.placed (number c).castSucc 0 (fun _ => 0) fs 0 0 0 0 0 []).directory := by
    change CellSparse.Directory.mk ((places (number c).val).boxes.map (Source.factors (places (number c).val).factors))
      (places (number c).val).rows (places (number c).val).reports = _
    rw [orig,show (places (number c).val).boxes = _ from shape.boxes (number c).castSucc,
      show (places (number c).val).rows = _ from shape.records (number c).castSucc,
      show (places (number c).val).reports = _ from shape.reports (number c).castSucc]
    rfl
  have source := (same.trans actual).trans (CellKey.packet_directory N cell c siteID
    (number.toEmbedding.trans Fin.valEmbedding) (fun j => (owners j).val) (fun v => congrArg Fin.val (aligned v))
    edgeID portID state (D₀.reports (number c).castSucc)).symm
  rw [fields.2] at source
  change (places (globalCell l.toLayout mem i)).directory = _ ∧ (places (globalCell l.toLayout mem i)).privateWires = _
  rw [ordinal]
  exact ⟨source,h.trans fields.1⟩

end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenCompiledInner

/-! # Complete readback on the physical selected inner tree -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.PhysicalEpochs Inherited WorkWords FrozenTape EnrichedOuter SourcePath.NamedRun InheritedBank VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : Format) (t : ℕ) (ht : t<T)
variable (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start)) (wr : WidthRanges S start T w)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (c : Fin (fan S) → Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)
    (B : ℕ)

local notation3 (prettyPrint := false) "A" => C.atLevel t ht
local notation3 (prettyPrint := false) "port" => privatePorts S leaf t
local notation3 (prettyPrint := false) "p" => header.outer S start t
local notation3 (prettyPrint := false) "rows" => C.privateSiteRows leaf seeds t ht
local notation3 (prettyPrint := false) "fit" => wr.initial t ht
local notation3 (prettyPrint := false) "pre" => C.tapePre base t ht (prepHeader t header) fit
local notation3 (prettyPrint := false) "flat" => ((A).epoch.run c).flat
local notation3 (prettyPrint := false) "pr" => (A).epoch.installedPrivatePrograms rows c old

variable (hm : 0 < m) (number : e.Entry → ℕ)
local notation3 (prettyPrint := false) "initialFmt" => ProgramSchemas.installed S start w t (ProgramSchemas.epoch S start w base t)
local notation3 (prettyPrint := false) "fmt(" n "," j ")" => ProgramSchemas.inner S.source S.last (S.high (offset S start t))
  S.fanIn (fun a => (before S start t a).edges) n w initialFmt j
local notation3 (prettyPrint := false) "geo" j => S.source.StatePins S.last (S.high (offset S start t))
  (fun a => (before S start t a).sites) (fun a => (before S start t a).edges) w j
local notation3 (prettyPrint := false) "pins(" n "," j ")" => (fmt(n,j)).Output (geo j) (before S start t j).sites w w
local notation3 (prettyPrint := false) "native" => NativeTape.steps (A).program initialFmt p port
  (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm
local notation3 (prettyPrint := false) "selected" => C.stageSteps base header leaf wr hm t ht

/-- Subdivision and every combining node of the selected epoch read the
actual attained flat histogram. Its root programs, width words and marked
tape are all indexed by the native saved row names. -/
theorem stage_root_read
    (child : ∀ i, Boundary.WidthReads (c i).val (old i) (fun j => x (i,.inl j)))
    (previous : ∀ i, (ProgramSchemas.epoch S start w base t).schema.Image (fun z => x (i,.inr z))
      ((c i).val.rows.site.trans Fin.valEmbedding) (fun v => (old i v).program))
    (portOK : ∀ i, (p).Reads (c i).val.pack.layout (c i).val.rows.site port)
    (small : (PortTable.mk _ leaf header).Widths bits w)
    (childCap : ∀ i, SiteCap (c i).val.route (old i).bankFields true B) (hB : 0 < B)
    (leafFit : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*B < 2^w) (one : 1 < 2^w)
    (word : ∀ i : Fin S.rounds, 2*widthBudget S B (i.val+1) < 2^w)
    (hookRoom : ∀ i : Fin S.rounds, HookTape.sourceRoom e (0,false)
      (loadMultiplier e*(S.source.pattern i).record*S.fanIn*widthBudget S B i.val)
      ((measured_population_cap (I := Cube D) (B := (S.source.pattern i).bins.Bin) e S.saving).choose*
        ((S.source.pattern i).record*S.fanIn*widthBudget S B i.val)) < 2^w)
    (q : (A).epoch.F.Hist flat) :
    let guess := ((A).epoch.run c).word (A).epoch.room q
    let root := fun j => (flatEpoch selected).eval (Sum.elim ((pre).eval x) guess) (.inl j)
    NativeTape.Read p port (widthBudget S B) S.rounds (ProgramSchemas.stage S start w base t S.rounds)
      (((A).returned c).run.root q) ((A).rootPrivate rows c old number q) root := by
  intro guess root
  let cap₀ := portCapacity S (CoverScale.sites (Cube D) start) t
  let cap₁ := portSlots S start t 0
  have eqn : cap₀ = cap₁ := input_port_count t
  let schema := fun n => fmt(n,S.rounds)
  let F := fmt(cap₀,S.rounds)
  let G := fmt(cap₁,S.rounds)
  have same : F = G := congrArg schema eqn
  let back := cast (congrArg (fun X : Format => X.Output (geo S.rounds) (before S start t S.rounds).sites w w) same)
  have rootWire (j : pins(cap₀,S.rounds)) :
      root (back j) = (flatEpoch native).eval (Sum.elim ((pre).eval x) guess) (.inl j) :=
    resizeSteps_flat_read eqn (fun n j => pins(n,j)) (Count S start t (fun _ => w)) native
      (fun i z => (pre).eval x (i,z)) guess (.inl j)
  have atLeaf := C.tapePre_leafRead base t ht header leaf wr seeds c old x B child previous portOK small childCap leafFit one
  have read := NativeTape.flat_read (A).program initialFmt p port (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht)
    (wr.successor t ht) hm (seeds t) number (widthBudget S B) (header.outer_widths leaf S start small t)
    (fun i => widthBudget_pos S hB i.val) (widthBudget_step S B) word hookRoom flat pr ((pre).eval x) atLeaf q
  apply NativeTape.Read.of_reindex p port (widthBudget S B) S.rounds (((A).returned c).run.root q)
    ((A).rootPrivate rows c old number q) same root
  change NativeTape.Read p port (widthBudget S B) S.rounds F (((A).returned c).run.root q)
    ((A).rootPrivate rows c old number q) (fun z => root (back z))
  simp_rw [rootWire]
  exact read

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPreparedOwnerTableBase

/-! # The owned report table at the common address of the actual prepared prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PreparedOwned

open TeamContraction TeamContraction.ProcessorSlots CellDispatch CellMacro.Generator BorderVNP.Cube
open scoped Classical

variable {R n w axes b h K s : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    {X Raw Hist Claim : Type} {Route : Hist → Type}
    {Report : (i : Raw) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (prep : JointBeforeCells S ≃ PreparedFields Raw Hist Claim Route Report)
    (cells : Hist → ℕ) (owner : (q : Hist) → Route q → Fin (cells q) → Fin (R+1))

local notation "Fields" => PreparedFields Raw Hist Claim Route Report

/-- Every field and team sees the routed owner table at its actual
post-call memory, beginning at the given physical directory address. -/
def OwnerTablesAt (base : Fields → Fin (R+1) → ℕ) : Prop :=
  ∀ (f : Fields) u, let z := prep.symm f
    OwnerTable (S z.1 u).pub ((S z.1 u).postMemory (z.2 u))
      ⟨u.val,base f u,cells f.2.1⟩ (PositiveTeam.ownerWord (owner f.2.1 f.2.2.1))

/-- Package the common allocated address with the rows already read at
that address. Its proof is the table argument of the prepared column. -/
def certifiedTableBase (address : ℕ) (observed : OwnerTablesAt S prep cells owner (fun _ _ => address)) :
    {base : Fields → Fin (R+1) → ℕ // OwnerTablesAt S prep cells owner base} :=
  ⟨fun _ _ => address, observed⟩

/-- All actual fields and teams use exactly the supplied directory address. -/
theorem certifiedTableBase_address (address : ℕ)
    (observed : OwnerTablesAt S prep cells owner (fun _ _ => address)) (f : Fields) (u : Fin (R+1)) :
    (certifiedTableBase S prep cells owner address observed).val f u = address := rfl

end RoutingISA.Evaluator.PreparedOwned

end BorderVNP
end Computability
end OAI

end
