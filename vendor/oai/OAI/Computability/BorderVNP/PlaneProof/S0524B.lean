module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0488B
public import OAI.Computability.BorderVNP.PlaneProof.S0517
public import OAI.Computability.BorderVNP.PlaneProof.S0518
public import OAI.Computability.BorderVNP.PlaneProof.S0518B
public import OAI.Computability.BorderVNP.PlaneProof.S0480B
public import OAI.Computability.BorderVNP.PlaneProof.S0483B
public import OAI.Computability.BorderVNP.PlaneProof.S0519
public import OAI.Computability.BorderVNP.PlaneProof.S0486
public import OAI.Computability.BorderVNP.PlaneProof.S0503

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarPostRate

/-! # The two signed post-call bounds used at an admitted calendar length -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open VPVNP TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins RoutingISA.SignedTaskArena
open scoped Classical

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} (cube : FixedCube K) {extra E dlog Q A B j : ℕ}
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} scales (E+1) dlog Q A B j)
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c charge : ℕ)

/-- The original parameter exponent slots and the complete positive reader fit
one batch at this length, simultaneously for every admissible chart. -/
def CalendarPostRateAt (n : ℕ) : Prop :=
  ∀ l, n=l+1 →
    let r := stretch b.ρ n
    let teams := b.physical.teamsPred n+1
    let w := b.physical.word n
    let limit := adv (adviceScale b.σ b.ρ n)
    ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
      {common : CommonField paid (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
      [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
      (reader : ChosenReader chart teams r w w w (limit+6)), reader.charge≤c*(limit+1)^charge →
      let par := pairedTableParameters (l+1) size
      let scalars := Fintype.card (paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
      teams*(par*Nat.clog 2 (r*(2*l+1)+1))≤r ∧
        512*(teams+1)*(par+scalars+1)*(w+1)+(7+reader.charge)≤r

/-- The uniform post-call estimates of the signed scheduler impose a single
length cutoff before the finite-field reader or its positive prefix is chosen. -/
theorem JointSchedule.eventually_calendar_post_rate (growth : PolynomiallyBounded adv) :
    ∀ᶠ n : ℕ in atTop, CalendarPostRateAt cube b φ q adv c charge n := by
  filter_upwards [b.eventually_startup_post_rates (aux:=φ ∘ cube.table) (q:=q) cube adv growth c charge] with n fits
  intro l index r teams w limit size ord common chart _ _ reader charged par scalars
  exact fits l index chart reader charged 0 0 0 0 0 0 0 0 0 0 (cube.cubeID paid) ⟨0,0,0,0,0⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalDecodedPrefixOwnership

/-! # Recovering every native prefix from the prepared history decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CellMacro.Generator BorderVNP.Cube
variable {R n w axes box lanes choices symbols : ℕ} {X : Type}
    {id : TableEntry axes box lanes choices symbols → ℕ} {gen : Fragment IO}
    (U : X → Fin (R+1) → PinStart gen n w)

private theorem prefix_ext {S : PinStart gen n w} {a b : S.Prefix id}
    (pins : List.ofFn a.1=List.ofFn b.1) (returns : a.2.val=b.2.val) : a=b := by
  obtain ⟨i,v⟩ := a
  obtain ⟨j,z⟩ := b
  obtain rfl : i=j := List.ofFn_injective pins
  exact congrArg (Sigma.mk i) (Subtype.ext returns)

/-- The exterior, raw pin word and chronological machine return determine the whole native prefix tuple. -/
theorem joint_prefix_ext {a b : Σ x : X,(u : Fin (R+1)) → (U x u).Prefix id}
    (wire : a.1=b.1) (pins : ∀ u, List.ofFn (a.2 u).1=List.ofFn (b.2 u).1)
    (returns : ∀ u, (a.2 u).2.val=(b.2 u).2.val) : a=b := by
  obtain ⟨x,p⟩ := a
  obtain ⟨y,t⟩ := b
  change x=y at wire
  subst y
  apply congrArg (Sigma.mk x)
  exact funext fun u => prefix_ext (pins u) (returns u)

end RoutingISA.Evaluator.PinStart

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

/-- Restore the actual entire native tuple underlying a decoded history. The same exterior and each
team's actual pin and full chronological return are retained. This lets predicates on the complete
owned visit and all subsequent report stages use the returned source tuple directly. -/
theorem PreparedHistoryDecoder.bare_restored (i : Fin d → Bool) (q : Hist) (v : Route q)
    (claim : Fin ((R+1)*dim*tally) → Bool) (rows : Report i q v) :
    let source := (routed i q claim).symm ⟨v,rows⟩
    let x := (headers).symm ⟨(⟨code q,source.1,claim⟩ : Fields),source.2.1⟩
    let actual := fun u => (⟨(G.jointGuess ib hb sb).symm i u, source.2.2 u⟩ : (B x u).start.Prefix id)
    (decoder.bare Route Report routed).val.symm ⟨i,q,v,claim,rows⟩ = ⟨x,actual⟩ := by
  intro source x actual
  have h := (decoder.bare Route Report routed).property i q v claim rows
  apply PinStart.joint_prefix_ext (id:=id) U
  · exact Subtype.ext h.1
  · exact fun u => (h.2 u).2
  · exact fun u => (h.2 u).1

/-- Forgetting support on the restored tuple gives precisely the complete physical bare return
at the same decoded fields, on every team simultaneously. -/
theorem PreparedHistoryDecoder.supported_bare_symm
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (f : PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report) :
    let P := PinStart.positivePrefixes U (fun y => PinStart.preCallSupport_iff (id:=id) U y.val y.property)
      (supportedTeam id B limit burst room next) (supportedTeam_start id B limit burst room next)
    P ((decoder.supported limit burst room next Route Report routed).val.symm f) =
      (decoder.bare Route Report routed).val.symm f := by
  intro P
  apply (decoder.bare Route Report routed).val.injective
  rw [Equiv.apply_symm_apply]
  exact (decoder.supported_apply limit burst room next routed _).symm.trans (Equiv.apply_symm_apply _ f)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentTaskDirectoryFields

/-! # Physical task-frame readback after native emission and stable bucketing -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM SignedTaskArena

variable {w team frame offsets ctl live ports : ℕ} {a : SignedTaskArena.Layout} {f : Layout} {m : Memory w}
    {fit : f.Fits w (readings m)} {cells : a.fragments.cells=f.cells} (e : SparseEmission a f m fit cells)

local notation "old" => readings m
local notation "newMem" => readings e.output
local notation "task" => a.tasks team frame offsets ctl
local notation "R" => a.controlRows team frame offsets ctl live ports

/-- Task-builder frame fields and eight task allocation operands in the
actual native bucket's final RAM. They are the real report/control input
words, outside both the compact fragment arrays and count publication. -/
theorem SparseEmission.task_fields (control : f.control=ctl) (place : a.SparsePlacement frame ctl)
    (outer : (R).Fields old)
    (calls : old (frame+14)=a.before.limit) (tasks : old (frame+89)=(task).tasks)
    (words : ∀ i : Fin 37, old (ctl+i.val)=a.controls i.val) : (task).Fields newMem := by
  have before := place.beforeControl
  have banks := place.beforeBank
  obtain ⟨cellStop,stop,_,_,_,_⟩ := a.sparse_order place.cells
  have fr (i : ℕ) (hi : i < 112) : (newMem) (frame+i) = old (frame+i) :=
    e.original _ (by rw [control]; omega) (.inl (by omega))
  have hdr (i : Fin 8) : (newMem) (ctl+i.val) = a.controls i.val := by
    have n := i.isLt
    exact (e.original _ (by rw [control]; omega) (.inl (by omega))).trans (words ⟨i.val,by omega⟩)
  obtain ⟨id,num,host,ends,nc,_,_,ptr⟩ := outer.frame
  have atZero := fr 0 (by decide)
  simp only [Nat.add_zero] at atZero
  have cZero := hdr ⟨0,by decide⟩
  simp only [Nat.add_zero] at cZero
  constructor
  · exact ⟨atZero.trans id,(fr 7 (by decide)).trans nc,(fr 14 (by decide)).trans calls,
      (fr 15 (by decide)).trans num,(fr 72 (by decide)).trans host,(fr 87 (by decide)).trans ends,
      (fr 89 (by decide)).trans tasks,(fr 92 (by decide)).trans ptr⟩
  · exact ⟨cZero,hdr 1,hdr 2,hdr 3,hdr 4,hdr 5,hdr 6,hdr 7⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedReportEntry

/-! # Seeding the genuine signed cell-report directory on the native control return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Packing FiniteEvaluator BorderVNP.Cube DiagonalTallyAllocation DiagonalTallyCellReports
open ReportDirectory TeamContraction.JointHeader

variable (t : Layout) {w team frame offsets control live ports bundles b : ℕ}
variable (owner : Fin bundles → Fin t.cube.cells) (source : Fin bundles → ReportBundle)

local notation "r" => reportLayout t.before t.after frame control t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation "d" => t.bundleLayout frame control bundles
local notation "rows" => t.controlRows team frame offsets control live ports

/-- The actual directory layout identifies all row and bundle pointers. The
physical cell count can be strictly smaller than its padded table capacity. -/
theorem Layout.signedReportBindings (room : t.OpenRoom frame offsets control live ports bundles (2^b) w) :
    Bindings t.before d rows r :=
  ⟨rfl,room.cells,room.bundles,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Recover the descriptor, true zero address and parameter dimension from the
parsed tally frame and the same installed lookup deck used by the signed suffix. -/
theorem Layout.signedReportWords {n b' h K s reserve axes groups cap width : ℕ} {pub : Arg → Word w}
    {mem : Memory w} {P : CubePacket.Inputs n b' h K s ℕ} {id : TableEntry n b' h K s → ℕ}
    {p : PositiveFields reserve axes groups cap t.cube.teams t.dim width} {raw : ℕ}
    (ptr : (pub 0).val=frame) (seed : HeaderSeed t p pub raw team mem)
    (deck : CubePacket.WordPrepared P id pub mem) (zeroAddr : P.frame.zeroAddr=t.cube.stop) :
    readings mem (frame+44)=t.after.descriptors ∧ readings mem (frame+81)=t.cube.stop ∧
      readings mem (frame+95)=t.p.parameters := by
  rw [←ptr]
  exact ⟨seed.seed.words.1,deck.frame.2.2.2.2.2.1.trans zeroAddr,seed.parameters⟩

variable {m : ℕ → ℕ}
variable (place : OpenSuffix.Placement (t.openInputs team frame offsets control live ports bundles b owner
    (fun j => (source j).header)) t.cube t.before frame m)
variable (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)

include place in
/-- Genuine host cable writes target the receiver banks. The reference frame,
geometry counters, and low control table retain their original values. -/
theorem Layout.signedHostWord (x : ℕ) (low : x<t.cube.cellBank) : OpenSuffix.hostImage frame m x=m x := by
  have destination := CubeAllocation.host_dest t.cube frame m place.pointer place.bank place.ends
  exact HostScatter.Layout.prefix_outside _ _ _ _ (fun i hi side own => .inl (low.trans_le (destination i hi side own).1))

include room place in
/-- Read all thirteen report seed words and four scanner controls on the actual
post-host image. The value of count word 90 is then supplied by the real cell
control publisher. -/
theorem Layout.signedReportSeed (base : m (frame+92)=control)
    (inputs : m (frame+44)=t.after.descriptors ∧ m (frame+81)=t.cube.stop ∧ m (frame+95)=t.p.parameters)
    (ctl : ∀ i : Fin 37, m (control+i.val)=t.controls i.val) :
    let host := OpenSuffix.hostImage frame m
    (r).seed t.after.reportCursor (host (frame+90)) host ∧ (r).ScannerControls host := by
  intro host
  have bank := t.open_table_order.2.1
  have primary := room.primary
  have upper := room.controlEnd.trans t.open_table_order.1
  have field (i : ℕ) (hi : i<112) : host (frame+i)=m (frame+i) :=
    t.signedHostWord owner source place _ (by omega)
  have word (i : Fin 37) : host (control+i.val)=t.controls i.val :=
    (t.signedHostWord owner source place _ (by have := i.isLt; omega)).trans (ctl i)
  refine ⟨⟨(field 92 (by decide)).trans base,rfl,(field 95 (by decide)).trans inputs.2.2,
    (field 81 (by decide)).trans inputs.2.1,(field 44 (by decide)).trans inputs.1,
    word 17,word 19,word 22,word 23,word 24,word 25,word 26,word 27⟩,
    ⟨word 12,word 13,word 14,word 7⟩⟩

include room place in
/-- Allocate the report cells that the genuine sorted directory actually owns,
using the physical receiver extent and the true global one-copy source bounds. -/
theorem Layout.signedDirectoryAllocation (axis : Fin (t.cube.n+1))
    (counts : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
    (receive : ∀ c : Fin t.cube.cells, m (offsets+2*t.cube.cables+c.val)+
      (t.p.report.gadgets*t.p.report.countWidth+weightedCopies ((BundleDirectory.sourceRows owner c.val).map source))
        ≤ t.cube.cellStride)
    (supp : ∀ c : Fin t.cube.cells, supplementWords ((BundleDirectory.sourceRows owner c.val).map source) ≤ t.p.report.supplementStride)
    (marks : ∀ j,(source j).positions.length ≤ t.p.report.marked)
    (expanded : (∑ j,(source j).useCount) ≤ t.p.report.uses) :
    let host := OpenSuffix.hostImage frame m
    let cs := directoryCells d rows r owner source (grouped d owner source host) counts
    ReportAllocation t.before t.after (t.cube.cellWriter frame control axis) r cs t.after.reportCursor := by
  intro host cs
  have order := t.open_table_order
  have primary := room.primary
  have offsetTop := room.offsetsEnd
  have after : t.before.limit ≤ t.after.start := by
    change t.before.limit ≤ t.before.limit+3*t.cube.cells+7*t.cube.cells+
      t.p.scratchStride*t.cube.cells+t.p.burstStride*t.cube.cells
    omega
  have past : t.cube.stop ≤ t.before.start := by
    apply LE.le.trans _ t.constants_le_before
    unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  apply allocation_le t.before t.after (t.cube.cellWriter frame control axis) d rows frame control t.p.parameters
    t.p.siteWidth t.p.bodyCap t.cube.stop (t.signedReportBindings room) owner source host counts le_rfl room.cells rfl
    (by change frame+96 ≤ t.cube.cellBank; omega) past after (order.2.1.trans order.2.2)
    (offsetTop.trans order.2.2) _ _ supp room.bundles marks expanded
  · intro c
    change host (t.cube.hostDirectory+2*c.val+1)=t.cube.cellBank+c.val*t.cube.cellStride
    have hc : c.val < t.cube.cells := c.isLt
    have hd := order.2.1
    exact (t.signedHostWord owner source place _ (by omega)).trans (place.bank c.val hc)
  · intro c
    change OpenSuffix.hostImage frame m (offsets+2*t.cube.cables+c.val)+_ ≤ t.cube.cellStride
    have hc : c.val < t.cube.cells := c.isLt
    rw [t.signedHostWord owner source place (offsets+2*t.cube.cables+c.val) (by omega)]
    exact receive c

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSparsePlacementEvidence

/-! # Native source placement retained together with the issued cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM CellPacket CellPacketGeometry.History.Native CellDispatch CompactMachine CellSparse

variable {Key Slot : Type} {C n : ℕ}

/-- The marker-indexed geometric directory which generated a sparse source.
The retained physical field includes the restored exterior and all signed
report bits on the same cell. -/
abbrev SavedSparsePlacement (directory : CellPacketGeometry.SiteWords.Directory Key Slot (C+1))
    (logical : ℕ → CellInput) : Type :=
  PLift (∃ (places : Fin (C+1) → Placed Slot) (extras : ℕ → List Record) (fields : ℕ → SparseExterior.Field),
    TypedBatch.SourceShape places directory ∧
    logical=fun i => SparseExterior.logicalCell (Terminal.placeAt places i) (extras i) (fields i))

/-- Preserve the recorded destination ordinals and exact source received from
the sparse call generator in one copy of the geometric report data. -/
def savedSparsePlacement (directory : CellPacketGeometry.SiteWords.Directory Key Slot (C+1))
    (places : Fin (C+1) → Placed Slot) (shape : TypedBatch.SourceShape places directory)
    (patch : ℕ → Placed Slot) (placed : patch=Terminal.placeAt places) (extras : ℕ → List Record)
    (fields : ℕ → SparseExterior.Field) (logical : ℕ → CellInput)
    (generated : logical=fun i => SparseExterior.logicalCell (patch i) (extras i) (fields i)) :
    SavedSparsePlacement directory logical :=
  ⟨⟨places,extras,fields,shape,placed ▸ generated⟩⟩

namespace PinStart

open BorderVNP.Cube
variable {T dim box lanes candidates symbols w : ℕ} {X Y : Type}
    {KeyAt SlotAt : Y → Type} {cellsAt : Y → ℕ}

/-- The physical marker and sparse field record for one original team. -/
def savedPlacementAt (directory : (f : Y) → CellPacketGeometry.SiteWords.Directory
    (KeyAt f) (SlotAt f) (cellsAt f+1))
    (id : TableEntry dim box lanes candidates symbols → ℕ) (U : X → Fin (T+1) → PinStart SparseExterior.driver n w)
    (f : Y) (z : Σ x, JointPrefix id (U x)) (u : Fin (T+1)) (native : SparseSource id (U z.1) (z.2 u)) : Type :=
  SavedSparsePlacement (directory f) native.logicalAt

/-- The saved placement for each team depends on the selected original
history and on the exact sparse source from that native return. -/
def savedPlacements (directory : (f : Y) → CellPacketGeometry.SiteWords.Directory
    (KeyAt f) (SlotAt f) (cellsAt f+1))
    (id : TableEntry dim box lanes candidates symbols → ℕ) (U : X → Fin (T+1) → PinStart SparseExterior.driver n w)
    (f : Y) (z : Σ x, JointPrefix id (U x)) (native : (u : Fin (T+1)) → SparseSource id (U z.1) (z.2 u)) : Type :=
  (u : Fin (T+1)) → savedPlacementAt directory id U f z u (native u)

end PinStart

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end
