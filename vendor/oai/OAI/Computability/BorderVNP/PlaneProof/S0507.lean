module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0458
public import OAI.Computability.BorderVNP.PlaneProof.S0481
public import OAI.Computability.BorderVNP.PlaneProof.S0501B
public import OAI.Computability.BorderVNP.PlaneProof.S0502
public import OAI.Computability.BorderVNP.PlaneProof.S0473

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorSignedLookupWriter

/-! # Signed field lookup operands at the actual routing writer

The chosen joint reference spells the signed task arena's five field lookup
words and four fixed table pointers. The verified nine-stage public prefix
retains these low frame cells. The data compiler then writes the descriptor
rows and publishes their count, giving the pointer words on the actual input
of the shared writer and at the returned transmission.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally PackedHistoryCircuit
open LocalRow TeamContraction DiagonalTallyPacketEmit Transmission

variable {w width : ℕ} (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
variable (D : Packing.Directory.Layout) (origin edges cells raw team subtotal fresh profile gates outputs bits off ell : ℕ)
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {f : BroadcastFrame} {copy : List Bool}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}
local notation "ext" => signedProfileExtension task old D origin edges cells raw team subtotal fresh profile gates outputs bits off ell
local notation "boot" => ExtendedFrame.installed m (Fin.val (pub 0)) (task.extension raw team subtotal old)
local notation "idBase" => CubeConstants.idBase task.cube.stop task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s

private theorem joint_operand (pins : BootPins pub f ext copy m)
    (j : ℕ) (field : j ∈ [45,71,80,83,84,47,79,81,82]) :
    readings m ((pub 0).val+j) = readings boot ((pub 0).val+j) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at field
  have fit : j-31 < 81 := by omega
  let i : Fin 81 := ⟨j-31,fit⟩
  have place : (pub 0).val+31+i.val=(pub 0).val+j := by dsimp [i]; omega
  have actual := (pins.extension i).trans (signedProfileExtension_lookupWord task old D origin edges cells raw team subtotal
    fresh profile gates outputs bits off ell i (by dsimp only [i]; simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
  exact congrArg Fin.val (place ▸ actual.trans (ExtendedFrame.installed_at m (pub 0).val _ i).symm)

variable (H : WriterHistory task.cube.n width pub mac r m es t mt)

/-- The primary frame words at the true shared writer entry equal those in the
original signed packet. The prefix certificate is checked on this history's
actual prefix, followed by its real data descriptor writer. -/
theorem WriterHistory.signed_lookup_fields (template : Frame) (visits : ℕ)
    (pins : BootPins pub f ext copy m) (room : task.after.packed ≤ 2^w)
    (primary : (pub 0).val+112 ≤ task.cube.header.header)
    (controls R : ℕ) (axis : Fin (task.cube.n+1)) (input : ℕ → ℕ) (P : (ℕ → ℕ) → Prop)
    {ticks : ℕ} {ok : Prop} (cert : TestRun pub mac (.block (beforeWriters task.cube.n width)) r m ticks ok
      (fun z => NativeEntry task.cube (pub 0).val controls axis R input (readings m) z.mem ∧ P z.mem))
    (ready : DataReady pub H.dataInput)
    (records : (DataWriter.layout (readings pub) (readings H.dataInput)).output=task.cube.records) :
    LookupPointers (task.lookupFrame visits) task.after.ids (pub 0).val (readings H.sharedInput) ∧
      CubeConstants.Fields (CubeConstants.inArena template task.cube.stop task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s)
        (pub 0).val idBase (readings H.sharedInput) := by
  have native := (cert.sound H.prefixRun).2.1
  have before (j : ℕ) (field : j ∈ [45,71,80,83,84,47,79,81,82]) :
      readings H.sharedInput ((pub 0).val+j)=readings boot ((pub 0).val+j) := by
    have bounds : j<112 ∧ j≠13 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at field
      omega
    have low := (Nat.add_lt_add_left bounds.1 (pub 0).val).trans_le primary
    have keep : H.sharedInput ((pub 0).val+j)=H.dataInput ((pub 0).val+j) := by
      rw [H.dataImage ready,DataWriter.publish,Function.update_of_ne (Nat.add_left_cancel.mt bounds.2),
        Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl (records ▸ low.trans_le (secondary_le_records task.cube)))]
    exact (congrArg Fin.val keep).trans ((native.low _ low).trans
      (joint_operand task old D origin edges cells raw team subtotal fresh profile gates outputs bits off ell pins j field))
  have lookup := task.lookupPointers_at_boot visits (pub 0).val raw team subtotal m old room
  obtain ⟨zero,one,rec,ids⟩ := task.constantFields_at_boot template (pub 0).val raw team subtotal m old room
  refine ⟨lookup.transfer (fun j hj => before j ?_), (before 81 (by decide)).trans zero,(before 82 (by decide)).trans one,
    (before 79 (by decide)).trans rec,(before 47 (by decide)).trans ids⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj ⊢
  tauto

end RoutingISA.Evaluator

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext wire D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ}

/-- The shared writer and returned transmission retain the actual four signed
table pointers in the memory where the native installer starts. -/
theorem SharedWriters.returned_constant_fields (writer : SharedWriters f g src) (a : CubeArena.Layout)
    (frame count : ℕ) (tab : f.table = a.table frame count) (primary : frame+112 ≤ a.header.header)
    (fr : g.frame = frame) (template : Frame) (idBase : ℕ) (u : Fin (R+1))
    (fields : CubeConstants.Fields template frame idBase (src u)) :
    CubeConstants.Fields template frame idBase (readings (H u).history.val.2.2) := by
  have keep (j : ℕ) (lo : j<112) (diff : j≠13) := writer.returned_static a frame count tab u (frame+j)
    (((Nat.add_lt_add_left lo frame).trans_le primary).trans_le (Evaluator.secondary_le_records a))
    (by rw [fr]; exact Nat.add_left_cancel.mt diff)
  exact ⟨(keep 81 (by decide) (by decide)).trans fields.1,(keep 82 (by decide) (by decide)).trans fields.2.1,
    (keep 79 (by decide) (by decide)).trans fields.2.2.1,(keep 47 (by decide) (by decide)).trans fields.2.2.2⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorOwnedPublic

/-! # The actual field value returned by one owned public assignment

On a passing endpoint pin check, each returned physical report history
recovers its preceding typed RAM. Its logical packet data determine the
corresponding field summand. Summing over all matrices gives the checked
public team value, including reports and cube entries with value zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open Crossing Packing Packing.Inherited FiniteDiagonal BorderVNP.Cube Cube.Physical
open VPVNP.BurstRAM RoutingISA CellPacket.Supplement
open scoped BigOperators Classical

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (routed : V.Raw R) (bank : Ports bits) (z : V.Public R) (u : Fin (R+1))
  (header profile cells cables maxRows stride : ℕ)
  (entry : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F) (params : SignedTaskArena.Parameters)
  (codec : Cells.Codec) (pub : Arg → Word w) (regs : Bank w) (mem : Memory w)
  (length ticks burst clock : ℕ)

local notation "Y" => V.signedInputs R routed u header profile cells cables maxRows stride entry params
local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock length
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel

/-- Actual source rows, native readback and measured private and team clocks
at the returned signed allocator. The packet hypotheses are on the concrete
middle memory and the physical report tape consumed at this endpoint. -/
structure Physical where
  /-- The authenticated opening and task tables before the report choices. -/
  opening : Opening pub mem Y
  /-- Physical ordinal of each host cell assigned to this team. -/
  order : Fin opening.rows.length ≃ {c : L.Cell // V.cellOwner R z c=u}
  /-- Type of the source site identifiers in the placed packets. -/
  Orig : Type
  localSites : ∀ v, (S.site v).Local
  schemas : ∀ v, (S.site v).Schema
  relative : ∀ v, (S.site v).RelativeBoxes
  fieldCodes : S.values=FieldPowers.entry (Fintype.equivFin F).symm
  locality : ∀ i, (Merged.rowSite V R z u opening.rows order i).Local
  range : ∀ i, let site := Merged.rowSite V R z u opening.rows order i
    ∀ (g : Fin site.work → Bool) obs, site.observe (Inherited.bits g (Merged.rowInput V R bank z u opening.rows order i))=some obs →
      ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F
  fit : ∀ i, let site := Merged.rowSite V R z u opening.rows order i
    ∀ (g : Fin site.work → Bool) obs, site.observe (Inherited.bits g (Merged.rowInput V R bank z u opening.rows order i))=some obs →
      (obs.filterMap Prod.snd).length < 2^opening.report.digits
  openingTime : opening.stage.cost (pub 0).val (readings mem) ≤ ticks
  wide : 2*Fintype.card F<w
  privateRoom : 2*Fintype.card F<fuel
  oneWord : 1 ≤ TeamScales.width length (1/2)
  wordCap : TeamScales.width length (1/2) ≤ burst
  choiceCap : length^25 ≤ clock
  sources : ∀ opened : Evaluator.Returns OpenSuffix.code pub mac regs mem,
    readings opened.val.2.2=opening.stage.image (pub 0).val (readings mem) →
    ∀ (c : TaskReadback.Matrices F opening.report.digits opening.rows)
      (out : Evaluator.Returns prepareTasks pub mac opened.val.2.1 opened.val.2.2),
    let observed := Reports.rebit opening.rows (out.val.1.flatMap TeamRAM.Event.choices)
    let raw := Reports.image opening.report observed (readings opened.val.2.2)
    (∀ i : Fin opening.rows.length, (observed[i.val]'(by simp [observed])).bits=FiniteScalarRounds.stream F (c i)) →
    ∀ middle : Memory w, readings middle=opening.tasks.published raw → out.val.2.2=Batch.written middle opening.supp opening.count →
    ∃ (X : Cells.Inputs F) (owned : ℕ → Batch.Owned Orig),
      PacketSources V R bank z u opening order codec raw c X owned out.val.2.2 length ∧
      traceCost opened.val.1+traceCost out.val.1+X.validatorCost pub out.val.2.2+X.scalarCost+(Y).cost ≤ ticks

variable {V R routed bank z u header profile cells cables maxRows stride entry params codec pub regs mem length ticks burst clock}

/-- Exact bounded field contribution of this passing team. The proof uses
only the native return history, the actual report sources and measured clocks. -/
theorem Physical.passing_public
    (H : Physical V R routed bank z u header profile cells cables maxRows stride entry params codec pub regs mem length ticks burst clock)
    (fixed : ∀ p, L.table p=entry) (decoded : V.readPublic R z=routed.1) (original : CubePacket.Prepared Y pub mem)
    (pad : (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem)) :
    boundedWeight pub lib ret fuel code regs mem ticks burst clock=V.ownedPublicValue R entry bank z u := by
  let A := H.opening
  obtain ⟨opened,E,image,bits,calcValue⟩ := passing_factors_for pub length regs mem A.stage A.ready A.arena A.reserved A.deckEnd Y
    original A.report A.rows A.tasks A.supp A.count A.controls A.openPlace A.writePlace A.gap A.source A.scalarCount codec
    ticks burst clock pad H.openingTime H.wide H.privateRoom H.oneWord H.wordCap H.choiceCap
  have held := original.transfer Y (OpenSuffix.placed_words A.stage A.arena A.reserved A.deckEnd Y A.ready A.openPlace opened.property
    A.writePlace.ordered.1 A.writePlace.ordered.2.2.2 A.gap A.writePlace.operands)
  let raw (c) := Reports.image A.report (Reports.rebit A.rows ((E c).val.1.flatMap TeamRAM.Event.choices)) (readings opened.val.2.2)
  have middle (c) := TaskReadback.return_image pub mac Y A.report A.rows A.tasks A.supp A.count A.controls
    opened.val.2.1 opened.val.2.2 (A.source _ image) A.writePlace held (E c)
  choose mid published splice using middle
  have receipt (c) := H.sources opened image c (E c) (bits c) (mid c) (published c) (splice c)
  choose X owned hX time using receipt
  have native := calcValue X fun c => ⟨(hX c).prepared,(hX c).cube,time c⟩
  have scores (c) := (hX c).host_rows V R bank z u A H.order codec (raw c) c (X c) (owned c) (published c) (splice c)
  have host := Merged.owned_validators V R bank z u A.report.digits A.rows H.order H.localSites H.schemas H.relative H.fieldCodes
    H.locality H.range H.fit
  refine native.trans ?_
  rw [V.ownedPublicValue_signed R routed u header profile cells cables maxRows stride entry params fixed bank z decoded]
  apply congrArg (· * ∏ i,(Y).scalar i)
  exact (Finset.sum_congr rfl fun c _ => scores c).trans (by simpa only [← decoded] using host)

end FiniteEvaluator.OwnedContinuation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveFinishTeam

/-! # The unique transmitted subtotal bank on a genuine joint private candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction TeamContraction.JointHeader CompactMachine CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube
open DiagonalResidueRAM (word)
open scoped BigOperators Classical

variable {axes box lanes selectors symbols w T n reserve groups cap dim width : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}

/-- A fixed routing, pin and original private candidate as the shared claim is
varied. Every native prefix carries its actual report and builder memory. The
selected operand receipt counts that same source candidate at each possible claim. -/
structure PositiveClaimCandidate (id : TableEntry axes box lanes selectors symbols → ℕ)
    (gen : Fragment IO) (n w : ℕ) (p : (PositiveFields reserve axes groups cap T dim width)) where
  /-- Natural subtotal rows of the original physical source. -/
  rows : Fin T → Fin dim → ℕ
  /-- Physical positive teams at each proposed shared claim. -/
  team : (Fin (T*dim*width) → Bool) → Fin T → PositiveTeam id gen n w
  /-- The ordered owned cells of the actual team preparations. -/
  joined : ∀ raw (a : (u : Fin T) → (team raw u).Prefix),
    JoinedCells (fun u => (team raw u).pub) (fun u => (team raw u).postMemory) (fun u => (team raw u).generated) a
  /-- Native prefixes and private bit vectors at each claim. -/
  candidate : ∀ raw, PositiveAssignment (team raw) (joined raw)
  /-- The selected operand and allocation receipt at each post-cell state. -/
  input : ∀ raw u, let S := team raw u
    let a := (candidate raw).1 u
    let mac := install gen n S.routines
    PositiveFields.FinishInput u rows width S.pub mac (cellBank S.pub mac a.2.val.2.1 a.2.val.2.2) a.2.val.2.2
      (p.withSubtotals raw).tallyWords
  widthFit : width ≤ w
  rowFit : ∀ u c, rows u c < 2^width
  sumFit : ∀ c, ∑ u,rows u c < 2^w

namespace PositiveClaimCandidate

variable {p : (PositiveFields reserve axes groups cap T dim width)} (X : PositiveClaimCandidate id gen n w p)

/-- The shared bit vector of this candidate’s actual subtotal rows. -/
abbrev canonical := PositiveFields.canonicalSubtotals width X.rows

/-- On all actual finishing states, success is equivalent to transmitting the
one true claim. This comparison precedes and is independent of the lead residue. -/
theorem tallyReturns_iff (raw : (Fin (T*dim*width) → Bool)) :
    (∀ u, (X.team raw u).tallyReturns ((X.candidate raw).1 u)) ↔ raw=X.canonical :=
  PositiveFields.finishes_iff (p.withSubtotals raw) X.rows _ _ _ _ (X.input raw) X.widthFit X.rowFit X.sumFit

/-- The original private cell bank at its true reports. -/
noncomputable abbrev canonicalCellWeight := (X.joined X.canonical (X.candidate X.canonical).1).privateWeight (X.candidate X.canonical).2

/-- For this passing private candidate, the full positive predicate forces and
is forced by its canonical raw field. No condition is imposed on residue values. -/
theorem pass_iff (ok : X.canonicalCellWeight ≠ 0) (raw : (Fin (T*dim*width) → Bool)) :
    positivePass (X.team raw) (X.joined raw) (X.candidate raw) ↔ raw=X.canonical := by
  constructor
  · intro accepted
    exact (X.tallyReturns_iff raw).mp accepted.2
  · rintro rfl
    exact ⟨ok,(X.tallyReturns_iff X.canonical).mpr rfl⟩

/-- The selected native finish used by the actual entry reader stores the sum
of this original candidate's counts at every numbered bit of its fixed output. -/
theorem finish_output (raw : (Fin (T*dim*width) → Bool)) (pass : positivePass (X.team raw) (X.joined raw) (X.candidate raw))
    (u : Fin T) (c : Fin dim) (j : ℕ) (hj : j<w) :
    let h := X.input raw u
    ((X.team raw u).finish ((X.candidate raw).1 u) (pass.2 u)).val.2.2
      (h.post.localBase+dim+T*dim+dim+dim+1+(c.val*w+j)) = word w (((∑ v,X.rows v c).testBit j).toNat) := by
  have eq := (X.tallyReturns_iff raw).mp pass.2
  subst raw
  let h := X.input X.canonical u
  obtain ⟨z,_,_,image⟩ := h.complete (PositiveFields.canonical_tallyWords p X.rows) X.rowFit X.sumFit
  have same := PositiveFields.finish_eq ((X.team X.canonical u).finish ((X.candidate X.canonical).1 u) (pass.2 u)) z
  rw [same]
  exact image c j hj

/-- Forget the only returning shared claim while retaining the full source
candidate. The inverse installs the prescribed digits in precisely its native
prefix family, so the reader can reuse the returned memory above. -/
def sourceClaimEquiv {Source : Type*} (A : Source → PositiveClaimCandidate id gen n w p)
    (ok : ∀ a,(A a).canonicalCellWeight ≠ 0) :
    (Σ a : Source, {raw : (Fin (T*dim*width) → Bool) // positivePass ((A a).team raw) ((A a).joined raw) ((A a).candidate raw)}) ≃ Source where
  toFun x := x.1
  invFun a := ⟨a,(A a).canonical,((A a).pass_iff (ok a) _).mpr rfl⟩
  left_inv := by
    rintro ⟨a,raw,h⟩
    exact congrArg (Sigma.mk a) (Subtype.ext (((A a).pass_iff (ok a) _).mp h).symm)
  right_inv _ := rfl

end PositiveClaimCandidate
end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSupportedParsedFields

/-! # Recovering the actual header and pin on joint pre-call support -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open TeamContraction TeamContraction.ProcessorSlots CellMacro.Generator BorderVNP.Cube

variable {X : Type} {R n w axes box lanes selectors symbols : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {positive support : X → Prop} (U : {x // positive x} → Fin (R+1) → PinStart gen n w)
    (prepared : ∀ x : {x // positive x}, support x.val ↔ jointSupport id (U x))
    (T : {x // positive x ∧ support x} → Fin (R+1) → PositiveTeam id gen n w)
    (same : ∀ x u, (T x u).start=U ⟨x.val,x.property.1⟩ u)

/-- The pre-call domain used by the signed contraction is restricted to
shared wires at which every team can return. Removing that restriction after
choosing the whole tuple of returns preserves the wires and every return. -/
noncomputable def positivePrefixes :
    JointBeforeCells T ≃ ((x : {x // positive x}) × ((u : Fin (R+1)) → (U x u).Prefix id)) := by
  let e : {x // positive x ∧ support x} ≃ {x : {x // positive x} // jointSupport id (U x)} :=
    ⟨fun x => ⟨⟨x.val,x.property.1⟩,(prepared _).1 x.property.2⟩,
     fun x => ⟨x.val.val,x.val.property,(prepared x.val).2 x.property⟩,fun _ => rfl,fun _ => rfl⟩
  let retitle := Equiv.sigmaCongrLeft' (β:=fun x => (u : Fin (R+1)) → (T x u).Prefix) e
  exact retitle.trans (supportedPrefixes U (fun x => T (e.symm x)) fun x u => same (e.symm x) u)

/-- Every physical exterior bit survives the inverse reindexing. -/
theorem positivePrefixes_symm_wire (a : (x : {x // positive x}) × ((u : Fin (R+1)) → (U x u).Prefix id)) :
    ((positivePrefixes U prepared T same).symm a).1.val = a.1.val := rfl

private theorem castPrefixReturn {A B : PinStart gen n w} (eqn : A=B) (v : A.Prefix id) :
    ((Equiv.cast (congrArg (fun z : PinStart gen n w => z.Prefix id) eqn) v).2.val) = v.2.val := by
  subst B
  rfl

private theorem castPrefixDigits {A B : PinStart gen n w} (eqn : A=B) (v : A.Prefix id) :
    List.ofFn ((Equiv.cast (congrArg (fun z : PinStart gen n w => z.Prefix id) eqn) v).1) = List.ofFn v.1 := by
  subst B
  rfl

/-- Support proofs leave the actual returned chronological trace and memory intact. -/
theorem positivePrefixes_symm_return (a : (x : {x // positive x}) × ((u : Fin (R+1)) → (U x u).Prefix id))
    (u : Fin (R+1)) : (((positivePrefixes U prepared T same).symm a).2 u).2.val = (a.2 u).2.val := by
  let x : {x // positive x ∧ support x} := ⟨a.1.val,a.1.property,(prepared a.1).2 (fun v => ⟨a.2 v⟩)⟩
  exact castPrefixReturn (same x u).symm (a.2 u)

/-- Every actual pin guess retains its original physical digit order. -/
theorem positivePrefixes_symm_digits (a : (x : {x // positive x}) × ((u : Fin (R+1)) → (U x u).Prefix id))
    (u : Fin (R+1)) : List.ofFn (((positivePrefixes U prepared T same).symm a).2 u).1 = List.ofFn (a.2 u).1 := by
  let x : {x // positive x ∧ support x} := ⟨a.1.val,a.1.property,(prepared a.1).2 (fun v => ⟨a.2 v⟩)⟩
  exact castPrefixDigits (same x u).symm (a.2 u)

end RoutingISA.Evaluator.PinStart

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ i, (args i).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
    (width : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation "Cube" => Physical.Broadcast axes groups cap
local notation "Claim" => (Fin ((R+1)*dim*tally) → Bool)
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable {box lanes selectors symbols : ℕ} {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)

/-- The entire remaining physical exterior and its actual returning
preparations at a specified raw pin and parsed positive header. -/
abbrev ParsedPreCall (id : TableEntry axes box lanes selectors symbols → ℕ)
    (i : Fin d → Bool) (p : PositiveFields reserve axes groups cap (R+1) dim tally) :=
  (ext : HeaderExterior L p.bits) × pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p,ext⟩) i

variable {Hist : Type} {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
    (code : Hist ↪ (Fin reserve → Bool))
    (valid : ∀ (i : Fin d → Bool) (p : PositiveFields reserve axes groups cap (R+1) dim tally),
      ParsedPreCall G args live L fixed hw size base fit width U ib hb sb pinWidth id i p → ∃ q, code q=p.profile)
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args live L fixed hw size base fit width U ib hb sb pinWidth id i ⟨code q,c,claim⟩) ≃
      Σ v : Route q,Report i q v)

local notation3 (prettyPrint := false) "prep" => jointPreparedFields (id := id) (gen := gen) G args live L fixed hw size base fit width U ib hb sb
  pinWidth code valid routed

/-- Inverse decoding restores the entire physical exterior supplied by the
routing inverse, including every relay bit and every unused packet position. -/
theorem jointPreparedFields_symm_wire (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) :
    ((prep).symm ⟨i,q,v,c,a⟩).1.val = ((routed i q c).symm ⟨v,a⟩).2.1.val := rfl

/-- The receiver sees this same published profile, cube declaration and
subtotal bank on each participating link of a restored shared history. -/
theorem jointPreparedFields_symm_header (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) (block : Block (R+1)) :
    observed L ((prep).symm ⟨i,q,v,c,a⟩).1.val block =
      ((⟨code q,((routed i q c).symm ⟨v,a⟩).1,c⟩ : Fields)).bits := by
  rw [jointPreparedFields_symm_wire]
  exact ((routed i q c).symm ⟨v,a⟩).2.1.property block

/-- The restored preparation uses precisely this raw substituted index at
the lead team; all other teams use the unique empty guess. -/
theorem jointPreparedFields_symm_pin (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) (u : Fin (R+1)) :
    let z := (prep).symm ⟨i,q,v,c,a⟩
    (z.2 u).1 = (Equiv.arrowCongr (finCongr (pinWidth z.1 u).symm) (Equiv.refl Bool))
      ((G.jointGuess ib hb sb).symm i u) := rfl

/-- The returned trace, registers and RAM are those reconstructed by the
routing inverse. In particular this reindexing adds no private decisions. -/
theorem jointPreparedFields_symm_return (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) (u : Fin (R+1)) :
    let z := (prep).symm ⟨i,q,v,c,a⟩
    (z.2 u).2.val = (((routed i q c).symm ⟨v,a⟩).2.2 u).val := rfl

variable {support : (Exterior R r link → Bool) → Prop}
    (prepared : ∀ x : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext},
      support x.val ↔ PinStart.jointSupport id (U x))
    (T : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext ∧ support ext} →
      Fin (R+1) → PositiveTeam id gen n w)
    (same : ∀ x u, (T x u).start=U ⟨x.val,x.property.1⟩ u)

/-- The joint pre-call histories used by the actual clocked bodies, including
the physical-support restriction in the positive sum. The inverse supplies a
genuine reaching preparation for each team at its actual substituted pin. -/
noncomputable def supportedPreparedFields :
    JointBeforeCells T ≃ PreparedFields (Fin d → Bool) Hist Claim Route Report :=
  (PinStart.positivePrefixes U prepared T same).trans prep

local notation3 (prettyPrint := false) "decoded" => supportedPreparedFields G args live L fixed hw size base fit width
  U ib hb sb pinWidth code valid routed prepared T same

/-- On supported physical teams, inverse decoding gives the exact original
complete exterior, including all the unobserved routing and padding positions. -/
theorem supportedPreparedFields_symm_wire (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) :
    ((decoded).symm ⟨i,q,v,c,a⟩).1.val = ((routed i q c).symm ⟨v,a⟩).2.1.val := rfl

/-- The real supported team path has the very trace, register file and memory
reconstructed by the routed return for this pin, history and proposed subtotal. -/
theorem supportedPreparedFields_symm_return (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) (u : Fin (R+1)) :
    let z := (decoded).symm ⟨i,q,v,c,a⟩
    (z.2 u).2.val = (((routed i q c).symm ⟨v,a⟩).2.2 u).val :=
  PinStart.positivePrefixes_symm_return U prepared T same ((prep).symm ⟨i,q,v,c,a⟩) u

private theorem ofFn_digits_cast {d e : ℕ} (h : d=e) (f : Fin d → Bool) :
    List.ofFn ((Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)) f) = List.ofFn f := by
  subst e
  rfl

/-- The exact pin guessed on the supported team in the inverse image of a
substituted row, with the authentic empty pin stream away from team zero. -/
theorem supportedPreparedFields_symm_digits (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) (u : Fin (R+1)) :
    let z := (decoded).symm ⟨i,q,v,c,a⟩
    List.ofFn (z.2 u).1 = List.ofFn ((G.jointGuess ib hb sb).symm i u) := by
  exact (PinStart.positivePrefixes_symm_digits U prepared T same ((prep).symm ⟨i,q,v,c,a⟩) u).trans
    (ofFn_digits_cast (pinWidth _ u).symm _)

/-- Reading the decoder in the forward direction identifies all physical
exterior bits and the exact original preparation on every supported team,
including histories whose later contraction weight vanishes. -/
theorem supportedPreparedFields_read (z : JointBeforeCells T) :
    let out := decoded z
    let seen := (routed out.1 out.2.1 out.2.2.2.1).symm ⟨out.2.2.1,out.2.2.2.2⟩
    z.1.val=seen.2.1.val ∧ ∀ u : Fin (R+1),
      (z.2 u).2.val=(seen.2.2 u).val ∧ List.ofFn (z.2 u).1=List.ofFn ((G.jointGuess ib hb sb).symm out.1 u) := by
  obtain ⟨⟨i,q,v,c,a⟩,rfl⟩ := (decoded).symm.surjective z
  dsimp only
  rw [(decoded).apply_symm_apply ⟨i,q,v,c,a⟩]
  exact ⟨supportedPreparedFields_symm_wire G args live L fixed hw size base fit width U ib hb sb pinWidth code
    valid routed prepared T same i q v c a,fun u => ⟨supportedPreparedFields_symm_return G args live L fixed hw size
    base fit width U ib hb sb pinWidth code valid routed prepared T same i q v c a u,
    supportedPreparedFields_symm_digits G args live L fixed hw size base fit width U ib hb sb pinWidth code
      valid routed prepared T same i q v c a u⟩⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end
