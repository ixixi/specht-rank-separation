module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0486B
public import OAI.Computability.BorderVNP.PlaneProof.S0459
public import OAI.Computability.BorderVNP.PlaneProof.S0474B
public import OAI.Computability.BorderVNP.PlaneProof.S0487
public import OAI.Computability.BorderVNP.PlaneProof.S0460
public import OAI.Computability.BorderVNP.PlaneProof.S0250
public import OAI.Computability.BorderVNP.PlaneProof.S0452
public import OAI.Computability.BorderVNP.PlaneProof.S0282
public import OAI.Computability.BorderVNP.PlaneProof.S0452B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalSignedGridSourceCost

/-! # The three physical input costs of the staged signed terminal packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.Inherited Packing.SewnField
open Packing.CellAddressCircuit Packing.Inherited.FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Shortening.PublicCapacity VPVNP.VerifierNetwork PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200

variable {I X Geo Move : Type} [Fintype I] [Fintype X] [Fintype Geo] [Fintype Move]
    {R r t pins link inner n tiles groups copies : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge) (htiles : 0 < tiles) (mult : groups*copies=R+1)
    (hg : 0<blockWidth (r*n) tiles) (small : blockWidth (r*n) tiles ≤ link)
    (shape : Shape) {q d C b w J reserve : ℕ} (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C)
    (cf : C ≤ 2^b) (fmt : Format) (read : RouteRows.Pins Move q (d+1) shape.sites shape.edges w → Geo)
    (vf : shape.sites ≤ 2^w) (host width : Fin (groups*tiles) → ℕ) (mark : ℕ → ℕ → ℕ)

local notation "live" => (R+1)*tiles
local notation "p" => (⟨R,r,G.program.length+t,link,blockWidth (r*n) tiles,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "F" => TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=shape.edges)
  vf cf host width
local notation3 (prettyPrint := false) "B" => FieldExport.fields F p mark
local notation3 (prettyPrint := false) "primary" => frozenPrimary (X:=X) (reserve:=reserve) enum number cf fmt read
local notation3 (prettyPrint := false) "source" => stagedSource B (FieldExport.withSewnFields primary)
local notation3 (prettyPrint := false) "saved" => Retained.Terminal.saved (X:=X) (reserve:=reserve) (Geo:=Geo)
  (a:=shape.sites) (w:=w) (d:=w) fmt

variable (present : Fin shape.edges → Wires Move q d shape.sites shape.edges w b)
local notation3 (prettyPrint := false) "raw" => Grid.physicalOperands G htiles mult hg small F mark present
local notation3 (prettyPrint := false) "past" => stagedHistory (s:=shape.sites) (w:=w)
  (Sewn.terminalHistory (Geo:=Geo) fmt (F).sites raw)

omit [Fintype I] in
/-- The signed packet counts the real scanned site extents, retained bus,
and both exterior-fragment passes at the same physical grid dimensions.
Together they are linear in the actual routing rectangle at fixed word width. -/
theorem signedGridSource_size {L : ℕ} (key : keyWidth q (d+1) ≤ L) (cells : b ≤ L) (bits : w ≤ L)
    (logs : Nat.clog 2 (routingRows shape C J live) ≤ L) :
    (source).size+(saved).size+(past).size ≤ 1900000*routingRows shape C J live*(L+1)^3 := by
  let rows := routingRows shape C J live
  have base : 1+count shape.sites (shape.edges+(p).slots) live C ≤ rows := by
    change 1+count shape.sites (shape.edges+4*(R+1)*tiles) live C ≤ 1+count shape.sites (shape.edges+4*live) live C+J+live
    rw [Nat.mul_assoc 4]
    omega
  have first := frozen_staged_cost (X:=X) (reserve:=reserve) enum number cf fmt read p vf
    host width mark base key cells bits logs
  have last := Grid.staged_physical_history_cubic (Geo:=Geo) G htiles mult hg small shape F mark present fmt J bits logs
  apply (Nat.add_le_add first last).trans
  change 433004*rows*(L+1)^3+1463400*rows*(L+1)^3 ≤ 1900000*rows*(L+1)^3
  rw [←Nat.add_mul,←Nat.add_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExteriorPrefixBanks

/-! # Reordering the actual exterior, joint preparations, cell banks and subtotal guesses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open TeamContraction TeamContraction.ProcessorSlots CellMacro.Generator BorderVNP.Cube
open scoped Classical

variable {R n w axes b h K s : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    {X Raw Hist Claim : Type} {Route : Hist → Type} {Bank : Hist → Type}
    {Report : (i : Raw) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (J : ∀ x (p : (u : Fin (R+1)) → (S x u).Prefix),
      JoinedCells (fun u => (S x u).pub) (fun u => (S x u).postMemory) (fun u => (S x u).generated) p)

/-- A prefix ends before any local cell validator or subtotal check.
It includes the real exterior and all teams' pin, geometry and route returns. -/
abbrev JointBeforeCells := (x : X) × ((u : Fin (R+1)) → (S x u).Prefix)

/-- The substituted raw pin, public history, routed cube payload, subtotal
header and arbitrarily proposed local report digits of the prefix. -/
abbrev PreparedFields (Raw Hist Claim : Type) (Route : Hist → Type)
    (Report : (i : Raw) → (q : Hist) → Route q → Type) :=
  (i : Raw) × (q : Hist) × (v : Route q) × Claim × Report i q v

variable (prep : JointBeforeCells S ≃ PreparedFields Raw Hist Claim Route Report)
    (banks : ∀ f : PreparedFields Raw Hist Claim Route Report,
      (J (prep.symm f).1 (prep.symm f).2).Private ≃ Bank f.2.1)

/-- The original unfiltered native assignment on the physical wire and RAM
states corresponding to these transmitted fields and this guessed private bank. -/
noncomputable def sourceCandidate (i : Raw) (q : Hist) (v : Route q × Bank q) (r : Report i q v.1) (c : Claim) :
    let p := prep.symm ⟨i,q,v.1,c,r⟩
    PositiveAssignment (S p.1) (J p.1) :=
  ⟨(prep.symm ⟨i,q,v.1,c,r⟩).2,(banks ⟨i,q,v.1,c,r⟩).symm v.2⟩

/-- The return predicate on that same unaltered native assignment. -/
def sourcePass (i : Raw) (q : Hist) (v : Route q × Bank q) (r : Report i q v.1) (c : Claim) : Prop :=
  let p := prep.symm ⟨i,q,v.1,c,r⟩
  positivePass (S p.1) (J p.1) (sourceCandidate S J prep banks i q v r c)

/-- First decode the prefix alone, then move the local private vectors next
to their payloads. The report and claim fields stay free until the actual
positive predicate on their original native prefix has been applied. -/
noncomputable def acceptedPrefixBankEquiv :
    AcceptedExterior S J ≃
      ((i : Raw) × (q : Hist) × (v : Route q × Bank q) × (r : Report i q v.1) ×
        {c : Claim // sourcePass S J prep banks i q v r c}) := by
  let B := fun z : JointBeforeCells S => (J z.1 z.2).Private
  let whole : (Σ z : JointBeforeCells S, B z) ≃ Σ f : PreparedFields Raw Hist Claim Route Report, Bank f.2.1 :=
    (Equiv.sigmaCongrLeft' (β:=B) prep).trans (Equiv.sigmaCongrRight banks)
  let test (f : Σ f : PreparedFields Raw Hist Claim Route Report, Bank f.2.1) :=
    sourcePass S J prep banks f.1.1 f.1.2.1 (f.1.2.2.1,f.2) f.1.2.2.2.2 f.1.2.2.2.1
  let collect : AcceptedExterior S J ≃ {z : Σ z : JointBeforeCells S, B z // test (whole z)} :=
    { toFun a := by
        let z : Σ z : JointBeforeCells S, B z := ⟨⟨a.1,a.2.val.1⟩,a.2.val.2⟩
        refine ⟨z,?_⟩
        have eq := whole.symm_apply_apply z
        have same : positivePass (S (whole.symm (whole z)).1.1) (J (whole.symm (whole z)).1.1)
            ⟨(whole.symm (whole z)).1.2,(whole.symm (whole z)).2⟩ := by rw [eq]; exact a.2.property
        exact same
      invFun z := by
        refine ⟨z.val.1.1,⟨⟨z.val.1.2,z.val.2⟩,?_⟩⟩
        have same : positivePass (S (whole.symm (whole z.val)).1.1) (J (whole.symm (whole z.val)).1.1)
            ⟨(whole.symm (whole z.val)).1.2,(whole.symm (whole z.val)).2⟩ := z.property
        exact whole.symm_apply_apply z.val ▸ same
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let spell : {f // test f} ≃ ((i : Raw) × (q : Hist) × (v : Route q × Bank q) ×
      (r : Report i q v.1) × {c : Claim // sourcePass S J prep banks i q v r c}) :=
    { toFun a := ⟨a.val.1.1,a.val.1.2.1,(a.val.1.2.2.1,a.val.2),a.val.1.2.2.2.2,a.val.1.2.2.2.1,a.property⟩
      invFun a := ⟨⟨⟨a.1,a.2.1,a.2.2.1.1,a.2.2.2.2.val,a.2.2.2.1⟩,a.2.2.1.2⟩,a.2.2.2.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (collect.trans (Equiv.subtypeEquivOfSubtype (p:=test) whole)).trans spell

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeProfilePrefix

/-! # Every returning pre-call path has a genuine decoded geometry history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit CellMacro.Generator BorderVNP.Cube BorderVNP.Cube.Tally
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0481 (before_iff)

variable {dim box lanes selectors symbols n w k : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    {gen : Fragment IO} {pub : Arg → Word w} {routines : TeamOpcode.Macros w 8}
    (f : BroadcastFrame) {bank : Bank w} {initial : Memory w} {trace z saved}
local notation "mac" => install gen n routines

/-- The public history check occurs before all private cells and before any
subtotal test. Extract its genuine returning execution from an arbitrary
returned pre-call path, even when that path's future contribution vanishes. -/
theorem profile_from_preparation (boot : Runs pub mac JointHeader.bootHeader bank initial trace z saved)
    (stable : f.Stable (readings z)) (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin k → Bool) ≃ Pins.Return pub mac (Function.update z 10 (saved f.dst)) saved)
    (bits : Fin k → Bool) (p : SignedPreps id pub routines gen n _ saved pins bits) :
    Nonempty (Returns (withStartup pinGeometry) pub mac bank initial) := by
  let stages := (SignedPrep.visitsEquiv id pub mac (pins bits).val.2.1 (pins bits).val.2.2).symm p
  obtain ⟨g,mg,ge,_,_,geo,_⟩ := Runs.seq_iff.mp ((before_iff dim (selectorWidth dim selectors lanes)).mp stages.profile.property)
  obtain ⟨_,_,pre,head,_,start,copy⟩ := Runs.seq_iff.mp boot
  exact ⟨⟨(dispatchPrefix f saved pre head++((pins bits).val.1++ge),g,mg),
    (evaluation_startup_iff f pinGeometry start copy stable positive).mpr ⟨_,rfl,(pins bits).property.seq geo⟩⟩⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteGuardColumns

/-! # The exact source-row columns of the label and budget guards -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Transmission Packing.Directory

variable {w R : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {width : I → ℕ}

/-- All seven source columns fit before any group or data writer executes. -/
theorem SlottedWriter.source_words (P : SlottedWriter a D pp lp pins pub slotted base cell id width)
    (arenaFit : a.stop < 2^w) (i : Fin (D.directory pp lp).length) :
    ∀ x ∈ (D.directory pp lp)[i.val].words, x < 2^w := by
  obtain ⟨_,_,_,_,_,_,_,stop⟩ := a.writer_order
  obtain ⟨_,_,_,_,bank,_⟩ := a.separated
  apply D.populated_words_fit_of_slabs pp lp P.destinations P.fields P.tailRoom
  · rw [P.teams,← P.pinFrame.teams]
    exact (slotted _).isLt.le
  · rw [P.processors,← P.pinFrame.processors]
    exact (slotted _).isLt.le
  · have fields := P.destinations.fields
    omega
  · rw [P.literal,← P.pinFrame.literal]
    exact (slotted _).isLt
  · intro k
    rw [P.placement.entry]
    have := (cell (P.placement.key k)).isLt
    obtain ⟨_,labels,grp,own,pair,host,rec,_⟩ := a.writer_order
    omega
  · intro k
    rw [P.placement.entry,← P.placement.width_eq k]
    have h := (DataSlabs.base_end_le cell id width (P.placement.key k)).trans (P.slabs _)
    have scale := Nat.le_mul_of_pos_left a.cellStride (Nat.zero_lt_of_lt (cell (P.placement.key k)).isLt)
    change a.cellBank+a.cells*a.cellStride < 2^w at arenaFit
    exact h.trans (by omega)

/-- Match each row in the actual pre-label publication with the true receiver and width used
by the group histogram. The source slab allocation supplies the original word bounds. -/
theorem SlottedWriter.guard_columns (P : SlottedWriter a D pp lp pins pub slotted base cell id width)
    (arenaFit : a.stop < 2^w) :
    let rows := D.directory pp lp
    let frame := (pub 0).val
    let mem := ISA.publish slotted frame base rows
    let dir := LabelIndex.layout frame (readings mem)
    dir.deliveryCount=rows.length ∧ ∀ i : Fin rows.length, LabelIndex.deliveryAt dir (readings mem) i.val =
      (rows[i.val].cell,rows[i.val].width) := by
  intro rows frame mem dir
  have low := P.rawStart
  have high := P.rawEnd
  obtain ⟨hh,lab,grp,own,pair,host,rec,stop⟩ := a.writer_order
  have start : frame+9 < base := by dsimp only [frame]; omega
  have num : rows.length < 2^w := by change base+rows.length*7 ≤ _ at high; omega
  have f8 : dir.deliveries=base := by
    change readings mem (frame+8)=base
    have keep : mem (frame+8)=slotted (frame+8) := by
      rw [show mem=ISA.publish slotted frame base rows from rfl,ISA.publish,Function.update_of_ne (by omega : frame+8 ≠ frame+9),
        ISA.putWords_outside _ _ _ _ (.inl (by omega))]
    exact (congrArg Fin.val keep).trans P.pointers.1
  refine ⟨(congrArg Fin.val (ISA.publish_read slotted frame base rows start).1).trans (DiagonalResidueRAM.word_val _ _ num),?_⟩
  intro i
  have atRow := Packing.CableTriples.deliveryAt_publish slotted frame dir rows (by rw [f8]; exact start) i
    (P.source_words arenaFit i)
  rw [f8] at atRow
  exact atRow

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteCompleteSchedule

/-! # Complete success and inverse readback of the physical public group schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical TeamContraction Transmission

variable {w R : ℕ} {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r : Bank w} {slotted : Memory w}
variable {base controls team ticks : ℕ} {decl : LengthDeclaration ar.n ar.header.d} {ok : Prop}
variable {group : Fin ar.header.d → Fin (R+1)} {owner : ℕ → Fin (R+1)} {pins : Pins.Layout} {input : ℕ → ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}

local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base (D.directory pp lp)
local notation "entries" => List.length (D.directory pp lp)
local notation "g" => ar.sharedRows (Fin.val (pub 0)) (Fin.val (Prod.fst decl)) (List.length (D.directory pp lp))
local notation "selectorBits" => Tally.selectorWidth ar.n ar.K ar.h

/-- The state properties discharged by the true first nine native passes. -/
def WriterSources (ar : CubeArena.Layout) (frame controls team R : ℕ) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (args : Arg → ℕ) (input orig m : ℕ → ℕ) (w : ℕ) : Prop :=
  NativeEntry ar frame controls decl.1 R input orig m ∧
    DirectorySources ar frame controls decl.1
      (fun z => ar.ScannerWords frame team decl.1.val (fun x => (group x).val) args z decl.2) w m

/-- The actual shared writer and the true source inventory retained by a normal native return. -/
structure ReturnedWriters (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (pins : Pins.Layout) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r t : Bank w}
    {m mt : Memory w} {es : List (TeamRAM.Event w)}
    (H : WriterHistory ar.n (Tally.selectorWidth ar.n ar.K ar.h) pub mac r m es t mt) : Prop where
  emission : PreparedEmission ar D pp lp owner decl group pins pub H.dataInput
  low : ∀ x < ar.header.header, H.dataInput x = m x
  written : (ar.sharedRows (pub 0).val decl.1.val (D.directory pp lp).length).Emitted
    (readings H.sharedInput) (readings mt)

/-- Final shared writer source facts, on the actual reached intermediate RAM. -/
theorem ReturnedWriters.shared_inputs {t : Bank w} {mt : Memory w} {es : List (TeamRAM.Event w)}
    {H : WriterHistory ar.n selectorBits pub mac r initialRAM es t mt}
    (cert : ReturnedWriters ar D pp lp owner decl group pins H) :
    (g).Fields (readings H.sharedInput) ∧ (g).Fits w (readings H.sharedInput) ∧
      SymbolFrame g (readings H.sharedInput) ar.header.blocks ar.K ar.h decl group := by
  rw [H.dataImage cert.emission.demand.ready]
  exact ⟨cert.emission.sharedFields,cert.emission.sharedFit,cert.emission.symbols⟩

/-- Successful native executions are exactly those admitted by the real prefix. Both directions
use the slotted input, decoded group/cell/label-pair directories and physically computed writer addresses. -/
theorem SlottedWriter.complete_schedule (P : SlottedWriter ar D pp lp pins pub slotted base cell id width)
    (first : TestRun pub mac (.block (beforeWriters ar.n selectorBits)) r initialRAM ticks ok (fun z =>
      WriterSources ar (pub 0).val controls team R decl group (readings pub) input (readings initialRAM) z.mem w))
    (cells : ∀ c < ar.cells, ar.receivingOwner (pub 0).val decl.1 R input c = owner c)
    (low : (pub 0).val+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1)
    (cap : ok → ∀ p j, decl.2 p j ≤ ar.header.cap)
    (rows : entries+ar.header.d.choose 2 ≤ ar.maxRows) (fit : ar.stop < 2^w) :
    (ok → ∃ es t mt, ∃ H : WriterHistory ar.n selectorBits pub mac r initialRAM es t mt,
      ReturnedWriters ar D pp lp owner decl group pins H ∧
      traceCost es ≤ ticks + (DataWriter.setup.slots+entries*(DataWriter.step.slots+1)+5+SharedRows.budget ar.header.d)) ∧
    (∀ {es t mt}, Runs pub mac (scheduleGroups ar.n selectorBits) r initialRAM es t mt → ok ∧
      ∃ H : WriterHistory ar.n selectorBits pub mac r initialRAM es t mt, ReturnedWriters ar D pp lp owner decl group pins H) := by
  have cert {dataReg : Bank w} {data : Memory w} (pass : ok)
      (entry : WriterSources ar (pub 0).val controls team R decl group (readings pub) input (readings initialRAM) (readings data) w) :=
    P.emission mac dataReg entry.1 entry.2 cells low axes (cap pass) rows fit
  constructor
  · intro pass
    obtain ⟨ps,u,mu,rs,cost,entry⟩ := first.complete pass
    have out := cert (dataReg := u) pass entry
    let emit := DataWriter.layout (readings pub) (readings mu)
    let sharedInput := DataWriter.publish emit pub mu
    have rd := out.demand.ready
    obtain ⟨ds,v,dataRun,dataTicks⟩ := DataWriter.program_runs pub mac u mu rd.frame rd.teams rd.stride rd.output rd.separate rd.rows
    obtain ⟨ss,t,mt,sharedRun,sharedTicks,emitted⟩ :=
      SharedRows.run_program pub mac g v sharedInput out.sharedFit rfl out.sharedFields
    let H := WriterHistory.mk (n := ar.n) (bits := selectorBits) u mu v sharedInput ps ds ss rs dataRun sharedRun rfl
    have kept (x : ℕ) (hx : x < ar.header.header) : mu x = initialRAM x := Fin.ext (entry.1.low x hx)
    refine ⟨ps++(ds++ss),t,mt,H,⟨out,kept,emitted⟩,?_⟩
    rw [cost_append,cost_append]
    have count : emit.count = entries := out.demand.count.symm
    change traceCost ds ≤ DataWriter.setup.slots+emit.count*(DataWriter.step.slots+1)+5 at dataTicks
    rw [count] at dataTicks
    change traceCost ss ≤ SharedRows.budget ar.header.d at sharedTicks
    omega
  · intro es t mt run
    obtain ⟨H⟩ := scheduleGroups_writerHistory run
    obtain ⟨pass,entry⟩ := first.sound H.prefixRun
    have out := cert (dataReg := H.dataRegs) pass entry
    have shared := H.emitted out.demand.ready g rfl out.sharedFit out.sharedFields
    rw [← H.dataImage out.demand.ready] at shared
    exact ⟨pass,H,out,fun x hx => Fin.ext (entry.1.low x hx),shared⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedSlottedNetwork

/-! # The signed writer at a returned network geometry and private placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank
open scoped Classical BigOperators

private theorem placedSize {A : Type*} [Fintype A] {C E : ℕ}
    (sc : A → Fin C) (sw : A → ℕ) (old : Fin E → Fin C) (gap desc : ℕ) (c : Fin C) :
    DataSlabs.size (Sum.elim (Sum.elim sc id) old)
        (Sum.elim (Sum.elim sw (fun _ : Fin C => gap)) (fun _ : Fin E => desc)) c =
      DataSlabs.size sc sw c + gap + ∑ j, if old j=c then desc else 0 := by
  rw [← reservedSize sc sw gap c]
  change (∑ v : (A ⊕ Fin C) ⊕ Fin E, if Sum.elim (Sum.elim sc id) old v = c
    then Sum.elim (Sum.elim sw (fun _ => gap)) (fun _ => desc) v else 0) = _
  rw [Fintype.sum_sum_type]
  rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1400000 in
/-- The reached physical scalar and packet frames plus the retained terminal
geometry determine the writer's real pointers and all receiving slots.
Its size counts the descriptions delivered to the specified cell. -/
noncomputable def signedSlottedWriter {D s p depth k b w d : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {σ : Type*} [Fintype σ] (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (N : Network D P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c, (F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ t, bits (live t)=dir.block) (arena : StartupArena) (u : Fin arena.teams)
    (slot : ℕ) (packet : ReferencePacket w d) (other : Arg → Word w) (origin gap : ℕ)
    {f : BroadcastFrame} {advice : AdviceLayout} {hdr : List Bool} {z : Bank w} {saved profile mid : Memory w}
    (guess : ℕ → Bool) :
    let B := arena.operands u slot packet
    let args := core (withDemandBase (task.routeBank arena.frame other) arena.next) origin task.cube.cables task.cube.cells
    let pub := B.bank args
    let pl := privateLayout arena.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
    let lo := (bases origin task.cube.cables task.cube.cells dir.entries).livePairs
    let sc := Sum.elim (fun v : SuppliedWord N cell => v.1) (id : Fin task.cube.cells → Fin task.cube.cells)
    let sw := Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
    let si := reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)
    B.Fits w → arena.next ≤ origin → arena.next < 2^w → task.cube.records < 2^w →
    (packet.extension (41 : Fin 81)).val = task.cube.hostDirectory →
    arena.next+7*dir.candidates ≤ task.cube.header.header →
    dir.teams=arena.teams → dir.processors=arena.processors → dir.literal=arena.literal → 0<dir.fields →
    dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) → dir.DestinationBounds →
    (∀ c, suppliedSize N cell c+gap+(∑ j, if cell (original j)=c then dir.description else 0) ≤ task.cube.cellStride) →
    ∀ {fields : Pins.ProcessorFields B.layout}, JointHeader.BootHeaderState fields f advice packet pub hdr z saved →
    (∀ j < arena.next, profile j=Pins.preparedMemory B.layout guess saved B.layout.count j) →
    Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings profile) →
    pl.Fits w (readings profile) → pl.Image (readings profile) dir.entries (readings mid) →
    SlottedWriter task.cube dir (Directory.ISA.placement (readings mid) pl.raw) (Directory.ISA.placement (readings mid) lo)
      B.layout pub mid arena.next (Sum.elim sc (cell ∘ original)) (numbered si)
      (Sum.elim sw (fun _ => dir.description)) := by
  intro B args pub pl lo sc sw si fits originLo nextFit recordsFit host rawRoom dt dp dl fieldsPos tail bound
    cap fields boot resident img fit place
  have base : (pub 0).val=arena.frame := B.frameBase_word args fits
  have pointers := slotted_dataFrame task arena u slot packet other origin task.cube.cables task.cube.cells dir.entries
    dir.description gap guess originLo nextFit recordsFit host fits boot resident place
  have placed := img.networkPlacement N cell aux siteID edgeID portID F net ids wireFit dir original live liveWidth
    arena.frame origin gap (readings profile) (readings mid) place fit
  have sep := task.cube.separated
  have headLow : task.cube.header.header ≤ task.cube.packetEnd := by
    unfold CubeArena.Layout.packetEnd CubeHeaderInstall.bankStop CubeHeaderInstall.Inputs.packetBase; omega
  have upto : arena.next ≤ task.cube.pairBase := by omega
  have lower : arena.frame+112 ≤ arena.next := by
    dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]; omega
  refine ⟨pointers.1,?_,?_,?_,dt,fieldsPos,tail,Nat.zero_lt_of_lt u.isLt,dp,dl,?_,?_,placed,bound,?_⟩
  · rw [base]
    exact pointers.2
  · rw [base]; exact lower
  · have len := dir.directory_length_le (Directory.ISA.placement (readings mid) pl.raw) (Directory.ISA.placement (readings mid) lo)
    omega
  · have layout : B.layout.stride = arena.stride := by
      dsimp only [B, StartupArena.operands, Pins.Layout.stride, Pins.Layout.offset, StartupArena.stride]; omega
    rw [layout]
    exact (show arena.frame ≤ arena.next by omega).trans upto
  · change arena.ibase+arena.count ≤ task.cube.pairBase
    exact (show arena.ibase+arena.count ≤ arena.next by unfold StartupArena.next StartupArena.hbase; omega).trans upto
  · intro c
    rw [placedSize, dataSlabs_size]
    exact cap c

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterReturnedOwnedDirectory

/-! # The exact rank-indexed lookup column of the recovered physical assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

/-- Actual installed scanner input of the one recovered assignment, on the real handoff state. -/
theorem SharedWriters.owned_setup (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1)) :
    PhysicalSetup (l := F.layout ar Fin.valEmbedding decl u)
      (bankData q.2 ar.header.packetBase ar.singleBank) (Fin.valEmbedding ∘ owners q.1) ar.powerBase ar.vertexBase
      ar.publicBase (ar.header.header+13) (ar.header.header+13+ar.header.entries) decl.2 (F.pub u) (F.input u) := by
  obtain ⟨_,installed⟩ := handoff.install u
  obtain ⟨words,views⟩ := writer.replayInputs_after_install ar decl group symbols u template id count
    handoff.banks handoff.spacing (handoff.room u) (handoff.table u) (handoff.frame u) (handoff.source u)
    (handoff.fits u) (handoff.fields u) installed
  have room : ar.ReplayRoom w (readings (F.pub u) 0) := handoff.pub u ▸ handoff.room u
  exact ar.replaySetup owners Fin.valEmbedding q u (F.pub u) (F.input u) decl (f.receivedRows g group)
    receipt.observed.1 receipt.observed.2.1 room
    (by simpa only [handoff.pub,receipt.allocation,Function.comp_def,Fin.valEmbedding,Function.Embedding.coeFn_mk] using words)
    (by simpa only [handoff.pub,receipt.allocation,Function.comp_def,Fin.valEmbedding,Function.Embedding.coeFn_mk] using views)

/-- All real returned lookup triples, including their compact chronological ranks,
name the one recovered assignment. Its physically owned singleton and vertex words
and the entire higher constant deck reside in the same returned memory. -/
theorem SharedWriters.owned_readback (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1)) :
    CubeTriple.Readback (l := F.layout ar Fin.valEmbedding decl u)
      (bankData q.2 ar.header.packetBase ar.singleBank) (Fin.valEmbedding ∘ owners q.1)
      ar.powerBase ar.vertexBase ar.publicBase (F.input u) (F.output u) := by
  have setup := writer.owned_setup symbols handoff receipt u
  obtain ⟨_,_,column⟩ := CubeTriple.native_return setup (F.path u)
  exact ⟨column.count,column.pointer,column.triples,(receipt.recovered.completion u).views,column.sourceWords,column.above⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end
