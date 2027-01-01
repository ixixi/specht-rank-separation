module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0503B
public import OAI.Computability.BorderVNP.PlaneProof.S0498B
public import OAI.Computability.BorderVNP.PlaneProof.S0446
public import OAI.Computability.BorderVNP.PlaneProof.S0293
public import OAI.Computability.BorderVNP.PlaneProof.S0473
public import OAI.Computability.BorderVNP.PlaneProof.S0462B
public import OAI.Computability.BorderVNP.PlaneProof.S0489B
public import OAI.Computability.BorderVNP.PlaneProof.S0472B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeRouteCalibratedPreparation

/-! # The physical wire layout obtained from the genuine guarded schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical PackedHistoryCircuit

/-- The common native table fixes both routed directions of every physical block.
The header length is chosen before scheduling and is independent of its payload. -/
def scheduledWire {N r link : ℕ} (tab : TableLayout) (row : ℕ → TableRow) (header : ℕ)
    (teams : N = tab.teams) (enough : 2 < tab.teams)
    (fits : ∀ x y, header+legLoad enough (tab.widthMatrix row) x y+legLoad enough (tab.widthMatrix row) y x ≤ r*link) :
    WireLayout N r link := by
  subst N
  exact ⟨enough,tab.widthMatrix row,header,fun b => fits b.val.1 b.val.2⟩

theorem scheduledWire_fields {N r link : ℕ} (tab : TableLayout) (row : ℕ → TableRow) (header : ℕ)
    (teams : N = tab.teams) (enough : 2 < tab.teams)
    (fits : ∀ x y, header+legLoad enough (tab.widthMatrix row) x y+legLoad enough (tab.widthMatrix row) y x ≤ r*link) :
    let L := scheduledWire tab row header teams enough fits
    L.header = header ∧ L.width = tableWidth tab row teams := by
  subst N
  exact ⟨rfl,rfl⟩

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {header : ℕ}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
variable {frame : ℕ} {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}
local notation "entries" => List.length (D.directory pp lp)
local notation "sharedLayout" => ar.sharedRows frame (Fin.val (Prod.fst decl)) (List.length (D.directory pp lp))
local notation "tab" => ar.table frame (List.length (D.directory pp lp)+ar.header.d.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "PF" => fun u => G.processorFields u pin ext (ib u) (hb u) (sb u)
local notation "BF" => fun u => G.transferFrame u header (dst u)
local notation "weights" => LocalRow.weightLayout ar frame (Fin.val (Prod.fst decl))
local notation "teamLayout" => LocalRow.teamLayout ar R

/-- Recover the true wire allocation and a joint pre-route certificate from the physical public
schedules. The actual budget guard supplies its capacity. -/
theorem calibrated_sharedRoutePrepared {α ξ : ℝ} {scale : ℕ} (calibrated : RouteRecords.FitsLinksAt α ξ scale)
    (H : ∀ u, WriterHistory ar.n (Tally.selectorWidth ar.n ar.K ar.h) (pub u) (mac u)
      (startReg u) (initial u) (log u) (endReg u) (final u))
    (done : ∀ u, ReturnedWriters ar D pp lp owner decl group ((PL) u) (H u))
    (teamCount : R+1 = ar.teams) (enough : 2 < ar.teams)
    (space : entries+ar.header.d.choose 2 ≤ ar.maxRows) (arenaFit : ar.stop < 2^w)
    (low : frame+112 ≤ ar.header.header) (base : ∀ u, (pub u 0).val = frame)
    (pointers : ∀ u, TablePointers tab (readings (initial u)))
    (sources : ∀ u, ProfileRouteInputs ((PF) u) ((BF) u) (pub u) (guess u) (initial u))
    (inputRoom : ∀ u, ((PF) u).header.length ≤ frame)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+((PL) u).count ≤ ar.header.header)
    (frameFit : ∀ u, ((BF) u).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (width : I → ℕ)
    (placement : Packing.Directory.BankPlacement D pp lp I cell id width) (bounds : D.DestinationBounds)
    (slabs : ∀ c, Packing.Directory.DataSlabs.size cell width c ≤ ar.cellStride)
    (processors : D.processors = r) (literal : D.literal = G.program.length+t)
    (orig : ℕ → ℕ) {A : Type*} [Fintype A]
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d) (recv : A → Fin ar.cells) (size : A → ℕ)
    (image : GroupWeights.PhysicalImage weights orig ar.header.blocks ar.b ar.K ar.h decl label recv size)
    (setup : GroupWeights.CheckedFrame weights teamLayout orig w (TeamScales.exterior ξ r scale))
    (order : Fin entries ≃ A) (sizes : ∀ i : Fin entries, (D.directory pp lp)[i.val].width = size (order i))
    (cells : ∀ i : Fin entries, owner (D.directory pp lp)[i.val].cell = group (label (recv (order i)) decl.1))
    (sourceTeams : D.teams = R+1) (storage : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (procs : 0 < D.processors) (fields : 0 < D.fields) (fieldBound : D.fields ≤ 2) (block : 0 < D.block)
    (literalRoom : D.literal ≤ TeamScales.literal α scale)
    (teamRoom : (ar.teams : ℝ) ≤ (scale:ℝ)^(2*α)) (headerRoom : (header : ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (linkRoom : link = TeamScales.link ξ ar.teams scale)
    (accepted : ∀ {v mv fs}, Runs (pub 0) (mac 0) (LocalRow.groupPrefix ar.n (Tally.selectorWidth ar.n ar.K ar.h))
      (startReg 0) (initial 0) fs v mv →
      GroupWeights.ScheduleResult weights teamLayout orig (readings mv) ∧
      ∀ x : Fin ar.header.d, readings mv (ar.ownerBase+x.val) = (group x).val) :
    ∃ L : WireLayout (R+1) r link, L.header = header ∧ L.width = tableWidth tab row teamCount ∧
      SharedRoutePrepared G pin ext L D pp lp owner ar.cellBank ar.cellStride tab row pub final dst ib hb sb guess ∧
      ∀ u, (sharedLayout).Emitted (readings (H u).sharedInput) (readings (final u)) ∧
        (sharedLayout).Fits w (readings (H u).sharedInput) ∧
        SymbolFrame sharedLayout (readings (H u).sharedInput) ar.header.blocks ar.K ar.h decl group := by
  obtain ⟨v,mv,fs,_,_,_,_,_,run,_,_,_⟩ := (H 0).groupBudget
  obtain ⟨sched,owners⟩ := accepted run
  obtain ⟨rowFit,capacity⟩ := RouteRecords.groupPrefix_table_room calibrated ((BF) 0) (base 0) setup run sched image
    D pp lp order sizes owner group cells owners tab rfl teamCount enough sourceTeams storage procs fields fieldBound
    block processors literalRoom teamRoom headerRoom linkRoom
  have cap : ∀ x y, header+legLoad enough ((tab).widthMatrix row) x y+legLoad enough ((tab).widthMatrix row) y x ≤ r*link := by
    intro x y
    rw [Nat.mul_comm r link]
    exact capacity x y
  let L := scheduledWire tab row header teamCount enough cap
  obtain ⟨length,wid⟩ := scheduledWire_fields tab row header teamCount enough cap
  have rooms (u : Fin (R+1)) (x y : Fin ar.teams) :
      L.header+legLoad enough ((tab).widthMatrix row) x y+legLoad enough ((tab).widthMatrix row) y x ≤
        (G.transferFrame u L.header (dst u)).capacity := by
    rw [length]
    change _ ≤ link*r
    rw [Nat.mul_comm link r]
    exact cap x y
  have physical (u : Fin (R+1)) : ProfileRouteInputs ((PF) u) (G.transferFrame u L.header (dst u))
      (pub u) (guess u) (initial u) := length.symm ▸ sources u
  have fit (u : Fin (R+1)) : (G.transferFrame u L.header (dst u)).Fits w (pub u 0).val := length.symm ▸ frameFit u
  obtain ⟨prepared,actual⟩ := SharedRoutePrepared.of_complete_schedules (wire := L) H done teamCount enough wid space
    arenaFit rowFit rooms low base pointers physical inputRoom subRoom fit cell id width placement bounds slabs processors literal
  exact ⟨L,length,wid,prepared,fun u => (actual u).2⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReturnedReaderClock

/-! # Native reader time on a lead-team return with arbitrary other claims -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena RoutingISA.Evaluator
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {T r mult w pin : ℕ} (reader : ChosenReader chart (T+1) r mult w w pin)

local notation "par" => pairedTableParameters (k+1) s
local notation "J" => G.Entry ⊕ ι
local notation "query" => Board.Physical par pin w J
local notation "guess" => Guess (Fin par) reader.gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)
local notation "bits" => (par+2)*pin

/-- Charge the true immutable gate table on the memory of any returning signed
finish. The lead pin run supplies the row and column bits, and the returned
allocator supplies the possibly wrapped words from the other teams' claims. -/
theorem ChosenReader.returnedClaimTicks {sites t link inner length : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (extension : Fin 81 → Word w)
    (W : Wiring T sites t bits link inner length Edge) (star : ℕ) (ext : Exterior T sites link → Bool)
    (row col : Fin bits → Bool) (f : BroadcastFrame) (off copied : ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (hdr : List Bool) (bank : Bank w) {loadedBank : Bank w} (boot out : Memory w)
    (selected : Pins.Return pub mac bank boot) (tape : selected.val.1.flatMap TeamRAM.Event.choices=List.ofFn row)
    {startBank : Bank w} {startMem : Memory w} {claim : List (List Bool)} {claimWidth : ℕ}
    {rows : Fin (T+1) → Fin (par+Fintype.card J) → ℕ}
    (receipt : PositiveFields.FinishInput 0 rows claimWidth pub mac startBank startMem claim)
    (finish : Returns (Evaluator.finishExpansion Evaluator.signedOccurrences) pub mac startBank startMem)
    (bankOut : finish.val.2.2=out) :

    let u := Fintype.card query
    let v := Fintype.card guess
    let start := l.entry w u v reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    let source := W.processorFields 0 col ext A.ibase A.hbase star
    let pins := W.pinLayout 0 A.ibase A.hbase star
    BootHeaderState source f ⟨off,copied,A.dense⟩ packet pub hdr loadedBank boot →
    pub 20=word w start → (pub 0).val=A.frame → A.frame+30<2^w →
    pins.stride<2^w → sites*(W.program.length+t)<2^w → bits ≤ sites*(W.program.length+t) →
    Pins.LoopFits w pins → Pins.Separated pins →
    ReaderKept A packet.entry.length bits boot selected.val.2.2 out →
    A.ibase+bits ≤ l.tallyBits → A.hbase+bits ≤ l.tallyBits →
    A.dense+(6+3*reader.gates+u)*w ≤ l.tallyBits → l.endAddress w u v reader.gates < 2^w →
    receipt.post.localBase+(par+Fintype.card J)+(T+1)*(par+Fintype.card J)+(par+Fintype.card J)+(par+Fintype.card J)+1=l.tallyBits →
    ∀ next : Returns Evaluator.leadEntry pub mac finish.val.2.1 out, traceCost next.val.1 ≤ 7+reader.charge := by
  intro u v start packet source pins loaded op frame fr stride total room fits sep kept rowRoom colRoom denseRoom endRoom output next
  have pklen : packet.entry.length = 6+3*reader.gates+u := payload_length ..
  have small : readings pub 0+24<2^w := by change (pub 0).val+24<2^w; omega
  have pinSource := SignedTaskArena.lead_pin_words W col row ext A.ibase A.hbase star pub mac boot bank
    loaded.input loaded.frame.pins small stride total room fits sep selected tape
  have control := SignedTaskArena.reader_packet_after loaded op
    (fun k hk ↦ frame ▸ kept.control k (List.mem_cons_of_mem 0 hk)) (fun j hj ↦ kept.dense j hj)
  have addr := l.reader_layout (w:=w) (pin:=pin) (row:=A.ibase) (col:=A.hbase) (dense:=A.dense)
    (v:=v) (k:=reader.gates) gdim (by simpa only [pdim] using rowRoom) (by simpa only [pdim] using colRoom)
  rw [pdim] at addr
  apply reader.leadTicks_le pub mac finish.val.2.1 out (l.valuation w) start A.dense A.ibase A.hbase l.tallyBits
    extension _ next
  intro _
  refine ⟨addr denseRoom endRoom,frame ▸ fr,pklen ▸ control.1,control.2,?_⟩
  let a := receipt.post.arenaFor receipt.operands.length receipt.raw (par+Fintype.card J) (T+1) (0 : Fin (T+1)).val claimWidth
  let value (c : Fin (par+Fintype.card J)) := (∑ i : Fin (T+1), DiagonalTallyRAM.claimWord (w:=w) a.frame claim i.val c.val).val
  let power (i : Fin par) := value (Fin.castAdd (Fintype.card J) i)
  let gadget (g : J) := value (Fin.natAdd par (Fintype.equivFin J g))
  refine ⟨_,sourceAddress_value out A.ibase A.hbase l.tallyBits row col power gadget
    (fun j => (kept.row j.val j.isLt).trans (pinSource.1 j)) (fun j => (kept.col j.val j.isLt).trans (pinSource.2 j)) ?_ ?_⟩
  · intro i j
    have bit := (receipt.returned finish).2 (Fin.castAdd (Fintype.card J) i) j.val j.isLt
    rw [output,bankOut] at bit
    simpa only [power,value,a,Fin.val_zero,Fin.val_castAdd,Nat.add_assoc,word,wordBit] using bit
  · intro g j
    have bit := (receipt.returned finish).2 (Fin.natAdd par (Fintype.equivFin J g)) j.val j.isLt
    rw [output,bankOut] at bit
    simpa only [gadget,value,a,Fin.val_zero,Fin.val_natAdd,Nat.add_assoc,word,wordBit] using bit

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReturnedFinishWindow

/-! # The selected public finish window on each returning private-call suffix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open DiagonalTallyRAM DiagonalTallyMaterialize DiagonalTallyCellReports DiagonalTallyAllocation
open BorderVNP.Cube

/-- The measured cube-ID writer, actual report descriptor list, and physically
owned vertices bound every returning finish at the already allocated phase
window, including a finish which will feed a zero residue entry. -/
theorem FinishInput.returned_phase {teams dim width w : ℕ} {t : Fin teams} {rows : Fin teams → Fin dim → ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {state : Bank w} {mem : Memory w}
    {xs : List (List Bool)} (receipt : FinishInput t rows width pub mac state mem xs)
    {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    {n b h K s packetWidth vertices units pubWords powers : ℕ}
    (cubeRecords : Fin vertices → Operand)
    (actual : receipt.operands=cellOperands cs q++List.ofFn cubeRecords)
    (widthOne : ∀ v, (cubeRecords v).digits.length=1)
    (writer : traceCost receipt.earlier ≤ selectedOperandsTicks vertices packetWidth)
    (countFields : cs.length*(l.gadgets+l.gadgets*l.countWidth) ≤ pubWords)
    (use : teamWeighted cs ≤ powers) (wordFit : width ≤ w)
    (nonempty : 1 ≤ units) (visited : vertices ≤ TeamRowClock.physicalCoefficient n b h K s * units)
    (z : Returns (finishExpansion signedOccurrences) pub mac state mem) :
    traceCost z.val.1 ≤ cubeCoefficient n b h K s packetWidth*units +
      64*(pubWords+powers+TeamRowClock.physicalCoefficient n b h K s*units)+
      512*(teams+1)*(dim+1)*(w+1) := by
  let a := receipt.post.arenaFor receipt.operands.length receipt.raw dim teams t.val width
  have clock := (receipt.returned z).1
  have cost := alignedWork_le a cs q vertices cubeRecords widthOne pubWords powers w countFields use
    (by change receipt.operands.length=_; rw [actual]) wordFit
  change alignTallies.slots+allocateTallies.slots+a.work w (cellOperands cs q++List.ofFn cubeRecords) ≤
    64*(pubWords+powers+vertices)+512*(teams+1)*(dim+1)*(w+1) at cost
  rw [←actual] at cost
  change traceCost receipt.earlier ≤ packetIDTicks vertices packetWidth at writer
  exact clock.trans ((Nat.add_le_add writer cost).trans (finish_window nonempty visited))

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI

end
