module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0482
public import OAI.Computability.BorderVNP.PlaneProof.S0475B
public import OAI.Computability.BorderVNP.PlaneProof.S0479B
public import OAI.Computability.BorderVNP.PlaneProof.S0448B
public import OAI.Computability.BorderVNP.PlaneProof.S0364
public import OAI.Computability.BorderVNP.PlaneProof.S0480
public import OAI.Computability.BorderVNP.PlaneProof.S0265
public import OAI.Computability.BorderVNP.PlaneProof.S0481B
public import OAI.Computability.BorderVNP.PlaneProof.S0401
public import OAI.Computability.BorderVNP.PlaneProof.S0383

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorSignedPublicEntries

/-! # The scalar deck read by each team of a checked public word

On the true fragment-inclusive arena the local cube lookup returns one field
entry for each vertex that the reconstructed selectors assign to this team.
These are the same factors as the checked public word uses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube Cube.Physical Cube.Scatter Cube.Scatter.Assignment
open FiniteEvaluator CubeVisits RoutingISA VPVNP.BurstRAM
open scoped Classical BigOperators

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (u : Fin (R+1))
  (header profile cells cables maxRows stride : ℕ)
  (entry : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F) (params : SignedTaskArena.Parameters)
local notation "ar" => planArena L R header profile cells cables maxRows stride
local notation "sa" => signedPlanArena L R header profile cells cables maxRows stride entry params
local notation "base" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header ar)
local notation "Y" => V.signedInputs R raw u header profile cells cables maxRows stride entry params

/-- The published scalar-return slots agree term by term with the cube table
of the recovered packet word, including for zero entries. -/
theorem signed_public_entries (fixed : ∀ p, L.table p=entry) :
    (∏ i, (Y).scalar i) = ∏ j : Fin (V.teamPairs R raw u).length,
      selected entry (FieldSiteDirectory.cubeInputs L (V.owners R) raw.1) ((V.teamPairs R raw u).get j) := by
  let frame := (sa).lookupFrame (V.teamPairs R raw u).length
  refine (V.cubeInputs_product R raw u base frame rfl entry (ar).stop (sa).after.ids fixed).trans ?_
  apply Finset.prod_congr rfl
  intro j _
  unfold teamEntry
  rw [fixed]
  rfl

/-- On a passing branch, the physically indexed cube scalar factor and
the owned host-cell factors are precisely the checked public team value. -/
theorem ownedPublicValue_signed (fixed : ∀ p, L.table p=entry) (bank : Ports bits)
    (z : V.Public R) (decoded : V.readPublic R z=raw.1) :
    V.ownedPublicValue R entry bank z u =
      (∏ c : {c : L.Cell // V.cellOwner R z c=u},
        ∑ g, S.rawCell L V.siteID (V.owners R) bank raw.1 c.val g) * ∏ i, (Y).scalar i := by
  let host (q : Physical.NativeAssignments.Routed (b:=L.bitWidth) (s:=L.supply) (V.owners R)) :=
    ∏ c : {c : L.Cell // V.cellOwner R z c=u}, ∑ g, S.rawCell L V.siteID (V.owners R) bank q c.val g
  let vertex (q : Physical.NativeAssignments.Routed (b:=L.bitWidth) (s:=L.supply) (V.owners R)) :=
    let visits := teamList (chosen L.bitWidth L.supply q.1) L.blocks (V.owners R q.1) u
    ∏ j : Fin visits.length, selected entry (FieldSiteDirectory.cubeInputs L (V.owners R) q) (visits.get j)
  refine (congrArg (fun q => host q*vertex q) decoded).trans ?_
  exact congrArg (host raw.1 * ·) (V.signed_public_entries R raw u header profile cells cables maxRows stride entry params fixed).symm

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalSignedFinish

/-! # Physical path exponents and scalar multiplicities in the linked signed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open scoped BigOperators Classical

variable {l : ReportLayout} {n d blocks b h K s D B T w : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry (Fin l.parameters) (Fin l.gadgets))) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Fin l.gadgets)
    (words : PowerWords (Fin T) (Fin l.parameters) (Fin l.gadgets) B N tags)
    (label : Cell → Label (n+1) d) (team : Fin d → Fin T) (a : Path N cell n d blocks b h K s) (t : Fin T)
    (o : Orders tags words label team a t)
    (uses : PowerSlot (Fin T) (Fin l.parameters) B → UseRead)
    (cells : ∀ c : Cell, CellRead {v : N.Site // cell v = c} l.gadgets)
    (packets : Packet n d blocks × Vertex (n+1) → PacketRead)
    (reports : Cell → ReportCell l)

include packets in
/-- Starting with the real selected-ID and descriptor scan, the full post-cell stage
of the linked native evaluator writes the precise parameter powers and gadget counts
of this same path. Repeated selected IDs and zero-valued scalar positions contribute
their full multiplicity. The serialized output address is length-only. -/
theorem signedFinish_physical (post : AfterTasks) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (state bank : Bank w) (mem selected : Memory w) (es : List (TeamRAM.Event w))
    (q : ReportCursor) (raw width trueAddr budget : ℕ)
    (prepared : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      state mem es bank selected) (clock : traceCost es ≤ budget)
    (seed : SelectedSeed post pub mem raw (l.parameters+l.gadgets) T t.val width)
    (kept : ∀ k,k<post.start → k≠(pub 0).val+35 → selected k=mem k)
    (frame : (pub 0).val+101<post.start) (rawLo : (pub 0).val+45 ≤ raw)
    (rawHi : raw+(T*(l.parameters+l.gadgets))*width ≤ post.start)
    (room : post.localBase+(l.parameters+l.gadgets)+T*(l.parameters+l.gadgets)+
      (l.parameters+l.gadgets)+(l.parameters+l.gadgets)+1+(l.parameters+l.gadgets)*w<2^w)
    (teamsFit : T<2^w) (widthFit : width ≤ w) (wpos : 0<w)
    (useBit : ∀ i, (uses i).bit=words.localUse (pathEdges slot a) (fun _ p => x p.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v=c}) g, (((cells c).observed v).filterMap Prod.snd).count g.val=
      (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g)
    (source : UseOccurrence (teamReports tags words label team a t o reports) ≃
      {i // routedPowerOwner tags words label team a i=t})
    (align : ∀ u, let i := (source u).val
      occurrencePair (teamReports tags words label team a t o reports) u =
        (i.2.1.val,if (uses i).bit then 2^i.2.2.val else 0))
    (fields : ∀ c,(cells c).directory.reportedCounts =
      countFields ((reports c).privateWires+(reports c).supplied) l.gadgets l.countWidth)
    (digits : ∀ c g j,(reports c).counts g j=
      (cells c).bank ((reports c).privateWires+(reports c).supplied+g.val*l.countWidth+j.val)) :
    let cs := teamReports tags words label team a t o reports
    let earlier := cellOperands cs q
    let f := post.suffixFrame earlier.length o.nVertex l.zeroAddr l.parameters
    let ids := fun i => (pathPacketID pos a (o.vertices i).val).val
    let os := earlier++f.packetOperands (pub 0).val trueAddr ids
    let ar := post.arenaFor os.length raw (l.parameters+l.gadgets) T t.val width
    let rows := physicalRow slot tags x pos words label team a
    supplied selected post.fresh post.descriptors os → (selected ((pub 0).val+35)).val=os.length →
    os.length ≤ post.bound.operands →
    (∀ k,operandReads post.descriptors os k → outsidePointers (pub 0).val k ∧ k≠(pub 0).val+34) →
    DiagonalTallyBits.WordsAt mem raw (DiagonalTallyRAM.broadcast width rows) →
    (∀ i j,rows i j<2^width) → (∀ c, ∑ i,rows i c<2^w) →
    ∃ fs z mz, Runs pub mac (Evaluator.finishExpansion Evaluator.signedOccurrences) state mem fs z mz ∧
      traceCost fs ≤ budget+(alignTallies.slots+allocateTallies.slots+ar.work w os) ∧
      (∀ e∈fs,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin (l.parameters+l.gadgets),∀ j<w,
        mz (post.localBase+(l.parameters+l.gadgets)+T*(l.parameters+l.gadgets)+
          (l.parameters+l.gadgets)+(l.parameters+l.gadgets)+1+(c.val*w+j)) =
        word w (((∑ i : Fin T,tallyRow (pathTally slot tags x pos words label team a) i c).testBit j).toNat) := by
  intro cs earlier f ids os ar rows suppliedRows count cap sep rawBits rowFit sumFit
  let item (i : Fin o.nVertex) := packetOperand l.parameters (post.ids+i.val) l.zeroAddr ((pub 0).val+82) trueAddr (ids i)
  have perm : (os.map Operand.pair).Perm ((operands tags pos words label team a t o uses cells packets).map Operand.pair) :=
    emittedPairs_perm tags pos words label team a t o uses cells packets reports q item source align fields digits
      (fun _ => packetOperand_pair ..)
  have correct (c : Fin (l.parameters+l.gadgets)) : ar.localRow os c.val=rows t c :=
    (increment_pair_perm perm ar.frame.localBase c.val).trans
      (increment_eq_row slot tags x pos words label team a t o uses cells packets ar.frame.localBase c useBit siteID)
  have coords (op : Operand) (hm : op∈os) : op.pair.1<l.parameters+l.gadgets := by
    obtain ⟨other,ho,eq⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map.mpr ⟨op,hm,rfl⟩))
    rw [←eq]
    exact operands_coordinates tags pos words label team a t o uses cells packets other ho
  have sums (c : ℕ) (hc : c<l.parameters+l.gadgets) : ar.localRow os c<2^w :=
    (correct ⟨c,hc⟩) ▸ (rowFit t ⟨c,hc⟩).trans_le (Nat.pow_le_pow_right (by decide) widthFit)
  have input := seed.alignedInput post pub mem selected raw _ T t.val width os _ kept frame rawLo rawHi room
    t.isLt teamsFit widthFit wpos suppliedRows count cap sep coords sums rawBits (by simp [DiagonalTallyRAM.broadcast])
    (by intro bs hb; obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hb; exact length_wordBits _)
  obtain ⟨fs,z,mz,run,cost,positive,data⟩ := signedFinish_runs ar pub mac state bank mem selected es os
    post.descriptors budget rows prepared clock input (fun c => correct c) rowFit sumFit
  refine ⟨fs,z,mz,run,cost,positive,fun c j hj => ?_⟩
  have actual := data c j hj
  have dst : (ar.bitFrame w).dst = post.localBase+(l.parameters+l.gadgets)+T*(l.parameters+l.gadgets)+
      (l.parameters+l.gadgets)+(l.parameters+l.gadgets)+1 := (post.fixed_outputs cap raw _ T t.val width w).2.2.2
  rw [dst] at actual
  exact actual.trans (congrArg (fun u : ℕ => word w (u.testBit j).toNat)
    (sum_physicalRow slot tags x pos words label team a c))

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTypedTallyReader

/-! # Exact readback of the scalar coordinates in the typed path assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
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

/-- The actual gate reader sees the typed scalar multiplicities after the
physical serializer has written the dense coordinate array. Its indexing
uses the same scalar enumeration for shortening and cube entries. -/
noncomputable def readerImageOfTypedPacketTally {sites t link inner length B : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (extension : Fin 81 → Word w)
    (W : Wiring T sites t bits link inner length Edge) (star : ℕ) (ext : Exterior T sites link → Bool)
    (row col : Fin bits → Bool) (f : BroadcastFrame) (off copied : ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (hdr : List Bool) (bank : Bank w) (boot out : Memory w)
    (selected : Pins.Return pub mac bank boot) (tape : selected.val.1.flatMap TeamRAM.Event.choices=List.ofFn row)
    (tally : Tally (Fin (T+1)) (Fin par) J B) :
    let u := Fintype.card query
    let v := Fintype.card guess
    let start := l.entry w u v reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    let source := W.processorFields 0 col ext A.ibase A.hbase star
    let pins := W.pinLayout 0 A.ibase A.hbase star
    BootHeaderState source f ⟨off,copied,A.dense⟩ packet pub hdr bank boot →
    pub 20=word w start → (pub 0).val=A.frame → A.frame+30<2^w →
    pins.stride<2^w → sites*(W.program.length+t)<2^w → bits ≤ sites*(W.program.length+t) →
    Pins.LoopFits w pins → Pins.Separated pins →
    ReaderKept A packet.entry.length bits boot selected.val.2.2 out →
    A.ibase+bits ≤ l.tallyBits → A.hbase+bits ≤ l.tallyBits →
    A.dense+(6+3*reader.gates+u)*w ≤ l.tallyBits → l.endAddress w u v reader.gates < 2^w →
    (∀ c : Fin (par+Fintype.card J), ∀ j<w,
      out (l.tallyBits+(c.val*w+j)) = word w (((∑ a : Fin (T+1),DiagonalTallyRAM.tallyRow (tally.numberScalars (Fintype.equivFin J)) a c).testBit j).toNat)) →
      ReaderImage reader pub out row col tally.exponents (fun x ↦ ∑ a : Fin (T+1),tally.counts a x) := by
  intro u v start packet source pins loaded op frame fr stride total room fits sep kept rowRoom colRoom denseRoom endRoom sums
  let numeric := tally.numberScalars (Fintype.equivFin J)
  have image := readerImageOfPacketTally reader l A pdim gdim extension W star ext row col f off copied pub
    mac hdr bank boot out selected tape numeric loaded op frame fr stride total room fits sep kept
    rowRoom colRoom denseRoom endRoom sums
  have counts : (fun x : J => ∑ i : Fin (T+1), numeric.counts i (Fintype.equivFin J x)) =
      fun x => ∑ i : Fin (T+1), tally.counts i x := by
    funext x
    simp only [numeric, Tally.numberScalars, Equiv.symm_apply_apply]
  rw [counts] at image
  exact image

/-- Specialization to the basic signed task extension. -/
noncomputable abbrev readerImageOfTypedTally {sites t link inner length B : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (raw team subt : ℕ) (old : Fin 81 → Word w) :=
  readerImageOfTypedPacketTally (sites := sites) (t := t) (link := link) (inner := inner) (length := length)
    (B := B) (Edge := Edge) reader l A pdim gdim (l.extension raw team subt old)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeHistoryCell

/-! # The complete restored private cell on the physical history and incidence tapes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Crossing Shortening CellSparse Packet Packing Packing.Inherited FrozenTape LiveWords SiteWords
open RoutingISA RoutingISA.CompactMachine RoutingISA.SparseExterior DiagonalTallyCellReports

variable {a C cap d t : ℕ} {R B U V E Orig : Type}
variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 "G₀" => directory S L boxes sh lh priv rep args x y cells off box
variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin n) (portID : P ↪ Fin p)
variable (state : N.Site → Site)

/-- The typed original-site source, actual frozen history and binding tapes determine
the complete signed private cell on any report assignment. The reported count and
weighted-use digits come from that report itself. The record suffix is the physical
weighted-source scan's binding rows for the very same original bundles. -/
theorem logical_owned_history (c : Fin C) (places : Fin (C+1) → CellPacket.Placed Orig)
    (shape : TypedBatch.SourceShape places G₀) (fs : Orig → List Factor)
    (originalTables : (places c.castSucc).factors=fs)
    (historical : S.Image x (siteID.trans Fin.valEmbedding) state)
    (final : L.Section y (siteID.trans Fin.valEmbedding) (FinalCell.binding N cell siteID edgeID portID state))
    (table : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots siteID (fun v => (state v).boxes) i)
    (bitBase : ∀ v, off (siteID v)=CellAddresses.siteBase N cell (cell v) siteID (fun z => (state z).size) ⟨v,rfl⟩)
    (boxBase : ∀ v, box (siteID v)=FinalCell.firstBox siteID (fun j => (cells j).val) state v)
    (reportLayout : ReportLayout) (report : ReportCell reportLayout) (cursor : LocalReportCursor)
    (privateHeader : args (priv c.castSucc)=CellAddresses.externalBase N cell c.val (fun v => (state v).size))
    (countFieldsAt : (rep c.castSucc).map (List.map args) =
      countFields (FinalCell.countBase N cell state c.val) reportLayout.gadgets reportLayout.countWidth)
    (field : SparseExterior.Field) (supply : List Bool) (restored : field.values=supply++report.bits) :
    logicalCell (places c.castSucc) (bindingRows report.bundles cursor) field =
      FinalCell.withWiring
        (FinalCell.cellInput N cell siteID edgeID portID (fun i => (cells i).val) state c.val
          reportLayout.gadgets reportLayout.countWidth (supply++report.bits))
        (bindingRows report.bundles cursor) := by
  let source := places c.castSucc
  have header : source.privateWires=FinalCell.privateBits N cell state c.val :=
    (shape.privateWires c.castSucc).trans privateHeader
  have reported : (G₀).reports c.castSucc =
      countFields (FinalCell.countBase N cell state c.val) reportLayout.gadgets reportLayout.countWidth := countFieldsAt
  have sorted := placed_directory S L boxes sh lh priv rep args x y cells off box N cell siteID edgeID portID state c
    0 (fun _ => 0) fs 0 0 0 0 0 [] historical final table bitBase boxBase
  have assembled : source.directory = ((G₀).placed c.castSucc 0 (fun _ => 0) fs 0 0 0 0 0 []).directory := by
    change CellSparse.Directory.mk (source.boxes.map (Source.factors source.factors)) source.rows source.reports =
      CellSparse.Directory.mk (((G₀).cellBoxes c.castSucc).map (Source.factors fs)) ((G₀).cellRecords c.castSucc) ((G₀).reports c.castSucc)
    simp only [source,shape.boxes,shape.records,shape.reports,originalTables]
  have physical := assembled.trans sorted
  rw [reported] at physical
  change CellInput.mk (BottomReports.appendRows source.directory _) source.privateWires field.values =
    CellInput.mk (BottomReports.appendRows _ _) _ _
  rw [physical,header,restored]
  rfl

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end
