module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0497
public import OAI.Computability.BorderVNP.PlaneProof.S0492B
public import OAI.Computability.BorderVNP.PlaneProof.S0389
public import OAI.Computability.BorderVNP.PlaneProof.S0496B
public import OAI.Computability.BorderVNP.PlaneProof.S0475
public import OAI.Computability.BorderVNP.PlaneProof.S0409B
public import OAI.Computability.BorderVNP.PlaneProof.S0447
public import OAI.Computability.BorderVNP.PlaneProof.S0498
public import OAI.Computability.BorderVNP.PlaneProof.S0458

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveFinishClaim

/-! # Eliminating exactly one shared claim from all true native finishing runs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM DiagonalTallyRAM
open scoped BigOperators Classical

variable {reserve axes groups cap T dim width w : ℕ}
local notation "Finish" => finishExpansion signedOccurrences

/-- Fix all source profile and cube bits, varying only the proposed shared
subtotal bank as the true native contraction does. -/
def withSubtotals (p : (PositiveFields reserve axes groups cap T dim width)) (raw : (Fin (T*dim*width) → Bool)) : (PositiveFields reserve axes groups cap T dim width) := {p with subtotals := raw}

theorem canonical_tallyWords (p : (PositiveFields reserve axes groups cap T dim width)) (rows : Fin T → Fin dim → ℕ) :
    (p.withSubtotals (canonicalSubtotals width rows)).tallyWords = DiagonalTallyRAM.broadcast width rows := by
  unfold tallyWords withSubtotals
  rw [ofFn_canonicalSubtotals,splitFields_broadcast]

/-- At one genuine collection of post-cell states, the all-team condition is
equivalent to equality of the complete raw common claim with its true bit vector. -/
theorem finishes_iff (p : (PositiveFields reserve axes groups cap T dim width)) (rows : Fin T → Fin dim → ℕ) (pub : Fin T → Arg → Word w)
    (mac : Fin T → TeamOpcode.Macros w 8) (state : Fin T → Bank w) (mem : Fin T → Memory w)
    (input : ∀ u, FinishInput u rows width (pub u) (mac u) (state u) (mem u) p.tallyWords)
    (wordFit : width ≤ w) (bounded : ∀ u c, rows u c < 2^width) (sumFit : ∀ c, ∑ u,rows u c < 2^w) :
    (∀ u, Nonempty (Returns Finish (pub u) (mac u) (state u) (mem u))) ↔ p.subtotals = canonicalSubtotals width rows := by
  constructor
  · intro returns
    have unique := JointHeader.unique_claim_bits rows wordFit bounded
    have canonical := ofFn_canonicalSubtotals width rows
    apply List.ofFn_inj.mp
    apply Eq.trans _ canonical.symm
    exact unique.unique (y₁:=List.ofFn p.subtotals) (y₂:=(DiagonalTallyRAM.broadcast width rows).flatten)
      ⟨List.length_ofFn,fun u c => (input u).sound (returns u).some c⟩
      ⟨flat_length rows width,fun u c => by rw [splitFields_broadcast,fieldWord_broadcast rows bounded]⟩
  · intro eq u
    have xs : p.tallyWords = DiagonalTallyRAM.broadcast width rows := by
      unfold tallyWords
      rw [eq,ofFn_canonicalSubtotals,splitFields_broadcast]
    exact ⟨((input u).complete xs bounded sumFit).choose⟩

variable (p : (PositiveFields reserve axes groups cap T dim width)) (rows : Fin T → Fin dim → ℕ)
variable (pub : (Fin (T*dim*width) → Bool) → Fin T → Arg → Word w) (mac : (Fin (T*dim*width) → Bool) → Fin T → TeamOpcode.Macros w 8)
variable (state : (Fin (T*dim*width) → Bool) → Fin T → Bank w) (mem : (Fin (T*dim*width) → Bool) → Fin T → Memory w)
variable (input : ∀ raw u, FinishInput u rows width (pub raw u) (mac raw u) (state raw u) (mem raw u)
    (p.withSubtotals raw).tallyWords)
variable (wordFit : width ≤ w) (bounded : ∀ u c, rows u c < 2^width) (sumFit : ∀ c, ∑ u,rows u c < 2^w)

/-- The genuinely dependent claim and all actual native finishing histories have
multiplicity exactly one. Even their starting memories may depend on the raw claim. -/
noncomputable def finishClaimEquiv : (Σ raw : (Fin (T*dim*width) → Bool), (u : Fin T) →
    Returns Finish (pub raw u) (mac raw u) (state raw u) (mem raw u)) ≃ Unit := by
  let canonical := canonicalSubtotals width rows
  let result := fun u : Fin T => ((input canonical u).complete (canonical_tallyWords p rows) bounded sumFit).choose
  refine { toFun := fun _ => ()
           invFun := fun _ => ⟨canonical,result⟩
           left_inv := ?_
           right_inv := fun _ => rfl }
  rintro ⟨raw,path⟩
  have eq : raw=canonical := (finishes_iff (p.withSubtotals raw) rows (pub raw) (mac raw) (state raw)
    (mem raw) (input raw) wordFit bounded sumFit).mp (fun u => ⟨path u⟩)
  subst raw
  exact congrArg (Sigma.mk canonical) (funext fun u => finish_eq (result u) (path u))

/-- The inverse puts the canonical digits on the wire. -/
theorem finishClaimEquiv_raw :
    ((finishClaimEquiv p rows pub mac state mem input wordFit bounded sumFit).symm ()).1 = canonicalSubtotals width rows := rfl

/-- The inverse retains the actual final memory. Its serialized total cells are
at the physical address needed by the entry reader, even when the reader returns zero. -/
theorem finishClaimEquiv_output (u : Fin T) (c : Fin dim) (j : ℕ) (hj : j<w) :
    let final := (finishClaimEquiv p rows pub mac state mem input wordFit bounded sumFit).symm ()
    let h := input final.1 u
    (final.2 u).val.2.2 (h.post.localBase+dim+T*dim+dim+dim+1+(c.val*w+j)) =
      word w (((∑ v,rows v c).testBit j).toNat) := by
  exact ((input (canonicalSubtotals width rows) u).complete (canonical_tallyWords p rows) bounded sumFit).choose_spec.2.2 c j hj

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalFinishReceipt

/-! # The signed finish receipt for the parsed header of a physical path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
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
variable {reserve axes groups cap width : ℕ} (p : PositiveFields reserve axes groups cap T (l.parameters+l.gadgets) width)

local notation "rows" => physicalRow slot tags x pos words label team a
local notation "cs" => teamReports tags words label team a t o reports
local notation "Finish" => Evaluator.finishExpansion Evaluator.signedOccurrences

/-- The chronological operands whose addresses the team's selected-ID suffix
actually materializes, including all repeated table entries. -/
noncomputable abbrev receiptOperands (post : AfterTasks) (q : ReportCursor) (frame trueAddr : ℕ) : List Operand :=
  let earlier := cellOperands cs q
  let f := post.suffixFrame earlier.length o.nVertex l.zeroAddr l.parameters
  earlier++f.packetOperands frame trueAddr (fun i => (pathPacketID pos a (o.vertices i).val).val)

/-- A positive-header receipt at the actual post-cell state. The common claim is read
from the parsed bit bank. The local counts are obtained independently, from the
checked cells and native packet lookups of this same physical path. -/
noncomputable def finishReceipt (post : AfterTasks) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (state bank : Bank w) (mem selected : Memory w) (es : List (TeamRAM.Event w))
    (q : ReportCursor) (raw trueAddr : ℕ)
    (prepared : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      state mem es bank selected)
    (seed : SelectedSeed post pub mem raw (l.parameters+l.gadgets) T t.val width)
    (kept : ∀ k,k<post.start → k≠(pub 0).val+35 → selected k=mem k)
    (frame : (pub 0).val+101<post.start) (rawLo : (pub 0).val+45 ≤ raw)
    (rawHi : raw+T*(l.parameters+l.gadgets)*width ≤ post.start)
    (room : post.localBase+(l.parameters+l.gadgets)+T*(l.parameters+l.gadgets)+
      (l.parameters+l.gadgets)+(l.parameters+l.gadgets)+1+(l.parameters+l.gadgets)*w<2^w)
    (teamsFit : T<2^w) (widthFit : width ≤ w) (wpos : 0<w)
    (useBit : ∀ i,(uses i).bit=words.localUse (pathEdges slot a) (fun _ port => x port.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v=c}) g, (((cells c).observed v).filterMap Prod.snd).count g.val=
      (counters (tags v.val (pathEdges slot a v.val) (fun port => x port.val))).2 g)
    (source : UseOccurrence cs ≃ {i // routedPowerOwner tags words label team a i=t})
    (align : ∀ u, let i := (source u).val
      occurrencePair cs u = (i.2.1.val,if (uses i).bit then 2^i.2.2.val else 0))
    (fields : ∀ c,(cells c).directory.reportedCounts =
      countFields ((reports c).privateWires+(reports c).supplied) l.gadgets l.countWidth)
    (digits : ∀ c g j,(reports c).counts g j=
      (cells c).bank ((reports c).privateWires+(reports c).supplied+g.val*l.countWidth+j.val))
    (rawBits : DiagonalTallyBits.WordsAt mem raw p.tallyWords)
    (bounded : ∀ j, rows t j<2^w) :
    let os := receiptOperands tags pos words label team a t o reports post q (pub 0).val trueAddr
    supplied selected post.fresh post.descriptors os → (selected ((pub 0).val+35)).val=os.length →
    os.length ≤ post.bound.operands →
    (∀ k,operandReads post.descriptors os k → outsidePointers (pub 0).val k ∧ k≠(pub 0).val+34) →
    FinishInput t rows width pub mac state mem p.tallyWords := by
  intro os suppliedRows count capacity sep
  let item (i : Fin o.nVertex) := packetOperand l.parameters (post.ids+i.val) l.zeroAddr ((pub 0).val+82)
    trueAddr (pathPacketID pos a (o.vertices i).val).val
  have perm : (os.map Operand.pair).Perm ((operands tags pos words label team a t o uses cells packets).map Operand.pair) :=
    emittedPairs_perm tags pos words label team a t o uses cells packets reports q item source align fields digits
      (fun _ => packetOperand_pair ..)
  have claims := signedClaim_source slot tags x pos words label team a t o uses cells packets post pub mac
    state bank mem selected es raw width os p.tallyWords prepared seed kept frame rawLo rawHi room teamsFit
    widthFit wpos suppliedRows count capacity sep rawBits p.tallyWords_length p.tallyWords_width perm
    useBit siteID bounded prepared
  exact ⟨post,raw,os,es,bank,selected,prepared,claims.1,claims.2,capacity⟩

omit [Fintype Cell] in
/-- On the canonical claim, every actual finish returns the typed path tally in
the query bank, with the parameter powers summed across their routed owner teams. -/
theorem finishReceipt_physical_bits (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (state : Bank w)
    (mem : Memory w) (receipt : FinishInput t rows width pub mac state mem p.tallyWords)
    (canonical : p.subtotals = canonicalSubtotals width rows)
    (bounded : ∀ i c,rows i c<2^width) (sumFit : ∀ c, ∑ i,rows i c<2^w)
    (z : Evaluator.Returns Finish pub mac state mem) (c : Fin (l.parameters+l.gadgets)) (j : ℕ) (hj : j<w) :
    z.val.2.2 (receipt.post.localBase+(l.parameters+l.gadgets)+T*(l.parameters+l.gadgets)+
      (l.parameters+l.gadgets)+(l.parameters+l.gadgets)+1+(c.val*w+j)) =
    word w (((∑ i : Fin T,tallyRow (pathTally slot tags x pos words label team a) i c).testBit j).toNat) := by
  have eq : p.tallyWords=DiagonalTallyRAM.broadcast width rows := by
    change splitFields width (T*(l.parameters+l.gadgets)) (List.ofFn p.subtotals) = _
    rw [canonical,ofFn_canonicalSubtotals,splitFields_broadcast]
  obtain ⟨z',_,_,actual⟩ := receipt.complete eq bounded sumFit
  rw [finish_eq z z']
  exact (actual c j hj).trans (congrArg (fun v : ℕ => word w (v.testBit j).toNat)
    (sum_physicalRow slot tags x pos words label team a c))

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryFrozenPositiveSites

/-! # The complete frozen profile validator on raw positive signed exteriors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots VerifierNetwork
open RoutingISA RoutingISA.Pins GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit
open Shortening Adaptive Packing Epoch.Round RoutingISA.Evaluator
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open Cover Packing.Inherited Packing.Inherited.FrozenTape PackedHistoryCircuit.Normalized.SelectedSchedule
open ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar BorderVNP.Cube
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {K : Type} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines a link n e : ℕ}
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
variable (S : SiteData teams r reg 32 W a) (fit : fitsWith physical reg 32 r W a teams link n e)
variable (valuation entry totals : Fin (teams+1) → ℕ) (old : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)
variable [NeZero dim] {sched : Normalized.SiteSchedule paid} {depth rounds copies headerFactor Q : ℕ}
    (plan : SelectedSchedule.SeedPlan sched n r depth rounds copies headerFactor Q)
    {time p₀ seedLink inner : ℕ} {Edge : Type} [Fintype Edge] (G₀ : Wiring teams r time p₀ seedLink inner n Edge)
    (tileOrder : Fin (ExternalSew.GridHosts.tileCount (Fintype.card (Epoch.Cube dim)) depth) ≃
      (Fin (Fintype.card (Epoch.Cube dim)) → Cover.Deck (depth+2)))
    (position : (Fin (Fintype.card (Epoch.Cube dim)) → Cover.Deck (depth+2)) →
      {v : EuclideanSpace ℝ (Fin dim) // ‖v‖ ≤ 1})
    {X : Type} [Fintype X] {g : ℕ} {len : Fin n} {state : Fin g}
    (witness : DeckGrid.WiredWitness G₀ len dim (Fintype.card (Epoch.Cube dim)) depth tileOrder state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (siteID : (witness.routedFine position).Site ↪ Fin ns) (edgeID : (witness.routedFine position).Edge ↪ Fin ne)
    (portID : Fin r × Fin (publicWidth G₀) ↪ Fin np)
    (tableData : (DeckGrid.seedBundle G₀ (Fintype.card (Epoch.Cube dim)) depth tileOrder position copies).Tables K)
    (x : X → Bool)
    (wr : SelectedSchedule.WidthRanges sched (depth+1) rounds (60*TeamScales.logWidth r n)) (hm : 0<labels)
    {reserve o b : ℕ} (widths : ℕ → ℕ)
    (order : ∀ j, EnrichedOuter.Machine.Guess sched (depth+1) (fun _ _ => 60*TeamScales.logWidth r n) j ≃ Fin (widths j))
    (fits : broadcastWidth (fan sched) widths rounds ≤ reserve)
    (emit : Frame ((X ⊕ Fin reserve) ⊕ ProgramSchemas.outerPins sched (depth+1) (60*TeamScales.logWidth r n)
      (Boundary.seedFormat G₀ tileOrder position copies) rounds) (Fin o × Fin b))

local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "bottom" => (plan.execute G₀ tileOrder position X).choose
local notation3 (prettyPrint := false) "leaf" => plan.frozenLeaf G₀ tileOrder position witness tag siteID edgeID portID tableData x
local notation3 (prettyPrint := false) "source" => plan.frozenStart G₀ tileOrder position X
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G₀ tileOrder position copies
local notation "hdrPorts" => WorkWords.grouped (CoverScale.sites (Epoch.Cube dim) (depth+1))
  (copies*ExternalSew.GridHosts.inputBlockWidth r n (Fintype.card (Epoch.Cube dim)) depth)
local notation "key" => Equiv.toEmbedding (finCongr (SelectedSchedule.seedPortCount (D:=dim) depth))
local notation3 (prettyPrint := false) "aug" => plan.compiled.tapeSteps fmt hdrPorts key wr hm
local notation3 (prettyPrint := false) "history" => PackedHistoryCircuit.compile aug rounds le_rfl (repeatLeaf (fan sched) source rounds)
local notation "slots" => broadcastOrder (fan sched) widths order rounds
local notation3 (prettyPrint := false) "nativeCode" => plan.compiled.machine.nativeCode leaf bottom x rfl widths order fits
variable (D : Packing.Directory.Layout)
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=reg) physical a link L.header
local notation "fresh" => StartupArena.next arena + 7*D.candidates
variable (gateCeiling : ℕ)
local notation "table" => reservedGeometryTable history slots fits emit x gateCeiling
local notation "off" => StartupArena.literal arena/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size table) o b*W) r
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extWords" => fun u : Fin (teams+1) => Allocation.fields (old u) fresh reserve (Table.size table) o b off ell
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extWords u)
local notation "geometryBits" => fun _ : Fin (teams+1) => GeometryAdvice.serialized (GeometryAdvice.packet (w := W)
  fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
variable (boot : GeometryAdvice.Stripe) (bootBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
local notation "start" => freeStartWith physical r 32 reg W n
local notation "sites" => reader.startupSitesWith physical P S place fit D boot st bootBits geometryBits strings L.header
variable {axes groups cap claimsDim : ℕ} (physicalHeader : JointHeader.PositiveFields reserve axes groups cap (teams+1) claimsDim tally)
local notation "hdr" => JointHeader.PositiveFields.bits physicalHeader
local notation "word" => JointHeader.PositiveFields.profile physicalHeader

set_option maxRecDepth 6500 in
set_option maxHeartbeats 3200000 in
/-- The augmented geometry program accepts precisely the original public history codes,
even on an arbitrary assignment of the other exterior wires. All its physical
pin guesses, retained boot operands and terminal RAM rows belong to the same
history as the one decoded from the common header. -/
theorem ChosenReader.frozen_profile_positive_sites
    (gateFit : (geometryTable history slots fits emit x).size ≤ gateCeiling) (length : (hdr).length = L.header)
    (wire : HeaderExterior L hdr) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot st) (copiesFit : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve gateCeiling o b W < 2^W) :
    let T := sites
    let B := reader.siteOperandsWith physical P S place fit L.header u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let exterior := wire.val
    let F := G.processorFields u pin exterior B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    let returned := Returns (Evaluator.withStartup pinGeometry) pub mac bank initial
    let time := jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
      GeometryAdviceRate.ticks gateCeiling reserve o b W)
    let dest := Allocation.dest fresh reserve gateCeiling o b
    (Nonempty returned ↔ ∃! q, (nativeCode q).val = word) ∧
    ∀ q, (nativeCode q).val = word → ∃ paths : (Fin B.layout.guessWidth → Bool) ≃ returned, ∀ guess,
      let out := paths guess
      let mem := out.val.2.2
      out.val.1.flatMap TeamRAM.Event.choices = List.ofFn guess ∧ traceCost out.val.1 ≤ time ∧ signedWeight out.val.1 = 1 ∧
      (∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
        JointHeader.BootHeaderState F f B.advice p pub hdr z saved ∧
        ∀ i < (arena).next, mem i = Pins.preparedMemory B.layout (Pins.extendGuess guess) saved B.layout.count i) ∧
      JointHeader.FlatAt mem f.dst hdr ∧
      (∃ passed, (nativeCode).symm ⟨profileRAM mem f.dst,passed⟩ = q) ∧
      ∀ i, readings mem (dest+i.val) = ParseBatchSort.value (fun j => emit.eval
        (Sum.elim (Sum.elim x word) (output aug rounds le_rfl (repeatLeaf (fan sched) source rounds) x (plan.compiled.machine.packBits leaf rounds le_rfl q))) (i,j)) := by
  intro T B refPacket pub G exterior F f initial returned time dest
  let decl := DeclarationBits.spelling physicalHeader.cube
  let encoded := JointHeader.padded (JointHeader.evaluation (List.ofFn word++decl) tally physicalHeader.rawCounts) 0
  have spelling : hdr = encoded := physicalHeader.bits_eq_emitted
  have encLen : encoded.length = L.header := spelling ▸ length
  have common : ∀ t, (L.exteriorEquiv wire.val).broadcast t = JointHeader.headerBits encoded encLen := by
    intro t
    have h : JointHeader.observed L wire.val t = encoded := (wire.property t).trans spelling
    have he := JointHeader.observed_bits L wire.val t
    have same {l₁ l₂ : List Bool} {h₁ : l₁.length = L.header} {h₂ : l₂.length = L.header} (eqn : l₁=l₂) :
        JointHeader.headerBits l₁ h₁ = JointHeader.headerBits l₂ h₂ := by cases eqn; rfl
    exact he.symm.trans (same h)
  have result := reader.projected_profile_startupReservedCommonWith physical P S fit valuation entry totals old L
    M leaf bottom x rfl widths order fits (fun _ z => .inl (.inl z)) aug
    (plan.compiled.tapeSteps_project fmt hdrPorts key wr hm) source
    (Boundary.seedTapeFrame_geometry sched plan G₀ tileOrder position bottom x) emit D gateCeiling boot bootBits strings
    word decl tally 0 physicalHeader.rawCounts gateFit encLen wire.val common u pin mac bank regions copiesFit width endFits
  exact spelling.symm ▸ result

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedPublicationFields

/-! # The true combined signed reference packet supplies the demand publisher's inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots
open Packing RoutingOutputs DiagonalResidueRAM GeometryAdvice
open scoped Classical

/-- The global demand-table address bound covers each scalar in the directory
frame, including the occupied extent and the supplied-bit block length. -/
theorem publication_dimensions {w : ℕ} (dir : Directory.Layout) (pb lb extent : ℕ)
    (fields : dir.fields≤2) (wordFit : 1<2^w)
    (room : Directory.ISA.wordBound (Directory.ISA.placementBound dir pb lb extent) < 2^w) :
    dir.entries < 2^w ∧ dir.sites < 2^w ∧ dir.block < 2^w ∧ dir.description < 2^w ∧ dir.fields-1 < 2^w := by
  let M := Directory.ISA.placementBound dir pb lb extent
  have small : M < 2^w := by
    apply lt_of_le_of_lt _ room
    change M ≤ Directory.ISA.wordBound M
    unfold Directory.ISA.wordBound
    nlinarith [Nat.zero_le (M^4),Nat.zero_le (M^3),Nat.zero_le (M^2)]
  dsimp only [M,Directory.ISA.placementBound,Directory.Layout.candidates] at small
  omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
/-- Read the actual host address, complete directory dimensions and geometry
control bank from the single combined signed extension on this returning pin.
All 31 ordinary operands and the booked pair/host intervals use the original
native bootstrap and the same live geometry directory. -/
theorem signed_publication_fields {w d : ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (arena : StartupArena) (u : Fin arena.teams) (slot : ℕ) (packet : ReferencePacket w d)
    (other : Arg → Word w) (old : Fin 81 → Word w)
    (origin raw team subtotalWidth fresh reserve gates outputs width off ell extent : ℕ)
    (guess : ℕ → Bool) {f : BroadcastFrame} {advice : AdviceLayout} {hdr : List Bool}
    {z : Bank w} {saved after : Memory w} :
    let B := arena.operands u slot packet
    let args := withDemandBase (task.routeBank arena.frame other) arena.next
    let pub := B.bank (core args origin task.cube.cables task.cube.cells)
    let live := dir.teams*dir.sites
    let controls := controlsBase origin task.cube.cables task.cube.cells dir.entries live
    let addr := bases origin task.cube.cables task.cube.cells dir.entries
    packet.extension = signedProfileExtension task old dir origin task.cube.cables task.cube.cells raw team
      subtotalWidth fresh reserve gates outputs width off ell →
    controls+8 < 2^w → 1<2^w → dir.fields≤2 → task.cube.stop < 2^w →
    Directory.ISA.wordBound (Directory.ISA.placementBound dir addr.privatePairs addr.livePairs extent) < 2^w →
    B.Fits w → ∀ {F : Pins.ProcessorFields B.layout}, JointHeader.BootHeaderState F f advice packet pub hdr z saved →
    (∀ i < arena.next, after i=Pins.preparedMemory B.layout guess saved B.layout.count i) →
    Header arena.frame origin task.cube.cables task.cube.cells dir.entries (readings after) ∧
      readings after (arena.frame+92)=controls ∧ DirectoryHeader dir arena.frame after ∧
      (packet.extension (41 : Fin 81)).val=task.cube.hostDirectory := by
  intro B args pub live controls addr installed ctrl word fields cubeFit room fits F boot resident
  have packed := installed.trans (signedProfileExtension_geometry task old dir origin task.cube.cables
    task.cube.cells raw team subtotalWidth fresh reserve gates outputs width off ell)
  have frame := routing_header arena u slot packet args _ origin task.cube.cables task.cube.cells dir.entries live
    reserve gates outputs width off ell guess fits (by change controls < 2^w; omega) packed boot resident
  obtain ⟨header,ptr,dimensions⟩ := routing_directory _ dir frame
    (publication_dimensions dir addr.privatePairs addr.livePairs extent fields word room)
  refine ⟨header,ptr,dimensions,?_⟩
  rw [installed]
  change task.cube.hostDirectory % 2^w = task.cube.hostDirectory
  apply Nat.mod_eq_of_lt
  have start : task.cube.hostDirectory ≤ task.cube.records := by unfold CubeArena.Layout.records; omega
  have pair : task.cube.records ≤ task.cube.pairBase := by unfold CubeArena.Layout.pairBase TableLayout.reserveEnd; omega
  exact (start.trans (pair.trans (show task.cube.pairBase ≤ task.cube.stop by
    unfold CubeArena.Layout.stop CubeArena.Layout.cellBank; omega))).trans_lt cubeFit

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
