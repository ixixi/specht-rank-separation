module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0466B
public import OAI.Computability.BorderVNP.PlaneProof.S0201
public import OAI.Computability.BorderVNP.PlaneProof.S0273
public import OAI.Computability.BorderVNP.PlaneProof.S0465
public import OAI.Computability.BorderVNP.PlaneProof.S0294
public import OAI.Computability.BorderVNP.PlaneProof.S0467
public import OAI.Computability.BorderVNP.PlaneProof.S0361
public import OAI.Computability.BorderVNP.PlaneProof.S0004

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostDest

/-! # Owned host scatter destinations in the allocated receiving-cell banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open BorderVNP.Cube RoutingISA Packing Crossing

variable (a : CubeArena.Layout) (frame : ℕ) (mem : ℕ → ℕ)

local notation "H" => HostScatter.Layout.fromFrame frame mem

/-- Every owned endpoint interval stays in the receiving allocation when its decoded
cell and relative interval fit the physical two-word cell directory. -/
theorem host_dest (ptr : mem (frame+72) = a.hostDirectory)
    (bank : ∀ c < a.cells, mem (a.hostDirectory+2*c+1) = a.cellBank+c*a.cellStride)
    (ends : ∀ i < (H).count, ∀ side, (H).Owned mem i side →
      (H).cell mem i side < a.cells ∧ mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ a.cellStride) :
    ∀ i < (H).count, ∀ side, (H).Owned mem i side →
      a.cellBank ≤ (H).dest mem i side ∧ (H).dest mem i side+(H).width mem i ≤ a.stop := by
  intro i hi side owned
  obtain ⟨hc, hr⟩ := ends i hi side owned
  let c := (H).cell mem i side
  have step := Nat.mul_le_mul_right a.cellStride (Nat.succ_le_of_lt hc)
  change (c+1)*a.cellStride ≤ a.cells*a.cellStride at step
  rw [Nat.succ_mul] at step
  change a.cellBank ≤ mem (mem (frame+72)+2*c+1) + mem ((H).relative+2*i+side.toNat) ∧
    mem (mem (frame+72)+2*c+1) + mem ((H).relative+2*i+side.toNat) + (H).width mem i ≤
      a.cellBank+a.cells*a.cellStride
  rw [ptr,bank c hc]
  omega

/-- A preserved bank-pointer column of the actual cell writer gives all absolute
destination bases consumed by the host scatter. -/
theorem host_banks_written (controls : ℕ) (axis : Fin (a.n+1)) (old : ℕ → ℕ)
    (keep : ∀ c < a.cells, mem (a.hostDirectory+2*c+1) =
      (a.cellWriter frame controls axis).written old a.cells (a.hostDirectory+2*c+1)) :
    ∀ c < a.cells, mem (a.hostDirectory+2*c+1) = a.cellBank+c*a.cellStride := by
  intro c hc
  exact (keep c hc).trans ((a.cellWriter frame controls axis).written_at old hc).2

open CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs

/-- On the published sparse geometry, every positive-width row comes from a true crossing edge.
Its actual endpoint and last lane lie in that cell's supplied input prefix. -/
theorem host_ends_supplied {D s m n d k w J A origin : ℕ} {P σ : Type*} [Fintype P] [Fintype σ]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin a.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n a.cells d k w σ) {x : σ → Bool} {old : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)
    {geo : ℕ → ℕ}
    (hdr : RoutingOutputs.Header frame origin m a.cells J mem) (img : RoutingOutputs.Image F old ports x origin geo)
    (keep : ∀ z, origin ≤ z → z < origin+5*m → mem z = geo z) :
    ∀ i < (H).count, ∀ side, (H).width mem i ≠ 0 →
      ∃ c : Fin a.cells, (H).cell mem i side=c.val ∧
        mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ suppliedSize N cell c := by
  intro i hi side nz
  have count : (H).count = m := hdr.edges
  let j : Fin m := ⟨i, count ▸ hi⟩
  have cable : (H).cables = origin := hdr.cables
  have relative : (H).relative = (bases origin m a.cells J).ends := hdr.ends
  have col (u : Fin 3) : mem ((H).cables+3*i+u.val) = CableTriples.get (CableTriples.row F x j) u := by
    rw [cable,Nat.mul_comm 3 i]
    have him : i < m := j.isLt
    have hu := u.isLt
    rw [keep _ (by omega) (by omega)]
    exact img.cable j u
  have wid : (H).width mem i = (CableTriples.row F x j).width := col 2
  rw [wid] at nz
  have found : j ∈ Set.range (CableTriples.wireOrd N cell edgeID) := by
    by_contra missing
    exact nz (congrArg Cube.LabelIndex.Cable.width (CableTriples.row_unused N cell aux siteID edgeID portID F rep codes j missing))
  obtain ⟨e, he⟩ := found
  have row := CableTriples.row_crossing N cell aux siteID edgeID portID F rep codes e
  rw [he] at row
  have positive : N.width e.val ≠ 0 := by
    intro zero
    rw [ite_eq_left zero] at row
    exact nz (congrArg Cube.LabelIndex.Cable.width row)
  rw [ite_eq_right positive] at row
  have actual := wid.trans (congrArg Cube.LabelIndex.Cable.width row)
  let last : Fin (N.width e.val) := ⟨N.width e.val-1,by omega⟩
  have offset (u : Fin 2) : mem ((H).relative+2*i+u.val) =
      ParseBatchSort.value (fun b => (SuppliedOffsets.frame F).eval x (.inl (endpoint (edgeID e.val) u),b)) := by
    rw [relative,Nat.mul_comm 2 i]
    have him : i < m := j.isLt
    have hu := u.isLt
    rw [keep _ (by dsimp [bases]; omega) (by dsimp [bases]; omega)]
    have eq : edgeID e.val = j := he
    rw [eq]
    exact img.endAt j u
  have lastEnd (off : ℕ) (c : Fin a.cells) (small : off+last.val < suppliedSize N cell c) :
      off+(H).width mem i ≤ suppliedSize N cell c := by
    change (H).width mem i = N.width e.val at actual
    dsimp only [last] at small
    omega
  cases side with
  | false =>
    have src : (H).cell mem i false = (cell (N.src e.val)).val :=
      (col 0).trans (congrArg (fun z => CableTriples.get z 0) row)
    refine ⟨cell (N.src e.val),src, lastEnd _ (cell (N.src e.val)) ?_⟩
    change mem ((H).relative+2*i+(0 : Fin 2).val)+last.val < _
    rw [offset 0]
    have lane := SuppliedOffsets.source_lane N cell aux siteID edgeID portID F rep fit e last
    exact lane.trans_lt (suppliedOrdinal N cell _ edgeID portID (.inl ⟨e,.inl rfl⟩) last).isLt
  | true =>
    have dst : (H).cell mem i true = (cell (N.dst e.val)).val :=
      (col 1).trans (congrArg (fun z => CableTriples.get z 1) row)
    refine ⟨cell (N.dst e.val),dst, lastEnd _ (cell (N.dst e.val)) ?_⟩
    change mem ((H).relative+2*i+(1 : Fin 2).val)+last.val < _
    rw [offset 1]
    have lane := SuppliedOffsets.dest_lane N cell aux siteID edgeID portID F rep fit e last
    exact lane.trans_lt (suppliedOrdinal N cell _ edgeID portID (.inl ⟨e,.inr rfl⟩) last).isLt

/-- On the published sparse geometry, every positive-width row comes from a true crossing edge.
Its last supplied lane fits the stride of the physical endpoint's cell. -/
theorem host_ends_positive {D s m n d k w J A origin : ℕ} {P σ : Type*} [Fintype P] [Fintype σ]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin a.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n a.cells d k w σ) {x : σ → Bool} {old : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)
    (room : ∀ c, suppliedSize N cell c ≤ a.cellStride) {geo : ℕ → ℕ}
    (hdr : RoutingOutputs.Header frame origin m a.cells J mem) (img : RoutingOutputs.Image F old ports x origin geo)
    (keep : ∀ z, origin ≤ z → z < origin+5*m → mem z = geo z) :
    ∀ i < (H).count, ∀ side, (H).width mem i ≠ 0 →
      (H).cell mem i side < a.cells ∧ mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ a.cellStride := by
  intro i hi side nz
  obtain ⟨c,hc,bound⟩ := host_ends_supplied a frame mem N cell aux siteID edgeID portID F
    rep codes fit hdr img keep i hi side nz
  exact ⟨hc ▸ c.isLt,bound.trans (room c)⟩

/-- On the published sparse geometry, every owned row comes from a true crossing edge.
Its last supplied lane fits the stride of the physical endpoint's cell. -/
theorem host_ends_geometry {D s m n d k w J A origin : ℕ} {P σ : Type*} [Fintype P] [Fintype σ]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin a.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n a.cells d k w σ) {x : σ → Bool} {old : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)
    (room : ∀ c, suppliedSize N cell c ≤ a.cellStride) {geo : ℕ → ℕ}
    (hdr : RoutingOutputs.Header frame origin m a.cells J mem) (img : RoutingOutputs.Image F old ports x origin geo)
    (keep : ∀ z, origin ≤ z → z < origin+5*m → mem z = geo z) :
    ∀ i < (H).count, ∀ side, (H).Owned mem i side →
      (H).cell mem i side < a.cells ∧ mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ a.cellStride :=
  fun i hi side owned => host_ends_positive a frame mem N cell aux siteID edgeID portID F rep codes fit room hdr img keep i hi side owned.1

/-- Containment for the real post-directory host pass. Later stages need only retain
the emitted geometry's cable and offset columns and the writer's bank-pointer column. -/
theorem host_dest_of_publication {D s m n d k w J A origin controls R : ℕ} {P σ : Type*}
    [Fintype P] [Fintype σ] {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin a.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n a.cells d k w σ) {x : σ → Bool} {old : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)
    (room : ∀ c, suppliedSize N cell c ≤ a.cellStride) {geo input scheduled written : ℕ → ℕ}
    (hdr : RoutingOutputs.Header frame origin m a.cells J mem) (img : RoutingOutputs.Image F old ports x origin geo)
    (keepGeo : ∀ z, origin ≤ z → z < origin+5*m → mem z = geo z) (axis : Fin (a.n+1))
    (pub : CubeArena.DirectoryImage a frame controls axis R input scheduled written)
    (ptr : mem (frame+72) = a.hostDirectory)
    (keepBank : ∀ c < a.cells, mem (a.hostDirectory+c*2+1) = written (a.hostDirectory+c*2+1)) :
    ∀ i < (H).count, ∀ side, (H).Owned mem i side →
      a.cellBank ≤ (H).dest mem i side ∧ (H).dest mem i side+(H).width mem i ≤ a.stop := by
  apply host_dest a frame mem ptr _ (host_ends_geometry a frame mem N cell aux siteID edgeID portID
    F rep codes fit room hdr img keepGeo)
  intro c hc
  rw [Nat.mul_comm 2 c,keepBank c hc]
  exact (pub.hostRows c hc).2

end FiniteEvaluator.CubeAllocation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointReaderValue

/-! # The actual matrix entry left on a globally accepted physical assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM TeamContraction CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped Classical

variable {dim box lanes selectors symbols w n : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    {gen : Fragment IO} (S : PositiveTeam id gen n w)

/-- The unique returning deterministic subtotal computation on a passing
prepared assignment. Its output memory contains the serialized totals. -/
noncomputable def finish (p : S.Prefix) (ok : S.tallyReturns p) :
    Returns (finishExpansion signedOccurrences) S.pub (install gen n S.routines)
      (cellBank S.pub (install gen n S.routines) p.2.val.2.1 p.2.val.2.2) p.2.val.2.2 :=
  ok.some

/-- A returning nonlead tally has exactly the unit continuation weight. -/
theorem other_reader_one (p : S.Prefix) (ok : S.tallyReturns p)
    (other : (S.finish p ok).val.2.2 (S.pub 0).val ≠ 0) : S.readerWeight p = 1 :=
  Diagonal.tallyValue_otherTeam _ _ _ _ signedOccurrences signedOccurrences_deterministic (by decide)
    (S.finish p ok).property other

end RoutingISA.Evaluator.PositiveTeam

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator
open BorderVNP.Cube
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {teamPred r multBits tally w pin exp : ℕ} (reader : ChosenReader chart (teamPred+1) r multBits tally w pin)

local notation "h" => pairedTableParameters (k+1) s
local notation "query" => Board.Physical h pin tally (G.Entry ⊕ ι)
local notation "guess" reader => Guess (Fin h) (ChosenReader.gridRank reader) (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)

/-- Physical lead-team receipt on the native memory produced by its genuine
finished subtotal stage. Its fields name actual locations and bytes, not
an assertion that a contraction or a matrix has the desired value. -/
structure ReaderImage (pub : Arg → Word w) (out : Memory w)
    (rowBits colBits : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (μ : Fin (pairedTableParameters (k+1) s) →₀ ℕ) (δ : G.Entry ⊕ ι → ℕ) where
  /-- Packed reader's public work registers and source addresses. -/
  base : ℕ
  /-- Start of the native residue entry's working region. -/
  entry : ℕ
  /-- Packed literal containing its actual gate program. -/
  dense : ℕ
  /-- Substituted binary index. -/
  row : ℕ
  /-- Live binary index. -/
  col : ℕ
  /-- Binary subtotal word array. -/
  totals : ℕ
  /-- The same extended directory stored in the native packet. -/
  extension : Fin 81 → Word w
  /-- Physical output of the finite-field staged reader is allocated in this word range. -/
  layout : DiagonalResidueRAM.Layout base entry dense
    (sourceAddress row col totals ∘ (Fintype.equivFin query).symm) (Fintype.card (guess reader)) reader.gates w
  /-- The startup frame fits the public address space. -/
  frame : (pub 0).val+30 < 2^w
  /-- Native read of the finite circuit header. -/
  control : packFrame pub out dense entry (6+3*reader.gates+Fintype.card query)
  /-- The bytes of the actual advised circuit remain at the addressed memory range. -/
  literal : DiagonalTallyBits.WordsAt out dense ((reader.nativePacket base entry row col totals extension).entry.map wordBits)
  /-- Every named original bit of the substituted row is present. -/
  rowImage : ∀ j, out (row+j.val) = wordBit w (rowBits j)
  /-- Every original bit of the independent live column is present. -/
  colImage : ∀ j, out (col+j.val) = wordBit w (colBits j)
  /-- The accumulated parameter exponents occupy their numbered coordinates. -/
  powers : ∀ (i : Fin h) (j : Fin tally), out (totals+i.val*tally+j.val) = wordBit w ((μ i).testBit j.val)
  /-- Every gadget coordinate is the true sum of its occurrence multiplicities. -/
  gadgets : ∀ (i : G.Entry ⊕ ι) (j : Fin tally), out (totals+(h+(Fintype.equivFin (G.Entry ⊕ ι) i).val)*tally+j.val) =
    wordBit w ((δ i).testBit j.val)

variable {dim box lanes selectors symbols n : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    {gen : Fragment IO} (S : Fin (teamPred+1) → PositiveTeam id gen n w)
    (joint : ∀ a : (u : Fin (teamPred+1)) → (S u).Prefix,
      JoinedCells (fun u => (S u).pub) (fun u => (S u).postMemory) (fun u => (S u).generated) a)
    (a : PositiveAssignment S joint) (ok : positivePass S joint a)

/-- Reduction of this actual accepted joint term. All nonlead subtotal
continuations return one. The lead team's genuine circuit handles the
independently guessed raw pin, including out-of-range codes. -/
theorem joint_entry (rowBits : Fin ((h+2)*pin) → Bool) (j : Index (Fin (Module.finrank (ZMod R.p) chart.E))
    (Fin h) (chart.pinRadius (teamPred+1) r)) (t : Tally (Fin (teamPred+1)) (Fin h) (G.Entry ⊕ ι) exp)
    (sign : (joint a.1).privateWeight a.2 = 1)
    (team : ∀ u, ((S u).finish (a.1 u) (ok.2 u)).val.2.2 ((S u).pub 0).val = u.val)
    (I : ReaderImage reader (S 0).pub ((S 0).finish (a.1 0) (ok.2 0)).val.2.2 rowBits
      ((boxPinCodec h reader.rankFits reader.boxFits).encode j) t.exponents (fun l => ∑ u, t.counts u l))
    (range : ResidueIndex.Fits (chart.pinRadius (teamPred+1) r) (parameterShift t.exponents))
    (widthP : ∀ i, t.exponents i < 2^tally)
    (multiplicity : ∀ l, ∑ u, t.counts u l < 2^multBits)
    (widthG : ∀ l, ∑ u, t.counts u l < 2^tally) :
    let codec := boxPinCodec h reader.rankFits reader.boxFits
    (positiveWeight S joint a : ZMod R.p) = (codec.decode rowBits).elim 0 fun i =>
      entryWeight R.p (Module.finBasis (ZMod R.p) chart.E) (chart.pinRadius (teamPred+1) r) (R.p^reader.power)
        (pow_pos R.prime.pos reader.power) (signedEquations chart.E k s ord chart.advice) t.exponents i j
        (t.coefficient chart.gadgets) := by
  intro codec
  unfold positiveWeight
  rw [sign,one_mul,Finset.prod_eq_single (0 : Fin (teamPred+1))]
  · have read := reader.tallyValue_entry (S 0).pub _ _ _ signedOccurrences signedOccurrences_deterministic (by decide)
      ((S 0).finish (a.1 0) (ok.2 0)).property (Fin.ext (team 0)) I.base I.entry I.dense I.row I.col I.totals I.extension
      I.layout I.frame I.control I.literal rowBits (codec.encode j) t.exponents (fun l => ∑ u, t.counts u l)
      I.rowImage I.colImage I.powers I.gadgets range widthP multiplicity widthG
    have back : (boxPinCodec h reader.rankFits reader.boxFits).decode (codec.encode j) = some j :=
      (codec.decode_eq_some (codec.encode j) j).mpr rfl
    change _ = (codec.decode rowBits).elim 0 _ at read
    simp only [back,Option.elim_some] at read
    refine read.trans ?_
    unfold Tally.coefficient
    congr 1
  · intro u _ other
    exact (S u).other_reader_one (a.1 u) (ok.2 u) (fun eq => other (Fin.ext ((team u).symm.trans (congrArg Fin.val eq))))
  · simp

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSignedBundleOutput

/-! # Publishing and reading the two sorted bundle-header banks after the signed cell packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open Crossing Packing Packing.BottomReports RoutingISA VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM
open RoutingISA.Evaluator GeometryFrameEncoding ParseBatchSort Packing.CellAddressCircuit
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

variable {Γ : Type} [Fintype Γ] {o extra w : ℕ}

/-- Consecutive output words from two frames over the same public input.
Adding the second field preserves every address of the first. -/
noncomputable def appendWords (first : Frame Γ (Fin o × Fin w)) (second : Frame Γ (Fin extra × Fin w)) :
    Frame Γ (Fin (o+extra) × Fin w) :=
  (parallelFrame first second).select fun z =>
    Fin.addCases (fun i => Sum.inl (i,z.2)) (fun i => Sum.inr (i,z.2)) z.1

theorem appendWords_size (first : Frame Γ (Fin o × Fin w)) (second : Frame Γ (Fin extra × Fin w)) :
    (appendWords first second).size = first.size+second.size := by
  simp [appendWords,parallelFrame_size]

theorem appendWords_first (first : Frame Γ (Fin o × Fin w)) (second : Frame Γ (Fin extra × Fin w))
    (x : Γ → Bool) (i : Fin o) (b : Fin w) :
    (appendWords first second).eval x (i.castAdd extra,b) = first.eval x (i,b) := by
  simp only [appendWords,Frame.select_eval,Fin.addCases_left,parallelFrame_eval_inl]

theorem appendWords_second (first : Frame Γ (Fin o × Fin w)) (second : Frame Γ (Fin extra × Fin w))
    (x : Γ → Bool) (i : Fin extra) (b : Fin w) :
    (appendWords first second).eval x (Fin.natAdd o i,b) = second.eval x (i,b) := by
  simp only [appendWords,Frame.select_eval,Fin.addCases_right,parallelFrame_eval_inr]

end PackedHistoryCircuit.Retained

namespace PackedHistoryCircuit

open Crossing Packing Packing.BottomReports RoutingISA VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM
open RoutingISA.Evaluator GeometryFrameEncoding ParseBatchSort Packing.CellAddressCircuit
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

variable {X Y V Z : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype Z]
    {reserve active o w J s m n d k b : ℕ} (hist : Frame (X ⊕ Y) (V ⊕ Unit)) (ord : Y ≃ Fin active)
    (fit : active≤reserve) (x : X → Bool) (word : Fin reserve → Bool)
    (first : Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin w)) (src : Frame ((X ⊕ Fin reserve) ⊕ V) Z)
    (banks : CellBanks.Layout) (F : Fields s m n banks.cells d k w Z)
    (old : Fin J → Fin s) (desc gap : ℕ) (shape : Fin J → BundleSort.Shape) (valid : Frame Z Unit)

local notation3 (prettyPrint := false) "bankWords" => (BundleSort.headerBanks banks F b old desc gap shape valid).subst src
local notation3 (prettyPrint := false) "both" => Retained.appendWords first bankWords
local notation3 (prettyPrint := false) "input" => Retained.branch hist ord fit x word
local notation3 (prettyPrint := false) "prepared" => BundleSort.source banks.cells b
  (BundleSort.geometryHeaders F old desc (BundleSort.bankConfig banks gap valid) shape)

/-- The same physical path publishes the unchanged cell packet, the sorted
header payload and its inverse marker ranks. Reconstruction has the same
running time, original private choices and preserved lower memory in both
components of this conclusion. -/
theorem ProfilePaths.split_headerBanks
    {CodeBits native time dest : ℕ} {code : Code} {pub : Arg → Word native} {mac : TeamOpcode.Macros native 8}
    {bank : RoutingISA.Bank native} {mem : Memory native} {ok : Prop} {resident : (Fin CodeBits → Bool) → Memory native → Prop}
    (paths : ProfilePaths code CodeBits pub mac bank mem ok time dest (emittedWords hist ord fit both x word) resident) :
    ProfilePaths code CodeBits pub mac bank mem ok time dest (emittedWords hist ord fit first x word) resident ∧
      ∀ (run : Returns code pub mac bank mem) (i : Fin (2^b+2^b)),
        readings run.val.2.2 (dest+o+i.val) = value (fun t =>
          (CellPacketGeometry.geometry prepared).eval (src.eval input) (.inl (i,t))) := by
  constructor
  · refine ⟨paths.passes,fun good => ?_,paths.memory⟩
    obtain ⟨E,all⟩ := paths.outputs good
    refine ⟨E,fun g => ⟨(all g).1,(all g).2.1,(all g).2.2.1,fun i => ?_⟩⟩
    have read := (all g).2.2.2 (i.castAdd (2^b+2^b))
    simpa only [emittedWords,Fin.val_castAdd,Retained.appendWords_first] using read
  · intro path i
    have read := paths.words_of_return path (Fin.natAdd o i)
    simpa only [emittedWords,Fin.val_natAdd,Retained.appendWords_second,Frame.subst_eval,BundleSort.headerBanks,
      Frame.select_eval,Retained.branch,Nat.add_assoc] using read

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
