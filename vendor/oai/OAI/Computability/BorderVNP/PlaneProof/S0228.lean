module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0180
public import OAI.Computability.BorderVNP.PlaneProof.S0220
public import OAI.Computability.BorderVNP.PlaneProof.S0182
public import OAI.Computability.BorderVNP.PlaneProof.S0193
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0145
public import OAI.Computability.BorderVNP.PlaneProof.S0201
public import OAI.Computability.BorderVNP.PlaneProof.S0140
public import OAI.Computability.BorderVNP.PlaneProof.S0221
public import OAI.Computability.BorderVNP.PlaneProof.S0206
public import OAI.Computability.BorderVNP.PlaneProof.S0187
public import OAI.Computability.BorderVNP.PlaneProof.S0119
public import OAI.Computability.BorderVNP.PlaneProof.S0213
public import OAI.Computability.BorderVNP.PlaneProof.S0105

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicEndpointSegmentInput

/-! # Wiring a complete successor table into the next segment classifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing StaticRows CombiningStep VPVNP.VerifierNetwork

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] (B : Type*) [Fintype B]
variable (nSites nEdges w : ℕ) {nSeeds : ℕ} (seed : A ≃ Fin nSeeds)
variable (f : Frame (Source e B A nSites nEdges nSeeds w) (Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w))

/-- Select the designated charge and the complete public cable/site table in the exact
input order used by the next epoch's geometric classifier. -/
noncomputable def segmentInput : Frame (Source e B A nSites nEdges nSeeds w)
    (PublicSegments.Raw B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w w) :=
  (withCharges e B nSites nEdges w seed f).select (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl))

/-- The reader costs at most three additional gates per public cable candidate. -/
theorem segmentInput_size : (segmentInput e B nSites nEdges w seed f).size ≤ f.size + 3*edgeCapacity e nEdges nSeeds := by
  rw [segmentInput,Frame.select_size]
  exact withCharges_size e B nSites nEdges w seed f

variable (x : Source e B A nSites nEdges nSeeds w → Bool)

/-- Both the full site payload and the sparse cable fields pass through the selection. -/
theorem segmentInput_table (i : Inputs B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w w) :
    (segmentInput e B nSites nEdges w seed f).eval x (.inr i) = f.eval x (.inl i) :=
  (Frame.select_eval ..).trans (withCharges_table e B nSites nEdges w seed f x (.inl i))

variable [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (src : SourceData e p bin perm positive oldSite old seed dummy first q x)
variable (out : Result e p bin perm positive oldSite old seed dummy first q x (f.eval x))

include out in
/-- The actual successor pointers and widths satisfy the next endpoint join's representation predicate. -/
theorem segmentInput_rows :
    PublicEndpoints.Represents (output e p bin perm positive first q).layout (siteRows e p oldSite seed.toEmbedding)
      (outputRows e p bin perm positive first q old seed.toEmbedding) dummy
      ((segmentInput e B nSites nEdges w seed f).eval x ∘ Sum.inr) := by
  have fields : (segmentInput e B nSites nEdges w seed f).eval x ∘ Sum.inr = f.eval x ∘ Sum.inl :=
    funext (segmentInput_table e B nSites nEdges w seed f x)
  rw [fields]
  exact out.rows

include out in
/-- A public successor site carries exactly the payload supplied by the preceding site circuit. -/
theorem segmentInput_site (s : Fin (siteCapacity e nSites nSeeds)) (j : B) :
    (segmentInput e B nSites nEdges w seed f).eval x (.inr (.inl (s,j))) = x (.inl (s,j)) :=
  (segmentInput_table e B nSites nEdges w seed f x _).trans (out.sites _)

include src out in
/-- The geometric classifier receives the actual post-mask at every occupied cable name. -/
theorem segmentInput_charge (z : EdgeShape e p bin perm) :
    (segmentInput e B nSites nEdges w seed f).eval x (.inl (edgeRows e p bin perm old seed.toEmbedding z)) =
      postMask p bin perm e positive q z :=
  (Frame.select_eval ..).trans (withCharges_edge e B nSites nEdges w seed f x p bin perm positive oldSite old dummy first q src out z)

include out in
/-- Unused physical row numbers arrive at the geometric classifier with a false charge. -/
theorem segmentInput_hole (i : Fin (edgeCapacity e nEdges nSeeds)) (hi : i ∉ Set.range (edgeRows e p bin perm old seed.toEmbedding)) :
    (segmentInput e B nSites nEdges w seed f).eval x (.inl i) = false :=
  (Frame.select_eval ..).trans (withCharges_hole e B nSites nEdges w seed f x p bin perm positive oldSite old dummy first q out i hi)

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalChosenReader

/-! # Concrete input to the live program at a boundary point

The public program receives a distinguished index and the staged Boolean
circuit for a matrix entry. The residue eigenvector is used in the proof and
occupies no part of the processor input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput
open DiagonalResidueRAM ResidueRates VPVNP
open scoped Classical BigOperators

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
variable {R : CommonField G aux q k s ord}

/-- The box radius used simultaneously for the live and substituted pin. -/
noncomputable abbrev AdvisedBranch.pinRadius (chart : AdvisedBranch R) (teams r : ℕ) : ℕ :=
  radius (batchDegree teams (pairedTableParameters (k+1) s) r k) chart.degreeSum

/-- A field and pin reader, with all its concrete counting and memory resources.
The basis is shared with the matrix action. The pin only names the distinguished
coordinate, and the finite verifier accepts the matrix-entry witnesses. -/
structure ChosenReader (chart : AdvisedBranch R) [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    (teams r multBits tally word pin : ℕ) where
  /-- Exponent in the extraction power of the prime characteristic. -/
  power : ℕ
  positive : 0 < power
  fixes : ∀ a : chart.E, a^(R.p^power) = a
  /-- The one index that the unit branch is programmed to recognize. -/
  star : Index (Fin (Module.finrank (ZMod R.p) chart.E)) (Fin (pairedTableParameters (k+1) s))
    (chart.pinRadius teams r)
  rankFits : Module.finrank (ZMod R.p) chart.E ≤ 2^pin
  boxFits : 2*(chart.pinRadius teams r) < 2^pin
  /-- Cardinality of the finite interpolation field. -/
  gridCard : ℕ
  /-- Number of prime-field limbs in an interpolation-grid element. -/
  gridRank : ℕ
  /-- Length of the actual gate program supplied in the literals. -/
  gates : ℕ
  /-- Shared Boolean program reading the two pins, subtotals and finite-field guesses. -/
  circuit : BooleanTranscript.Circuit (Fin (Fintype.card
    (Board.Physical (pairedTableParameters (k+1) s) pin tally (G.Entry ⊕ ι) ⊕
      Guess (Fin (pairedTableParameters (k+1) s)) gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)))) gates
  counts : StagedEntries
    (Guess (Fin (pairedTableParameters (k+1) s)) gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p))
    (Module.finBasis (ZMod R.p) chart.E) (R.p^power) (chart.pinRadius teams r)
    (pow_pos R.prime.pos power) rankFits boxFits
    (signedEquations chart.E k s ord chart.advice) chart.gadgets multBits tally circuit

variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally word pin : ℕ}

/-- The bit, register and execution cost of the actual selected reader. -/
noncomputable def ChosenReader.charge (reader : ChosenReader chart teams r multBits tally word pin) : ℕ :=
  let Q := R.p^reader.power
  let sizes : ReaderSizes :=
    ⟨pairedTableParameters (k+1) s, adviceGateBudget (2*(k+1)) k s, Fintype.card (G.Entry ⊕ ι),
      multBits, pin, tally, Module.finrank (ZMod R.p) chart.E, reader.gridRank, word, R.p, Q,
      chart.pinRadius teams r,(Q-1)*chart.degreeSum,reader.gridCard⟩
  sizes.stagedCharge reader.gates

/-- The exact typed certificate that the native packing and evaluation program
must supply on the chosen chart and reader. -/
abbrev ChosenReader.Realization {teamsPred : ℕ}
    (reader : ChosenReader chart (teamsPred+1) r multBits tally word pin)
    (t link inner : ℕ) (Edge : Type) [Fintype Edge] :=
  RealizedBranchColumn (Module.finBasis (ZMod R.p) chart.E) (pow_pos R.prime.pos reader.power)
    ord (signedEquations chart.E k s ord chart.advice) chart.gadgets reader.rankFits reader.boxFits
    reader.star teamsPred r t link inner Edge

/-- The chart construction chooses a charged reader such that a correct realization
on a specified physical wire system would give the diagonal contradiction. -/
theorem exists_chosen_reader (G : PaidIdentity K D m) (aux : ι → K) :
    ∃ A C : ℕ, ∀ {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
      {R : CommonField G aux q k s ord} (chart : AdvisedBranch R)
      (teamsPred r multBits tally word T link : ℕ) (Edge : Type) [Fintype Edge],
      ReaderInputs chart (teamsPred+1) r multBits T → tally ≤ T → word ≤ T →
      letI : Fact R.p.Prime := ⟨R.prime⟩
      letI : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
      ∃ reader : ChosenReader chart (teamsPred+1) r multBits tally word (T+6),
        reader.charge ≤ A*(T+1)^C ∧ ∀ t inner, IsEmpty (reader.Realization t link inner Edge) := by
  obtain ⟨A,C,stage⟩ := staged_chart_data G aux
  refine ⟨A,C,?_⟩
  intro q k s ord R chart pred r mb tally word T link Edge _ inputs ht hw
  let : Fact R.p.Prime := ⟨R.prime⟩
  let : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
  let h := pairedTableParameters (k+1) s
  obtain ⟨e,he,fixes,_,star,_,fail,hd,hH,N,d',gates,cost,circuit,counts⟩ :=
    stage (Fin ((h+2)*(T+6))) (Layout.Wire pred r link Edge) chart (pred+1) r mb tally word T inputs ht hw
  let reader : ChosenReader chart (pred+1) r mb tally word (T+6) :=
    ⟨e,he,fixes,star,hd,hH,N,d',gates,circuit,counts⟩
  exact ⟨reader,cost,fun _ _ => ⟨fun col => col.contradiction fail⟩⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.GeometryAdvicePipeline

/-! # From actual processor literals and profile bits to packed public placement words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open GeometryFrameEncoding DiagonalResidueRAM

variable {u o b w : ℕ}

/-- The gate program, input addresses, validity address, and row-major output addresses. -/
def packet (base start : ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (src : Fin u → ℕ) : List (Word w) :=
  payload w base start t.circuit src ++ GeometryOutput.referenceWords w base t

/-- All staged words are included in the distributed literal length. -/
theorem packet_length (base start : ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (src : Fin u → ℕ) :
    (packet (w := w) base start t src).length = GeometryOutput.packetCount u t.size o b := by
  simp [packet,payload_length,GeometryOutput.packetCount]

/-- The fixed native table, with literal deinterleaving, public gate evaluation, the
validity guard and packing of all selected geometry outputs. -/
def reconstruct : Code := .seq readStripe GeometryOutput.staged

/-- The physical start state of the reconstruction table. The circuit description is
present in actual literal fields and the profile inputs are read through the public
source-address list. This precondition places no decoded advice in scratch. -/
structure PhysicalInput (pub : Arg → Word w) (m : Memory w) (f : BroadcastFrame) (a : Stripe)
    (L : Pins.Layout) (P : Pins.ProcessorFields L) (l : GeometryOutput.Layout) (base start : ℕ)
    (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool) : Prop where
  /-- The parser's field sizes agree with the broadcast program. -/
  dimensions : L.processors = f.processors ∧ L.literal = f.literal ∧ L.stride = f.stride
  /-- Actual time-zero words for the processor fields with geometry stripes installed. -/
  literal : (a.install P (serialized (packet (w := w) base start t src))).ContainsInput m
  /-- The physical input frame. -/
  broadcast : f.At (readings pub) (readings m)
  /-- The geometry stripe's start, per-processor length, dense base, word count and width. -/
  stripe : a.At w (readings pub) (readings m)
  /-- The count agrees with the serialized gate and output-address payload. -/
  count : a.words = GeometryOutput.packetCount u t.size o b
  /-- The unpacker's true directory (frame words 98–101). -/
  pack : GeometryAdvicePrepare.frame98 pub m a.dense start (GeometryOutput.packetCount u t.size o b)
  /-- Output array directory (frame words 104–108). -/
  output : l.loaded pub m
  /-- The circuit's actual public inputs. -/
  sources : ∀ i, m (src i) = wordBit w (x i)
  /-- Copying geometry advice preserves every profile input. -/
  disjoint : ∀ i, src i < a.dense ∨ a.dense+a.words*w ≤ src i

private theorem staged_input (pub : Arg → Word w) (m : Memory w) (f : BroadcastFrame) (a : Stripe)
    (L : Pins.Layout) (P : Pins.ProcessorFields L) (l : GeometryOutput.Layout) (base start : ℕ)
    (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (space : a.Fits f w (pub 0).val) (h : PhysicalInput pub m f a L P l base start src t x) :
    GeometryOutput.Input pub (a.image f.stride m (a.words*w)) l base start a.dense src t x := by
  have field (j : ℕ) (hj : j ≤ 108) :
      a.image f.stride m (a.words*w) ((pub 0).val+j) = m ((pub 0).val+j) :=
    a.image_outside m (Or.inl (by have := space.afterFrame; omega))
  have hw : 0 < w := by
    by_contra! hw
    have he : w = 0 := by omega
    subst w
    have hn := space.denseFit
    have hb := space.afterFrame
    simp at hn
    omega
  constructor
  case packFrame =>
    unfold GeometryAdvicePrepare.frame98
    simp only [field 98 (by decide),field 99 (by decide),field 100 (by decide),field 101 (by decide)]
    exact h.pack
  case outputFrame =>
    unfold GeometryOutput.Layout.loaded
    simp only [field 104 (by decide),field 105 (by decide),field 106 (by decide),
      field 107 (by decide),field 108 (by decide)]
    exact h.output
  case bits =>
    have bits := a.dense_words P (packet base start t src) m h.literal space.positive
      (h.dimensions.2.1 ▸ space.literal) ((packet_length ..).trans h.count.symm)
      (h.dimensions.1 ▸ space.capacity) hw
    simpa only [h.dimensions.2.2,packet] using bits
  case sources =>
    exact fun i => (a.image_outside m (h.disjoint i)).trans (h.sources i)

/-- True cost bound for the whole ordinary instruction table. -/
def cost (w u k o b : ℕ) :=
  beginStripe.slots + GeometryOutput.packetCount u k o b*w*(copyStripeBit.slots+1) + 1 +
    GeometryOutput.stagedTicks w u k o b

set_option maxRecDepth 4000 in
/-- On a valid profile the native table produces the actual packed output words from the
original Boolean gate model. There are no private branch choices. The bound counts true
RAM ticks and the result includes every untouched memory position. -/
theorem reconstruct_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : BroadcastFrame) (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b)
    (x : Fin u → Bool) (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val)
    (layout : GeometryOutput.Placement pub l base start a.dense src t)
    (h : PhysicalInput pub m f a L P l base start src t x)
    (valid : GeometryOutput.validBit t (Sum.elim x Fin.elim0) = true) :
    ∃ es z mz, Runs pub mac reconstruct s m es z mz ∧ traceCost es ≤ cost w u t.size o b ∧
      es.flatMap TeamRAM.Event.choices = [] ∧
      GeometryOutput.Result (a.image f.stride m (a.words*w)) mz l base start t x := by
  obtain ⟨es,v,r,ct⟩ := readStripe_runs a f pub mac s m h.broadcast h.stripe fit space
  obtain ⟨z,mz,⟨fs,rs,tr⟩,result⟩ := GeometryOutput.staged_runs pub mac v _ l base start a.dense src t x
    layout (staged_input pub m f a L P l base start src t x space h) valid
  have actual := (plain_return GeometryOutput.staged (by decide) rs).1
  have used : es.flatMap TeamRAM.Event.choices = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    exact fun e he => (r.unsigned_events (by decide) e he).1
  refine ⟨_,z,mz,r.seq rs,?_,by simp only [List.flatMap_append,used,tr.2.1,List.nil_append],result⟩
  rw [show traceCost (es++fs) = traceCost es+traceCost fs from RAMBuckets.cost_append ..,actual,tr.1]
  exact Nat.add_le_add_right (h.count ▸ ct) _

/-- False validity prevents a return from every execution of the physical reconstruction
program, even when the caller supplies an arbitrary ambient choice tape. -/
theorem reconstruct_invalid (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : BroadcastFrame) (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b)
    (x : Fin u → Bool) (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val)
    (layout : GeometryOutput.Placement pub l base start a.dense src t)
    (h : PhysicalInput pub m f a L P l base start src t x)
    (invalid : GeometryOutput.validBit t (Sum.elim x Fin.elim0) = false)
    {es z mz} : ¬ Runs pub mac reconstruct s m es z mz := by
  obtain ⟨ds,v,r,ct⟩ := readStripe_runs a f pub mac s m h.broadcast h.stripe fit space
  intro run
  cases run with
  | atom hh _ _ => cases hh
  | seq first rest =>
    obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic (by decide) r
    exact GeometryOutput.staged_invalid_no_run pub mac _ _ l base start a.dense src t x layout
      (staged_input pub m f a L P l base start src t x space h) invalid rest

end GeometryAdvice

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketFinish

/-! # Exact packed argument and length for a native private-cell call

The chunk loop has written the tagged packet bits up to its cursor. This final
code appends the field terminator and external input, packs the complete payload,
and returns its actual word address and count in registers 5 and 15.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM RationalHitting.StackLanguage CellPacketEncode Packing.Directory.ISA

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Final native instructions for a packed private call. -/
def finish : Code := .seq writeSuffix (.seq (.seq packSetup CompactWrite.writer) countBurst)

/-- Registers above the two source and destination workspaces survive the complete
finishing pass, so the enclosing cell traversal may keep its counters there. -/
theorem finish_keeps_upper : ∀ i : Reg, 21 ≤ i.val → finish.keeps i = true := by decide

/-- Tick allowance for suffix stores, packing, and returning the word count. -/
def finishCost (p ext : List Bool) : ℕ :=
  7*ext.length+5 + ((4+(CompactWrite.setup.slots+(CompactWrite.step.slots+1)*(envelope p ext).length+2))+9)

/-- The complete finishing pass is linear in the true packet and external-bit lengths. -/
theorem finishCost_le (p ext : List Bool) : finishCost p ext ≤ 100*(p.length+ext.length+1) := by
  have s : CompactWrite.setup.slots = 7 := by decide
  have t : CompactWrite.step.slots ≤ 45 := by decide
  unfold finishCost
  simp only [s,envelope,List.length_append,codeWord_length]
  nlinarith only [Nat.mul_le_mul_left (2*p.length+1+ext.length) t]

/-- Memory and returned burst registers after completing the scratch payload. -/
theorem finish_run (s : Bank w) (m : Memory w) (p ext : List Bool) (extBase scratch burst : ℕ)
    (hw : 0 < w) (c : Constants (readings s))
    (h4 : readings s 4 = extBase) (h5 : readings s 5 = ext.length) (h6 : readings s 6 = scratch)
    (h7 : readings s 7 = burst) (h8 : readings s 8 = w)
    (h20 : readings s 20 = scratch+(pairWord p).length)
    (prefixBits : CompactWrite.Source m scratch (pairWord p))
    (extBits : CompactWrite.Source m extBase ext)
    (suffixApart : CompactWrite.Disjoint extBase ext.length (scratch+(pairWord p).length) ([true]++ext).length)
    (burstApart : CompactWrite.Disjoint scratch (envelope p ext).length burst (CompactFrame.pack w (envelope p ext)).length)
    (srcFit : extBase+ext.length < 2^w) (scratchFit : scratch+(envelope p ext).length < 2^w)
    (burstFit : burst+(CompactFrame.pack w (envelope p ext)).length ≤ 2^w)
    (countFit : (CompactFrame.pack w (envelope p ext)).length < 2^w) :
    BoundedRun pub macros finish s m (finishCost p ext) (fun z =>
      z.reg 5 = burst ∧ z.reg 15 = (CompactFrame.pack w (envelope p ext)).length ∧
      z.mem = readings (putWords (suffixMemory m (scratch+(pairWord p).length) ext)
        burst (CompactFrame.pack w (envelope p ext)))) := by
  let cursor := scratch+(pairWord p).length
  have length : cursor+([true]++ext).length = scratch+(envelope p ext).length := by
    simp only [cursor,envelope_eq,List.length_append,Nat.add_assoc]
  have suffix := writeSuffix_run (pub := pub) (macros := macros) s m ext extBase cursor c h4 h5 h20 extBits
    suffixApart srcFit (length ▸ scratchFit)
  apply suffix.seq
  rintro t mt ⟨regs,cur,hm⟩
  have filled : mt = suffixMemory m cursor ext := by
    apply funext
    intro i
    apply Fin.ext
    exact congrFun (hm.trans (putDigits_eq_putWords m cursor ([true]++ext) hw)) i
  have src : CompactWrite.Source mt scratch (envelope p ext) := by
    rw [envelope_eq]
    exact source_append_stores scratch (pairWord p) ([true]++ext) prefixBits hm
  have packed := pack_run (pub := pub) (macros := macros) t mt scratch burst (envelope p ext) hw
    ((regs 8 (by decide)).trans h8) ((regs 6 (by decide)).trans h6) ((regs 7 (by decide)).trans h7)
    (cur.trans length) src burstApart scratchFit.le burstFit
  apply packed.seq
  rintro u mu ⟨width,len,base,mem⟩
  apply (countBurst_run (pub := pub) (macros := macros) u mu (envelope p ext) hw width len countFit).mono le_rfl
  rintro z ⟨n,b,memory⟩
  exact ⟨b.trans base,n,memory.trans (filled ▸ mem)⟩

/-- A private call through the returned registers reads exactly the canonical packed payload. -/
theorem finish_burst {s : Bank w} {mt m : Memory w} (p ext : List Bool) (scratch burst : ℕ)
    (base : readings s 5 = burst) (count : readings s 15 = (CompactFrame.pack w (envelope p ext)).length)
    (mem : readings mt = readings (putWords (suffixMemory m (scratch+(pairWord p).length) ext)
      burst (CompactFrame.pack w (envelope p ext)))) :
    TeamRAM.previous mt (.burst (s 5).val (s 15).val) = CompactFrame.pack w (envelope p ext) := by
  have h : mt = _ := funext fun i => Fin.ext (congrFun mem i)
  change TeamRAM.previous mt (.burst (readings s 5) (readings s 15)) = _
  rw [base,count,h,CompactWrite.previous_putWords]

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentRows

/-! # Native emission of the sparse external argument directory

Two passes emit the crossing cable ends, in source order and then destination
order. A third pass emits the populated seven-word data deliveries whose
destinations are in the supplied bank. Each output names the logical offset
and the physical source. Word 29 of the indirect control frame receives the
number of emitted quadruples.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Cube.HostScatter Diagonal.ExternalSew.Fragments VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The physical lengths and pointers used by the sparse fragment scan. -/
structure Layout where
  /-- Host-scatter layout used to read both ends of each cable. -/
  host : Cube.HostScatter.Layout
  /-- Base address of the seven-word data-delivery rows. -/
  deliveries : ℕ
  /-- Number of data-delivery rows to examine. -/
  count : ℕ
  /-- Number of cells with supplied-width and cell-bank entries. -/
  cells : ℕ
  /-- Base address of the indirect frame holding the output pointer and emitted row count. -/
  control : ℕ
  /-- Base address for the four-word records emitted by the cable and data passes. -/
  quads : ℕ

/-- Decode the addresses used by the native program. -/
def Layout.fromFrame (head : ℕ) (m : ℕ → ℕ) : Layout :=
  ⟨Cube.HostScatter.Layout.fromFrame head m,m (head+8),m (head+9),m (head+11),m (head+92),m (m (head+92)+28)⟩

/-- First supplied-width word after the paired cable offsets. -/
def Layout.supplied (l : Layout) := l.host.relative+2*l.host.count

/-- Decode one seven-word data row in the public directory. -/
def Layout.row (l : Layout) (m : ℕ → ℕ) (i : ℕ) : Packing.Directory.Row :=
  let p := l.deliveries+7*i
  ⟨m p,m (p+1),m (p+2),m (p+3),m (p+4),m (p+5),m (p+6)⟩

/-- Supply intervals and cell-bank base addresses come from the actual geometry. -/
def Layout.liveRow (l : Layout) (m : ℕ → ℕ) (i : ℕ) :=
  live (fun c => m (l.supplied+c)) (fun c => m (l.host.cells+2*c+1)) (l.row m i)

/-- Source arrays that must survive while the compact result is appended. -/
def Layout.Input (l : Layout) (a : ℕ) : Prop :=
  (l.host.cables ≤ a ∧ a < l.host.cables+3*l.host.count) ∨
  (l.deliveries ≤ a ∧ a < l.deliveries+7*l.count) ∨
  (l.host.relative ≤ a ∧ a < l.supplied+l.cells) ∨
  (l.host.cells ≤ a ∧ a < l.host.cells+2*l.cells)

/-- Exact finite allocation and source-row constraints. -/
structure Layout.Fits (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop where
  head : l.host.frame+92 < 2^w
  control : l.control+29 < 2^w
  cableEnd : l.host.cables+3*l.host.count ≤ 2^w
  dataEnd : l.deliveries+7*l.count ≤ 2^w
  relativeEnd : l.supplied+l.cells < 2^w
  cellEnd : l.host.cells+2*l.cells ≤ 2^w
  quadEnd : l.quads+4*(2*l.host.count+l.count) ≤ 2^w
  cableCell : ∀ i < l.host.count, ∀ side, l.host.width m i ≠ 0 → l.host.cell m i false ≠ l.host.cell m i true →
    l.host.cell m i side < l.cells
  dataCell : ∀ i < l.count, (l.row m i).cell < l.cells
  cableSource : ∀ i < l.host.count, ∀ side, l.host.width m i ≠ 0 → l.host.cell m i false ≠ l.host.cell m i true →
    l.host.dest m i side < 2^w
  dataSource : ∀ i < l.count, ∀ q, l.liveRow m i = some q → q.source < 2^w
  outside : ∀ a, l.Input a → a < l.quads ∨ l.quads+4*(2*l.host.count+l.count) ≤ a
  controlOutside : l.control+29 < l.quads ∨ l.quads+4*(2*l.host.count+l.count) ≤ l.control+29

/-- Bind the actual frame and indirect control words once. Register 14 counts
occupied output records, 15 is the local pass index. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 3,.constant 4 4,.constant 5 7,
  readFrame 6 62 63 6,readFrame 7 62 63 7,readFrame 8 62 63 8,readFrame 9 62 63 9,
  readFrame 10 62 63 87,readFrame 11 62 63 72,readFrame 12 62 63 92,
  .constant 25 28,.binary .add 25 12 25,.load 13 25,.copy 14 0,
  .binary .mul 16 2 7,.binary .add 16 10 16]

/-- Store one accepted interval and advance the occupied count. -/
def appendQuad : Code := .block [
  .binary .mul 24 2 20,.binary .add 24 11 24,.binary .add 24 24 1,.load 24 24,.binary .add 24 24 21,
  .binary .mul 25 4 14,.binary .add 25 13 25,
  .store 25 20,.binary .add 25 25 1,.store 25 21,.binary .add 25 25 1,.store 25 24,
  .binary .add 25 25 1,.store 25 22,.binary .add 14 14 1]

/-- Read the width, both cells, and the public within-cell offset for the
selected endpoint. Internal cables and width-zero padding produce no output. -/
def cableStep (side : Bool) : Code := .block [
  .binary .mul 26 3 15,.binary .add 26 6 26,.load 20 26,.binary .add 26 26 1,.load 27 26,
  .binary .add 26 26 1,.load 22 26,
  .ifEq 20 27 .nop (.ifEq 22 0 .nop (.block [
    (if side then .copy 20 27 else .nop),.binary .mul 26 2 15,.binary .add 26 10 26,
    (if side then .binary .add 26 26 1 else .nop),.load 21 26,appendQuad])),
  .binary .add 15 15 1]

/-- Check whether a populated row begins in the actual cell's supplied bank.
Private site tapes lie beyond it. -/
def dataStep : Code := .block [
  .binary .mul 26 5 15,.binary .add 26 8 26,.binary .add 26 26 4,.load 20 26,
  .binary .add 26 26 1,.load 21 26,.binary .add 26 26 1,.load 22 26,
  .binary .add 26 16 20,.load 27 26,
  .ifLt 21 27 (.ifEq 22 0 .nop appendQuad) .nop,.binary .add 15 15 1]

/-- Publish the actual length after all three ordered passes. -/
def finish : Code := .block [.constant 25 29,.binary .add 25 12 25,.store 25 14]

/-- The fixed sparse external argument source program. -/
def program : Code := setup.seq ((FragmentBucket.forEach 15 7 (cableStep false)).seq
  ((FragmentBucket.forEach 15 7 (cableStep true)).seq ((FragmentBucket.forEach 15 9 dataStep).seq finish)))

/-- Exact list specified by the three public scan passes. -/
def Layout.stream (l : Layout) (m : ℕ → ℕ) :=
  Diagonal.ExternalSew.Fragments.stream l.host m (fun c => m (l.supplied+c))
    ((List.range l.count).map (l.row m))

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorRestore

/-! # Private restoration at the original typed translator's input port -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Private

open CellSparse.Packet.Native CellMacro.Generator VPVNP.RAMTape ExactQuantumFactoring.BitStackProgram
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0221 (ready emptyCounters)

private def port : Register → IO ⊕ Register
  | .input => .inl .env
  | k => .inr k

private theorem port_inj : Function.Injective port := by
  intro i j eq
  cases i <;> cases j <;> simp_all [port]

/-- The original `env` port holds the compact external suffix at entry and the
dense logical input at return. All other ports and private registers are framed. -/
def restore : Fragment IO where
  Scratch := Register
  body := (PrivateProcedure.lower (.seq scan (reverseMove .output .input))).onPorts port

/-- The physical native stack routine restores all true input bits, inserting zeros
only inside omitted gaps. All temporary stacks are empty when the ordinary typed
compiler starts reading the retained original directory. -/
theorem restore_run (width pos : ℕ) (tail : List Bool) (spans : List Span) (metadata old : List Bool) :
    ∃ t ≤ cost width tail pos spans+2*(expand width tail pos spans).length+1,
      restore.Runs t (io metadata (encode width tail pos spans) old) (io metadata (expand width tail pos spans) old) := by
  let dense := expand width tail pos spans
  obtain ⟨t,ht,scanRun⟩ := scan_run width tail spans pos []
  simp only [List.append_nil] at scanRun
  have rev := reverseMove_runs Register.output Register.input (by decide) (ready [] dense.reverse)
  change ExactQuantumFactoring.BitStackProgram.Runs _ _
    (Function.update (Function.update (ready [] dense.reverse) .output []) .input (dense.reverse.reverse++[])) (2*dense.reverse.length+1) at rev
  have state : Function.update (Function.update (ready [] dense.reverse) .output []) .input dense = ready dense [] := by
    funext i; cases i <;> rfl
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,state] at rev
  have h := PrivateProcedure.lower_runs (ExactQuantumFactoring.BitStackProgram.Runs.seq scanRun rev)
  refine ⟨(2*dense.length+1)+t,by dsimp only [dense]; omega,?_⟩
  apply (PrivateProcedure.lower _).runs_onPorts_framed port_inj h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · rintro (i|i) hi
    · cases i with
      | row | out => rfl
      | env => exact (hi .input rfl).elim
    · rfl

/-- The private clock is polynomial in the expanded local size. Positive-width
fragments ensure even a list of many tiny pieces fits the same local bound. -/
theorem restore_cost_le (width pos : ℕ) (tail : List Bool) (spans : List Span)
    (ordered : Ordered width pos spans) (positive : ∀ s ∈ spans, 0<s.bits.length) :
    cost width tail pos spans+2*(expand width tail pos spans).length+1 ≤ 100*(width+tail.length+1)^3 := by
  have calcCost {p : ℕ} (ss : List Span) (h : Ordered width p ss) (posBits : ∀ s ∈ ss, 0<s.bits.length) :
      cost width tail p ss ≤ 45*(width+1)^2*(width-p+1)+2*tail.length+3 := by
    induction ss generalizing p with
    | nil =>
      have le := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.sub_le width p) 1) 2
      have hi : 45*(width+1)^2 ≤ 45*(width+1)^2*(width-p+1) := Nat.le_mul_of_pos_right _ (by omega)
      dsimp [cost]; omega
    | cons s ss ih =>
      have start := h.1
      have stop := expand_length [] ss h.2
      simp only [List.length_nil,Nat.add_zero] at stop
      have used : s.stop ≤ width := by omega
      have t := ih h.2 (fun a ha => posBits a (List.mem_cons_of_mem _ ha))
      have length : s.bits.length ≤ width := by unfold Span.stop at used; omega
      have next : p < s.stop := by
        have := posBits s List.mem_cons_self
        unfold Span.stop; omega
      have step : width-s.stop+1+1 ≤ width-p+1 := by omega
      have slot := Nat.mul_le_mul_left (45*(width+1)^2) step
      rw [Nat.mul_succ] at slot
      have startWidth : s.start ≤ width := (Nat.le_add_right s.start s.bits.length).trans used
      have gap := Nat.pow_le_pow_left (Nat.add_le_add_right ((Nat.sub_le s.start p).trans startWidth) 1) 2
      have widthSq : width+1 ≤ (width+1)^2 := Nat.le_self_pow (by decide) _
      dsimp only [cost]
      omega
  have bound := calcCost spans ordered positive
  have len := expand_length tail spans ordered
  have cub := Nat.mul_le_mul_left (45*(width+1)^2) (Nat.add_le_add_right (Nat.sub_le width pos) 1)
  have mono := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right width tail.length) 1) 3
  have size : width+tail.length+1 ≤ (width+tail.length+1)^3 := Nat.le_self_pow (by decide) _
  rw [show 45*(width+1)^2*(width+1)=45*(width+1)^3 from by ring] at cub
  omega

end RoutingISA.SparseExterior.Private

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACompactPrepared

/-! # Chronological histories of the combined sparse-command preparation and dispatch

The preparation prefix is a genuine execution of the fixed word-level batch scan. It is
deterministic and has positive sign at every instruction. Each subsequent private call
uses its assigned burst in the memory produced by the scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactBatch

open VPVNP.BurstRAM CellDispatch CompactMachine CellMacro.Generator

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Native preparation of the physical bursts followed by signed execution of the cell rows. -/
def prepareDispatch : Code := .seq scan callOwnedCells

private def appendPrefix (pre : List (TeamRAM.Event w)) :
    List (TeamRAM.Event w) ↪ List (TeamRAM.Event w) :=
  ⟨(pre ++ ·), fun _ _ h => List.append_cancel_left h⟩

/-- All complete chronological histories, including the actual deterministic preparation. -/
noncomputable def preparedHistories (pre : List (TeamRAM.Event w)) (f : Frame)
    (pub : Arg → Word w) (mt : Memory w) (choices : List (Word w) → Finset Outcome) :
    Finset (List (TeamRAM.Event w)) :=
  (f.histories pub mt choices).map (appendPrefix pre)

/-- Membership in the finite set is exact acceptance by the combined assembled program,
with its full choice tape and the true memory after preparation. -/
theorem mem_prepared_iff_of {c : Code} (det : c.deterministic = true) (normal : c.withoutAccept = true) {s t : Bank w} {m mt : Memory w} {pre : List (TeamRAM.Event w)}
    (prep : Runs pub macros c s m pre t mt)
    {choices : List (Word w) → Finset Outcome} (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2)
    (frameFit : (pub 0).val+15 < 2^w)
    (room : (Frame.ofMemory pub mt).base+3*(Frame.ofMemory pub mt).count ≤ 2^w)
    {es : List (TeamRAM.Event w)} {bits : List (List Bool)} :
    TeamRAM.execute ((c.seq callOwnedCells).program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      es ∈ preparedHistories pre (Frame.ofMemory pub mt) pub mt choices ∧ es.map TeamRAM.Event.choices = bits := by
  rw [Code.execute_iff_runs (by simp only [Code.withoutAccept,normal,show callOwnedCells.withoutAccept = true by decide,Bool.and_self] : (c.seq callOwnedCells).withoutAccept = true)]
  apply and_congr_left
  intro _
  unfold preparedHistories
  rw [Finset.mem_map]
  constructor
  · rintro ⟨z,mz,r⟩
    obtain ⟨u,mu,xs,ys,rfl,first,rest⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := prep.unique_of_deterministic det first
    exact ⟨ys,(Frame.mem_histories spec frameFit room ys).2 rest.execute,rfl⟩
  · rintro ⟨ys,mem,rfl⟩
    have e := (Frame.mem_histories (s := t) spec frameFit room ys).1 mem
    obtain ⟨⟨u,mu,rest⟩,_⟩ := (Code.execute_iff_runs (by decide : callOwnedCells.withoutAccept = true)).1 e
    exact ⟨u,mu,prep.seq rest⟩

/-- Membership in the finite set is exact acceptance by the combined assembled program,
with its full choice tape and the true memory after preparation. -/
theorem mem_prepared_iff {s t : Bank w} {m mt : Memory w} {pre : List (TeamRAM.Event w)}
    (prep : Runs pub macros scan s m pre t mt)
    {choices : List (Word w) → Finset Outcome} (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2)
    (frameFit : (pub 0).val+15 < 2^w)
    (room : (Frame.ofMemory pub mt).base+3*(Frame.ofMemory pub mt).count ≤ 2^w)
    {es : List (TeamRAM.Event w)} {bits : List (List Bool)} :
    TeamRAM.execute (prepareDispatch.program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      es ∈ preparedHistories pre (Frame.ofMemory pub mt) pub mt choices ∧ es.map TeamRAM.Event.choices = bits :=
  mem_prepared_iff_of (by decide) (by decide) prep spec frameFit room

/-- Including the physical preparation in every history preserves the sum of its signed weights. -/
theorem sum_prepared_of {c : Code} (unsigned : c.unsigned = true) {s t : Bank w} {m mt : Memory w} {pre : List (TeamRAM.Event w)}
    (prep : Runs pub macros c s m pre t mt) (f : Frame) (choices : List (Word w) → Finset Outcome) :
    ∑ es ∈ preparedHistories pre f pub mt choices, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ∑ es ∈ f.histories pub mt choices, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod := by
  have pos : (pre.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod = 1 := by
    apply List.prod_eq_one
    intro n hn
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hn
    simp [(prep.unsigned_events unsigned e he).2, TeamRAM.Sign.value]
  rw [preparedHistories, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro es _
  change ((pre ++ es).map _).prod = _
  rw [List.map_append, List.prod_append, pos, one_mul]

/-- Including the physical preparation in every history preserves the sum of its signed weights. -/
theorem sum_prepared {s t : Bank w} {m mt : Memory w} {pre : List (TeamRAM.Event w)}
    (prep : Runs pub macros scan s m pre t mt) (f : Frame) (choices : List (Word w) → Finset Outcome) :
    ∑ es ∈ preparedHistories pre f pub mt choices, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ∑ es ∈ f.histories pub mt choices, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod :=
  sum_prepared_of (by decide) prep f choices

/-- Per-owned-row relation between the physical batch task and the sparse-command generator
input. The suffix carries the serialized sparse statement, whose body is already placed. -/
structure SparseRows (f : Frame) (m : Memory w) (tasks : ℕ → Task) (count d h n : ℕ)
    (cells : ℕ → CellInput) : Prop where
  /-- A live row points to the output of a task that contains its true boundary bits and
  its serialized sparse-command suffix. -/
  task : ∀ i < f.count, (m (f.address i)).val = f.team → ∃ j < count,
    (m (f.address i+1)).val = (tasks j).dest ∧
    (m (f.address i+2)).val = (CompactFrame.pack w (tasks j).payload).length ∧
    (tasks j).external = (cells i).external ∧
    (tasks j).suffix = serialized d ((cells i).directory.program (cells i).privateWires)
  /-- Every owned row fits the native square-root burst allowance. -/
  cap : ∀ i < f.count, (m (f.address i)).val = f.team → (m (f.address i+2)).val ≤ TeamScales.width n (1/2)
  /-- Every serialized body fits the fixed finite generator. -/
  depth : ∀ i < f.count, (m (f.address i)).val = f.team →
    ((cells i).directory.program (cells i).privateWires).FitsDepth d h
  /-- All native private executions fit the paper's clock. -/
  clock : ∀ i < f.count, (m (f.address i)).val = f.team → 2*(cells i).allowance w d ≤ n^25

/-- The combined native program computes the product of the sparse signed cell values.
The word arguments are produced by the real preparation run and remain live at each call. -/
theorem native_sparse_sum {table count d h n : ℕ} (s : Bank w) (m : Memory w) (tasks : ℕ → Task)
    (five : 5 < 2^w) (width : (s 2).val = w) (base : (s 32).val = table) (len : (s 33).val = count)
    (space : table+5*count ≤ 2^w) (alloc : Allocation w table count tasks)
    (init : ∀ j < count, (tasks j).Stored m table j ∧ (tasks j).Input m ∧ (tasks j).Fits w)
    (frame : ∀ j < count, (tasks j).Apart w (pub 0).val 16)
    (rows : ∀ j < count, (tasks j).Apart w (Frame.ofMemory pub m).base (3*(Frame.ofMemory pub m).count))
    (frameFit : (pub 0).val+15 < 2^w) (room : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (cells : ℕ → CellInput) (layout : SparseRows (Frame.ofMemory pub m) m tasks count d h n cells)
    (routines : TeamOpcode.Macros w 8) :
    let mt := written m tasks count
    let f := Frame.ofMemory pub m
    let mac := install (generate d h) n routines
    let cs := choices (generate d h) n
    ∃ pre t, Runs pub mac scan s m pre t mt ∧
      traceCost pre ≤ setup.slots+(∑ j ∈ Finset.range count, ((tasks j).cost+1))+1 ∧
      (∀ bits es, TeamRAM.execute (prepareDispatch.program.fetch pub mac) ⟨0,s⟩ m bits = some es ↔
        es ∈ preparedHistories pre f pub mt cs ∧ es.map TeamRAM.Event.choices = bits) ∧
      ∑ es ∈ preparedHistories pre f pub mt cs, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
        ((f.ownedRows m 0 f.count).map (fun i => (cells i).weight)).prod := by
  intro mt f mac cs
  obtain ⟨pre,t,prep,cost,_⟩ := scan_run (pub := pub) (macros := mac) s m tasks five width base len space
    (alloc.ready m init)
  obtain ⟨ff,fields⟩ := preserve_directory m pub frame rows
  have owner (i : ℕ) (hi : i < f.count) : mt (f.address i) = m (f.address i) :=
    fields i hi 0 (by decide)
  have hw : 0 < w := by cases w with | zero => contradiction | succ w => exact Nat.succ_pos _
  have words (i : ℕ) (hi : i < f.count) (own : (mt (f.address i)).val = f.team) :
      TeamRAM.previous mt (f.burst mt i) = CompactFrame.pack w (serialized d (cells i).stmt) := by
    obtain ⟨j,hj,ptr,size,ext,suff⟩ := layout.task i hi ((owner i hi) ▸ own)
    have h := alloc.row_result m pub frame rows hi hj ptr size
    rw [ff, Task.payload, ext, suff] at h
    simpa only [CellInput.stmt, serialized_withExternal] using h
  have span (i : ℕ) (hi : i < f.count) (own : (mt (f.address i)).val = f.team) :
      (mt (f.address i+1)).val+(mt (f.address i+2)).val ≤ 2^w := by
    obtain ⟨j,hj,ptr,size,_,_⟩ := layout.task i hi ((owner i hi) ▸ own)
    rw [show mt (f.address i+1) = m (f.address i+1) from fields i hi 1 (by decide),
      show mt (f.address i+2) = m (f.address i+2) from fields i hi 2 (by decide),ptr,size]
    exact (init j hj).2.2.dest
  refine ⟨pre,t,prep,cost,?_,?_⟩
  · intro bits es
    have finalRoom : (Frame.ofMemory pub mt).base+3*(Frame.ofMemory pub mt).count ≤ 2^w := ff ▸ room
    simpa only [ff] using (mem_prepared_iff prep (mem_choices (generate d h) n routines) frameFit finalRoom
      (es := es) (bits := bits))
  · have bound (i : ℕ) (hi : i < f.count) (own : (mt (f.address i)).val = f.team) :
        (mt (f.address i+2)).val ≤ TeamScales.width n (1/2) := by
      rw [show mt (f.address i+2) = m (f.address i+2) from fields i hi 2 (by decide)]
      exact layout.cap i hi ((owner i hi) ▸ own)
    rw [sum_prepared prep, sparse_directory_sum pub cells hw span bound words
      (fun i hi own => layout.depth i hi ((owner i hi) ▸ own))
      (fun i hi own => layout.clock i hi ((owner i hi) ▸ own))]
    have same : f.ownedRows mt 0 f.count = f.ownedRows m 0 f.count := by
      apply List.filter_congr
      intro i hi
      have lt : i < f.count := by simpa using hi
      rw [owner i lt]
    rw [same]

end RoutingISA.CompactBatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellFactorEmit

/-! # Native printing of private one-copy factor instructions

The typed constructor selects a concrete Boolean table, sign table, identifier table or unary
equality. Each emitted row is selected by its original index. The gadget count generator
retains its caller-supplied symbolic row and shifts the selector under the candidate loop.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

variable {α γ : Type} {ea : α → List Bool} {ec : γ → List Bool}

private noncomputable def ifBool {test : α → Bool} {yes no : α → Term}
    (ht : Procedure ea Procedure.boolCode test) (hy : Boolean ea yes) (hn : Boolean ea no) :
    Boolean ea (fun x => if test x then yes x else no x) := by
  let c := ht.comp (Procedure.first ea Nat.bits)
  exact (Procedure.conditional c hy hn).congrFun (fun x => by
    cases h : test x.1 <;> simp [h])

private noncomputable def rowsBool (d : γ) {off : α → NatExpr} {ws : α → List ℕ}
    {rs : α → List γ} {test : α → γ → Bool}
    (ho : Address ea off) (hw : Procedure ea Typed.naturals ws) (hr : Procedure ea (listCode ec) rs)
    (ht : Procedure (prodCode ea ec) Procedure.boolCode (fun z => test z.1 z.2)) :
    Boolean ea (fun x => rowTest (tableWires (off x) (ws x)) (test x) (rs x)) := by
  let a := addAddr (preAddr ho (Procedure.first ea Nat.bits)) (litAddr (Procedure.second ea Nat.bits))
  exact rowTestList 0 d hw hr a ht

private noncomputable def unaryPass {aux : α → ℕ} {f : α → Factor} {off copy : α → NatExpr}
    (ha : Procedure ea Nat.bits aux) (hf : Procedure ea Typed.factor f) (ho : Address ea off) (hc : Address ea copy) :
    Boolean ea (fun x =>
      (Term.wire (.add (off x) (.lit (FactorData.unaryFields (f x)).1))).equal
        (.wire (((FactorData.unaryFields (f x)).2.shift (aux x)).expr (copy x) (.lit 0)))) := by
  let u := FactorData.unaryP hf
  let n := (Procedure.first ..).comp u
  let p := FactorData.shiftPort ha ((Procedure.second ..).comp u)
  exact equalBool (wireBool (addAddr ho (litAddr n))) (wireBool (portAddr p hc (constAddr ea (.lit 0))))

/-- Print the presence/Boolean test of an actual table or shifted unary port. -/
noncomputable def factorPassBool {aux : α → ℕ} {f : α → Factor} {off copy : α → NatExpr}
    (ha : Procedure ea Nat.bits aux) (hf : Procedure ea Typed.factor f)
    (ho : Address ea off) (hc : Address ea copy) :
    Boolean ea (fun x => factorPass (off x) (copy x) ((f x).shift (aux x))) := by
  let ws := FactorData.wiresP hf
  let bs := FactorData.boolRowsP hf
  let ids := FactorData.idsP hf
  let truth := rowsBool (test := fun _ => (id : Bool → Bool)) false ho ws bs (Procedure.second ..)
  let signed := rowsBool (test := fun _ _ => true) false ho ws bs (Procedure.constant _ _ true)
  let gadget := rowsBool (test := fun _ _ => true) 0 ho ws ids (Procedure.constant _ _ true)
  let p := ifBool (FactorData.tagP true false false false hf) truth
    (ifBool (FactorData.tagP false true false false hf) signed
      (ifBool (FactorData.tagP false false true false hf) gadget (unaryPass ha hf ho hc)))
  exact p.congrFun (fun x => by cases h : f x.1 <;>
    simp only [h,FactorData.tag,FactorData.wires,FactorData.boolRows,FactorData.ids,FactorData.unaryFields,
      Factor.shift,factorPass,ite_true,ite_false,Bool.false_eq_true])

/-- Print the sign-toggle expression of the actual selected factor constructor. -/
noncomputable def factorSignBool {aux : α → ℕ} {f : α → Factor} {off : α → NatExpr}
    (hf : Procedure ea Typed.factor f) (ho : Address ea off) :
    Boolean ea (fun x => factorSign (off x) ((f x).shift (aux x))) := by
  let t := rowsBool (test := fun _ => (id : Bool → Bool)) false ho (FactorData.wiresP hf) (FactorData.boolRowsP hf)
    (Procedure.second ..)
  let p := ifBool (FactorData.tagP false true false false hf) t (constBool ea (.lit false))
  exact p.congrFun (fun x => by cases h : f x.1 <;> simp [h,FactorData.tag,FactorData.wires,
    FactorData.boolRows,Factor.shift,factorSign])

/-- Print the full signed table-factor instruction in its relocated private assignment bank. -/
noncomputable def factorBodyStmt {aux : α → ℕ} {f : α → Factor} {idx off copy : α → NatExpr}
    (ha : Procedure ea Nat.bits aux) (hf : Procedure ea Typed.factor f)
    (ho : Address ea off) (hc : Address ea copy) :
    Statement ea (fun x => factorBody (aux x) (f x) (idx x) (off x) (copy x)) := by
  let physical := addAddr (litAddr ha) ho
  exact seqStmt (guardBool (factorPassBool ha hf physical hc)) (signBool (factorSignBool (aux := aux) hf physical))

/-- Physically emit the range guard including comparison of each selected ID against the report length. -/
noncomputable def rangeBodyStmt {limit : α → ℕ} {f : α → Factor} {off : α → NatExpr}
    (hl : Procedure ea Nat.bits limit) (hf : Procedure ea Typed.factor f) (ho : Address ea off) :
    Statement ea (fun x => (rangeTerm (limit x) (off x) (f x)).guard) := by
  let test := Procedure.binaryLe.comp ((hl.comp (Procedure.first ea Nat.bits)).pair (Procedure.second ea Nat.bits))
  let t := rowsBool (test := fun x v => decide (limit x ≤ v)) 0 ho (FactorData.wiresP hf) (FactorData.idsP hf) test
  let p := ifBool (FactorData.tagP false false true false hf) (notBool t) (constBool ea (.lit true))
  apply guardBool
  exact p.congrFun (fun x => by cases h : f x.1 <;> simp [h,FactorData.tag,FactorData.wires,FactorData.ids,rangeTerm])

/-- Print the gadget selection bit using the original row IDs and an independently computed query ID. -/
noncomputable def factorSelectBool {id aux : α → ℕ} {f : α → Factor} {off : α → NatExpr}
    (hi : Procedure ea Nat.bits id) (hf : Procedure ea Typed.factor f) (ho : Address ea off) :
    Boolean ea (fun x => factorSelect (off x) (id x) ((f x).shift (aux x))) := by
  let test := Procedure.binaryEq.comp ((Procedure.second ea Nat.bits).pair (hi.comp (Procedure.first ea Nat.bits)))
  let t := rowsBool (test := fun x v => decide (v = id x)) 0 ho (FactorData.wiresP hf) (FactorData.idsP hf) test
  let p := ifBool (FactorData.tagP false false true false hf) t (constBool ea (.lit false))
  exact p.congrFun (fun x => by cases h : f x.1 <;> simp [h,FactorData.tag,FactorData.wires,FactorData.ids,Factor.shift,factorSelect])

private theorem weaken_rows {β : Type} (off : NatExpr) (ws : List ℕ) (test : β → Bool) (rs : List β) :
    (rowTest (tableWires off ws) test rs).weaken = rowTest (tableWires off.weaken ws) test rs := by
  unfold rowTest
  generalize rs.zipIdx = zs
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    have hw : (tableWires off ws).map NatExpr.weaken = tableWires off.weaken ws := by
      simp [tableWires,List.map_map,Function.comp_def,NatExpr.weaken]
    simp only [Term.any] at ih ⊢
    cases ht : test z.1 <;> simp [ht,Term.weaken,ih,weaken_wordIs,hw]

private theorem weaken_select (off : NatExpr) (id : ℕ) (f : Factor) :
    (factorSelect off id f).weaken = factorSelect off.weaken id f := by
  cases f with
  | gadget w r => exact weaken_rows off w (fun x => decide (x = id)) r
  | _ => rfl

/-- Emit the actual prefix transition for a repeated table occurrence. The row index and the
physical offset are supplied under the fresh candidate counter. -/
noncomputable def gadgetStepStmt {cap aux id : α → ℕ} {f : α → Factor} {idx off copy : α → NatExpr}
    (hc : Procedure ea Nat.bits cap) (ha : Procedure ea Nat.bits aux) (hi : Procedure ea Nat.bits id)
    (hf : Procedure ea Typed.factor f) (hj : Address ea (fun x => (idx x).weaken))
    (ho : Address ea (fun x => (off x).weaken)) :
    Statement ea (fun x => Gadget.stepBody (cap x) (aux x) (id x) (f x) (idx x) (off x) (copy x)) := by
  let a := addAddr (litAddr ha) ho
  let sel := factorSelectBool (aux := aux) hi hf a
  apply prefixStep (Procedure.constant _ _ 0) hc hj
  exact sel.congrFun (fun x => by dsimp only; rw [weaken_select]; rfl)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end
