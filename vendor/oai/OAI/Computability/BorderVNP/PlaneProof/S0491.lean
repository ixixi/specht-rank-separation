module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0486
public import OAI.Computability.BorderVNP.PlaneProof.S0181
public import OAI.Computability.BorderVNP.PlaneProof.S0339
public import OAI.Computability.BorderVNP.PlaneProof.S0444
public import OAI.Computability.BorderVNP.PlaneProof.S0438
public import OAI.Computability.BorderVNP.PlaneProof.S0457
public import OAI.Computability.BorderVNP.PlaneProof.S0427
public import OAI.Computability.BorderVNP.PlaneProof.S0479
public import OAI.Computability.BorderVNP.PlaneProof.S0472
public import OAI.Computability.BorderVNP.PlaneProof.S0457B
public import OAI.Computability.BorderVNP.PlaneProof.S0415
public import OAI.Computability.BorderVNP.PlaneProof.S0406
public import OAI.Computability.BorderVNP.PlaneProof.S0486B
public import OAI.Computability.BorderVNP.PlaneProof.S0324
public import OAI.Computability.BorderVNP.PlaneProof.S0201

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalFixedSignedSites

/-! # The single signed site table for a fixed shortening and prime-field cube -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM Branch Crossing TeamScales TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine TeamSite Filter _root_.OAI.Computability.BorderVNP.Cube
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

variable {D m : ℕ} {F K : Type*} [Field F] [Field K] (G : PaidIdentity F D m) (cube : FixedCube K)

local notation "entries" => TableEntry cube.pred cube.b cube.h cube.copies cube.width

/-- Number each scalar position in the shared reader's own coordinate order. -/
noncomputable def FixedCube.scalarNumber : G.Entry ⊕ entries ↪ ℕ :=
  (Fintype.equivFin (G.Entry ⊕ entries)).toEmbedding.trans Fin.valEmbedding

/-- Literal table of cube scalar IDs used by the native packet and tally operations. -/
noncomputable def FixedCube.cubeID (v : entries) : ℕ := cube.scalarNumber G (Sum.inr v)

/-- Original shortening and cube entries always address separate scalar words,
including when their field values are equal or vanish. -/
theorem FixedCube.paid_ne_cube (i : G.Entry) (v : entries) :
    cube.scalarNumber G (.inl i) ≠ cube.cubeID G v := by
  intro h
  have eq := (cube.scalarNumber G).injective h
  cases eq

/-- The universal machine's actual finite program. Its only private routine
restores the occupied external spans, translates the original directory and
executes its checks. Its physical timer covers every malformed input too.
This table is fixed before the length, possible border circuit, or field chart. -/
noncomputable def FixedCube.signedSiteProgram : UniversalMachine.Program :=
  TimedProcessor.machine (signedProgram (cube.cubeID G)).program
    (siteLibrary SparseExterior.driver) (fun _ => some false)

/-- Joint startup, address and exterior-rejection checks on a single length
for the actual sparse signed site program. -/
def SignedSitesAt [NeZero D]
    {S : PackedHistoryCircuit.Normalized.SiteSchedule G} {extra E d Q A B j : ℕ}
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule s (E+1) d Q A B j)
    (φ : K →+* F) (q : ℕ) (f : ℕ → ℕ) (c k n : ℕ) : Prop :=
    let eval := signedBody (cube.cubeID G)
    let lib := siteLibrary SparseExterior.driver
    let mark : Fin 8 → Option Bool := fun _ => some false
    let physical := cube.signedSiteProgram G
    let ξ := (s.τ:ℝ)/5
    let r := stretch b.ρ n
    let H := b.physical
    let W := H.word n
    let R := H.teamsPred n
    let T := f (adviceScale b.σ b.ρ n)
    let e := Wires.sortExponent (block ξ n)
    ∃ geo : Scale physical ((withStartup eval).slots+1) 64 32 s.α ξ r n R W e,
    ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
      {common : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
      [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
      (reader : ChosenReader chart (R+1) r (H.multBits n) (H.tally n) W (T+6)),
      reader.charge ≤ c*(T+1)^k → ∀ (L : Routing.WireLayout (R+1) r (H.link n)), 0 < L.header →
      let free := freeWidth physical s.α 32 64 r W n
      let arena := programArena physical R r W n free (link ξ (R+1) n) L.header reader.packetBitCount
      ∀ (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word W),
        let pack := fun u => reader.packetAt (ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u))
        AllocatedPacketModes eval lib mark geo L.header reader.packetBitCount pack ∧
        AllocatedPacketReady eval lib mark geo L.header reader.packetBitCount pack ∧
        AllocatedPacketRejects eval lib mark geo L.header reader.packetBitCount pack

set_option maxRecDepth 4500 in
/-- All sufficiently large lengths simultaneously support the genuine fixed
signed program, sparse private library and both checked startup modes.
The uniform cutoff precedes the common advice field and every later reader. -/
theorem JointSchedule.eventually_fixed_signed_sites [NeZero D]
    {S : PackedHistoryCircuit.Normalized.SiteSchedule G} {extra E d Q A B j : ℕ}
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule s (E+1) d Q A B j)
    (φ : K →+* F) (q : ℕ) (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ) :
    ∀ᶠ t : ℕ in atTop, SignedSitesAt G cube b φ q f c k (t+1) := by
  exact b.eventually_chosen_packet_checks (G := G) (aux := φ ∘ cube.table) (q := q) f hf c k
    (signedBody (cube.cubeID G)) (signedBody_withoutAccept _) (siteLibrary SparseExterior.driver)
    (fun _ => some false) (fun _ => (by decide : (none : Option Bool) ≠ some false))

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNativeSeedInterface

/-! # The measured chronological history of one physical seed plan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.Inherited.FrozenTape
open Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire
open TeamScales Filter EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
local notation "axes" => Fintype.card (Cube D)

/-- The numeric native budget on the physical finite grid. The same chosen
plan and its same stages work for every actual public wiring, coordinate
order and bottom circuit. -/
def SeedPlan.TapeWithin {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m) : Prop :=
  let w := 60*logWidth r n
  let V := CoverScale.sites (Cube D) (d+1)
  let hdr := grouped V (copies*GridHosts.inputBlockWidth r n axes d)
  let port := (finCongr (seedPortCount (D:=D) d)).toEmbedding
  ∀ {teams time pins link inner : ℕ} {Edge : Type} (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2)))
    (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] (f : Frame σ (Boundary.Pins S (d+1) (boundary S (d+1)) w 0)), f.size ≤ 2 →
    let fmt := Boundary.seedFormat G order position copies
    let source := Boundary.seedTapeFrame S plan G order position f
    ((Q*(compile (plan.compiled.tapeSteps fmt hdr port wr hm) T le_rfl (repeatLeaf (fan S) source T)).size+
      Fintype.card (Slot (fan S) (Machine.Guess S (d+1) (fun _ _ => w)) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNativeBudget

/-! # Total gate and guess budget for the native chronological record tree -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape ProgramSchemas Diagonal TeamScales Filter EnrichedOuter
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The augmented machine's gates include every compiled frozen-row writer
and its measured state fields. The remaining inputs to this estimate are
the initial physical row count, the original selected geometric gate receipts
and the size of the actual bottom circuit. -/
theorem eventually_native_budget (hm : 0 < m) {u x : ℕ} (scales : EpochScales S u x)
    (A a B b J j C₀ Cf fExp Q : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let T := epochs scales.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      let w := 60*logWidth r n
      let V := CoverScale.sites (Cube D) start
      ∀ (deep : S.floor+1+S.drop*T ≤ start) {P : Type} [Fintype P] {bits : P → ℕ}
        {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap w),
        Machine.LocalSizes (r:=r) (n:=n) A a B b J j R.machine →
      ∀ (base : Format), Fintype.card base.Rows ≤ C₀*physicalRows (bottom (D:=D) start) →
      ∀ (header : WorkWords.Ports V) (leaf : P ↪ Fin V) (wr : WidthRanges S start T w)
        {σ : Type} [Fintype σ] (f : Frame σ (outerPins S start w base 0)),
        f.size+1 ≤ rowWork Cf V (logWidth r n) fExp (bottom (D:=D) start) →
        ((Q*(compile (R.tapeSteps base header leaf wr hm) T le_rfl (repeatLeaf (fan S) f T)).size+
          Fintype.card (Slot (fan S) (Machine.Guess S start (fun _ _ => w)) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ) := by
  obtain ⟨Cn,p,writer⟩ := eventually_frozen_node_work S hm scales C₀
  obtain ⟨Cp,prepare⟩ := eventually_tape_pre S scales C₀
  let C := Cf+Cp+(Cn+186+widthNodeFactor S+(2*S.fanIn+4))
  let h := max fExp (max 4 (max 3 p))
  obtain ⟨ω,hω,complete⟩ := eventually_tape_budget S A a B b J j 2 C h Q scales
  refine ⟨ω,hω,?_⟩
  filter_upwards [writer,prepare,complete,eventually_ranges S scales (fun _ => 0) (fun _ => 0),
    eventually_ge_atTop 1] with n localNode localPre work ranges hn
  intro r hr bound T start w V deep P fp bits budget cap R sizes base rows header leaf wr σ fs f bottomSize
  have hL : 1≤logWidth r n := by
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith only [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  apply work r hr bound P bits deep budget cap R sizes base f
    (fun t ht => R.tapePre base t ht (prepHeader t header) (wr.initial t ht))
    (fun t ht => R.stageSteps base header leaf wr hm t ht)
  constructor
  · exact bottomSize.trans (rowWork_mono _ hL (by dsimp only [C]; omega) (le_max_left ..))
  · intro t ht
    have pre := localPre r hr base rows deep R t ht (prepHeader t header) (wr.initial t ht)
    exact pre.trans (Nat.add_le_add (Nat.le_mul_of_pos_left _ (by decide : 0<2))
      (rowWork_mono _ hL (by dsimp only [C]; omega) ((le_max_left ..).trans (le_max_right ..))))
  · intro t ht i hi
    let k : Fin S.rounds := ⟨i,hi⟩
    have stages := localNode r hr (Fintype.card base.Rows) rows t ht k
    have native := R.tapeNative_rowWork base hm wr header leaf ht k stages ((ranges r hr).2 t ht k) hL ((ranges r hr).1 t k)
    change (R.stageSteps base header leaf wr hm t ht k.val k.isLt).size + _ ≤ _
    rw [R.stageSteps_size]
    exact native.trans (Nat.add_le_add_left (rowWork_mono _ hL (by dsimp only [C]; omega)
      ((le_max_right ..).trans (le_max_right ..))) _)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalSignedIndexRange

/-! # Hardware index limits of the two retained signed packet tapes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Filter TeamScales Diagonal Packing Packing.Inherited.FrozenTape CellPacketGeometry CellPacketGeometry.History
open CellPacketGeometry.LiveWords Shortening.PublicCapacity TerminalCells CellSparse.Packet
open scoped Classical

/-- The row and factor counts of the terminal directory are independent of its
final binding-word width. Early geometry words can stay short when the signed
report and final bindings use the full hardware word. -/
theorem signedSource_width_irrel {R B Orig E : Type} [Fintype E]
    {s C m n : ℕ} (S : Schema R B) (boxes : Fin s → List (Source.Box Orig))
    (rep : Fin (C+1) → List (List E)) (u v : ℕ) :
    sourceVolume S (Inherited.FinalTies.tieSchema m n u) boxes rep =
    sourceVolume S (Inherited.FinalTies.tieSchema m n v) boxes rep := rfl

/-- A fixed number of times any polynomial in the logarithmic report width
and the signed rectangle fits an actual native word. The threshold is uniform
in the batch count, including one. -/
theorem eventually_signed_packet_room (A degree E : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → ∀ rows vol : ℕ, rows ≤ r*n →
      vol ≤ A*rows*(logWidth r n)^degree →
      256*vol+2*rows+1 < 2^((logWidth r n)^(E+2)) := by
  filter_upwards [eventually_polynomial_words (256*A+3) (degree+1) E] with n all
  intro r hr rows vol rowCap cap
  let z := r*n+1
  have logFit : logWidth r n ≤ z := by
    rw [public_logWidth]
    apply Nat.clog_le_of_le_pow
    change 2*n*r ≤ 2^(r*n+1)
    rw [pow_succ]
    have h := Nat.mul_le_mul_right 2 (Nat.lt_two_pow_self (n := r*n)).le
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h
  have room : rows ≤ z := rowCap.trans (Nat.le_succ _)
  have zpos : 1 ≤ z := Nat.succ_pos _
  have grow : z ≤ z^(degree+1) := (Nat.le_mul_of_pos_left _ (Nat.pow_pos zpos)).trans_eq (pow_succ ..).symm
  have volBound : vol ≤ A*z^(degree+1) := cap.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ room)
    (Nat.pow_le_pow_left logFit degree)).trans_eq (by rw [pow_succ]; ring))
  apply lt_of_le_of_lt _ (all r hr)
  change 256*vol+2*rows+1 ≤ (256*A+3)*z^(degree+1)
  have scaled := Nat.mul_le_mul_left 256 volBound
  have remaining := room.trans grow
  have pos := zpos.trans grow
  simp only [Nat.add_mul,Nat.mul_assoc] at scaled ⊢
  omega

/-- The common sparse volume gives all five ordered packet sort depths and
the strict site and row bounds used by the signed index encoders. -/
theorem signedPacket_depths {Row B U V E Orig : Type} [Fintype E] {s C cap W : ℕ}
    (S : Schema Row B) (T : Schema U V) (boxes : Fin s → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length ≤ cap) (th : ∀ r, (T.tags r).length ≤ cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
    (room : 256*sourceVolume S T boxes rep < 2^W) :
    let tpl := template S T boxes sh th priv rep
    let l := (roster s S T).length
    s < 2^W ∧ C < 2^W ∧ l < 2^W ∧
    tpl.publicDepth ≤ W ∧ tpl.chunkDepth ≤ W ∧ tpl.recordDepth ≤ W ∧
    Nat.clog 2 (l+(C+1)) ≤ W ∧ Nat.clog 2 ((s+1)+l) ≤ W := by
  intro tpl l
  let volume := sourceVolume S T boxes rep
  have pay : 4*tpl.publicVolume ≤ 2^W := (Nat.mul_le_mul_left 4
    (publicVolume_le_source S T boxes sh th priv rep)).trans (by
      change 4*(64*volume) ≤ 2^W
      change 256*volume < 2^W at room
      omega)
  obtain ⟨pub,chunk,recDepth,clog⟩ := packet_depths tpl pay
  have rows : (s+1)+l ≤ 3*volume ∧ C ≤ volume := by
    dsimp only [l,volume,sourceVolume,roster]
    simp only [List.length_append,List.length_map,List.length_cons,List.length_nil,List.length_finRange]
    omega
  change 256*volume < 2^W at room
  exact ⟨by omega,by omega,by omega,pub,chunk,recDepth,clog,Nat.clog_le_of_le_pow (by omega)⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReservedGeometryClock

/-! # The reserved sparse geometry at the chosen joint batch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork GeometryAdviceRate
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
variable {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}


/-- Combine the charged augmented history, the reserved profile and the terminal
routing-row polynomial on the same actual branch. A public projection charged
to the history can occur in the emitter through the fixed multiplier Q. -/
theorem JointSchedule.eventually_reserved_geometry_charge
    (b : JointSchedule.{u} s (E+1) dlog Q A B j) (degree U : ℕ) (power : degree+(E+2) ≤ dlog) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let w := b.physical.word n
      let R := b.physical.teamsPred n+1
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let t := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start t)
      let J := (epochCopies S)^t*V
      let rows := routingRows (boundary S start t) cells J (R*V)
      let reserve := SeedPlan.profileReserve r n
      ∀ {X Y P : Type*} [Fintype X] [Fintype Y] [Fintype P] {active o field mult : ℕ}
        (history : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ reserve)
        (emit : Frame ((X ⊕ Fin reserve) ⊕ P) (Fin o × Fin field)) (x : X → Bool),
        1 ≤ field → ((mult*history.size+active:ℕ):ℝ) ≤ r*(n:ℝ)^(92/100:ℝ) →
        history.size+emit.size+o*field ≤ mult*history.size+U*rows*(logWidth r n)^degree →
        let table := geometryTable history order fit emit x
        let ceiling := geometryGateCeiling U degree r n
        let bits := packetWords ceiling reserve o field*w
        table.size ≤ ceiling ∧ (table.reserve ceiling).size=ceiling ∧
        (GeometryAdviceRate.ticks ceiling reserve o field w+bits+reserve+deliveryScanTicks J R V:ℕ) <
          (r:ℝ)*(n:ℝ)^(93/100:ℝ) ∧
          GeometryAdviceRate.ticks ceiling reserve o field w+bits ≤ r*TeamScales.width n (95/100:ℝ) := by
  filter_upwards [b.eventually_numeric_geometry_charge degree power (2*(U+8)) (by positivity),
    eventually_compiled_dimensions S s,eventually_ge_atTop 1] with n clock dimensions hn
  intro r w R start V t cells J rows reserve X Y P _ _ _ active o field mult hist ord fit emit x fieldPos paid cost table ceiling bits
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr := stretch_one b.ρ n
  have rr := (dimensions r hr).2.1
  have count := (b.sizes hn).1
  change R = TeamScales.teams s.α s.τ (S.fanIn^S.rounds) n at count
  rw [← count] at rr
  have rowFit : (rows:ℝ) ≤ r*(n:ℝ)^(92/100:ℝ) := rr.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le one (by norm_num)) (Nat.cast_nonneg r))
  obtain ⟨rawSize,reservedSize,size⟩ := geometry_reserve_components hn hr hist ord fit emit x paid rowFit cost
  exact ⟨rawSize,reservedSize,clock fieldPos (Nat.le_refl ceiling) size⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentBucketArena

/-! # Stable fragment bucket bounds and native control readback

The bucketer reads the populated count produced by the three native scans.
Its other operands refer to disjoint length-only reservations, which are
published by the same control vector as the fragment emitter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentArena

open Diagonal.ExternalSew.Fragments FragmentRows Packing.BottomReports.Writer

/-- The physical bucket view after the emitter sets the occupied count. -/
def Layout.bucket (l : Layout) (occupied : ℕ) : FragmentBucket.Layout :=
  ⟨l.quads,occupied,l.cells,l.pairs,l.triples,l.cursors⟩

/-- The allocated capacity separates all four regions for every possible
occupied count, including the empty stream. -/
theorem Layout.bucket_fits (l : Layout) {w n : ℕ} (bound : n≤2*l.cables+l.deliveries)
    (word : l.limit<2^w) : (l.bucket n).Fits w := by
  have cap : n < l.capacity := by unfold capacity; omega
  have term := l.footprint
  have literal : 4<2^w := by
    have : 1≤l.capacity := by unfold capacity; omega
    omega
  have after : l.cursors+l.cells ≤ l.limit := by dsimp only [limit,counts,external]; omega
  have qt : l.quads+4*n ≤ l.pairs := by dsimp only [pairs]; omega
  have pt : l.pairs+2*l.cells ≤ l.triples := by rfl
  have tc : l.triples+3*n ≤ l.cursors := by dsimp only [cursors]; omega
  refine ⟨literal,?_,?_,?_,?_,?_,after.trans word.le,Or.inl qt,Or.inl ?_,Or.inl ?_,
    Or.inl pt,Or.inl ?_,Or.inl tc⟩ <;> dsimp only [bucket] <;> omega

/-- Words below the quads survive the emitter except for its single
publication at control word 29. -/
theorem image_below (f : FragmentRows.Layout) (m : ℕ → ℕ) (z : ℕ)
    (lo : z<f.quads) (ne : z≠f.control+29) : f.image m z=m z := by
  rw [FragmentRows.Layout.image,Function.update_of_ne ne,write_outside _ _ _ _ (Or.inl lo)]

/-- The native post-emitter bucket takes its count from the true compact
stream and its addresses from the preserved fixed allocation controls. -/
theorem bucket_after_emitter (a : SignedTaskArena.Layout) (m : ℕ → ℕ) {head ctl w u v k : ℕ}
    (ptr : m (head+92)=ctl) (words : ∀ i : Fin 37, m (ctl+i.val) = a.controls i.val)
    (low : head+112≤ctl) (below : ctl+37 ≤ a.fragments.quads)
    (cables : (FragmentRows.Layout.fromFrame head m).host.count = a.cube.cables)
    (raw : m (head+9) ≤ a.cube.maxRows) (high : a.endAddress w u v k < 2^w) :
    let f := FragmentRows.Layout.fromFrame head m
    let b := a.fragments.bucket (f.stream m).length
    b.Fits w ∧ b.Header head ctl (f.image m) ∧ head+92<2^w ∧ ctl+33<2^w := by
  intro f b
  have control : f.control=ctl := ptr
  have quad : f.quads=a.fragments.quads := by
    change m (m (head+92)+28)=_
    rw [ptr]
    exact (words (28 : Fin 37)).trans rfl
  have room := (fragment_limit_le a w u v k).trans_lt high
  have total : (f.stream m).length ≤ 2*f.host.count+f.count := by
    simpa only [FragmentRows.Layout.stream,List.length_map,List.length_range] using
      stream_length f.host m (fun c => m (f.supplied+c)) ((List.range f.count).map (f.row m))
  have cableCount : f.host.count = a.cube.cables := cables
  have cnt : f.count≤a.cube.maxRows := raw
  have real : b.Fits w := a.fragments.bucket_fits (by change _ ≤ 2*a.cube.cables+a.cube.maxRows; omega) room
  have keep (i : Fin 37) (h : i.val≠29) : f.image m (ctl+i.val) = a.controls i.val := by
    rw [image_below,words]
    · have hi := i.isLt; omega
    · omega
  have point : f.image m (head+92) = ctl := by rw [image_below,ptr] <;> omega
  have num : f.image m (ctl+29)=(f.stream m).length := control ▸ f.image_count m
  have ord := FragmentRows.arena_order a
  refine ⟨real,⟨point,(keep 28 (by decide)).trans rfl,num,(keep 30 (by decide)).trans rfl,
    (keep 31 (by decide)).trans rfl,(keep 32 (by decide)).trans rfl,(keep 33 (by decide)).trans rfl⟩,?_,?_⟩ <;> omega

end RoutingISA.FragmentArena

end BorderVNP
end Computability
end OAI

end
