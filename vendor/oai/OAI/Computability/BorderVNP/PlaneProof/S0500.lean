module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0486
public import OAI.Computability.BorderVNP.PlaneProof.S0491
public import OAI.Computability.BorderVNP.PlaneProof.S0433
public import OAI.Computability.BorderVNP.PlaneProof.S0420B
public import OAI.Computability.BorderVNP.PlaneProof.S0350
public import OAI.Computability.BorderVNP.PlaneProof.S0495
public import OAI.Computability.BorderVNP.PlaneProof.S0427
public import OAI.Computability.BorderVNP.PlaneProof.S0465B
public import OAI.Computability.BorderVNP.PlaneProof.S0451B
public import OAI.Computability.BorderVNP.PlaneProof.S0398
public import OAI.Computability.BorderVNP.PlaneProof.S0438
public import OAI.Computability.BorderVNP.PlaneProof.S0479B
public import OAI.Computability.BorderVNP.PlaneProof.S0427B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedSeedSchedule

/-! # A common calibration for the signed grid, sparse private calls and live field reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch Packing TeamScales RoutingISA PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] (G : PaidIdentity F D m)

/-- The complete initial payload on this same physical grid fits the
half-power budget used to bound all scalar multiplicities in the reader. -/
theorem JointSchedule.eventually_signed_seed_mass {S : SiteSchedule G} {a extra E deg Q A B j : ℕ}
    {scales : EpochScales S a extra} (b : JointSchedule scales E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      1+initialMass (D:=D) n r (CoverScale.initialDepth (Cube D) r n-1) (width n scales.α) header ≤
        width n (1/2:ℝ) := by
  filter_upwards [b.eventually_programSeedStorage header,eventually_ge_atTop 1] with n paid hn
  let r := stretch b.ρ n
  let d := CoverScale.initialDepth (Cube D) r n-1
  let mass := initialMass (D:=D) n r d (width n scales.α) header
  let T := epochs scales.τ n
  have pos : 0 < S.publicProgramFactor^T := Nat.pow_pos (by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor
    positivity)
  have old : mass ≤ S.publicProgramFactor^T*mass := Nat.le_mul_of_pos_left _ pos
  have fit : 7*(S.publicProgramFactor^T*mass) ≤ width n (1/5:ℝ) := paid.2.1
  have nonzero : 0 < mass := by
    have base (a b c : ℕ) : 0 < a+12+b+c := by omega
    exact base _ _ _
  have widen : width n (1/5:ℝ) ≤ width n (1/2:ℝ) :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))
  change 1+mass ≤ width n (1/2:ℝ)
  omega

/-- The actual grouped verifier before its private literals, coefficients and
raw input pins are filled. The start depth and copy count are chosen by the same
scales as the native processor. -/
def SignedSeedAt {S : SiteSchedule G} {a extra : ℕ} (scales : EpochScales S a extra)
    (hm : 0 < m) (header Q A a₀ B b₀ J j n r : ℕ) : Prop :=
  let d := CoverScale.initialDepth (Cube D) r n-1
  let T := epochs scales.τ n
  let copies := width n scales.α
  let w := 60*logWidth r n
  let mass := initialMass (D := D) n r d copies header
  ∃ plan : SeedPlan S n r d T copies header Q, ∃ wr : WidthRanges S (d+1) T w,
    EnrichedOuter.Machine.LocalSizes (r := r) (n := n) A a₀ B b₀ J j plan.compiled.machine ∧
    plan.TapeWithin S wr hm ∧ 2*(S.publicProgramFactor^T*mass) < 2^w ∧ Compiled.HookRoom S T w mass ∧
    1+mass ≤ width n (1/2:ℝ)

/-- Select the shortening, actual sparse interpreter and two stretch exponents
once. At every subsequent reader charge, one length threshold supplies the wired
seed, measured public compiler, sparse private clock, all numerical tally fields,
and the checked signed startup for every chart in the stated characteristic. -/
theorem exists_signed_seed_schedule (φ : K →+* F) (q : ℕ) (hm : 0 < m) (minimum : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule G, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{1} z) ∧
    ∀ extra : ℕ, ∃ scales : EpochScales S (cube.pred+1) extra, ∃ C p : ℕ,
    ∀ header E d Q A T B j H R k phaseDegree routeK fixed finishCost readerCost : ℕ, ∃ A₀ a₀ B₀ b₀ J₀ j₀ : ℕ, ∀ limit : ℝ, 0 < limit →
    ∃ b : JointSchedule.{0} scales (E+1) (max d p) Q A B j, b.ω ≤ limit ∧
      ∀ (cut : ℕ) (f : ℕ → ℕ), PolynomiallyBounded f → ∀ c t : ℕ, ∀ᶠ n : ℕ in atTop,
        let r := stretch b.ρ n
        let time := scales.signedWindows phaseDegree routeK fixed finishCost readerCost n r
        LengthBudget b cut n ∧ selectedReceiptAt.{0,1} S scales C p n r ∧
        SignedSeedAt G scales hm header Q A₀ a₀ B₀ b₀ J₀ j₀ n r ∧ PrivateCellBudgetAt A T B j H R k n r ∧
        SparseExterior.PrivateCallsAt A T B j H R k n r ∧
        ReaderTallyInputsAt cube b n ∧ SignedSitesAt G cube b φ q f c t n ∧
        time.core+time.before+time.argumentsCalls+time.finish+time.reader ≤ ticks ((scales.τ:ℝ)/5) r n := by
  obtain ⟨cube,width,S,physical,choose⟩ := exists_selected_physical_schedule K G hm minimum
  refine ⟨cube,width,S,physical,?_⟩
  intro extra
  obtain ⟨scales,C,p,batches⟩ := choose extra
  refine ⟨scales,C,p,?_⟩
  intro header E d Q A T B j H R k phaseDegree routeK fixed finishCost readerCost
  obtain ⟨A₀,a₀,B₀,b₀,J₀,j₀,v,hv,seeds⟩ := eventually_native_seed S hm scales physical header Q
  refine ⟨A₀,a₀,B₀,b₀,J₀,j₀,?_⟩
  intro limit pos
  obtain ⟨z,hz,hooks⟩ := eventually_calibrated_hook_word_room S scales (Nat.succ_pos _) header
  obtain ⟨y,hy,phases⟩ := scales.signed_clock_range phaseDegree routeK fixed finishCost readerCost (Nat.succ_pos _)
  obtain ⟨u,hu,calls⟩ := SparseExterior.eventually_private_cell A T B j H R k
  have hp : AdmissibleRange u (SparseExterior.PrivateCallsAt A T B j H R k) := by
    filter_upwards [calls] with n all
    intro r hr small M E w p U
    exact all r M E w p U hr small
  obtain ⟨b,cap,_,_,lengths⟩ := batches E d Q A T B j H R k (min limit (min u (min v (min z y))))
    (lt_min pos (lt_min hu (lt_min hv (lt_min hz hy))))
  have bounds : b.ω ≤ limit ∧ b.ω ≤ u ∧ b.ω ≤ v ∧ b.ω ≤ z ∧ b.ω ≤ y := by
    simpa only [le_min_iff] using cap
  obtain ⟨lim,process,seed,hookFit,phaseFit⟩ := bounds
  refine ⟨b,lim,?_⟩
  intro cut f hf c t
  have call := (hp.shrink process).stretched b.rho_omega.le
  have windows := (phases.shrink phaseFit).stretched b.rho_omega.le
  obtain ⟨N,native⟩ := eventually_atTop.1 (b.eventually_fixed_signed_sites G cube φ q f hf c t)
  filter_upwards [lengths cut,seeds,hooks,b.eventually_inheritedWidthInputs header,b.eventually_signed_seed_mass G header,call,
    b.eventually_reader_tally_inputs cube,windows,eventually_ge_atTop (N+1)] with n measured init hook widths mass driver digits times hn
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let r := stretch b.ρ (l+1)
  have grow (a : ℝ) (ha : b.ω ≤ a) : (r : ℝ) ≤ 2^(((l+1 : ℕ):ℝ)^a) := by
    apply (Nat.floor_le (by positivity : 0 ≤ (2 : ℝ)^(((l+1 : ℕ):ℝ)^b.ρ))).trans
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos l) (b.rho_omega.le.trans ha))
  obtain ⟨plan,wr,localSize,tape⟩ := init r (stretch_one ..) (grow v seed)
  let depth := CoverScale.initialDepth (Cube D) r (l+1)-1
  have hd : depth+1 = CoverScale.initialDepth (Fin (Fintype.card (Cube D))) r (l+1) := by
    simp [depth,CoverScale.initialDepth,CoverScale.factor,CoverScale.sites]
  have address := hook r (stretch_one ..) (grow z hookFit) depth hd
  exact ⟨measured.1,measured.2.1,⟨plan,wr,localSize,tape,widths.2,(fun t ht i => (address t ht i).1),mass⟩,
    measured.2.2,driver,digits,native l (by omega),times⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenPacketInputs

/-! # Inputs of the signed packet at its selected physical degree and team count -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Cover.AddressCircuit Epoch Packing DeckGrid PackedHistoryCircuit
open Packing.Inherited FrozenTape CellPacketGeometry CellPacketGeometry.History
open CellPacketGeometry.LiveWords CellSparse.Packet Shortening.PublicCapacity
open ExternalSew ExternalSew.RowTrace TeamContraction PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
local notation "axes" => Fintype.card (Cube D)

/-- The width and volume facts used by the literal signed packet for its own
starting format and original descriptor directory. The parameters permit a
proof transport when the selected level or volume is rewritten. -/
def SignedPacketInputBounds (S : SiteSchedule e) (start T cells live short native H E A hooks : ℕ)
    (seed : Format) (dir : Directory.Layout) (count : dir.entries=(fan S)^T*dir.sites) (number : e.Entry → ℕ) : Prop :=
  let shape := boundaryShape S start T
  let rows := routingRows shape cells dir.entries live
  let cap := ProgramSchemas.signedTagCapacity (e:=e)
  let history := ProgramSchemas.epoch S start short seed T
  let source := history.schema.append (Sewn.schema (2*shape.edges+6*live) short)
  let lastTape := FinalTies.tieSchema (shape.edges+4*live) live native
  ∀ positive : 0<shape.sites,
    let boxes := scheduledBoxes dir count number positive
    let report := FinalReports.Spare.reports (C:=cells) (g:=hooks) (digits:=native) (E:=Fin dir.entries)
    let priv := FinalReports.Spare.priv (C:=cells) (g:=hooks) (digits:=native) (E:=Fin dir.entries)
    let volume := sourceVolume source lastTape boxes report
    volume ≤ A*rows*H^(max 2 (E+2)) ∧
    (256*volume+2*rows+1 < 2^native ∧ keyWidth axes (EnrichedOuter.depth S start T+1) ≤ native ∧
      Nat.clog 2 rows ≤ native ∧ short ≤ native ∧ cells+1 < 2^short ∧ shape.sites ≤ 2^short) ∧
    (∀ j, source.width j ≤ native) ∧ (∀ j, lastTape.width j ≤ native) ∧
    ∃ sh : ∀ j, (source.tags j).length ≤ cap, ∃ th : ∀ j, (lastTape.tags j).length ≤ cap,
    let tpl := template source lastTape boxes sh th priv report
    let len := (roster shape.sites source lastTape).length
    shape.sites < 2^native ∧ cells < 2^native ∧ len < 2^native ∧
    tpl.publicDepth ≤ native ∧ tpl.chunkDepth ≤ native ∧ tpl.recordDepth ≤ native ∧
    Nat.clog 2 (len+(cells+1)) ≤ native ∧ Nat.clog 2 ((shape.sites+1)+len) ≤ native

/-- One constant chosen before the processor exponents applies to all input
wiring choices and original pointer directories. The proof uses the scheduled
number of teams, the actual source format with zero additional holes and the
true RAM word; there is no premise bounding the emitted source volume. -/
theorem EpochScales.exists_frozen_packet_bounds {a extra : ℕ} (scales : EpochScales S a extra) (g E : ℕ) :
    ∃ A : ℕ, ∀ {deg Q a₀ b₀ j : ℕ} (b : JointSchedule scales (E+1) deg Q a₀ b₀ j),
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let tiles := GridHosts.tileCount axes d
      let T := epochs scales.τ n
      let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
      let copies := TeamScales.width n scales.α
      let R := b.physical.teamsPred n
      ∀ {teams time pins link inner : ℕ} {Edge : Type} (G : Wiring teams r time pins link inner n Edge)
        (order : Fin tiles ≃ (Fin axes → Deck (d+2)))
        (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (dir : Directory.Layout) (number : e.Entry → ℕ),
        let physical := {dir with sites := tiles, entries := (fan S)^T*tiles}
        SignedPacketInputBounds S (d+1) T cells ((R+1)*tiles) (60*logWidth r n) (b.physical.word n)
          (logWidth r n) E A g (Boundary.seedFormat G order position copies) physical rfl number := by
  obtain ⟨A,range⟩ := ProgramSchemas.eventually_signed_directory_bounds S scales 0 g E
  refine ⟨A,?_⟩
  intro deg Q a₀ b₀ j b
  filter_upwards [range,eventually_ge_atTop 1] with n inputs hn
  intro r d tiles T cells copies R teams time pins link inner Edge G order position dir number physical
  let start := CoverScale.initialDepth (Cube D) r n
  have level : d+1=start := by
    change start-1+1=start
    exact Nat.sub_add_cancel (Nat.succ_pos _)
  have card : tiles = CoverScale.sites (Cube D) start := (seedPortCount (D:=D) d).trans (congrArg _ level)
  have team : R+1 = TeamScales.teams scales.α scales.τ (fan S) n := (b.sizes hn).1
  have size : b.physical.word n = (logWidth r n)^(E+2) := rfl
  let orig := (groupedGridRows G axes d order position copies).edge
  let group := (Equiv.refl (Fin tiles)).toEmbedding
  have source := inputs r (stretch_one ..) order position orig group copies 0 (Nat.zero_le _) physical
    (show physical.sites=CoverScale.sites (Cube D) start from card) rfl number
  change SignedPacketInputBounds S (d+1) T (CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T))
    ((R+1)*tiles) _ _ _ _ _ _ _ _ _ _
  rw [level,team,card,size]
  exact source

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalChargedSignedPacket

/-! # Installing the charged physical geometry table on the signed evaluation branch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Branch Crossing Cover VPVNP BurstRAM VerifierNetwork Packing ExternalSew TeamScales
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamContraction TeamContraction.ProcessorSlots JointHeader RoutingISA GeometryAdvice GeometryAdviceRate
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {extra E dlog Q A B j : ℕ} (cube : FixedCube K) {s : EpochScales S (cube.pred+1) extra}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

/-- Literal separation, allocation and branch time for a specified raw gate
count, padded size and word interface on the fixed signed site. -/
def SignedTableStartupAt (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (physical : UniversalMachine.Program) (adv : ℕ → ℕ) (c k factor n raw gates ceiling o field desc : ℕ) : Prop :=
      let r := stretch b.ρ n
      let W := b.physical.word n
      let R := b.physical.teamsPred n
      let ξ := (s.τ:ℝ)/5
      let link := b.physical.link n
      let lit := literal s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let entries := (epochCopies S)^T*V
      let reserve := SeedPlan.profileReserve r n
      let cap := declarationCap cube.pred (alphabet s.α n)
        (blocksFor ((R+1)*exterior ξ r n : ℕ) (cube.h*cube.b) ((alphabet s.α n)^(cube.pred+1))) cube.b cube.h cube.width
      let input := adv (adviceScale b.σ b.ρ n)
      let first := freeStartWith physical r 32 64 W n
      let free := FieldProcessor.freeWidth physical s.α 32 64 r W n
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField e aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r (b.physical.multBits n) (b.physical.tally n) W (input+6)),
        reader.charge ≤ c*(input+1)^k →
        let dim := pairedTableParameters (l+1) size+Fintype.card (e.Entry ⊕ ι)
        let len := PositiveFields.width reserve cube.pred (alphabet s.α n) cap (R+1) dim (b.physical.tally n)
        let arena : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
        let ell := stripeWidth (packetWords gates reserve o field*W) r
        let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
        let fresh := arena.next+7*dir.candidates
        raw ≤ ceiling ∧ gates = ceiling ∧ reader.packetBitCount ≤ r ∧ 0 < len ∧
          JointRoom dir first free (signedBootStripe first) (Allocation.stripe fresh reserve gates o field (lit/4) ell) ∧
          Allocation.stop fresh reserve gates o field W < 2^W ∧
          ∀ (loc : ReaderPlacement W) (f : BroadcastFrame) (frame : ℕ), f.Fits W frame →
            f.processors = r → f.teams = R+1 → f.link = TeamScales.link ξ (R+1) n →
            factor*(jointBudget (reader.packetAt loc).bits.length W+f.readTicks+2+((pinSetup.slots+17*(r*lit)+1)+
              GeometryAdviceRate.ticks gates reserve o field W)) ≤ TeamScales.ticks ξ r n

/-- Every concrete evaluator receipt on this length supplies the matching
reader installation for the original output arity and descriptor address. -/
def SignedReaderInstallAt (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (physical : UniversalMachine.Program) (adv : ℕ → ℕ) (c k factor degree U n : ℕ) : Prop :=
  let r := stretch b.ρ n
  let W := b.physical.word n
  let reserve := SeedPlan.profileReserve r n
  ∀ {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P] {active o field scanTeams scanSites scanEntries : ℕ}
    (hist : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active≤reserve)
    (emit : Frame ((X ⊕ Fin reserve) ⊕ P) (Fin o × Fin field)) (x : X → Bool), 1 ≤ field →
    NativeGeometryReceipt U degree n r W scanTeams scanSites scanEntries hist order fit emit x →
    ∀ desc : ℕ, let ceiling := geometryGateCeiling U degree r n
      let table := geometryTable hist order fit emit x
      SignedTableStartupAt (aux:=aux) (q:=q) cube b physical adv c k factor n
        table.size (table.reserve ceiling).size ceiling o field desc

/-- Use the exact measured gate table as the parameter of its physical reader
deployment. The delivery bounds in the receipt may have counted any number
of scan rows, as the placement needs only the paid table evaluation and writes. -/
theorem SignedReaderInstallAt.startup {b : JointSchedule.{0} s (E+1) dlog Q A B j}
    {physical : UniversalMachine.Program} {adv : ℕ → ℕ} {c k factor degree U n : ℕ}
    (h : SignedReaderInstallAt (aux:=aux) (q:=q) cube b physical adv c k factor degree U n)
    {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P] {active o field scanTeams scanSites scanEntries : ℕ}
    (hist : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active)
    (fit : active ≤ SeedPlan.profileReserve (stretch b.ρ n) n)
    (emit : Frame ((X ⊕ Fin (SeedPlan.profileReserve (stretch b.ρ n) n)) ⊕ P) (Fin o × Fin field))
    (x : X → Bool) (fieldPos : 1 ≤ field) (desc : ℕ)
    (receipt : NativeGeometryReceipt U degree n (stretch b.ρ n) (b.physical.word n)
      scanTeams scanSites scanEntries hist order fit emit x) :
    let raw := geometryTable hist order fit emit x
    let ceiling := geometryGateCeiling U degree (stretch b.ρ n) n
    SignedTableStartupAt (aux:=aux) (q:=q) cube b physical adv c k factor n
      raw.size (raw.reserve ceiling).size ceiling o field desc := by
  exact h hist order fit emit x fieldPos receipt desc

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
/-- Install the very same true table, header, program, literal, common field
packet and free description directory when the evaluator returns its measured
receipt. The share includes the actual lower-memory geometry endpoint. -/
theorem JointSchedule.eventually_install_signed_receipts (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (physical : UniversalMachine.Program) (adv : ℕ → ℕ) (poly : PolynomiallyBounded adv)
    (c k factor degree U : ℕ) (deg : E+2 ≤ dlog) :
    ∀ᶠ n : ℕ in atTop, SignedReaderInstallAt (aux:=aux) (q:=q) cube b physical adv c k factor degree U n := by
  filter_upwards [b.eventually_common_route_header (aux:=aux) (q:=q) cube adv poly c k,
    b.eventually_signed_profile_placement cube deg physical,
    b.eventually_signed_profile_clock (aux:=aux) (q:=q) adv poly c k factor,
    b.physical.eventually_nativePackets (G:=e) (aux:=aux) (q:=q) adv poly c k 1]
    with n header place clock short
  unfold SignedReaderInstallAt
  intro r₀ W₀ reserve₀ X Y P _ _ _ active o field scanTeams scanSites scanEntries hist order fit emit x fieldPos receipt
    desc ceiling source
  unfold SignedTableStartupAt
  intro r W R ξ link lit start V T entries reserve cap input first free l size ord common chart _ _ reader small
    dim len arena ell dir fresh
  let table := source.reserve ceiling
  have gates : table.size=ceiling := receipt.2.1
  have tablePaid : GeometryAdviceRate.ticks table.size reserve o field W+
      packetWords table.size reserve o field*W ≤ r*width n (95/100:ℝ) := by
    rw [gates]
    exact receipt.2.2.2
  have ready := header.2 chart reader small
  let loc : ReaderPlacement W := ⟨0,0,0,0,0,0,0,0,fun _ => 0⟩
  have bit := short chart reader small loc.valuation loc.entry loc.row loc.column loc.totals loc.extension
  change 1*((reader.packetAt loc).bits.length+_+_+1+_) < r at bit
  rw [one_mul,reader.packetAt_length] at bit
  have copied : reader.packetBitCount ≤ r := by omega
  have fits := place desc len reader.packetBitCount reserve table.size o field ready.2.1 copied fieldPos
    ((Nat.le_add_left ..).trans tablePaid)
  exact ⟨receipt.1,gates,copied,ready.1,fits.1,fits.2,fun L f a mem procs teams peers =>
    clock chart reader small L f a _ mem procs teams peers ((Nat.le_add_right ..).trans tablePaid)⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
/-- The common threshold precedes the chart, the later pins and the emitted
gate choices. The canonical header includes the declarations and *all* team
subtotal words. Its exact reserved table fits the frozen geometry stripe and
native RAM, with the full signed reference packet and arbitrary fixed clock
share. The emitter may contain absolute addresses computed from the ceiling. -/
theorem JointSchedule.eventually_charged_signed_packet (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (physical : UniversalMachine.Program) (adv : ℕ → ℕ) (poly : PolynomiallyBounded adv)
    (c k factor degree U : ℕ) (power : degree+(E+2) ≤ dlog) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let W := b.physical.word n
      let R := b.physical.teamsPred n
      let ξ := (s.τ:ℝ)/5
      let link := b.physical.link n
      let lit := literal s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let entries := (epochCopies S)^T*V
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let rows := routingRows (boundary S start T) cells entries ((R+1)*V)
      let reserve := SeedPlan.profileReserve r n
      let cap := declarationCap cube.pred (alphabet s.α n)
        (blocksFor ((R+1)*exterior ξ r n : ℕ) (cube.h*cube.b) ((alphabet s.α n)^(cube.pred+1))) cube.b cube.h cube.width
      let input := adv (adviceScale b.σ b.ρ n)
      let first := freeStartWith physical r 32 64 W n
      let free := FieldProcessor.freeWidth physical s.α 32 64 r W n
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField e aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r (b.physical.multBits n) (b.physical.tally n) W (input+6)),
        reader.charge ≤ c*(input+1)^k →
        let dim := pairedTableParameters (l+1) size+Fintype.card (e.Entry ⊕ ι)
        let len := PositiveFields.width reserve cube.pred (alphabet s.α n) cap (R+1) dim (b.physical.tally n)
        let arena : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
        ∀ {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P] {active o field mult : ℕ}
          (hist : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active≤reserve)
          (emit : Frame ((X ⊕ Fin reserve) ⊕ P) (Fin o × Fin field)) (x : X → Bool),
          1 ≤ field → ((mult*hist.size+active:ℕ):ℝ) ≤ r*(n:ℝ)^(92/100:ℝ) →
          hist.size+emit.size+o*field ≤ mult*hist.size+U*rows*(logWidth r n)^degree →
          let ceiling := geometryGateCeiling U degree r n
          let table := (geometryTable hist order fit emit x).reserve ceiling
          let ell := stripeWidth (packetWords table.size reserve o field*W) r
          ∀ desc : ℕ, let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
            let fresh := arena.next+7*dir.candidates
            table.size = ceiling ∧ reader.packetBitCount ≤ r ∧ 0 < len ∧
              JointRoom dir first free (signedBootStripe first) (Allocation.stripe fresh reserve table.size o field (lit/4) ell) ∧
              Allocation.stop fresh reserve table.size o field W < 2^W ∧
              ∀ (loc : ReaderPlacement W) (f : BroadcastFrame) (frame : ℕ), f.Fits W frame →
                f.processors = r → f.teams = R+1 → f.link = TeamScales.link ξ (R+1) n →
                factor*(jointBudget (reader.packetAt loc).bits.length W+f.readTicks+2+((pinSetup.slots+17*(r*lit)+1)+
                  GeometryAdviceRate.ticks table.size reserve o field W)) ≤ TeamScales.ticks ξ r n := by
  have deg : E+2 ≤ dlog := (Nat.le_add_left ..).trans power
  filter_upwards [b.eventually_install_signed_receipts (aux:=aux) (q:=q) cube physical adv poly c k factor degree U deg,
    b.eventually_reserved_geometry_charge degree U power] with n deploy charge
  intro r W R ξ link lit start V T entries cells rows reserve cap input first free
    l size ord common chart _ _ reader small dim len arena X Y P _ _ _ active o field mult
    hist order fit emit x fieldPos paid cost ceiling table ell desc
  exact (deploy hist order fit emit x fieldPos (charge hist order fit emit x fieldPos paid cost) desc chart reader small).2

end Diagonal

end BorderVNP
end Computability
end OAI

end
