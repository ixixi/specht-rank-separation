module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0483
public import OAI.Computability.BorderVNP.PlaneProof.S0468
public import OAI.Computability.BorderVNP.PlaneProof.S0293
public import OAI.Computability.BorderVNP.PlaneProof.S0479B
public import OAI.Computability.BorderVNP.PlaneProof.S0479
public import OAI.Computability.BorderVNP.PlaneProof.S0428
public import OAI.Computability.BorderVNP.PlaneProof.S0483B
public import OAI.Computability.BorderVNP.PlaneProof.S0381

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeWiredFiber

/-! # The live column from the accepted physical executions of the chosen signed program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueIndex TeamContraction ProcessorSlots
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped Classical BigOperators
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {e : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField e aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pin exp t link inner : ℕ} (reader : ChosenReader chart (R+1) r mult tally w pin)
    {Edge : Type} {dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)

local notation "h" => pairedTableParameters (k+1) s
local notation "Raw" => Fin ((h+2)*pin) → Bool
local notation "Idx" => Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin h) (chart.pinRadius (R+1) r)
local notation "codec" => boxPinCodec h reader.rankFits reader.boxFits
local notation "Counts" => Tally (Fin (R+1)) (Fin h) (e.Entry ⊕ ι) exp

variable (G : Wiring R r t ((pairedTableParameters (k+1) s+2)*pin) link inner (k+1) Edge) (args : Fin (R+1) → UnitAddresses)
    (mac : TeamOpcode.Macros w 8) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (limit burst : ℕ) (Path : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Type) [∀ raw, Fintype (Path raw)]
    (assigned : ∀ raw, Path raw → Tally (Fin (R+1)) (Fin (pairedTableParameters (k+1) s)) (e.Entry ⊕ ι) exp)

/-- The data obtained after running the startup and the private calls for
one live pin. Each team is indexed by the same assignment of the original
exterior wires. The decoder recovers complete substituted paths from the
actual accepted native returns, including the true reader memory image. -/
structure ChosenReader.WiredPinExecution (j : Idx) where
  /-- Shared exteriors on which every team can reach the private call. -/
  supported : (Exterior R r link → Bool) → Prop
  /-- A failed pre-call preparation on an agreeing exterior contributes zero. -/
  unsupported : ∀ ext, PositiveExterior G args ((codec).encode j) w ext → ¬ supported ext →
    (∏ u, positiveMaskedNativeValue G (signedBody id) mac pub reg args ((codec).encode j)
      limit burst ((k+1)^25) ext u) = 0
  /-- Returning program for each team on the jointly prepared exteriors. -/
  model : {ext : Exterior R r link → Bool // PositiveExterior G args ((codec).encode j) w ext ∧ supported ext} →
    Fin (R+1) → PositiveTeam id gen (k+1) w
  /-- Cell preparations on the same physical private bit banks. -/
  joined : ∀ x (a : (u : Fin (R+1)) → (model x u).Prefix), JoinedCells (fun u => (model x u).pub)
    (fun u => (model x u).postMemory) (fun u => (model x u).generated) a
  /-- Value and remaining cutoff after the real exterior startup. -/
  boot : ∀ x u, positiveMaskedNativeValue G (signedBody id) mac pub reg args ((codec).encode j)
    limit burst ((k+1)^25) x.val u =
    boundedValue (signedBody id) (model x u).pub (install gen (k+1) (model x u).routines)
      (model x u).bank (model x u).memory ((model x u).limit-(model x u).used) (model x u).burst ((k+1)^25)
  /-- Bijection and reader input for the full profile and original private assignments. -/
  fiber : NativeColumnFiber reader model joined Path assigned j

variable {reader id gen G args mac pub reg limit burst Path assigned}

/-- On this pin the physically installed program has exactly the desired
column. The signed mode split, startup rejection, positive execution, and
the four numerical reader inputs refer to one shared wiring and one clock. -/
theorem ChosenReader.WiredPinExecution.column [Fintype Edge] {j : Idx}
    (run : reader.WiredPinExecution id gen G args mac pub reg limit burst Path assigned j)
    (modes : signedContraction G.slot ((codec).encode j) =
      (if (codec).encode j = (codec).encode reader.star then 1 else 0) +
        ∑ ext, ∏ u, positiveMaskedNativeValue G (signedBody id) mac pub reg args ((codec).encode j)
          limit burst ((k+1)^25) ext u)
    (reject : ∀ ext, ¬ PositiveExterior G args ((codec).encode j) w ext →
      (∏ u, positiveMaskedNativeValue G (signedBody id) mac pub reg args ((codec).encode j)
        limit burst ((k+1)^25) ext u) = 0)
    (bounds : ∀ raw a, let z := assigned raw a
      Fits (chart.pinRadius (R+1) r) (parameterShift z.exponents) ∧
      (∀ i, z.exponents i < 2^tally) ∧ (∀ g, ∑ u, z.counts u g < 2^mult) ∧ (∀ g, ∑ u, z.counts u g < 2^tally)) :
    (signedContraction G.slot ((codec).encode j) : ZMod C.p) =
      (if j = reader.star then 1 else 0) + ∑ i, ∑ a : Path ((codec).encode i),
        entryWeight C.p (Module.finBasis (ZMod C.p) chart.E) (chart.pinRadius (R+1) r) (C.p^reader.power)
          (pow_pos C.prime.pos reader.power) (signedEquations chart.E k s ord chart.advice)
          (assigned ((codec).encode i) a).exponents i j ((assigned ((codec).encode i) a).coefficient chart.gadgets) := by
  have combine := sum_accepted_exteriors G args ((codec).encode j) (signedBody id) mac pub reg limit burst
    (Nat.succ_pos k) run.model run.joined (fun ext bad => by
      by_cases agrees : PositiveExterior G args ((codec).encode j) w ext
      · exact run.unsupported ext agrees (fun ready => bad ⟨agrees,ready⟩)
      · exact reject ext agrees) run.boot
  have bits : (codec).encode j = (codec).encode reader.star ↔ j = reader.star := by
    constructor
    · intro eqn
      have a := ((codec).decode_eq_some ((codec).encode j) j).2 rfl
      have b := ((codec).decode_eq_some ((codec).encode j) reader.star).2 eqn
      exact Option.some.inj (a.symm.trans b)
    · rintro rfl
      rfl
  have weighted := NativeColumnFiber.sum reader run.model run.joined Path assigned run.fiber bounds
  rw [modes, combine, Int.cast_add]
  apply congrArg₂ (·+·)
  · by_cases same : j = reader.star
    · simp only [ite_eq_left (bits.mpr same), ite_eq_left same, Int.cast_one]
    · simp only [ite_eq_right (mt bits.mp same), ite_eq_right same, Int.cast_zero]
  · refine Eq.trans (congrArg (fun v : ℤ => (v : ZMod C.p)) ?_) weighted
    exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedReaderKeepFinish

/-! # Reader fields survive the full aligned native subtotal calculation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyMaterialize
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0183 (total_outside scatter_outside)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0166 (serializeSetup_runs)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0239 (Arena.prepare_runs)

variable {w : ℕ}

private theorem serialize_before (dst : ℕ) (bits : ℕ → Bool) (m : Memory w) (i n x : ℕ) (low : x<dst) :
    DiagonalTallyUnpack.writeSlice dst bits m i n x=m x := by
  induction n generalizing m i with
  | zero => rfl
  | succ n ih => rw [DiagonalTallyUnpack.writeSlice,ih,Function.update_of_ne (by omega)]

/-- Materialization and all four tally passes preserve the whole lower region
of the genuine dynamic tally allocation, even on an arbitrary accepting claim. -/
theorem evaluateTallies_before_fresh (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : a.Source pub m os xs p) {es t mt} (run : Runs pub mac evaluateTallies s m es t mt) {x : ℕ}
    (low : x<a.fresh) : mt x=m x := by
  obtain ⟨u,mu,_,_,_,prepared,comp⟩ := Runs.seq_iff.mp run
  obtain ⟨_,v,prep,_⟩ := Arena.prepare_runs a pub mac s m os xs p h
  obtain ⟨_,rfl,rfl⟩ := prepared.unique_of_deterministic (by decide) prep
  let initial := a.initialized m os
  let g := a.bitFrame w
  let rs := os.map Operand.pair
  have hi := a.input pub m os xs p h.fits h.directory h.operands h.count h.coords h.sums h.raw h.number h.lengths
  have matched := complete_sound pub mac u initial a.frame rs xs hi comp
  obtain ⟨_,v,st,_,_⟩ := stage_runs pub mac u initial a.frame rs xs hi matched
  obtain ⟨v',mv,_,_,_,first,rest⟩ := Runs.seq_iff.mp comp
  obtain ⟨_,rfl,rfl⟩ := first.unique_of_deterministic (by decide) st
  let bank := resultBank a.frame rs xs initial
  have dir := a.finalFrame pub m os xs h.fits h.bitsDirectory hi
  have span := h.fits.dir
  have bound : (pub 0).val+43 < 2^w := by
    have z : a.fresh+2*a.count<2^w := h.fits.frameFit.2.2.1
    omega
  obtain ⟨_,q,load,_,hl,zero⟩ := serializeSetup_runs pub mac v' bank g a.dim dir h.fits.bitFit bound
  obtain ⟨_,z,unpacked,_,_,_⟩ := DiagonalTallyUnpack.unpack_runs pub mac g q bank 0 g.total h.fits.bitFit hl zero (Nat.zero_add _)
  obtain ⟨_,_,hm⟩ := rest.unique_of_deterministic (by decide) (load.seq unpacked)
  rw [hm,serialize_before]
  · change resultBank a.frame rs xs initial x = m x
    have l : x < a.frame.localBase := by change x < a.fresh+2*a.count; omega
    have c : x < a.frame.claims := by change x < a.fresh+2*a.count+a.dim; omega
    have t : x < a.frame.totals := by change x < a.fresh+2*a.count+a.dim+a.teams*a.dim+a.dim; omega
    rw [resultBank,total_outside _ _ _ _ _ _ (Or.inl (by simpa only [Nat.add_zero] using t)),
      DiagonalTallyBits.outputMemory_outside _ _ _ _ (Or.inl c),
      scatter_outside initial a.frame.localBase a.frame.dim x rs hi.coords (Or.inl l)]
    exact a.initialized_before m os x low
  · change x < a.fresh+2*a.count+a.dim+a.teams*a.dim+a.dim+a.dim+1; omega

/-- The dynamic aligner and allocator touch only their dedicated directory
words before the tally arena. The complete accepting suffix keeps every
other earlier word. -/
theorem aligned_before_fresh (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : AlignedAllocationInput a pub m os xs p) {es t mt} (run : Runs pub mac alignedAllocateAndEvaluate s m es t mt)
    {x : ℕ} (low : x<a.fresh) (away : outsidePointers (pub 0).val x) (ptr : x ≠ (pub 0).val+34) :
    mt x=m x := by
  obtain ⟨v,mv,_,_,_,align,tail⟩ := Runs.seq_iff.mp run
  obtain ⟨_,u,mu,first,_,image,_⟩ := alignTallies_runs pub mac s m _ _ h.seed.2.1 h.seed.2.2.1
    (by have := h.frameFit; omega) (Nat.le_add_left _ _)
  obtain ⟨_,rfl,rfl⟩ := align.unique_of_deterministic (by decide) first
  change readings mv=Function.update (readings m) ((pub 0).val+34) (a.fresh+2*a.count-2*a.count) at image
  rw [Nat.add_sub_cancel] at image
  have src := h.after_align image
  obtain ⟨q,mq,_,_,_,alloc,rest⟩ := Runs.seq_iff.mp tail
  obtain ⟨_,_,_,install,_,mem,dir,out,op⟩ := allocateTallies_runs a pub mac v mv p src.seed src.fit src.frameFit
  obtain ⟨_,rfl,rfl⟩ := alloc.unique_of_deterministic (by decide) install
  have data := a.source_after_allocation pub mv mq os xs p src.fit mem dir out op src.operands src.operandsDisjoint
    src.broadcastDisjoint src.count src.coords src.sums src.raw src.number src.lengths
  rw [evaluateTallies_before_fresh a pub mac q mq os xs p data rest low]
  apply Fin.ext
  change readings mq x = readings m x
  rw [mem,a.installed_outside _ _ _ _ away,image,Function.update_of_ne ptr]

/-- The selected-ID producer preserves all earlier words except its dynamic count.
Combined with aligned allocation and serialization, the actual signed suffix
preserves each of the four reader regions. -/
theorem signedFinish_readerKept (A : TeamContraction.ProcessorSlots.StartupArena)
    (entries pins : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (a : Arena) (s u : Bank w) (boot pinMem m mu : Memory w) (earlier : List (TeamRAM.Event w))
    (os : List Operand) (xs : List (List Bool)) (p cut : ℕ)
    (first : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      s m earlier u mu) (selected : ∀ x < cut, x ≠ (pub 0).val+35 → mu x=m x)
    (input : AlignedAllocationInput a pub mu os xs p) {es t mt}
    (run : Runs pub mac (Evaluator.finishExpansion Evaluator.signedOccurrences) s m es t mt)
    (frame : (pub 0).val=A.frame) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (safe : A.next ≤ cut ∧ A.next ≤ a.fresh) (before : ReaderKept A entries pins boot pinMem m) :
    ReaderKept A entries pins boot pinMem mt := by
  obtain ⟨q,mq,_,_,_,r,tail⟩ := Runs.seq_iff.mp (signedFinish_split.mp run)
  obtain ⟨_,rfl,rfl⟩ := r.unique_of_deterministic (by decide) first
  apply before.advance
  intro x hx
  have lo := hx.below packet index
  have ne (k : ℕ) (hk : k < 112) (other : k ∉ readerControls) : x ≠ (pub 0).val+k :=
    frame ▸ hx.ne_field hk other
  exact (aligned_before_fresh a pub mac q mq os xs p input tail (lo.trans_le safe.2)
    ⟨ne 32 (by decide) (by decide),ne 37 (by decide) (by decide),ne 41 (by decide) (by decide),
     ne 42 (by decide) (by decide),ne 43 (by decide) (by decide)⟩ (ne 34 (by decide) (by decide))).trans
    (selected _ (lo.trans_le safe.1) (ne 35 (by decide) (by decide)))

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockSourceWindows

/-! # Actual source layouts inside the common integer phase windows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube TeamScales Filter VPVNP CellPacketGeometry

private theorem nat_le_ceiling {j : ℕ} {x : ℝ} (h : (j:ℝ) ≤ x) : j ≤ ⌈x⌉₊ :=
  (Nat.cast_le (α:=ℝ)).mp (h.trans (Nat.le_ceil x))

private theorem nat_le_multiple_ceiling {j K : ℕ} {x : ℝ} (h : (j:ℝ) ≤ K*x) : j ≤ K*⌈x⌉₊ := by
  have b := h.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil x) (Nat.cast_nonneg K))
  exact_mod_cast b

/-- Compare all five actual phase charges with the length-only windows. The
public subtotal words and output rows are measured separately, so this also
covers the signed scanner's sparse report payload. -/
theorem eventually_measuredSourceWindows {α ξ τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (hξ : ξ ≤ 1)
    (a D bits B C fixed F H : ℕ) (small : α*a < 1/10^6) (alphaCap : α ≤ 1/1000)
    (hD : 1 ≤ D) (G K : ℕ) (hG : 1 ≤ G) (hK : 1 ≤ K)
    (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R V z w words k u o b entries cells bundles core powers rectangle reader : ℕ)
      (l : LabelIndex.Layout) (m : ℕ → ℕ) (g : GroupWeights.Layout) (t : TeamNative.Layout) (header : HeaderDecode.Layout),
      let M := max (G^epochs τ n) (teams α τ K n)
      let Z := Routing.labelCount a α n
      let X := exterior ξ r n
      let P := publicWork a α r n R
      let L := localWork a D α ξ r n R
      let geo := GeometryAdviceRate.ticks k u o b w
      let source := phaseCharges core geo fixed R V entries cells bundles (descriptorTicks l m z a g t)
        (declarationTicks header (a-1) bits) l.cableCount (Z^2+X+1) F H w words powers X rectangle reader
      let windows := uniformWindows r R X ⌈P⌉₊ ⌈L⌉₊ (512*(a+bits+1)) fixed F H
      1 ≤ r → 1 ≤ R → R ≤ M → (V:ℝ) ≤ C*r*(n:ℝ)^(9/10:ℝ) →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1) → l.labels=Z → l.labels=z+1 →
      g.cells=l.cells → t.groups=g.groups → t.r+1 ≤ g.groups → g.groups ≤ l.labels →
      header.d=g.groups → header.a=a → header.cw ≤ w → header.rw ≤ w → w ≤ logWidth r n^D →
      (w+1)*words ≤ ⌈P⌉₊ → o ≤ ⌈P⌉₊ → (geo:ℝ) ≤ P →
      entries ≤ R*V → cells ≤ o → bundles ≤ o → powers ≤ r*logWidth r n → rectangle+reader ≤ r →
      core ≤ 2048*(X+(R+1)^3+(l.deliveryCount+g.groups.choose 2)+r+1) →
      source.core ≤ windows.core ∧ source.before ≤ windows.before ∧ source.argumentsCalls ≤ windows.argumentsCalls ∧
        source.finish ≤ windows.finish ∧ source.reader ≤ windows.reader := by
  filter_upwards [eventually_scheduleTicks (ξ:=ξ) hα a bits B C D small,
    MeanChoice.eventually_scanEnvelope hα a small 1 C,eventually_ge_atTop 1] with n rate grid hn
  intro r R V z w words k u o b entries cells bundles core powers rectangle reader l m g t header M Z X P L geo source windows
    hr hR RM Vcap rows ZZ hz cellsN groups team groupCount dEq axes cw rw word wordCharge out geom privateRows cellFit bundlesFit
    slots both coreCap
  have MCap := LabelIndex.multiplicity_le hn hτ alphaCap hG hK growth fan
  obtain ⟨desc,decl⟩ := rate r R V M z w l m g t header hr hR Vcap MCap rows ZZ hz cellsN groups team groupCount dEq axes cw rw word
  have descP := nat_le_ceiling desc
  change descriptorTicks l m z a g t ≤ ⌈P⌉₊ at descP
  have npos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rpos : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have Rpos : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have baseP : (r:ℝ)*(n:ℝ)^(19/20:ℝ) ≤ P := le_add_of_nonneg_right (by positivity)
  have oneP : 1 ≤ ⌈P⌉₊ := by
    apply nat_le_ceiling
    rw [Nat.cast_one]
    exact (one_le_mul_of_one_le_of_one_le rpos (Real.one_le_rpow npos (by norm_num : 0≤(19/20:ℝ)))).trans baseP
  have rv : R*V ≤ MeanChoice.scanEnvelope 1 V M Z := by
    have h := Nat.mul_le_mul (RM.trans (Nat.le_succ M)) (Nat.le_succ V)
    simp only [MeanChoice.scanEnvelope,one_mul]
    rw [Nat.mul_comm (V+1)]
    exact h.trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.zero_lt_succ _) _))
  have rvP := nat_le_ceiling (((Nat.cast_le (α:=ℝ)).mpr rv).trans ((grid r V M hr Vcap MCap).le.trans
    (by norm_num1; exact baseP)))
  have gP := nat_le_ceiling geom
  have tableP : l.labels^2 ≤ ⌈P⌉₊ := by
    have a₀ : (Z:ℝ) ≤ (Z:ℝ)+R := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have a₁ := (pow_le_pow_left₀ (Nat.cast_nonneg _) a₀ 2).trans
      (pow_le_pow_right₀ (show 1≤(Z:ℝ)+R by linarith [Nat.cast_nonneg (α:=ℝ) Z]) (by decide : 2≤10))
    rw [ZZ]
    apply nat_le_ceiling
    push_cast
    exact a₁.trans (le_add_of_nonneg_left (by positivity))
  have data : l.deliveryCount ≤ descriptorTicks l m z a g t := by
    unfold descriptorTicks; change _ ≤ _+(41+l.deliveryCount*43+5)+_; omega
  have shared : g.groups.choose 2 ≤ l.labels^2 := by
    rw [Nat.choose_two_right,pow_two]
    exact (Nat.div_le_self ..).trans (Nat.mul_le_mul groupCount ((Nat.sub_le ..).trans groupCount))
  have capCore : core ≤ 2048*(X+(R+1)^3+2*⌈P⌉₊+r+1) := by
    have dat := data.trans descP
    have sh := shared.trans tableP
    omega
  have cU : Z^2+X+1 ≤ 2*⌈L⌉₊ := by
    apply nat_le_multiple_ceiling
    push_cast
    exact cubeUnits_le_localWork (a:=a) (D:=D) (α:=α) (ξ:=ξ) hn hr hR
  let Q := logWidth r n^D
  have qw : 1 ≤ Q := Nat.one_le_pow _ _ (GeometryAdviceRate.indexWidths hr hn).1
  have XQ : X*Q ≤ ⌈L⌉₊ := by
    apply nat_le_ceiling
    dsimp only [Q,L,localWork,X]
    push_cast
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  have xword : (w+1)*X ≤ 2*⌈L⌉₊ := by
    have bound : w+1 ≤ 2*Q := by change w ≤ Q at word; omega
    calc
      _ ≤ (2*Q)*X := Nat.mul_le_mul_right _ bound
      _ = 2*(X*Q) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 XQ
  have logQ : logWidth r n ≤ Q := by
    simpa only [pow_one] using Nat.pow_le_pow_right (GeometryAdviceRate.indexWidths hr hn).1 hD
  have rX : r ≤ X := Nat.le_mul_of_pos_right _ (Nat.le_floor (by simpa using Real.one_le_rpow npos (sub_nonneg.mpr hξ)))
  exact phaseCharges_le_uniform oneP capCore gP rvP privateRows cellFit bundlesFit out descP
    (nat_le_multiple_ceiling decl) ((cableSweep_le ..).trans (Nat.mul_le_mul_left 4 descP)) cU wordCharge
    xword (slots.trans ((Nat.mul_le_mul rX logQ).trans XQ)) (by omega) (by omega)

/-- Convert the physical source scales into the five length-only windows,
including history-dependent widths, counts and allocations. The cost of
the live geometry interpreter is supplied by its gate/bit complexity
theorem and may include output columns beyond the two typed sections. -/
theorem eventually_sourceWindows {α ξ τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (hξ : ξ ≤ 1)
    (a D bits B C fixed F H : ℕ) (small : α*a < 1/10^6) (alphaCap : α ≤ 1/1000)
    (hD : 1 ≤ D) (G K : ℕ) (hG : 1 ≤ G) (hK : 1 ≤ K)
    (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R V z w p d k u o b entries cells bundles core powers rectangle reader : ℕ)
      (l : LabelIndex.Layout) (m : ℕ → ℕ) (g : GroupWeights.Layout) (t : TeamNative.Layout) (header : HeaderDecode.Layout),
      let M := max (G^epochs τ n) (teams α τ K n)
      let Z := Routing.labelCount a α n
      let X := exterior ξ r n
      let P := publicWork a α r n R
      let L := localWork a D α ξ r n R
      let geo := GeometryAdviceRate.ticks k u o b w
      let source := phaseCharges core geo fixed R V entries cells bundles (descriptorTicks l m z a g t)
        (declarationTicks header (a-1) bits) l.cableCount (Z^2+X+1) F H w (2^p+2^d) powers X rectangle reader
      let windows := uniformWindows r R X ⌈P⌉₊ ⌈L⌉₊ (512*(a+bits+1)) fixed F H
      1 ≤ r → 1 ≤ R → R ≤ M → (V:ℝ) ≤ C*r*(n:ℝ)^(9/10:ℝ) →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1) → l.labels=Z → l.labels=z+1 →
      g.cells=l.cells → t.groups=g.groups → t.r+1 ≤ g.groups → g.groups ≤ l.labels →
      header.d=g.groups → header.a=a → header.cw ≤ w → header.rw ≤ w → w ≤ logWidth r n^D →
      1 ≤ w → 1 ≤ b → Total p d ≤ o → (geo:ℝ) ≤ P →
      entries ≤ R*V → cells ≤ o → bundles ≤ o → powers ≤ r*logWidth r n → rectangle+reader ≤ r →
      core ≤ 2048*(X+(R+1)^3+(l.deliveryCount+g.groups.choose 2)+r+1) →
      source.core ≤ windows.core ∧ source.before ≤ windows.before ∧ source.argumentsCalls ≤ windows.argumentsCalls ∧
        source.finish ≤ windows.finish ∧ source.reader ≤ windows.reader := by
  filter_upwards [eventually_measuredSourceWindows hα hτ hξ a D bits B C fixed F H small alphaCap hD G K hG hK
    growth fan] with n charge
  intro r R V z w p d k u o b entries cells bundles core powers rectangle reader l m g t header M Z X P L geo source windows
    hr hR RM Vcap rows ZZ hz cellsN groups team groupCount dEq axes cw rw word hw hb emitted geom
  obtain ⟨wordCost,out⟩ := geometrySubarrays_le (k:=k) (u:=u) hw hb emitted
  have bound := nat_le_ceiling geom
  exact charge r R V z w (2^p+2^d) k u o b entries cells bundles core powers rectangle reader l m g t header
    hr hR RM Vcap rows ZZ hz cellsN groups team groupCount dEq axes cw rw word (wordCost.trans bound) (out.trans bound) geom

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSupportedPostRate

/-! # Budget of the physical tally rectangle and the lead reader on the same batch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Branch Cover TeamScales PackedHistoryCircuit.Normalized VPVNP
open scoped Classical

variable {F : Type} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}
    {S : SiteSchedule G} {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}

/-- A single length threshold pays both the allocator's actual rectangular
team/coordinate/word scan and the native residue reader including its guard.
The size bound on the reader precedes all choices of common field and chart. -/
theorem JointSchedule.eventually_signed_post_rectangle (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let teams := b.physical.teamsPred n+1
      let w := b.physical.word n
      let T := f (adviceScale b.σ b.ρ n)
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart teams r w w w (T+6)), reader.charge ≤ c*(T+1)^k →
          let dim := pairedTableParameters (l+1) size+Fintype.card (G.Entry ⊕ ι)
          512*(teams+1)*(dim+1)*(w+1)+(7+reader.charge) ≤ r := by
  filter_upwards [b.physical.eventually_nativePackets (G:=G) (aux:=aux) (q:=q) f hf c k 4096,
    b.eventually_word_capacity 1 1] with n packets words
  intro l eqn
  subst n
  intro r teams w T size ord common chart prime alg reader bound dim
  have teamPos : 0<teams := Nat.succ_pos _
  have wordPos : 0<w := by
    have room : 1*(r*(l+1)+1)^1 < 2^w := words.2.2.1
    by_contra! no
    rw [show w=0 by omega] at room
    simp at room
  have pPos : 0 < pairedTableParameters (l+1) size := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨Sum.inl (0,⟨0,by omega⟩)⟩
  have dimPos : 0<dim := pPos.trans_le (Nat.le_add_right ..)
  have paid := packets chart reader bound 0 0 0 0 0 (fun _ => 0)
  change 4096*(_+_+reader.charge+1+teams*(dim*w)) < r at paid
  have scaled : 512*(teams+1)*(dim+1)*(w+1) ≤ 4096*(teams*(dim*w)) := by
    calc
      _ ≤ 512*(2*teams)*(2*dim)*(2*w) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 512 (by omega)) (by omega)) (by omega)
      _ = _ := by ring
  omega

open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena
open PackedHistoryCircuit.Normalized.SelectedSchedule

/-- Both post-call budgets on the very signed arena used in the chosen startup.
Its exponent digits, parameter entries and gadget axes come from the same
field chart and reader as the real header. -/
theorem JointSchedule.eventually_startup_post_rates {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let teams := b.physical.teamsPred n+1
      let w := b.physical.word n
      let T := f (adviceScale b.σ b.ρ n)
      let expBits := Nat.clog 2 (r*(2*l+1)+1)
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart teams r w w w (T+6)), reader.charge ≤ c*(T+1)^k →
        ∀ base traffic cells cables candidates profile bundles marked header body : ℕ,
        let sizes := selectedSizes base (BorderVNP.Cube.alphabet s.α n) traffic cells cables candidates teams r n profile
        let a₀ := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        ∀ id (geometry : GeometryDirectories),
        let params := physicalParameters a₀ geometry n bundles marked (pairedTableParameters (l+1) size) expBits
          (Fintype.card (G.Entry ⊕ ι)) w header body
        let ar : SignedTaskArena.Layout := ⟨a₀,id,params⟩
        ar.cube.teams*(ar.p.parameters*expBits) ≤ r ∧
          512*(ar.cube.teams+1)*(ar.dim+1)*(w+1)+(7+reader.charge) ≤ r := by
  filter_upwards [b.eventually_signed_post_rectangle (G:=G) (aux:=aux) (q:=q) f hf c k,
    b.eventually_reader_physical_room (G:=G) (aux:=aux) (q:=q) f hf c k] with n rectangle slots
  intro l hn r teams w T expBits size ord common chart fact alg reader charged
    base traffic cells cables candidates profile bundles marked header body sizes a₀ id geometry params ar
  exact ⟨(slots l hn chart reader charged).2.2.le,rectangle l hn chart reader charged⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostReady

/-! # Executable host-copy bounds from the authenticated physical tables

The original sparse circuit headers, genuine directed-interval image and
published cell directory together justify the host pass. This proves the
word width and nonaliasing properties used by the native instruction
sequence on the post-ownership word memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open BorderVNP.Cube BorderVNP.Crossing Physical NativeIntervals HostAddress
open RoutingISA Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs VPVNP.MotifBase

variable (a : CubeArena.Layout) (frame : ℕ) (mem : ℕ → ℕ)
local notation "H" => HostScatter.Layout.fromFrame frame mem

variable {D v n d k w geometryBits J A origin m : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin a.cells) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin v) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin n)
variable (F : Fields v a.cables n a.cells d k geometryBits σ) {x : σ → Bool} {old : Fin J → Fin v} {ports : Fin A → Fin n}
variable {il : NativeIntervals.Layout} {previous dir : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin m ↪o Fin il.count} {label : Fin a.cells → Label (a.n+1) a.header.d} {hz : a.header.d^(a.n+1)=il.alphabet}
variable (data : HostScatter.ResidentRows (HostScatter.Layout.fromFrame frame mem) il previous dir mem a.n a.header.d a.header.blocks a.b a.h a.K a.s)
variable (rows : PhysicalRows N cell il previous ord row Fin.valEmbedding label (productCode a.n a.header.d il.alphabet hz))
variable (interval : il.Image previous il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ a.header.blocks*(a.h*a.b))

include data rows in
omit [Fintype P] in
private theorem label_fit (i : ℕ) (hi : i < (H).count) (side : Bool) (hc : (H).cell mem i side < a.cells) :
    mem ((H).labels+(H).cell mem i side) < a.alphabet := by
  let j : Fin il.count := ⟨i,data.count ▸ hi⟩
  let c : Fin a.cells := ⟨(H).cell mem i side,hc⟩
  have lookup : previous (il.labels+(H).cell mem i side)=(productCode a.n a.header.d il.alphabet hz (label c)).val :=
    rows.labels c
  exact ((data.labels j side).trans lookup).trans_lt ((productCode a.n a.header.d il.alphabet hz (label c)).isLt.trans_eq hz.symm)

omit [Fintype P] in
/-- The canonical padding or internal row of the geometry producer has both
cell words zero. Thus even the unexecuted metadata read addresses in the
host's immutable input predicate stay in the directory when there is a cell. -/
theorem host_zero_cells {geometry : ℕ → ℕ}
    (header : Header frame origin a.cables a.cells J mem) (image : Image F old ports x origin geometry)
    (readGeo : ∀ z, origin ≤ z → z < origin+5*a.cables → mem z=geometry z)
    (i : ℕ) (hi : i < (H).count) (zero : (H).width mem i=0) : ∀ side, (H).cell mem i side=0 := by
  let j : Fin a.cables := ⟨i,header.edges ▸ hi⟩
  have col (u : Fin 3) : mem ((H).cables+3*i+u.val) = CableTriples.get (CableTriples.row F x j) u := by
    have base : (H).cables=origin := header.cables
    have hi := j.isLt
    have hu := u.isLt
    change i < a.cables at hi
    rw [base,Nat.mul_comm 3 i,readGeo _ (by omega) (by omega)]
    exact image.cable j u
  have width : (CableTriples.row F x j).width=0 := (col 2).symm.trans zero
  have blank : CableTriples.row F x j=⟨0,0,0⟩ := by
    simp only [CableTriples.row] at width ⊢
    split
    · rfl
    · rename_i h
      rw [ite_eq_right h] at width
      exact (h (.inr width)).elim
  intro side
  cases side with
  | false => exact (col 0).trans (congrArg (fun c => CableTriples.get c 0) blank)
  | true => exact (col 1).trans (congrArg (fun c => CableTriples.get c 1) blank)

include data rows interval cap in
/-- The actual copied cable slots supply both divisor and source bounds.
The retained scalar cable columns justify all receiving intervals, and the
native cell directory gives the start address of every one of them. -/
theorem host_fits_of_publication (rep : Represents N cell aux siteID edgeID portID F x)
    (codes : ∀ c, (F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^geometryBits)
    (supplyRoom : ∀ c, suppliedSize N cell c ≤ a.cellStride) {geometry : ℕ → ℕ}
    (header : Header frame origin a.cables a.cells J mem) (image : Image F old ports x origin geometry)
    (readGeo : ∀ z, origin ≤ z → z < origin+5*a.cables → mem z=geometry z)
    (before : origin+5*a.cables ≤ a.header.header) (words : HostWords a frame mem)
    (packet : (H).packets=a.header.packetBase) (single : (H).singles=a.singleBank)
    (radix : 0<a.header.d) (width : 0<a.h*a.b) (room : a.stop < 2^w)
    {controls teams : ℕ} (axis : Fin (a.n+1)) {initial scheduled written : ℕ → ℕ}
    (directory : CubeArena.DirectoryImage a frame controls axis teams initial scheduled written)
    (keepBank : ∀ c<a.cells, mem (a.hostDirectory+c*2+1) = written (a.hostDirectory+c*2+1)) :
    (H).Fits w mem := by
  have ends := host_ends_positive a frame mem N cell aux siteID edgeID portID F rep codes fieldRoom supplyRoom header image readGeo
  have allCells (pos : 0<a.cells) (i : ℕ) (hi : i < (H).count) (side : Bool) : (H).cell mem i side<a.cells := by
    by_cases nz : (H).width mem i=0
    · rw [host_zero_cells a frame mem F header image readGeo i hi nz side]; exact pos
    · exact (ends i hi side nz).1
  have bank (c : ℕ) (hc : c < a.cells) : mem (a.hostDirectory+2*c+1)=a.cellBank+c*a.cellStride := by
    rw [Nat.mul_comm 2 c,keepBank c hc]
    exact (directory.hostRows c hc).2
  exact host_fits_of_arena a frame mem header before words radix width room (label_fit a frame mem N cell data rows)
    allCells (fun i hi side nz => (ends i hi side nz).1) bank (fun i hi side own => (ends i hi side own.1).2)
    (fun i hi side own => by simpa only [words.blocks,words.width] using host_ordinal a data rows interval cap i hi side own)
    (host_source a data rows interval cap packet single)

end FiniteEvaluator.CubeAllocation

end BorderVNP
end Computability
end OAI

end
