module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0472
public import OAI.Computability.BorderVNP.PlaneProof.S0413
public import OAI.Computability.BorderVNP.PlaneProof.S0413B
public import OAI.Computability.BorderVNP.PlaneProof.S0465
public import OAI.Computability.BorderVNP.PlaneProof.S0451B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockWindows

/-! # One set of integer phase windows shared by all evaluating histories

Rounding the uniform public and local scales before selecting a geometry
history allows the pre-call and post-call maxima to be reached on different
private choices. The resulting sum still fits the physical global clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open TeamScales Filter

/-- History-independent integer windows at the exact points used by the
signed body. The two uses of the batch-sized residue allowance bound the
rectangular tally work and the lead reader independently. -/
def uniformWindows (r R X P L K fixed F H : ℕ) : PhaseCharges :=
  ⟨2048*(X+(R+1)^3+2*P+r+1),
    4096*P+K*L,
    (8192+fixed)*P+(1400001000+2*F)*L,
    65*P+(64+2*F+128*H)*L+r,r⟩

/-- All five finite phase allowances of any one physical layout fit the
same five integer windows. The hypotheses bound the inputs, loops and
physical field counts and apply unchanged on other accepted layouts. -/
theorem phaseCharges_le_uniform {r R X P L K fixed F H : ℕ}
    {core geometry V entries cells bundles output desc decl cables U w words powers rectangle reader : ℕ}
    (publicPos : 1 ≤ P) (coreFit : core ≤ 2048*(X+(R+1)^3+2*P+r+1))
    (geometryFit : geometry ≤ P) (reserve : R*V ≤ P) (privateRows : entries ≤ R*V)
    (cellFit : cells ≤ output) (bundlesFit : bundles ≤ output) (outFit : output ≤ P)
    (descFit : desc ≤ P) (declFit : decl ≤ K*L) (cableFit : 82*cables ≤ 4*P)
    (cubeFit : U ≤ 2*L) (wordFit : (w+1)*words ≤ P) (exteriorFit : (w+1)*X ≤ 2*L)
    (powerFit : powers ≤ L) (rectFit : rectangle ≤ r) (readerFit : reader ≤ r) :
    let c := phaseCharges core geometry fixed R V entries cells bundles desc decl cables U F H w words powers X rectangle reader
    let u := uniformWindows r R X P L K fixed F H
    c.core ≤ u.core ∧ c.before ≤ u.before ∧ c.argumentsCalls ≤ u.argumentsCalls ∧ c.finish ≤ u.finish ∧ c.reader ≤ u.reader := by
  dsimp only [phaseCharges,uniformWindows]
  have h := directoryWork_le privateRows cellFit bundlesFit
  have split : directoryWork R V entries cells bundles =
      beforeDirectory R V entries+argumentDirectory cells bundles := by
    unfold directoryWork beforeDirectory argumentDirectory
    omega
  rw [split] at h
  have dir : beforeDirectory R V entries+argumentDirectory cells bundles ≤ 3072*P := by omega
  have base : words ≤ P := (show words ≤ (w+1)*words from Nat.le_mul_of_pos_left _ (by omega)).trans wordFit
  have const := Nat.le_mul_of_pos_right fixed publicPos
  have f := Nat.mul_le_mul_left F cubeFit
  have h' := Nat.mul_le_mul_left H cubeFit
  have ff : F*(2*L) = 2*F*L := by ring
  have hh : H*(2*L) = 2*H*L := by ring
  rw [ff] at f
  rw [hh] at h'
  unfold cellWork
  simp only [Nat.add_mul,Nat.mul_assoc,one_mul] at wordFit exteriorFit f h' ⊢
  omega

/-- The exact rounded windows precede the geometry, choice tape, and
per-cell inputs. Their sum fits the single tick bound uniformly in the
allowed batch and team counts. -/
theorem eventually_uniformWindows (a D K fixed F H : ℕ) (ha : 1 ≤ a) {α ξ : ℝ}
    (hα : 0 ≤ α) (small : α*a < 1/10^6) (hξ : 0 < ξ) (hξ' : ξ < 1/25) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r R : ℕ, 1 ≤ r → 1 ≤ R →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → (R:ℝ) ≤ (n:ℝ)^(2*α) →
      let c := uniformWindows r R (exterior ξ r n) ⌈publicWork a α r n R⌉₊
        ⌈localWork a D α ξ r n R⌉₊ K fixed F H
      c.core+c.before+c.argumentsCalls+c.finish+c.reader ≤ ticks ξ r n := by
  obtain ⟨ω,hω,h⟩ := eventually_mixedClock a D ha hα small hξ hξ'
  let C : ℝ := 3000000000+2*K+2*fixed+8*F+256*H
  refine ⟨ω,hω,?_⟩
  filter_upwards [h 4 C (by norm_num) (by dsimp [C]; positivity),eventually_ge_atTop 1] with n clock hn
  intro r R hr hR batch teams c
  let P := publicWork a α r n R
  let L := localWork a D α ξ r n R
  have npos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rpos : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have Rpos : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have rP : (r:ℝ) ≤ P := by
    have b := mul_le_mul_of_nonneg_left (Real.one_le_rpow npos (by norm_num : 0≤(19/20:ℝ))) (Nat.cast_nonneg r)
    rw [mul_one] at b
    dsimp [P,publicWork]; linarith [show 0 ≤ ((Routing.labelCount a α n:ℝ)+R)^10 by positivity]
  have oneP := rpos.trans rP
  have oneL : 1 ≤ L := by
    have table := one_le_pow₀ (n:=10) (show 1 ≤ (Routing.labelCount a α n:ℝ)+R by
      linarith [Nat.cast_nonneg (α:=ℝ) (Routing.labelCount a α n)])
    exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) (exterior ξ r n)])
      (one_le_pow₀ (by exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1))
  have ceil (x : ℝ) (hx : 1 ≤ x) : (⌈x⌉₊:ℝ) ≤ 2*x := by
    have b := Nat.ceil_lt_add_one (zero_le_one.trans hx); linarith
  have pcap := ceil P oneP
  have lcap := ceil L oneL
  let pC : ℝ := 4096+8192+fixed+65
  let lC : ℝ := K+(1400001000+2*F)+(64+2*F+128*H)
  have pc := mul_le_mul_of_nonneg_left pcap (show 0 ≤ pC by dsimp [pC]; positivity)
  have lc := mul_le_mul_of_nonneg_left lcap (show 0 ≤ lC by dsimp [lC]; positivity)
  apply clock r R (2*⌈P⌉₊) c.core _ hr hR batch teams (by rfl)
  · change ((2*⌈P⌉₊:ℕ):ℝ) ≤ 4*P
    push_cast; linarith
  · push_cast
    change (c.core+c.before+c.argumentsCalls+c.finish+c.reader:ℝ) ≤ c.core+C*(P+L)
    have shape : (c.before+c.argumentsCalls+c.finish+c.reader:ℝ) =
        pC*(⌈P⌉₊:ℝ)+lC*(⌈L⌉₊:ℝ)+2*r := by
      dsimp [c,uniformWindows,P,L,pC,lC]; push_cast; ring
    have pCoeff : 2*pC+2 ≤ C := by dsimp [pC,C]; linarith [Nat.cast_nonneg (α:=ℝ) K,Nat.cast_nonneg (α:=ℝ) F,Nat.cast_nonneg (α:=ℝ) H]
    have lCoeff : 2*lC ≤ C := by dsimp [lC,C]; linarith [Nat.cast_nonneg (α:=ℝ) fixed]
    have pMax := mul_le_mul_of_nonneg_right pCoeff (zero_le_one.trans oneP)
    have lMax := mul_le_mul_of_nonneg_right lCoeff (zero_le_one.trans oneL)
    linarith only [shape,pc,lc,rP,pMax,lMax]

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeTimedArenaReject

/-! # Rejection and local readiness on the allocated timed packet arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamScales TeamSite Filter
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

set_option maxRecDepth 4000

variable {Q Γ : Type} [Fintype Q] {m g r n R w e d : ℕ} {α ξ : ℝ}
variable (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
local notation "P" => Code.program (withStartup eval)
local notation "physical" => TimedProcessor.machine P lib mark
local notation "a" => freeWidth physical α 32 64 r w n
local notation "l" => link ξ (R+1) n
local notation "off" => adviceOffsetWith physical r 32 64 w n
variable (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark) ((withStartup eval).slots+1) 64 32 α ξ r n R w e)
variable (header copied : ℕ) (pack : Fin (R+1) → ReferencePacket w d)
local notation "arena" => programArena physical R r w n a l header copied
local notation "args" => fun u : Fin (R+1) => StartupArena.unitAddresses arena off (pack u)
local notation "encoded" => fun (extra : Fin (R+1) → Arg → Word w) u =>
  PacketOperands.bank (StartupArena.operands arena u off (pack u)) (extra u)

/-- The actual encoded operands and runtime allowance for every site on the same
chosen geometry. Both assertions apply before choosing a live pin or exterior. -/
def AllocatedPacketReady : Prop :=
  ∀ (S : SiteData R r 64 32 w a) (extra : Fin (R+1) → Arg → Word w) (u : Fin (R+1)),
    let G := wiringWith physical P (S.withPacket pack) d l n e geo.fits
    let addr := args u
    addr.Fitted G u (pack u) (encoded extra u) off ∧
      packetUnitBudget addr.advice.count w (G.transferFrame u addr.header addr.dst)
        (G.pinLayout u addr.ibase addr.hbase addr.starbase) ≤ ticks ξ r n

/-- A malformed assignment to the actual shared exterior contributes zero for
every external pin and every installed private literal, at the original tick cutoff. -/
def AllocatedPacketRejects : Prop :=
  ∀ (S : SiteData R r 64 32 w a) (extra : Fin (R+1) → Arg → Word w),
    S.publicWords = encoded extra → S.limit.val = ticks ξ r n → ∀ (pin : Fin d → Bool),
    let G := wiringWith physical P (S.withPacket pack) d l n e geo.fits
    ∀ ext, ¬ PositiveExterior G args pin w ext →
      (∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib (n^25+1))
        S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u) = 0

theorem AllocatedPacketReady.rejects (he : eval.withoutAccept = true)
    (ready : AllocatedPacketReady eval lib mark geo header copied pack) :
    AllocatedPacketRejects eval lib mark geo header copied pack := by
  intro S extra words ticksEq pin G
  apply positive_mask_reject physical eval (TeamSiteEvents.macros lib (n^25+1)) S pack geo.fits args pin he
  · intro u
    rw [words]
    exact (ready S extra u).1
  · intro u
    rw [ticksEq]
    exact (ready S extra u).2

/-- A single length threshold gives local readiness of every fitted packet arena.
The time estimate uses the full measured startup, broadcast and unit path. -/
theorem eventually_allocatedPacketReady {ξ η : ℝ} (hξ : 0 < ξ) (small : ξ ≤ 1) (eta : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ {α : ℝ} {R r w e d : ℕ} (geo : Scale physical ((withStartup eval).slots+1)
      64 32 α ξ r n R w e) (header copied : ℕ) (pack : Fin (R+1) → ReferencePacket w d),
      2 < R+1 → (R+1:ℕ) ≤ (n:ℝ)^η → 0 < header → header ≤ r*link ξ (R+1) n →
      (∀ u, (pack u).bits.length ≤ copied) → copied ≤ r →
      let free := freeWidth physical α 32 64 r w n
      let A := programArena physical R r w n free (link ξ (R+1) n) header copied
      A.next < 2^w → AllocatedPacketReady eval lib mark geo header copied pack := by
  filter_upwards [eventually_packetUnitBudget_le_ticks hξ small eta] with n budget
  intro α R r w e d geo header copied pack three teams hdr cap length copies free A ceiling S extra u G addr
  have h := fitted_programArena physical P (S.withPacket pack) geo.fits header copied u (pack u) (extra u)
    three hdr cap (length u) copies ceiling
  exact ⟨h,budget w d _ (pack u) addr.advice (G.transferFrame u addr.header addr.dst)
    (G.pinLayout u addr.ibase addr.hbase addr.starbase) h.physical rfl teams h.packet h.gather.count rfl⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNamedSteps

/-! # Scheduling the complete native tape on the named inner history

The native node takes the current cumulative format and the actual histogram
digits. Reindexing its outputs to the successor format and its guess pins to
the named codec adds no gates. All inner children use their own history bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows
open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes) (base : Format)
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (edgeRect : ∀ i : Fin b, E (i.val+1) = edgeCapacity e (k*E i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w) (hm : 0 < m)
local notation3 (prettyPrint := false) "fmt" j => ProgramSchemas.inner src last high k E np w base j
local notation3 (prettyPrint := false) "geo" j => src.StatePins last high V E w j
local notation3 (prettyPrint := false) "pins" j => Format.Output (fmt j) (geo j) (V j) w w
local notation3 (prettyPrint := false) "guesses" => Pin (Cube D) (fun i => (src.pattern i).bins.Bin)
  (src.asPath.depth last high) e.count (fun _ => w)
local notation3 (prettyPrint := false) "native" i => node r i (fmt (Fin.val i)) header leaf rect edgeRect fits hm

/-- Reuse the node's gates on the named codec's count pins and the recursively
specified successor format. -/
noncomputable def steps : Steps k b (fun j => pins j) guesses := fun j hj =>
  let i : Fin b := ⟨j,hj⟩
  let same := ProgramSchemas.inner_next src last high k E np w base i
  let back := cast (congrArg (fun F : Format => F.Output (geo (j+1)) (V (j+1)) w w) same)
  scheduled (native i) (pinEquiv (I := Cube D) (B := fun t => (src.pattern t).bins.Bin)
    (depth := src.asPath.depth last high) (e := e) (fun _ => w) i) back

/-- Neither change of names adds a gate to the actual full node. -/
theorem steps_size (i : Fin b) :
    (steps r base header leaf rect edgeRect fits hm i.val i.isLt).size = (native i).size :=
  scheduled_size ..

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenSelectedNodeCost

/-! # Sparse work of the selected native kernel including all immutable records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open EnrichedOuter TeamScales VPVNP.VerifierNetwork SourcePath.NamedRun
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
attribute [local irreducible] Node.frame VPVNP.VerifierNetwork.Frame.size selectedPass carryFrame
set_option maxRecDepth 5000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
variable {start T : ℕ} (deep : S.floor+1+S.drop*T ≤ start) {t : ℕ} (ht : t<T)

variable {S deep ht} {P : Type} [Fintype P] {bits : P → ℕ} {n r : ℕ}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap (60*logWidth r n))
    (base : Format) (hm : 0 < m)
variable (wr : WidthRanges S start T (60*logWidth r n)) (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start))

/-- The complete chronological kernel adds two copies of the true chosen geometry at
most, together with the width, histogram and immutable-record work per actual row.
The circuit in the conclusion is the one that returns every emitted word and flag. -/
theorem Compiled.tapeNative_rows (ht : t<T) (i : Fin S.rounds) (prior : Format) {C p den cut : ℕ}
    (rowCount : Fintype.card prior.Rows ≤ priorSlots S start (Fintype.card base.Rows) t i)
    (writers : NodeWork S hm start t i (Fintype.card base.Rows) (logWidth r n) C p)
    (range : Ranges S r n start t i den cut) (hL : 1≤logWidth r n)
    (hseeds : seedCount S start t i ≤ (CoverScale.sites (Cube D) start)*bins S) :
    (NativeTape.node (R.atLevel t ht).program i prior (header.outer S start t) (privatePorts S leaf t)
      (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm).size + (2*S.fanIn+4) ≤
      2*((R.machine t ht).step i.val i.isLt).size +
        rowWork (C+186+widthNodeFactor S+(2*S.fanIn+4)) (CoverScale.sites (Cube D) start) (logWidth r n) (max 3 p)
          ((before S start t i).parallel S.fanIn) := by
  let tiles := CoverScale.sites (Cube D) start
  let ports := header.outer S start t
  let portID := privatePorts S leaf t
  let level := R.atLevel t ht
  let shape := (before S start t i).parallel S.fanIn
  let O := level.program.operands i
  let f := prior
  let siteRect := width_rectangle S deep ht
  let cableRect := tapeEdgeRectangle S deep ht
  let fit := wr.successor t ht
  let L := logWidth r n
  have hkey : O.keyBits = PublicDenseReceipt.operandBits D (S.source.pattern i).bins.Bin
      (stageLevel S start t (i.val+1)) := (level.program.keyBits i).trans
    (congrArg (PublicDenseReceipt.operandBits D (S.source.pattern i).bins.Bin) (level_offset S deep ht (i.val+1)))
  have hports : Parallel.nestedCapacity S.fanIn (portCapacity S tiles t) (i.val+1) = portSlots S start t (i.val+1) :=
    WorkWords.path_count S t (i.val+1)
  have seed := ProgramSchemas.stage_seeds S start deep ht i
  have emit : (NativeTape.emit level.program i f ports portID siteRect cableRect fit hm).size ≤ rowWork C tiles L p shape := by
    let V := fun j => (before S start t j).sites
    let E := fun j => (before S start t j).edges
    let high := S.high (offset S start t)
    let w := 60*L
    let Geo := S.source.StatePins S.last high V E w
    let A := ProgramSchemas.Seeds S.source S.last high i
    let Input := (Fin S.fanIn × f.Output (Geo i.val) (V i.val) w w) ⊕ PublicDenseReceipt.Words A e.count w
    let Widths := WithWidths (Geo (i.val+1)) (V (i.val+1)) w
    let σ := Shared.Context Input O.Pin Widths shape.edges w
    let sel : O.Pin → σ := Shared.selected
    let digits (a : A) (u : Fin e.count) (j : Fin w) : σ := Shared.input (.inr (a,u,j))
    let earlier (z : Fin S.fanIn × Pins f.Rows f.Payload w) : σ := Shared.input (.inl (z.1,.inr z.2))
    have room := NativeTape.rawFit e (siteRect i) (fit i)
    have charge := writers.on_rows S f rowCount (σ:=σ) O hkey sel digits seed hports
      (level.program.directorySeed i) ((Nat.le_mul_of_pos_left _ S.positiveFanIn).trans room) room earlier
      (NativeTape.oldFields level.program i f ports siteRect fit)
      (Views.literalFields (NativeTape.newFields level.program i f ports siteRect cableRect fit) Shared.literal)
      (NativeTape.oldWord level.program i f false) (NativeTape.oldWord level.program i f true)
      (sel ∘ O.col.occupied) (NativeTape.portUsed (k:=S.fanIn) i portID)
      (NativeTape.newOccupied level.program i f cableRect)
    unfold NativeTape.emit
    apply (NativeTape.keepPins_size _ _).le.trans
    exact charge
  have full := Shared.install_rowWork shape (le_refl _) hL O
    (NativeTape.geoPin (path := S.source) (last := S.last) (high := S.high (offset S start t))
      (V := fun j => (before S start t j).sites) (E := fun j => (before S start t j).edges) (k := S.fanIn) (w := (60*logWidth r n)) i f)
    (NativeTape.widthStep level.program i f ports siteRect fit) _ emit
  have widths := R.widthSteps_rowWork header le_rfl ht wr i range hL hseeds
  simp only [SourcePath.NamedRun.widthSteps,NamedKernel.scheduled_size] at widths
  have nativeWidth : (NativeTape.widthStep level.program i f ports siteRect fit).size ≤
      (R.nodes t ht i).size+rowWork (widthNodeFactor S) tiles L 3 shape := by
    simpa only [NativeTape.widthStep,Frame.subst_size,Frame.initial_size,Nat.zero_add] using widths
  have comp := level.program.operand_size i
  let W := shape.volume tiles*L^(max 3 p)
  have positive : 1≤W := Nat.mul_pos (show 1 ≤ shape.volume tiles by unfold Shape.volume; omega) (Nat.one_le_pow _ _ hL)
  have extra : (2*S.fanIn+4) ≤ (2*S.fanIn+4)*W := Nat.le_mul_of_pos_right _ positive
  have a : rowWork (C+186) tiles L (max 1 p) shape ≤ (C+186)*W :=
    (Nat.mul_le_mul_left ((C+186)*shape.volume tiles) (Nat.pow_le_pow_right hL (max_le_max_right p (by decide : 1 ≤ 3)))).trans_eq (Nat.mul_assoc ..)
  have b : rowWork (widthNodeFactor S) tiles L 3 shape ≤ widthNodeFactor S*W :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (le_max_left 3 p))).trans_eq (Nat.mul_assoc ..)
  rw [R.node_size t ht i]
  change (Shared.install O _ _ _).size + (2*S.fanIn+4) ≤ _
  apply (Nat.add_le_add_right full _).trans
  calc
    _ ≤ (R.nodes t ht i).size + ((R.nodes t ht i).size+(widthNodeFactor S)*W) + (C+186)*W + (2*S.fanIn+4)*W :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add comp (nativeWidth.trans (Nat.add_le_add_left b _))) a) extra
    _ = _ := by unfold rowWork; dsimp only [W]; ring

/-- In the attained stage format the earlier roster has exactly the number of
slots charged by the native writer. -/
theorem Compiled.tapeNative_rowWork (ht : t<T) (i : Fin S.rounds) {C p den cut : ℕ}
    (writers : NodeWork S hm start t i (Fintype.card base.Rows) (logWidth r n) C p)
    (range : Ranges S r n start t i den cut) (hL : 1≤logWidth r n)
    (hseeds : seedCount S start t i ≤ (CoverScale.sites (Cube D) start)*bins S) :
    (NativeTape.node (R.atLevel t ht).program i (ProgramSchemas.stage S start (60*logWidth r n) base t i.val)
      (header.outer S start t) (privatePorts S leaf t) (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm).size + (2*S.fanIn+4) ≤
      2*((R.machine t ht).step i.val i.isLt).size +
        rowWork (C+186+widthNodeFactor S+(2*S.fanIn+4)) (CoverScale.sites (Cube D) start) (logWidth r n) (max 3 p)
          ((before S start t i).parallel S.fanIn) :=
  R.tapeNative_rows base hm wr header leaf ht i (ProgramSchemas.stage S start (60*logWidth r n) base t i.val)
    (ProgramSchemas.stage_slots S start (60*logWidth r n) base deep ht i i.isLt.le).le writers range hL hseeds

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end
