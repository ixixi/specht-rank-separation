module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0465
public import OAI.Computability.BorderVNP.PlaneProof.S0398
public import OAI.Computability.BorderVNP.PlaneProof.S0438
public import OAI.Computability.BorderVNP.PlaneProof.S0444B
public import OAI.Computability.BorderVNP.PlaneProof.S0465B
public import OAI.Computability.BorderVNP.PlaneProof.S0451
public import OAI.Computability.BorderVNP.PlaneProof.S0438B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockPhases

/-! # Quantitative phase boundaries of the signed team execution

The private call budget is paired with the argument directory producing
those calls. The packet lookup following the calls has a separate bound
from the owned-group scan that generated its vertex count. This separation
works also when the individual maxima occur on different signed paths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

/-- Length-only charges at the five boundaries of the signed evaluation
branch. The core covers the physical startup, branch, pins and routed data. -/
structure PhaseCharges where
  /-- Startup, pins, branch and route work combined. -/
  core : ℕ
  /-- Public geometry, demand directories and the grouping schedule. -/
  before : ℕ
  /-- Owned cube work, cell arguments, and the private call probes. -/
  argumentsCalls : ℕ
  /-- Post-call packet IDs and aligned tally work. -/
  finish : ℕ
  /-- Staged final matrix entry, including the lead-team test. -/
  reader : ℕ

/-- The initial placement and populated demand directory before routing. -/
def beforeDirectory (R V entries : ℕ) := PrivatePlacement.setup.slots+entries*15+1+
  (Packing.Directory.ISA.setup.slots+(Packing.Directory.ISA.candidate.slots+19)*(8*(R*V))+8)

/-- The six-word bundle, cell-control and typed-task directories after routing. -/
def argumentDirectory (cells bundles : ℕ) := Packing.BundleDirectory.setup.slots+16*cells+30*bundles+1+
  (CellControlRows.setup.slots+cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots+
    (TypedTaskBuilder.setup.slots+cells*(TypedTaskBuilder.body.slots+1)+2))

/-- The measured outer work of cell reports, supplemental placement, typed
packet staging and all private argument probes. -/
def cellWork (w publicWords powerSlots exterior : ℕ) :=
  5000*((w+1)*publicWords)+700000000*((w+1)*exterior)+500*powerSlots

/-- Split the finite allowances at the semantic cut points. Each of the
two independent cube windows can use its full fixed-format coefficient. -/
def phaseCharges (core geometry fixed R V entries cells bundles desc decl cables cubeUnits
    F H w publicWords powerSlots exterior rectangle reader : ℕ) : PhaseCharges :=
  ⟨core,geometry+beforeDirectory R V entries+desc+decl,
    fixed+argumentDirectory cells bundles+32*desc+(82*cables+F*cubeUnits)+cellWork w publicWords powerSlots exterior,
    F*cubeUnits+64*(publicWords+powerSlots+H*cubeUnits)+rectangle,reader⟩

/-- All windows fit the computed total bound, independently of which genuine
signed path attains each individual window. The factor two accounts for
charging both the pre-call cube loops and the later ID-emission window. -/
theorem sum_le_completeAllowance (core geometry fixed R V entries cells bundles desc decl cables cubeUnits
    F H w publicWords powerSlots exterior rectangle reader : ℕ) :
    let c := phaseCharges core geometry fixed R V entries cells bundles desc decl cables cubeUnits F H w
      publicWords powerSlots exterior rectangle reader
    c.core+c.before+c.argumentsCalls+c.finish+c.reader ≤
      completeAllowance core geometry fixed R V entries cells bundles desc decl cables cubeUnits (2*F) H w
        publicWords powerSlots exterior (rectangle+reader) := by
  dsimp [phaseCharges,completeAllowance,beforeDirectory,argumentDirectory,directoryWork,cellWork]
  exact le_of_eq (by ring)

/-- Once the group traversal has produced its real vertex count, the separate
ID and suffix budget fits the fixed-format local window regardless of the
number of public cable rows. -/
theorem packetID_window (n b h K s width vertices units : ℕ) (nonempty : 1 ≤ units)
    (visited : vertices ≤ BorderVNP.Cube.TeamRowClock.physicalCoefficient n b h K s * units) :
    packetIDTicks vertices width ≤ cubeCoefficient n b h K s width*units := by
  rw [packetIDTicks_eq]
  unfold cubeCoefficient
  have cost := Nat.mul_le_mul_left (43+33*width) visited
  have one := Nat.mul_le_mul_left 109 nonempty
  rw [mul_one] at one
  calc
    _ ≤ 109*units+(43+33*width)*(BorderVNP.Cube.TeamRowClock.physicalCoefficient n b h K s*units) :=
      Nat.add_le_add one cost
    _ ≤ _ := by ring_nf; omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointExterior

/-! # Joint signed preparations on the full physical shared exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped Classical BigOperators

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- Every processor selected the positive branch and passed its true
prefix comparison on this shared exterior assignment. -/
def PositiveExterior (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (w : ℕ) (ext : Exterior R r link → Bool) : Prop :=
  ∀ u, modeTag (w:=w) G args pin ext u ≠ 0 ∧
    (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w:=w) G args pin ext u))

/-- A shared assignment that fails even one real startup comparison has
zero contribution to the positive mode. -/
theorem positive_mask_reject (physical : Program) {a e : ℕ} (eval : Code) (mac : TeamOpcode.Macros w 8)
    (data : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n e) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (he : eval.withoutAccept = true) :
    let G := wiringWith physical (withStartup eval).program (data.withPacket pack) d link n e fit
    (∀ u, (args u).Fitted G u (pack u) (data.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
    (∀ u, packetUnitBudget (args u).advice.count w (G.transferFrame u (args u).header (args u).dst)
      (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase) ≤ data.limit.val) →
    ∀ ext, ¬ PositiveExterior G args pin w ext → (∏ u, positiveMaskedNativeValue G eval mac data.publicWords
      data.registers args pin data.limit.val data.burst.val (n^25) ext u) = 0 := by
  intro G ready time ext bad
  by_contra h
  apply bad
  intro u
  have nz : positiveMaskedNativeValue G eval mac data.publicWords data.registers args pin data.limit.val
      data.burst.val (n^25) ext u ≠ 0 := fun hz => h (Finset.prod_eq_zero (Finset.mem_univ u) hz)
  have tag : modeTag (w:=w) G args pin ext u ≠ 0 := fun z => nz (ite_eq_left z)
  refine ⟨tag,packetNative_guarded physical eval mac data pack fit args pin ext u he (ready u) (time u) ?_⟩
  simpa only [positiveMaskedNativeValue,ite_eq_right tag] using nz

variable {dim box lanes selectors symbols : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ} {gen : Fragment IO}

/-- An accepting positive path across the entire wired instance. Its exterior
is shared, its team prefixes include the genuine local pin guesses, and its
private cell guesses occur once for each physically owned cell. -/
abbrev AcceptedExterior {X : Type*} (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (joint : ∀ x (a : (u : Fin (R+1)) → (S x u).Prefix), JoinedCells (fun u => (S x u).pub)
      (fun u => (S x u).postMemory) (fun u => (S x u).generated) a) :=
  (x : X) × {a : PositiveAssignment (S x) (joint x) // positivePass (S x) (joint x) a}

/-- Sum over all actual shared wires, followed by all successful private
preparations and passing cells. A mathematically zero residue entry stays
in the accepted domain. The local post-boot state and its cutoff are supplied
by the physical startup execution. -/
theorem sum_accepted_exteriors (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (eval : Code) (mac : TeamOpcode.Macros w 8) (pub : Fin (R+1) → Arg → Word w)
    (reg : Fin (R+1) → Bank w) (limit burst : ℕ) (hn : 1 ≤ n)
    {supported : (Exterior R r link → Bool) → Prop}
    (S : {ext : Exterior R r link → Bool // supported ext} →
      Fin (R+1) → PositiveTeam id gen n w)
    (joint : ∀ x (a : (u : Fin (R+1)) → (S x u).Prefix), JoinedCells (fun u => (S x u).pub)
      (fun u => (S x u).postMemory) (fun u => (S x u).generated) a)
    (reject : ∀ ext, ¬ supported ext →
      (∏ u, positiveMaskedNativeValue G eval mac pub reg args pin limit burst (n^25) ext u) = 0)
    (boot : ∀ x u, positiveMaskedNativeValue G eval mac pub reg args pin limit burst (n^25) x.val u =
      boundedValue (signedBody id) (S x u).pub (install gen n (S x u).routines) (S x u).bank (S x u).memory
        ((S x u).limit-(S x u).used) (S x u).burst (n^25)) :
    (∑ ext, ∏ u, positiveMaskedNativeValue G eval mac pub reg args pin limit burst (n^25) ext u) =
      ∑ a : AcceptedExterior S joint, positiveWeight (S a.1) (joint a.1) a.2.val := by
  let f := fun ext => ∏ u, positiveMaskedNativeValue G eval mac pub reg args pin limit burst (n^25) ext u
  have split := Fintype.sum_subtype_add_sum_subtype (supported) f
  have zero (a : {ext : Exterior R r link → Bool // ¬ supported ext}) : f a.val = 0 :=
    reject a.val a.property
  simp only [zero, Finset.sum_const_zero,add_zero] at split
  refine split.symm.trans ?_
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  refine (Finset.prod_congr rfl fun u _ => boot x u).trans ?_
  exact joint_accepted_sum (S x) (joint x) hn

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNamedKernel

/-! # Installing the actual native geometry and work pass into the full named tape node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.DirectoryCircuit Packing.CellAddressCircuit
open Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (S : Format) (header : WorkWords.Ports np) (leaf : P ↪ Fin np)

local notation3 (prettyPrint := false) "A" i => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
  (path.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "geo" j => path.StatePins last high V E w j
local notation3 (prettyPrint := false) "ww" j => WithWidths (geo j) (V j) w
local notation3 (prettyPrint := false) "child" => S.Output (geo i.val) (V i.val) w w
local notation3 (prettyPrint := false) "input" => ((Fin k × child) ⊕ Words (A i) e.count w)
local notation3 (prettyPrint := false) "O" => r.operands i
local notation3 (prettyPrint := false) "ctx" => Shared.Context input (O).Pin (ww (i.val+1)) (k*E i.val) w
local notation3 (prettyPrint := false) "ports" => (header.nested k V i.val).parallel k (V i.val)

variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (edgeRect : ∀ j : Fin b,E (j.val+1)=edgeCapacity e (k*E j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)

/-- The actual width-augmented geometric step on the old geometry, work and guessed digits. -/
noncomputable def widthStep : Frame input ((ww (i.val+1)) ⊕ Unit) :=
  (r.widthNode header rect fits i).subst (Frame.initial (Sum.map (fun z => (z.1,Sum.inl z.2)) id))

/-- Prepared measured words, successor geometry and earlier work/tape on their physical pins. -/
noncomputable def source : Frame input ctx := sourceWith r i S (widthStep r i S header rect fits)

/-- The complete selected geometry, work, record tape and bank flag on the genuine step. -/
noncomputable def node : Frame input
    ((ProgramSchemas.innerRound path last high k E np w i S).Output (geo (i.val+1)) (V (i.val+1)) w w ⊕ Unit) :=
  nodeWith r i S header leaf rect edgeRect fits hm (widthStep r i S header rect fits)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNamedEmitReadback

/-! # Gate count and bit values under reindexing of the frozen node's output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open VPVNP.VerifierNetwork

variable {I Old New : Type} {fi : Fintype I} {fo : Fintype Old} [fn : Fintype New]
    (f : @Frame I Old fi fo) (wire : New → Old)

/-- Selecting the chronological format's output wires preserves the gate count. -/
@[simp] theorem keepPins_size : @Frame.size I New fi fn (keepPins f wire) = @Frame.size I Old fi fo f :=
  @Frame.select_size I Old New fi fo fn f wire

/-- The selected wire is the computed bit of the actual emitter, using its source enumeration. -/
theorem keepPins_eval (x : I → Bool) :
    @Frame.eval I New fi fn (keepPins f wire) x = (@Frame.eval I Old fi fo f x) ∘ wire :=
  funext (@Frame.select_eval I Old New fi fo fn f wire x)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenPrepBudget

/-! # Cost of the actual batched input to each augmented epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Cover.AddressCircuit BorderVNP.Epoch Shortening Shortening.PublicCapacity Packing
open Inherited FrozenTape ProgramSchemas WorkWords EnrichedOuter Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

private theorem log_for_subdivision {n r np V L : ℕ} (s : Shape) (extra : ℕ)
    (ports : np ≤ s.sites) (volume : s.volume V≤r*n) (hL : 1≤L) (hlog : L=logWidth r n) :
    Nat.clog 2 (8*(extra+1)*(s.sites+s.edges+np+1)) ≤ (60+Nat.clog 2 (8*(extra+1))+1)*L := by
  let c := 8*(extra+1)
  have size : s.sites+s.edges+np+1 ≤ 2*n*r := by dsimp only [Shape.volume] at volume; nlinarith only [ports,volume]
  have hU : 2*n*r ≤ 2^L := by rw [hlog,public_logWidth]; exact Nat.le_pow_clog (by decide) _
  have cfit : c ≤ 2^(Nat.clog 2 c) := Nat.le_pow_clog (by decide) _
  have logfit := Nat.le_mul_of_pos_right (Nat.clog 2 c) hL
  apply Nat.clog_le_of_le_pow
  apply (Nat.mul_le_mul cfit (size.trans hU)).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by change _ ≤ (60+Nat.clog 2 c+1)*L; rw [Nat.add_mul,Nat.add_mul]; omega)

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

set_option maxHeartbeats 1400000 in
/-- All true child tapes, endpoint scans and newly installed records fit a fixed
quartic logarithm per old rectangle. The original geometric subdivision is
charged once for the entire batch. -/
theorem eventually_tape_pre {a x : ℕ} (scales : EpochScales S a x) (C₀ : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let T := epochs scales.τ n
      let V := CoverScale.sites (Cube D) start
      let w := 60*logWidth r n
      ∀ (base : Format), Fintype.card base.Rows ≤ C₀*physicalRows (bottom (D:=D) start) →
      ∀ (deep : S.floor+1+S.drop*T ≤ start) {P : Type} [Fintype P] {bits : P → ℕ}
        {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap w)
        (t : ℕ) (ht : t<T) (ports : WorkWords.Ports (portSlots S start t 0))
        (fit : (before S start t 0).sites ≤ 2^w),
        (R.tapePre base t ht ports fit).size ≤ (R.machine t ht).pre.size+
          rowWork C V (logWidth r n) 4 (boundaryShape S start t) := by
  let ext := interiors S
  let Y := 60+Nat.clog 2 (8*(ext+1))+1
  let J := 15000*(8*(ext+1))*2*(Y+1)^3
  let G := 32000*(2*ext+1)*66^3
  obtain ⟨B,carry⟩ := eventually_subdivision_carry S scales C₀
  refine ⟨4+fan S*G+B+fan S*J,?_⟩
  filter_upwards [carry,eventually_boundaries S scales,eventually_ranges S scales (fun _ => 0) (fun _ => 0),
    eventually_ge_atTop 1] with n old rooms ranges hn
  intro r hr start T V w base small deep P fp bits budget cap R t ht ports fit
  let L := logWidth r n
  let s := boundaryShape S start t
  let next := before S start t 0
  let np := portSlots S start t 0
  let fmt := epoch S start w base t
  let leafB := ProductSlots (Fintype.card (Cube D)) (S.level (offset S start t) 0+1) ⊕ ↥(S.source.catalog 0)
  let fee := fun i : Fin (fan S) => PrepBatch.leafCharge (B:=leafB) (s:=s) (extra:=ext) fmt
    (priorEndpoints (S:=S) (start:=start) (w:=w) t) ports fit i
  let paid := s.volume V*L^4
  have hL : 1≤L := by
    change 1 ≤ logWidth r n
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith only [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  have hnp : np ≤ s.sites := by
    simpa only [np,portSlots,pow_zero,one_mul] using (ports_fit S start).1 t
  have hnp' := (ports_fit S start).2 t 0
  have first := (ranges r hr).2 t ht (⟨0,S.rounds_pos⟩ : Fin S.rounds)
  have he : next.edges ≤ 2^w := (Nat.le_mul_of_pos_left _ S.positiveFanIn).trans first.words.2.2.2.2.1
  have width := widthCharge_cubic next.edges hnp' fit he rfl hL
  have hrows : next.sites+next.edges+1 ≤ (2*ext+1)*s.volume V := by
    apply le_trans (b:=next.volume V)
    · dsimp only [Shape.volume]; omega
    · exact s.subdivide_volume ext V
  have pow : L^3 ≤ L^4 := Nat.pow_le_pow_right hL (by decide : 3≤4)
  have wg : Prep.charge next.sites next.edges np w ≤ G*paid := by
    apply width.trans
    calc
      _ ≤ 32000*((2*ext+1)*s.volume V)*66^3*L^4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrows)) pow
      _ = _ := by dsimp only [G,paid]; ring
  let W := Y*L
  have wW : w≤W := by change 60*L ≤ Y*L; exact Nat.mul_le_mul_right _ (by dsimp [Y]; omega)
  have logW := log_for_subdivision (L:=L) s ext hnp ((rooms r hr).1 t ht.le) hL rfl
  have scan (i : Fin (fan S)) := PrepBatch.leafCharge_cubic (s:=s) (extra:=ext) (B:=leafB) fmt
    (priorEndpoints (S:=S) (start:=start) (w:=w) t) ports fit i W wW logW
  have localRows : s.sites+s.edges+np+1 ≤ 2*s.volume V := by dsimp only [Shape.volume]; omega
  have plus : W+1 ≤ (Y+1)*L := by change Y*L+1 ≤ (Y+1)*L; rw [Nat.add_mul Y 1 L,one_mul]; exact Nat.add_le_add_left hL _
  have fresh : 15000*(8*(ext+1)*(s.sites+s.edges+np+1))*(W+1)^3 ≤ J*paid := by
    calc
      _ ≤ 15000*(8*(ext+1)*(2*s.volume V))*((Y+1)*L)^3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ localRows)) (Nat.pow_le_pow_left plus _)
      _ ≤ J*paid := by
        rw [mul_pow]
        apply le_trans (b:=J*s.volume V*L^3)
        · exact (by dsimp only [J]; ring : _ = _).le
        · simpa only [paid,Nat.mul_assoc] using Nat.mul_le_mul_left (J*s.volume V) pow
  let lookup := lookupCost s.sites (Fintype.card fmt.Rows) w w
  have each (i : Fin (fan S)) : fee i ≤ lookup+J*paid := (scan i).trans (Nat.add_le_add_left fresh _)
  have summed : (∑ i, fee i) ≤ fan S*(lookup+J*paid) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)
  have hlookup : fan S*lookup ≤ B*paid := by
    simpa only [paid,rowWork,Nat.mul_assoc] using old r hr base small deep t ht
  have p0 : 1≤paid := Nat.mul_pos (by dsimp [Shape.volume]; omega) (Nat.pow_pos hL)
  have measured := R.tapePre_size base t ht ports fit
  change (R.tapePre base t ht ports fit).size ≤ (R.machine t ht).pre.size+4+
    fan S*Prep.charge next.sites next.edges np w + ∑ i, fee i at measured
  apply measured.trans
  have cost := Nat.add_le_add (Nat.mul_le_mul_left (fan S) wg) summed
  rw [Nat.mul_add] at cost
  have four := Nat.le_mul_of_pos_right 4 p0
  change _ ≤ (R.machine t ht).pre.size+(4+fan S*G+B+fan S*J)*s.volume V*L^4
  rw [Nat.mul_assoc _ (s.volume V) (L^4)]
  change _ ≤ (R.machine t ht).pre.size+(4+fan S*G+B+fan S*J)*paid
  nlinarith only [cost,hlookup,four]

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end
