module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0457
public import OAI.Computability.BorderVNP.PlaneProof.S0426
public import OAI.Computability.BorderVNP.PlaneProof.S0339
public import OAI.Computability.BorderVNP.PlaneProof.S0159
public import OAI.Computability.BorderVNP.PlaneProof.S0150
public import OAI.Computability.BorderVNP.PlaneProof.S0368
public import OAI.Computability.BorderVNP.PlaneProof.S0426B
public import OAI.Computability.BorderVNP.PlaneProof.S0438
public import OAI.Computability.BorderVNP.PlaneProof.S0407B
public import OAI.Computability.BorderVNP.PlaneProof.S0438B
public import OAI.Computability.BorderVNP.PlaneProof.S0451B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockTotal

/-! # Combined rounded team clock for the signed evaluator

The sparse public preparations are charged by the original tile rectangle
and the physical geometry output. The local preparations use the emitted
descriptors and each team's true incidence and power slots. The dense
residue work uses the chart's separate batch allowance.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube TeamScales Filter VPVNP CellPacketGeometry

/-- Exact ordinary allowances for private placement, demand generation,
six-word bottom bundle publication and the two owned task directory scans. -/
def directoryWork (R V entries cells bundles : ℕ) :=
  PrivatePlacement.setup.slots+entries*15+1+
    (Packing.Directory.ISA.setup.slots+(Packing.Directory.ISA.candidate.slots+19)*(8*(R*V))+8)+
    (Packing.BundleDirectory.setup.slots+16*cells+30*bundles+1)+
    (CellControlRows.setup.slots+cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots+
      (TypedTaskBuilder.setup.slots+cells*(TypedTaskBuilder.body.slots+1)+2))

/-- Only the reserved site/team rectangle and the actual geometry outputs
are scanned, including empty cells. -/
theorem directoryWork_le {R V entries cells bundles output : ℕ} (privateRows : entries ≤ R*V)
    (cellFit : cells ≤ output) (bundleFit : bundles ≤ output) :
    directoryWork R V entries cells bundles ≤ 1024*(R*V+output+1) := by
  have task := DiagonalTallyCellReports.header_task_charge cells
  unfold directoryWork
  change 37+entries*15+1+(67+(69+19)*(8*(R*V))+8)+(32+16*cells+30*bundles+1)+_ ≤ _
  omega

/-- The typed source rectangle and the bottom-bundle outputs are subarrays
of the true joint geometry emission. These charges come directly from its
stripe-read loop, regardless of the later contents of the words. -/
theorem geometrySubarrays_le {p d k u o b w : ℕ} (hw : 1 ≤ w) (hb : 1 ≤ b)
    (cells : Total p d ≤ o) :
    (w+1)*(2^p+2^d) ≤ GeometryAdviceRate.ticks k u o b w ∧ o ≤ GeometryAdviceRate.ticks k u o b w := by
  let words := GeometryAdviceRate.packetWords k u o b
  have out : o ≤ words := (Nat.le_mul_of_pos_right o hb).trans (by dsimp [words,GeometryAdviceRate.packetWords]; omega)
  have stripe : words*w ≤ GeometryAdviceRate.ticks k u o b w := by
    unfold GeometryAdviceRate.ticks
    change words*w ≤ GeometryAdvice.beginStripe.slots+words*w*(GeometryAdvice.copyStripeBit.slots+1)+1+_+_
    have factor : words*w ≤ words*w*(GeometryAdvice.copyStripeBit.slots+1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have rect : 2*(2^p+2^d) ≤ o := by
    have shape : Total p d=2*(2^p+2^d) := by dsimp [Total]; ring
    rwa [←shape]
  have rw := Nat.mul_le_mul_right w (rect.trans out)
  have rpos := Nat.le_mul_of_pos_right (2^p+2^d) hw
  have left : (w+1)*(2^p+2^d) ≤ 2*(2^p+2^d)*w := by nlinarith only [rpos]
  exact ⟨left.trans (rw.trans stripe),out.trans ((Nat.le_mul_of_pos_right _ hw).trans stripe)⟩

/-- A returning evaluation is charged by the real core, public group
allowances, source and task directories, team-local cube work, true sparse
cell preparations, and aligned subtotal/reader work. The fixed code size
covers the four literal cube tables. -/
def completeAllowance (core geometry fixed R V entries cells bundles desc decl cables
    cubeUnits formatCoefficient vertexCoefficient w publicWords powerSlots exterior dense : ℕ) :=
  core + geometry + fixed + directoryWork R V entries cells bundles + desc+decl + 32*desc +
    (82*cables+formatCoefficient*cubeUnits) +
    (5000*((w+1)*publicWords)+700000000*((w+1)*exterior)+500*powerSlots) +
    (64*(publicWords+powerSlots+vertexCoefficient*cubeUnits)+dense)

/-- Passing from the two measured work scales to the rounded native clock
also works for arbitrary interleavings of public and local instructions. -/
theorem eventually_mixedClock (a D : ℕ) (ha : 1 ≤ a) {α ξ : ℝ} (hα : 0 ≤ α)
    (small : α*a < 1/10^6) (hξ : 0 < ξ) (hξ' : ξ<1/25) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ᶠ n : ℕ in atTop, ∀ r R N core total : ℕ,
      1 ≤ r → 1 ≤ R → (r:ℝ) ≤ 2^((n:ℝ)^ω) → (R:ℝ) ≤ (n:ℝ)^(2*α) →
      core ≤ 2048*(exterior ξ r n+(R+1)^3+N+r+1) → (N:ℝ) ≤ A*publicWork a α r n R →
      (total:ℝ) ≤ core+B*(publicWork a α r n R+localWork a D α ξ r n R) → total ≤ ticks ξ r n := by
  obtain ⟨ω,positive,h⟩ := eventually_eval_clock a D ha hα small hξ hξ'
  refine ⟨ω,positive,?_⟩
  intro A B hA hB
  filter_upwards [h A (B+1) hA (by linarith),eventually_ge_atTop 1] with n bound hn
  intro r R N core total hr hR batch teams cCap rowCap cost
  let P := publicWork a α r n R
  let L := localWork a D α ξ r n R
  have rp : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have nz : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have base : 1 ≤ (r:ℝ)*(n:ℝ)^(19/20:ℝ) := one_le_mul_of_one_le_of_one_le rp (Real.one_le_rpow nz (by norm_num))
  have pp : 1 ≤ P := by dsimp [P,publicWork]; linarith [show 0 ≤ ((Routing.labelCount a α n:ℝ)+R)^10 by positivity]
  have Rpos : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have table : 1 ≤ ((Routing.labelCount a α n:ℝ)+R)^10 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) (Routing.labelCount a α n)])
  have lp : 1 ≤ L := by
    apply one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) (exterior ξ r n)])
      (one_le_pow₀ (by exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1))
  have ceil (x : ℝ) (hx : 1 ≤ x) : (⌈B*x⌉₊:ℝ) ≤ (B+1)*x := by
    have h0 := Nat.ceil_lt_add_one (mul_nonneg hB (zero_le_one.trans hx))
    linarith
  have c := bound r R N core ⌈B*P⌉₊ ⌈B*L⌉₊ hr hR batch teams cCap rowCap (ceil P pp) (ceil L lp)
  apply le_trans _ c
  have u := Nat.le_ceil (B*P)
  have v := Nat.le_ceil (B*L)
  change (total:ℝ) ≤ core+B*(P+L) at cost
  exact_mod_cast (show (total:ℝ) ≤ (core:ℝ)+(⌈B*P⌉₊:ℝ)+(⌈B*L⌉₊:ℝ) by linarith only [cost,u,v])

/-- Native allowances summed above fit the physical tick limit. The bound
on the geometry input counts concerns its gate/bit size; the time for the
physical interpreter is derived here. The dense count is bounded by
`eventually_readerRectangle` on the stretched §11 chart. -/
theorem eventually_completeAllowance (a D e bits B C fixed F H : ℕ) (ha : 1 ≤ a) (hD : 1 ≤ D)
    {α ξ τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (small : α*a < 1/10^6) (alphaCap : α ≤ 1/1000)
    (hξ : 0 < ξ) (hξ' : ξ < 1/25) (G K : ℕ) (hG : 1 ≤ G) (hK : 1 ≤ K)
    (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
      ∀ (r R V z w g k u o b p d entries cells bundles core dense powers : ℕ)
        (l : LabelIndex.Layout) (mem : ℕ → ℕ) (groups : GroupWeights.Layout) (t : TeamNative.Layout) (header : HeaderDecode.Layout),
      let M := max (G^epochs τ n) (teams α τ K n)
      let Z := Routing.labelCount a α n
      let X := exterior ξ r n
      1 ≤ r → 1 ≤ R → (r:ℝ) ≤ 2^((n:ℝ)^ω) → (R:ℝ) ≤ (n:ℝ)^(2*α) → R ≤ M →
      (V:ℝ) ≤ C*r*(n:ℝ)^(9/10:ℝ) → 1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1) →
      l.labels=Z → l.labels=z+1 → groups.cells=l.cells → t.groups=groups.groups →
      t.r+1 ≤ groups.groups → groups.groups ≤ l.labels → header.d=groups.groups → header.a=a →
      header.cw ≤ w → header.rw ≤ w → 1 ≤ w → w ≤ logWidth r n^D →
      1 ≤ b → k ≤ 4*g → ((g+u+o*b:ℕ):ℝ) ≤ A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^e →
      Total p d ≤ o → entries ≤ R*V → cells ≤ o → bundles ≤ o → powers ≤ r*logWidth r n → dense ≤ r →
      core ≤ 2048*(X+(R+1)^3+(l.deliveryCount+groups.groups.choose 2)+r+1) →
      completeAllowance core (GeometryAdviceRate.ticks k u o b w) fixed R V entries cells bundles
        (descriptorTicks l mem z a groups t) (declarationTicks header (a-1) bits) l.cableCount
        (Z^2+X+1) F H w (2^p+2^d) powers X dense ≤ ticks ξ r n := by
  obtain ⟨ω,hω,clock⟩ := eventually_mixedClock a D ha hα.le small hξ hξ'
  obtain ⟨δ,hδ,geo⟩ := GeometryAdviceRate.eventually_fits e D (α:=α) (by linarith)
  refine ⟨min ω δ,lt_min hω hδ,?_⟩
  intro A hA
  let C₀ : ℝ := 2000000000+fixed+512*(a+bits+1)+2*(F+64*H)
  have pos : 0 ≤ C₀ := by dsimp [C₀]; positivity
  filter_upwards [clock 2 C₀ (by norm_num) pos,geo A 1 hA zero_le_one UniversalMachine.emptyProgram 0 0,
    eventually_scheduleTicks (ξ:=ξ) hα a bits B C D small,MeanChoice.eventually_scanEnvelope hα a small 1 C,
    eventually_ge_atTop 1] with n rounded geometry schedule rectangle hn
  intro r R V z w g k u o b p d entries cells bundles core dense powers l mem groups t header M Z X hr hR batch teamGrowth RM
    Vcap rows ZZ hz gc tg rg gz gd ga cw rw hw word bw gates graph output privateRows cellFit bundleFit source entry coreCap
  have npos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rpos : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have Rpos : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have smaller (v : ℝ) (ok : min ω δ ≤ v) : (r:ℝ) ≤ 2^((n:ℝ)^v) :=
    batch.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le npos ok))
  let P := publicWork a α r n R
  let L := localWork a D α ξ r n R
  let geoT := GeometryAdviceRate.ticks k u o b w
  let desc := descriptorTicks l mem z a groups t
  let decl := declarationTicks header (a-1) bits
  let U := Z^2+X+1
  let Q := logWidth r n^D
  have MCap := LabelIndex.multiplicity_le hn hτ alphaCap hG hK growth fan
  obtain ⟨cd,ch⟩ := schedule r R V M z w l mem groups t header hr hR Vcap MCap rows ZZ hz gc tg rg gz gd ga cw rw word
  change (desc:ℝ) ≤ P at cd
  change (decl:ℝ) ≤ ((512*(a+bits+1):ℕ):ℝ)*L at ch
  have scalar : (w:ℝ) ≤ 1*(logWidth r n:ℝ)^D := by simpa using (Nat.cast_le (α:=ℝ)).mpr word
  have geot := (geometry r g k u o b w hr (smaller δ (min_le_right ..)) bw gates graph scalar).1
  have geomN : geoT ≤ r*width n (95/100:ℝ) := (Nat.le_add_right ..).trans geot
  have rp : (r:ℝ) ≤ r*(n:ℝ)^(19/20:ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_rpow npos (by norm_num : 0≤(19/20:ℝ))) (zero_le_one.trans rpos)
  have pubBase : (r:ℝ)*(n:ℝ)^(19/20:ℝ) ≤ P := by dsimp [P,publicWork]; linarith [show 0 ≤ ((Routing.labelCount a α n:ℝ)+R)^10 by positivity]
  have oneP := rpos.trans (rp.trans pubBase)
  have geomP : (geoT:ℝ) ≤ P := by
    have floor : (width n (95/100:ℝ):ℝ) ≤ (n:ℝ)^(19/20:ℝ) := by
      rw [show (95/100:ℝ)=19/20 by norm_num]; exact Nat.floor_le (by positivity)
    have gN := (Nat.cast_le (α:=ℝ)).mpr geomN
    rw [Nat.cast_mul] at gN
    exact gN.trans ((mul_le_mul_of_nonneg_left floor (Nat.cast_nonneg _)).trans pubBase)
  obtain ⟨geomSlots,out⟩ := geometrySubarrays_le (k:=k) (u:=u) hw bw output
  have slotsP : (((w+1)*(2^p+2^d):ℕ):ℝ) ≤ P := ((Nat.cast_le (α:=ℝ)).mpr geomSlots).trans geomP
  have outP := ((Nat.cast_le (α:=ℝ)).mpr out).trans geomP
  have rv : (R*V:ℕ) ≤ MeanChoice.scanEnvelope 1 V M (Routing.labelCount a α n) := by
    have fit := Nat.mul_le_mul (RM.trans (Nat.le_succ _)) (Nat.le_succ V)
    have pos₁ : 1 ≤ (Routing.labelCount a α n+1)^6 := pow_pos (Nat.zero_lt_succ _) _
    simp only [MeanChoice.scanEnvelope,one_mul]
    rw [Nat.mul_comm (V+1)]
    exact fit.trans (Nat.le_mul_of_pos_right _ pos₁)
  have prodP : ((R*V:ℕ):ℝ) ≤ P := ((Nat.cast_le (α:=ℝ)).mpr rv).trans ((rectangle r V M hr Vcap MCap).le.trans (by
    norm_num1; exact pubBase))
  have dirs := (Nat.cast_le (α:=ℝ)).mpr (directoryWork_le privateRows cellFit bundleFit)
  have cables := (Nat.cast_le (α:=ℝ)).mpr (cableSweep_le l mem z a groups t)
  have Ucap : (U:ℝ) ≤ 2*L := by simpa [U,Z,X,L] using cubeUnits_le_localWork (a:=a) (D:=D) (α:=α) (ξ:=ξ) hn hr hR
  have wp : 1 ≤ Q := Nat.one_le_pow _ _ (GeometryAdviceRate.indexWidths hr hn).1
  have widthBound : w+1 ≤ 2*Q := by change w≤Q at word; omega
  have xL : ((X*Q:ℕ):ℝ) ≤ L := by
    dsimp [Q,L,localWork,X]
    push_cast
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have rX : r ≤ X := Nat.le_mul_of_pos_right r (Nat.le_floor (by simpa using Real.one_le_rpow npos (show 0≤1-ξ by linarith)))
  have powerL : (powers:ℝ) ≤ L := by
    have logQ := Nat.pow_le_pow_right (GeometryAdviceRate.indexWidths hr hn).1 hD
    rw [pow_one] at logQ
    exact ((Nat.cast_le (α:=ℝ)).mpr (source.trans (Nat.mul_le_mul rX logQ))).trans xL
  have wordX : (((w+1)*X:ℕ):ℝ) ≤ 2*L := by
    have bound : (w+1)*X ≤ 2*(X*Q) := by
      simpa [Nat.mul_assoc,Nat.mul_comm X Q] using Nat.mul_le_mul_right X widthBound
    calc
      _ ≤ 2*((X*Q:ℕ):ℝ) := by exact_mod_cast bound
      _ ≤ _ := mul_le_mul_of_nonneg_left xL (by norm_num)
  have denseP := ((Nat.cast_le (α:=ℝ)).mpr entry).trans (rp.trans pubBase)
  have pp := (Nat.cast_le (α:=ℝ)).mpr (Nat.le_mul_of_pos_left (2^p+2^d) (Nat.zero_lt_succ w))
  have pcap := pp.trans slotsP
  have hfix : (fixed:ℝ) ≤ fixed*P := by simpa using mul_le_mul_of_nonneg_left oneP (Nat.cast_nonneg fixed)
  have ncap : ((l.deliveryCount+groups.groups.choose 2:ℕ):ℝ) ≤ 2*P := by
    have data : l.deliveryCount ≤ desc := by dsimp [desc,descriptorTicks]; change _ ≤ _+(41+l.deliveryCount*43+5)+_; omega
    have sq : groups.groups.choose 2 ≤ l.labels^2 := by
      rw [Nat.choose_two_right,pow_two]
      exact (Nat.div_le_self ..).trans (Nat.mul_le_mul gz ((Nat.sub_le ..).trans gz))
    have sqP : (l.labels:ℝ)^2 ≤ P := by
      have zR : (l.labels:ℝ) ≤ (Z:ℝ)+R := by rw [ZZ]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
      have top := (pow_le_pow_left₀ (Nat.cast_nonneg _) zR 2).trans (pow_le_pow_right₀
        (show 1≤(Z:ℝ)+R by linarith [Nat.cast_nonneg (α:=ℝ) Z]) (by decide : 2≤10))
      exact top.trans (by dsimp [P,publicWork,Z]; linarith [show 0 ≤ (r:ℝ)*(n:ℝ)^(19/20:ℝ) by positivity])
    have d' := ((Nat.cast_le (α:=ℝ)).mpr data).trans cd
    have s' := (Nat.cast_le (α:=ℝ)).mpr sq
    push_cast at s' ⊢
    linarith
  apply rounded r R _ core _ hr hR (smaller ω (min_le_left ..)) teamGrowth coreCap ncap
  change (completeAllowance core geoT fixed R V entries cells bundles desc decl l.cableCount U F H w (2^p+2^d) powers X dense:ℝ) ≤
    core+C₀*(P+L)
  unfold completeAllowance
  have lx : 0 ≤ L := by dsimp [L,localWork]; positivity
  have px : 0 ≤ P := zero_le_one.trans oneP
  have scaled f := mul_le_mul_of_nonneg_left Ucap (Nat.cast_nonneg f)
  have addP : 0 ≤ ((F:ℝ)+64*H+512*(a+bits+1))*P := by positivity
  have addL : 0 ≤ (fixed:ℝ)*L := by positivity
  have fU := scaled F
  have hU := scaled H
  dsimp only [C₀]
  push_cast at dirs cables wordX slotsP ch prodP pcap ⊢
  nlinarith only [dirs,cables,wordX,slotsP,ch,prodP,pcap,outP,cd,geomP,denseP,powerL,fU,hU,hfix,oneP,px,lx,addP,addL,
    show 0 ≤ ((F:ℝ)+64*H)*P by positivity]

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointAcceptedTerms

/-! # Accepting preparation and tally fibers of the genuine positive body -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped BigOperators Classical

variable {dim box lanes selectors symbols w teams n : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    {gen : Fragment IO} (S : Fin teams → PositiveTeam id gen n w)

/-- Whether the actual deterministic tally checks return on the prepared cell bank.
This condition precedes any lead-team field computation. -/
def PositiveTeam.tallyReturns (T : PositiveTeam id gen n w) (p : T.Prefix) : Prop :=
  Nonempty (Returns (finishExpansion signedOccurrences) T.pub (install gen n T.routines)
    (cellBank T.pub (install gen n T.routines) p.2.val.2.1 p.2.val.2.2) p.2.val.2.2)

/-- A rejected native tally has no continuation weight. -/
theorem PositiveTeam.readerWeight_reject (T : PositiveTeam id gen n w) (p : T.Prefix)
    (bad : ¬ T.tallyReturns p) : T.readerWeight p = 0 := by
  let mac := install gen n T.routines
  let bank := cellBank T.pub mac p.2.val.2.1 p.2.val.2.2
  let : IsEmpty (Returns (finishExpansion signedOccurrences) T.pub mac bank p.2.val.2.2) :=
    not_nonempty_iff.mp bad
  unfold PositiveTeam.readerWeight tallyValue
  exact Finset.sum_eq_zero fun x _ => isEmptyElim x

variable (joint : ∀ a : (u : Fin teams) → (S u).Prefix,
    JoinedCells (fun u => (S u).pub) (fun u => (S u).postMemory) (fun u => (S u).generated) a)

/-- A joint preparation and all physical private cell bits. Each prefix
already contains its actual local pin guess. -/
abbrev PositiveAssignment := (a : (u : Fin teams) → (S u).Prefix) × (joint a).Private

/-- The physical cell validations and each team's own completed native
subtotal checks are exactly the predicates defining this finite fiber. -/
def positivePass (a : PositiveAssignment S joint) : Prop :=
  (joint a.1).privateWeight a.2 ≠ 0 ∧ ∀ u, (S u).tallyReturns (a.1 u)

/-- The remaining local cell sign times the actual native residue continuation
on all teams. No reduction of the field value is needed to define acceptance. -/
noncomputable def positiveWeight (a : PositiveAssignment S joint) : ℤ :=
  (joint a.1).privateWeight a.2 * ∏ u, (S u).readerWeight (a.1 u)

/-- The product of the bounded, agreeing evaluation bodies is the sum on
true passing native preparations and private cells. Real zero-valued residue
entries remain in the fiber. -/
theorem joint_accepted_sum (hn : 1 ≤ n) :
    (∏ u, boundedValue (signedBody id) (S u).pub (install gen n (S u).routines)
      (S u).bank (S u).memory ((S u).limit-(S u).used) (S u).burst (n^25)) =
      ∑ a : {a : PositiveAssignment S joint // positivePass S joint a}, positiveWeight S joint a.val := by
  refine (joint_positive_program id gen n hn S joint).trans ?_
  simp only [PositiveTeam.prefixWeight_one,Finset.prod_const_one,one_mul]
  refine (Fintype.sum_sigma (fun a : PositiveAssignment S joint => positiveWeight S joint a)).symm.trans ?_
  have no (a : {a : PositiveAssignment S joint // ¬ positivePass S joint a}) :
      positiveWeight S joint a.val = 0 := by
    by_cases z : (joint a.val.1).privateWeight a.val.2 = 0
    · exact mul_eq_zero_of_left z _
    · have failure : ¬ ∀ u, (S u).tallyReturns (a.val.1 u) := fun h => a.property ⟨z,h⟩
      obtain ⟨u,hu⟩ := not_forall.mp failure
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ u) ((S u).readerWeight_reject _ hu))
  have h := Fintype.sum_subtype_add_sum_subtype (positivePass S joint) (positiveWeight S joint)
  simpa only [no,Finset.sum_const_zero,add_zero] using h.symm

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNamedEmit

/-! # The complete native record kernel for an inner shortening node

All pins, clipping and count circuits, shared endpoint fields, old record
rekeying and fresh row writers are fixed by the schedule and node before
the selected children or histogram are known.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.DirectoryCircuit Packing.CellAddressCircuit
open Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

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

/-- Projection of the true old child geometry, before any histogram. -/
def geoPin (z : Fin k × geo i.val) : input := .inl (z.1,.inl (.inl z.2))

/-- The complete shared prepared context used by the record emitters. -/
noncomputable def sourceWith (next : Frame
      ((Fin k × S.Output (path.StatePins last high V E w i.val) (V i.val) w w) ⊕
        Words (ProgramSchemas.Seeds path last high i) e.count w)
      (WithWidths (path.StatePins last high V E w (i.val+1)) (V (i.val+1)) w ⊕ Unit)) : Frame input ctx :=
  Shared.source (O) (geoPin (path := path) (last := last) (high := high) (V := V) (E := E) (w := w) (k := k) i S)
    next

/-- The merged old site rectangle is a literal initial interval of the current physical sites. -/
theorem rawFit {D m old seeds output w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    (rect : output = siteCapacity e old seeds) (fit : output ≤ 2^w) : old ≤ 2^w :=
  (Nat.le_add_right old (seeds*Fintype.card (TemplateSite e))).trans (rect.symm.le.trans fit)

/-- The true old work width or complete staged extent at the flattened child row. -/
noncomputable def oldWord (extent : Bool) : Fin (k*V i.val) → Fin w → ctx :=
  fun row j =>
    let a := finProdFinEquiv.symm row
    Shared.input (.inl (a.1,.inl (.inr (a.2,extent,j))))

/-- The exposed selected populations and the checked histogram digits drive the one fixed pass. -/
noncomputable def operands := selectedPass e (O) (Shared.selected (X := input) (Z := ww (i.val+1)) (rows := k*E i.val) (w := w))
  (fun a u j => Shared.input (.inr (a,u,j))) hm

/-- Every old local record is routed from its genuine child tape and old physical owner key. -/
noncomputable def carry : Frame ctx (FrozenTape.Pins (Fin k × S.Rows) (Fin k × S.Payload) w) :=
  let fit := rawFit e (rect i) (fits i)
  carryFrame ((Nat.le_mul_of_pos_left _ hk).trans fit) fit (fun z => Shared.input (.inl (z.1,.inr z.2)))

/-- The old widths are masked by measured occupancy and the fixed ports use their true grouped headers. -/
noncomputable def oldFields : Fields (k*V i.val) (k*E i.val) (Parallel.nestedCapacity k np (i.val+1)) 1 w 0 w ctx := OldFields.fields
  (mapColumns (Shared.operand (X := input) (Z := ww (i.val+1))) (O).col)
  (rawFit e (rect i) (fits i)) (ports).host (ports).width

/-- Select the actually returned geometry or the shared constant bit. -/
def resultPin : ((geo (i.val+1)) ⊕ Bool) → ctx := Sum.elim (Shared.widths ∘ Sum.inl) Shared.literal

/-- Successor incidence fields in the exact fixed site/cable rectangles. -/
noncomputable def newFields : Fields (siteCapacity e (k*V i.val) (Fintype.card (A i)))
    (edgeCapacity e (k*E i.val) (Fintype.card (A i))) (Parallel.nestedCapacity k np (i.val+1)) 1 w 0 w ctx :=
  let pin := fun z : Shortening.PublicEndpoints.Inputs
    (Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (path.asPath.depth last high (i.val+1)+1) ⊕ ↥(path.catalog (i.val+1)))
    (V (i.val+1)) (E (i.val+1)) w w => (Sum.inr (Sum.inr z) : geo (i.val+1))
  @Ports.sharedResultFields (Parallel.nestedCapacity k np (i.val+1)) (V (i.val+1)) (E (i.val+1))
    (siteCapacity e (k*V i.val) (Fintype.card (A i))) (edgeCapacity e (k*E i.val) (Fintype.card (A i))) w
    (Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (path.asPath.depth last high (i.val+1)+1) ⊕ ↥(path.catalog (i.val+1)))
    (geo (i.val+1)) ctx ports (fits i) pin (rect i) (edgeRect i) (resultPin r i S)

/-- Actual output-present wire for each slot of the static sewn cable rectangle. -/
noncomputable def newOccupied (a : Fin (edgeCapacity e (k*E i.val) (Fintype.card (A i)))) : ctx :=
  let row : Fin (E (i.val+1)) := Fin.cast (edgeRect i).symm a
  let pin : geo (i.val+1) := Sum.inl row
  let get : ((geo (i.val+1)) ⊕ Bool) → ctx := resultPin r i S
  get (Sum.inl pin)

/-- Static membership of a grouped exterior port in the occupied physical directory. -/
noncomputable def portUsed (u : Fin (Parallel.nestedCapacity k np (i.val+1))) :=
  decide (u ∈ Set.range (Parallel.nestedPorts k leaf (i.val+1)))

/-- Select the scheduled output coordinates using the native frame's existing finite enumeration. -/
noncomputable def keepPins {I Old New : Type} {fi : Fintype I} {fo : Fintype Old} [fn : Fintype New]
    (f : @Frame I Old fi fo) (wire : New → Old) : @Frame I New fi fn := @Frame.select I Old New fi fo fn f wire

/-- The four actual chronological record writers operating on one prepared assignment. -/
noncomputable def emit : Frame ctx (FrozenTape.Pins
    (ProgramSchemas.innerRound path last high k E np w i S).Rows (ProgramSchemas.innerRound path last high k E np w i S).Payload w) :=
  let raw := FrozenTape.Node.frame (D := D) (m := m) (s := k*V i.val) (old := k*E i.val) (n := Fintype.card (A i))
    (np := Parallel.nestedCapacity k np (i.val+1)) (C := 1) (C' := siteCapacity e (k*V i.val) (Fintype.card (A i)))
    (d := w) (d' := w) (k := 0) (k' := w) (w := w) («A» := A i) (σ := ctx)
    (R := Fin k × S.Rows) (B := Fin k × S.Payload) e (0,false) hm (r.directorySeed i).toEmbedding (carry r i S rect fits)
    (oldFields r i S header rect fits) (Views.literalFields (newFields r i S header rect edgeRect fits) Shared.literal)
    (operands r i S hm).cut (operands r i S hm).counts (oldWord r i S false) (oldWord r i S true)
    (Shared.selected ∘ (O).col.occupied) (portUsed (k := k) i leaf) (newOccupied r i S edgeRect)
  keepPins raw (fun z => z)


/-- Full checked inner step, including every saved public geometry/work bit, all frozen
record bits and the very same bank acceptance flag. -/
noncomputable def nodeWith (next : Frame
      ((Fin k × S.Output (path.StatePins last high V E w i.val) (V i.val) w w) ⊕
        Words (ProgramSchemas.Seeds path last high i) e.count w)
      (WithWidths (path.StatePins last high V E w (i.val+1)) (V (i.val+1)) w ⊕ Unit)) : Frame input
    ((ProgramSchemas.innerRound path last high k E np w i S).Output (geo (i.val+1)) (V (i.val+1)) w w ⊕ Unit) :=
  Shared.install (O) (geoPin (path := path) (last := last) (high := high) (V := V) (E := E) (w := w) (k := k) i S)
    next (emit r i S header leaf rect edgeRect fits hm)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenTreeWork

/-! # Gate budget for the complete tree of immutable command writers

The old-source mask and the selected tape writer run beside the real
width-augmented successor. All previous records use the actual selected
format's row count. The total estimate charges every occurrence of these
frames in the rooted tree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Epoch Shortening Shortening.PublicCapacity Shortening.StaticRows
open Shortening.PublicDenseReceipt PackedHistoryCircuit PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal TeamScales Filter CellAddressCircuit VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

omit [NeZero D] in
/-- The old presence mask, two literals, and the immutable writer fit one public
rectangle bound. Geometry and its width extension are charged separately by
the sizes of the two source frames appearing in this very circuit. -/
theorem Shared.install_rowWork {M V L C p : ℕ} (shape : Shape) (rows : M ≤ shape.edges) (hL : 1≤L)
    {Input MeasuredInput A Widths Tape : Type} [Fintype Input] [Fintype MeasuredInput] [Fintype Widths] [Fintype Tape]
    (O : Operands MeasuredInput A D M (60*L)) (fromGeo : MeasuredInput → Input) (next : Frame Input (Widths ⊕ Unit))
    (emit : Frame (Shared.Context Input O.Pin Widths M (60*L)) Tape) (bound : emit.size ≤ rowWork C V L p shape) :
    (Shared.install O fromGeo next emit).size ≤ O.frame.size+next.size+rowWork (C+186) V L (max 1 p) shape := by
  let v := shape.volume V
  have v₁ : 1 ≤ v := by unfold v Shape.volume; omega
  have e' : M ≤ v := rows.trans (by unfold v Shape.volume; omega)
  have unit : 1 ≤ v*L := Nat.mul_pos v₁ hL
  have mask : (M*(60*L)+2)*3 ≤ 186*v*L := by nlinarith only [unit,Nat.mul_le_mul_right L e']
  have h₁ : L ≤ L^(max 1 p) := by simpa only [pow_one] using Nat.pow_le_pow_right hL (le_max_left 1 p)
  have hp := Nat.pow_le_pow_right hL (le_max_right 1 p)
  have both : (M*(60*L)+2)*3 + emit.size ≤ rowWork (C+186) V L (max 1 p) shape :=
    (Nat.add_le_add mask bound).trans ((Nat.add_le_add (Nat.mul_le_mul_left (186*v) h₁)
      (Nat.mul_le_mul_left (C*v) hp)).trans_eq (by unfold rowWork; dsimp only [v]; ring))
  have total := Shared.install_size O fromGeo next emit
  omega

/-- Price the selected writer on any prior format that fits the scheduled
row slots, with the actual seed and port types carried through their
cardinality equalities. -/
theorem NodeWork.on_rows {hm : 0 < m} {start baseRows t L C p : ℕ} {i : Fin S.rounds}
    (prior : Format) (rows : Fintype.card prior.Rows ≤ priorSlots S start baseRows t i)
    (bound : NodeWork S hm start t i baseRows L C p) :
    let old := (before S start t i).parallel S.fanIn
    let w := 60*L
    let lev := stageLevel S start t (i.val+1)
    ∀ {I A σ : Type} [Fintype I] [Fintype A] [Fintype σ] (O : Operands I A D old.edges w),
      O.keyBits = operandBits D (S.source.pattern i).bins.Bin lev →
      ∀ (selectPin : O.Pin → σ) (guess : A → Fin e.count → Fin w → σ),
      let pass := selectedPass e O selectPin guess hm
      ∀ {s np : ℕ}, s = seedCount S start t i → np = portSlots S start t (i.val+1) →
        ∀ (seed : A ≃ Fin s) (oldRoom : (before S start t i).sites ≤ 2^w) (newRoom : old.sites ≤ 2^w)
        (childPin : Fin S.fanIn × Pins prior.Rows prior.Payload w → σ)
        {cells cells' cw cw' : ℕ} (oldF : Fields old.sites old.edges np cells w cw w σ)
        (newF : Fields (siteCapacity e old.sites s) (edgeCapacity e old.edges s) np cells' w cw' w σ)
        (work extent : Fin old.sites → Fin w → σ) (occupied : Fin old.edges → σ) (ports : Fin np → Bool)
        (successor : Fin (edgeCapacity e old.edges s) → σ),
          (Node.frame e (0,false) hm seed.toEmbedding (carryFrame oldRoom newRoom childPin)
            oldF newF pass.cut pass.counts work extent occupied ports successor).size ≤
            rowWork C (CoverScale.sites (Cube D) start) L p old := by
  intro old w lev I A σ _ _ _ O key selectPin guess pass s np seedSize numPorts
  subst s; subst np
  intro seed oldRoom newRoom childPin cells cells' cw cw' oldF newF work extent occupied ports successor
  exact bound I A σ O key selectPin guess prior.Rows prior.Payload
    rows
    oldRoom newRoom childPin seed oldF newF work extent occupied ports successor

/-- Apply the budget to the actual carried schema and true scheduled seed and
port cardinalities, allowing the address types to use their physical names. -/
theorem NodeWork.on_format {hm : 0 < m} {start t T L C p : ℕ} {i : Fin S.rounds}
    (base : Format) (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T)
    (bound : NodeWork S hm start t i (Fintype.card base.Rows) L C p) :
    let old := (before S start t i).parallel S.fanIn
    let w := 60*L
    let prior := ProgramSchemas.stage S start w base t i
    let lev := stageLevel S start t (i.val+1)
    ∀ {I A σ : Type} [Fintype I] [Fintype A] [Fintype σ] (O : Operands I A D old.edges w),
      O.keyBits = operandBits D (S.source.pattern i).bins.Bin lev →
      ∀ (selectPin : O.Pin → σ) (guess : A → Fin e.count → Fin w → σ),
      let pass := selectedPass e O selectPin guess hm
      ∀ {s np : ℕ}, s = seedCount S start t i → np = portSlots S start t (i.val+1) →
        ∀ (seed : A ≃ Fin s) (oldRoom : (before S start t i).sites ≤ 2^w) (newRoom : old.sites ≤ 2^w)
        (childPin : Fin S.fanIn × Pins prior.Rows prior.Payload w → σ)
        {cells cells' cw cw' : ℕ} (oldF : Fields old.sites old.edges np cells w cw w σ)
        (newF : Fields (siteCapacity e old.sites s) (edgeCapacity e old.edges s) np cells' w cw' w σ)
        (work extent : Fin old.sites → Fin w → σ) (occupied : Fin old.edges → σ) (ports : Fin np → Bool)
        (successor : Fin (edgeCapacity e old.edges s) → σ),
          (Node.frame e (0,false) hm seed.toEmbedding (carryFrame oldRoom newRoom childPin)
            oldF newF pass.cut pass.counts work extent occupied ports successor).size ≤
            rowWork C (CoverScale.sites (Cube D) start) L p old := by
  exact NodeWork.on_rows S (ProgramSchemas.stage S start (60*L) base t i)
    (ProgramSchemas.stage_slots S start (60*L) base deep ht i i.isLt.le).le bound

/-- The sum of the actual per-node ceilings, including the old presence mask,
is strictly below the paper's public-work exponent. The same fixed constants
bound the physical node circuits for every reached level and base format. -/
theorem eventually_frozen_tree_work {a x : ℕ} (hm : 0 < m) (s : EpochScales S a x) (C₀ : ℕ) :
    ∃ C p : ℕ, ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let start := CoverScale.initialDepth (Cube D) r n
      let T := epochs s.τ n
      let V := CoverScale.sites (Cube D) start
      let L := logWidth r n
      (∀ base ≤ C₀*physicalRows (bottom (D := D) start), ∀ t < T, ∀ i : Fin S.rounds, NodeWork S hm start t i base L C p) ∧
      (treeWork S.fanIn S.rounds T (fun t i => rowWork (C+186) V L (max 1 p) ((before S start t i).parallel S.fanIn)):ℝ)
        < r*(n:ℝ)^(915/1000:ℝ) := by
  obtain ⟨C,p,localWork⟩ := eventually_frozen_node_work S hm s C₀
  obtain ⟨ω,hω,tree⟩ := eventually_treeWork S s (C+186) (max 1 p)
  refine ⟨C,p,ω,hω,?_⟩
  filter_upwards [localWork,tree,eventually_ranges S s (fun _ => 0) (fun _ => 0)] with n local' total ranges
  intro r hr hrmax start T V L
  exact ⟨local' r hr,total r hr hrmax (ranges r hr).1 _ (fun _ _ => le_rfl)⟩

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end
