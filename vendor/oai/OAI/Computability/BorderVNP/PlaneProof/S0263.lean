module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0252
public import OAI.Computability.BorderVNP.PlaneProof.S0174
public import OAI.Computability.BorderVNP.PlaneProof.S0084

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteProcessorLoopClose

/-! # The field product at the physical halt or handoff of a charged chunk -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamSiteEvents SupplyRun TeamPrivateFragment
open BurstRAM (Word)
open RAMSerialization (WordRecord)
open TeamRAM (Event)

variable {Q Γ : Type} {p r k a m g w H : ℕ} {F : Type*} [Field F] [Fintype F] {hw : 2 ≤ w+1}

/-- A complete guarded chunk carries its field product into the physical close or
handoff, on the actual chronological record bank and with its original clock. -/
theorem close_complete (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (fuel : ℕ) {s last : TeamOpcode.State w p r} {c fin : Window w} {es : List (Event w)}
    (chunk : Chunk (P.fetch pub (macros lib fuel)) s c es last fin) (live : Option (Fin p)) (closed : Closed P pub last fin live)
    (sg : Option Bool) (acc : F) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g))) (suffix : List Bool)
    (safe : c.Safe) (clock : base ∘ Port.clock = c.bank pub s) (work : Work.Ready hw H rs base) (space : rs.length+2*c.block.val ≤ 4*H) :
    let endAcc := acc*foldEvents P pub lib fuel (eventAdjustment lib weights fuel) s es
    ∃ n b, n ≤ Work.chunkBudget w m g fuel es+Work.closeBudget w ∧
      StackRuns (replay (loopCode P lib weights)) n
        ((.clock sg (.enter s.pc),Fintype.equivFin F acc),chunkBits es++suffix) base
        ((.close (chunkSign sg es) live,Fintype.equivFin F endAcc),suffix) b ∧
      Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) b ∧ b ∘ Port.clock = fin.bank pub last := by
  intro endAcc
  obtain ⟨n,b,hn,path,ready,hclock,_⟩ := chunk_run P lib fuel weights pub chunk sg acc rs base suffix safe clock work space
  obtain ⟨t,ht,guard⟩ := clock_run P lib weights (chunkSign sg es) endAcc pub last fin.block fin.global fin.elapsed fin.cap
    (chunk.clock safe).2.2.1 b hclock suffix
  change StackRuns (replay (loopCode P lib weights)) _ _ _
    ((.clock (chunkSign sg es) (.exit (exit P pub last fin)),Fintype.equivFin F endAcc),suffix)
    (installStacks Port.clock b (outputBank P pub last fin)) at guard
  have noCall : ∀ o, exit P pub last fin ≠ .callback o := by
    rcases closed with ⟨_,h⟩ | ⟨_,h⟩ <;> simp [h]
  rw [noncallback_bank P pub last fin noCall,installStacks_eq (fun _ _ he => Port.clock.inj he) b _ (congrFun hclock)] at guard
  have finalStep : StackRuns (replay (loopCode P lib weights)) 1
      ((.clock (chunkSign sg es) (.exit (exit P pub last fin)),Fintype.equivFin F endAcc),suffix) b
      ((.close (chunkSign sg es) live,Fintype.equivFin F endAcc),suffix) b := by
    rcases closed with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> rw [h] <;> apply StackRuns.cons _ (StackRuns.nil ..) <;>
      exact .goto (by simp [replay,loopCode,FieldStack.productCode,Loop.code,loopFactor,StackOp.rename])
  exact ⟨_,_,by unfold Work.closeBudget; omega,(path.trans guard).trans finalStep,ready,hclock⟩

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamProcessorUniform

/-!
# One admissible exponent for every quantitative team-simulation condition

Fix the word power and all logarithmic degrees first. Choose a single positive
exponent for the real team count which simultaneously pays for the actual
interior wiring in little-o scale, the processor's whole measured computation,
and the requested logarithmic overhead allowance.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open TeamScales Wires Filter

private theorem eventually_port_ratio (D : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (hsmall : ξ < 3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ reg c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams →
      (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
      let w := logWidth teams n^D
      c*innerWidth teams reg w (sortExponent (block ξ n)) (w+1) ≤ n := by
  obtain ⟨ω,hω,cap⟩ := eventually_sorting_links (D+2) hξ
  refine ⟨ω,hω,fun reg c => ?_⟩
  filter_upwards [cap (c*(2*reg+686)),eventually_ge_atTop 1] with n hc hn
  intro teams ht bound w
  have H : 0 < block ξ n := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n : ℝ))
      (show 0 ≤ 1-ξ/3 by linarith)
  exact (Nat.mul_le_mul_left c (innerWidth_bound ht hn H reg D)).trans
    (by simpa only [Nat.mul_assoc] using hc teams ht bound)

/-- Uniform quantitative installation at the full processor range of §§7.1–7.2.
The logarithmic allowance `γ` can be `Δ/100`. The arbitrary constant multiple
in the second conjunct expresses the physical per-site interior port count as
`o(n)` uniformly in the team size. The third conjunct constructs the actual
word/register/clock geometry and verifies the physical path clock. -/
theorem uniform_installation (D logDegree : ℕ) {α ξ γ : ℝ} (hα : α < 3)
    (hξ : 0 < ξ) (hsmall : ξ < 3/2) (horder : ξ ≤ α) (hγ : 0 < γ) :
    ∃ ω : ℝ, 0 < ω ∧
      (∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
        (logWidth teams n : ℝ)^logDegree ≤ (n : ℝ)^γ) ∧
      (∀ reg c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
        let w := logWidth teams n^(D+1)
        c*innerWidth teams reg w (sortExponent (block ξ n)) (w+1) ≤ n) ∧
      (∀ {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
        (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g),
        ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
        ∀ other : ℕ, ∃ geo : SiteGeometry P lib α ξ teams n other (logWidth teams n^(D+1))
          (sortExponent (block ξ n)), geo.measured) := by
  obtain ⟨u,hu,logs⟩ := exists_polylog_budget logDegree hγ
  obtain ⟨v,hv,ports⟩ := eventually_port_ratio (D+1) hξ (by linarith)
  obtain ⟨z,hz,measured⟩ := eventually_measured_sites D hα hξ hsmall horder
  let ω := min u (min v z)
  refine ⟨ω,lt_min hu (lt_min hv hz),?_,?_,?_⟩
  · filter_upwards [logs,eventually_ge_atTop 1] with n cap hn
    intro teams ht bound
    exact cap teams ht (admissible_smaller hn (min_le_left ..) bound)
  · intro reg c
    filter_upwards [ports reg c,eventually_ge_atTop 1] with n cap hn
    intro teams ht bound
    exact cap teams ht (admissible_smaller hn ((min_le_right ..).trans (min_le_left ..)) bound)
  · intro pc reg k routines m g Q Γ inst P lib
    filter_upwards [measured P lib,eventually_ge_atTop 1] with n cap hn
    intro teams ht bound
    exact cap teams ht (admissible_smaller hn ((min_le_right ..).trans (min_le_right ..)) bound)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyOperandArray

/-! # Native array stores for the count and use operand directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.BurstRAM RoutingISA DiagonalTallyPacketEmit

/-- Store the computed value at the next physical array index and advance. -/
def save : Code := .block [.binary .add 54 42 40,.store 54 50,.binary .add 40 40 43]

/-- Each expression reads the physical row index in register 40 and returns register 50. -/
def array (expr : Code) : Code := .whileLt 40 41 (.seq expr save)

private structure State (orig : Reg → ℕ) (mem : ℕ → ℕ) (output : ℕ → ℕ)
    (dst len i : ℕ) (z : NatState) : Prop where
  low : ∀ j : Reg, j.val<40 → z.reg j=orig j
  cursor : z.reg 40=i
  bound : z.reg 41=len
  dest : z.reg 42=dst
  unit : z.reg 43=1
  image : z.mem=written dst output mem i

/-- Every initialized array entry is written by an actual native store. The original
state is otherwise unrestricted, including old contents of the destination interval. -/
theorem array_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (expr : Code) (output : ℕ → ℕ) (dst len : ℕ)
    (hp : expr.protects 44=true) (h0 : (s 40).val=0) (hn : (s 41).val=len)
    (hd : (s 42).val=dst) (hu : (s 43).val=1) (hroom : dst+len<2^w)
    (value : ∀ (i : ℕ), i<len → ∀ z : NatState,
      (∀ j : Reg, j.val<40 → z.reg j=(s j).val) → z.reg 40=i → z.reg 43=1 →
      expr.safeReadOnly w (readings pub) z.mem z.reg ∧
        expr.evalNat (readings pub) z.mem z.reg 50=output i) :
    ∃ es t mt, Runs pub mac (array expr) s m es t mt ∧
      traceCost es ≤ len*(expr.slots+save.slots+1)+1 ∧
      readings mt=written dst output (readings m) len ∧
      (∀ j : Reg, j.val<40 → t j=s j) := by
  let P := State (readings s) (readings m) output dst len
  have step (i : ℕ) (hi : i<len) (u : Bank w) (mu : Memory w) (hs : P i (.ofWords u mu)) :
      BoundedRun pub mac (.seq expr save) u mu (expr.slots+save.slots) (P (i+1)) := by
    let z := NatState.ofWords u mu
    change P i z at hs
    obtain ⟨lo,ci,bn,de,un,mi⟩ := hs
    obtain ⟨safe,val⟩ := value i hi z lo ci un
    obtain ⟨a,u₁,r₁,c₁,e₁⟩ := expr.runReadOnly pub mac mu u safe
    let z₁ := NatState.ofWords u₁ mu
    have stable (j : Reg) (hj : j.val<44) : z₁.reg j=z.reg j :=
      (congrFun e₁ j).trans (expr.evalNat_protected _ _ _ hp _ hj)
    have ci₁ := (stable 40 (by decide)).trans ci
    have bn₁ := (stable 41 (by decide)).trans bn
    have de₁ := (stable 42 (by decide)).trans de
    have un₁ := (stable 43 (by decide)).trans un
    have val₁ : z₁.reg 50=output i := (congrFun e₁ 50).trans val
    have safe₁ : save.fixedSafe w (readings pub) z₁ := by
      simp [save,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
        Function.update,addressOpFits,ci₁,de₁,un₁]; omega
    obtain ⟨b,y,my,r₂,c₂,e₂⟩ := save.runFixed pub mac u₁ mu safe₁
    refine ⟨_,y,my,r₁.seq r₂,?_,?_⟩
    · rw [show traceCost (a++b)=traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]; omega
    · rw [e₂]
      change P (i+1) (save.fixedEval (readings pub) z₁)
      constructor
      case low =>
        intro j hj
        have h40 : j≠40 := by rintro rfl; exact (by decide : ¬ (40 : Reg).val<40) hj
        have h54 : j≠54 := by rintro rfl; exact (by decide : ¬ (54 : Reg).val<40) hj
        simpa [save,Code.block,Code.fixedEval,Code.evalNat,Function.update,h40,h54] using
          (stable j (by omega)).trans (lo j hj)
      case image =>
        have mem₁ : z₁.mem=written dst output (readings m) i := mi
        simp [save,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,ci₁,de₁,val₁,
          mem₁,written_step]
      all_goals simp [save,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,ci₁,bn₁,de₁,un₁]
  have init : P 0 (.ofWords s m) := ⟨fun _ _ => rfl,h0,hn,hd,hu,by funext j; simp [written,NatState.ofWords]⟩
  obtain ⟨es,t,mt,r,hcost,endState⟩ := run_counted_loop pub mac 40 41 (.seq expr save)
    len (expr.slots+save.slots) P (fun _ _ h => ⟨h.cursor,h.bound⟩) step 0 (by omega) s m init
  exact ⟨es,t,mt,r,by simpa using hcost,endState.image,fun j hj => Fin.ext (endState.low j hj)⟩

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyPacketEmitRef

/-! # Native computation of each packet-relative address -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacketEmit

open VPVNP.BurstRAM RoutingISA

variable {w : ℕ}

private theorem read_preserves_state (c : Code) (pub : Arg → Word w) (m : Memory w)
    (s t : Bank w) (f : Frame) (i : ℕ) (state : State f i (.ofWords s m))
    (hc : c.protects 16 = true) (he : readings t = c.evalNat (readings pub) (readings m) (readings s)) :
    State f i (.ofWords t m) := by
  have hr (r : Reg) (h : r.val<16) : readings t r = readings s r := by
    rw [he,c.evalNat_protected _ _ _ hc r h]
  apply state.preserve (fun r h => hr r (by omega))
  exact (hr 15 (by decide)).trans state.cursor

private theorem select_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (orig : ℕ → ℕ) (i : ℕ) (hi : i<f.count*f.width)
    (fit : f.Fits orig w (pub 0).val) (state : State f i (.ofWords s m))
    (unchanged : ∀ a < f.descriptors, readings m a = orig a) :
    ∃ es t, Runs pub mac selectRef s m es t m ∧ traceCost es ≤ selectRef.slots ∧
      State f i (.ofWords t m) ∧ readings t 18 = orig (f.triples+3*(i/f.width)) ∧
      readings t 21 = orig (f.recipeAddr orig (i/f.width) (i%f.width)) := by
  have initial := state
  obtain ⟨_,h1,_,h3,_,h5,h6,_,_,_,_,h11,h12,_,_,h15⟩ := state
  change readings s 1 = _ at h1
  change readings s 3 = _ at h3
  change readings s 5 = _ at h5
  change readings s 6 = _ at h6
  change readings s 11 = _ at h11
  change readings s 12 = _ at h12
  change readings s 15 = _ at h15
  have hw : 0<f.width := by by_contra! h; rw [show f.width=0 by omega,Nat.mul_zero] at hi; omega
  have hrow : i/f.width<f.count := (Nat.div_lt_iff_lt_mul hw).mpr hi
  have hdigit := Nat.mod_lt i hw
  have htr := fit.triplesBefore
  have hdir := fit.outputs
  have hroom := fit.room
  have hBase := unchanged (f.triples+3*(i/f.width)) (by omega)
  have hSel := unchanged (f.triples+3*(i/f.width)+1) (by omega)
  have hVert := unchanged (f.triples+3*(i/f.width)+2) (by omega)
  have hRecipe := fit.recipesBefore (i/f.width) hrow (i%f.width) hdigit
  have hCode := unchanged _ hRecipe
  have hSlice := fit.slice (i/f.width) hrow
  unfold Frame.recipeAddr at hRecipe hCode
  have safe : selectRef.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [selectRef,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOp,addressOpFits,
      h1,h3,h5,h6,h11,h12,h15,hSel,hVert,hw]
    omega
  obtain ⟨es,t,r,hc,ht⟩ := Code.runReadOnly selectRef pub mac m s safe
  refine ⟨es,t,r,hc,read_preserves_state selectRef pub m s t f i initial (by decide) ht,?_⟩
  rw [ht]
  simp [selectRef,Code.block,Code.evalNat,Function.update,addressOp,h1,h3,h5,h6,h11,h12,h15,
    hBase,hSel,hVert,hCode,Frame.recipeAddr]

private theorem resolve_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (i base code : ℕ) (state : State f i (.ofWords s m))
    (h18 : readings s 18 = base) (h21 : readings s 21 = code)
    (hfit : f.resolve base code < 2^w) :
    ∃ es t, Runs pub mac resolveRef s m es t m ∧ traceCost es ≤ resolveRef.slots ∧
      State f i (.ofWords t m) ∧ readings t 22 = f.resolve base code := by
  have h0 : readings s 0 = 0 := state.zeroEq
  have h1 : readings s 1 = 1 := state.oneEq
  have h2 : readings s 2 = 2 := state.twoEq
  have h9 : readings s 9 = f.zeroAddr := state.zeroAddr
  have h10 : readings s 10 = f.oneAddr := state.oneAddr
  have spec : resolveRef.safeReadOnly w (readings pub) (readings m) (readings s) ∧
      resolveRef.evalNat (readings pub) (readings m) (readings s) 22 = f.resolve base code := by
    by_cases hz : code=0 <;> by_cases ho : code=1 <;>
      simp_all [resolveRef,Code.safeReadOnly,Code.evalNat,Frame.resolve,Function.update,addressOpFits,addressOp]
    omega
  obtain ⟨es,t,r,hc,ht⟩ := Code.runReadOnly resolveRef pub mac m s spec.1
  exact ⟨es,t,r,hc,read_preserves_state resolveRef pub m s t f i state (by decide) ht,
    (congrFun ht 22).trans spec.2⟩

/-- Fetch and relocate the current digit's reference, and write that word into the
generated vector. The earlier prefix and each protected register survive. -/
theorem refStep_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (orig previous : ℕ → ℕ) (i : ℕ) (hi : i<f.count*f.width)
    (fit : f.Fits orig w (pub 0).val) (state : State f i (.ofWords s m))
    (unchanged : ∀ a < f.descriptors, readings m a = orig a)
    (mem : readings m = written f.refs (f.refValue orig) previous i) :
    BoundedRun pub mac refStep s m refStep.slots (fun z => State f (i+1) z ∧
      z.mem = written f.refs (f.refValue orig) previous (i+1)) := by
  obtain ⟨a,t,ra,ha,ht,t18,t21⟩ := select_runs pub mac s m f orig i hi fit state unchanged
  obtain ⟨b,u,rb,hb,hu,u22⟩ := resolve_runs pub mac t m f i _ _ ht t18 t21 (fit.digit i hi)
  change readings u 22 = f.refValue orig i at u22
  let z := NatState.ofWords u m
  change State f i z at hu
  have h1 := hu.oneEq
  have h7 := hu.refs
  have h15 := hu.cursor
  change z.reg 22 = _ at u22
  have room := fit.room
  have safe : storeRef.fixedSafe w (readings pub) z := by
    simp [storeRef,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,Function.update,
      addressOp,addressOpFits,h7,h15,h1]; omega
  obtain ⟨c,y,my,rc,hc,eq⟩ := storeRef.runFixed pub mac u m safe
  refine ⟨_,y,my,ra.seq (rb.seq rc),?_,?_⟩
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+traceCost c) ≤ selectRef.slots+(resolveRef.slots+storeRef.slots)
    omega
  · rw [eq]
    change State f (i+1) (storeRef.fixedEval (readings pub) z) ∧
      (storeRef.fixedEval (readings pub) z).mem = _
    constructor
    · apply hu.preserve (Code.fixedEval_protected _ _ _ (show storeRef.protects 15 = true by decide))
      simp [storeRef,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,h15,h1]
    · change z.mem = written f.refs (f.refValue orig) previous i at mem
      simp [storeRef,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,h7,h15,u22]
      rw [mem,written_step]

end DiagonalTallyPacketEmit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAHeaderDecodeStep

/-! # Exact native upper-field and padding iterations of the public declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open VPVNP.BurstRAM Cube.DeclarationBits Cube.SelectorRead Finset

private def core (j : Reg) : Prop := j=20 ∨ j=21 ∨ j=22 ∨ j=25 ∨ j=28 ∨ j=29 ∨
  j=30 ∨ j=31 ∨ j=32 ∨ j=33 ∨ j=34

private theorem staticKeep {l : Layout} {r t : Reg → ℕ} (old : Static l r)
    (keep : ∀ j, core j → t j = r j) : Static l t := by
  obtain ⟨a,b,c,d,e,f,g,h,i,k,p⟩ := old
  exact ⟨(keep 20 (by simp [core])).trans a,(keep 21 (by simp [core])).trans b,
    (keep 22 (by simp [core])).trans c,(keep 25 (by simp [core])).trans d,
    (keep 28 (by simp [core])).trans e,(keep 29 (by simp [core])).trans f,
    (keep 30 (by simp [core])).trans g,(keep 31 (by simp [core])).trans h,
    (keep 32 (by simp [core])).trans i,(keep 33 (by simp [core])).trans k,
    (keep 34 (by simp [core])).trans p⟩

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Registers ready to store the next dense value; the compact cursor already
points at the following actual field. -/
private structure WriteState (l : Layout) (old : ℕ → ℕ) (k : ℕ) (z : NatState) : Prop where
  fixed : Static l z.reg
  cursor : z.reg 23 = k
  compact : z.reg 24 = l.start (k+1)
  bits : z.reg 41 = l.rw
  bound : z.reg 42 = l.cap+1
  value : z.reg 43 = l.value old k
  memory : z.mem = l.image old k

private theorem classify_run (l : Layout) (old : ℕ → ℕ) (k : ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hk : k < l.entries) (hs : State l old k (.ofWords s m)) :
    BoundedRun pub mac classify s m classify.slots (fun z => State l old k z ∧
      z.reg 36 = k/l.a/l.d ∧ z.reg 37 = k/l.a%l.d) := by
  have hd : 0 < l.d := by
    by_contra! zero
    have eq : l.d = 0 := by omega
    simp [Layout.entries,eq] at hk
  have c : readings s 23 = k := hs.cursor
  have a : readings s 32 = l.a := hs.fixed.a
  have d : readings s 28 = l.d := hs.fixed.d
  have safe : classify.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [classify,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,
      a,d,hd,room.dimension]
  obtain ⟨es,t,r,cost,eq⟩ := classify.runReadOnly pub mac m s safe
  have keep (j : Reg) (ne : j ≠ 35 ∧ j ≠ 36 ∧ j ≠ 37) : readings t j = readings s j := by
    simpa [classify,Code.block,Code.evalNat,ne.1,ne.2.1,ne.2.2] using congrFun eq j
  have low (j : Reg) (h : core j) : readings t j = readings s j := by
    apply keep
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine ⟨es,t,m,r,cost,⟨staticKeep hs.fixed low,(keep 23 (by decide)).trans hs.cursor,
    (keep 24 (by decide)).trans hs.compact,(keep 41 (by decide)).trans hs.bits,
    (keep 42 (by decide)).trans hs.bound,hs.memory⟩,?_,?_⟩
  · simpa (config := {decide := true}) [classify,Code.block,Code.evalNat,addressOp,a,d,c,NatState.ofWords] using congrFun eq 36
  · simpa (config := {decide := true}) [classify,Code.block,Code.evalNat,addressOp,a,d,c,NatState.ofWords] using congrFun eq 37

private theorem write_run (l : Layout) (old : ℕ → ℕ) (k : ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hk : k < l.entries) (hs : WriteState l old k (.ofWords s m)) :
    BoundedRun pub mac writeValue s m writeValue.slots (State l old (k+1)) := by
  let z := NatState.ofWords s m
  have h23 : z.reg 23 = k := hs.cursor
  have h30 : z.reg 30 = l.dense := hs.fixed.dense
  have h25 : z.reg 25 = 1 := hs.fixed.one
  have a : l.dense+k < 2^w := by have := room.denseEnd; omega
  have i : k+1 < 2^w := by have := room.count; omega
  have safe : writeValue.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [writeValue,Code.block,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,Code.evalNat,
      addressOpFits,h23,h25,h30,i,a]
  apply (writeValue.runFixed pub mac s m safe).mono le_rfl
  intro t ht
  rw [ht]
  change State l old (k+1) (writeValue.fixedEval (readings pub) z)
  have kept (j : Reg) (hj : j ≠ 23 ∧ j ≠ 27) : (writeValue.fixedEval (readings pub) z).reg j = z.reg j := by
    simp [writeValue,Code.block,Code.fixedEval,Code.evalNat,hj.1,hj.2]
  have low (j : Reg) (hj : core j) := kept j (by rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have h43 : z.reg 43 = l.value old k := hs.value
  have hm : z.mem = l.image old k := hs.memory
  refine ⟨staticKeep hs.fixed low,?_,(kept 24 (by decide)).trans hs.compact,
    (kept 41 (by decide)).trans hs.bits,(kept 42 (by decide)).trans hs.bound,?_⟩
  · simp (config := {decide := true}) [writeValue,Code.block,Code.fixedEval,Code.evalNat,addressOp,h23,h25]
  · simp (config := {decide := true}) [writeValue,Code.block,Code.fixedEval,Code.evalNat,addressOp,h23,h30,h43,hm,l.image_step]

private theorem branch {x y : Reg} {yes no : Code} {s : Bank w} {m : Memory w} {T : ℕ} {ok : Prop} {P : NatState → Prop}
    (checked : TestRun pub mac (if s x < s y then yes else no) s m T ok P) :
    TestRun pub mac (.ifLt x y yes no) s m (T+1) ok P := by
  refine ⟨fun good => ?_,?_⟩
  · obtain ⟨es,t,mt,r,cost,post⟩ := checked.complete good
    exact ⟨_,t,mt,.ifLt r,show 1+traceCost es ≤ T+1 by omega,post⟩
  · intro es t mt r
    cases r with
    | atom atomic _ _ => cases atomic
    | ifLt sub => exact checked.sound sub

/-- A uniform physical allowance for one dense entry. It bounds both a zero
write to a padding row and a genuine binary field read. -/
def entryCost (rw : ℕ) := classify.slots + (Cube.SelectorRead.init.slots+rw*(Cube.SelectorRead.step.slots+1)+
  1+(requireLt 43 42).slots+1+1) + writeValue.slots

private theorem choose_run (l : Layout) (old : ℕ → ℕ) (k : ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hk : k < l.entries) (hs : State l old k (.ofWords s m))
    (low : readings s 36 = k/l.a/l.d) (high : readings s 37 = k/l.a%l.d) :
    TestRun pub mac fieldValue s m
      (Cube.SelectorRead.init.slots+l.rw*(Cube.SelectorRead.step.slots+1)+1+(requireLt 43 42).slots+1+1)
      (upper l.d l.a k → Cube.SelectorRead.Valid old (l.start k) l.rw (l.cap+1)) (WriteState l old k) := by
  let readCost := Cube.SelectorRead.init.slots+l.rw*(Cube.SelectorRead.step.slots+1)+1+(requireLt 43 42).slots
  have cond : s 37 < s 36 ↔ ¬upper l.d l.a k := by
    change readings s 37 < readings s 36 ↔ ¬_ ≤ _
    rw [high,low]; omega
  change TestRun pub mac (.ifLt 37 36 (.constant 43 0) (.seq reader (.binary .add 24 24 21))) s m
    (readCost+1+1) _ _
  apply branch
  by_cases h : upper l.d l.a k
  · rw [ite_eq_right (fun g => cond.mp g h)]
    have lo : l.source ≤ l.start k := by dsimp [Layout.start,fieldStart]; omega
    have finish : l.start k+l.rw ≤ l.start l.entries := by
      simpa only [l.start_succ k,ite_eq_left h] using l.start_mono (show k+1 ≤ l.entries from hk)
    have roomRead : l.start k+l.rw ≤ 2^w := finish.trans room.stream.le
    have hm : readings m = l.image old k := hs.memory
    have same (j : ℕ) (hj : j < l.rw) : readings m (l.start k+j) = old (l.start k+j) := by
      rw [hm]
      apply room.input old hk.le <;> omega
    have ⟨value,valid⟩ := decoded_congr (readings m) old (l.start k) l.rw (l.cap+1) same
    have rd := reader_run (pub := pub) (mac := mac) s m (l.start k) l.rw (l.cap+1)
      hs.compact hs.bits hs.bound room.small room.rowWidth roomRead
    have bump (t : Bank w) (mt : Memory w) (hr : (NatState.ofWords t mt).mem = readings m ∧
        (NatState.ofWords t mt).reg 43 = (decoded (readings m) (l.start k) l.rw).val ∧
        ∀ j, ¬Scratch j → (NatState.ofWords t mt).reg j = readings s j) :
        TestRun pub mac (.binary .add 24 24 21) t mt 1 True (WriteState l old k) := by
      have keep (j : Reg) (hj : ¬Scratch j) : readings t j = readings s j := hr.2.2 j hj
      have ht24 : readings t 24 = l.start k := (keep 24 (by simp [Scratch])).trans hs.compact
      have ht21 : readings t 21 = l.rw := (keep 21 (by simp [Scratch])).trans hs.fixed.rw
      let c := Code.binary .add 24 24 21
      have safe : c.safeReadOnly w (readings pub) (readings mt) (readings t) := by
        change readings t 24 + readings t 21 < 2^w; rw [ht24,ht21]; exact finish.trans_lt room.stream
      obtain ⟨es,u,r,cost,eq⟩ := c.runReadOnly pub mac mt t safe
      have untouched (j : Reg) (hj : j ≠ 24) : readings u j = readings t j := by simpa [c,Code.evalNat,hj] using congrFun eq j
      have stable (j : Reg) (hj : core j) : readings u j = readings s j := by
        rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact (untouched _ (by decide)).trans (keep _ (by simp [Scratch]))
      have hs43 : readings t 43 = (decoded old (l.start k) l.rw).val := hr.2.1.trans (congrArg Fin.val value)
      have run : BoundedRun pub mac c t mt 1 (WriteState l old k) := by
        refine ⟨es,u,mt,r,cost,staticKeep hs.fixed stable,
          (untouched 23 (by decide)).trans ((keep 23 (by simp [Scratch])).trans hs.cursor),?_,
          (untouched 41 (by decide)).trans ((keep 41 (by simp [Scratch])).trans hs.bits),
          (untouched 42 (by decide)).trans ((keep 42 (by simp [Scratch])).trans hs.bound),?_,hr.1.trans hm⟩
        · simpa [NatState.ofWords,c,Code.evalNat,addressOp,ht24,ht21,l.start_succ,h] using congrFun eq 24
        · simpa only [Layout.value,ite_eq_left h,NatState.ofWords] using (untouched 43 (by decide)).trans hs43
      exact run.asTest rfl
    apply (rd.seq bump).mono le_rfl ?_ (fun _ hp => hp)
    simp only [and_true,h,true_implies,valid]
  · rw [ite_eq_left (cond.mpr h)]
    let c := Code.constant 43 0
    obtain ⟨es,t,r,cost,eq⟩ := c.runReadOnly pub mac m s (show (0 : Word 8).val < 2^w from Nat.two_pow_pos _)
    have keep (j : Reg) (hj : j ≠ 43) : readings t j = readings s j := by simpa [c,Code.evalNat,hj] using congrFun eq j
    have core' (j : Reg) (hj : core j) : readings t j = readings s j := by
      rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact keep _ (by decide)
    have run : BoundedRun pub mac c s m 1 (WriteState l old k) := by
      refine ⟨es,t,m,r,cost,staticKeep hs.fixed core',(keep 23 (by decide)).trans hs.cursor,
        ?_,(keep 41 (by decide)).trans hs.bits,(keep 42 (by decide)).trans hs.bound,?_,hs.memory⟩
      · simpa only [l.start_succ k,ite_eq_right h,Nat.add_zero,NatState.ofWords] using (keep 24 (by decide)).trans hs.compact
      · simpa [c,Code.evalNat,Layout.value,h,NatState.ofWords] using congrFun eq 43
    exact (run.asTest rfl).mono (by omega) (by simp [h]) (fun _ hp => hp)

/-- Every returning dense iteration consumes exactly the prescribed input bits and
stores the prescribed value; malformed upper fields have no returning path. -/
theorem step_test (l : Layout) (old : ℕ → ℕ) (k : ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hk : k < l.entries) (hs : State l old k (.ofWords s m)) :
    TestRun pub mac step s m (entryCost l.rw)
      (upper l.d l.a k → Cube.SelectorRead.Valid old (l.start k) l.rw (l.cap+1))
      (State l old (k+1)) := by
  have first := (classify_run (pub := pub) (mac := mac) l old k s m room hk hs).asTest (by decide)
  apply (first.seq fun t mt hp => (choose_run l old k t mt room hk hp.1 hp.2.1 hp.2.2).seq
    (fun u mu hz => (write_run l old k u mu room hk hz).asTest (by decide))).mono
  · simp [entryCost,Nat.add_assoc]
  · simp
  · exact fun _ hp => hp

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI

end
