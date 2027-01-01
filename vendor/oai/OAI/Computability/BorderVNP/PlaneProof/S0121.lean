module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0112
public import OAI.Computability.BorderVNP.PlaneProof.S0012
public import OAI.Computability.BorderVNP.PlaneProof.S0109
public import OAI.Computability.BorderVNP.PlaneProof.S0105
public import OAI.Computability.BorderVNP.PlaneProof.S0004
public import OAI.Computability.BorderVNP.PlaneProof.S0062
public import OAI.Computability.BorderVNP.PlaneProof.S0113
public import OAI.Computability.BorderVNP.PlaneProof.S0101
public import OAI.Computability.BorderVNP.PlaneProof.S0033

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ResidueBranchDiagonal

/-!
# Contradiction at the completed arithmetic branch

The fixed Frobenius power and distinguished nonzero pin are selected before
the choice of any processor program or input layout. At least one live column
then differs from the assignment evaluator with its extra unit branch. This
is the algebraic contradiction at the end of §11.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Residue ResiduePins ResidueBox Residue.JetRing Branch Module Matrix MvPolynomial IsLocalRing
open scoped BigOperators Matrix Classical

universe u

variable {Pin Wire Proc β E K : Type*} [Fintype Wire] [Fintype Proc] [Fintype β]
  [Field E] [Fintype E] [Field K] [Algebra E K] [Algebra (Polynomial E) K]
  [IsScalarTower E (Polynomial E) K] [Algebra (FractionRing (Polynomial E)) K]
  [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) K]
  (V : ValuationSubring K) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime]
  [CharP V p] [CharP (ResidueField V) p] [Finite (ResidueField V)]
  [CharP E p] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- Every layout and term expansion, chosen after the distinguished pin, is
incompatible with the proposed column identity (11.3) for all live pins. -/
theorem branch_excludes_unit_evaluator (π : V) (hπ : Irreducible π) (t : Kˣ)
    (ht : (t : K) = algebraMap (Polynomial E) K Polynomial.X) (h0 : (t : K) ∈ V.nonunits)
    (k s : ℕ) (e : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (x : Fin (parameterCount (2*(k+1)) k s) → K)
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (g : Fin (parameterCount (2*(k+1)) k s) →
      MvPolynomial (Option (Fin (parameterCount (2*(k+1)) k s))) E)
    (hg : ∀ i, eval₂Hom (algebraMap E K) (fun j => j.elim (t : K) x) (g i) = 0)
    (hJ : (chartJacobian (algebraMap E K) (fun j => j.elim (t : K) x) g).det ≠ 0)
    (B : Basis β (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L)
    (hy : ∀ a, eval₂ (algebraMap E K) x (numberedTable E _ k s a) ∈ V)
    (hc : ∀ a, eval₂ (algebraMap E K) x (numberedTable E _ k s a) -
      algebraMap (ZMod p) K (coeffVector (k+1)
        (map (Int.castRingHom (ZMod p)) (rename e (Pstar (k+1)))) a) ∈ V.nonunits) :
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let I := Index β (Fin h) H
    ∃ r > 0, p^r ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^r) = a) ∧
      ∃ (Ω : I → ZMod p) (star : I), Ω star ≠ 0 ∧
      ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (encode : I → Pin → Bool)
        (Path : I → Type u) [∀ i, Fintype (Path i)]
        (μ : ∀ i, Path i → Fin h →₀ ℕ) (a : ∀ i, Path i → E),
        (∀ i, numberedSubstituted E k s e layout (encode i) =
          ∑ j, monomial (μ i j) (a i j)) →
        ∃ j, (signedContraction layout (encode j) : ZMod p) ≠
          (if j = star then 1 else 0) + ∑ i, ∑ l,
            entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g (μ i l) i j (a i l) := by
  intro h S H I
  obtain ⟨r, hr, hbound, hfix, Ω, ⟨star, hstar⟩, hrow⟩ :=
    signed_branch_rows (Pin := Pin) (Wire := Wire) V p π hπ t ht h0 k s e x hgen g hg hJ B L hL hy hc
  refine ⟨r, hr, hbound, hfix, Ω, star, hstar, ?_⟩
  intro layout encode Path _ μ a hex
  by_contra! hcol
  exact incompatible_assignment_evaluator
    (entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g)
    star Ω (fun j => (signedContraction layout (encode j) : ZMod p)) hstar
    (fun i => numberedSubstituted E k s e layout (encode i)) μ a hex
    (fun i => hrow layout (encode i) i) hcol

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchStretchScale

/-!
# Instantiating the parse network at the stretch scales of Section 9

The replication exponent of the verified compiler is 24. Its cubic logarithm
costs at most a factor `n^Δ` when the batch exponent is chosen below `Δ/3`.
The estimates use the integer floors in the manuscript.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open Filter Diagonal

/-- Every sufficiently large stretched-exponential batch meets the polynomial
replication requirement in Lemma 2.3, even at the full candidate gate size. -/
theorem eventually_replication {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ) :
    ∀ᶠ n : ℕ in atTop, (n + stretch σ n + 2)^24 ≤ stretch ρ n := by
  filter_upwards [advice_polynomial_lt_batch hσ hσρ (3^24) 24, eventually_ge_atTop 1] with n h hn
  have hnM : n + stretch σ n ≤ adviceScale σ ρ n := by unfold adviceScale; omega
  have hM : 1 ≤ adviceScale σ ρ n := by omega
  calc
    _ ≤ (3 * adviceScale σ ρ n)^24 := Nat.pow_le_pow_left (by omega) 24
    _ ≤ _ := by rw [mul_pow]; exact h.le

/-- The exact degree-three query network fits the initial `r*n^(1+Δ)` volume
budget at the chosen stretched-exponential batch size. -/
theorem eventually_parse_volume {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 3*ρ < Δ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch ρ n
      (180000000 * (n*r) * (Nat.clog 2 (2*n*r)+3)^3 : ℕ) ≤
        (r : ℝ)*(n : ℝ)^(1+Δ) := by
  have hlog := ((isLittleO_log_rpow_atTop hρ).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (Real.log_pos (by norm_num : 1 < (2 : ℝ)))
  filter_upwards [hlog, TeamScales.eventually_rpow_gap hΔ (180000000*343), eventually_ge_atTop 1]
    with n hlog hgap hn
  let r := stretch ρ n
  let x := (n : ℝ)^ρ
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnp : 0 < (n : ℝ) := zero_lt_one.trans_le hn'
  have hx : 1 ≤ x := Real.one_le_rpow hn' hρ.le
  have hnr : 1 ≤ r := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ x from by simpa only [Nat.cast_one] using Real.one_le_rpow (by norm_num : 1 ≤ (2 : ℝ)) (zero_le_one.trans hx))
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hnr
  have hrp := zero_lt_one.trans_le hr'
  have hl : Real.logb 2 n ≤ x := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : 1 < (2 : ℝ)))).mpr
    simpa only [x, Function.comp_apply, Real.norm_of_nonneg (Real.log_nonneg hn'),
      Real.norm_of_nonneg (Real.rpow_nonneg hnp.le ρ), mul_comm] using hlog
  have hrl : Real.logb 2 r ≤ x := (Real.logb_le_iff_le_rpow (by norm_num) hrp).mpr (Nat.floor_le (by positivity))
  have hN : 1 ≤ 2 * (n : ℝ) * r := by nlinarith
  have hlr := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hN)
  have hcast : (2*(n : ℝ)*r) = ((2*n*r : ℕ) : ℝ) := by push_cast; rfl
  have hceil := Real.natCeil_logb_natCast 2 (2*n*r)
  simp only [Nat.cast_ofNat] at hceil
  rw [hcast, hceil, ← hcast, Real.logb_mul (by positivity) hrp.ne',
    Real.logb_mul (by norm_num) hnp.ne', Real.logb_self_eq_one (by norm_num)] at hlr
  have hb : (Nat.clog 2 (2*n*r) : ℝ)+3 ≤ 7*x := by linarith
  have hcube := pow_le_pow_left₀ (by positivity) hb 3
  have hx3 : x^3 = (n : ℝ)^(3*ρ) := by
    rw [← Real.rpow_mul_natCast hnp.le]; congr 1; ring
  have hbudget : 180000000 * ((Nat.clog 2 (2*n*r) : ℝ)+3)^3 ≤ (n : ℝ)^Δ := calc
    _ ≤ 180000000 * (7*x)^3 := mul_le_mul_of_nonneg_left hcube (by norm_num)
    _ = (180000000*343) * (n : ℝ)^(3*ρ) := by rw [← hx3]; ring
    _ ≤ _ := hgap
  change ((180000000*(n*r)*(Nat.clog 2 (2*n*r)+3)^3 : ℕ) : ℝ) ≤ _
  push_cast
  rw [Real.rpow_add hnp, Real.rpow_one]
  calc
    _ = ((r : ℝ)*n) * (180000000 * ((Nat.clog 2 (2*n*r) : ℝ)+3)^3) := by ring
    _ ≤ ((r : ℝ)*n) * (n : ℝ)^Δ := mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ = _ := by ring

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCellAddressViews

/-! # Compiled site, port and wire views of the cell assignment bank

A private wire has a single start shared by both endpoints. A crossing wire
has one supplied start at each endpoint. The circuit chooses between these
cases from the resolved site cells, and exports the start in physical wire order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressViews

open Crossing ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0056 (eqWord eqWord_eval eqWord_size)

/-- Wire and port starts, then staging slab starts and the three per-cell region ends. -/
abbrev View (s m n C : ℕ) := End m n ⊕ (Fin s ⊕ (Fin 3 × Fin C))

private abbrev Join (s m n C k w : ℕ) := (Row s m n C × Fin w) ⊕ (End m n × Fin k)

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

private noncomputable def joined : Frame σ (Join s m n C k w) :=
  parallelFrame (CellAddressCircuit.frame F) (labels F)

private def equalCells (e : Fin m) : Expr (Join s m n C k w) :=
  eqWord (fun j => .input (.inr (.inl (.inl e),j))) (fun j => .input (.inr (.inl (.inr e),j)))

private def read (r : Row s m n C) (b : Fin w) : Expr (Join s m n C k w) := .input (.inl (r,b))

private def endpoint (e : Fin m) (side : Fin m ⊕ Fin m) (b : Fin w) : Expr (Join s m n C k w) :=
  mux (equalCells e) (read (.inl (.inl (.inl e))) b) (read (.inr (.inl (.inl side))) b)

private def select : View s m n C × Fin w → Expr (Join s m n C k w)
  | (.inl (.inl (.inl e)),b) => endpoint e (.inl e) b
  | (.inl (.inl (.inr e)),b) => endpoint e (.inr e) b
  | (.inl (.inr p),b) => read (.inr (.inl (.inr p))) b
  | (.inr (.inl v),b) => read (.inl (.inr (.inl v))) b
  | (.inr (.inr (region,c)),b) => read (marker region c) b

/-- The public output frame used to relocate the site-local sparse row records. -/
noncomputable def frame : Frame σ (View s m n C × Fin w) := (joined F).step select

/-- Actual scan row selected by the resolved endpoint labels. -/
def row (a : Data s m n) : View s m n C → Row s m n C
  | .inl (.inl (.inl e)) =>
    if a.loc (.inl (.inl e)) = a.loc (.inl (.inr e)) then .inl (.inl (.inl e)) else .inr (.inl (.inl (.inl e)))
  | .inl (.inl (.inr e)) =>
    if a.loc (.inl (.inl e)) = a.loc (.inl (.inr e)) then .inl (.inl (.inl e)) else .inr (.inl (.inl (.inr e)))
  | .inl (.inr p) => .inr (.inl (.inr p))
  | .inr (.inl v) => .inl (.inr (.inl v))
  | .inr (.inr (region,c)) => marker region c

/-- Every view returns the corresponding physical prefix, sharing internal addresses at both ends. -/
theorem frame_eval (x : σ → Bool) (v : View s m n C) (b : Fin w) :
    (frame F).eval x (v,b) = (CellAddressCircuit.frame F).eval x (row (data F x) v,b) := by
  have he (e : Fin m) :
      (equalCells e).eval ((joined F).eval x) = true ↔
        (data F x).loc (.inl (.inl e)) = (data F x).loc (.inl (.inr e)) := by
    rw [equalCells,eqWord_eval]
    simp only [wordValue,StatementCircuit.Expr.eval,joined,parallelFrame_eval_inr,data]
  rcases v with ((e|e)|p)|(v|⟨r,c⟩)
  all_goals try (simp [frame,select,read,joined,row,StatementCircuit.Expr.eval]; done)
  all_goals
    simp only [frame,Frame.step_eval,select,endpoint,mux_eval,he,row]
    split <;> simp [*,read,joined,StatementCircuit.Expr.eval]

/-- Both joint frames, and one local word comparator and multiplexer per returned bit. -/
theorem frame_size :
    (frame F).size ≤ gateBound s m n C d k w + labelBound s m n d k +
      Fintype.card (View s m n C)*w*(60*k+16) := by
  have he (e : Fin m) : (equalCells (s := s) (n := n) (C := C) (k := k) (w := w) e).size ≤ 30*k+3 :=
    eqWord_size _ _ (fun _ => le_rfl) (fun _ => le_rfl)
  have bound (ij : View s m n C × Fin w) : (select (k := k) ij).size ≤ 60*k+16 := by
    rcases ij with ⟨((e|e)|p)|(v|⟨r,c⟩),b⟩
    all_goals simp only [select,endpoint,mux,read,StatementCircuit.Expr.size]
    all_goals first | omega | exact (by have := he e; omega)
  have h := Frame.step_size_le (joined F) select _ bound
  simp only [joined,parallelFrame_size,Fintype.card_prod,Fintype.card_fin] at h
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add (CellAddressCircuit.frame_size F) (labels_size F)) _)

end Packing.CellAddressViews

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeCableHostScatterRun

/-! # Executing the singleton and packet host scatters in finite native words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private theorem ready_of_kept {f : BitFields} {z t : NatState} (ready : f.Ready z)
    (keep : Kept z.reg t.reg) : f.Ready t := by
  refine ⟨(keep 0 (by decide) (by decide)).trans ready.1,
    (keep 1 (by decide) (by decide)).trans ready.2.1,
    (keep 2 (by decide) (by decide)).trans ready.2.2.1,?_⟩
  rw [← ready.2.2.2]
  simp only [BitFields.read]
  congr 1 <;> exact keep _ (by decide) (by decide)

private theorem image_succ (f : BitFields) (before : ℕ → ℕ) (j : ℕ) :
    Function.update (f.image before j) (f.dest+j) (before (f.source j)) = f.image before (j+1) := by
  funext a
  by_cases same : a = f.dest+j
  · subst a
    simp [BitFields.image]
  · rw [Function.update_of_ne same]
    by_cases h : f.dest ≤ a ∧ a < f.dest+j
    · simp [BitFields.image,h,show f.dest ≤ a ∧ a < f.dest+(j+1) by omega]
    · simp [BitFields.image,h,show ¬(f.dest ≤ a ∧ a < f.dest+(j+1)) by omega]

private theorem step_kept (pub : Arg → ℕ) (z : NatState) :
    Kept z.reg (scatterStep.fixedEval pub z).reg := by
  intro r hr ne
  change Function.update _ 23 _ r = _
  rw [Function.update_of_ne ne]
  exact copyBit.fixedEval_protected _ _ (by decide) _ hr

set_option maxHeartbeats 1200000 in
private theorem run_step {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (f : BitFields) (fit : f.Fits w) (before : ℕ → ℕ)
    (separate : ∀ j < f.width, f.source j < f.dest ∨ f.dest+f.width ≤ f.source j)
    (j : ℕ) (hj : j < f.width) (s : Bank w) (m : Memory w)
    (ready : f.Ready (.ofWords s m)) (index : (s 23).val = j) (mem : readings m = f.image before j) :
    BoundedRun pub macros scatterStep s m scatterStep.slots (fun t =>
      Kept (readings s) t.reg ∧ t.reg 23 = j+1 ∧ t.mem = f.image before (j+1)) := by
  let z := NatState.ofWords s m
  obtain ⟨r0,r1,r2,fields⟩ := ready
  change z.reg 0 = 0 at r0
  change z.reg 1 = 1 at r1
  change z.reg 2 = 2 at r2
  change z.reg 23 = j at index
  change BitFields.read z.reg = f at fields
  have r12 := congrArg BitFields.singletonBase fields
  have r16 := congrArg BitFields.key fields
  have r17 := congrArg BitFields.start fields
  have r18 := congrArg BitFields.kind fields
  have r19 := congrArg BitFields.first fields
  have r20 := congrArg BitFields.vertex fields
  have r21 := congrArg BitFields.side fields
  have r22 := congrArg BitFields.dest fields
  have r24 := congrArg BitFields.packetBase fields
  have r25 := congrArg BitFields.blocks fields
  have r26 := congrArg BitFields.bc fields
  have r27 := congrArg BitFields.bankWidth fields
  have r28 := congrArg BitFields.selectorWidth fields
  dsimp only [BitFields.read] at r12 r16 r17 r18 r19 r20 r21 r22 r24 r25 r26 r27 r28
  have src := fit.source j hj
  have dest : f.dest+j < 2^w := by have := fit.destination; omega
  have ordinal : f.start+j < 2^w := by have := fit.ordinals; omega
  have inc : j+1 < 2^w := by
    have r15 := congrArg BitFields.width fields
    have bound := (s 15).isLt
    change (s 15).val = f.width at r15
    omega
  have safe : scatterStep.fixedSafe w (readings pub) z := by
    by_cases single : f.kind = 0
    · rw [BitFields.source,ite_eq_left single] at src
      have a : f.key*(f.blocks*f.bc) < 2^w := by omega
      have b : f.singletonBase+f.key*(f.blocks*f.bc) < 2^w := by omega
      simp (config := {decide := true}) [scatterStep,copyBit,singletonSource,Code.block,Code.fixedSafe,
        Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,index,r0,r1,r12,r16,r17,
        r18,r22,r25,r26,single,ordinal,fit.stride single,a,b,src,dest,inc]
    · rw [BitFields.source,ite_eq_right single] at src
      have bpos := fit.divisor single (Nat.zero_lt_of_lt hj)
      have packet := fit.packet j hj single
      have port := fit.port single (Nat.zero_lt_of_lt hj)
      have a : (f.first+(f.start+j)/f.bc)*f.bankWidth < 2^w := by omega
      have b : f.packetBase+(f.first+(f.start+j)/f.bc)*f.bankWidth < 2^w := by omega
      have c : f.packetBase+(f.first+(f.start+j)/f.bc)*f.bankWidth+f.selectorWidth < 2^w := by omega
      have v : 2*f.vertex < 2^w := by omega
      have vs : (2*f.vertex+f.side)*f.bc < 2^w := by omega
      have s0 : f.packetBase+(f.first+(f.start+j)/f.bc)*f.bankWidth+f.selectorWidth+
        (2*f.vertex+f.side)*f.bc < 2^w := by omega
      simp (config := {decide := true}) [scatterStep,copyBit,packetSource,Code.block,Code.fixedSafe,
        Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,index,r0,r1,r2,r17,r18,r19,
        r20,r21,r22,r24,r26,r27,r28,single,ordinal,bpos,packet,port,a,b,c,v,vs,s0,src,dest,inc]
  apply (scatterStep.runFixed pub macros s m safe).mono le_rfl
  rintro t rfl
  refine ⟨step_kept _ _, ?_, ?_⟩
  · change (scatterStep.fixedEval (readings pub) z).reg 23 = _
    have k23 := copyBit.fixedEval_protected (readings pub) z (lo := 30) (by decide) 23 (by decide)
    have k1 := copyBit.fixedEval_protected (readings pub) z (lo := 30) (by decide) 1 (by decide)
    simp only [scatterStep,Code.fixedEval,Code.evalNat,addressOp,Function.update_self,k23,k1,index,r1]
  · have read : z.mem (f.source j) = before (f.source j) := by
      change readings m (f.source j) = _
      rw [mem,BitFields.image,ite_eq_right (by rcases separate j hj with hs|hs <;> omega)]
    have wrote : (scatterStep.fixedEval (readings pub) z).mem =
        Function.update z.mem (f.dest+j) (z.mem (f.source j)) := by
      by_cases single : f.kind = 0
      · simp (config := {decide := true}) [BitFields.source,scatterStep,copyBit,singletonSource,Code.block,
          Code.fixedEval,Code.evalNat,addressOp,index,r0,r12,r16,r17,r18,r22,r25,r26,single]
      · simp (config := {decide := true}) [BitFields.source,scatterStep,copyBit,packetSource,Code.block,
          Code.fixedEval,Code.evalNat,addressOp,index,r0,r2,r17,r18,r19,r20,r21,r22,r24,r26,r27,r28,single]
    change (scatterStep.fixedEval (readings pub) z).mem = _
    rw [wrote,read]
    change Function.update (readings m) _ _ = _
    rw [mem,image_succ]

/-- The actual finite-word scatter visits each bit once, retains all caller
registers except its inner cursor and scratch bank, and modifies only the
cable's contiguous port interval. Both branches read the original source bit. -/
theorem run_scatterBits {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (f : BitFields) (fit : f.Fits w)
    (separate : ∀ j < f.width, f.source j < f.dest ∨ f.dest+f.width ≤ f.source j)
    (s : Bank w) (m : Memory w) (ready : f.Ready (.ofWords s m)) :
    BoundedRun pub macros scatterBits s m (2+f.width*(scatterStep.slots+1)) (fun z =>
      Kept (readings s) z.reg ∧ z.reg 23 = f.width ∧ z.mem = f.image (readings m) f.width) := by
  let P (j : ℕ) (z : NatState) := Kept (readings s) z.reg ∧ z.reg 23 = j ∧ z.mem = f.image (readings m) j
  have regs (j : ℕ) (z : NatState) (hz : P j z) : z.reg 23 = j ∧ z.reg 15 = f.width := by
    exact ⟨hz.2.1,(hz.1 15 (by decide) (by decide)).trans (congrArg BitFields.width ready.2.2.2)⟩
  have step (j : ℕ) (hj : j < f.width) (u : Bank w) (mu : Memory w) (hz : P j (.ofWords u mu)) :
      BoundedRun pub macros scatterStep u mu scatterStep.slots (P (j+1)) := by
    apply (run_step pub macros f fit (readings m) separate j hj u mu (ready_of_kept ready hz.1) hz.2.1 hz.2.2).mono le_rfl
    rintro z ⟨keep,rest⟩
    exact ⟨fun r hr ne => (keep r hr ne).trans (hz.1 r hr ne),rest⟩
  have init := (Code.copy 23 0).runFixed pub macros s m trivial
  have run := init.seq (b := .whileLt 23 15 scatterStep) (t := (f.width-0)*(scatterStep.slots+1)+1) (Q := P f.width)
    (fun u mu hu => run_counted_loop pub macros 23 15 scatterStep f.width scatterStep.slots P regs step
      0 (Nat.zero_le _) u mu (by
        rw [hu]
        refine ⟨fun r _ ne => Function.update_of_ne ne ..,ready.1,?_⟩
        funext a
        change readings m a = f.image (readings m) 0 a
        simp only [BitFields.image,Nat.add_zero,ite_eq_right (show ¬(f.dest ≤ a ∧ a < f.dest) by omega)]))
  exact run.mono (by change 1+((f.width-0)*(scatterStep.slots+1)+1) ≤ _; rw [Nat.sub_zero]; omega)
    (fun _ x => x)

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamNativeLayout

/-! # Memory intervals of the sparse group assignment pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Public counts and the three array base addresses. There are `r+1` teams. -/
structure Layout where
  /-- Team count minus one. -/
  r : ℕ
  /-- Number of symbol groups in the selected coordinate. -/
  groups : ℕ
  /-- Input joint weight of each group. -/
  weights : ℕ
  /-- Writable total for each team. -/
  totals : ℕ
  /-- Writable selected team for each group. -/
  owners : ℕ

/-- Register values kept throughout the two counted loops. -/
structure Layout.Ready (l : Layout) (z : NatState) : Prop where
  zeroReg : z.reg 0 = 0
  oneReg : z.reg 1 = 1
  teamCount : z.reg 3 = l.r+1
  groupCount : z.reg 4 = l.groups
  weightBase : z.reg 5 = l.weights
  totalBase : z.reg 6 = l.totals
  ownerBase : z.reg 7 = l.owners

/-- Equalities on the fixed low registers preserve the public layout. -/
theorem Layout.Ready.congr {l : Layout} {a b : NatState} (h : l.Ready a)
    (he : ∀ j : Reg, j.val < 8 → b.reg j = a.reg j) : l.Ready b :=
  ⟨(he 0 (by decide)).trans h.zeroReg,(he 1 (by decide)).trans h.oneReg,
    (he 3 (by decide)).trans h.teamCount,(he 4 (by decide)).trans h.groupCount,
    (he 5 (by decide)).trans h.weightBase,(he 6 (by decide)).trans h.totalBase,
    (he 7 (by decide)).trans h.ownerBase⟩

/-- Actual word bounds and separation of the input and output intervals. -/
structure Layout.Allocated (l : Layout) (w : ℕ) : Prop where
  weightsFit : ∀ i < l.groups, l.weights+i < 2^w
  totalsFit : ∀ j : Fin (l.r+1), l.totals+j.val < 2^w
  ownersFit : ∀ i < l.groups, l.owners+i < 2^w
  weightsTotals : ∀ i < l.groups, ∀ j : Fin (l.r+1), l.weights+i ≠ l.totals+j.val
  weightsOwners : ∀ i < l.groups, ∀ k < l.groups, l.weights+i ≠ l.owners+k
  ownersTotals : ∀ i < l.groups, ∀ j : Fin (l.r+1), l.owners+i ≠ l.totals+j.val

/-- Memory outside the two writable intervals retains every original word. -/
def Layout.Preserves (l : Layout) (orig mem : ℕ → ℕ) : Prop :=
  ∀ a, (∀ j : Fin (l.r+1), a ≠ l.totals+j.val) → (∀ i < l.groups, a ≠ l.owners+i) →
    mem a = orig a

/-- Prefix semantics of the native group pass. -/
structure Tables (l : Layout) (ws orig : ℕ → ℕ) (k : ℕ) (mem : ℕ → ℕ) : Prop where
  totals : ∀ j : Fin (l.r+1), mem (l.totals+j.val) = loads l.r ws k j
  owners : ∀ i < k, mem (l.owners+i) = (owner l.r ws i).val
  other : l.Preserves orig mem

/-- Two writes of the native commit step, to the owner cell and then the total. -/
def commitWords (l : Layout) (ws : ℕ → ℕ) (k : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let j := owner l.r ws k
  Function.update (Function.update mem (l.owners+k) j.val)
    (l.totals+j.val) (loads l.r ws k j + ws k)

/-- The native two-store commit realizes the next prefix of the greedy assignment. -/
theorem Tables.commit {l : Layout} {ws orig mem : ℕ → ℕ} {w k : ℕ}
    (t : Tables l ws orig k mem) (al : l.Allocated w) (hk : k < l.groups) :
    Tables l ws orig (k+1) (commitWords l ws k mem) := by
  let j := owner l.r ws k
  constructor
  · intro i
    by_cases h : i = j
    · subst i
      simp [commitWords, loads, owner, j]
    · have ht : l.totals+i.val ≠ l.totals+j.val := by
        intro he
        exact h (Fin.ext (Nat.add_left_cancel he))
      have hw := (al.ownersTotals k hk i).symm
      change Function.update (Function.update mem (l.owners+k) j.val)
        (l.totals+j.val) (loads l.r ws k j + ws k) (l.totals+i.val) =
        Function.update (loads l.r ws k) j (loads l.r ws k j + ws k) i
      rw [Function.update_of_ne ht, Function.update_of_ne hw, Function.update_of_ne h]
      exact t.totals i
  · intro i hi
    have ht := al.ownersTotals i (by omega) j
    rw [commitWords,Function.update_of_ne ht]
    by_cases he : i = k
    · subst i
      simp
    · rw [Function.update_of_ne (show l.owners+i ≠ l.owners+k by omega)]
      exact t.owners i (by omega)
  · intro a ht ho
    rw [commitWords,Function.update_of_ne (ht j),Function.update_of_ne (ho k hk)]
    exact t.other a ht ho

end Cube.TeamNative

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.LabelIndexChains

/-! # Exact incident lists in the compressed chooser directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- Contents of a linked list with all its nodes in the allocated prefix. -/
def Linked (m : ℕ → ℕ) (base bound ptr : ℕ) : List Incident → Prop
  | [] => ptr = 0
  | e :: es =>
    0 < ptr ∧ ptr ≤ bound ∧ m (nodeAddr base ptr+1) = e.dir ∧
      m (nodeAddr base ptr+2) = e.other ∧ m (nodeAddr base ptr+3) = e.width ∧
      Linked m base bound (m (nodeAddr base ptr)) es

/-- A prefix-bounded list is a valid input to the chooser's physical traversal. -/
theorem Linked.chain {m base bound ptr es} (h : Linked m base bound ptr es) :
    Chain m base ptr es := by
  induction es generalizing ptr with
  | nil => exact h ▸ Chain.nil
  | cons e es ih => exact .cons h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 (ih h.2.2.2.2.2)

/-- Agreement on all previously allocated node words preserves a list when the
allocated prefix grows. -/
theorem Linked.copy {m m' base bound bound' ptr es} (h : Linked m base bound ptr es)
    (grow : bound ≤ bound') (same : ∀ x, base ≤ x → x < base+4*bound → m' x = m x) :
    Linked m' base bound' ptr es := by
  induction es generalizing ptr with
  | nil => exact h
  | cons e es ih =>
    obtain ⟨live,room,dir,other,width,tail⟩ := h
    have he : ∀ j ≤ 3, m' (nodeAddr base ptr+j) = m (nodeAddr base ptr+j) := by
      intro j hj; apply same <;> unfold nodeAddr <;> omega
    exact ⟨live,room.trans grow,(he 1 (by decide)).trans dir,(he 2 (by decide)).trans other,
      (he 3 (by decide)).trans width,by rw [show m' (nodeAddr base ptr) = _ from he 0 (by decide)]; exact ih tail⟩

/-- A node insertion touches only its four words and its cell's head. -/
theorem push_outside (m : ℕ → ℕ) (h b n c dir o w x : ℕ)
    (off : x ≠ h+c) (skip : x < b+n*4 ∨ b+n*4+3 < x) :
    push m h b n c dir o w x = m x := by
  simp only [push,Function.update_of_ne off,Function.update_of_ne (show x ≠ b+n*4+3 by omega),
    Function.update_of_ne (show x ≠ b+n*4+2 by omega),Function.update_of_ne (show x ≠ b+n*4+1 by omega),
    Function.update_of_ne (show x ≠ b+n*4 by omega)]

/-- Prepending one row extends exactly the appropriate cell list and leaves all
other lists intact. This accounts for the orientation and the one-based links. -/
theorem push_lists {m : ℕ → ℕ} {heads base n cells c : ℕ} (e : Incident)
    {lists : ℕ → List Incident} (old : ∀ k < cells, Linked m base n (m (heads+k)) (lists k))
    (sep : heads+cells ≤ base) (hc : c < cells) (k : ℕ) (hk : k < cells) :
    let m' := push m heads base n c e.dir e.other e.width
    Linked m' base (n+1) (m' (heads+k)) (if k = c then e :: lists k else lists k) := by
  intro m'
  have same : ∀ x, base ≤ x → x < base+4*n → m' x = m x := by
    intro x hx hy; apply push_outside <;> omega
  have prev := (old k hk).copy (Nat.le_succ n) same
  by_cases eq : k = c
  · subst k
    have hb : nodeAddr base (n+1) = base+n*4 := by simp [nodeAddr,Nat.mul_comm]
    have head : m' (heads+c) = n+1 := by simp [m',push]
    rw [ite_eq_left rfl,head]
    change 0 < n+1 ∧ n+1 ≤ n+1 ∧ _
    simp only [hb]
    refine ⟨Nat.zero_lt_succ _,le_rfl,?_,?_,?_,?_⟩
    all_goals simp [m',push,Function.update,
      show base+n*4 ≠ heads+c by omega,show base+n*4+1 ≠ heads+c by omega,
      show base+n*4+2 ≠ heads+c by omega,show base+n*4+3 ≠ heads+c by omega] at *
    exact prev
  · have off : m' (heads+k) = m (heads+k) := by apply push_outside <;> omega
    simpa only [ite_eq_right eq,off] using prev

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.LabelIndexRow

/-! # Physical word calculations for each row of the sparse chooser directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

/-- All addresses and cumulative values actually used by a row fit the physical word. -/
def Phase.room (p : Phase) (l : Layout) (w i : ℕ) (a : Acc) : Prop :=
  let B := 2^w
  match p with
  | .clear => l.heads+i < B ∧ l.data+i < B
  | .cable =>
    let b := l.cables+i*3
    b+2 < B ∧ l.heads+a.mem b < B ∧ l.heads+a.mem (b+1) < B ∧
      l.nodes+(i*2+1)*4+3 < B ∧ i*2+2 < B ∧ a.cableTotal+a.mem (b+2) < B
  | .delivery =>
    let b := l.deliveries+i*7
    let dest := l.data+a.mem (b+4)
    b+6 < B ∧ dest < B ∧ a.mem dest+a.mem (b+6) < B ∧ a.dataTotal+a.mem (b+6) < B
  | .cableBins => l.cableMean+i < B
  | .dataBins => l.dataMean+i < B ∧ a.dataTotal*l.labels < B

set_option maxHeartbeats 4000000 in
/-- The native row preserves the cursor and configuration, and implements the
linked insertion, width aggregation or bin write exactly. -/
theorem Phase.row_eval (p : Phase) (l : Layout) (a : Acc) (z : NatState) (pub : Arg → ℕ)
    (i : ℕ) (h : Ready l a z) (hc : z.reg 20 = i) :
    let t := p.row.fixedEval pub z
    Ready l (p.step l i a) t ∧ t.reg 20 = i := by
  obtain ⟨params,ct,dt,mem⟩ := h
  constructor
  · constructor
    · intro j hj
      exact (Code.fixedEval_protected _ _ _ (lo := 18) (by cases p <;> decide) _ hj).trans (params j hj)
    · cases p <;>
        simp (config := { decide := true }) [Phase.step, Phase.row, insertNode, push, Code.block,
          Code.fixedEval,Code.evalNat,addressOp,params,Layout.param,ct,dt,mem,hc,Nat.add_assoc]; split <;> simp_all
  · cases p <;> simp (config := { decide := true }) [Phase.row, insertNode, Code.block,Code.fixedEval,Code.evalNat,hc]; split <;> simp_all

set_option maxHeartbeats 4000000 in
/-- The natural address and volume bounds imply every primitive operation of the row
is valid on the actual finite word bank. -/
theorem Phase.row_safe (p : Phase) (l : Layout) (w i : ℕ) (a : Acc) (z : NatState)
    (pub : Arg → ℕ) (h : Ready l a z) (hc : z.reg 20 = i) (bounds : p.room l w i a) :
    p.row.fixedSafe w pub z := by
  obtain ⟨params,ct,dt,mem⟩ := h
  cases p <;>
    simp (config := { decide := true }) [Phase.row,insertNode,Code.block, Code.fixedSafe,
      Code.fixedEval, Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,
      params,Layout.param,ct,dt,mem,hc,Nat.add_assoc] <;>
    simp [Phase.room,Nat.add_assoc] at bounds <;> omega

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelISAScan

/-! # Scanning only the cables incident at the cell being assigned

Registers 26 and 27 sum the conditional numerators before and after one label trial.
The pointer guard stops on the actual zero link in memory. No counter ranges over all
the cables in the grid.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Current cell, candidate, ordered bin and two directory bases. -/
structure Query where
  /-- Alphabet size. -/
  Z : ℕ
  /-- Cell being assigned. -/
  cell : ℕ
  /-- Candidate label. -/
  cand : ℕ
  /-- Source bin. -/
  src : ℕ
  /-- Destination bin. -/
  dst : ℕ
  /-- Labels array address. -/
  labels : ℕ
  /-- Incidence-node array address. -/
  nodes : ℕ

/-- The physical parameters that are common to every cable in a bin. -/
def Query.loaded (q : Query) (z : NatState) := z.reg 0 = q.Z ∧ z.reg 1 = q.cell ∧
  z.reg 2 = q.cand ∧ z.reg 3 = q.src ∧ z.reg 4 = q.dst ∧ z.reg 20 = 1 ∧
  z.reg 21 = q.labels ∧ z.reg 23 = 0 ∧ z.reg 29 = q.nodes ∧ z.reg 30 = 4

/-- The two incident contributions read from the label of the opposite endpoint. -/
def Query.weights (q : Query) (m : ℕ → ℕ) (e : Incident) : ℕ × ℕ :=
  let otherBin := if e.dir = 0 then q.dst else q.src
  let ownBin := if e.dir = 0 then q.src else q.dst
  let old := edgeBefore q.Z q.cell e.other (m (q.labels+e.other)) otherBin e.width
  (old, edgeAfter q.Z q.cand ownBin old)

/-- Bounds for each visited row address and its indirectly read label. -/
def Query.room (q : Query) (w : ℕ) (m : ℕ → ℕ) : ℕ → List Incident → Prop
  | _, [] => True
  | ptr, e :: es => nodeAddr q.nodes ptr + 3 < 2^w ∧ q.labels+e.other < 2^w ∧
      e.width * q.Z^2 < 2^w ∧ q.room w m (m (nodeAddr q.nodes ptr)) es

/-- The two sums of all rows in this incident list. -/
def Query.sums (q : Query) (m : ℕ → ℕ) (es : List Incident) : ℕ × ℕ :=
  ((es.map (fun e => (q.weights m e).1)).sum, (es.map (fun e => (q.weights m e).2)).sum)

/-- Add both contributions returned by the single-row kernel. -/
def addWeights : Code := .seq (.binary .add 26 26 9) (.binary .add 27 27 10)

/-- Read, evaluate, and add one actual incidence node. -/
def scanStep : Code := .seq readNode (.seq edgeContrib addWeights)

/-- Follow physical successor links to the first null pointer. -/
def scan : Code := .whileLt 23 24 scanStep

private theorem stable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m tr t mt} (r : Runs pub macros c s m tr t mt) (q : Query)
    (h : q.loaded (.ofWords s m))
    (keep : ∀ k ∈ ([0,1,2,3,4,20,21,23,29,30] : List Reg), c.keeps k = true) :
    q.loaded (.ofWords t mt) := by
  rcases h with ⟨h₀,h₁,h₂,h₃,h₄,h₂₀,h₂₁,h₂₃,h₂₉,h₃₀⟩
  unfold Query.loaded NatState.ofWords readings at *
  simp only [r.keepsReg (keep 0 (by decide)),r.keepsReg (keep 1 (by decide)),
    r.keepsReg (keep 2 (by decide)),r.keepsReg (keep 3 (by decide)),
    r.keepsReg (keep 4 (by decide)),r.keepsReg (keep 20 (by decide)),r.keepsReg (keep 21 (by decide)),
    r.keepsReg (keep 23 (by decide)),r.keepsReg (keep 29 (by decide)),r.keepsReg (keep 30 (by decide))]
  exact ⟨h₀,h₁,h₂,h₃,h₄,h₂₀,h₂₁,h₂₃,h₂₉,h₃₀⟩

private theorem cost_append {w : ℕ} (a b : List (TeamRAM.Event w)) :
    traceCost (a++b) = traceCost a + traceCost b := VPVNP.RAMBuckets.cost_append ..

private theorem same_memory {w : ℕ} {a b : Memory w} (h : readings a = readings b) : a = b := by
  funext k; exact Fin.ext (congrFun h k)

private theorem row_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (q : Query) (hz : 0 < q.Z) (s : Bank w) (m : Memory w) (h : q.loaded (.ofWords s m))
    (e : Incident) (ptr : ℕ) (hp : (s 24).val = ptr) (live : 0 < ptr)
    (dir : readings m (nodeAddr q.nodes ptr+1) = e.dir)
    (other : readings m (nodeAddr q.nodes ptr+2) = e.other)
    (width : readings m (nodeAddr q.nodes ptr+3) = e.width)
    (room : nodeAddr q.nodes ptr + 3 < 2^w) (lab : q.labels+e.other < 2^w)
    (mass : e.width*q.Z^2 < 2^w)
    (lo : (s 26).val + (q.weights (readings m) e).1 < 2^w)
    (hi : (s 27).val + (q.weights (readings m) e).2 < 2^w) :
    ∃ tr t, Runs pub macros scanStep s m tr t m ∧ traceCost tr ≤ 23 ∧
      q.loaded (.ofWords t m) ∧ (t 24).val = readings m (nodeAddr q.nodes ptr) ∧
      (t 26).val = (s 26).val + (q.weights (readings m) e).1 ∧
      (t 27).val = (s 27).val + (q.weights (readings m) e).2 := by
  let z := NatState.ofWords s m
  have hzload : q.loaded z := h
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₂₀,h₂₁,_,h₂₉,h₃₀⟩ := hzload
  change z.mem _ = _ at dir other width
  have hptr : z.reg 24 = ptr := hp
  have safe := readNode_safe w (readings pub) z h₂₀ h₃₀ (hptr ▸ live)
    (by simpa only [h₂₉,hptr] using room) (by simpa only [h₂₁,h₂₉,hptr,other] using lab)
  obtain ⟨gs,b,mb,read,rcost,he⟩ := readNode.runFixed pub macros s m safe
  obtain ⟨next,hd,ho,hw,hl,hm,_⟩ := readNode_eval (readings pub) z h₂₀ h₃₀
  rw [← he] at next hd ho hw hl hm
  have me : mb = m := same_memory hm
  subst mb
  rw [h₂₉,hptr] at next hd ho hw hl
  rw [h₂₁,other] at hl
  rw [dir] at hd
  rw [other] at ho
  rw [width] at hw
  have hb := stable read q h (by decide)
  obtain ⟨b₀,b₁,b₂,b₃,b₄,_⟩ := hb
  obtain ⟨u,edge,old,new,_⟩ := edgeContrib_run (pub := pub) (macros := macros) (m := m) b
    (by change 0 < (NatState.ofWords b m).reg 0; simpa only [b₀] using hz)
    (by change (NatState.ofWords b m).reg 8 * (NatState.ofWords b m).reg 0 ^ 2 < _; simpa only [hw,b₀] using mass)
  change (b 0).val = _ at b₀
  change (b 1).val = _ at b₁
  change (b 2).val = _ at b₂
  change (b 3).val = _ at b₃
  change (b 4).val = _ at b₄
  change (b 5).val = _ at hd
  change (b 6).val = _ at ho
  change (b 7).val = _ at hl
  change (b 8).val = _ at hw
  change (b 24).val = _ at next
  simp only [b₀,b₁,b₂,b₃,b₄,hd,ho,hl,hw] at old new
  have a : (u 9).val = (q.weights (readings m) e).1 := old
  have d : (u 10).val = (q.weights (readings m) e).2 := new
  have e26 : u 26 = s 26 := (edge.keepsReg (by decide)).trans (read.keepsReg (by decide))
  have e27 : u 27 = s 27 := (edge.keepsReg (by decide)).trans (read.keepsReg (by decide))
  have usafe : addWeights.fixedSafe w (readings pub) (.ofWords u m) := by
    simpa [addWeights, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, Code.evalNat,
      addressOpFits, NatState.ofWords, readings, Function.update, a,d,e26,e27] using And.intro lo hi
  obtain ⟨fs,t,mt,add,acost,ae⟩ := addWeights.runFixed pub macros u m usafe
  have mt' : mt = m := same_memory (congrArg NatState.mem ae)
  subst mt
  have values : (t 26).val = (s 26).val + (q.weights (readings m) e).1 ∧
      (t 27).val = (s 27).val + (q.weights (readings m) e).2 := by
    have eqr := congrArg NatState.reg ae
    simpa [addWeights, Code.fixedEval, Code.evalNat, addressOp, NatState.ofWords, readings,
      Function.update, a,d,e26,e27] using And.intro (congrFun eqr 26) (congrFun eqr 27)
  have rr : Runs pub macros scanStep s m _ t m := read.seq (edge.seq add)
  have ce := edge.deterministic_cost edgeContrib_deterministic
  simp only [List.length_replicate] at ce
  refine ⟨_,t,rr,?_,stable rr q h (by decide),?_,values⟩
  ·
    rw [cost_append,cost_append]
    change traceCost gs ≤ 12 at rcost
    change traceCost fs ≤ 2 at acost
    omega
  · rw [add.keepsReg (k := 24) (by decide),edge.keepsReg (k := 24) (by decide)]
    exact next

/-- The actual loop returns the sum of the old and new scaled contributions in
registers 26 and 27. Each visited node costs at most 24 ticks including its guard. -/
theorem scan_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (q : Query) (hz : 0 < q.Z) (s : Bank w) (m : Memory w) (h : q.loaded (.ofWords s m))
    {ptr : ℕ} {es : List Incident} (hp : (s 24).val = ptr)
    (chain : Chain (readings m) q.nodes ptr es) (room : q.room w (readings m) ptr es)
    (lo : (s 26).val + (q.sums (readings m) es).1 < 2^w)
    (hi : (s 27).val + (q.sums (readings m) es).2 < 2^w) :
    ∃ tr t, Runs pub macros scan s m tr t m ∧ traceCost tr ≤ 24*es.length+1 ∧
      (t 26).val = (s 26).val + (q.sums (readings m) es).1 ∧
      (t 27).val = (s 27).val + (q.sums (readings m) es).2 := by
  induction chain generalizing s with
  | nil =>
    have hz' := h.2.2.2.2.2.2.2.1
    exact ⟨_,s,.whileDone (show ¬ (s 23).val < (s 24).val by omega),by change 1 ≤ 24*0+1; decide,
      by simp [Query.sums], by simp [Query.sums]⟩
  | @cons ptr e es live hd ho hw _ ih =>
    rcases room with ⟨hr,hl,hm,rest⟩
    have sums : q.sums (readings m) (e::es) =
      ((q.weights (readings m) e).1+(q.sums (readings m) es).1,
       (q.weights (readings m) e).2+(q.sums (readings m) es).2) := by simp [Query.sums]
    rw [sums] at lo hi ⊢
    obtain ⟨gs,b,run,cost,loaded,next,old,new⟩ := row_run pub macros q hz s m h e ptr hp
      live hd ho hw hr hl hm (by omega) (by omega)
    obtain ⟨fs,t,tail,tc,t₁,t₂⟩ := ih b loaded next rest (by omega) (by omega)
    have zero : (s 23).val = 0 := h.2.2.2.2.2.2.2.1
    refine ⟨_,t,.whileStep (show (s 23).val < (s 24).val by omega) run tail,?_,by omega,by omega⟩
    change 1+traceCost (gs++fs) ≤ _
    rw [cost_append,List.length_cons,Nat.mul_succ]
    omega

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelISATicks

/-! # Closed sparse tick count for the public label pass

All terms involving the number of cable descriptors add over the incidence
lists. The remaining terms are charged once per cell or once for setup.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Finset

/-- Allowance for scoring one candidate on the cache and its incident lists. -/
def scoreTicks (Z degree : ℕ) := (Z^2+Z)*(24*degree+18)+3

/-- Allowance for committing the least minimizing candidate on the same bins. -/
def commitTicks (Z degree : ℕ) := (Z^2+Z)*(24*degree+18)+2

/-- The fitted scoring and commit allowances in one complete iteration, including
its loop guard. The dependence on the number of incident descriptors is linear. -/
theorem cellTicks_exact (z c : ℕ) (degree : ℕ → ℕ) :
    cellTicks z (fun i => scoreTicks (z+1) (degree i)) (fun i => commitTicks (z+1) (degree i)) c =
      let Z := z+1
      let G := Z^2+Z
      24*(Z+1)*G*degree c + (18*(Z+1)*G+8*Z+11) := by
  dsimp [cellTicks,scoreTicks,commitTicks]
  ring

/-- Complete allowance for the setup, ordinal loop, and terminating guard. -/
def assignmentTicks (setupSlots z cells : ℕ) (degree : ℕ → ℕ) : ℕ :=
  setupSlots + ((∑ c ∈ Ico 0 cells,
    cellTicks z (fun i => scoreTicks (z+1) (degree i)) (fun i => commitTicks (z+1) (degree i)) c)+1)

/-- The loop's allowance is an explicit affine function of the number of cells
and the total number of incidences, with no maximal-degree replacement. -/
theorem assignmentTicks_exact (setupSlots z cells : ℕ) (degree : ℕ → ℕ) :
    assignmentTicks setupSlots z cells degree =
      let Z := z+1
      let G := Z^2+Z
      setupSlots+1 + 24*(Z+1)*G*(∑ c ∈ range cells, degree c) +
        (18*(Z+1)*G+8*Z+11)*cells := by
  simp only [assignmentTicks,cellTicks_exact,Nat.Ico_zero_eq_range,sum_add_distrib,
    ← mul_sum, sum_const,card_range,smul_eq_mul]
  ring

private theorem coefficients (Z : ℕ) :
    24*(Z+1)*(Z^2+Z) ≤ 200*(Z+1)^3 ∧ 18*(Z+1)*(Z^2+Z)+8*Z+11 ≤ 200*(Z+1)^3 := by
  constructor <;> nlinarith only [Nat.zero_le (Z^3), Nat.zero_le (Z^2), Nat.zero_le Z]

/-- A fixed setup of fewer than 200 slots and the sparse public scan together
fit a cubic alphabet factor times one plus the cell and incidence counts. -/
theorem assignmentTicks_le {setupSlots : ℕ} (hs : setupSlots < 200) (z cells : ℕ) (degree : ℕ → ℕ) :
    assignmentTicks setupSlots z cells degree ≤
      200*(1+cells+(∑ c ∈ range cells, degree c))*((z+1)+1)^3 := by
  rw [assignmentTicks_exact]
  let Z := z+1
  let D := ∑ c ∈ range cells, degree c
  have hz : 1 ≤ (Z+1)^3 := Nat.one_le_pow _ _ (by omega)
  have hsetup : setupSlots+1 ≤ 200*(Z+1)^3 := Nat.le_trans hs (Nat.le_mul_of_pos_right _ hz)
  obtain ⟨hd,hc⟩ := coefficients Z
  calc
    _ ≤ 200*(Z+1)^3 + 200*(Z+1)^3*D + 200*(Z+1)^3*cells :=
      Nat.add_le_add (Nat.add_le_add hsetup (Nat.mul_le_mul_right _ hd)) (Nat.mul_le_mul_right _ hc)
    _ = _ := by dsimp [Z,D]; ring

/-- The same complete program fits the manuscript's previously established
asymptotic clock when all degrees are bounded by the indicated sparse cap. -/
theorem assignmentTicks_le_scanEnvelope {setupSlots : ℕ} (hs : setupSlots < 200) (z cells cap : ℕ)
    (degree : ℕ → ℕ) (bounded : ∀ c < cells, degree c ≤ cap) :
    assignmentTicks setupSlots z cells degree ≤ Cube.MeanChoice.scanEnvelope 200 cells cap (z+1) := by
  have total : (∑ c ∈ range cells, degree c) ≤ cells*cap := by
    calc
      _ ≤ ∑ _c ∈ range cells, cap := sum_le_sum fun c hc => bounded c (mem_range.mp hc)
      _ = _ := by simp
  apply (assignmentTicks_le hs z cells degree).trans
  unfold Cube.MeanChoice.scanEnvelope
  have rows : 1+cells+(∑ c ∈ range cells, degree c) ≤ (cells+1)*(cap+1) := by
    rw [Nat.add_mul,Nat.mul_add,one_mul]
    omega
  calc
    _ ≤ 200*((cells+1)*(cap+1))*((z+1)+1)^6 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ rows) (Nat.pow_le_pow_right (by omega) (by decide))
    _ = _ := by ring

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end
