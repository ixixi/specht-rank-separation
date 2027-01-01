module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0093
public import OAI.Computability.BorderVNP.PlaneProof.S0071
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0088
public import OAI.Computability.BorderVNP.PlaneProof.S0116
public import OAI.Computability.BorderVNP.PlaneProof.S0047
public import OAI.Computability.BorderVNP.PlaneProof.S0095
public import OAI.Computability.BorderVNP.PlaneProof.S0103
public import OAI.Computability.BorderVNP.PlaneProof.S0067
public import OAI.Computability.BorderVNP.PlaneProof.S0050
public import OAI.Computability.BorderVNP.PlaneProof.S0089
public import OAI.Computability.BorderVNP.PlaneProof.S0040
public import Mathlib.Data.Fin.VecNotation
public import OAI.Computability.BorderVNP.PlaneProof.S0019
public import OAI.Computability.BorderVNP.PlaneProof.S0035
public import OAI.Computability.BorderVNP.PlaneProof.S0097

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ResidueEntryBudget

/-! # Polynomial resource bounds for the shared §10.2 matrix-entry checker

Count the fixed input wires, the Boolean expansion of the field DAG, grid range checks
and the selected basis functional. The advice is the gate description consumed by the
fixed word-RAM interpreter. Its word width suffices for the entire description and the
valuation array at the same time.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryBudget

open VPVNP ResidueFourier ResidueEntryField ResidueEntryInput

/-- Query bit count for the three exponents, two basis addresses and gadget multiplicities. -/
def queryWidth (h idx D labels m : ℕ) := 3*(h*idx) + 2*Nat.clog 2 D + labels*m

/-- Private grid and threshold guess width. -/
def guessWidth (h d w b : ℕ) := h*(d*w)+b

/-- Number of field inputs to the joint gadget DAG. -/
def fieldArity (h idx labels m : ℕ) := h + (h*idx+3) + labels*m

/-- Arity counts the exact number of live field input registers. -/
theorem gadget_card (σ J : Type*) [Fintype σ] [Fintype J] (idx m : ℕ) :
    Fintype.card (GadgetInput σ idx J m) = fieldArity (Fintype.card (Option σ)) idx (Fintype.card J) m := by
  simp only [GadgetInput,EntryInput,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,fieldArity]

/-- Number of gates in the shared field DAG including its input-controlled gadget product. -/
def gadgetBudget (charts h s qBits fieldBits idx labels m : ℕ) :=
  entryGateBudget charts h s qBits fieldBits idx + labels*(5*m+1)+1

/-- Boolean cost of verifying that each interpolation coordinate is nonzero and canonical. -/
def guardBudget (h d w : ℕ) := h*((d*(49*w+9)+d*(49*w+12)+3)+1)+1

/-- Boolean cost of selecting the addressed prime-field projection. -/
def projectBudget (D d w : ℕ) :=
  ResidueEntryBasis.lookupBudget D w (Nat.clog 2 D) (w+d*(w+limbCost w+limbCost w))

/-- Gate budget of the complete joint checker, with the Fourier/gadget arithmetic DAG
supplied at gate count `dag`. The result measures AND/NOT transcript gates. -/
def jointBudget (h idx D d w labels m dag : ℕ) :=
  fieldArity h idx labels m * (d*w) * ResidueEntryInput.budget h idx D d w +
    dag*stepCost d w + d*w*w + guardBudget h d w + projectBudget D d w + 49*w + 9

/-- A valid upper bound for the field DAG may replace its actual gate count. -/
theorem jointBudget_mono_dag (h idx D d w labels m : ℕ) {k k' : ℕ} (hk : k ≤ k') :
    jointBudget h idx D d w labels m k ≤ jointBudget h idx D d w labels m k' := by
  unfold jointBudget
  gcongr

/-- A sufficient width for two disjoint banks starting at zero, including
all six header words and the two Boolean constants. -/
def ramWidth (u v g : ℕ) := Nat.clog 2 (u+v+4*g+16)

/-- The complete binary advice length for three addressed gate fields and six header words. -/
def adviceBits (u v g : ℕ) := DiagonalResidueRAM.adviceWords g * ramWidth u v g

/-- Placing the valuation bank immediately after the advice bank leaves all query,
guess and gate addresses representable in the chosen width. -/
theorem addresses_fit (u v g : ℕ) :
    DiagonalResidueRAM.adviceWords g + 2 + u + v + g < 2^ramWidth u v g := by
  apply lt_of_lt_of_le _ (Nat.le_pow_clog Nat.one_lt_two _)
  unfold DiagonalResidueRAM.adviceWords
  omega

/-- Neither address in any serialized gate record is truncated by the chosen RAM width. -/
theorem rows_fit {u v g : ℕ} (c : BooleanTranscript.Circuit (Fin u ⊕ Fin v) g) (i : Fin g) :
    let row := DiagonalResidueRAM.rows (DiagonalResidueRAM.adviceWords g) c.program i
    row.left < 2^ramWidth u v g ∧ row.right < 2^ramWidth u v g := by
  have ha := DiagonalResidueRAM.rows_addresses (DiagonalResidueRAM.adviceWords g) c.program i
  exact ⟨ha.1.trans (addresses_fit u v g),ha.2.trans (addresses_fit u v g)⟩

/-- The serialized gate records of any instantiated checker, including its header,
have precisely the charged binary length. -/
theorem advice_length {u v g : ℕ} (c : BooleanTranscript.Circuit (Fin u ⊕ Fin v) g) :
    ((DiagonalResidueRAM.adviceData (w := ramWidth u v g)
      (List.ofFn (DiagonalResidueRAM.rows (DiagonalResidueRAM.adviceWords g) c.program))).length + 6) *
        ramWidth u v g = adviceBits u v g := by
  rw [DiagonalResidueRAM.adviceData_length,List.length_ofFn]
  rfl

/-- Polynomial counts of coordinates, bits and labels give polynomial public input width. -/
theorem polynomiallyBounded_queryWidth {h idx D labels m : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hi : PolynomiallyBounded idx) (hD : PolynomiallyBounded D)
    (hL : PolynomiallyBounded labels) (hm : PolynomiallyBounded m) :
    PolynomiallyBounded fun n => queryWidth (h n) (idx n) (D n) (labels n) (m n) :=
  (((PolynomiallyBounded.const 3).mul (hh.mul hi)).add ((PolynomiallyBounded.const 2).mul hD.clog)).add (hL.mul hm)

/-- The full tuple of guesses has polynomial bit length. -/
theorem polynomiallyBounded_guessWidth {h d w b : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hd : PolynomiallyBounded d) (hw : PolynomiallyBounded w)
    (hb : PolynomiallyBounded b) :
    PolynomiallyBounded fun n => guessWidth (h n) (d n) (w n) (b n) :=
  (hh.mul (hd.mul hw)).add hb

/-- The arithmetic gate bound is polynomial in the chart gate count, dimensions and
binary widths of the extraction power, interpolation field and input multiplicities. -/
theorem polynomiallyBounded_gadgetBudget {charts h s qBits fieldBits idx labels m : ℕ → ℕ}
    (hc : PolynomiallyBounded charts) (hh : PolynomiallyBounded h) (hs : PolynomiallyBounded s)
    (hq : PolynomiallyBounded qBits) (hf : PolynomiallyBounded fieldBits) (hi : PolynomiallyBounded idx)
    (hL : PolynomiallyBounded labels) (hm : PolynomiallyBounded m) :
    PolynomiallyBounded fun n => gadgetBudget (charts n) (h n) (s n) (qBits n) (fieldBits n)
      (idx n) (labels n) (m n) :=
  ((polynomiallyBounded_entryGateBudget hc hh hs hq hf hi).add
    (hL.mul (((PolynomiallyBounded.const 5).mul hm).add (PolynomiallyBounded.const 1)))).add
    (PolynomiallyBounded.const 1)

/-- Polynomial Boolean cost of an extension-field step, including the multiplication table. -/
theorem polynomiallyBounded_stepCost {d w : ℕ → ℕ}
    (hd : PolynomiallyBounded d) (hw : PolynomiallyBounded w) :
    PolynomiallyBounded fun n => stepCost (d n) (w n) := by
  refine ((PolynomiallyBounded.const 20000).mul (((hd.add hw).add (.const 2)).pow 6)).of_le ?_
  intro n
  exact stepCost_le (Nat.le_add_right _ _) (by omega : w n ≤ d n + w n + 1)

/-- Polynomiality of the complete checker gate budget. -/
theorem polynomiallyBounded_jointBudget {h idx D d w labels m dag : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hi : PolynomiallyBounded idx) (hD : PolynomiallyBounded D)
    (hd : PolynomiallyBounded d) (hw : PolynomiallyBounded w) (hL : PolynomiallyBounded labels)
    (hm : PolynomiallyBounded m) (hg : PolynomiallyBounded dag) :
    PolynomiallyBounded fun n => jointBudget (h n) (idx n) (D n) (d n) (w n) (labels n) (m n) (dag n) := by
  let c := PolynomiallyBounded.const
  let ar := (hh.add ((hh.mul hi).add (c 3))).add (hL.mul hm)
  let dw := hd.mul hw
  let limb := (c 2000).mul ((hw.add (c 1)).pow 2)
  let sw := (c 49).mul hw
  let guard := (hh.mul ((((hd.mul (sw.add (c 9))).add (hd.mul (sw.add (c 12)))).add (c 3)).add (c 1))).add (c 1)
  let proj := ResidueEntryBasis.polynomiallyBounded_lookupBudget hD hw hD.clog
    (hw.add (hd.mul ((hw.add limb).add limb)))
  let ins := ResidueEntryInput.polynomiallyBounded_budget hh hi hD hd hw
  exact (((((((ar.mul dw).mul ins).add (hg.mul (polynomiallyBounded_stepCost hd hw))).add
    (dw.mul hw)).add guard).add proj).add sw).add (c 9)

/-- The full fixed description has polynomial bit length whenever the number of
public bits, private bits and shared gates is polynomially bounded. -/
theorem polynomiallyBounded_adviceBits {u v g : ℕ → ℕ}
    (hu : PolynomiallyBounded u) (hv : PolynomiallyBounded v) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded fun n => adviceBits (u n) (v n) (g n) :=
  let c := PolynomiallyBounded.const
  (((c 3).mul hg).add (c 6)).mul ((((hu.add hv).add ((c 4).mul hg)).add (c 16)).clog)

/-- Monotonicity of the advice-bit charge in the number of gates. -/
theorem adviceBits_mono (u v : ℕ) {g g' : ℕ} (h : g ≤ g') :
    adviceBits u v g ≤ adviceBits u v g' := by
  unfold adviceBits DiagonalResidueRAM.adviceWords ramWidth
  apply Nat.mul_le_mul
  · omega
  · exact Nat.clog_mono_right _ (by omega)

end ResidueEntryBudget

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverSiteRounding

/-!
# Rounding endpoints to sites of the congruence quotient

The chosen Borel base tile resolves seams before passing to finite covers.
Each point has an equivariant integral address and a position relative to
its tile. If the sites of two nearby points differ, a closest lift of the
second point, translated by the address of the first, leaves the base tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane MeasureTheory
open scoped ENNReal

private def includeLevel (d : ℕ) : gamma (d+1) →* gamma 1 :=
  Subgroup.inclusion (gamma_le_one d)

private theorem project_includeLevel (d : ℕ) (a : gamma (d+1)) :
    ((includeLevel d a : gamma 1) : Deck (d+1)) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr a.property

/-- The deck address of the tile containing the point of the level-`d+1` surface. -/
noncomputable def surfaceAddress (d : ℕ) : Surface (d+1) → Deck (d+1) :=
  Quotient.lift (fun z => ((Frame.toBaseTile z)⁻¹ : gamma 1)) (by
    rintro x _ ⟨a,rfl⟩
    change ((Frame.toBaseTile x)⁻¹ : Deck (d+1)) =
      (((Frame.toBaseTile (gammaSL 1 (includeLevel d a) • x))⁻¹ : gamma 1) : Deck (d+1))
    rw [Frame.toBaseTile_smul,_root_.mul_inv_rev,inv_inv]
    simp only [QuotientGroup.mk_mul, project_includeLevel, one_mul, QuotientGroup.mk_inv])

/-- The position in the base tile relative to the deck address. -/
noncomputable def relativePosition (d : ℕ) : Surface (d+1) → ℍ :=
  Quotient.lift (fun z => gammaSL 1 (Frame.toBaseTile z) • z) (by
    rintro x _ ⟨a,rfl⟩
    change _ = gammaSL 1 (Frame.toBaseTile (gammaSL 1 (includeLevel d a) • x)) •
      (gammaSL 1 (includeLevel d a) • x)
    rw [Frame.toBaseTile_smul,map_mul,map_inv,mul_smul,inv_smul_smul])

/-- The chosen representative for any point of the quotient lies in the canonical tile. -/
theorem relativePosition_mem (d : ℕ) (x : Surface (d+1)) : relativePosition d x ∈ planeTile 0 := by
  rcases x with ⟨x⟩
  exact Frame.toBaseTile_mem x

/-- The site belonging to a given deck address. -/
noncomputable def deckSite (d : ℕ) : Deck (d+1) → Surface (d+1) :=
  Quotient.lift (fun a : gamma 1 => projectPoint (d+1) (gammaSL 1 a • I)) (by
    intro a b h
    have h' := QuotientGroup.leftRel_apply.mp h
    have h'' : b.val * a.val⁻¹ ∈ gamma (d+1) := (gammaNormal _).mem_comm h'
    let c : gamma (d+1) := ⟨_, h''⟩
    apply Quotient.sound
    refine ⟨c,?_⟩
    change gammaSL 1 (b*a⁻¹) • (gammaSL 1 a • I) = _
    simp [mul_smul])

/-- Round a surface endpoint to its tile's distinguished site. -/
noncomputable def roundedSite (d : ℕ) (x : Surface (d+1)) : Surface (d+1) :=
  deckSite d (surfaceAddress d x)

/-- Distinct endpoint sites force a point outside the canonical tile at distance no
greater than the segment length from the first endpoint's relative position. -/
theorem exists_outside_of_rounding {d : ℕ} {x y : Surface (d+1)} {r : ℝ}
    (hr : dist x y ≤ r) (hne : roundedSite d x ≠ roundedSite d y) :
    ∃ v : ℍ, v ∉ planeTile 0 ∧ dist (relativePosition d x) v ≤ r := by
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  obtain ⟨a,ha⟩ := orbitDistance_attained (d+1) x y
  let w := gammaSL (d+1) a • y
  let u := Frame.toBaseTile x
  refine ⟨gammaSL 1 u • w, ?_, ?_⟩
  · intro hw
    have hu : Frame.toBaseTile w = u :=
      (existsUnique_mem_planeTile 0 w).unique (Frame.toBaseTile_mem w) hw
    have he : projectPoint (d+1) y = projectPoint (d+1) w := Quotient.sound ⟨a,rfl⟩
    apply hne
    change roundedSite d (projectPoint (d+1) x) = roundedSite d (projectPoint (d+1) y)
    rw [he]
    change deckSite d (((Frame.toBaseTile x)⁻¹ : gamma 1) : Deck (d+1)) =
      deckSite d (((Frame.toBaseTile w)⁻¹ : gamma 1) : Deck (d+1))
    rw [hu]
  · change dist (gammaSL 1 u • x) (gammaSL 1 u • w) ≤ r
    rw [dist_smul, ← ha]
    exact hr

/-- A single measurable test for a given radius covers every distinct-site rounding
event, simultaneously for all congruence levels. Its area grows at most linearly. -/
theorem surface_rounding_test : ∃ C ≥ (0 : ℝ), ∀ r > (0 : ℝ), 4*r ≤ 1 →
    ∃ S : Set ℍ, IsOpen S ∧ volume (frontier S) = 0 ∧ volume S ≤ ENNReal.ofReal (C*r) ∧
      ∀ d (x y : Surface (d+1)), dist x y ≤ r → roundedSite d x ≠ roundedSite d y →
        relativePosition d x ∈ S := by
  obtain ⟨C,hC,hs⟩ := Epoch.exists_planeTile_rounding_test 0
  refine ⟨C,hC,?_⟩
  intro r hr hr'
  obtain ⟨S,ho,hn,hm,hcover⟩ := hs r hr hr'
  refine ⟨S,ho,hn,hm,?_⟩
  intro d x y hxy hne
  obtain ⟨v,hv,hd⟩ := exists_outside_of_rounding hxy hne
  exact hcover _ (relativePosition_mem _ _) v (fun h => hv (interior_subset h)) hd

/-- There is one finite list of allowed site moves for every cover level. It covers
rounding of all pairs at distance at most a fixed radius. -/
theorem finite_rounding_moves (h : ℝ) : ∃ (R : ℝ) (M : Finset (gamma 1)), 0 ≤ R ∧
    (∀ a ∈ M, dist I (gammaSL 1 a • I) ≤ 2*R+h) ∧
    ∀ d (x y : Surface (d+1)), dist x y ≤ h →
      ∃ a ∈ M, surfaceAddress d y = surfaceAddress d x * (a : Deck (d+1)) := by
  classical
  obtain ⟨R,hR,hbound⟩ := dirichlet_bounded 1
  let B := Metric.closedBall I (2*R+h)
  let hm := finite_sites 1 (ProperSpace.isCompact_closedBall I (2*R+h))
  refine ⟨R,hm.toFinset,hR,?_,?_⟩
  · intro a ha
    rw [dist_comm]
    exact hm.mem_toFinset.mp ha
  · rintro d ⟨x⟩ ⟨y⟩ hxy
    obtain ⟨u,hu⟩ := orbitDistance_attained (d+1) x y
    let w := gammaSL (d+1) u • y
    let b := Frame.toBaseTile x
    let c := Frame.toBaseTile w
    have hw : projectPoint (d+1) y = projectPoint (d+1) w := Quotient.sound ⟨u,rfl⟩
    have hb : dist (gammaSL 1 b • x) I ≤ R := hbound (Frame.toBaseTile_mem x).1
    have hc : dist (gammaSL 1 c • w) I ≤ R := hbound (Frame.toBaseTile_mem w).1
    have he : dist (gammaSL 1 b • w) (gammaSL 1 b • x) ≤ h := by
      rw [dist_smul,dist_comm]
      exact hu ▸ hxy
    refine ⟨b*c⁻¹,hm.mem_toFinset.mpr ?_,?_⟩
    · change dist (gammaSL 1 (b*c⁻¹) • I) I ≤ 2*R+h
      have e : dist (gammaSL 1 (b*c⁻¹) • I) (gammaSL 1 b • w) ≤ R := by
        rw [map_mul,map_inv,mul_smul,dist_smul,← dist_smul (gammaSL 1 c),smul_inv_smul,dist_comm]
        exact hc
      linarith [dist_triangle (gammaSL 1 (b*c⁻¹) • I) (gammaSL 1 b • w) (gammaSL 1 b • x),
        dist_triangle (gammaSL 1 (b*c⁻¹) • I) (gammaSL 1 b • x) I]
    · change surfaceAddress d (projectPoint (d+1) y) = _
      rw [hw]
      change ((c⁻¹ : gamma 1) : Deck (d+1)) =
        ((b⁻¹ : gamma 1) : Deck (d+1)) * ((b*c⁻¹ : gamma 1) : Deck (d+1))
      rw [← QuotientGroup.mk_mul]; simp

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellFragmentControl

/-! # Branching, private allocation, and record loops for sparse generator programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape

variable {K T : Type} [DecidableEq K] [DecidableEq T] [Fintype T]

/-- Hide a set of named work registers at a fragment boundary. -/
def hide (r : Fragment (K ⊕ T)) : Fragment K where
  Scratch := T ⊕ r.Scratch
  body := r.body.onPorts (Equiv.sumAssoc ..)

/-- Clean auxiliary registers on both ends of a call permit hiding them from its caller. -/
theorem runs_hide {r : Fragment (K ⊕ T)} {t : ℕ} {s u : Stacks K}
    (h : r.Runs t (Sum.elim s (fun _ => [])) (Sum.elim u (fun _ => []))) :
    r.hide.Runs t s u := by
  apply r.body.runs_onPorts_framed (Equiv.sumAssoc ..).injective h
  · rintro ((k|j)|z) <;> rfl
  · rintro ((k|j)|z) <;> rfl
  · intro p hp; exact (hp ((Equiv.sumAssoc ..).symm p) ((Equiv.sumAssoc ..).apply_symm_apply p)).elim

/-- Pop a row tag and dispatch to the selected fragment. Missing tags reject. -/
def select (k : K) (lo hi : Fragment K) : Fragment K where
  Scratch := lo.Scratch ⊕ hi.Scratch
  body := .ofRoutine (Routine.popCase (.inl k) (Routine.halt false)
    (lo.body.onPorts (Sum.map id Sum.inl)).body (hi.body.onPorts (Sum.map id Sum.inr)).body)

private theorem bank_pop (r : Fragment K) (s : Stacks K) (k : K) (v : List Bool) :
    Function.update (r.bank s) (.inl k) v = r.bank (Function.update s k v) := by
  funext i
  rcases i with l | z
  · by_cases h : l = k <;> simp [bank, h]
  · simp [bank]

/-- A zero tag selects only the low branch, preserving the caller's other registers. -/
theorem runs_select_false {k : K} {lo hi : Fragment K} {s u : Stacks K} {v : List Bool} {t : ℕ}
    (hs : s k = false :: v) (h : lo.Runs t (Function.update s k v) u) :
    (select k lo hi).Runs (t+1) s u := by
  apply Routine.runs_popCase_false (s := (select k lo hi).bank s) (tail := v) (Sum.inl k : K ⊕ (lo.Scratch ⊕ hi.Scratch)) _ _ _
    (show (select k lo hi).bank s (Sum.inl k) = _ from hs)
  erw [bank_pop (select k lo hi) s k v]
  apply lo.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩) h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i hn; cases i with | inl j => exact (hn (.inl j) rfl).elim | inr _ => rfl

/-- A one tag selects only the high branch. -/
theorem runs_select_true {k : K} {lo hi : Fragment K} {s u : Stacks K} {v : List Bool} {t : ℕ}
    (hs : s k = true :: v) (h : hi.Runs t (Function.update s k v) u) :
    (select k lo hi).Runs (t+1) s u := by
  apply Routine.runs_popCase_true (s := (select k lo hi).bank s) (tail := v) (Sum.inl k : K ⊕ (lo.Scratch ⊕ hi.Scratch)) _ _ _
    (show (select k lo hi).bank s (Sum.inl k) = _ from hs)
  erw [bank_pop (select k lo hi) s k v]
  apply hi.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩) h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i hn; cases i with | inl j => exact (hn (.inl j) rfl).elim | inr _ => rfl

/-- Consume a one marker before each body invocation, ending on an empty stream. -/
def each (k : K) (r : Fragment K) : Fragment K where
  Scratch := r.Scratch
  body := .ofRoutine (Routine.popLoop (.inl k) (fun _ => true) (.halt false) r.body.body)

/-- An exhausted input has one terminating pop. -/
theorem each_empty (k : K) (r : Fragment K) (s : Stacks K) (hs : s k = []) :
    (each k r).Runs 1 s s :=
  Routine.Runs.popLoop_empty (s := r.bank s) (Sum.inl k : K ⊕ r.Scratch) (fun _ => true) (Routine.halt false) r.body.body
    (show r.bank s (Sum.inl k) = _ from hs)

/-- The next marked iteration costs exactly one additional pop. -/
theorem each_cons {k : K} {r : Fragment K} {s u v : Stacks K} {rest : List Bool} {t d : ℕ}
    (hs : s k = true :: rest) (hr : r.Runs t (Function.update s k rest) u)
    (hnext : (each k r).Runs d u v) : (each k r).Runs (1+t+d) s v := by
  apply Routine.Runs.popLoop_true_continue (s := r.bank s) (mid := r.bank u) (Sum.inl k : K ⊕ r.Scratch) (fun _ => true) (Routine.halt false) r.body.body
    (show r.bank s (Sum.inl k) = true :: rest from hs) rfl _ hnext
  erw [bank_pop r s k rest]
  exact hr

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverRelativeChart

/-!
# Recovering the actual relative frame from the quotient

The chosen representative lies over the exact position tile. On the image of
the tile interior the choice is locally continuous. This open set has full
quotient Haar mass, and its representative coordinates have the required
product law.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open UpperHalfPlane Set MeasureTheory Filter Hecke
open scoped Topology

/-- The tie-resolved representative of a frame coset. -/
noncomputable def quotientRepresentative : Cosets (lattice 1) → SL :=
  Quotient.lift relativeFrame fun x y h => by
    obtain ⟨b,hb⟩ := QuotientGroup.rightRel_apply.mp h
    have he : y = gammaSL 1 b * x := by rw [hb]; group
    rw [he,relativeFrame_translate]

/-- A representative already over the chosen base tile is fixed by normalization. -/
theorem relativeFrame_fixed {x : SL} (hx : x • I ∈ planeTile 0) : relativeFrame x = x := by
  have h1 : toBaseTile (x • I) = 1 := (existsUnique_mem_planeTile 0 _).unique
    (toBaseTile_mem _) (by simpa using hx)
  simp [relativeFrame,h1]

/-- The representative is Borel on the whole quotient, including the tie choices. -/
theorem quotientRepresentative_measurable : Measurable quotientRepresentative := by
  apply measurable_from_quotient.mpr
  change Measurable relativeFrame
  apply Measurable.mul _ measurable_id
  let A (b : gamma 1) := {x : SL | gammaSL 1 b • (x • I) ∈ planeTile 0}
  have hA (b : gamma 1) : MeasurableSet (A b) := (planeTile_measurable 0).preimage
    (show Continuous (fun x : SL => gammaSL 1 b • (x • I)) by fun_prop).measurable
  intro S hS
  have h : (fun x : SL => gammaSL 1 (toBaseTile (x • I))) ⁻¹' S =
      ⋃ b : {b : gamma 1 // gammaSL 1 b ∈ S}, A b := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨⟨toBaseTile (x • I),hx⟩,toBaseTile_mem _⟩
    · intro hx
      obtain ⟨b,hb⟩ := mem_iUnion.mp hx
      have he := (existsUnique_mem_planeTile 0 _).unique (toBaseTile_mem _) hb
      change gammaSL 1 (toBaseTile (x • I)) ∈ S
      rw [he]
      exact b.property
  change MeasurableSet ((fun x : SL => gammaSL 1 (toBaseTile (x • I))) ⁻¹' S)
  rw [h]
  exact MeasurableSet.iUnion fun b => hA b

/-- Representative coordinates vary continuously at every frame over the tile interior. -/
theorem quotientRepresentative_continuousAt {x : SL} (hx : x • I ∈ interior (planeTile 0)) :
    ContinuousAt quotientRepresentative (coset (lattice 1) x) := by
  apply (coset_openQuotient (lattice 1)).continuousAt_comp_iff.mp
  apply continuousAt_id.congr
  filter_upwards [(show Continuous (fun x : SL => x • I) by fun_prop).continuousAt
    (isOpen_interior.mem_nhds hx)] with y hy
  exact (relativeFrame_fixed (interior_subset hy)).symm

/-- The normalized quotient law over the base position tile. -/
noncomputable def baseHaar : Measure (Cosets (lattice 1)) :=
  tileHaar (lattice 1) (((volume : Measure UpperHalfPlane) (planeTile 0))⁻¹ • frameVolume)
    (positionFrameTile 0)

instance baseHaar_probability : IsProbabilityMeasure baseHaar :=
  tileHaar_probability 1 _ (positionFrameTile_mass 0)

instance baseHaar_openPos : baseHaar.IsOpenPosMeasure := by
  have hn := Measure.IsHaarMeasure.smul frameVolume
    (ENNReal.inv_ne_zero.mpr (planeTile_volume_ne_top 0))
    (ENNReal.inv_ne_top.mpr (planeTile_volume_ne_zero 0))
  exact tileHaar_openPos 1 _ (exact_position_frame_tile 0).1 (exact_position_frame_tile 0).2

private theorem positionLaw_ae_interior : ∀ᵐ p ∂positionLaw 0, p ∈ interior (planeTile 0) := by
  have hmem : ∀ᵐ p ∂positionLaw 0, p ∈ planeTile 0 :=
    Measure.ae_smul_measure (ae_restrict_mem (planeTile_measurable 0)) _
  have hnull : positionLaw 0 (frontier (planeTile 0)) = 0 := by
    apply le_antisymm _ bot_le
    apply (positionLaw_le 0 _).trans
    simp [Measure.smul_apply,Epoch.planeTile_frontier_null]
  filter_upwards [hmem,measure_eq_zero_iff_ae_notMem.mp hnull] with p hp hn
  exact (mem_interior_iff_notMem_frontier hp).mpr hn

/-- Normalization is continuous almost everywhere for the actual invariant quotient measure. -/
theorem quotientRepresentative_ae_continuous : ∀ᵐ x ∂baseHaar, ContinuousAt quotientRepresentative x := by
  let U := coset (lattice 1) '' (fun x : SL => x • I) ⁻¹' interior (planeTile 0)
  have hu : IsOpen U := (coset_openQuotient (lattice 1)).isOpenMap _
    (isOpen_interior.preimage (by fun_prop))
  have h : ∀ᵐ x ∂baseHaar, x ∈ U := by
    rw [baseHaar,quotient_frame_disintegration]
    apply (ae_map_iff ((coset_openQuotient (lattice 1)).continuous.comp frameCoordinates.symm.continuous).measurable.aemeasurable (p := fun q => q ∈ U) hu.measurableSet).mpr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae positionLaw_ae_interior] with p hp
    refine ⟨frameCoordinates.symm p,?_,rfl⟩
    change (p.1.toSL2R * spin p.2) • I ∈ interior (planeTile 0)
    simpa [mul_smul,spin_fixes_I] using hp
  filter_upwards [h] with q hq
  obtain ⟨x,hx,rfl⟩ := hq
  exact quotientRepresentative_continuousAt hx

/-- Recovering position and rotation from a random quotient frame gives exactly
the independent normalized position and angular Haar laws. -/
theorem quotient_coordinates_preserving :
    MeasurePreserving (frameCoordinates ∘ quotientRepresentative) baseHaar
      ((positionLaw 0).prod Epoch.angularHaar) := by
  refine ⟨frameCoordinates.continuous.measurable.comp quotientRepresentative_measurable,?_⟩
  rw [baseHaar,quotient_frame_disintegration,Measure.map_map
    (frameCoordinates.continuous.measurable.comp quotientRepresentative_measurable)
    ((coset_openQuotient _).continuous.comp frameCoordinates.symm.continuous).measurable]
  have he : (frameCoordinates ∘ quotientRepresentative) ∘ (coset (lattice 1) ∘ frameCoordinates.symm)
      =ᵐ[(positionLaw 0).prod Epoch.angularHaar] id := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae positionLaw_ae_interior] with p hp
    change frameCoordinates (relativeFrame (frameCoordinates.symm p)) = p
    rw [relativeFrame_fixed, frameCoordinates.apply_symm_apply]
    change (p.1.toSL2R * spin p.2) • I ∈ planeTile 0
    simpa [mul_smul,spin_fixes_I] using interior_subset hp
  rw [Measure.map_congr he, Measure.map_id]

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedPoolCircuit

/-! # Computing simultaneous seed pool sizes

The incoming widths of the permuted direction bins determine the number of whole crossing
blocks available at a seed. This circuit computes the minimum, integer quotient and common
width on the same binary representation as the sparse histogram and clipping passes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open VPVNP.VerifierNetwork ParseBatchSort Word Shortening.SeedIntervals
open scoped Classical

private def minimumExpr {D : ℕ} [NeZero D] : List (Fin D) → WidthExpr (Fin D)
  | [] => .field 0
  | i :: rest => .binary .minimum (.field i) (minimumExpr rest)

private theorem minimum_lower {D : ℕ} [NeZero D] (x : Fin D → ℕ) (a : ℕ)
    (h : ∀ i, a ≤ x i) (is : List (Fin D)) : a ≤ (minimumExpr is).eval x := by
  induction is with
  | nil => exact h 0
  | cons i is ih => exact le_min (h i) ih

private theorem minimum_upper {D : ℕ} [NeZero D] (x : Fin D → ℕ) {i : Fin D}
    {is : List (Fin D)} (h : i ∈ is) : (minimumExpr is).eval x ≤ x i := by
  induction is with
  | nil => simp at h
  | cons j is ih =>
    rcases List.mem_cons.mp h with rfl | hi
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hi)

private theorem least_le {D : ℕ} [NeZero D] (x : Fin D → ℕ) (i : Fin D) :
    Epoch.leastCount x ≤ x i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem x (Finset.mem_univ i))

private theorem least_attained {D : ℕ} [NeZero D] (x : Fin D → ℕ) :
    ∃ i, x i = Epoch.leastCount x := by
  classical
  obtain ⟨i, _, h⟩ := Finset.mem_image.mp
    (Finset.min'_mem _ (Finset.univ_nonempty.image x))
  exact ⟨i,h⟩

private theorem minimum_eq {D : ℕ} [NeZero D] (x : Fin D → ℕ) :
    (minimumExpr (List.finRange D)).eval x = Epoch.leastCount x := by
  obtain ⟨i,hi⟩ := least_attained x
  exact le_antisymm (hi ▸ minimum_upper x (List.mem_finRange i))
    (minimum_lower x _ (least_le x) _)

private theorem least_div {D : ℕ} [NeZero D] (x : Fin D → ℕ) (k : ℕ) :
    Epoch.leastCount (fun i => x i / k) = Epoch.leastCount x / k := by
  obtain ⟨i,hi⟩ := least_attained x
  obtain ⟨j,hj⟩ := least_attained (fun i => x i / k)
  exact le_antisymm (by simpa only [hi] using least_le (fun i => x i / k) i)
    (by rw [← hj]; exact Nat.div_le_div_right (least_le x j))

private theorem minimum_fits {D : ℕ} [NeZero D] (w : ℕ) (x : Fin D → ℕ)
    (h : ∀ i, x i < 2^w) (is : List (Fin D)) : (minimumExpr is).Fits w x := by
  induction is with
  | nil => exact h 0
  | cons i is ih => exact ⟨h i, ih, (min_le_left _ _).trans_lt (h i)⟩

/-- Public expression for multiplication by a fixed small layout constant. -/
def scaleExpr {I : Type*} (i : I) : ℕ → WidthExpr I
  | 0 => .const 0
  | k+1 => .binary .add (scaleExpr i k) (.field i)

/-- Scaling reads one field and returns its full natural multiple. -/
theorem scale_eval {I : Type*} (x : I → ℕ) (i : I) (k : ℕ) :
    (scaleExpr i k).eval x = k*x i := by
  induction k with
  | zero => simp [scaleExpr,WidthExpr.eval]
  | succ k ih => simp [scaleExpr,WidthExpr.eval,Op.apply,ih,Nat.succ_mul]

/-- Every intermediate multiple fits whenever the field and final product fit. -/
theorem scale_fits {I : Type*} (w : ℕ) (x : I → ℕ) (i : I) (k : ℕ)
    (h : x i < 2^w) (hk : k*x i < 2^w) : (scaleExpr i k).Fits w x := by
  induction k with
  | zero => exact Nat.two_pow_pos _
  | succ k ih =>
    rw [Nat.succ_mul] at hk
    exact ⟨ih (by omega), h, by simpa only [Op.apply, WidthExpr.eval, scale_eval] using hk⟩

/-- The first word is the actual profile multiplicity and the second is the width selected
in each direction. The polynomial depends only on the fixed crossing dimension and block
width. -/
theorem seed_frames (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C e : ℕ, ∀ w, ∃ f : Frame (Fin D × Fin w) (Fin w ⊕ Fin w),
      f.size ≤ C*(w+1)^e ∧ ∀ x : Fin D × Fin w → Bool,
        let cnt := fun i => value (fun j => x (i,j))
        let b := Epoch.leastCount (fun i => cnt i / D) / m
        value (f.eval x ∘ Sum.inl) = b ∧ value (f.eval x ∘ Sum.inr) = b*m := by
  obtain ⟨c,e,hd⟩ := fixed_division_frames (D*m) (Nat.mul_pos (NeZero.pos _) hm)
  let q := minimumExpr (List.finRange D)
  let s := scaleExpr () m
  let constant := (q.nodes + s.nodes) * 100 + c
  refine ⟨constant, max 2 e, fun w => ?_⟩
  obtain ⟨div, hc, hv⟩ := hd w
  let mult := (s.frame w).subst (Frame.initial (fun i : Unit × Fin w => i.2))
  let both := Crossing.parallelFrame (Frame.initial (id : Fin w → Fin w)) mult
  let result := both.subst (div.subst (q.frame w))
  refine ⟨result, ?_, fun x => ?_⟩
  · simp only [result, Frame.subst_size, both, Crossing.parallelFrame_size, mult,
      Frame.initial_size, zero_add]

    have h₂ : (w+1)^2 ≤ (w+1)^(max 2 e) := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have he : (w+1)^e ≤ (w+1)^(max 2 e) := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hq := (q.frame_size w).trans (Nat.mul_le_mul_left q.nodes (Nat.mul_le_mul_left 100 h₂))
    have hs := (s.frame_size w).trans (Nat.mul_le_mul_left s.nodes (Nat.mul_le_mul_left 100 h₂))
    have hdiv := hc.trans (Nat.mul_le_mul_left c he)
    dsimp [constant]
    nlinarith only [hq,hs,hdiv]
  · let cnt := fun i => value (fun j => x (i,j))
    let y := (div.subst (q.frame w)).eval x
    let b := Epoch.leastCount (fun i => cnt i / D) / m
    have hq : value ((q.frame w).eval x) = Epoch.leastCount cnt :=
      (q.frame_value w x (minimum_fits w cnt (fun i => value_lt _) _)).trans (minimum_eq cnt)
    have hy : value y = b := by
      have hfun : y = div.eval ((q.frame w).eval x) := funext fun j => Frame.subst_eval _ _ _ _
      rw [hfun,hv,hq]
      simp only [b,least_div,Nat.div_div_eq_div_mul]
    have hb : b*m < 2^w := (Nat.div_mul_le_self _ _).trans_lt
      ((least_le (fun i => cnt i / D) 0).trans_lt ((Nat.div_le_self _ _).trans_lt (value_lt _)))
    let z := fun i : Unit × Fin w => y i.2
    have hsz : s.Fits w (fun u => value (fun j => z (u,j))) :=
      scale_fits w _ () m (value_lt _) (by change m * value y < 2^w; rw [hy,Nat.mul_comm]; exact hb)
    have hleft : result.eval x ∘ Sum.inl = y := by
      funext j
      simp [result, both, y, Frame.subst_eval, Crossing.parallelFrame_eval_inl]
    have hright : result.eval x ∘ Sum.inr = (s.frame w).eval z := by
      funext j
      simp only [Function.comp_apply,result,Frame.subst_eval,both,Crossing.parallelFrame_eval_inr,
        mult]
      congr 1
      funext i
      simp [z,y]
    refine ⟨hleft ▸ hy, ?_⟩
    rw [hright, s.frame_value w z hsz, scale_eval]
    change m * value y = b*m
    rw [hy,Nat.mul_comm]

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDeckCandidateMoments

/-! # Shared moment computations for the initial finite list of candidates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open PackedDeckScore ParseBatchSort VPVNP.VerifierNetwork

variable {B G : Type*} [Fintype B] [Fintype G] {m w : ℕ}

/-- The prior array, one raw tile array per candidate, and the cleared binwise rational means. -/
abbrev Input (B G : Type*) (m w : ℕ) :=
  (Option (Fin m) × B × G × Fin w) ⊕ (B × Fin w)

/-- Read a count in the prior array or in one finite candidate's array. -/
def inputCounts (x : Input B G m w → Bool) (p : Option (Fin m)) (t : B) (g : G) : ℕ :=
  value fun j => x (.inl (p,t,g,j))

/-- Cleared numerator of the previously centered mean plus the current mean. -/
def meanNumerator (x : Input B G m w → Bool) (t : B) : ℕ := value fun j => x (.inr (t,j))

/-- The four scalar inputs to the per-bin score formula. -/
def moment (x : Input B G m w → Bool) (i : Fin m) (t : B) : Fin 4 → ℕ :=
  ![meanNumerator x t, ∑ g, inputCounts x none t g, ∑ g, inputCounts x (some i) t g,
    ∑ g, inputCounts x (some i) t g * inputCounts x (some i) t g]

/-- Explicit gates for the three wide aggregations in one bin. -/
def momentCost (G : Type*) [Fintype G] (w C e : ℕ) : ℕ :=
  2 + 2*queryCost (batchBits G Unit) 0 (sumBits G w) + Fintype.card G*(C*(w+1)^e) +
    queryCost (batchBits G Unit) 0 (sumBits G (2*w))

/-- One compiled frame returns all four moments, reduced to the installed working width. -/
theorem exists_moments :
    ∃ C e : ℕ, ∀ (B : Type*) (G : Type*) [Fintype B] [Fintype G] (m w : ℕ) (i : Fin m) (t : B),
      ∃ f : Frame (Input B G m w) (Fin 4 × Fin w), f.size ≤ momentCost G w C e ∧
        ∀ x l, value (fun j => f.eval x (l,j)) = moment x i t l % 2^w := by
  obtain ⟨C,e,hdot⟩ := dotFrames
  refine ⟨C,e,?_⟩
  intro B G instB instG m w i t
  obtain ⟨dot,hd,he⟩ := hdot G w
  have hw : w ≤ sumBits G w := by simp [sumBits]
  have hw₂ : w ≤ sumBits G (2*w) := by dsimp [sumBits]; omega
  let single (p : Option (Fin m)) : Frame (Input B G m w) (Fin w) :=
    (Word.trim hw (sumFrame G w)).subst
      (Frame.initial (fun gj => .inl (p,t,gj.1,gj.2)))
  let src (a : G × (Fin w ⊕ Fin w)) : Input B G m w := .inl (some i,t,a.1, a.2.elim id id)
  let square := (Word.trim hw₂ dot).subst (Frame.initial src)
  let direct : Frame (Input B G m w) (Fin w) := Frame.initial (fun j => .inr (t,j))
  let fs : Fin 4 → Frame (Input B G m w) (Fin w) := ![direct,single none,single (some i),square]
  obtain ⟨all,hs,hv⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin 4 => Fin w) fs
  refine ⟨all.select (fun lj => ⟨lj.1,lj.2⟩), ?_, ?_⟩
  · simp only [Frame.select_size]
    apply hs.trans
    rw [Fin.sum_univ_four]
    change 1 + (direct.size + (single none).size + (single (some i)).size + square.size) ≤ _
    simp only [direct, single, square, Word.trim, Frame.subst_size, Frame.initial_size,
      Frame.select_size, zero_add, momentCost]
    have h := sumFrame_size G w
    omega
  · intro x l
    have sumval (p : Option (Fin m)) : value ((single p).eval x) = (∑ g, inputCounts x p t g) % 2^w := by
      let z := fun gj : G × Fin w => x (.inl (p,t,gj.1,gj.2))
      have hzin : (Frame.initial (fun gj : G × Fin w => Sum.inl (p,t,gj.1,gj.2))).eval x = z :=
        funext (Frame.initial_eval _ _)
      have hs' : (single p).eval x = (Word.trim hw (sumFrame G w)).eval z := by
        funext j
        simp only [single, Frame.subst_eval, hzin]
      rw [hs']
      exact (Word.trim_value hw (sumFrame G w) z).trans (congrArg (· % 2^w) (sumFrame_value G w z))
    have sqval : value (square.eval x) = (∑ g, inputCounts x (some i) t g * inputCounts x (some i) t g) % 2^w := by
      have hs' : square.eval x = (Word.trim hw₂ dot).eval
          ((Frame.initial src).eval x) := funext (Frame.subst_eval _ _ _)
      rw [hs', Word.trim_value, he]
      simp [Frame.initial_eval, src, inputCounts]
    simp only [Frame.select_eval, hv]
    fin_cases l
    · simpa [fs, direct, moment, meanNumerator] using (Nat.mod_eq_of_lt (value_lt (fun j => x (.inr (t,j))))).symm
    · exact sumval none
    · exact sumval (some i)
    · exact sqval

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDeckChoiceCircuit

/-! # First exact conditional minimum in a bounded list of translated candidates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckChoice

open PackedDeckScore ParseBatchSort VPVNP.VerifierNetwork CoverDeck

variable {B G H : Type*} [Fintype B] [Fintype G] [Fintype H] [DecidableEq H] [Group G] [Group H]

/-- A real Boolean circuit produces the one-hot first minimizing child for the manuscript's
conditional score. The centered-array means can be arbitrary rational numbers per relative bin. -/
theorem exists_choices :
    ∃ C e : ℕ, ∀ (B : Type*) (G : Type*) (H : Type*)
      [Fintype B] [Fintype G] [Fintype H] [DecidableEq H] [Group G] [Group H]
      (m k w : ℕ) (π : G →* H) (_ : Function.Surjective π) (index : H ↪ Fin (2^k)),
      ∃ f : Frame (Input B G H m k w) (Fin m),
        f.size ≤ 1 + m*childCost B G H k w C e + m*((15*scoreBits B H w+3)*m+1) ∧
        ∀ (x : Input B G H m k w → Bool) (child : Fin m → H) (base mean : B → ℚ),
          (∀ i v, translated x i v = (index (child i * v)).val) →
          (∀ side t v, histogram π (counts x side t) v < 2^w) →
          ∀ i, f.eval x i = true ↔ (List.finRange m).argmin
            (fun j => conditionalScore π (fun t g => (counts x false t g : ℚ) - base t)
              (fun t g => (counts x true t g : ℚ)) mean (child j)) = some i := by
  obtain ⟨C,e,h⟩ := exists_scores_uniform
  refine ⟨C,e,?_⟩
  intro B G H instB instG instH decH groupG groupH m k w π hπ index
  obtain ⟨score,hs,he⟩ := h B G H m k w π index
  refine ⟨(firstMin m (scoreBits B H w)).subst score, ?_, ?_⟩
  · rw [Frame.subst_size]
    exact Nat.add_le_add hs (firstMin_size ..)
  · intro x child base mean haddr fits i
    rw [Frame.subst_eval, firstMin_eval]
    let a (j : Fin m) := numerator π (counts x false) (counts x true) (child j)
    let b (j : Fin m) := conditionalScore π (fun t g => (counts x false t g : ℚ) - base t)
        (fun t g => (counts x true t g : ℚ)) mean (child j)
    have ha : (fun l => value (fun d => score.eval x (l,d))) = a := funext (he x child haddr fits)
    rw [ha]
    change (List.finRange m).argmin a = some i ↔ (List.finRange m).argmin b = some i
    rw [argmin_congr a b (fun j l => (score_le_iff π hπ _ _ base mean (child j) (child l)).symm)]

omit [Fintype H] [DecidableEq H] [Group H] in
/-- Reading a flagged ordinal recovers exactly the selected child in the manuscript's list. -/
theorem chosen_child {m : ℕ} (child : Fin m → H) (s : H → ℚ) {i : Fin m}
    (h : (List.finRange m).argmin (s ∘ child) = some i) :
    chooseResidue s (List.ofFn child) = some (child i) := by
  simp only [chooseResidue, argmin_map, h, Option.map_some]

end PackedDeckChoice

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDeckCandidateCompare

/-! # Comparing signed numerators by cross-adding nonnegative score channels -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open ParseBatchSort ParseBatchVerifier VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {m s : ℕ}

/-- The positive and negative score words at each original candidate ordinal. -/
abbrev ScorePin (m s : ℕ) := Fin m × Bool × Fin s

/-- Value of a score channel. The false tag is positive and the true tag is negative. -/
def channel (x : ScorePin m s → Bool) (i : Fin m) (neg : Bool) : ℕ := value fun j => x (i,neg,j)

private def field (i : Fin m) (neg : Bool) : Fin (s+1) → Expr (ScorePin m s) :=
  Fin.cons (.const false) (fun j => .input (i,neg,j))

private theorem field_value (x : ScorePin m s → Bool) (i : Fin m) (neg : Bool) :
    wordValue x (field i neg) = channel x i neg := by
  simp [wordValue, field, value, channel, StatementCircuit.Expr.eval]

private theorem field_size (i : Fin m) (neg : Bool) (j : Fin (s+1)) : (field i neg j).size = 1 := by
  exact Fin.cases rfl (fun _ => rfl) j

private noncomputable def cross (m s : ℕ) : Frame (ScorePin m s) ((Fin m × Fin m) × Fin (s+1)) :=
  (Frame.initial id).step fun ijb => addWord (field ijb.1.1 false) (field ijb.1.2 true) ijb.2

private theorem cross_value (x : ScorePin m s → Bool) (i j : Fin m) :
    value (fun b => (cross m s).eval x ((i,j),b)) = channel x i false + channel x j true := by
  have hid : (Frame.initial (id : ScorePin m s → _)).eval x = x := funext (Frame.initial_eval id x)
  simp only [cross, Frame.step_eval, hid]
  change wordValue x (addWord _ _) = _
  have h₁ := value_lt (fun j : Fin s => x (i,false,j))
  have h₂ := value_lt (fun b : Fin s => x (j,true,b))
  rw [addWord_value, field_value, field_value]
  simp only [field_value, channel, pow_succ]
  omega

private def before (i : Fin m) : Expr ((Fin m × Fin m) × Fin (s+1)) :=
  every fun j : Fin m => if j < i then .not (leExpr (fun k => ((j,i),k)) (fun k => ((i,j),k)))
    else leExpr (fun k => ((i,j),k)) (fun k => ((j,i),k))

/-- One-hot first minimum with exact comparisons of signed channels, including ties. -/
noncomputable def compare (m s : ℕ) : Frame (ScorePin m s) (Fin m) := (cross m s).step before

theorem compare_size (m s : ℕ) : (compare m s).size ≤
    m*m*(s+1)*(16*(s+1)+22) + m*((15*(s+1)+3)*m+1) := by
  have hs := Frame.step_size_le (Frame.initial (id : ScorePin m s → _))
    (fun ijb : (Fin m × Fin m) × Fin (s+1) => addWord (field ijb.1.1 false) (field ijb.1.2 true) ijb.2)
    (16*(s+1)+22) (fun ijb => sumWord_size_le false _ _ 1 (fun j => (field_size ..).le) (fun j => (field_size ..).le) ijb.2)
  change (cross m s).size ≤ _ at hs
  simp only [Frame.initial_size, zero_add, Fintype.card_fin, Fintype.card_prod] at hs
  have hb (i : Fin m) : (before (s := s) i).size ≤ (15*(s+1)+3)*m+1 := by
    apply every_size _ (15*(s+1)+2)
    intro j
    split <;> simp [StatementCircuit.Expr.size, leExpr_size]
  have hc := Frame.step_size_le (cross m s) before _ hb
  simpa only [compare, Fintype.card_fin] using hc.trans (Nat.add_le_add_right hs _)

/-- The hardware comparison agrees with the actual first minimum of any score function whose
weak order is that of the cross sums. -/
theorem compare_eval {S : Type*} [LinearOrder S] (x : ScorePin m s → Bool) (f : Fin m → S)
    (order : ∀ i j, channel x i false + channel x j true ≤ channel x j false + channel x i true ↔ f i ≤ f j)
    (i : Fin m) : (compare m s).eval x i = true ↔ (List.finRange m).argmin f = some i := by
  let z := (cross m s).eval x
  have val (i j : Fin m) : value (z ∘ (fun b => ((i,j),b))) = channel x i false + channel x j true := cross_value x i j
  have one (j : Fin m) : ((if j < i then StatementCircuit.Expr.not (leExpr (fun k => ((j,i),k)) (fun k => ((i,j),k)))
        else leExpr (fun k => ((i,j),k)) (fun k => ((j,i),k)))).eval z = true ↔
      if j < i then f i < f j else f i ≤ f j := by
    by_cases h : j < i <;> simp [h, StatementCircuit.Expr.eval, leExpr_eval, val, order]
  rw [compare, Frame.step_eval]
  change (before i).eval z = true ↔ _
  simp only [before, every_eval, one, List.argmin_eq_some_iff, List.mem_finRange, true_and,
    true_implies, List.idxOf_finRange]
  constructor
  · intro h
    constructor
    · intro j
      by_cases hji : j < i
      · exact (show f i < f j by simpa [hji] using h j).le
      · simpa [hji] using h j
    · intro j hj
      by_contra! hji
      have hlt : j < i := hji
      exact (not_lt_of_ge hj) (by simpa [hlt] using h j)
  · rintro ⟨hm,ht⟩ j
    by_cases hji : j < i
    · rw [ite_eq_left hji]
      exact lt_of_not_ge (fun h => hji.not_ge (ht j h))
    · simpa [hji] using hm j

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckFrameOperations

/-! # Multiplication and projection on deck wires

Both operands to the multiplier are variable inputs. The lower-depth
projection shares one modular-remainder procedure across all depth pairs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting RationalHitting.StackLanguage BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

/-- One polynomial-size circuit multiplies any two independently supplied
deck elements at the specified depth. -/
theorem deckMul_frames :
    ∃ C e : ℕ, ∀ l : ℕ, ∃ f : Frame (Slots (width l) ⊕ Slots (width l)) (Slots (width l)),
      f.size ≤ C*(l+1)^e ∧ ∀ x y : Deck l,
      f.eval (Sum.elim (deckWires l x) (deckWires l y)) = deckWires l (x*y) := by
  obtain ⟨C,e,hce⟩ := binaryProduct_frames
  let w : TimeBound := 30*TimeBound.variable
  let v : TimeBound := 80*TimeBound.variable
  let budget : TimeBound := 30*v*(w+1) + 3*v + .const C * TimeBound.variable^e
  obtain ⟨D,k,_,_,hbudget⟩ := budget.growth
  refine ⟨D,k,?_⟩
  intro l
  let W := 80*(l+1)
  let header := codeWord (7^l).bits
  obtain ⟨mul,hs,hm⟩ := hce l
  let pair := pairCodeFrame (width l) (width l) W
  let pre := prependFrame W W header
  refine ⟨mul.subst (pre.subst pair), ?_, ?_⟩
  · have h := hbudget (l+1) (by omega)
    simp only [budget,w,v,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,
      TimeBound.eval_const,TimeBound.eval_variable,TimeBound.eval_pow] at h
    exact (show (mul.subst (pre.subst pair)).size ≤ 30*W*(width l+1) + 3*W + C*(l+1)^e by
      simp only [Frame.subst_size]
      exact Nat.add_le_add (Nat.add_le_add (pairCodeFrame_size ..) (prependFrame_size ..)) hs).trans h
  · intro x y
    let X := (deckAddress l x).val
    let Y := (deckAddress l y).val
    let fields := pairCode id id (word l X,word l Y)
    have hf : fields.length ≤ W := by
      have hx := binaryProduct_input_length l X Y
      change (header ++ fields).length+1 ≤ W at hx
      rw [List.length_append] at hx
      omega
    have hp := pairCodeFrame_correct (Wout := W) (word l X) (word l Y) (word_length ..) (word_length ..)
    have hpre := prependFrame_correct W W header fields hf
    funext i
    change (mul.subst (pre.subst pair)).eval (Sum.elim (padded _ (word l X)) (padded _ (word l Y))) i = _
    rw [Frame.subst_eval]
    have both := funext (Frame.subst_eval pre pair (Sum.elim (padded _ (word l X)) (padded _ (word l Y))))
    rw [both,hp,hpre]
    have hout := congrFun (hm X Y) i
    change mul.eval (padded W (header ++ fields)) i = wires l (X*Y) i at hout
    change _ = wires l (deckAddress l (x*y)).val i
    rw [map_mul]
    exact hout

private abbrev ModCoords := {m : ℕ // 0 < m} × BinaryCoords

private theorem reduce_poly : Poly (fun z : ModCoords => Cover.Frame.lowCoords z.1.val z.2) := by
  have rem {f : ModCoords → ℕ} (hf : Poly f) : Poly (fun p => f p % p.1.val) :=
    modularRemainder_poly.comp (hf.pair Poly.fst)
  exact (rem (by fun_prop)).pair ((rem (by fun_prop)).pair ((rem (by fun_prop)).pair (rem (by fun_prop))))

private theorem reduction_correct {k l : ℕ} (h : k ≤ l) (x : Deck l) :
    Cover.Frame.lowCoords (7^k) (binaryCoords l (deckAddress l x).val) =
      binaryCoords k (deckAddress k (deckReduction h x)).val := by
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective ((gamma l).subgroupOf (gamma 1)) x
  exact Cover.Frame.lowCoords_correct h v.val.val

/-- A polynomial number of shared gates, uniform over every shallower level,
projects a depth-`l` tile to its actual lower quotient. -/
theorem deckReduction_frames :
    ∃ C e : ℕ, ∀ (l k : ℕ) (h : k ≤ l), ∃ f : Frame (Slots (width l)) (Slots (width k)),
      f.size ≤ C*(l+1)^e ∧ ∀ x : Deck l, f.eval (deckWires _ x) = deckWires _ (deckReduction h x) := by
  obtain ⟨p⟩ := reduce_poly
  let wt : TimeBound := 40*TimeBound.variable
  obtain ⟨C,e,hce⟩ := procedureFrames p wt
  let budget : TimeBound := 3*wt + .const C * TimeBound.variable^e
  obtain ⟨D,z,_,_,hb⟩ := budget.growth
  refine ⟨D,z,?_⟩
  intro l k h
  let W := 40*(l+1)
  let pre := codeWord (7^k).bits
  let prep := prependFrame (width l) W pre
  let run := programFrame p.program p.input p.output W (p.bound.eval W)
  have hw : width k ≤ W := by dsimp [width,W]; omega
  let pick (j : Slots (width k)) : Slots W := (j.1.castLE hw,j.2)
  refine ⟨(run.subst prep).select pick, ?_, ?_⟩
  · have hs : run.size ≤ C*(l+1)^e := hce l
    have hh := hb (l+1) (by omega)
    simp only [budget,wt,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,
      TimeBound.eval_const,TimeBound.eval_variable,TimeBound.eval_pow] at hh
    simpa only [Frame.select_size,Frame.subst_size] using
      (Nat.add_le_add (prependFrame_size (width l) W pre) hs).trans hh
  · intro x
    let X := (deckAddress l x).val
    let src : ModCoords := (⟨7^k,by positivity⟩,binaryCoords l X)
    obtain ⟨t,ht,he⟩ := p.correct src
    have hs : (code src).length+1 ≤ W := by
      change (pre ++ word l X).length+1 ≤ W
      have hx := word_length l X
      have hm := modulus_length k
      simp only [pre,List.length_append,codeWord_length,W,width] at hx ⊢
      omega
    have hv := programFrame_correct p.program p.input p.output he (W := W) (by omega) (ht.trans (p.bound.monotone hs))
    have hpre := prependFrame_correct (width l) W pre (word l X) (word_length ..)
    funext i
    change ((run.subst prep).select pick).eval (padded (width l) (word l X)) i = _
    rw [Frame.select_eval,Frame.subst_eval,hpre]
    have heval := congrFun hv (pick i)
    change _ = padded W (code (Cover.Frame.lowCoords (7^k) (binaryCoords l X))) (pick i) at heval
    rw [reduction_correct h x] at heval
    exact heval

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellProfileDepth

/-! # Fixed interpreter depths for the complete profile descriptor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix
open CellMacro.Address (depth)

private theorem wordIs_fitsAddr («as» : List NatExpr) (j d : ℕ) (h : ∀ a ∈ «as», depth a+1 ≤ d) :
    (wordIs «as» j).FitsAddr d := by
  induction «as» generalizing j with
  | nil => trivial
  | cons a «as» ih =>
    refine ⟨(Term.equal_fitsAddr ..).mpr ⟨h _ List.mem_cons_self,trivial⟩,
      ih _ (fun a ha => h _ (.tail _ ha))⟩

/-- A match uses the fixed-depth port formula with one stack-offset adjustment. -/
theorem selectTerm_fitsAddr (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) {d : ℕ}
    (hd : depth i+5 ≤ d) : (selectTerm off p w t i).FitsAddr d := by
  apply wordIs_fitsAddr
  intro a ha
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
  simp [portExpr,Port.expr,depth]; omega

private theorem rangeGen_fitsDepth (off copies : ℕ) (s : Port) (w t : ℕ) :
    (rangeGen off copies s w t).FitsDepth 8 3 := by
  refine ⟨by decide,by simp [depth],Term.guard_fitsDepth _ (Term.any_fitsAddr _ _ ?_) _⟩
  intro f hf
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
  exact selectTerm_fitsAddr _ _ _ _ _ (by decide)

private theorem termGen_fitsDepth (base off copies : ℕ) (s : Port) (w t adv : ℕ) :
    (termGen base off copies s w t adv).FitsDepth 8 3 := by
  constructor
  · exact generator_fitsDepth _ _ _ _ (by decide) (selectTerm_fitsAddr _ _ _ _ _ (by decide)) (by decide)
  · apply Term.guard_fitsDepth
    split <;> simp [Term.FitsAddr,flagTerm,depth]

private theorem routeGen_fitsDepth (base off copies : ℕ) (s : Port) (w terms : ℕ) (r : Route) :
    (routeGen base off copies s w terms r).FitsDepth 8 3 := by
  refine ⟨Term.guard_fitsDepth (.lit _) trivial _,by decide,by simp [depth],by decide,by simp [depth],by decide,by simp [depth],?_⟩
  apply Term.guard_fitsDepth
  simp only [laneTest,Term.implies,Term.FitsAddr,Term.equal_fitsAddr]
  refine ⟨⟨selectTerm_fitsAddr _ _ _ _ _ (by decide),?_⟩,?_,?_⟩ <;>
    simp [flagTerm,Term.FitsAddr,depth,portExpr,Port.expr]

/-- Three lexical branch/loop levels and eight arithmetic levels suffice for every
profile, regardless of the histogram, route count, repeated copies and wire offsets. -/
theorem profileGen_fitsDepth (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ)
    (routes : List Route) : (profileGen base off copies s w hist routes).FitsDepth 8 3 := by
  refine ⟨rangeGen_fitsDepth .., sequence_fitsDepth _ ?_, sequence_fitsDepth _ ?_⟩
  · intro x hx; obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact termGen_fitsDepth ..
  · intro x hx; obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
    exact routeGen_fitsDepth ..

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end
