module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import Mathlib.Logic.Function.Basic
public import Lean
public import Mathlib.Lean.Expr.Basic
public import OAI.Computability.VPVNP.CNFNormalization
public import OAI.Computability.VPVNP.ExactOnePadding
public import OAI.Computability.VPVNP.HCWeighted
public import OAI.Computability.VPVNP.PermanentWeighted
public import OAI.Computability.VPVNP.CompleteFieldDescent
public import Mathlib.RingTheory.Localization.Away.Basic
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPostInputMap

/-! # Keeping the inputs of a dependent post-call procedure -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

universe v i e c

variable {Op : Prop} {Values : Type v} {Pin : Type i} {Entries : Values → Type e}
    {Checks : (values : Values) → Pin → Entries values → Type c}
    {Post Charge : (values : Values) → (pin : Pin) → (entries : Entries values) →
      Checks values pin entries → Prop}

/-- The original operational condition and post-call inputs, with the
specified conclusion at the original pin. The operand fixes all the input
types even when they contain previously selected physical return data. -/
def PostInputTarget
    (_ : Op → ∀ values pin entries checks, Post values pin entries checks → Charge values pin entries checks)
    (atPin : Pin → Prop) : Prop :=
  Op → ∀ values pin entries checks, Post values pin entries checks → atPin pin

/-- First read the earned charge and then apply it to the chosen conclusion,
keeping the same operational witness, route data, and pin. -/
theorem PostInputTarget.map {atPin : Pin → Prop}
    (receive : Op → ∀ values pin entries checks, Post values pin entries checks → Charge values pin entries checks)
    (finish : Op → ∀ values pin entries checks, Charge values pin entries checks → atPin pin) :
    PostInputTarget receive atPin :=
  fun op values pin entries checks post => finish op values pin entries checks (receive op values pin entries checks post)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReturnedWriterEligibilityTerm

/-! # Applying the eligibility test to the actual writer observation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term Tactic

/-- Pair the observed range proof with the forward direction of the
eligibility equivalence, applied to the native capacity observation.
Its two middle propositions are checked by the kernel on the issued data. -/
private def fromRegisteredEligibility (guard eligible : Expr) : MetaM Expr := do
  let some tests ← whnfUntil (← inferType guard) ``And
    | throwError "expected the returned native range and capacity proofs"
  let some equivalence ← whnfUntil (← inferType eligible) ``Iff
    | throwError "expected the original declaration's eligibility equivalence"
  let sides := equivalence.getAppArgs
  let accepted := mkAppN (Lean.mkConst ``Iff.mp) #[sides[0]!, sides[1]!, eligible, .proj ``And 1 guard]
  return mkAppN (Lean.mkConst ``And.intro) #[tests.getAppArgs[0]!, sides[1]!, .proj ``And 0 guard, accepted]

/-- Apply the checked original eligibility test to the actual writer's
range and capacity observations. -/
elab "registeredEligibility% " guard:term:max eligible:term:max : term => do
  fromRegisteredEligibility (← Term.elabTerm guard none) (← Term.elabTerm eligible none)

/-- Finish the original range and eligibility goal with the proof carried by
the returned writer. -/
elab "close_registered_eligibility " guard:term:max eligible:term:max : tactic => withMainContext do
  let result ← fromRegisteredEligibility (← Term.elabTerm guard none) (← Term.elabTerm eligible none)
  (← getMainGoal).assign result
  replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalInstalledReturnMemory

/-! # The geometry memory of the recorded native return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Lean Elab Term Meta

/-- Apply an installed-return theorem using the memory in the site's recorded
equality. This retains the original return and supplies its memory argument
without inferring the selected site's physical layout again. -/
elab (name := recordedReturnMemory) "recordedReturnMemory%" fn:term:max ret:term:max
    recorded:term:max : term => do
  let applyReturn ← elabTerm fn none
  let original ← elabTerm ret none
  let site ← elabTerm recorded none
  let memory ← mkProjection site `geometryMemory
  let some equality ← whnfUntil (← inferType memory) ``Eq |
    throwError "expected the recorded return's geometry memory equality"
  return mkAppN applyReturn #[original, equality.getAppArgs[1]!, memory]

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalStoredReportShape

/-! # The source parameters carried by an original funded report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.SignedCalendarAt

open Lean Meta Elab Term

/-- Form a dependent package for the original source parameters of a funded
report. The supplied site parameters stay fixed at their physical values.
The last field is the original report's entire certified subtype. -/
partial def originalStoredReportTypeAt (pointType : Expr) (fixed : Array (Name × Expr)) : MetaM Expr := do
  let .forallE name ty body bi ← whnf pointType | throwError "missing the original funded report"
  let key := name.eraseMacroScopes
  if key == `original then
    unless (← whnfUntil ty ``Subtype).isSome do throwError "expected the certified funded report"
    return ty
  if let some (_, value) := fixed.find? (fun arg => arg.1 == key) then
    return ← originalStoredReportTypeAt (body.instantiate1 value) fixed
  unless #[`E,`I,`P,`iP,`bank,`fit,`cells,`emission,`Seed,`seed,`native].contains key || bi.isInstImplicit do
    throwError "unexpected unbundled report operand {name}"
  withLocalDecl name bi ty fun x => do
    let rest ← originalStoredReportTypeAt (body.instantiate1 x) fixed
    let fibre ← mkLambdaFVars #[x] rest
    return mkApp2 (mkConst ``PSigma [← getLevel ty, ← getLevel rest]) ty fibre

/-- Extract the original `Subtype` from its dependent package of source
parameters. This projection retains the supplied report itself. -/
partial def storedReportAtOriginalSite (x : Expr) : MetaM Expr := do
  let ty ← whnf (← inferType x)
  if ty.isAppOf ``Subtype then return x
  unless ty.isAppOf ``PSigma do throwError "expected the stored field and its funded report"
  storedReportAtOriginalSite (mkProj ``PSigma 1 x)

/-- The certified original report at a single registered site. -/
elab "storedOriginalReportAt%" point:term:max : term => do
  storedReportAtOriginalSite (← elabTerm point none)

end Diagonal.SignedCalendarAt

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPublishedOwnerRead

/-! # The stored receiving word at the owner of the published site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

/-- Read the receiving team's word through the actual owner's projection on an installed frame. -/
theorem publishedOwnerWord {cells teams : Nat} {installed configured : Nat → Fin teams}
    {word : Fin cells → Nat} (projection : installed=configured)
    (read : ∀ c, word c=(installed c.val).val) :
    ∀ c, word c=(configured c.val).val :=
  fun c => (read c).trans (congrArg Fin.val (congrFun projection c.val))

open Lean Meta Elab Term

/-- Apply the published-owner equality to the same finite cell and stored word. The word and both
owner tables are read from the supplied register observation and the actual writer projection. -/
elab "publishedOwnerRead% " read:term:max " via " projection:term:max : term => do
  let observed ← elabTerm read none
  let projected ← elabTerm projection none
  let some ownerEq ← whnfUntil (← inferType projected) ``Eq | throwError "expected the installed owner projection"
  let installed := ownerEq.getAppArgs[1]!
  let configured := ownerEq.getAppArgs[2]!
  forallBoundedTelescope (← inferType observed) (some 1) fun atCell observation => do
    unless atCell.size == 1 do throwError "expected an observation of every finite cell"
    let c := atCell[0]!
    let some cellType ← whnfUntil (← inferType c) ``Fin | throwError "expected the physical cell index"
    let some wordEq ← whnfUntil observation ``Eq | throwError "expected the stored receiving word"
    let some teamType ← whnfUntil (← inferType (mkApp installed (mkProj ``Fin 0 c))) ``Fin |
      throwError "expected the finite team recorded by the installed owner"
    let words ← mkLambdaFVars atCell wordEq.getAppArgs[1]!
    return mkAppN (mkConst ``publishedOwnerWord) #[cellType.getAppArgs.back!,teamType.getAppArgs.back!,
      installed,configured,words,projected,observed]

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReportOpeningDomainTerm

/-! # Quantifying the returned team histories of a report opener -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term

/-- Bind the operands of a physical opening test and name its proposition at those
operands. This retains the original dependent types when the opening is available
only at one exterior, ownership scan and report return. -/
syntax "atReportOpening% " term:max " with " ident+ " as " ident " => " term : term

elab_rules : term
  | `(atReportOpening% $test with $ids:ident* as $atReturn => $body) => do
    let opening ← elabTerm test (some (mkSort .zero))
    let rec bind (index : Nat) (current : Expr) : TermElabM Expr := do
      if h : index < ids.size then
        let .forallE _ domain tail info ← whnf current | throwError "expected a physical opening operand"
        withLocalDecl ids[index].getId info domain fun value => do
          let result ← bind (index+1) (tail.instantiate1 value)
          mkLambdaFVars #[value] result
      else
        withLetDecl atReturn.getId (mkSort .zero) current fun point => do
          let result ← elabTerm body none
          mkLetFVars #[point] result
    bind 0 opening

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalRecordedApplicationTerm

/-! # Recovering a native operation from its returned data

Both a retained reporter and its earlier writer store the indices needed by their
joint operations. Recovering the argument positions on the general declaration
first avoids searching for those indices in a complete calibrated circuit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.RecordedApplication

open Lean Meta

private def throughBinder (type : Expr) (last : Name) (count : Nat := 0) : MetaM Nat := do
  match type with
  | .forallE name _ body _ =>
    if name == last then return count + 1
    throughBinder body last (count + 1)
  | _ => throwError "the native declaration has no initial segment ending in {last}"

private def findBinder (parameters : Array Expr) (label : Name) : MetaM Expr := do
  for parameter in parameters do
    if (← parameter.fvarId!.getUserName) == label then return parameter
  throwError "the native declaration has no {label} argument in the requested segment"

/-- Read the arguments through the named binder of `operation` from the pre-existing
typed `evidence`. The same `coordinates` projection is applied to the declaration's
general parameters and to the particular physical receipts. A missing general
parameter fails elaboration before any application is constructed. -/
def fromEvidence (operation last : Name) (evidence : Array (Name × Expr))
    (coordinates : Array Expr → MetaM (Array Expr × List Level)) : MetaM Expr := do
  let info ← getConstInfo operation
  let count ← throughBinder info.type last
  let positions ← forallBoundedTelescope info.type (some count) fun parameters _ => do
    let general ← evidence.mapM fun (label, _) => findBinder parameters label
    let (available, _) ← coordinates general
    parameters.mapM fun parameter => do
      let some position := available.idxOf? parameter
        | throwError "the receipts do not determine the native argument {← parameter.fvarId!.getUserName}"
      return position
  let (observed, levels) ← coordinates (evidence.map Prod.snd)
  unless levels.length == info.levelParams.length do
    throwError "the native declaration and its receipt have different universe parameters"
  let arguments ← positions.mapM fun i => do
    let some value := observed[i]? | throwError "the returned receipt has too few coordinates"
    return value
  return mkAppN (mkConst operation levels) arguments

end Diagonal.RecordedApplication

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedCalendarObservation

/-! # Applying an observation to the original calendar lookup inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term

private partial def storedLookupTerm (termValue : Expr) : MetaM Expr := do
  let actual := termValue.consumeMData
  if actual.isFVar then
    if let some value ← actual.fvarId!.getValue? then return ← storedLookupTerm value
  return actual

/-- Apply a calendar observation with the same parameter prefix as the attained lookup.
The frame, settings and witnesses come from that lookup's original application. Any
remaining inputs of the observation can then be supplied at the corresponding return. -/
syntax "onReturnedCalendar% " term:max " for " ident (" at " "[" term,* "]")? : term

elab_rules : term
  | `(onReturnedCalendar% $source for $observation $[at [$[$additional],*]]?) => do
    let application ← storedLookupTerm (← elabTerm source none)
    unless application.isAppOf `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenLookupAt do
      throwError "expected the original frozen calendar lookup"
    let observer ← resolveGlobalConstNoOverload observation
    let levels := application.getAppFn.constLevels!
    unless (← getConstInfo observer).levelParams.length == levels.length do
      throwError "the observation and the original lookup have different universe parameters"
    let partialCall := mkAppN (mkConst observer levels) application.getAppArgs
    match additional with
    | none => return partialCall
    | some terms => return mkAppN partialCall (← terms.mapM fun t => elabTerm t none)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransferIntegerGraph

/-!
# Uniform projections from an integer weighted CNF

The graph sizes in §12 depend only on the clauses. We construct the Hamiltonian
projection over the integers and the permanent projection over the localization
of the integers at two. Changing the coefficient ring then preserves the same
source sizes and the same choices of variable labels.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open VPVNP VPVNP.HardnessCNF MvPolynomial

variable {R S σ τ : Type*} [CommSemiring R] [CommSemiring S] {k : ℕ}

/-- Keep the variable labels of a projection and apply a ring homomorphism to its scalars. -/
def castProjection (f : R →+* S) (w : Projection R σ τ) : Projection S σ τ :=
  fun i => (w i).map id f

private theorem map_label (f : R →+* S) (w : Projection R σ τ) (i : σ) :
    map f ((w i).elim X C) = (castProjection f w i).elim X C := by
  cases h : w i <;> simp [castProjection, h]

/-- Changing coefficients commutes with a literal variable-or-scalar substitution. -/
theorem map_projection_hom (f : R →+* S) (w : Projection R σ τ) (p : MvPolynomial σ R) :
    map f (w.hom p) = (castProjection f w).hom (map f p) := by
  have e : (map f).comp w.hom = (castProjection f w).hom.comp (map f) := by
    apply ringHom_ext
    · intro a
      simp [Projection.hom]
    · intro i
      simpa only [RingHom.comp_apply, Projection.hom, eval₂Hom_X', map_X] using map_label f w i
  exact DFunLike.congr_fun e p

/-- The integer identity for a weighted formula specializes at each scalar assignment. -/
theorem map_weightedCNF (f : R →+* S) (φ : CNF k) (w : Projection R (Fin k) τ) :
    map f (weightedCNF φ (fun i => (w i).elim X C)) =
      weightedCNF φ (fun i => (castProjection f w i).elim X C) := by
  classical
  simp only [weightedCNF, map_sum, apply_ite, map_zero, map_prod, map_one, map_label]

/-- The only coefficient inversion used by the permanent graph is that of two. -/
abbrev DyadicIntegers := Localization.Away (2 : ℤ)

private theorem dyadic_projection (φ : CNF k) (w : Projection DyadicIntegers (Fin k) τ) :
    let m := literalCount φ
    let r := 3 * m + k * (m + 2) + φ.length
    ∃ ψ : Projection DyadicIntegers (Fin r × Fin r) τ,
      ψ.hom (permanentPolynomial DyadicIntegers r) = ExactOne.weightedExactOne φ
        (fun i => (w i).elim X C) := by
  let b : DyadicIntegers := -IsLocalization.Away.invSelf (2 : ℤ)
  have hb : -2 * b = 1 := by
    calc
      -2 * b = algebraMap ℤ DyadicIntegers 2 * IsLocalization.Away.invSelf (2 : ℤ) := by
        simp only [map_ofNat, b]
        ring
      _ = 1 := IsLocalization.Away.mul_invSelf _
  have hbc : -2 * C (σ := τ) b = 1 := by
    simpa only [map_neg, map_ofNat, map_mul, map_one] using congrArg (C (σ := τ)) hb
  obtain ⟨ψ, hψ⟩ := PermanentReduction.weightedLabelsProjection (ExactOne.occurrences φ) w b
  exact ⟨ψ, hψ.trans (PermanentReduction.permanent_graph_eq_weighted φ _ _ hbc)⟩

/-- A family of integer-labelled CNFs has polynomial-size projections from the two
generic graph polynomials over their universal coefficient rings. The sizes are at
least two, as required by the Hamiltonian-cycle padding construction. -/
theorem integral_graph_projections {V : ℕ → Type*} {K : ℕ → ℕ}
    (φ : ∀ n, CNF (K n)) (w : ∀ n, Projection ℤ (Fin (K n)) (V n))
    (hk : PolynomiallyBounded K) (hl : PolynomiallyBounded fun n => literalCount (φ n)) :
    ∃ rH rP : ℕ → ℕ, PolynomiallyBounded rH ∧ PolynomiallyBounded rP ∧
      ∀ n, 2 ≤ rH n ∧ 2 ≤ rP n ∧
        (∃ ψ : Projection ℤ (Fin (rH n) × Fin (rH n)) (V n),
          ψ.hom (hamiltonianCyclePolynomial ℤ (rH n)) =
            weightedCNF (φ n) (fun i => (w n i).elim X C)) ∧
        ∃ ψ : Projection DyadicIntegers (Fin (rP n) × Fin (rP n)) (V n),
          ψ.hom (permanentPolynomial DyadicIntegers (rP n)) =
            map (Int.castRingHom DyadicIntegers) (weightedCNF (φ n) (fun i => (w n i).elim X C)) := by
  let ρ (n : ℕ) : CNF (K n) := normalizeClauses (φ n)
  let κ (n : ℕ) : ℕ := ExactOne.width (ρ n) + 1
  let δ (n : ℕ) : CNF (κ n) := ExactOne.pad (ExactOne.augment (ρ n))
  let m (n : ℕ) : ℕ := literalCount (δ n)
  let c (n : ℕ) : ℕ := (δ n).length
  have he {A : Type} [CommRing A] (n : ℕ) (v : Projection A (Fin (K n)) (V n)) :
      ExactOne.weightedExactOne (δ n) (fun i =>
        (ExactOne.padProjection (ExactOne.augmentProjection (ρ n) v) i).elim X C) =
        weightedCNF (φ n) (fun i => (v i).elim X C) := by
    dsimp only [δ, κ]
    rw [ExactOne.weightedExactOne_padProjection]
    simp_rw [ExactOne.augmentProjection_eval, ExactOne.weightedExactOne_augment, ρ,
      weightedCNF_normalizeClauses]
  obtain ⟨hL, hlen⟩ := normalizeClauses_polynomial_bounds φ hl
  obtain ⟨hwidth, hocc⟩ := ExactOne.polynomial_bounds ρ hk hL
  have hκ : PolynomiallyBounded κ := hwidth.add (.const 1)
  have hm : PolynomiallyBounded m := by
    simpa only [m, δ, ExactOne.literalCount_pad] using hocc.add (.const 1)
  have hc : PolynomiallyBounded c := by
    have hrows := (hlen.add (hL.pow 2)).of_le (fun n => ExactOne.length_augment_le (ρ n))
    simpa only [c, δ, ExactOne.length_pad] using hrows.add (.const 1)
  refine ⟨fun n => κ n * (3 * m n + 4) + c n, fun n => 3 * m n + κ n * (m n + 2) + c n,
    (hκ.mul (((PolynomiallyBounded.const 3).mul hm).add (.const 4))).add hc,
    (((PolynomiallyBounded.const 3).mul hm).add (hκ.mul (hm.add (.const 2)))).add hc, ?_⟩
  intro n
  have hκ₀ : 0 < κ n := Nat.succ_pos _
  have hH : 2 ≤ κ n * (3 * m n + 4) := by
    exact (show 2 ≤ 1 * (3 * m n + 4) by omega).trans (Nat.mul_le_mul_right _ hκ₀)
  have hP : 2 ≤ κ n * (m n + 2) := by
    exact (show 2 ≤ 1 * (m n + 2) by omega).trans (Nat.mul_le_mul_right _ hκ₀)
  refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
  · obtain ⟨ψ, hψ⟩ := HCGadget.weighted_projection (δ n) hκ₀
      (ExactOne.padProjection (ExactOne.augmentProjection (ρ n) (w n)))
    refine ⟨ψ, ?_⟩
    rw [← he (A := ℤ) n (w n)]
    exact hψ
  · let f := Int.castRingHom DyadicIntegers
    obtain ⟨ψ, hψ⟩ := dyadic_projection (δ n)
      (ExactOne.padProjection (ExactOne.augmentProjection (ρ n) (castProjection f (w n))))
    refine ⟨ψ, ?_⟩
    rw [map_weightedCNF f, ← he (A := DyadicIntegers) n (castProjection f (w n))]
    exact hψ

/-- Specialization of the dyadic scalar labels to any field whose characteristic differs
from two, including characteristic zero. -/
noncomputable def dyadicToField (F : Type*) [Field F] (q : ℕ) [CharP F q] (hq : q ≠ 2) :
    DyadicIntegers →+* F :=
  IsLocalization.Away.lift (2 : ℤ) (g := Int.castRingHom F)
    (by simpa using (Ring.two_ne_zero (by simpa [ringChar.eq F q] using hq) : (2 : F) ≠ 0).isUnit)

end BorderVNP
end Computability
end OAI

end
