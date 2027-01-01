module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0082
public import OAI.Computability.BorderVNP.PlaneProof.S0089
public import OAI.Computability.BorderVNP.PlaneProof.S0056
public import OAI.Computability.BorderVNP.PlaneProof.S0091
public import OAI.Computability.BorderVNP.PlaneProof.S0084
public import OAI.Computability.BorderVNP.PlaneProof.S0076
public import OAI.Computability.BorderVNP.PlaneProof.S0090
public import OAI.Computability.BorderVNP.PlaneProof.S0009
public import Mathlib.Logic.Equiv.Fin.Basic
public import OAI.Computability.BorderVNP.PlaneProof.S0092
public import OAI.Computability.BorderVNP.PlaneProof.S0087

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedCellAddressCircuit

/-! # Physical cell address circuit

The endpoint pointers are resolved by a shared batched lookup in the public site
directory. A stable segmented prefix scan orders internal wires, site staging
storage, and supplied endpoints. Zero-width markers return the ends of all three
regions for every cell. The public row capacities are fixed across histories.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressCircuit

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork Function
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0056 (eqWord eqWord_eval eqWord_size)
open scoped Classical

/-- All possible external incidences, ordered by source, destination, then port. -/
abbrev End (m n : ℕ) := (Fin m ⊕ Fin m) ⊕ Fin n

/-- Rows of the stable scan, including a zero-width total marker per cell after each region. -/
abbrev Row (s m n C : ℕ) := ((Fin m ⊕ Fin C) ⊕ (Fin s ⊕ Fin C)) ⊕ (End m n ⊕ Fin C)

/-- Number of slots before power-of-two padding. -/
def count (s m n C : ℕ) : ℕ := ((m+C)+(s+C))+(((m+m)+n)+C)

/-- Static physical order of the entire descriptor batch. -/
def order (s m n C : ℕ) : Row s m n C ≃ Fin (count s m n C) :=
  (((finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv).sumCongr
    ((((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).sumCongr
      (Equiv.refl _)).trans finSumFinEquiv)).trans finSumFinEquiv

/-- Public field pins. Site keys and total marker cell keys use static code maps. -/
structure Fields (s m n C d k w : ℕ) (σ : Type*) where
  /-- Hardwired public IDs of the site directory rows. -/
  sites : Fin s ↪ Fin (2^d)
  /-- Cell IDs in the returned total rows. -/
  cells : Fin C ↪ Fin (2^k)
  /-- Dynamic cell placement from the public site directory. -/
  owner : Fin s → Fin k → σ
  /-- Dynamic source, destination, or attachment site pointer. -/
  ptr : End m n → Fin d → σ
  /-- Current physical cable widths, zero for holes. -/
  edgeWidth : Fin m → Fin w → σ
  /-- Private staging length, zero for empty site slots. -/
  auxWidth : Fin s → Fin w → σ
  /-- Width of each argument bundle. -/
  portWidth : Fin n → Fin w → σ

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- One lookup resolves every physical cable and argument endpoint to a cell ID. -/
noncomputable def labels : Frame σ (End m n × Fin k) :=
  PackedLookup.lookup (layout (Fin s) (End m n)) F.sites
    (fun u j => .input (F.owner u j)) (fun e j => .input (F.ptr e j))

/-- If the pointer refers to a given public site, its resolved label is the cell word there. -/
theorem labels_value (x : σ → Bool) (e : End m n) (v : Fin s) (h : value (x ∘ F.ptr e) = (F.sites v).val) :
    value (fun j => (labels F).eval x (e,j)) = value (x ∘ F.owner v) :=
  PackedLookup.lookup_value _ _ _ _ x e v h

private abbrev Work (σ : Type*) (m n k : ℕ) := σ ⊕ (End m n × Fin k)

private def loc (e : End m n) (j : Fin k) : Expr (Work σ m n k) := .input (.inr (e,j))

private def same (e : Fin m) : Expr (Work σ m n k) := eqWord (loc (.inl (.inl e))) (loc (.inl (.inr e)))

private noncomputable def key : Row s m n C → Fin k → Expr (Work σ m n k)
  | .inl (.inl (.inl e)) => loc (.inl (.inl e))
  | .inl (.inr (.inl v)) => fun j => .input (.inl (F.owner v j))
  | .inr (.inl e) => loc e
  | .inl (.inl (.inr c)) | .inl (.inr (.inr c)) | .inr (.inr c) => fixed (F.cells c)

private def wt : Row s m n C → Fin w → Expr (Work σ m n k)
  | .inl (.inl (.inl e)), j => (same e).and (.input (.inl (F.edgeWidth e j)))
  | .inl (.inr (.inl v)), j => .input (.inl (F.auxWidth v j))
  | .inr (.inl (.inl (.inl e))), j | .inr (.inl (.inl (.inr e))), j =>
    (same e).not.and (.input (.inl (F.edgeWidth e j)))
  | .inr (.inl (.inr p)), j => .input (.inl (F.portWidth p j))
  | _, _ => .const false

/-- The dynamic public quantities consumed by the weighted scan. -/
structure Data (s m n : ℕ) where
  /-- Resolved endpoint cell IDs. -/
  loc : End m n → ℕ
  /-- Current cell for each site. -/
  owner : Fin s → ℕ
  /-- Active cable widths. -/
  edge : Fin m → ℕ
  /-- Staging region lengths. -/
  aux : Fin s → ℕ
  /-- Supplied argument widths. -/
  port : Fin n → ℕ

/-- Decode the actual input and resolved cell words. -/
noncomputable def data (x : σ → Bool) : Data s m n where
  loc e := value fun j => (labels F).eval x (e,j)
  owner v := value (x ∘ F.owner v)
  edge e := value (x ∘ F.edgeWidth e)
  aux v := value (x ∘ F.auxWidth v)
  port p := value (x ∘ F.portWidth p)

/-- Cell key attached to each scanned row. -/
def Data.address (a : Data s m n) (code : Fin C → ℕ) : Row s m n C → ℕ
  | .inl (.inl (.inl e)) => a.loc (.inl (.inl e))
  | .inl (.inr (.inl v)) => a.owner v
  | .inr (.inl e) => a.loc e
  | .inl (.inl (.inr c)) | .inl (.inr (.inr c)) | .inr (.inr c) => code c

/-- A wire contributes to the private prefix or to both crossing endpoint columns. -/
def Data.weight (a : Data s m n) : Row s m n C → ℕ
  | .inl (.inl (.inl e)) => if a.loc (.inl (.inl e)) = a.loc (.inl (.inr e)) then a.edge e else 0
  | .inl (.inr (.inl v)) => a.aux v
  | .inr (.inl (.inl (.inl e))) | .inr (.inl (.inl (.inr e))) =>
    if a.loc (.inl (.inl e)) = a.loc (.inl (.inr e)) then 0 else a.edge e
  | .inr (.inl (.inr p)) => a.port p
  | _ => 0

private theorem zero_value : ∀ t, value (fun _ : Fin t => false) = 0
  | 0 => rfl
  | t+1 => by simp [value, zero_value t]

private theorem key_value (x : σ → Bool) (r : Row s m n C) :
    wordValue ((labels F).withInput.eval x) (key F r) = (data F x).address (fun c => (F.cells c).val) r := by
  rcases r with ((e|c)|(v|c)) | (e|c) <;> simp [key, Data.address, loc, wordValue,data,StatementCircuit.Expr.eval,fixed,Function.comp_def]

private theorem same_true (x : σ → Bool) (e : Fin m) :
    (same e).eval ((labels F).withInput.eval x) = true ↔
      (data F x).loc (.inl (.inl e)) = (data F x).loc (.inl (.inr e)) := by
  rw [same,eqWord_eval]
  simp only [wordValue,loc,StatementCircuit.Expr.eval,Frame.withInput_eval_inr,data]

private theorem wt_value (x : σ → Bool) (r : Row s m n C) :
    wordValue ((labels F).withInput.eval x) (wt F r) = (data F x).weight r := by
  let y := (labels F).withInput.eval x
  have eqb (e : Fin m) :
      (same e).eval y = decide ((data F x).loc (.inl (.inl e)) = (data F x).loc (.inl (.inr e))) :=
    Bool.eq_iff_iff.mpr ((same_true F x e).trans decide_eq_true_iff.symm)
  have mask (b : Bool) (z : Fin w → Bool) : value (fun i => b && z i) = if b then value z else 0 := by
    cases b <;> simp [zero_value]
  rcases r with ((e|c)|(v|c)) | (((e|e)|p)|c)
  all_goals try (simp [wt,Data.weight,wordValue,StatementCircuit.Expr.eval,zero_value,data,Function.comp_def]; done)
  all_goals
    change wordValue y _ = _
    simp only [wt, Data.weight, wordValue, StatementCircuit.Expr.eval,eqb,mask]
    by_cases h : (data F x).loc (.inl (.inl e)) = (data F x).loc (.inl (.inr e)) <;>
      simp [h]
  all_goals simp [y,data,Function.comp_def]


private abbrev B (s m n C : ℕ) := Nat.clog 2 (count s m n C)

/-- The ordinal of each real row after adding zero-width power-of-two padding. -/
def slot (r : Row s m n C) : Fin (2^B s m n C) :=
  Fin.castLE (Nat.le_pow_clog (by decide) _) (order s m n C r)

private noncomputable def raw (ij : Stable.Input (B s m n C) k w) : Expr (Work σ m n k) :=
  if h : ij.1.val < count s m n C then
    let r := (order s m n C).symm ⟨ij.1.val,h⟩
    ij.2.elim (key F r) (wt F r)
  else .const false

private noncomputable def source : Frame σ (Stable.Input (B s m n C) k w) :=
  (labels F).withInput.step (raw F)

/-- Full Boolean circuit producing absolute compact start addresses and all region endpoints. -/
noncomputable def frame : Frame σ (Row s m n C × Fin w) :=
  ((Stable.frame (B s m n C) k w).subst (source F)).select (fun rj => (slot rj.1,rj.2))

private theorem raw_key (x : σ → Bool) (r : Row s m n C) :
    Stable.key ((source F).eval x) (slot r) = (data F x).address (fun c => (F.cells c).val) r := by
  have hx := (order s m n C r).isLt
  simp only [Stable.key,source,Frame.step_eval,slot,raw,Fin.val_castLE,hx,dite_true,
    Fin.eta,Equiv.symm_apply_apply,Sum.elim_inl]
  exact key_value F x r

private theorem raw_wt (x : σ → Bool) (r : Row s m n C) :
    Stable.weight ((source F).eval x) (slot r) = (data F x).weight r := by
  have hx := (order s m n C r).isLt
  simp only [Stable.weight,source,Frame.step_eval,slot,raw,Fin.val_castLE,hx,dite_true,
    Fin.eta,Equiv.symm_apply_apply,Sum.elim_inr]
  exact wt_value F x r

private theorem sum_rows (x : σ → Bool) (pick : Fin (2^B s m n C) → Prop) [DecidablePred pick] :
    (∑ i, if pick i then Stable.weight ((source F).eval x) i else 0) =
      ∑ r : Row s m n C, if pick (slot r) then (data F x).weight r else 0 := by
  symm
  apply Fintype.sum_of_injective slot (fun _ _ h => (order s m n C).injective (Fin.ext (congrArg (fun u : Fin (2^B s m n C) => u.val) h)))
  · intro i hi
    have hn : ¬i.val < count s m n C := fun h => hi ⟨(order s m n C).symm ⟨i.val,h⟩,by
      apply Fin.ext; simp [slot]⟩
    simp [Stable.weight,source,raw,hn,StatementCircuit.Expr.eval,zero_value]
  · intro r
    rw [raw_wt]

/-- Each address word is the exact sum of earlier physical widths in that cell. -/
theorem frame_value (x : σ → Bool)
    (fit : ∀ v, (∑ r : Row s m n C, if (data F x).address (fun c => (F.cells c).val) r = v
      then (data F x).weight r else 0) < 2^w) (r : Row s m n C) :
    value (fun j => (frame F).eval x (r,j)) = ∑ t : Row s m n C,
      if (data F x).address (fun c => (F.cells c).val) t = (data F x).address (fun c => (F.cells c).val) r ∧
        order s m n C t < order s m n C r then (data F x).weight t else 0 := by
  let y := (source F).eval x
  have hf (v : ℕ) : bucket (Stable.key y) (Stable.weight y) v < 2^w := by
    unfold bucket
    rw [sum_rows F x (fun i => Stable.key y i = v)]
    simpa only [y,raw_key] using fit v
  simp only [frame,Frame.select_eval,Frame.subst_eval]
  rw [Stable.frame_value y hf, sum_rows F x (fun t => Stable.key y t = Stable.key y (slot r) ∧ t < slot r)]
  simp only [y,raw_key]
  rfl

end Packing.CellAddressCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedFieldWeight

/-! # Field interpretation of a sparse site's local observations

Successful factor observations contribute their joint sign and one scalar for
each selected gadget position. This uses the field product in the cell entry
processor's evaluation formula.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

/-- Field interpretation of a successful sequence of local box observations. -/
def fieldWeight {K : Type*} [Field K] (values : ℕ → K) (obs : List (Bool × Option ℕ)) : K :=
  (if (obs.map Prod.fst).foldl Bool.xor false then -1 else 1) * ((obs.filterMap Prod.snd).map values).prod

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingFusionAtLength

/-!
# The all-length signed side projections in Section 4.3

Use one polynomial in `q = 2^m` for the source length needed to check all the paths and
output variables of an oriented side. Choosing `m = ⌊c₁ log₂ n⌋` with a single absolute
`c₁ > 0` makes that length available at every sufficiently large `n`. The two extra bridge
ports accommodate rounding each binary field separately. All the chosen states, layouts
and Boolean checkers are independent of the coefficient field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

universe u

open Filter VPVNP
open FusionStage

private noncomputable def localCheckers {m D : ℕ} (w : WireStates (leastEnergy m) (2^m))
    (left : Bool) (o : Fin D → Bool) : Checkers w left o := fun i =>
  checker w (i.val*leastEnergy m) (!(o i.rev)) (if o i.rev then left else !left)

/-- Every orientation of either side is a variable-or-scalar specialization over any
coefficient ring once the source has room for the weighted Boolean verifier. -/
theorem side_projection_at_sourceCap {n m D p : ℕ} (w : WireStates (leastEnergy m) (2^m))
    (addr : CutBit D (2*leastEnergy m) (stateCountAt (D*leastEnergy m)) ↪ Fin p × Fin m)
    (left : Bool) (o : Fin D → Bool) (hD : D ≤ m) (hp : p ≤ 2^m) (hH : 2*leastEnergy m ≤ 2^m)
    (hn : sourceCap (2^m) ≤ n) (R : Type u) [CommRing R] :
    ∃ φ : Projection R (Fin n × Bool) ((Fin D ⊕ Fin p) × Fin (2^m)),
      φ.hom (MvPolynomial.map (Int.castRingHom R) (Pstar n)) =
        sidePolynomial (binarySideTensor R w addr left o) := by
  let B := checkerCap (2^m)
  let f := localCheckers w left o
  obtain ⟨F⟩ := exists_fullFrame f addr
  have hlocal (i : Fin D) : (f i).guesses ≤ B ∧ (f i).frame.size ≤ B :=
    checker_stage_budget w (i.val*leastEnergy m) _ _ hD Nat.lt_two_pow_self.le hH
      (Nat.mul_le_mul_right _ i.isLt.le)
  obtain ⟨hr, ht', hs⟩ := side_resources f addr hD hp hH hlocal F.size_le
  have ht : Fintype.card (Labels D p m) ≤ fullCap B := by
    simpa only [Labels, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Nat.add_comm ((D+p)*2^m) D] using ht'
  exact projection_at_length R f addr F (fullCap B) n hr ht hs hn

/-- Concrete signed side projections at a fixed length, including the complete Boolean
frame, the weighted-CNF projection and all gate, label and certificate budgets. -/
theorem binarySideProjections_at_sourceCap {n m D : ℕ} (hm : 0 < m) (hD : D ≤ m)
    (hp : bridgePorts m D + 2 ≤ 2^m) (hH : 2*leastEnergy m ≤ 2^m)
    (hn : sourceCap (2^m) ≤ n) (K : Type u) [Field K] : HasBinarySideProjections K n m D := by
  obtain ⟨w⟩ := exists_wireStates (leastEnergy m) (2^m) (leastEnergy_spec m).1 (leastEnergy_spec m).2
  let addr := cutBitAddress (binary_capacity hm hD)
  exact ⟨w, addr, fun o => side_projection_at_sourceCap w addr true o hD hp hH hn K⟩

/-- One absolute choice of the logarithmic bit width works for every fixed direction
constant, every sufficiently large source length and all fields. -/
theorem exists_width_binarySideProjections :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ c₀ : ℝ, 0 < c₀ → ∀ᶠ n : ℕ in atTop,
      ∀ (K : Type u) [Field K], HasBinarySideProjections K n (width c₁ n) (directions c₀ (width c₁ n)) := by
  obtain ⟨c₁, hc₁, hc₁', hfit⟩ := fits_source_length_of_polynomial
    (bits := fun m => sourceCap (2^m)) sourceCap_polynomial (Filter.Eventually.of_forall fun _ => le_rfl)
  refine ⟨c₁, hc₁, hc₁', ?_⟩
  intro c₀ hc₀
  filter_upwards [hfit, (tendsto_width hc₁).eventually eventually_initial_table_le,
    eventual_layout_dimensions hc₀ hc₁ hc₁'] with n hn hH hd
  let m := width c₁ n
  let D := directions c₀ m
  let p := bridgePorts m D + 2
  obtain ⟨hm, hlarge, hD, hp, _, _, _⟩ := hd
  change 441 ≤ D at hlarge
  change (p : ℝ) ≤ 21/20 * Real.sqrt D at hp
  have hroot : 21 ≤ Real.sqrt D := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hlarge)
  have hpd : p ≤ D := by
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      _ ≤ 21/20 * Real.sqrt D := hp
      _ ≤ Real.sqrt D * Real.sqrt D := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (Nat.cast_nonneg _)
  intro K _
  exact binarySideProjections_at_sourceCap hm hD ((hpd.trans hD).trans Nat.lt_two_pow_self.le) hH.2 hn K

/-- An approximation at the common length now produces the paid antipodal identity without
any assumption of side-program availability. -/
theorem exists_width_paidIdentity_of_small_approximation :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ c₀ : ℝ, 0 < c₀ → 6*c₀^2 < 1/500 → ∀ᶠ n : ℕ in atTop,
      let m := width c₁ n
      let D := directions c₀ m
      ∀ (K : Type u) [Field K] (s : ℕ), (s : ℝ) ≤ (2:ℝ)^(1/100 * (m * Real.sqrt D)) →
        geometricApprox n s (MvPolynomial.map (Int.castRingHom K) (Pstar n)) →
        2 ≤ D ∧ ∃ t : ℕ, 0 < t*m ∧ Nonempty (PaidIdentity K D (t*m)) := by
  obtain ⟨c₁, h₁, h₁', hproj⟩ := exists_width_binarySideProjections.{u}
  refine ⟨c₁, h₁, h₁', ?_⟩
  intro c₀ h₀ hsmall
  filter_upwards [hproj c₀ h₀, eventually_paidIdentity_of_small_approximation.{u} h₀ h₁ h₁' hsmall]
    with n hp h
  dsimp only at h ⊢
  intro K inst s hs ha
  exact h K (hp K) s hs ha

end Crossing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryRanges

/-! # Compact intervals of the public cell directory

Two rows at a cell key bracket its original word ordinals. Sorting all words globally
returns one contiguous interval between the two markers, in precisely the original
order within the cell. Zero-length sections have adjacent markers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort

/-- Words between two source ordinals in their common cell. Other cells and padding
can appear anywhere in the raw rectangle. -/
def inside {n : ℕ} (key : Fin n → ℕ) (lo hi : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (key i = key lo ∧ lo < i ∧ i < hi)

/-- Natural address of the indicated word after the left marker in the sorted table. -/
def innerIndex {n : ℕ} (lo hi : Fin n) (i : Fin (hi.val-lo.val-1)) : Fin n :=
  ⟨lo.val+1+i.val,by have := hi.isLt; have := i.isLt; omega⟩

private theorem key_mono {b : ℕ} (key : Fin (2^b) → ℕ) (π : Equiv.Perm (Fin (2^b)))
    (hrank : Monotone fun i => 2*key (π i)*2^b+(π i).val) : Monotone (key ∘ π) := by
  intro i j hij
  have h := hrank hij
  change 2*key (π i)*2^b+(π i).val ≤ 2*key (π j)*2^b+(π j).val at h
  change key (π i) ≤ key (π j)
  by_contra! hbad
  have hh := Nat.mul_le_mul_right (2^b) (show 2*key (π j)+1 ≤ 2*key (π i) by omega)
  rw [Nat.succ_mul] at hh
  have := (π j).isLt
  omega

private theorem key_stable {b : ℕ} (key : Fin (2^b) → ℕ) (π : Equiv.Perm (Fin (2^b)))
    (hrank : Monotone fun i => 2*key (π i)*2^b+(π i).val) {i j : Fin (2^b)}
    (eqn : key (π i) = key (π j)) : i < j ↔ π i < π j := by
  have weak (l r : Fin (2^b)) (hl : l ≤ r) (eq : key (π l) = key (π r)) : π l ≤ π r := by
    have h := hrank hl
    change 2*key (π l)*2^b+(π l).val ≤ 2*key (π r)*2^b+(π r).val at h
    rw [eq,Nat.add_le_add_iff_left] at h
    exact h
  exact ⟨fun h => lt_of_le_of_ne (weak i j h.le eqn) (π.injective.ne h.ne),
    fun h => lt_of_not_ge (fun hn => h.not_ge (weak j i hn eqn.symm))⟩

/-- In the actual sorted table, the rows between the returned marker positions are
exactly the cell's indicated raw words, with no holes and no change of order. -/
theorem inside_sorted {b : ℕ} (key : Fin (2^b) → ℕ) (π : Equiv.Perm (Fin (2^b)))
    (hrank : Monotone fun i => 2*key (π i)*2^b+(π i).val) (lo hi : Fin (2^b))
    (same : key lo = key hi) :
    List.ofFn (fun j => π (innerIndex (π.symm lo) (π.symm hi) j)) = inside key lo hi := by
  let l := π.symm lo
  let r := π.symm hi
  let pos := innerIndex l r
  let pick := π ∘ pos
  have left : π l = lo := π.apply_symm_apply lo
  have right : π r = hi := π.apply_symm_apply hi
  have eqKey (u : Fin (2^b)) (hu : l < u) (hv : u < r) : key (π u) = key lo := by
    have h₁ := key_mono key π hrank hu.le
    have h₂ := key_mono key π hrank hv.le
    change key (π l) ≤ key (π u) at h₁
    change key (π u) ≤ key (π r) at h₂
    rw [left] at h₁
    rw [right,← same] at h₂
    exact h₂.antisymm h₁
  have bounds (j : Fin (r.val-l.val-1)) : l < pos j ∧ pos j < r := by
    change l.val < l.val+1+j.val ∧ l.val+1+j.val < r.val
    have := j.isLt
    omega
  have strict : StrictMono pick := by
    intro i j h
    apply (key_stable key π hrank ((eqKey _ (bounds i).1 (bounds i).2).trans
      (eqKey _ (bounds j).1 (bounds j).2).symm)).mp
    change l.val+1+i.val < l.val+1+j.val
    omega
  have sameMem (u : Fin (2^b)) : u ∈ List.ofFn pick ↔ u ∈ inside key lo hi := by
    simp only [inside,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,List.mem_ofFn]
    constructor
    · rintro ⟨j,rfl⟩
      have bds := bounds j
      have hk := eqKey _ bds.1 bds.2
      refine ⟨hk,?_,?_⟩
      · rw [← left]
        exact (key_stable key π hrank (left ▸ hk.symm)).mp bds.1
      · rw [← right]
        exact (key_stable key π hrank (hk.trans (right ▸ same))).mp bds.2
    · rintro ⟨hk,hl,hr⟩
      let i := π.symm u
      have eqn : π i = u := π.apply_symm_apply _
      have a : l < i := (key_stable key π hrank (by rw [left,eqn,hk])).mpr (by rwa [left,eqn])
      have z : i < r := (key_stable key π hrank (by rw [eqn,right,hk,same])).mpr (by rwa [eqn,right])
      let j : Fin (r.val-l.val-1) := ⟨i.val-(l.val+1),by change l.val < i.val at a; change i.val < r.val at z; omega⟩
      have hp : pos j = i := Fin.ext (by change l.val+1+(i.val-(l.val+1)) = i.val; change l.val < i.val at a; omega)
      exact ⟨j,by simp [pick,hp,eqn]⟩
  have hp := (List.perm_ext_iff_of_nodup (List.nodup_ofFn_ofInjective strict.injective)
    ((List.nodup_finRange _).filter _)).mpr sameMem
  have mono : Monotone (id : Fin (2^b) → Fin (2^b)) := monotone_id
  exact hp.eq_of_pairwise' strict.monotone.sortedLE_ofFn.pairwise
    (List.Pairwise.filter _ (List.ofFn_id _ ▸ mono.sortedLE_ofFn.pairwise))

/-- Width read by subtracting the two sorted marker addresses and skipping the
left marker. -/
theorem interval_count {b : ℕ} (key : Fin (2^b) → ℕ) (π : Equiv.Perm (Fin (2^b)))
    (hrank : Monotone fun i => 2*key (π i)*2^b+(π i).val) (lo hi : Fin (2^b))
    (same : key lo = key hi) :
    (π.symm hi).val-(π.symm lo).val-1 = (inside key lo hi).length := by
  simpa only [List.length_ofFn] using congrArg List.length (inside_sorted key π hrank lo hi same)

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedPacketCount

/-! # The closed selector length of a symbol row

Fixing the increasing symbol pair removes precisely one cube coordinate.
Every remaining coordinate contributes one of the two-element symbol sets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

variable {n d blocks : ℕ}

/-- Number of increasing coordinate pairs of alphabet symbols. -/
theorem card_symbols (d : ℕ) : Fintype.card (Symbols d) = d.choose 2 := by
  rw [Fintype.card_subtype]
  simpa only [Finset.univ_product_univ, Finset.card_univ, Fintype.card_fin]
    using Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin d)))

private def fixedPackets (i : Fin (n+1)) (s : Symbols d) :
    (((Fin n → Symbols d) × Bool) × Fin blocks) ≃ {p : Packet n d blocks // p.1.1 i = s} where
  toFun x := ⟨((i.insertNth (α := fun _ => Symbols d) s x.1.1, x.1.2),x.2), by simp⟩
  invFun p := ((i.removeNth p.val.1.1,p.val.1.2),p.val.2)
  left_inv x := by simp only [Fin.removeNth_insertNth]
  right_inv p := by
    apply Subtype.ext
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    exact Fin.insertNth_eq_iff.mpr ⟨p.property.symm,rfl⟩

/-- The strict row contains exactly one packet for each combination of other
coordinate pairs, orientation and block. -/
theorem card_packets_row (i : Fin (n+1)) (s : Symbols d) :
    Fintype.card {p : Packet n d blocks // p.1.1 i = s} = 2*blocks*(d.choose 2)^n := by
  rw [← Fintype.card_congr (fixedPackets i s)]
  simp [card_symbols, Nat.mul_comm, Nat.mul_assoc]

/-- The exact selector prefix in each off-diagonal row; its length is independent
of the selected packet summands and the grouping coordinate. -/
theorem strict_rowSelectorBits (K h : ℕ) (i : Fin (n+1)) (s : Symbols d) :
    rowSelectorBits n d blocks K h i (Sym2.mk s.val.1 s.val.2) =
      2*blocks*(d.choose 2)^n * VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h := by
  unfold rowSelectorBits
  simp_rw [packet_itemRow_eq_iff i s]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, card_packets_row]
  rfl

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalScheduleBudget

/-! # Bound on the lengths actually read from the broadcast

Each pair reserves its selector prefix followed by its crossing words.
For a passing raw broadcast their sum is bounded by equation (8.1).
The bound concerns the decoded fields used for the physical schedule.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP VPVNP.MotifBase
open scoped Classical

variable {n d blocks K h : ℕ}

/-- The sum of reserved row lengths agrees exactly with the selected cut
and the single selector word used by each packet. -/
theorem reserved_sum (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (hp : passesLengths b s select D) :
    (∑ r, (D.2 r D.1 + rowSelectorBits n d blocks K h D.1 r)) =
      cutWidth b s select (chosen b s select) +
        Fintype.card (Packet n d blocks)*MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h := by
  obtain rfl := (passesLengths_iff _ _ _ _).mp hp
  simp only [Finset.sum_add_distrib, sum_pair_lengths, sum_rowSelectorBits]

/-- At the advertised grouping coordinate, the total number of bits reserved
by the passing broadcast obeys the paper's communication bound. -/
theorem broadcast_schedule_budget (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (hd : 0 < d) {η : ℝ} (hη : 0 ≤ η)
    (hwidth : ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
      2*2^n*Real.sqrt (n+1)*(h*b : ℕ))
    (hsel : (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η*(h*b : ℕ))
    (raw : Broadcast n d (declarationCap n d blocks b h s)) (hp : passesBroadcast b s select raw) :
    ∃ i : Fin (n+1), readCode _ raw.1 = i.val ∧
      ((∑ r, (readCode _ (raw.2 r i) + rowSelectorBits n d blocks K h i r) : ℕ) : ℝ) ≤
        padded n d blocks (h*b)*(2/Real.sqrt (n+1) + (n+1)/d + η) := by
  obtain ⟨i,hi,hD⟩ := hp
  refine ⟨i,hi,?_⟩
  rw [reserved_sum _ _ _ (i,fun r j => readCode _ (raw.2 r j)) hD]
  simpa only [Nat.cast_add,Nat.cast_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    chosen_coordinate_budget b s select hd hη hwidth hsel

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedPacketRank

/-! # Stable packet ordinals in the global bank

The address is independent of which symbol row or team discovers a packet.
Each coordinate contributes its increasing pair in base `d²`; orientation
and block number are the two final fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

variable {n d blocks : ℕ}

/-- Global packet index in the row-major cube, orientation and block bank. -/
def packetIndex (p : Packet n d blocks) : ℕ :=
  ((finFunctionFinEquiv (fun j => finProdFinEquiv (p.1.1 j).val)).val * 2 +
    p.1.2.toNat) * blocks + p.2.val

private theorem rank_tail (t : Fin (packetTrials n d blocks)) :
    (finFunctionFinEquiv (fun j => finProdFinEquiv ((packetDigits n d blocks t).1.1 j))).val =
      t.val / blocks / 2 := by
  let code := (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1
  have he (j : Fin n) : finProdFinEquiv ((packetDigits n d blocks t).1.1 j) =
      finFunctionFinEquiv.symm code j := Equiv.apply_symm_apply ..
  rw [funext he, Equiv.apply_symm_apply]
  rfl

/-- Arithmetic address computed on a packet trial. -/
def trialPacketIndex (d place blocks lo hi trial : ℕ) : ℕ :=
  (insertDigit (d*d) place (lo*d+hi) (trial / blocks / 2) * 2 +
    trial / blocks % 2) * blocks + trial % blocks

/-- Reading the index on a valid local trial produces the same global index
as directly reading the resulting physical packet. -/
theorem trialPacketIndex_eq (i : Fin (n+1)) (s : Symbols d)
    (t : {t : Fin (packetTrials n d blocks) // packetTrialValid t}) :
    trialPacketIndex d ((d*d)^i.val) blocks s.val.1.val s.val.2.val t.val.val =
      packetIndex (packetRowEquiv i s t).val := by
  let x := packetDigits n d blocks t.val
  let p := (packetRowEquiv i s t).val
  have codes : (fun j => finProdFinEquiv (p.1.1 j).val) =
      i.insertNth (α := fun _ => Fin (d*d)) (finProdFinEquiv s.val)
        (fun j => finProdFinEquiv (x.1.1 j)) := by
    apply Fin.eq_insertNth_iff.mpr
    exact ⟨by simp [p, packetRowEquiv], by ext j; simp [p, packetRowEquiv, Fin.removeNth, x]⟩
  have orientation : x.1.2.toNat = t.val.val / blocks % 2 := by
    rw [(packetDigits_values t.val).2.1]
    have hr := Nat.mod_lt (t.val.val / blocks) (by decide : 0 < 2)
    by_cases h : t.val.val / blocks % 2 = 1
    · simp [h]
    · simp [h]; omega
  change _ = ((finFunctionFinEquiv (fun j => finProdFinEquiv (p.1.1 j).val)).val * 2 +
    x.1.2.toNat) * blocks + x.2.val
  rw [codes, rank_insertNth, rank_tail, orientation, (packetDigits_values t.val).1]
  simp [trialPacketIndex, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

/-- Different packets always have distinct canonical indices, including when
the traversals see the same packet from two incident symbols. -/
theorem packetIndex_injective : Function.Injective (@packetIndex n d blocks) := by
  let encode (p : Packet n d blocks) : Fin ((d*d)^(n+1)*2*blocks) :=
    finProdFinEquiv (finProdFinEquiv (finFunctionFinEquiv
      (fun j => finProdFinEquiv (p.1.1 j).val), finTwoEquiv.symm p.1.2), p.2)
  have val (p : Packet n d blocks) : (encode p).val = packetIndex p := by
    have h (b : Bool) : (finTwoEquiv.symm b).val = b.toNat := by cases b <;> rfl
    simp only [encode, finProdFinEquiv, Equiv.coe_fn_mk, h, packetIndex]
    ring
  intro p q eqn
  have he : encode p = encode q := Fin.ext ((val p).trans (eqn.trans (val q).symm))
  have parts := finProdFinEquiv.injective he
  have fields := finProdFinEquiv.injective (congrArg Prod.fst parts)
  have hblock : p.2 = q.2 := congrArg (fun x : Fin ((d*d)^(n+1)*2) × Fin blocks => x.2) parts
  have horient : p.1.2 = q.1.2 := finTwoEquiv.symm.injective (congrArg (fun x : Fin ((d*d)^(n+1)) × Fin 2 => x.2) fields)
  refine Prod.ext (Prod.ext (funext fun j => Subtype.ext ?_) horient) hblock
  exact finProdFinEquiv.injective (congrFun (finFunctionFinEquiv.injective (congrArg Prod.fst fields)) j)

/-- Every candidate address, including a rejected one, fits in the padded
global packet bank. Thus a single interval allocation covers the entire scan. -/
theorem trialPacketIndex_lt (i : Fin (n+1)) (s : Symbols d) (t : Fin (packetTrials n d blocks)) :
    trialPacketIndex d ((d*d)^i.val) blocks s.val.1.val s.val.2.val t.val <
      (d*d)^(n+1)*2*blocks := by
  let low := finProdFinEquiv.symm t
  let upper := finProdFinEquiv.symm low.1
  let full : Fin ((d*d)^(n+1)) := finFunctionFinEquiv (i.insertNth (α := fun _ => Fin (d*d))
    (finProdFinEquiv s.val) (finFunctionFinEquiv.symm upper.1))
  let addr := finProdFinEquiv (finProdFinEquiv (full, upper.2), low.2)
  have hf : full.val = insertDigit (d*d) ((d*d)^i.val) (s.val.1.val*d+s.val.2.val)
      (t.val/blocks/2) := by
    dsimp only [full]
    rw [rank_insertNth, Equiv.apply_symm_apply]
    change insertDigit _ _ (s.val.2.val + d*s.val.1.val) _ = _
    rw [show s.val.2.val + d*s.val.1.val = s.val.1.val*d+s.val.2.val by ring]
    rfl
  have eqn : addr.val = trialPacketIndex d ((d*d)^i.val) blocks s.val.1.val s.val.2.val t.val := by
    change t.val%blocks + blocks*(t.val/blocks%2 + 2*full.val) = _
    rw [hf]
    unfold trialPacketIndex
    ring
  exact eqn ▸ addr.isLt

/-- A bounded packet-bank interval supplies the word bound for address
preparation on every local counter, independently of the grouping row. -/
theorem trialPacketBase_lt {w stride base : ℕ} (i : Fin (n+1)) (s : Symbols d)
    (t : Fin (packetTrials n d blocks)) (hs : 0 < stride)
    (allocation : base + (d*d)^(n+1)*2*blocks*stride ≤ 2^w) :
    base + trialPacketIndex d ((d*d)^i.val) blocks s.val.1.val s.val.2.val t.val * stride < 2^w :=
  (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (trialPacketIndex_lt i s t) hs) _).trans_le allocation

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelBinOrdinals

/-! # Row-major numbering of cable and data bins in the public label chooser -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube.MeanChoice Finset
open scoped BigOperators

/-- Ordered pairs precede the single-label delivery bins. Within the first square
the source is the quotient and the destination the remainder. -/
def binOrdinal (z : ℕ) : Bins z ≃ Fin ((z+1)^2+(z+1)) :=
  (Equiv.sumCongr (finProdFinEquiv.trans (finCongr (pow_two (z+1)).symm))
    (Equiv.refl _)).trans finSumFinEquiv

/-- A directed pair occupies its row-major position in the first square. -/
theorem binOrdinal_cable {z : ℕ} (u v : Fin (z+1)) :
    (binOrdinal z (.inl (u,v))).val = u.val*(z+1)+v.val := by
  change v.val+(z+1)*u.val = _
  ac_rfl

/-- A delivery bin follows all ordered pairs. -/
theorem binOrdinal_data {z : ℕ} (u : Fin (z+1)) :
    (binOrdinal z (.inr u)).val = (z+1)^2+u.val := rfl

/-- A cable position passes the square guard and division/remainder recover both labels. -/
theorem binOrdinal_cable_decode {z : ℕ} (u v : Fin (z+1)) :
    let i := (binOrdinal z (.inl (u,v))).val
    i < (z+1)^2 ∧ i/(z+1) = u.val ∧ i%(z+1) = v.val := by
  dsimp only
  rw [binOrdinal_cable]
  have bound := (finProdFinEquiv (u,v)).isLt
  change v.val+(z+1)*u.val < (z+1)*(z+1) at bound
  rw [pow_two,Nat.mul_comm u.val (z+1)]
  refine ⟨by omega,?_,?_⟩
  · simp only [Nat.mul_add_div (Nat.zero_lt_succ z),Nat.div_eq_of_lt v.isLt,Nat.add_zero]
  · simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt v.isLt]

/-- The second region fails the cable guard, and subtraction recovers the label. -/
theorem binOrdinal_data_decode {z : ℕ} (u : Fin (z+1)) :
    let i := (binOrdinal z (.inr u)).val
    (z+1)^2 ≤ i ∧ i-(z+1)^2 = u.val := by
  dsimp only; rw [binOrdinal_data]; omega

/-- The complete native trial pass computes the finite incident-row objective
from its componentwise cache and incident contributions. -/
theorem pass_score_eq {C I : Type*} [DecidableEq C] [Fintype I] {z : ℕ}
    (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (b : PassBins) (m : ℕ → ℕ)
    (means : ∀ j, m (b.addr (binOrdinal z j).val) = cache rows s x j)
    (incident : ∀ j, b.after (binOrdinal z j).val =
      incidentSum rows c (insert c s) (Function.update x c v) j) :
    b.score m ((z+1)^2+(z+1)) = scoreNat rows s x c v := by
  unfold PassBins.score scoreNat candidate
  rw [← Fin.sum_univ_eq_sum_range (fun i => m (b.addr i)*b.after i)]
  rw [← (binOrdinal z).sum_comp (fun i => m (b.addr i.val)*b.after i.val)]
  exact sum_congr rfl (fun j _ => congrArg₂ Nat.mul (means j) (incident j))

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeMeanExact

/-! # Exact agreement of the sparse integer label scan with the conditional-mean chooser

A descriptor represents every one of its bits with the same endpoint labels. Each bin's integer
cache is its true conditional mean times the square of the number of labels. The omitted
nonincident part of the trial score is constant across candidate labels, so natural-number
comparisons preserve both the order and the public first-minimum tie rule.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Balancing Finset
open scoped BigOperators

variable {C E A : Type*} [Fintype C] [DecidableEq C] [Fintype E] [Fintype A] {z : ℕ}

/-- Descriptor array consisting of all oriented cables and deliveries in their public order. -/
def trafficRows (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) : E ⊕ A → Traffic C :=
  Sum.elim (fun e => .cable (src e) (dst e) (w e)) (fun a => .delivery (recv a) (v a))

/-- Actual loads of all unit wires and data bits in the supplied descriptors. -/
abbrev bitLoads (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) :=
  loads (z := z) (fun b : Bits w => src b.1) (fun b : Bits w => dst b.1) (fun b : Bits v => recv b.1)

private theorem bits_mean {I : Type*} [Fintype I] (w : I → ℕ) (p : I → Pattern C (Fin (z+1)))
    (s : Finset C) (x : C → Fin (z+1)) :
    conditioned (load (fun b : Bits w => p b.1)) s x = ∑ i, (w i : ℝ)*pinnedChance (p i) s x := by
  unfold conditioned load
  rw [expect_sum_comm]
  simp_rw [expect_pinned_hit]
  exact sum_bits w (fun i => pinnedChance (p i) s x)

/-- The physical bin cache equals the conditioned mean of the expanded bits with common
denominator `(z+1)^2`, including bins whose two label symbols agree. -/
theorem cache_scaled (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) (hne : ∀ e, src e ≠ dst e)
    (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) :
    (cache (trafficRows src dst recv w v) s x j : ℝ) =
      (z+1 : ℝ)^2 * mean (bitLoads src dst recv w v) s x j := by
  rcases j with ⟨u,t⟩|u
  · change _ = (z+1 : ℝ)^2 * conditioned (load (fun b : Bits w => cable src dst u t b.1)) s x
    rw [bits_mean, mul_sum]
    simp only [cache,Fintype.sum_sum_type,trafficRows,Sum.elim_inl,Sum.elim_inr,rowNat,
      Finset.sum_const_zero,add_zero,Nat.cast_sum]
    apply sum_congr rfl
    intro e _
    have scaled := factor_cable s x (src e) (dst e) u t (hne e)
    change (factor s x (src e) u * factor s x (dst e) t : ℕ) = (z+1 : ℝ)^2 * pinnedChance (cable src dst u t e) s x at scaled
    rw [Nat.mul_assoc,Nat.cast_mul,scaled]
    ring
  · change _ = (z+1 : ℝ)^2 * conditioned (load (fun b : Bits v => datum recv u b.1)) s x
    rw [bits_mean,mul_sum]
    simp only [cache,Fintype.sum_sum_type,trafficRows,Sum.elim_inl,Sum.elim_inr,rowNat,
      Finset.sum_const_zero,zero_add,Nat.cast_sum]
    apply sum_congr rfl
    intro a _
    have scaled := factor_datum s x (recv a) u
    change (factor s x (recv a) u : ℝ) = (z+1 : ℝ)*pinnedChance (datum recv u a) s x at scaled
    rw [Nat.cast_mul,Nat.cast_mul,scaled]
    push_cast
    ring

/-- Each row-score comparison is the corresponding comparison of the full real trial
scores; equality is therefore preserved too. -/
theorem scoreNat_le_iff (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) (hne : ∀ e, src e ≠ dst e)
    (s : Finset C) (x : C → Fin (z+1)) (c : C) (u t : Fin (z+1)) :
    scoreNat (trafficRows src dst recv w v) s x c u ≤ scoreNat (trafficRows src dst recv w v) s x c t ↔
      trial (bitLoads src dst recv w v) s x c u ≤ trial (bitLoads src dst recv w v) s x c t := by
  let rows := trafficRows src dst recv w v
  obtain ⟨off, hoff⟩ := exists_offset rows s x c
  have scaled (q : Fin (z+1)) : (scoreNat rows s x c q : ℝ)+off =
      (z+1 : ℝ)^4*trial (bitLoads src dst recv w v) s x c q := by
    calc (scoreNat rows s x c q : ℝ)+off =
           ∑ j, (cache rows s x j : ℝ)*(cache rows (insert c s) (Function.update x c q) j : ℝ) := by
             exact_mod_cast hoff q
         _ = _ := by
           dsimp only [rows,trial,dot]
           rw [mul_sum]
           apply sum_congr rfl
           intro j _
           rw [cache_scaled src dst recv w v hne,cache_scaled src dst recv w v hne]
           ring
  change scoreNat rows s x c u ≤ scoreNat rows s x c t ↔ _
  rw [← Nat.cast_le (α := ℝ), ← add_le_add_iff_right (off : ℝ), scaled u, scaled t]
  exact mul_le_mul_iff_right₀ (by positivity)

/-- A finite increasing-order scan preserves its exact first result whenever all score
comparisons agree, even in the presence of repeated minimal values. -/
theorem firstMinimum_of_compare {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    (f : Fin (z+1) → X) (g : Fin (z+1) → Y) (h : ∀ a b, f a ≤ f b ↔ g a ≤ g b) :
    firstMinimum f = firstMinimum g := by
  have same (l : List (Fin (z+1))) : l.argmin f = l.argmin g := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.argmin_cons,List.argmin_cons,ih]
      cases l.argmin g with
      | none => rfl
      | some b =>
        have cmp : f b < f a ↔ g b < g a := lt_iff_not_ge.trans ((not_congr (h a b)).trans lt_iff_not_ge.symm)
        change (if f b < f a then some b else some a) = if g b < g a then some b else some a
        by_cases hlt : f b < f a
        · rw [ite_eq_left hlt,ite_eq_left (cmp.mp hlt)]
        · rw [ite_eq_right hlt,ite_eq_right (fun h => hlt (cmp.mpr h))]
  exact congrArg (fun m : Option (Fin (z+1)) => m.getD 0) (same _)

/-- An integer-only scan in public cell order, updating its existing cache after each pin. -/
def scanNat {I : Type*} [Fintype I] (rows : I → Traffic C) : List C → Finset C →
    (C → Fin (z+1)) → (Bins z → ℕ) → (C → Fin (z+1))
  | [], _, x, _ => x
  | c :: cs, s, x, old =>
    if c ∈ s then scanNat rows cs s x old else
      let u := firstMinimum (candidate rows s x c old)
      scanNat rows cs (insert c s) (Function.update x c u) (commit rows s x c u old)

/-- The returned labeling is exactly the one from the true conditioned-mean scan. -/
theorem scanNat_eq_follow (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) (hne : ∀ e, src e ≠ dst e)
    (cs : List C) (s : Finset C) (x : C → Fin (z+1)) :
    scanNat (trafficRows src dst recv w v) cs s x (cache (trafficRows src dst recv w v) s x) =
      follow (bitLoads src dst recv w v) cs s x := by
  induction cs generalizing s x with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : c ∈ s
    · simpa only [scanNat,follow,ite_eq_left hc] using ih s x
    · have choose : firstMinimum (candidate (trafficRows src dst recv w v) s x c (cache (trafficRows src dst recv w v) s x)) =
          firstMinimum (trial (bitLoads src dst recv w v) s x c) :=
        firstMinimum_of_compare _ _ (scoreNat_le_iff src dst recv w v hne s x c)
      simp only [scanNat,follow,ite_eq_right hc,choose,commit_cache]
      exact ih _ _

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeMeanPacked

/-! # Packing the crossing bits with the incident-row label chooser

The algorithm visits every cell once in a prescribed order. Its choices balance the
live cable widths and incoming data simultaneously, and therefore determine an injection
of the live bits into the common packet capacity in Section 8.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Finset

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)
variable {A : Type*} [Fintype A] (recv : A → Cell) (dataWidth : A → ℕ)

/-- Integer labels selected using the two sets of actual bits. -/
noncomputable def meanPackedCodes (cs : List Cell) (z : ℕ) : Cell → Fin (z+1) :=
  MeanChoice.follow (MeanChoice.loads (fun b : LiveBit N cell => crossSrc N cell b.1)
    (fun b : LiveBit N cell => crossDst N cell b.1) (fun b : Balancing.Bits dataWidth => recv b.1))
    cs ∅ (fun _ => 0)

/-- Product labels decoded from the chosen numeric codes. -/
noncomputable def meanPackedLabel (cs : List Cell) (n d : ℕ) (hd : 0 < d) : Cell → Label (n+1) d :=
  decodeProduct n d hd ∘ meanPackedCodes N cell recv dataWidth cs (d^(n+1)-1)

/-- The incident-row chooser satisfies both capacity inequalities on the packed network. -/
theorem meanPackedLoads (cs : List Cell) (nodup : cs.Nodup) (cover : cs.toFinset = univ)
    (n d : ℕ) (hd : 0 < d) {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1))) :
    let label := meanPackedLabel N cell recv dataWidth cs n d hd
    (∀ u v, Balancing.load (Balancing.cable (fun b : LiveBit N cell => crossSrc N cell b.1)
      (fun b : LiveBit N cell => crossDst N cell b.1) u v) label ≤ 4*W/(d^(n+1) : ℕ)^2) ∧
    ∀ u, Balancing.load (Balancing.datum (fun b : Balancing.Bits dataWidth => recv b.1) u)
      label ≤ 4*W/(d^(n+1) : ℕ) := by
  let Z := d^(n+1)
  let z := Z-1
  have hZ : 0 < Z := pow_pos hd _
  have hz : z+1 = Z := by dsimp only [z]; omega
  have hzR : (z : ℝ)+1 = Z := by exact_mod_cast hz
  have slack := h.variance
  change (Z : ℝ)^2*(4*W*M)+Z*(W*M) ≤ (W/(Z : ℝ)^2)^2 at slack
  rw [← hzR] at slack
  obtain ⟨hc,ha⟩ := MeanChoice.balanced (z := z)
    (fun b : LiveBit N cell => crossSrc N cell b.1) (fun b : LiveBit N cell => crossDst N cell b.1)
    (fun b : Balancing.Bits dataWidth => recv b.1) cs nodup cover W M (fun b => b.1.property)
    h.cableVolume h.dataVolume h.cableIncidence h.dataIncidence slack
  rw [hzR] at hc ha
  refine ⟨balanced_decode (decodeProduct n d hd) (crossSrc N cell) (crossDst N cell)
    (crossWidth N cell) (meanPackedCodes N cell recv dataWidth cs z) (fun e => e.property) _ hc, ?_⟩
  intro u
  have hx := ha ((decodeProduct n d hd).symm u)
  simpa only [Balancing.load, Balancing.datum, Balancing.hit, mem_singleton, forall_eq,
    meanPackedLabel, Function.comp_apply, ← Equiv.eq_symm_apply, meanPackedCodes, z, Z] using hx

/-- The physical crossing-bit embedding obtained by the incident-row chooser. -/
noncomputable def meanPackedEmbedding (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (nodup : cs.Nodup) (cover : cs.toFinset = univ) (n d : ℕ) (hd : 0 < d)
    {bc : ℕ} (hb : 0 < bc) {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1))) :
    LiveBit N cell ↪ Slot n d (blocksFor W bc (d^(n+1))) bc :=
  balancedPackedEmbedding N cell ord (meanPackedLabel N cell recv dataWidth cs n d hd)
    ((Nat.cast_nonneg _).trans h.dataVolume) hb (pow_pos hd _) (meanPackedLoads N cell recv dataWidth
      cs nodup cover n d hd h).1

/-- Exact bin and offset after labeling. This applies also to an edge whose endpoint labels agree. -/
theorem meanPackedEmbedding_address (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (nodup : cs.Nodup) (cover : cs.toFinset = univ) (n d : ℕ) (hd : 0 < d)
    {bc : ℕ} (hb : 0 < bc) {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1)))
    (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let label := meanPackedLabel N cell recv dataWidth cs n d hd
    let s := meanPackedEmbedding N cell recv dataWidth ord cs nodup cover n d hd hb h ⟨e,j⟩
    s.1 = (label (crossSrc N cell e), label (crossDst N cell e)) ∧
      s.2.val = intervalStart (cablePair ord (crossSrc N cell) (crossDst N cell) label)
        (crossWidth N cell ∘ ord.symm) (ord e) + j.val := by
  exact packedSlot_address N cell ord _ _ _ _ e j

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeCommonVolume

/-! # One physical packet reservation for every terminal history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Finset Filter TeamScales

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [DecidableEq Cell]
    {A : Type*} [Fintype A] {N : Network D P bits} {cell : N.Site → Cell}
    {recv : A → Cell} {dataWidth : A → ℕ} {M Z : ℕ}

/-- Once the balancing inequality holds at a positive volume, it also holds
at a larger volume. Incidence at each actual cell stays bounded by the same M. -/
theorem PackedLabelBudget.enlarge {W X : ℝ} (budget : PackedLabelBudget N cell recv dataWidth W M Z)
    (positive : 0 < W) (room : W ≤ X) : PackedLabelBudget N cell recv dataWidth X M Z := by
  let t := X/W
  have ht : 1 ≤ t := (one_le_div positive).mpr room
  have nonneg : 0 ≤ t := zero_le_one.trans ht
  have eq : t*W = X := div_mul_cancel₀ X positive.ne'
  refine ⟨budget.cableVolume.trans (by gcongr),budget.dataVolume.trans room,
    budget.cableIncidence,budget.dataIncidence,?_⟩
  calc
    _ = t*((Z:ℝ)^2*(4*W*M) + Z*(W*M)) := by rw [← eq]; ring
    _ ≤ t*(W/(Z:ℝ)^2)^2 := mul_le_mul_of_nonneg_left budget.variance nonneg
    _ ≤ t^2*(W/(Z:ℝ)^2)^2 := mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg nonneg (sub_nonneg.mpr ht)]) (sq_nonneg _)
    _ = _ := by rw [← eq,mul_div_assoc,mul_pow]

/-- A common threshold gives the same reservation to every network and every
history at a fixed processor length. The genuine volume and incidence bounds
can come from a smaller initial budget, including an empty network. -/
theorem eventually_common_label_budget {α ξ : ℝ} (hα : 0 < α) (a : ℕ)
    (gap : 24*α*a + 1/4 < 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R : ℕ), 1 ≤ r → 1 ≤ R →
      let X := (R*exterior ξ r n : ℕ)
      ∀ {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [DecidableEq Cell]
        {A : Type*} [Fintype A] {N : Network D P bits} {cell : N.Site → Cell}
        {recv : A → Cell} {width : A → ℕ} {M : ℕ} {W : ℝ},
        PackedLabelBudget N cell recv width W M (labelCount α a n) →
        W ≤ X → (M:ℝ) ≤ (n:ℝ)^(1/4:ℝ) →
        PackedLabelBudget N cell recv width X M (labelCount α a n) := by
  have pos : 0 < 1-ξ := (by positivity : 0 < 24*α*a+1/4).trans gap
  filter_upwards [eventually_balancing_slack hα a gap,eventually_exterior_volume_lower pos] with n slack volume
  intro r R hr hR X D P bits Cell eqCell A finiteA N cell recv width M W budget small incidence
  have lower : (n:ℝ)^(1-ξ)/2 ≤ X := by simpa only [X,Nat.mul_comm R] using volume r R hr hR
  exact ⟨budget.cableVolume.trans (by gcongr),budget.dataVolume.trans small,budget.cableIncidence,
    budget.dataIncidence,slack X M lower (Nat.cast_nonneg _) incidence⟩

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalLayoutFieldContraction

/-! # Finite-field evaluation of the full physical layout

A finite field accumulator on a fixed processor table multiplies the actual
local factors of each path. At every sufficiently large processor length the
sum over shared links can therefore be computed from the product-weighted
paths on the complete physical words. Substitution into a packed network uses
those same words at the original batch ports and expands into its actual cells.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP RAMTape UniversalMachine Filter Crossing Packing TeamContraction FieldTeam
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]

/-- The one compiled literal realizes the finite-field product-weighted validator on
the complete wiring. Its threshold is independent of the assignments, geometry and
number of teams, and the factors may be arbitrary elements of the finite field. -/
theorem eventually_field_product_contraction {K Q : Type} [DecidableEq K] [Fintype K] [Fintype Q]
    (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (factor terminal : Q → F) (start : Q) :
    let P := FieldStack.clockedMachine input u (FieldStack.productCode C factor)
      (FieldStack.productOutput factor terminal) (start,Fintype.equivFin F 1)
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix P → ∀ pin,
      fieldContraction G F pin = ∑ ext : Exterior R r link → Bool, ∏ team : Fin (R+1),
        ∑ int : Edge → Bool, ∏ j : Fin r,
          FieldStack.productPaths C factor terminal (n^u) start
            (StackCompiler.labeledInput input (G.input pin ext int team j)) := by
  intro P
  filter_upwards [FieldTeam.eventually_site_value input u hu clock (FieldStack.productCode C factor)
    (FieldStack.productOutput factor terminal) (start,Fintype.equivFin F 1)] with n atLength
  intro R r t d link inner Edge _ G hG pin
  rw [fieldContraction_eq]
  apply Finset.sum_congr rfl
  intro ext _
  apply Finset.prod_congr rfl
  intro team _
  unfold fieldValue
  apply Finset.sum_congr rfl
  intro int _
  apply Finset.prod_congr rfl
  intro j _
  simpa only [FieldStack.productCode_value,one_mul] using
    atLength _ _ _ _ _ _ _ G hG pin ext int team j

/-- The field value of a real layout, with the original team order, equals the
sum over the independently assigned cell interiors of the adaptively packed network. -/
theorem field_contraction_eq_cells {R r t d link inner n D b K : ℕ}
    {Edge Cell : Type} [Fintype Edge] [Fintype Cell] [DecidableEq Cell]
    (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (B : ValuedPack F D (fun _ : Fin r × Fin n => 1))
    (computes : ∀ x, B.tensor x = FiniteDiagonal.tensorPower F n r x)
    (h : ℕ) (e : PackPorts Unit b K h ≃ Fin (R+1))
    (select : ∀ l (child : Fin K → ValuedPack F D (packWidth (fun _ : Fin r × Fin n => 1) b K l)),
      Shortening.History (parallelPacks child)) :
    let H := packHistory (unshortened B b K 0) (fun l child => replacementProfiles (select l child)) h
    ∀ (cells : (i : H.Index) → (H.term i).1.Site → Cell)
      (pos : Cell → {x : EuclideanSpace ℝ (Fin D) // ‖x‖ ≤ 1}),
      fieldContraction G F pin = ∑ links : Layout.Wire R r link Edge → Bool, ∑ i : H.Index,
        let p := H.term i
        (p.1.cellNetwork (cells i) pos).value (p.1.cellTables (cells i) pos p.2)
          (packInputs b K h (fun team proc _ => (G.slot (e team,proc.1) proc.2).read pin links)) := by
  intro H cells pos
  rw [fieldContraction_eq_live G b K h e pin]
  have expansion := FiniteDiagonal.live_eq_cell_expansion (Wire := Layout.Wire R r link Edge)
    B computes h select
    (fun links => packInputs b K h (fun team proc _ => (G.slot (e team,proc.1) proc.2).read pin links))
    cells pos
  exact expansion.trans (Finset.sum_congr (by ext; simp) (fun _ _ => rfl))

/-- Replacing checked histories by actual native RAM traces preserves the full
field-valued contraction, including factors outside the prime subfield. -/
theorem field_contraction_eq_native_values {R r t d link inner n w : ℕ}
    {Edge : Type} [Fintype Edge] {S : Type*} (G : Wiring R r t d link inner n Edge)
    (pin : Fin d → Bool)
    (M : (Exterior R r link → Bool) → Fin (R+1) → MachineInput w S)
    (b : ∀ ext team, Bounds r (M ext team).inputSize)
    (place : ∀ ext team, Placement (b ext team) w)
    (weight : (Exterior R r link → Bool) → Fin (R+1) → TeamRAM.Event w → F)
    (localHistories : ∀ ext team, fieldValue G F pin ext team =
      FieldTeam.historyValue (M ext team) (b ext team) (place ext team) (weight ext team)) :
    fieldContraction G F pin = ∑ ext : Exterior R r link → Bool, ∏ team : Fin (R+1),
      FieldTeam.nativeValue (M ext team) (b ext team) (weight ext team) := by
  rw [fieldContraction_eq]
  exact Finset.sum_congr rfl fun ext _ => Finset.prod_congr rfl fun team _ =>
    (localHistories ext team).trans (FieldTeam.historyValue_eq_native ..)

end Diagonal

end BorderVNP
end Computability
end OAI

end
