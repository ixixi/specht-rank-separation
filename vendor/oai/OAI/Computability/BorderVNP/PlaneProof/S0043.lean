module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0009
public import OAI.Computability.BorderVNP.PlaneProof.S0030
public import OAI.Computability.BorderVNP.PlaneProof.S0022
public import OAI.Computability.BorderVNP.PlaneProof.S0029
public import OAI.Computability.BorderVNP.PlaneProof.S0013
public import OAI.Computability.BorderVNP.PlaneProof.S0033

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.Rate

/-!
# The rate and characteristic quantifiers in Theorem 1.1

The absolute coefficient comes from the two rounded scales in §4. A single
small circuit at a sufficiently large length supplies a fixed shortening, to
which the stretch lemma can then be applied at *all* sufficiently large lengths.
The field extension argument in §2.1 subsequently transfers a single threshold
to every field in the chosen characteristic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Rate
universe u

open Filter
open BorderVNP.Crossing

/-- The exponent coefficient after allowing for both floors in the §4 construction. -/
noncomputable def crossingConstant (c₀ c₁ c₂ : ℝ) : ℝ :=
  c₂ * (Real.sqrt (c₀ / 2) * (c₁ / 2) ^ (5 / 4 : ℝ))

/-- The rate coefficient depends only on the absolute constants chosen for §4. -/
theorem crossingConstant_pos {c₀ c₁ c₂ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    0 < crossingConstant c₀ c₁ c₂ := by
  unfold crossingConstant
  positivity

/-- The last paragraph of §4.4. The stretch exponent may depend on the shortening
selected at one exceptional length. The final coefficient depends only on the
parameters of the crossing, even if the threshold depends on the characteristic. -/
theorem eventual_rate_of_single_shortening {c₀ c₁ c₂ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁)
    (h₂ : 0 < c₂) (s : ℕ → ℕ) (shortening : Prop)
    (small : ∀ᶠ n : ℕ in atTop,
      (s n : ℝ) ≤ (2 : ℝ) ^ (c₂ * (width c₁ n * Real.sqrt (directions c₀ (width c₁ n)))) →
        shortening)
    (stretch : shortening → ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ s n) :
    ∀ᶠ n : ℕ in atTop, rate (crossingConstant c₀ c₁ c₂) n ≤ s n := by
  apply eventually_large_of_stretch
  intro hbad
  apply stretch
  obtain ⟨n, hn, hc, hw⟩ := (hbad.and_eventually (small.and (width_sqrt_directions h₀ h₁))).exists
  apply hc
  apply hn.le.trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [crossingConstant, mul_assoc]
  exact mul_le_mul_of_nonneg_left hw.1 h₂.le

/-- A positive coefficient in the logarithmic rate beats every fixed polynomial
exponent. In particular it also excludes polynomial size with an arbitrary
multiplicative constant and length cutoff. -/
theorem superpolynomial_of_rate {c : ℝ} (hc : 0 < c) {s : ℕ → ℕ}
    (h : ∀ᶠ n : ℕ in atTop, rate c n ≤ s n) : VPVNP.EventuallySuperpolynomial s := by
  intro C _
  apply eventually_atTop.1
  filter_upwards [eventually_atTop.2 (eventually_pow_lt_rate hc C), h] with n hp hs
  exact_mod_cast hp.trans_le hs

/-- An explicit VNP family with the component rate separates VNP from the usual
full-coefficient border VP class on the same variable types. -/
theorem vnp_not_subset_of_rate {F : Type*} [Field F] {X : ℕ → Type} [∀ n, Fintype (X n)]
    (p : VPVNP.Family F X) (d : ℕ → ℕ) (hp : VPVNP.IsVNP p) {c : ℝ} (hc : 0 < c)
    (hsize : ∀ᶠ n : ℕ in atTop, rate c n ≤ borderSize (d n) (p n)) :
    ¬ {g : VPVNP.Family F X | VPVNP.IsVNP g} ⊆ {g | IsBorderVP g} := by
  intro incl
  exact not_isBorderVP_of_eventual_size (superpolynomial_of_rate hc hsize) (incl hp)

/-- Scalar extension gives a threshold for each characteristic before the field
is quantified. Ground estimates suffice over the rationals and the prime fields. -/
theorem uniform_of_prime_fields {σ : ℕ → Type*} (f : ∀ n, MvPolynomial (σ n) ℤ)
    (d : ℕ → ℕ) (c : ℝ)
    (zero : ∀ᶠ n : ℕ in atTop,
      rate c n ≤ borderSize (d n) (MvPolynomial.map (Int.castRingHom ℚ) (f n)))
    (prime : ∀ q : ℕ, ∀ hq : q.Prime, letI : Fact q.Prime := ⟨hq⟩
      ∀ᶠ n : ℕ in atTop,
        rate c n ≤ borderSize (d n) (MvPolynomial.map (Int.castRingHom (ZMod q)) (f n))) :
    ∀ q : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ (F : Type u) [Field F] [CharP F q],
      rate c n ≤ borderSize (d n) (MvPolynomial.map (Int.castRingHom F) (f n)) := by
  intro q
  have lift (K : Type) [Field K] [CharP K q]
      (h : ∀ᶠ n : ℕ in atTop,
        rate c n ≤ borderSize (d n) (MvPolynomial.map (Int.castRingHom K) (f n))) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ (F : Type u) [Field F] [CharP F q],
        rate c n ≤ borderSize (d n) (MvPolynomial.map (Int.castRingHom F) (f n)) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    refine ⟨N, fun n hn F _ _ => ?_⟩
    rw [← borderSize_intCast_eq (K := K) (F := F) q (d n) (f n)]
    exact hN n hn
  by_cases hz : q = 0
  · subst q
    exact lift ℚ zero
  by_cases hp : q.Prime
  · let : Fact q.Prime := ⟨hp⟩
    exact lift (ZMod q) (prime q hp)
  · refine ⟨0, fun _ _ F _ _ => ?_⟩
    exact ((CharP.char_is_prime_or_zero F q).elim hp hz).elim

end Rate

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionDataSlabs

/-! # Distinct destination bits in the compacted data directory and the cell banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open CellSlabs Function
open scoped Classical

/-- Candidate numbers retained by the positive-width compacting writer. -/
def Layout.populated (d : Layout) (pp lp : ℕ → ℕ × ℕ) : List ℕ :=
  (List.range d.candidates).filter fun i => 0 < (d.row pp lp i).width

/-- The concrete demand directory preserves the exact increasing order of the
selected candidate numbers. -/
theorem Layout.directory_eq_populated (d : Layout) (pp lp : ℕ → ℕ × ℕ) :
    d.directory pp lp = (d.populated pp lp).map (d.row pp lp) := by
  simp [Layout.directory,Layout.populated,List.filter_map,Function.comp_def]

/-- Candidate number of each actual populated row. Filtering never identifies two
indices, including when two records have the same source or target team. -/
def Layout.populatedIndex (d : Layout) (pp lp : ℕ → ℕ × ℕ) :
    Fin (d.directory pp lp).length ↪ Fin d.candidates where
  toFun i :=
    let h : i.val < (d.populated pp lp).length := by simpa only [d.directory_eq_populated,List.length_map] using i.isLt
    let n := (d.populated pp lp)[i.val]'h
    ⟨n, List.mem_range.mp (List.mem_filter.mp (List.getElem_mem h)).1⟩
  inj' := by
    intro i j e
    have same := congrArg Fin.val e
    have nd : (d.populated pp lp).Nodup := List.nodup_range.filter _
    exact Fin.ext (nd.getElem_inj_iff.mp same)

/-- Reading a compacted input record is the candidate evaluated at its true public number. -/
theorem Layout.populatedRow (d : Layout) (pp lp : ℕ → ℕ × ℕ) (i : Fin (d.directory pp lp).length) :
    (d.directory pp lp)[i.val] = d.row pp lp (d.populatedIndex pp lp i) := by
  simp only [d.directory_eq_populated,List.getElem_map]
  rfl

namespace DataSlabs

variable {A : Type*} [Fintype A] {cells : ℕ}
variable (cell : A → Fin cells) (row : A ↪ ℕ) (width : A → ℕ)

/-- Physical size of the supplied-data portion of a cell bank. -/
noncomputable def size (c : Fin cells) : ℕ := ∑ t, if cell t = c then width t else 0

/-- Within-cell displacement of the first bit of a supplied private description or
live input block. Only the widths of earlier supplied words belonging to this cell
contribute. -/
noncomputable def base (a : A) : ℕ :=
  start row (fun t => if cell t = cell a then width t else 0) a

/-- The slot interval fits into its owning bank even for an empty supplied word. -/
theorem base_end_le (a : A) : base cell row width a + width a ≤ size cell width (cell a) := by
  simpa [base,size] using end_le_capacity row (fun t => if cell t = cell a then width t else 0) a

/-- The fixed-stride absolute address used by the two-word cell-owner directory. -/
noncomputable def address (origin stride : ℕ) (x : (a : A) × Fin (width a)) : ℕ :=
  origin+(cell x.1).val*stride+base cell row width x.1+x.2.val

/-- The absolute addresses distinguish every supplied slot on every cell. Within one
cell this uses the checked row-prefix bijection. Across cells it uses the fitted stride. -/
theorem address_injective (origin stride : ℕ) (room : ∀ c, size cell width c ≤ stride) :
    Injective (address cell row width origin stride) := by
  rintro ⟨a,k⟩ ⟨b,j⟩ eq
  change origin + (cell a).val*stride + base cell row width a + k.val =
    origin + (cell b).val*stride + base cell row width b + j.val at eq
  have ha := (Nat.add_lt_add_left k.isLt _).trans_le ((base_end_le cell row width a).trans (room _))
  have hb := (Nat.add_lt_add_left j.isLt _).trans_le ((base_end_le cell row width b).trans (room _))
  have same : cell a = cell b := by
    apply Fin.ext
    rcases lt_trichotomy (cell a).val (cell b).val with hl | he | hg
    · have h := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hl)
      rw [Nat.succ_mul] at h; omega
    · exact he
    · have h := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hg)
      rw [Nat.succ_mul] at h; omega
  let wid := fun t => if cell t = cell a then width t else 0
  let ka : Fin (wid a) := ⟨k.val, by simp [wid]⟩
  let jb : Fin (wid b) := ⟨j.val, by simp [wid,same]⟩
  have val : (ordinal row wid ⟨a,ka⟩).val = (ordinal row wid ⟨b,jb⟩).val := by
    have eb : base cell row width b = start row wid b := by simp [base,wid,same]
    change base cell row width a + k.val = start row wid b + j.val
    rw [← eb]
    rw [same] at eq
    omega
  have hk := (ordinal row wid).injective (Fin.ext val)
  have eab : a = b := congrArg Sigma.fst hk
  subst b
  exact congrArg (Sigma.mk a) (Fin.ext (by omega : k.val = j.val))

end DataSlabs
end Packing.Directory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.OrderedIntervalMap

/-!
# Degree-coordinate maps for specialization to words

Reading a fixed target word after marking the source degree is a linear function
of the source coefficients. This supplies the map on affine spaces used in the
closure step of Lemma 13.1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Ordered

variable {K E σ τ : Type*} [Field K] [Field E]

/-- The coordinate polynomial of one target word after source-degree marking. -/
noncomputable def wordCoordinate [Fintype σ] (d e : ℕ) (v : σ → WordPoly K τ)
    (w : Fin e → τ) : MvPolynomial (Fin d → σ) K :=
  ∑ a : Fin d → σ, MvPolynomial.X a * MvPolynomial.C ((FreeMonoid.lift v (word a)).coeff (word w))

/-- The affine coordinate map agrees with marking the input and reading its output words. -/
theorem eval_wordCoordinate [Fintype σ] (d e : ℕ) (v : σ → WordPoly K τ)
    (p : WordPoly K σ) :
    (fun w => MvPolynomial.eval (coefficients d p) (wordCoordinate d e v w)) =
      coefficients e (markedComponent d v p) := by
  classical
  funext w
  rw [markedComponent_eq_sum]
  simp [wordCoordinate, coefficients, MonoidAlgebra.coeff_smul, Finsupp.finsetSum_apply]

/-- Scalar extension of the row-ordered permanent or determinant is the same family
with coefficients in the extended field. -/
theorem map_rowPolynomial (f : K →+* E) (n : ℕ) (signed : Bool) :
    MonoidAlgebra.mapRingHom (FreeMonoid (Fin n × Fin n)) f (rowPolynomial K n signed) =
      rowPolynomial E n signed := by
  simp [rowPolynomial, map_sum, apply_ite f]

/-- The row-ordered permutation sums have only words of length `n` in their support. -/
theorem rowPolynomial_word_length (n : ℕ) (signed : Bool) (w : FreeMonoid (Fin n × Fin n))
    (hw : w ∈ (rowPolynomial K n signed).coeff.support) : w.toList.length = n := by
  classical
  by_contra hn
  apply Finsupp.mem_support_iff.mp hw
  change (∑ π : Equiv.Perm (Fin n), MonoidAlgebra.single (word fun i => (i, π i))
    (if signed then (((Equiv.Perm.sign π : ℤˣ) : ℤ) : K) else 1)).coeff w = 0
  have hz (π : Equiv.Perm (Fin n)) : word (fun i => (i,π i)) ≠ w :=
    fun h => hn (by rw [← h]; simp [word])
  simp [hz, Finsupp.finsetSum_apply]

/-- Marked substitution of the output is evaluation of the same shared program
in the marker polynomial algebra. -/
theorem marked_word_output {s : ℕ} (c : VPVNP.Circuit K σ s)
    (v : σ → WordPoly K τ) (d : ℕ) :
    markedComponent d v (output c) =
      (c.eval (algebraMap K (Polynomial (WordPoly K τ)))
        (fun x => Polynomial.C (v x) * Polynomial.X)).coeff d := by
  let y := fun x => Polynomial.C (v x) * Polynomial.X
  unfold markedComponent output
  change ((substitute y).toRingHom (c.eval _ _)).coeff d = _
  rw [c.eval_hom]
  apply congrArg (fun g : Polynomial _ => g.coeff d)
  congr 1
  · funext r
    simp [y, substitute, MonoidAlgebra.lift_single, Algebra.smul_def]
  · funext x
    simp [y, substitute, MonoidAlgebra.lift_single]

end Ordered

end BorderVNP
end Computability
end OAI

end
