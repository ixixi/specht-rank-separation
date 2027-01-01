module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0080
public import OAI.Computability.BorderVNP.PlaneProof.S0081
public import OAI.Computability.BorderVNP.PlaneProof.S0056
public import OAI.Computability.BorderVNP.PlaneProof.S0038
public import OAI.Computability.BorderVNP.PlaneProof.S0067
public import OAI.Computability.BorderVNP.PlaneProof.S0073
public import OAI.Computability.BorderVNP.PlaneProof.S0050
public import OAI.Computability.BorderVNP.PlaneProof.S0058
public import OAI.Computability.BorderVNP.PlaneProof.S0006
public import Mathlib.Order.Hom.Set
public import OAI.Computability.BorderVNP.PlaneProof.S0082

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenAddressQuotient

/-!
# Combining seeds in the quotient host

The old sites live in the quotient. For each seed we lift its endpoint slots
in a common neighborhood of the canonical crossing. Separate slots at a single
old site may use different lifts. Projecting the inserted profile back to the
quotient does not increase any interior or hook distance.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] {Q : Type*} [PseudoMetricSpace Q]
variable {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- A nonexpanding projection does not increase interior wire lengths. -/
theorem placedCost_project (G : Network D P bits) (sites : G.Site → HyperbolicHost I)
    (π : HyperbolicHost I → Q) (hπ : ∀ x y, dist (π x) (π y) ≤ dist x y) :
    placedCost G (π ∘ sites) ≤ placedCost G sites :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (hπ _ _) (Nat.cast_nonneg _)

/-- A separate lift of every old endpoint bounds the corresponding hook. -/
theorem hookCost_project [Fintype P] (G : Network D P bits) (sites : G.Site → HyperbolicHost I)
    (π : HyperbolicHost I → Q) (hπ : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (old : P → Q) (lifts : P → HyperbolicHost I) (hl : ∀ i, π (lifts i) = old i) :
    hookCost G (π ∘ sites) old ≤ hookCost G sites lifts := by
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← hl i]
  exact hπ _ _

variable {m : ℕ} {K : Type*} [Field K] {A : Type} [Fintype A]

/-- Actual charged length after projecting each seed's inserted sites into the quotient. -/
noncomputable def combinedQuotientLength (e : PaidIdentity K D m) (j : A → ℕ)
    (p : Pack D P bits K) (t : AddressPartition p.layout A)
    (b : ∀ a, Bundle p.layout (t.part a) (j a * m))
    (old : p.layout.Site → Q) (charged : p.layout.Edge → Bool)
    (π : A → HyperbolicHost I → Q) (charts : A → SeedChart I D) (q : ProfileCounts e j) : ℝ :=
  let nets := seedNetwork e j t b q
  let atSeed := fun a v => π a ((charts a).atSite ((nets a).position v))
  chargedLength ((p.layout.cut t.selected).sew (t.parallel nets))
    (Sum.elim old (t.parallelSites nets atSeed)) (profileCharges p.layout t.selected _ charged)

/-- All profiles save the same fraction of the matched length in the quotient.
The original segment lengths are measured there. The only lifts needed are
the individual hook endpoints for each seed. -/
theorem quotient_combining_saving (e : PaidIdentity K D m) (hD : 0 < D) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ {Q : Type*} [PseudoMetricSpace Q] {P : Type*} {bits : P → ℕ}
      (p : Pack D P bits K) {A : Type} [Fintype A] (t : AddressPartition p.layout A)
      (j : A → ℕ) (b : ∀ a, Bundle p.layout (t.part a) (j a*m))
      (old : p.layout.Site → Q) (charged : p.layout.Edge → Bool)
      (π : A → HyperbolicHost I → Q) (charts : A → SeedChart I D)
      (lifts : ∀ a, p.layout.CutPorts (t.part a) → HyperbolicHost I),
      (∀ a x y, dist (π a x) (π a y) ≤ dist x y) →
      (∀ a u, π a (lifts a u) = oldEndpoint p.layout (t.part a) old u) →
      (∀ a, (charts a).radius ∈ Set.Icc (0 : ℝ) h) →
      (∀ a c, c ∈ t.part a → charged c = true) →
      (∀ a (c : ↥(t.part a)), dist (old (p.layout.src c.val)) (old (p.layout.dst c.val)) =
        2*(charts a).radius) →
      (∀ a u, dist (lifts a u) ((charts a).atTerminal ((b a).terminal u)) ≤ ν/4*(charts a).radius) →
      ∀ q : ProfileCounts e j, combinedQuotientLength e j p t b old charged π charts q ≤
        chargedLength p.layout old charged - (ν/2) * ∑ a, selectedLength p.layout old (t.part a) := by
  obtain ⟨ν,hν,budget⟩ := e.profile_uniform_saving hD hm
  obtain ⟨h,hh,placeBound⟩ := place_profile_saving (I := I) hν
  refine ⟨ν,hν,h,hh,?_⟩
  intro Q _ P bits p A _ t j b old charged π charts lifts hπ hlift hr hc hlen hnear q
  let nets := seedNetwork e j t b q
  let up := fun a v => (charts a).atSite ((nets a).position v)
  let down := fun a => π a ∘ up a
  have hlocal (a : A) :
      placedCost (nets a) (down a) + hookCost (nets a) (down a) (oldEndpoint p.layout (t.part a) old) ≤
        (1-ν/2) * selectedLength p.layout old (t.part a) := by
    refine (add_le_add (placedCost_project _ _ (π a) (hπ a))
      (hookCost_project _ _ (π a) (hπ a) _ _ (hlift a))).trans ?_
    have hcost : (nets a).cost ≤ (1-ν) * ∑ u : p.layout.CutPorts (t.part a),
        (p.layout.cutWidths (t.part a) u : ℝ) := by
      rw [(b a).hookWidth, Nat.cast_mul]
      change (e.profile (j a) (q a).val).cost ≤ _
      convert budget (j a) (q a).val (profileCounts_total e j q a) using 1
      ring
    have hnear' (u : p.layout.CutPorts (t.part a)) : dist (lifts a u)
        (shiftTo (charts a).center (productLine ((charts a).axes ((nets a).position ((nets a).attach u)))
          (charts a).radius)) ≤ ν/4*(charts a).radius := by
      have hpos : (nets a).position ((nets a).attach u) = antipodalPosition ((b a).terminal u) :=
        e.profile_placedAt (j a) (q a).val ((b a).terminal u)
      rw [hpos]
      exact hnear a u
    have hx := placeBound (charts a).radius (hr a) (nets a) (charts a).axes (charts a).center
      (lifts a) hcost hnear'
    let V := ∑ u : p.layout.CutPorts (t.part a), (p.layout.cutWidths (t.part a) u : ℝ)
    have hraw : placedCost (nets a) (up a) + hookCost (nets a) (up a) (lifts a) ≤
        (1-ν/2) * (charts a).radius * V := hx
    rw [(b a).selectedLength_eq old (charts a).radius (hlen a)]
    exact hraw.trans_eq (mul_assoc _ _ _)
  change chargedLength ((p.layout.cut t.selected).sew (t.parallel nets))
    (Sum.elim old (t.parallelSites nets down)) (profileCharges p.layout t.selected _ charged) ≤ _
  apply (t.chargedLength_parallel old nets down charged hc).le.trans
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun a _ => hlocal a
  rw [← Finset.mul_sum] at hsum
  linarith only [hsum]

end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedNames

/-! # Stable public cable numbers under adaptive replacement

The order used by the formal interval allocator is the one induced by `Fintype.equivFin`.
After each dynamic epoch we may choose any injective public row numbers, padding unoccupied rows
by zero-width loops. The construction below presents the same tensor with the requested *actual*
allocator order. No runtime lookup of a permutation depending on the chosen profile is required.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Names

open Crossing Shortening.SeedIntervals Epoch
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (rows : N.Edge ↪ Fin M) (dummy : Fin M → N.Site)

private noncomputable def namePerm (M : ℕ) : Fin M ≃ Fin M :=
  (Fintype.equivFin (Fin M)).trans (finCongr (Fintype.card_fin M))

/-- Translate a public row number to the edge of the padded layout carrying that name. -/
noncomputable def rowSlot {M : ℕ} (r : Fin M) : Fin M := (namePerm M).symm r

/-- Physical edge in the padded layout whose allocator name is the assigned public row. -/
noncomputable def slot (e : N.Edge) : Fin M := rowSlot (rows e)

/-- Reindexing by a bijective row map uses every actual slot exactly once. -/
noncomputable def slotEquiv (number : N.Edge ≃ Fin M) : N.Edge ≃ Fin M :=
  number.trans (namePerm M).symm

/-- The bijective presentation uses the same slot convention as the padded presentation. -/
theorem slotEquiv_apply (number : N.Edge ≃ Fin M) (e : N.Edge) :
    slotEquiv N number e = slot N number.toEmbedding e := rfl

private noncomputable def decode (i : Fin M) : Option N.Edge :=
  if h : ∃ e, slot N rows e = i then some h.choose else none

private theorem decode_slot (e : N.Edge) : decode N rows (slot N rows e) = some e := by
  unfold decode
  rw [dite_eq_left ⟨e,rfl⟩]
  congr 1
  exact rows.injective ((namePerm M).symm.injective (Exists.choose_spec (show ∃ i, slot N rows i = slot N rows e from ⟨e,rfl⟩)))

private theorem slot_decode {i : Fin M} {e : N.Edge} (h : decode N rows i = some e) :
    slot N rows e = i := by
  unfold decode at h
  split at h
  · rename_i he
    have hx := Option.some.inj h
    exact hx ▸ he.choose_spec
  · contradiction

/-- A public array with one row per candidate cable. Unoccupied rows are harmless loops of
width zero, placed at the caller's own reserved site for that row. -/
noncomputable abbrev layout : Network D P bits where
  Site := N.Site
  Edge := Fin M
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src i := ((decode N rows i).map N.src).getD (dummy i)
  dst i := ((decode N rows i).map N.dst).getD (dummy i)
  width i := ((decode N rows i).map N.width).getD 0
  attach := N.attach
  position := N.position
  in_ball := N.in_ball

/-- The interval allocator reads exactly the assigned public name. -/
theorem cableName_slot (e : N.Edge) : cableName (layout N rows dummy) (slot N rows e) = (rows e).val :=
  congrArg Fin.val ((namePerm M).apply_symm_apply _)

/-- The allocator name also agrees with the requested row at unoccupied positions. -/
theorem cableName_rowSlot (r : Fin M) : cableName (layout N rows dummy) (rowSlot r) = r.val :=
  congrArg Fin.val ((namePerm M).apply_symm_apply r)

/-- An occupied public row retains the original cable width. -/
theorem width_slot (e : N.Edge) :
    (layout N rows dummy).width (slot N rows e) = N.width e := by simp [decode_slot]

/-- An occupied public row retains the original source site. -/
theorem src_slot (e : N.Edge) :
    (layout N rows dummy).src (slot N rows e) = N.src e := by simp [layout,decode_slot]

/-- An occupied public row retains the original destination site. -/
theorem dst_slot (e : N.Edge) :
    (layout N rows dummy).dst (slot N rows e) = N.dst e := by simp [layout,decode_slot]

/-- An unused public row has both endpoints at its reserved site and has width zero. -/
theorem unused_row (r : Fin M) (hr : r ∉ Set.range rows) :
    let i := rowSlot r
    (layout N rows dummy).src i = dummy i ∧ (layout N rows dummy).dst i = dummy i ∧
      (layout N rows dummy).width i = 0 := by
  have hn : ¬ ∃ e, slot N rows e = rowSlot r :=
    fun ⟨e,he⟩ => hr ⟨e, (namePerm M).symm.injective he⟩
  simp [layout,decode,hn]

/-- The original local tensors read only occupied row slots, at their own endpoints. -/
noncomputable def tables {R : Type*} (T : N.Tables R) : (layout N rows dummy).Tables R :=
  fun v a x => T v (fun e j => a ⟨slot N rows e.val, e.property.imp
    (fun h => (src_slot N rows dummy e.val).trans h) (fun h => (dst_slot N rows dummy e.val).trans h)⟩
    (Fin.cast (width_slot N rows dummy e.val).symm j)) x

private theorem same_bit {E : Type*} (width : E → ℕ) (a : ∀ e, Fin (width e) → Bool)
    {e e' : E} (he : e = e') (i : Fin (width e)) (j : Fin (width e')) (hi : i.val = j.val) :
    a e i = a e' j := by subst e'; exact congrArg (a e) (Fin.ext hi)

/-- Assigning all words on the public grid is equivalent to assigning the real wires. -/
noncomputable def assignmentEquiv : (layout N rows dummy).Assignment ≃ N.Assignment where
  toFun a e j := a (slot N rows e) (Fin.cast (width_slot N rows dummy e).symm j)
  invFun a i j := if h : ∃ e, slot N rows e = i then
      a h.choose ⟨j.val, by
        exact j.isLt.trans_eq ((congrArg (layout N rows dummy).width h.choose_spec).symm.trans (width_slot N rows dummy h.choose))⟩
    else false
  left_inv a := by
    funext i j
    by_cases h : ∃ e, slot N rows e = i
    · dsimp only
      rw [dite_eq_left h]
      exact same_bit (layout N rows dummy).width a h.choose_spec _ _ rfl
    · have hd : decode N rows i = none := by simp [decode,h]
      have : (layout N rows dummy).width i = 0 := by simp [hd]
      exact False.elim (Nat.not_lt_zero j.val (this ▸ j.isLt))
  right_inv a := by
    funext e j
    have h : ∃ i, slot N rows i = slot N rows e := ⟨e,rfl⟩
    dsimp only
    rw [dite_eq_left h]
    have hc : h.choose = e := rows.injective ((namePerm M).symm.injective h.choose_spec)
    exact same_bit N.width a hc _ _ rfl

set_option maxHeartbeats 1000000 in
/-- Re-presenting a pack in stable row order leaves its full tensor unchanged. -/
theorem value_layout {R : Type*} [CommSemiring R] (T : N.Tables R) (x : Ports bits) :
    (layout N rows dummy).value (tables N rows dummy T) x = N.value T x := by
  let _ : DecidableEq (layout N rows dummy).Edge := Classical.decEq _
  unfold Network.value
  refine @Fintype.sum_equiv (layout N rows dummy).Assignment N.Assignment R _ _ _
    (assignmentEquiv N rows dummy) (fun a => ∏ v, (layout N rows dummy).read (tables N rows dummy T) a x v)
    (fun a => ∏ v, N.read T a x v) ?_
  exact fun _ => rfl

/-- The lengths and concentration estimates can ignore unused rows; they have zero width. -/
theorem sum_rows {R : Type*} [AddCommMonoid R] (f : N.Edge → R) :
    (∑ i : Fin M, ((decode N rows i).map f).getD 0) = ∑ e, f e := by
  classical
  have per (i : Fin M) :
      ((decode N rows i).map f).getD 0 = ∑ e : N.Edge, if slot N rows e = i then f e else 0 := by
    cases h : decode N rows i with
    | none =>
      have hn : ∀ e, slot N rows e ≠ i := by intro e he; subst i; rw [decode_slot] at h; contradiction
      simp [hn]
    | some e =>
      have hs := slot_decode N rows h
      subst i
      have hinj : Function.Injective (slot N rows) := (namePerm M).symm.injective.comp rows.injective
      simp [hinj.eq_iff]
  simp_rw [per]
  rw [Finset.sum_comm]
  simp

/-- The charged bit length is identical on the padded public presentation. -/
theorem chargedLength_layout {H : Type*} [PseudoMetricSpace H] (place : N.Site → H)
    (charged : N.Edge → Bool) :
    chargedLength (layout N rows dummy) place (fun i => ((decode N rows i).map charged).getD false) =
      chargedLength N place charged := by
  let f := fun e : N.Edge => if charged e then (N.width e : ℝ) * dist (place (N.src e)) (place (N.dst e)) else 0
  apply Eq.trans _ (sum_rows N rows f)
  apply Finset.sum_congr rfl
  intro i _
  cases h : decode N rows i <;> simp [h,f]

end Packing.Names

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochFrameTransport

/-!
# Transport of both endpoints by an actual arithmetic frame motion

The Cayley coordinate turns the rotation subgroup fixing `I` into ordinary
multiplication by the square of its circle parameter. In the spatial
hyperboloid chart this rotates the entire unit-speed geodesic, including
both endpoints. Thus finite frame mixing applies to the directions of
the actual oriented segments in the product host.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Cover.Frame UpperHalfPlane
open scoped ComplexConjugate

private noncomputable def diskCoord (z : UpperHalfPlane) : ℂ :=
  ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)

private theorem disk_den_ne (z : UpperHalfPlane) : (z : ℂ) + Complex.I ≠ 0 := by
  intro hz
  have h := congrArg Complex.im hz
  simp at h
  linarith only [h,z.im_pos]

private theorem disk_injective : Function.Injective diskCoord := by
  intro x y he
  unfold diskCoord at he
  have h := (div_eq_div_iff (disk_den_ne x) (disk_den_ne y)).mp he
  apply UpperHalfPlane.ext
  have h' : ((x : ℂ) - y) * (2 * Complex.I) = 0 := by linear_combination h
  exact sub_eq_zero.mp (mul_eq_zero.mp h' |>.resolve_right (mul_ne_zero (by norm_num) Complex.I_ne_zero))

private theorem disk_tangentChart (v : ℂ) :
    diskCoord (tangentChart v) = -Complex.I * v / ((timeCoord v : ℂ) + 1) := by
  let t := timeCoord v
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht1 : (t : ℂ)+1 ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp at h
    linarith
  have htsq : t^2 = 1+v.re^2+v.im^2 := Real.sq_sqrt (by positivity)
  have hd : t-v.im ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at htsq
    nlinarith only [htsq,sq_nonneg v.re]
  unfold diskCoord
  apply (div_eq_div_iff (disk_den_ne _) ht1).mpr
  change ((⟨v.re/(t-v.im),1/(t-v.im)⟩ : ℂ) - Complex.I) * (t+1) =
    -Complex.I * v * ((⟨v.re/(t-v.im),1/(t-v.im)⟩ : ℂ)+Complex.I)
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> field_simp <;>
    nlinarith only [htsq]

private theorem disk_spin (w : Circle) (z : UpperHalfPlane) :
    diskCoord (spin w • z) = (w : ℂ)^2 * diskCoord z := by
  let a : ℂ := ((w : ℂ).re : ℝ)
  let b : ℂ := ((w : ℂ).im : ℝ)
  let n := a*(z : ℂ)+b
  let d := -b*(z : ℂ)+a
  have hden : d ≠ 0 := by
    have h := denom_ne_zero (spin w) z
    change ((-(w : ℂ).im : ℝ) : ℂ) * (z : ℂ) + ((w : ℂ).re : ℂ) ≠ 0 at h
    simpa only [Complex.ofReal_neg] using h
  have hsm : ((spin w • z : UpperHalfPlane) : ℂ) = n/d := by
    rw [coe_specialLinearGroup_apply]
    change (((w : ℂ).re : ℂ) * (z : ℂ) + ((w : ℂ).im : ℂ)) /
      (((-(w : ℂ).im : ℝ) : ℂ) * (z : ℂ) + ((w : ℂ).re : ℂ)) = _
    rw [Complex.ofReal_neg]
  have hplus : n+Complex.I*d = conj (w : ℂ) * ((z:ℂ)+Complex.I) := by
    have hw : conj (w : ℂ) = a-Complex.I*b := by apply Complex.ext <;> simp [a,b,Complex.mul_re,Complex.mul_im]
    rw [hw]
    dsimp [n,d]
    linear_combination b * Complex.I_mul_I
  have hminus : n-Complex.I*d = (w:ℂ)*((z:ℂ)-Complex.I) := by
    have hw : (w : ℂ) = a+Complex.I*b := by apply Complex.ext <;> simp [a,b,Complex.mul_re,Complex.mul_im]
    rw [hw]
    dsimp [n,d]
    linear_combination b * Complex.I_mul_I
  have hunit : (w:ℂ) * conj (w:ℂ) = 1 := by rw [Complex.mul_conj, Circle.normSq_coe]; norm_num
  unfold diskCoord
  rw [hsm, div_sub' hden, mul_comm d Complex.I, div_add' n Complex.I d hden, div_div_div_cancel_right₀ hden, hplus,hminus]
  have hn : conj (w:ℂ) ≠ 0 := by intro he; simp [he] at hunit
  rw [mul_div_mul_comm]
  congr 1
  apply (div_eq_iff hn).mpr
  linear_combination -(w:ℂ) * hunit

private theorem timeCoord_eq_norm (v : ℂ) : timeCoord v = Real.sqrt (1+‖v‖^2) := by
  simp only [timeCoord,Complex.sq_norm,Complex.normSq_apply]
  congr 1
  ring

/-- The spin coordinate acts by its square on the whole unit-speed geodesic. -/
theorem spin_tangentLine (w : Circle) (u : ℂ) (t : ℝ) :
    spin w • tangentLine u t = tangentLine ((w:ℂ)^2 * u) t := by
  apply disk_injective
  rw [disk_spin, tangentLine, tangentLine,disk_tangentChart,disk_tangentChart]
  have hv : Real.sinh t • ((w:ℂ)^2 * u) = (w:ℂ)^2 * (Real.sinh t • u) := by
    rw [Complex.real_smul,Complex.real_smul]; ring
  rw [hv,timeCoord_eq_norm,timeCoord_eq_norm,norm_mul,norm_pow,Circle.norm_coe,one_pow,one_mul]
  ring

/-- The standard frame section gives exactly the affine center shift of the
hyperboloid chart. -/
theorem section_smul_eq_shiftFactor (c z : UpperHalfPlane) : c.toSL2R • z = shiftFactor c z := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  have hn : (Real.sqrt c.im : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr c.im_pos).ne'
  rw [shiftFactor, coe_vadd, coe_pos_real_smul, Complex.real_smul]
  change (((Real.sqrt c.im : ℝ) : ℂ)*(z : ℂ) + ((c.re / Real.sqrt c.im : ℝ) : ℂ)) /
    (((0:ℝ) : ℂ)*(z : ℂ) + ((1 / Real.sqrt c.im : ℝ) : ℂ)) = _
  rw [Complex.ofReal_zero,zero_mul,zero_add,Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_one]
  field_simp
  have hsq : (Real.sqrt c.im : ℂ)^2 = (c.im : ℂ) := by exact_mod_cast Real.sq_sqrt c.im_pos.le
  linear_combination (z : ℂ) * hsq

/-- Applying a whole-network motion to a framed geodesic translates its
center and rotates its tangent direction by the same physical fiber action
that appears in the Haar angle law. -/
theorem frame_smul_tangentLine (g : SL) (u : ℂ) (t : ℝ) :
    g • tangentLine u t = shiftFactor (g • I) (tangentLine (((spinCoordinate g : Circle) : ℂ)^2*u) t) := by
  calc
    _ = ((g • I).toSL2R * spin (spinCoordinate g)) • tangentLine u t := by rw [section_mul_spinCoordinate]
    _ = _ := by rw [mul_smul, spin_tangentLine, section_smul_eq_shiftFactor]

end Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverHeckeCoverArea

/-!
# Exact covering degree by normalized Haar area

Counting the tiles in a fundamental domain gives the relative index.
Translating such a domain gives a domain for the conjugated subgroup,
with exactly the same Haar volume. The central quotient preserves the
index because every positive-level lattice injects into the projective group.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open Hecke MeasureTheory Set Finset
open scoped ENNReal Pointwise

private theorem index_eq_card_cosets {G : Type*} [Group G] (S : Subgroup G)
    [Fintype (Cosets S)] : S.index = Fintype.card (Cosets S) :=
  (Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel S).symm).trans
    Nat.card_eq_fintype_card

private theorem area_expanded {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (Γ : Subgroup G) (S : Subgroup Γ) [Fintype (Cosets S)] (μ : Measure G)
    [μ.IsMulLeftInvariant] {D : Set G} (hD : MeasurableSet D) (hd : ExactTile Γ D) (hμ : μ D = 1) :
    μ (expandedTile Γ S D) = S.index := by
  rw [expandedTile, measure_iUnion (disjoint_expandedTile Γ S hd)
    (fun i : Cosets S => hD.const_smul (i.out : G)), tsum_fintype]
  simp [measure_smul, hμ, index_eq_card_cosets]

private theorem equal_index_by_area {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (Γ : Subgroup G) [Countable Γ] (S T : Subgroup Γ) [Fintype (Cosets S)] [Fintype (Cosets T)]
    (z : G) (e : S ≃* T) (he : ∀ b : S, (((e b : T) : Γ) : G) = z * ((b : Γ) : G) * z⁻¹)
    (μ : Measure G) [μ.IsMulLeftInvariant] {D : Set G} (hD : MeasurableSet D)
    (hd : ExactTile Γ D) (hμ : μ D = 1) : S.index = T.index := by
  let E := expandedTile Γ S D
  have hzt : IsFundamentalDomain T (z • E) μ := by
    apply IsFundamentalDomain.mk' ((measurableSet_expandedTile Γ S hD).const_smul z).nullMeasurableSet
    intro x
    obtain ⟨b,hb,hu⟩ := exact_expandedTile Γ S hd (z⁻¹*x)
    have heq (a : S) : e a • x ∈ z • E ↔ ((a : Γ) : G) * (z⁻¹*x) ∈ E := by
      rw [Set.mem_smul_set_iff_inv_smul_mem]
      change z⁻¹ * ((((e a : T) : Γ) : G)*x) ∈ E ↔ _
      rw [he]; simp [mul_assoc]
    refine ⟨e b,(heq b).mpr hb,?_⟩
    intro t ht
    obtain ⟨t,rfl⟩ := e.surjective t
    exact congrArg e (hu t ((heq t).mp ht))
  have h := hzt.measure_eq (fundamental_expandedTile Γ T hD hd μ)
  rw [measure_smul,area_expanded Γ S μ hD hd hμ,area_expanded Γ T μ hD hd hμ] at h
  exact_mod_cast h

/-- The degree of the moved lattice is the exact tile-count ratio, hence equals
`(7³)^(2a)` at every stable depth. -/
theorem movedLattice_index_eq {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    (movedLattice g (d+2+2*a)).relIndex (lattice (d+2)) = (7^3)^(2*a) := by
  let l := d+2
  let Γ := lattice l
  let A := lattice (l+2*a)
  let B := movedLattice g (l+2*a)
  have ha : A ≤ Γ := by
    rintro _ ⟨v,rfl⟩
    have hn : gamma (l+2*a) ≤ gamma l := by
      have h (k : ℕ) : gamma (l+k) ≤ gamma l := by
        induction k with
        | zero => exact le_rfl
        | succ k ih => exact (gamma_next _).trans ih
      exact h _
    exact ⟨⟨v.val, hn v.property⟩, rfl⟩
  have hb : B ≤ Γ := (movedLattice_bounds hg l).2
  let S := A.subgroupOf Γ
  let T := B.subgroupOf Γ
  have hfin (L : Subgroup Γ) (hL : L.index ≠ 0) : Fintype (Cosets L) := by
    have : Finite (Γ ⧸ L) := Nat.finite_of_card_ne_zero hL
    exact Fintype.ofFinite (Γ ⧸ L) |>.ofEquiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel L).symm
  let : Fintype (Cosets S) := hfin S (by change A.relIndex Γ ≠ 0; rw [lattice_index]; positivity)
  let : Fintype (Cosets T) := hfin T (movedLattice_index_bounds hg d).1.ne'
  let e : S ≃* T := ((Subgroup.subgroupOfEquivOfLe ha).trans ((MulAut.conj g).subgroupMap A)).trans
    (Subgroup.subgroupOfEquivOfLe hb).symm
  obtain ⟨μ,D,hμ,hD,hd,hm,_⟩ := exists_normalized_frameHaar l
  have he := equal_index_by_area Γ S T g e (fun _ => rfl) μ hD hd hm
  exact he.symm.trans (lattice_index d (2*a))

/-- Passing to the projective frame group keeps the exact degree of the covering. -/
theorem projective_index_eq {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    ((movedLattice g (d+2+2*a)).map project).relIndex ((lattice (d+2)).map project) =
      (7^3)^(2*a) := by
  let B := lattice (d+2)
  let A := movedLattice g (d+2+2*a)
  have hAB : A ≤ B := (movedLattice_bounds hg (d+2)).2
  have he : (A.map project).subgroupOf (B.map project) =
      (A.subgroupOf B).map (project.subgroupMap B) := by
    ext x
    constructor
    · rintro ⟨y,hy,h⟩
      exact ⟨⟨y,hAB hy⟩,hy,Subtype.ext h⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.val,hy,rfl⟩
  have hi : Function.Injective (project.subgroupMap B) := by
    rintro ⟨_,u,rfl⟩ ⟨_,v,rfl⟩ e
    apply Subtype.ext
    exact congrArg (gammaSL (d+2)) ((gammaPSL_injective (d+1)) (congrArg Subtype.val e))
  change ((A.map project).subgroupOf (B.map project)).index = _
  rw [he]
  exact (Subgroup.index_map_of_bijective ⟨hi,project.subgroupMap_surjective B⟩ _).trans
    (movedLattice_index_eq hg d)

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverFiniteMotions

/-!
# Finite motions of the arithmetic frame host

The compact quaternion frame quotient carries full-support normalized Haar
probability. For any finite set of continuity bins, one finite rational
distribution of integral-denominator motions approximates all their masses,
uniformly in the input frame. Each sample sends a deeper cover to the stated
shallower cover. Projecting the determinant-one frames to projective frames
identifies the two central-sign representatives of a tangent frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Set Finset Filter BorderVNP.Hecke
open scoped Topology BoundedContinuousFunction

/-- A common, finite rational motion distribution on the actual quaternion frame host. -/
theorem exists_finite_frame_motions :
    ∃ (μ : Measure SL) (D : Set SL), μ.IsHaarMeasure ∧ MeasurableSet D ∧
      ExactTile (lattice 1) D ∧ μ D = 1 ∧
      ∀ {J : Type} [Finite J] (B : J → Set (Cosets (lattice 1))),
        (∀ j, MeasurableSet (B j)) → (∀ j, tileHaar (lattice 1) μ D (frontier (B j)) = 0) →
        ∀ ε > (0 : ℝ), ∃ (a m : ℕ) (w : Fin m → ℚ) (u : Fin m → SL),
          (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, Clears (u i) a) ∧
          ∀ j x, |(∑ i, (w i : ℝ) * (B j).indicator (fun _ => (1:ℝ)) (coset _ (u i*x))) -
            (tileHaar (lattice 1) μ D).real (B j)| < ε := by
  classical
  obtain ⟨μ,D,hm,hD,hd,h1,hprob,hpos⟩ := exists_normalized_frameHaar 1
  refine ⟨μ,D,hm,hD,hd,h1,?_⟩
  intro J _ B hmeas hnull ε hε
  let I := Cosets (intersection (lattice 1) elliptic)
  have : Nonempty I := ⟨coset _ 1⟩
  have : Finite I := finite_elliptic_indices.1
  have : Finite (Cosets (intersection (lattice 1) elliptic⁻¹)) := finite_elliptic_indices.2
  let : Fintype I := Fintype.ofFinite _
  let : Fintype (Cosets (intersection (lattice 1) elliptic⁻¹)) := Fintype.ofFinite _
  let ν := tileHaar (lattice 1) μ D
  have : IsProbabilityMeasure ν := hprob
  have : ν.IsOpenPosMeasure := hpos
  have hstat (f : Cosets (lattice 1) →ᵇ ℝ) : (∫ y, operator (lattice 1) elliptic f y ∂ν) = ∫ y, f y ∂ν :=
    integral_average (lattice 1) μ elliptic hD hd h1 _ f.continuous.measurable
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hden : Dense (Subgroup.closure ((lattice 1 : Set SL) ∪ {elliptic}) : Set SL) := by
    simpa only [Set.union_singleton] using dense_generated
  obtain ⟨n,hn⟩ := (finite_frame_bins (lattice 1) elliptic ν hstat hden B hmeas hnull hε).exists
  let e := Fintype.equivFin (Samples I n)
  let w (i : Fin (Fintype.card (Samples I n))) := weight I n (e.symm i)
  let u (i : Fin (Fintype.card (Samples I n))) := motion (step (lattice 1) elliptic)
    (e.symm i).1.val (e.symm i).2
  refine ⟨n,_,w,u,fun i => weight_pos n _,?_,fun i => (clears_motion _ _).mono
    (Nat.le_of_lt_succ (e.symm i).1.isLt),?_⟩
  · exact (e.symm.sum_comp (weight I n)).trans (sum_weight n)
  · intro j x
    have he := e.symm.sum_comp (fun s : Samples I n => (weight I n s : ℝ) *
      (B j).indicator (fun _ => (1:ℝ)) (coset _ (motion (step (lattice 1) elliptic) s.1 s.2 * x)))
    change |(∑ i, (weight I n (e.symm i) : ℝ) * _) - _| < ε
    rw [he]
    exact hn j x

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenCanonicalChart

/-!
# Choosing canonical representatives for occupied crossing bins

The seed bin itself can be empty in the moved pack. If any selected bin
`A_j b` contains a unit segment, involutivity of its signed flip nevertheless
provides a unit representative of `b` in the same center window. The choice
therefore works at every matched slot. Unoccupied seeds can use a fixed
fallback point and unit direction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Epoch Crossing Set
open scoped Classical

variable {D : ℕ}

/-- A public seed's actual signed endpoint, with the negative port denoted by `true`. -/
noncomputable def endpoint (c : HyperbolicHost (Cube D)) (v : Direction D ℂ) (s : ℝ) (neg : Bool) :=
  shiftTo c (productLine (if neg then -v else v) s)

/-- Finite relative tests and canonical seed sites at one scale and speed class. -/
structure BinChart (D : ℕ) (window : Set (HyperbolicHost (Cube D))) (s η : ℝ) where
  /-- Number of relative bin names. -/
  bins : ℕ
  /-- Actual bin test, evaluated on a center and its whole product direction. -/
  code : HyperbolicHost (Cube D) × Direction D ℂ → Fin bins
  /-- Direction action on the finite names. -/
  perm : Fin D → Equiv.Perm (Fin bins)
  /-- This code transforms under the actual signed axis maps. -/
  equivariant : ∀ j c v, code (c,signedFlip j v) = perm j (code (c,v))
  /-- Chosen center for every seed. -/
  center : Fin bins → HyperbolicHost (Cube D)
  /-- Chosen unit direction giving all the perpendicular axes at once. -/
  vector : Fin bins → Direction D ℂ
  /-- Each chosen direction has unit norm. -/
  unit : ∀ b, ‖vector b‖ = 1
  /-- Each slot in a matched direction has the correct signed terminal tolerance. -/
  close : ∀ b j, ∀ c ∈ window, ∀ v : Direction D ℂ, ‖v‖ = 1 → code (c,v) = perm j b →
    ∀ sign, dist (endpoint c v s sign) (endpoint (center b) (signedFlip j (vector b)) s sign) ≤ η*s

/-- The physical Euclidean gadget is embedded along the perpendicular signed-flip axes. -/
noncomputable def BinChart.seed {window : Set (HyperbolicHost (Cube D))} {s η : ℝ}
    (C : BinChart D window s η) (b : Fin C.bins) : SeedChart (Cube D) D :=
  ⟨s,crossingAxes (C.vector b) (C.unit b),C.center b⟩

/-- The terminal positions of the actual gadget are the two signed geodesic endpoints. -/
theorem BinChart.terminal_eq {window : Set (HyperbolicHost (Cube D))} {s η : ℝ}
    (C : BinChart D window s η) (b : Fin C.bins) (j : Fin D) (neg : Bool) :
    (C.seed b).atTerminal (j,neg) = endpoint (C.center b) (signedFlip j (C.vector b)) s neg := by
  cases neg <;> simp [SeedChart.atTerminal,BinChart.seed,antipodalPosition,endpoint,crossingAxes_axis]

/-- Canonical representatives exist at every sufficiently short scale, with the
Haar-null frontier and invariant masses of the same tests used in the motion law. -/
theorem exists_binChart_subset {η : ℝ} (hη : 0 < η) :
    ∃ h > 0, ∀ s ∈ Ioc (0:ℝ) h, ∀ (position : MeasureTheory.Measure (HyperbolicHost (Cube D)))
      [MeasureTheory.SFinite position] (speed : Cube D → ℝ)
      (window : Set (HyperbolicHost (Cube D))), IsCompact window →
      ∀ (allowed : Set (HyperbolicHost (Cube D))), allowed ⊆ window →
      ∀ (c₀ : HyperbolicHost (Cube D)) (u₀ : Direction D ℂ), ‖u₀‖ = 1 →
      ∃ C : BinChart D allowed s η,
        (∀ b, C.center b ∈ allowed ∨ C.center b = c₀) ∧
        (∀ b, MeasurableSet (C.code ⁻¹' {b}) ∧
          configurationLaw position speed (frontier (C.code ⁻¹' {b})) = 0) ∧
        (∀ j b, configurationLaw position speed (C.code ⁻¹' {C.perm j b}) =
          configurationLaw position speed (C.code ⁻¹' {b})) := by
  obtain ⟨h,hh,hbins⟩ := canonical_crossing_bins (D := D) hη
  refine ⟨h,hh,?_⟩
  intro s hs pos inst speed window hwin allowed hal c₀ u₀ hu₀
  obtain ⟨n,code,A,ha,hnull,hinv,_,hnear⟩ := hbins s hs pos speed hwin
  let good (b : Fin n) (x : HyperbolicHost (Cube D) × Direction D ℂ) :=
    x.1 ∈ allowed ∧ ‖x.2‖ = 1 ∧ code x = b
  let rep (b : Fin n) := if H : ∃ x, good b x then H.choose else (c₀,u₀)
  have hrs (b : Fin n) (H : ∃ x, good b x) : good b (rep b) := by simpa only [rep,dite_eq_left H] using H.choose_spec
  have hu (b : Fin n) : ‖(rep b).2‖ = 1 := by
    by_cases H : ∃ x, good b x
    · exact (hrs b H).2.1
    · simpa only [rep,dite_eq_right H] using hu₀
  refine ⟨⟨n,code,A,ha,fun b => (rep b).1,fun b => (rep b).2,hu,?_⟩,?_,hnull,hinv⟩
  swap
  · intro b
    by_cases H : ∃ x, good b x
    · exact Or.inl (hrs b H).1
    · exact Or.inr (by simp only [rep,dite_eq_right H])
  intro b j c hc v hv hcode sign
  have hx : code (c,signedFlip j v) = b := by
    apply (A j).injective
    rw [← ha, signedFlip_involutive]
    exact hcode
  have hr := hrs b ⟨(c,signedFlip j v),hc,(signedFlip_orthonormal v hv).1 j,hx⟩
  have hsame : code (c,v) = code ((rep b).1,signedFlip j (rep b).2) := by rw [ha,hr.2.2,hcode]
  have hterminal := hnear c (hal hc) (rep b).1 (hal hr.1) v (signedFlip j (rep b).2) hv.le
    ((signedFlip_orthonormal _ (hu b)).1 j).le hsame (!sign)
  cases sign <;> exact hterminal

/-- Canonical charts for the full compact center window. -/
theorem exists_binChart {η : ℝ} (hη : 0 < η) :
    ∃ h > 0, ∀ s ∈ Ioc (0:ℝ) h, ∀ (position : MeasureTheory.Measure (HyperbolicHost (Cube D)))
      [MeasureTheory.SFinite position] (speed : Cube D → ℝ)
      (window : Set (HyperbolicHost (Cube D))), IsCompact window →
      ∀ (u₀ : Direction D ℂ), ‖u₀‖ = 1 →
      ∃ C : BinChart D window s η,
        (∀ b, MeasurableSet (C.code ⁻¹' {b}) ∧
          configurationLaw position speed (frontier (C.code ⁻¹' {b})) = 0) ∧
        (∀ j b, configurationLaw position speed (C.code ⁻¹' {C.perm j b}) =
          configurationLaw position speed (C.code ⁻¹' {b})) := by
  obtain ⟨h,hh,hbin⟩ := exists_binChart_subset (D := D) hη
  refine ⟨h,hh,?_⟩
  intro s hs pos inst speed window hwin u₀ hu₀
  obtain ⟨C,_,hreg,hinv⟩ := hbin s hs pos speed window hwin window Subset.rfl
    (WithLp.toLp 2 (fun _ => UpperHalfPlane.I)) u₀ hu₀
  exact ⟨C,hreg,hinv⟩

end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenSeedDescriptor

/-!
# Interval descriptor arithmetic for shortening

A cable record has a public name, bin, bin offset and width. A pool interval
has two cut positions in the same bin. These six words determine the retained
width and the ordinal read at either terminal using only word arithmetic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing Packing
open scoped Classical BigOperators

/-- Six public integer fields locating a cable interval inside one direction pool. -/
structure CutDescriptor where
  /-- The old cable name. -/
  cableId : ℕ
  /-- The bin number in the public ordering. -/
  binId : ℕ
  /-- Sum of earlier cable widths in this bin. -/
  start : ℕ
  /-- Original cable width. -/
  width : ℕ
  /-- Left cut position in the bin. -/
  lo : ℕ
  /-- Right cut position in the bin. -/
  hi : ℕ

namespace CutDescriptor

/-- First retained position in the original cable. -/
def localStart (d : CutDescriptor) := cutOffset d.start d.width d.lo

/-- Number of retained bits. -/
def span (d : CutDescriptor) := overlapWidth d.start d.width d.lo d.hi

/-- First retained position in the pool interval. -/
def ordinal (d : CutDescriptor) := d.start + d.localStart - d.lo

/-- Read one bit of the original word by adding its relative offset. -/
def oldBit (d : CutDescriptor) (i : ℕ) := d.localStart + i

/-- Read the corresponding bit in the concatenation at either terminal. -/
def terminalBit (d : CutDescriptor) (i : ℕ) := d.ordinal + i

/-- Seven-word public record; the final word caches the terminal offset for direct lookup. -/
def record (d : CutDescriptor) : Fin 7 → ℕ :=
  ![d.cableId, d.binId, d.start, d.width, d.lo, d.hi, d.ordinal]

/-- Endpoint formula for an intersection of two half-open integer intervals. -/
theorem span_eq_intersection (d : CutDescriptor) : d.span =
    min (d.start + d.width) d.hi - max d.start d.lo := by
  unfold span overlapWidth cutOffset
  omega

/-- The two arithmetic lookups name the same global ordinal on every retained bit. -/
theorem sameOrdinal (d : CutDescriptor) {i : ℕ} (h : i < d.span) :
    d.lo + d.terminalBit i = d.start + d.oldBit i := by
  simp only [terminalBit, ordinal, oldBit, localStart, span, overlapWidth, cutOffset] at *
  omega

end CutDescriptor

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ)

/-- Endpoints of a prefix, a pool residue, or the final tail in the sorted bin. -/
def bandCuts (count pool : ℕ) (take : Fin D → ℕ) : Band D → ℕ × ℕ
  | none => (D * pool, count)
  | some (d,true) => (d.val * pool, d.val * pool + take d)
  | some (d,false) => (d.val * pool + take d, (d.val + 1) * pool)

/-- The public arithmetic record for one labelled cable of the actual split network. -/
noncomputable def descriptor {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D) :
    CutDescriptor :=
  let n := count N bin c
  let cuts := bandCuts n (n / D) (take N bin perm m c) b
  ⟨cableName N e.val, binName c, cableOffset N bin c e.val, N.width e.val, cuts.1, cuts.2⟩

private theorem global_mem {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D)
    (k : Fin (N.width e.val)) :
    label N bin perm m e.val k = b ↔
      (descriptor N bin perm m binName e b).lo ≤ cableOffset N bin c e.val + k.val ∧
        cableOffset N bin c e.val + k.val < (descriptor N bin perm m binName e b).hi := by
  rw [label_at]
  have hr := rank_eq_offset N bin c e k
  cases b with
  | none =>
    rw [poolLabel_tail (take_le N bin perm m c), hr]
    exact (and_iff_left (hr ▸ (rank N bin c ⟨e,k⟩).isLt)).symm
  | some z =>
    rcases z with ⟨d,b⟩
    cases b
    · rw [poolLabel_residual (take_le N bin perm m c), hr]
      rfl
    · rw [poolLabel_prefix (take_le N bin perm m c), hr]
      rfl

/-- Membership in the allocated physical band is exactly the interval test on word offsets. -/
theorem label_iff_descriptor {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D)
    (k : Fin (N.width e.val)) : label N bin perm m e.val k = b ↔
      let d := descriptor N bin perm m binName e b
      d.localStart ≤ k.val ∧ k.val < cutOffset d.start d.width d.hi := by
  exact (global_mem N bin perm m binName e b k).trans (in_overlap_iff _ _ _ _ k.val k.isLt).symm

private noncomputable def offsetOrder {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D) :
    Fin (descriptor N bin perm m binName e b).span ≃o N.BandBits (label N bin perm m) e.val b := by
  let d := descriptor N bin perm m binName e b
  let last := cutOffset d.start d.width d.hi
  have hend : last ≤ N.width e.val := min_le_left _ _
  have hspan : d.span = last - d.localStart := rfl
  refine {
    toFun := fun i => ⟨⟨d.oldBit i.val, ?_⟩, ?_⟩
    invFun := fun k => ⟨k.val.val - d.localStart, ?_⟩
    left_inv := ?_
    right_inv := ?_
    map_rel_iff' := ?_ }
  · change d.localStart + i.val < _
    have hi := i.isLt
    change i.val < d.span at hi
    omega
  · apply (label_iff_descriptor N bin perm m binName e b _).mpr
    change d.localStart ≤ d.localStart + i.val ∧ d.localStart + i.val < last
    have hi := i.isLt
    change i.val < d.span at hi
    omega
  · have hk := (label_iff_descriptor N bin perm m binName e b k.val).mp k.property
    change d.localStart ≤ k.val.val ∧ k.val.val < last at hk
    change k.val.val - d.localStart < d.span
    omega
  · intro i; apply Fin.ext; exact Nat.add_sub_cancel_left _ _
  · intro k
    apply Subtype.ext
    apply Fin.ext
    exact Nat.add_sub_of_le ((label_iff_descriptor N bin perm m binName e b k.val).mp k.property).1
  · intro i j
    change d.localStart + i.val ≤ d.localStart + j.val ↔ i.val ≤ j.val
    omega

/-- The stored intersection width is the actual width of the named new cable. -/
theorem descriptor_width {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D) :
    (layout N bin perm m).width (e.val,b) = (descriptor N bin perm m binName e b).span := by
  let E := (N.bandOrder (label N bin perm m) e.val b).toEquiv.trans
    (offsetOrder N bin perm m binName e b).symm.toEquiv
  simpa only [Fintype.card_fin] using Fintype.card_congr E

/-- The allocator's increasing lookup on the old cable is exactly addition of one word offset. -/
theorem bandOrder_eq_oldBit {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D)
    (k : Fin ((layout N bin perm m).width (e.val,b))) :
    ((N.bandOrder (label N bin perm m) e.val b k).val).val =
      (descriptor N bin perm m binName e b).oldBit k.val := by
  let alt := (Fin.castOrderIso (descriptor_width N bin perm m binName e b)).trans
    (offsetOrder N bin perm m binName e b)
  exact congrArg (fun f : Fin ((layout N bin perm m).width (e.val,b)) ≃o
      N.BandBits (label N bin perm m) e.val b => (f k).val.val)
    (Subsingleton.elim (N.bandOrder (label N bin perm m) e.val b) alt)

/-- At both ends of the actual seed bundle the matching ordinal is the cached base plus the
piece-relative index. Orientation only selects the terminal. -/
theorem bundle_order_eq_terminalBit (positive : N.Edge → Bool) (a : A) (d : Fin D)
    (e : {e : N.Edge // bin e = some (perm d a)})
    (k : Fin ((layout N bin perm m).width (e.val,some (d,true)))) :
    ((bundle N bin perm m positive a).order d ⟨prefixEdge N bin perm m a d e,k⟩).val =
      (descriptor N bin perm m binName e (some (d,true))).terminalBit k.val := by
  let desc := descriptor N bin perm m binName e (some (d,true))
  have hk : k.val < desc.span := k.isLt.trans_eq (descriptor_width N bin perm m binName e _)
  rw [bundle_order_rank, rank_eq_offset, bandOrder_eq_oldBit N bin perm m binName]
  change desc.start + desc.oldBit k.val - desc.lo = desc.terminalBit k.val
  have h := desc.sameOrdinal hk
  omega

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedLookup

/-! # Deterministic batched reads from a shared table

Each table address has one source row. The zero-weight request rows follow it
after sorting, so a source payload is propagated to every matching request.
The final sort restores every request to its original ordinal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- Hardwired big-endian encoding of a legal address. -/
noncomputable def fixed {σ : Type*} {k : ℕ} (a : Fin (2^k)) : Fin k → Expr σ :=
  fun j => .const ((numberWords k).symm a j)

@[simp] theorem fixed_value {σ : Type*} {k : ℕ} (x : σ → Bool) (a : Fin (2^k)) :
    wordValue x (fixed a) = a.val := value_encode a

end PackedHistogram

namespace PackedLookup

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork

variable {U Q P σ : Type*} [Fintype U] [Fintype Q] [Fintype P] [Fintype σ] {b k w : ℕ}

/-- Hardwire each table row's unique address and read an arbitrary sparse batch of query words. -/
noncomputable def lookup (e : Fin (2^b) ≃ Rows U Q P) (index : U ↪ Fin (2^k))
    (table : U → Fin w → Expr σ) (requests : Q → Fin k → Expr σ) : Frame σ (Q × Fin w) :=
  queries e (fun u => fixed (index u)) table requests

omit [Fintype Q] [Fintype P] [Fintype σ] in
private theorem singleton_sum (index : U ↪ Fin (2^k)) (table : U → Fin w → Expr σ)
    (x : σ → Bool) (u : U) :
    (∑ l, if (index l).val = (index u).val then wordValue x (table l) else 0) = wordValue x (table u) := by
  classical
  simp [Fin.val_inj, index.injective.eq_iff]

/-- A valid read returns the addressed table word exactly, independently of all other reads. -/
theorem lookup_value (e : Fin (2^b) ≃ Rows U Q P) (index : U ↪ Fin (2^k))
    (table : U → Fin w → Expr σ) (requests : Q → Fin k → Expr σ) (x : σ → Bool)
    (q : Q) (u : U) (address : wordValue x (requests q) = (index u).val) :
    value (fun j => (lookup e index table requests).eval x (q,j)) = wordValue x (table u) := by
  have fits (a : ℕ) : (∑ l, if wordValue x (fixed (index l)) = a then wordValue x (table l) else 0) < 2^w := by
    simp only [fixed_value]
    by_cases h : ∃ v, (index v).val = a
    · obtain ⟨v,rfl⟩ := h
      rw [singleton_sum]
      exact value_lt _
    · have hn (v) : (index v).val ≠ a := fun he => h ⟨v,he⟩
      simp [hn]
  rw [lookup, queries_value _ _ _ _ _ fits]
  simp only [fixed_value, address]
  exact singleton_sum index table x u

/-- The complete Boolean payload is recovered bitwise, including leading zeroes. -/
theorem lookup_bits (e : Fin (2^b) ≃ Rows U Q P) (index : U ↪ Fin (2^k))
    (table : U → Fin w → Expr σ) (requests : Q → Fin k → Expr σ) (x : σ → Bool)
    (q : Q) (u : U) (address : wordValue x (requests q) = (index u).val) (j : Fin w) :
    (lookup e index table requests).eval x (q,j) = (table u j).eval x :=
  congrFun (value_injective w (lookup_value e index table requests x q u address)) j

end PackedLookup

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryCorrect

/-! # Every accepted circuit transcript is one and only one adaptive tensor history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive VPVNP.VerifierNetwork

variable {k b : ℕ} {A : ℕ → Type*} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)] {S : System k b A}

/-- Physical state representation at a given round. A relation permits irrelevant padding
registers, whereas profile guess pins themselves have a unique canonical encoding. -/
abbrev Represents (A : ℕ → Type*) (W : ℕ → Type) := ∀ n, (W n → Bool) → A n → Prop

/-- The local per-round compiler checks exactly the actual term words and writes the successor
layout represented by that term. Both fields are stated on all valid child representations. -/
structure LocalCorrect (C : Codec S G) (rep : Represents A W) (step : Steps k b W G) : Prop where
  /-- The local guard accepts precisely the images of the profile indices. -/
  valid : ∀ n (hn : n<b) (c : Fin k → A n) (y : Fin k → W n → Bool) (g : G n → Bool),
    (∀ i, rep n (y i) (c i)) →
    ((step n hn).eval (Sum.elim (fun p => y p.1 p.2) g) (.inr ()) = true ↔
      ∃ q, g = C.word n hn c q)
  /-- The implemented state on every accepted local term is the successor specified by the system. -/
  next : ∀ n (hn : n<b) (c : Fin k → A n) (y : Fin k → W n → Bool) (g : G n → Bool)
    (q : (S.choose n hn c).Index), (∀ i, rep n (y i) (c i)) → g = C.word n hn c q →
    rep (n+1) (fun j => (step n hn).eval (Sum.elim (fun p => y p.1 p.2) g) (.inl j)) ((S.choose n hn c).term q)

variable {σ : Type*} [Fintype σ] (C : Codec S G) (rep : Represents A W) (step : Steps k b W G)

/-- The actual circuits preparing the bottom bundles compute their respective leaf states. -/
def LeafState (x : σ → Bool) : (n : ℕ) → Leaves k (A 0) n → Leaves k (Frame σ (W 0)) n → Prop
  | 0, a, f => rep 0 (f.eval x) a
  | n+1, a, fs => ∀ i, LeafState x n (a i) (fs i)

/-- Soundness and completeness together with the state at every node. In particular an invalid
ancestor cannot certify a transcript containing a malformed profile further down the tree. -/
theorem semantics (correct : LocalCorrect C rep step) (n : ℕ) (hn : n ≤ b)
    (a : Leaves k (A 0) n) (fs : Leaves k (Frame σ (W 0)) n) (x : σ → Bool)
    (hl : LeafState rep x n a fs) (g : Slot k G n → Bool) :
    (flag step n hn fs x g = true ↔ ∃ q, g = encode C n hn a q) ∧
      ∀ q, g = encode C n hn a q → rep n (output step n hn fs x g) (state n hn a q) := by
  induction n with
  | zero =>
    constructor
    · exact ⟨fun _ => ⟨PUnit.unit, funext fun z => z.elim⟩, fun _ => flag_zero step fs x g⟩
    · intro q _
      rw [show output step 0 hn fs x g = fs.eval x from output_zero step fs x g]
      exact hl
  | succ n ih =>
    have hs (i : Fin k) := ih (by omega) (a i) (fs i) (hl i) (childGuess g i)
    let H (i : Fin k) := S.histories n (by omega) (a i)
    let y (i : Fin k) := output step n (by omega) (fs i) x (childGuess g i)
    let vals (c : ∀ i, (H i).Index) (i : Fin k) := state n (by omega) (a i) (c i)
    have splitC (q : (S.histories (n+1) hn a).Index) (he : g = encode C (n+1) hn a q) (i : Fin k) :
        childGuess g i = encode C n (by omega) (a i) (q.1 i) := funext (fun j => congrFun he (.inl (i,j)))
    have splitG (q : (S.histories (n+1) hn a).Index) (he : g = encode C (n+1) hn a q) :
        nodeGuess g = C.word n hn (vals q.1) q.2 := funext (fun j => congrFun he (.inr j))
    constructor
    · rw [flag_succ]
      constructor
      · rintro ⟨children,root⟩
        choose c hc using fun i => (hs i).1.mp (children i)
        have reps (i) : rep n (y i) (vals c i) := (hs i).2 (c i) (hc i)
        obtain ⟨q,hq⟩ := (correct.valid n hn (vals c) y (nodeGuess g) reps).mp root
        refine ⟨⟨c,q⟩,?_⟩
        funext j
        rcases j with ⟨i,l⟩ | l
        · exact congrFun (hc i) l
        · exact congrFun hq l
      · rintro ⟨q,he⟩
        have hchild (i) := splitC q he i
        have reps (i) : rep n (y i) (vals q.1 i) := (hs i).2 (q.1 i) (hchild i)
        exact ⟨fun i => (hs i).1.mpr ⟨q.1 i, hchild i⟩,
          (correct.valid n hn (vals q.1) y (nodeGuess g) reps).mpr ⟨q.2,splitG q he⟩⟩
    · intro q he
      have reps (i) : rep n (y i) (vals q.1 i) := (hs i).2 (q.1 i) (splitC q he i)
      have hout : output step (n+1) hn fs x g = fun j =>
          (step n hn).eval (Sum.elim (fun p => y p.1 p.2) (nodeGuess g)) (.inl j) := funext (output_succ step n hn fs x g)
      rw [hout]
      exact correct.next n hn (vals q.1) y (nodeGuess g) q.2 reps (splitG q he)

/-- Bijection from the genuine dependent histories to exactly the accepted static guesses. -/
noncomputable def acceptedEquiv (correct : LocalCorrect C rep step) (n : ℕ) (hn : n ≤ b)
    (a : Leaves k (A 0) n) (fs : Leaves k (Frame σ (W 0)) n) (x : σ → Bool)
    (hl : LeafState rep x n a fs) :
    (S.histories n hn a).Index ≃ {g : Slot k G n → Bool // flag step n hn fs x g = true} :=
  let f := fun q : (S.histories n hn a).Index => (⟨encode C n hn a q,
    (semantics C rep step correct n hn a fs x hl _).1.mpr ⟨q,rfl⟩⟩ :
      {g : Slot k G n → Bool // flag step n hn fs x g = true})
  Equiv.ofBijective f ⟨fun _ _ he => encode_injective C n hn a (congrArg Subtype.val he),
    fun g => by
      obtain ⟨q,hq⟩ := (semantics C rep step correct n hn a fs x hl g.val).1.mp g.property
      exact ⟨q,Subtype.ext hq.symm⟩⟩

/-- The public assignment attached to a history is its recursively encoded word. -/
theorem acceptedEquiv_word (correct : LocalCorrect C rep step) (n : ℕ) (hn : n ≤ b)
    (a : Leaves k (A 0) n) (fs : Leaves k (Frame σ (W 0)) n) (x : σ → Bool)
    (hl : LeafState rep x n a fs) (q : (S.histories n hn a).Index) :
    ((acceptedEquiv C rep step correct n hn a fs x hl) q).val = encode C n hn a q := rfl

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
