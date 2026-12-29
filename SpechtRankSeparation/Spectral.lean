module
public import SpechtRankSeparation.BlockPrice

/-! A single point on finite rectangular arrays. For arbitrary index spaces
we use bounds witnessed by, or valid for, all finite families of vectors.
No compactness or attainment on infinite spaces is postulated. -/
@[expose] public section
noncomputable section
open Real Finset
open scoped Classical
namespace SpechtRankSeparation

/-- General laws of a spectral point. The three legs can have different sizes. -/
structure Point where
  val : ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K], (I → J → K → ℂ) → ℝ
  nonneg : ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (f : I → J → K → ℂ),
    0 ≤ val f
  zero : ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K],
    val (fun (_ : I) (_ : J) (_ : K) => (0 : ℂ)) = 0
  diagonal : ∀ (I : Type) [Fintype I],
    val (fun x y z : I => if x=y ∧ y=z then (1:ℂ) else 0) = Fintype.card I
  tensor : ∀ {I J K L M N : Type} [Fintype I] [Fintype J] [Fintype K]
    [Fintype L] [Fintype M] [Fintype N] (f : I → J → K → ℂ) (g : L → M → N → ℂ),
    val (fun (i : I × L) (j : J × M) (k : K × N) =>
      f i.1 j.1 k.1 * g i.2 j.2 k.2) = val f * val g
  add : ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (f g : I → J → K → ℂ),
    val (fun i j k => f i j k + g i j k) ≤ val f + val g
  map : ∀ {I J K L M N : Type} [Fintype I] [Fintype J] [Fintype K]
    [Fintype L] [Fintype M] [Fintype N] (f : I → J → K → ℂ)
    (x : L → I → ℂ) (y : M → J → ℂ) (z : N → K → ℂ),
    val (fun a b c => ∑ i, ∑ j, ∑ k, x a i * y b j * z c k * f i j k) ≤ val f

namespace Point
variable {A B C A' B' C' I J K L M N : Type} [Fintype I] [Fintype J] [Fintype K]
  [Fintype L] [Fintype M] [Fintype N]
  {φ : Point} {f g : A → B → C → ℂ} {h : A' → B' → C' → ℂ} {w v : ℝ}

def AtLeast (φ : Point) (f : A → B → C → ℂ) (w : ℝ) : Prop :=
  ∃ (I J K : Type) (iI : Fintype I) (iJ : Fintype J) (iK : Fintype K)
    (x : I → A) (y : J → B) (z : K → C),
    w ≤ @φ.val I J K iI iJ iK (fun i j k => f (x i) (y j) (z k))

def AtMost (φ : Point) (f : A → B → C → ℂ) (w : ℝ) : Prop :=
  ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (x : I → A) (y : J → B) (z : K → C),
    φ.val (fun i j k => f (x i) (y j) (z k)) ≤ w

theorem AtLeast.le (hf : φ.AtLeast f w) (hu : φ.AtMost f v) : w ≤ v := by
  obtain ⟨I,J,K,iI,iJ,iK,x,y,z,hx⟩ := hf
  exact hx.trans (hu x y z)

theorem AtLeast.mono (hf : φ.AtLeast f w) (hv : v ≤ w) : φ.AtLeast f v := by
  obtain ⟨I,J,K,iI,iJ,iK,x,y,z,hx⟩ := hf
  exact ⟨I,J,K,iI,iJ,iK,x,y,z,hv.trans hx⟩

theorem AtMost.mono (hf : φ.AtMost f w) (hv : w ≤ v) : φ.AtMost f v :=
  fun x y z => (hf x y z).trans hv

theorem AtLeast.restrict (hf : φ.AtLeast f w) (X : A → A') (Y : B → B') (Z : C → C')
    (he : ∀ a b c, f a b c = h (X a) (Y b) (Z c)) : φ.AtLeast h w := by
  obtain ⟨I,J,K,iI,iJ,iK,x,y,z,hx⟩ := hf
  refine ⟨I,J,K,iI,iJ,iK,X ∘ x,Y ∘ y,Z ∘ z,?_⟩
  simpa only [he,Function.comp_apply] using hx

theorem select (φ : Point) (f : I → J → K → ℂ)
    (x : L → I) (y : M → J) (z : N → K) (a : L → ℂ) (b : M → ℂ) (c : N → ℂ) :
    φ.val (fun l m n => a l * b m * c n * f (x l) (y m) (z n)) ≤ φ.val f := by
  simpa only [ite_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true] using
    φ.map f (fun l i => if i=x l then a l else 0) (fun m j => if j=y m then b m else 0)
      (fun n k => if k=z n then c n else 0)

theorem restrict (φ : Point) (f : I → J → K → ℂ) (x : L → I) (y : M → J) (z : N → K) :
    φ.val (fun l m n => f (x l) (y m) (z n)) ≤ φ.val f := by
  simpa using φ.select f x y z (fun _ => 1) (fun _ => 1) (fun _ => 1)

theorem lower (φ : Point) (f : I → J → K → ℂ) : φ.AtLeast f (φ.val f) :=
  ⟨I,J,K,inferInstance,inferInstance,inferInstance,id,id,id,le_rfl⟩

theorem upper (φ : Point) (f : I → J → K → ℂ) : φ.AtMost f (φ.val f) :=
  fun x y z => φ.restrict f x y z

theorem scale (φ : Point) (f : I → J → K → ℂ) (c : ℂ) :
    φ.val (fun i j k => c * f i j k) ≤ φ.val f := by
  simpa using φ.select f id id id (fun _ => c) (fun _ => 1) (fun _ => 1)

theorem AtMost.smul (hf : φ.AtMost f w) (c : ℂ) :
    φ.AtMost (fun x y z => c * f x y z) w :=
  fun x y z => (φ.scale (fun i j k => f (x i) (y j) (z k)) c).trans (hf x y z)

theorem AtLeast.smul (hf : φ.AtLeast f w) {c : ℂ} (hc : c ≠ 0) :
    φ.AtLeast (fun x y z => c * f x y z) w := by
  obtain ⟨I,J,K,iI,iJ,iK,x,y,z,hx⟩ := hf
  refine ⟨I,J,K,iI,iJ,iK,x,y,z,hx.trans ?_⟩
  simpa only [inv_mul_cancel_left₀ hc] using
    φ.scale (fun i j k => c * f (x i) (y j) (z k)) c⁻¹

theorem AtLeast.sub (hf : φ.AtLeast f w)
    (herr : φ.AtMost (fun x y z => f x y z - g x y z) v) : φ.AtLeast g (w-v) := by
  obtain ⟨I,J,K,iI,iJ,iK,x,y,z,hx⟩ := hf
  refine ⟨I,J,K,iI,iJ,iK,x,y,z,sub_le_iff_le_add'.mpr (hx.trans ?_)⟩
  have ha := φ.add (fun i j k => f (x i) (y j) (z k) - g (x i) (y j) (z k))
    (fun i j k => g (x i) (y j) (z k))
  simp only [sub_add_cancel] at ha
  exact ha.trans (add_le_add_left (herr x y z) _)

theorem AtLeast.mul (hf : φ.AtLeast f w) (hh : φ.AtLeast h v)
    (hw : 0 ≤ w) (hv : 0 ≤ v) :
    φ.AtLeast (fun (x : A × A') (y : B × B') (z : C × C') =>
      f x.1 y.1 z.1 * h x.2 y.2 z.2) (w*v) := by
  obtain ⟨I,J,K,iI,iJ,iK,x,y,z,hx⟩ := hf
  obtain ⟨L,M,N,iL,iM,iN,a,b,c,ha⟩ := hh
  refine ⟨I × L,J × M,K × N,inferInstance,inferInstance,inferInstance,
    Prod.map x a,Prod.map y b,Prod.map z c,?_⟩
  exact (mul_le_mul hx ha hv (hw.trans hx)).trans_eq (φ.tensor _ _).symm

theorem unit (φ : Point) : φ.val (fun (_ _ _ : Unit) => (1:ℂ)) = 1 := by
  simpa using φ.diagonal Unit

theorem nonzero (φ : Point) {x : A} {y : B} {z : C} (hx : f x y z ≠ 0) :
    φ.AtLeast f 1 := by
  refine ⟨Unit,Unit,Unit,inferInstance,inferInstance,inferInstance,
    fun _ => x,fun _ => y,fun _ => z,?_⟩
  simpa only [inv_mul_cancel₀ hx,unit] using
    φ.scale (fun (_ _ _ : Unit) => f x y z) (f x y z)⁻¹

theorem sum_le (φ : Point) (F : L → I → J → K → ℂ) :
    φ.val (fun i j k => ∑ l, F l i j k) ≤ ∑ l, φ.val (F l) := by
  suffices ∀ s : Finset L, φ.val (fun i j k => ∑ l ∈ s, F l i j k) ≤ ∑ l ∈ s, φ.val (F l)
    from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [zero]
  | @insert l s h ih =>
    simp only [sum_insert h]
    exact (φ.add _ _).trans (add_le_add le_rfl ih)

theorem AtLeast.some_le [Nonempty I] (hf : φ.AtLeast f w) (F : I → A → B → C → ℂ)
    (he : ∀ x y z, f x y z = ∑ i, F i x y z) :
    ∃ i, φ.AtLeast (F i) (w/Fintype.card I) := by
  obtain ⟨L,M,N,iL,iM,iN,x,y,z,hx⟩ := hf
  simp only [he] at hx
  let U := fun i l m n => F i (x l) (y m) (z n)
  have hv : w ≤ ∑ i, φ.val (U i) := hx.trans (φ.sum_le U)
  obtain ⟨i,hi⟩ := univ.exists_max_image (fun i => φ.val (U i)) univ_nonempty
  refine ⟨i,L,M,N,iL,iM,iN,x,y,z,(div_le_iff₀ (by positivity)).mpr ?_⟩
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm] using
    hv.trans (Finset.sum_le_sum hi.2)

theorem decomposes (φ : Point) (X : I → A → ℂ) (Y : I → B → ℂ) (Z : I → C → ℂ)
    (he : ∀ x y z, f x y z = ∑ i, X i x * Y i y * Z i z) :
    φ.AtMost f (Fintype.card I) := by
  intro L M N iL iM iN x y z
  simp only [he]
  refine (φ.sum_le (fun i a b c => X i (x a) * Y i (y b) * Z i (z c))).trans ?_
  suffices ∀ i, φ.val (fun a b c => X i (x a) * Y i (y b) * Z i (z c)) ≤ 1 by
    simpa using Finset.sum_le_sum (s := univ) (fun i _ => this i)
  intro i
  simpa only [unit,mul_one] using φ.select (fun (_ _ _ : Unit) => (1:ℂ))
    (fun _ => ()) (fun _ => ()) (fun _ => ())
    (fun a => X i (x a)) (fun b => Y i (y b)) (fun c => Z i (z c))

end Point
end SpechtRankSeparation
