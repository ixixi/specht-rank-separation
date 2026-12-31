module

public import SpechtRankExponents.Duality.Rect

/-! The commutative semiring of rectangular arrays modulo mutual restriction.
The order here is ordinary restriction, before taking any powers. -/
@[expose] public section
noncomputable section
open scoped Classical
namespace SpechtRankExponents.Duality

instance rectSetoid : Setoid Rect where
  r A B := Rect.sub A B ∧ Rect.sub B A
  iseqv := ⟨fun A => ⟨Rect.sub_refl A, Rect.sub_refl A⟩,
    fun h => ⟨h.2, h.1⟩,
    fun h h' => ⟨Rect.sub_trans h.1 h'.1, Rect.sub_trans h'.2 h.2⟩⟩

def S : Type 1 := Quotient rectSetoid

def toS (A : Rect) : S := Quotient.mk rectSetoid A

variable {I J K L M N : Type} [Fintype I] [Fintype J] [Fintype K]
  [Fintype L] [Fintype M] [Fintype N]

def ofArray (f : I → J → K → ℂ) : S := toS (Rect.array f)

theorem ofArray_surjective (a : S) :
    ∃ (I J K : Type) (ii : Fintype I) (ij : Fintype J) (ik : Fintype K)
      (f : I → J → K → ℂ), @ofArray I J K ii ij ik f = a := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep (a : Quotient rectSetoid)
  exact ⟨A.I, A.J, A.K, A.iI, A.iJ, A.iK, A.entries, rfl⟩

def restrict : S → S → Prop :=
  Quotient.lift₂ Rect.sub fun _ _ _ _ h h' => propext
    ⟨fun t => Rect.sub_trans (Rect.sub_trans h.2 t) h'.1,
     fun t => Rect.sub_trans (Rect.sub_trans h.1 t) h'.2⟩

theorem restrict_iff (f : I → J → K → ℂ) (g : L → M → N → ℂ) :
    restrict (ofArray f) (ofArray g) ↔
      ∃ (x : I → L → ℂ) (y : J → M → ℂ) (z : K → N → ℂ), ∀ i j k,
        f i j k = ∑ l, ∑ m, ∑ n, x i l * y j m * z k n * g l m n :=
  Iff.rfl

theorem restrict_refl (a : S) : restrict a a := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep (a : Quotient rectSetoid)
  exact Rect.sub_refl A

variable {a b c d : S}

theorem restrict_trans (h : restrict a b) (h' : restrict b c) : restrict a c := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep (a : Quotient rectSetoid)
  obtain ⟨B, rfl⟩ := Quotient.exists_rep (b : Quotient rectSetoid)
  obtain ⟨C, rfl⟩ := Quotient.exists_rep (c : Quotient rectSetoid)
  exact Rect.sub_trans (A := A) (B := B) (C := C) h h'

theorem restrict_antisymm (h : restrict a b) (h' : restrict b a) : a = b := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep (a : Quotient rectSetoid)
  obtain ⟨B, rfl⟩ := Quotient.exists_rep (b : Quotient rectSetoid)
  exact Quotient.sound ⟨h, h'⟩

theorem toS_reindex {A B : Rect} (x : A.I ≃ B.I) (y : A.J ≃ B.J) (z : A.K ≃ B.K)
    (h : ∀ i j k, A.entries i j k = B.entries (x i) (y j) (z k)) : toS A = toS B := by
  refine restrict_antisymm (Rect.sub_select (A := A) (B := B) x y z h)
    (Rect.sub_select (A := B) (B := A) x.symm y.symm z.symm ?_)
  intro i j k
  rw [h, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

def zeroRect := Rect.array (fun (_ _ _ : Empty) => (0 : ℂ))
def oneRect := Rect.array (fun (_ _ _ : PUnit.{1}) => (1 : ℂ))

instance : Zero S := ⟨toS zeroRect⟩
instance : One S := ⟨toS oneRect⟩

instance : Add S := ⟨Quotient.map₂ Rect.sum fun _ _ h _ _ h' =>
  ⟨Rect.sub_sum h.1 h'.1, Rect.sub_sum h.2 h'.2⟩⟩

instance : Mul S := ⟨Quotient.map₂ Rect.prod fun _ _ h _ _ h' =>
  ⟨Rect.sub_prod h.1 h'.1, Rect.sub_prod h.2 h'.2⟩⟩

theorem ofArray_add (f : I → J → K → ℂ) (g : L → M → N → ℂ) :
    ofArray (blockSum f g) = ofArray f + ofArray g := rfl

theorem ofArray_mul (f : I → J → K → ℂ) (g : L → M → N → ℂ) :
    ofArray (fun (i : I × L) (j : J × M) (k : K × N) =>
      f i.1 j.1 k.1 * g i.2 j.2 k.2) = ofArray f * ofArray g := rfl

theorem restrict_add (h : restrict a b) (h' : restrict c d) : restrict (a + c) (b + d) := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep (a : Quotient rectSetoid)
  obtain ⟨B, rfl⟩ := Quotient.exists_rep (b : Quotient rectSetoid)
  obtain ⟨C, rfl⟩ := Quotient.exists_rep (c : Quotient rectSetoid)
  obtain ⟨D, rfl⟩ := Quotient.exists_rep (d : Quotient rectSetoid)
  exact Rect.sub_sum (A := A) (B := B) (C := C) (D := D) h h'

theorem restrict_mul (h : restrict a b) (h' : restrict c d) : restrict (a * c) (b * d) := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep (a : Quotient rectSetoid)
  obtain ⟨B, rfl⟩ := Quotient.exists_rep (b : Quotient rectSetoid)
  obtain ⟨C, rfl⟩ := Quotient.exists_rep (c : Quotient rectSetoid)
  obtain ⟨D, rfl⟩ := Quotient.exists_rep (d : Quotient rectSetoid)
  exact Rect.sub_prod (A := A) (B := B) (C := C) (D := D) h h'

theorem toS_empty (A : Rect) [IsEmpty A.I] : toS A = 0 := by
  apply restrict_antisymm
  · change Rect.sub A zeroRect
    exact ⟨0,0,0,fun i => isEmptyElim i⟩
  · change Rect.sub zeroRect A
    exact ⟨0,0,0,fun i : Empty => nomatch i⟩

theorem S.add_comm (a b : S) : a + b = b + a := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep (a : Quotient rectSetoid)
  obtain ⟨B, rfl⟩ := Quotient.exists_rep (b : Quotient rectSetoid)
  refine toS_reindex (A := A.sum B) (B := B.sum A)
    (Equiv.sumComm _ _) (Equiv.sumComm _ _) (Equiv.sumComm _ _) ?_
  rintro (i|i) (j|j) (k|k) <;> rfl

theorem S.add_assoc (a b c : S) : a + b + c = a + (b + c) := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep (a : Quotient rectSetoid)
  obtain ⟨B, rfl⟩ := Quotient.exists_rep (b : Quotient rectSetoid)
  obtain ⟨C, rfl⟩ := Quotient.exists_rep (c : Quotient rectSetoid)
  refine toS_reindex (A := (A.sum B).sum C) (B := A.sum (B.sum C))
    (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) ?_
  rintro ((i|i)|i) ((j|j)|j) ((k|k)|k) <;> rfl

theorem S.add_zero (a : S) : a + 0 = a := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep (a : Quotient rectSetoid)
  refine toS_reindex (A := A.sum zeroRect) (B := A)
    (Equiv.sumEmpty _ Empty) (Equiv.sumEmpty _ Empty) (Equiv.sumEmpty _ Empty) ?_
  rintro (i|i) (j|j) (k|k) <;> first
    | rfl
    | exact isEmptyElim (show Empty from i)
    | exact isEmptyElim (show Empty from j)
    | exact isEmptyElim (show Empty from k)

theorem S.mul_comm (a b : S) : a * b = b * a := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep (a : Quotient rectSetoid)
  obtain ⟨B, rfl⟩ := Quotient.exists_rep (b : Quotient rectSetoid)
  exact toS_reindex (A := A.prod B) (B := B.prod A)
    (Equiv.prodComm _ _) (Equiv.prodComm _ _) (Equiv.prodComm _ _)
    (fun _ _ _ => _root_.mul_comm _ _)

theorem S.mul_assoc (a b c : S) : a * b * c = a * (b * c) := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep (a : Quotient rectSetoid)
  obtain ⟨B, rfl⟩ := Quotient.exists_rep (b : Quotient rectSetoid)
  obtain ⟨C, rfl⟩ := Quotient.exists_rep (c : Quotient rectSetoid)
  exact toS_reindex (A := (A.prod B).prod C) (B := A.prod (B.prod C))
    (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)
    (fun _ _ _ => _root_.mul_assoc _ _ _)

theorem S.mul_one (a : S) : a * 1 = a := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep (a : Quotient rectSetoid)
  exact toS_reindex (A := A.prod oneRect) (B := A)
    (Equiv.prodPUnit _) (Equiv.prodPUnit _) (Equiv.prodPUnit _)
    (fun _ _ _ => _root_.mul_one _)

theorem S.mul_zero (a : S) : a * 0 = 0 := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep (a : Quotient rectSetoid)
  let _ : IsEmpty (A.prod zeroRect).I := inferInstanceAs (IsEmpty (A.I × Empty))
  exact toS_empty (A.prod zeroRect)

theorem S.left_distrib (a b c : S) : a * (b + c) = a * b + a * c := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep (a : Quotient rectSetoid)
  obtain ⟨B, rfl⟩ := Quotient.exists_rep (b : Quotient rectSetoid)
  obtain ⟨C, rfl⟩ := Quotient.exists_rep (c : Quotient rectSetoid)
  refine toS_reindex (A := A.prod (B.sum C)) (B := (A.prod B).sum (A.prod C))
    (Equiv.prodSumDistrib _ _ _) (Equiv.prodSumDistrib _ _ _) (Equiv.prodSumDistrib _ _ _) ?_
  rintro ⟨i,i'|i'⟩ ⟨j,j'|j'⟩ ⟨k,k'|k'⟩ <;> first | rfl | exact MulZeroClass.mul_zero _

instance : CommSemiring S where
  add_comm := S.add_comm
  add_assoc := S.add_assoc
  add_zero := S.add_zero
  zero_add a := (S.add_comm _ _).trans (S.add_zero a)
  nsmul := nsmulRec
  mul_comm := S.mul_comm
  mul_assoc := S.mul_assoc
  mul_one := S.mul_one
  one_mul a := (S.mul_comm _ _).trans (S.mul_one a)
  mul_zero := S.mul_zero
  zero_mul a := (S.mul_comm _ _).trans (S.mul_zero a)
  left_distrib := S.left_distrib
  right_distrib a b c := by rw [S.mul_comm, S.left_distrib, S.mul_comm c a, S.mul_comm c b]

def diag (I : Type) : I → I → I → ℂ :=
  fun i j k => if i = j ∧ j = k then 1 else 0

theorem diag_reindex (e : I ≃ J) : ofArray (diag I) = ofArray (diag J) := by
  refine toS_reindex (A := Rect.array (diag I)) (B := Rect.array (diag J)) e e e ?_
  intro i j k
  simp [Rect.array, diag]

theorem diag_sum (I J : Type) [Fintype I] [Fintype J] :
    ofArray (diag (I ⊕ J)) = ofArray (diag I) + ofArray (diag J) := by
  rw [← ofArray_add]
  apply congrArg (ofArray (I := I ⊕ J) (J := I ⊕ J) (K := I ⊕ J))
  funext i j k
  cases i <;> cases j <;> cases k <;> simp [diag, blockSum]

theorem diag_one : ofArray (diag PUnit.{1}) = 1 := by
  have he : diag PUnit.{1} = fun _ _ _ => (1 : ℂ) := by
    funext i j k
    simp [diag]
  rw [he]
  rfl

theorem diag_fin (n : ℕ) : ofArray (diag (Fin n)) = (n : S) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    let _ : IsEmpty (Rect.array (diag (Fin 0))).I := inferInstanceAs (IsEmpty (Fin 0))
    exact toS_empty (Rect.array (diag (Fin 0)))
  | succ n ih =>
    let e : Fin (n+1) ≃ Fin n ⊕ PUnit.{1} := Fintype.equivOfCardEq (by simp)
    rw [diag_reindex e, diag_sum, ih, diag_one, Nat.cast_succ]

theorem ofArray_diag (I : Type) [Fintype I] :
    ofArray (fun i j k : I => if i = j ∧ j = k then (1 : ℂ) else 0) =
      (Fintype.card I : S) :=
  (diag_reindex (Fintype.equivFin I)).trans (diag_fin _)

end SpechtRankExponents.Duality
