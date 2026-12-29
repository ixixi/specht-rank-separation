module
public import SpechtRankSeparation.OrderAssign
public import SpechtRankSeparation.OrderPoint

/-! The three centers use independent order indices. Only after specializing
their combined array do we use the Fourier copy filter. -/
@[expose] public section
noncomputable section
open Real Finset
namespace SpechtRankSeparation.Order
open Pools Fourier Active
variable {n r k m d : ℕ}
namespace Local
variable (P : Local n r m d k)

def U (i : Three (Fin k)) (x : Row m d) : Map (Harmonic (3*n) (2*(2*r))) :=
  ⟨triple (by omega) (P.X i.1 x).val (P.Z i.2.1 (rot x)).val (P.Y i.2.2 (rot (rot x))).val,
    (P.X i.1 x).wt + (P.Z i.2.1 (rot x)).wt + (P.Y i.2.2 (rot (rot x))).wt⟩

def V (i : Three (Fin k)) (x : Row m d) : Map (Harmonic (3*n) (2*(2*r))) :=
  ⟨triple (by omega) (P.Y i.1 x).val (P.X i.2.1 (rot x)).val (P.Z i.2.2 (rot (rot x))).val,
    (P.Y i.1 x).wt + (P.X i.2.1 (rot x)).wt + (P.Z i.2.2 (rot (rot x))).wt⟩

def W (i : Three (Fin k)) (x : Row m d) : Map (Harmonic (3*n) (2*(2*r))) :=
  ⟨triple (by omega) (P.Z i.1 x).val (P.Y i.2.1 (rot x)).val (P.X i.2.2 (rot (rot x))).val,
    (P.Z i.1 x).wt + (P.Y i.2.1 (rot x)).wt + (P.X i.2.2 (rot (rot x))).wt⟩

def raw (i : Fin k) (x y z : Row m d) :=
  total (P.X i x).val.val (P.Y i y).val.val (P.Z i z).val.val

theorem eval (i : Three (Fin k)) (x y z : Row m d) (j : ℕ) :
    F (3*n) (2*(2*r)) j (P.U i x).val (P.V i y).val (P.W i z).val =
    if j = 2*r then P.raw i.1 x y z * (P.raw i.2.1 (rot y) (rot z) (rot x) *
      P.raw i.2.2 (rot (rot z)) (rot (rot x)) (rot (rot y))) else 0 := by
  have aux (x : Harmonic n (2*r)) (y z : Harmonic n r) : NoTriple x.val y.val z.val :=
    noTriple_of_degree x.property.1 y.property.1 z.property.1
  exact triple_formula _ _ _ _ _ _ _ _ _ (aux _ _ _) (aux _ _ _) (aux _ _ _) j

theorem stem (P : Local n r m d k) : Stem (3*n) (2*r) (Three (Fin k)) P.global := by
  refine ⟨P.U,P.V,P.W,?_,fun i x y z => P.T i.1 x y z *
    (P.T i.2.1 (rot y) (rot z) (rot x) * P.T i.2.2 (rot (rot z)) (rot (rot x)) (rot (rot y))),?_,?_⟩
  · intro i j hj x y z
    rw [P.eval,ite_eq_right hj.ne]
  · intro i x y z
    have h := lower_mul (P.lead i.1 x y z) (lower_mul (P.lead i.2.1 (rot y) (rot z) (rot x))
      (P.lead i.2.2 (rot (rot z)) (rot (rot x)) (rot (rot y))))
    rw [P.eval,ite_eq_left rfl]
    simp only [U,V,W,raw]
    convert h using 1
    ring
  intro x y z
  simp only [global,value,Three,Fintype.sum_prod_type]
  simp_rw [← mul_sum,← sum_mul]

end Local

variable {R : Entry → ℝ} {L W I K A : Type}
  [Fintype L] [Fintype W] [Fintype I] [Fintype K] [Fintype A] {u : Array3 A}

theorem array_minor (φ : Point R) (h : Minor u L W K) :
    Fintype.card L * (Fintype.card W:ℝ) ^ (9/4:ℝ) ≤ Fintype.card K * φ.val u := by
  classical
  obtain ⟨X,Y,Z,h⟩ := h
  apply le_trans (mul_le_mul_of_nonneg_left (φ.exponent W) (Nat.cast_nonneg _))
  rw [← φ.copies]
  apply φ.array u _ X Y Z
  intro x y z
  dsimp only
  rw [← sum_mul]
  have hh := h x y z
  refine ⟨hh.nonneg,?_⟩
  have he : multi L (matrix W) x y z = if Matches x y z then 1 else 0 := by
    simp only [multi,matrix,Matches,← ite_and,and_assoc]
    congr 1
  rw [he]
  change (if _ then filterCoeff _ _ _ * _ else _) = _
  split
  · rename_i hw
    split
    · exact (hh.1 ‹_›).2
    · exact Classical.byContradiction (fun hn => ‹¬Matches x y z› (hh.2 hn hw.le))
  · rename_i hw
    exact (ite_eq_right (fun hp => hw (hh.1 hp).1)).symm

theorem stem_price (φ : Point R) (e : Entry) (h : Stem n e.J I u) (g : Minor u L W K)
    (hf : e.Fits n) (hL : 0 < Fintype.card L) (hW : 0 < Fintype.card W)
    (hI : 0 < Fintype.card I) (hK : 0 < Fintype.card K) :
    log (Fintype.card L) + 9/4*log (Fintype.card W) - log (Fintype.card K) -
      log (Fintype.card I) + log ((e.N-n).choose (e.t-2*e.J)) - log 25 ≤ log (R e) := by
  obtain ⟨k,hk,hh⟩ := h.with_residual e hf φ
  have hp : 0 < (e.N-n).choose (e.t-2*e.J) := Nat.choose_pos (by have := hf.2; omega)
  have hkp : 0 < k := by omega
  have h₁ := calc
    (k:ℝ) * (Fintype.card L * (Fintype.card W:ℝ) ^ (9/4:ℝ))
        ≤ (k:ℝ) * (Fintype.card K * φ.val u) :=
      mul_le_mul_of_nonneg_left (array_minor φ g) (by positivity)
    _ = (Fintype.card K:ℝ) * (k * φ.val u) := by ring
    _ ≤ (Fintype.card K:ℝ) * (Fintype.card I * R e) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = ((Fintype.card K:ℝ) * Fintype.card I) * R e := by ring
  have h₂ := log_le_log (by positivity) h₁
  have hrs : 0 < R e := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h₁) (by positivity)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow (by positivity),log_mul (by positivity) hrs.ne',
    log_mul (by positivity) (by positivity)] at h₂
  have h₃ := log_nat_mono hk
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by positivity) (by positivity)] at h₃
  linarith

theorem credit_core (φ : Point R) (e : Entry) {b l r H : ℕ}
    (hn : 4*r ≤ 2*l*b) (hd : 0 < blockCount b l r)
    (hprob : 4*(2*l*b+1) ≤ 3^(2*H)*(2*l*b-4*r+1)) (hj : 2*r+2*H ≤ e.J) :
    e.Credit (log (R e)) (3*(2*l*b+4*H)+6*(e.J-(2*r+2*H)))
      (9/4*(log ((2*l).choose l)+2*log (blockCount b l r))-
       3*log ((4*(2*l*b+1)^2:ℕ):ℝ)) := by
  intro hf
  obtain ⟨P⟩ := assign hn hprob
  have h := P.stem
  rw [mul_add 2 r H] at h
  have hm : 0 < (2*l).choose l := Nat.choose_pos (by omega)
  have hs := stem_price φ e (h.pad hj) P.minor hf
    (by simp only [Labels,Three,Fintype.card_prod,Fintype.card_fin]; positivity)
    (by simp only [Edge,Fintype.card_prod,Fintype.card_fin]; positivity)
    (by
      let i : Fin (length (2*l*b)) := ⟨0, by unfold length; positivity⟩
      exact Fintype.card_pos_iff.mpr ⟨(i,i,i)⟩)
    (by simp only [Copies,Three,Copy,Fintype.card_prod,Fintype.card_fin]; positivity)
  rw [counts _ _ hm hd] at hs
  have hk : 0 < length (2*l*b) := by unfold length; positivity
  simp only [Three,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at hs
  repeat rw [log_mul (by positivity) (by positivity)] at hs
  simp only [length,Nat.cast_mul,Nat.cast_ofNat] at hs ⊢
  linarith

theorem credit (φ : Point R) (e : Entry) {b l r H : ℕ}
    (hn : 4*r ≤ 2*l*b) (hd : 0 < blockCount b l r) (_hH : 11 ≤ H)
    (hprob : 4*(2*l*b+1) ≤ 3^(2*H)*(2*l*b-4*r+1)) (hj : 2*r+2*H ≤ e.J) :
    e.Credit (log (R e)) (3*(2*l*b+4*H)+6*(e.J-(2*r+2*H)))
      (9/4*(log ((2*l).choose l)+2*log (blockCount b l r))-
       3*log ((4*(2*l*b+1)^2:ℕ):ℝ)) :=
  credit_core φ e hn hd hprob hj

end SpechtRankSeparation.Order
