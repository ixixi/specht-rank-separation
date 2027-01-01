module
public import SpechtRankSeparation.Sites.TrianglePrices.Bounds
public import OAI.LinearAlgebra.SpectralBooks.CopyLabelLimit

@[expose] public section

/-! Subtract the price of the diagonal returned by the four-site restriction. -/
noncomputable section
open scoped Classical
namespace TrianglePrices
open OAI.LinearAlgebra.SpectralBooks
open SiteTensor

variable {S : Type} [MetricSpace S] (P : SpectralPlacementPrices ℂ S)

theorem charge_uncross_raw (p : Fin 4 → S) :
    P.price excite (p ∘ outer) + dist (p 1) (p 2) ≤
    P.price excite (p ∘ leftSide) + P.price excite (p ∘ rightSide) := by
  have h : P.price copied p ≤ P.price target p +
      (P.price (tripleBit.group rightSide) p - dist (p 1) (p 2)) := by
    have ht : target.coeff ≠ 0 := by
      intro he
      have hh := congrFun he (four (A:=target.Leg) (1:Bit) (0:Bit)
        ((0,0):Bit × Bit) (0:Bit))
      change leading 1 0 0 0 0 = 0 at hh
      norm_num [leading,hit] at hh
    have hh : dist (p 1) (p 2) = P.price (Raw.diagonal (Fin 2) ℂ (Fin 2))
        (p ∘ (![1,2] : Fin 2 → Fin 4)) :=
      (P.wire (p ∘ (![1,2] : Fin 2 → Fin 4))).symm
    rw [hh,P.group]
    rcases common_price P p with hz | ⟨φ,c,hc,he⟩
    · simp only [hz,sub_self,add_zero,le_refl]
    rw [he,he,he,he]
    have hb := rawLogPrice_copy_infinite φ c hc.le target rightSide (q:=2) (by decide)
      (fun a => a) (fun b => b.2) same_bit ht
    rw [Nat.cast_ofNat,Real.logb_self_eq_one (by norm_num),mul_one] at hb
    exact hb
  have hin := price_le_closure P p (T:=target) (U:=double) gate_closure
  have hout := price_le P p record_restricts
  unfold double at hin
  unfold recorded at hout
  rw [price_product P p ((excite.group_ne_zero_iff _).mpr excite_ne_zero)
        ((excite.group_ne_zero_iff _).mpr excite_ne_zero)] at hin
  rw [price_product P p ((excite.group_ne_zero_iff _).mpr excite_ne_zero)
        ((tripleBit.group_ne_zero_iff _).mpr tripleBit_ne_zero)] at hout
  rw [P.group,P.group,P.group]
  linarith only [h,hin,hout]

theorem charge_uncross (x i j k : S) :
    charge P x j k + dist i j ≤ charge P x i j + charge P i j k := by
  have h := charge_uncross_raw P ![x,i,j,k]
  rw [show (![x,i,j,k] ∘ outer) = ![x,j,k] by funext t; fin_cases t <;> rfl,
    show (![x,i,j,k] ∘ leftSide) = ![x,i,j] by funext t; fin_cases t <;> rfl,
    show (![x,i,j,k] ∘ rightSide) = ![i,j,k] by funext t; fin_cases t <;> rfl] at h
  exact h

end TrianglePrices
