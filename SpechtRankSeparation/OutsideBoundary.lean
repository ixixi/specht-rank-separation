module

public import SpechtRankSeparation.OutsideMinor

/-! Fix three inputs in the residual pool. Every decomposition of a power
restricts, and the new coefficient at the top is nonzero. -/
@[expose] public section
noncomputable section
open Real Finset Filter Topology
namespace SpechtRankSeparation.Outside
open Split

variable {N n m t r s J : ℕ} (e : Fin N ≃ Fin m ⊕ Fin n) (ht : t = r+s)

def attach (u : Harmonic n s) : Harmonic m r →ₗ[ℂ] Harmonic N t where
  toFun x := join e ht x u
  map_add' x y := by
    ext a
    change (x.val _ + y.val _) * u.val _ = x.val _ * u.val _ + y.val _ * u.val _
    ring
  map_smul' z x := by
    ext a
    change (z * x.val _) * u.val _ = z * (x.val _ * u.val _)
    ring

def contract (J : ℕ) (c : ℕ → ℂ) (u : Harmonic n s) (i : ℕ) : ℂ :=
  ∑ j ∈ range (J+1), if i ≤ j then c j * F n s (j-i) u u u else 0

theorem contract_top (c : ℕ → ℂ) (u : Harmonic n s) :
    contract J c u J = c J * F n s 0 u u u := by
  rw [contract, sum_eq_single_of_mem J (mem_range.mpr (Nat.lt_succ_self _))]
  · simp
  · intro j hj h
    simp [show ¬ J ≤ j by have := mem_range.mp hj; omega]

include ht in
theorem restriction (c : ℕ → ℂ) (u : Harmonic n s) (x y z : Harmonic m r) :
    T N t J c (attach e ht u x) (attach e ht u y) (attach e ht u z) =
    T m r J (contract J c u) x y z := by
  simp only [T,attach,LinearMap.coe_mk,AddHom.coe_mk,join_F,contract,sum_mul]
  rw [sum_comm (s := range (J+1)) (t := range (J+1))
    (f := fun i j => (if i ≤ j then c j * F n s (j-i) u u u else 0) * F m r i x y z)]
  apply sum_congr rfl
  intro j hj
  rw [mul_sum, ← sum_subset (range_mono (mem_range.mp hj))]
  · apply sum_congr rfl
    intro i hi
    rw [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]
    ring
  intro i hi h
  simp [show ¬i ≤ j by simpa [mem_range] using h]

theorem boundary_minor (a : Data) (h : 1 ≤ a.J) :
    ∃ b : Entry, b.N = 6*a.J ∧ b.t = 2*a.J ∧ b.J = a.J ∧
      SpechtRankSeparation.arank b ≤ arank a := by
  obtain ⟨hj,hn,hp⟩ := length_iff.mp a.size
  obtain ⟨u,hu⟩ := diagonal (show 2*(a.t-2*a.J) ≤ a.N-6*a.J by omega) (by omega)
  let E := (finCongr (by omega : a.N = 6*a.J+(a.N-6*a.J))).trans finSumFinEquiv.symm
  let b : Entry := ⟨6*a.J,2*a.J,a.J,contract a.J a.c u,by omega,by omega,le_rfl,
    by rw [contract_top]; exact mul_ne_zero a.top hu⟩
  refine ⟨b,rfl,rfl,rfl,?_⟩
  unfold arank SpechtRankSeparation.arank
  apply csInf_le_csInf
  · refine ⟨0, ?_⟩
    rintro _ ⟨k,n,_,_,rfl⟩
    positivity
  · have hc : Cubes a (flagSum a.N a.t a.J) := cube_expansion (Bernoulli.triangle_all a.N a.t) a.hj a.c
    obtain ⟨x,hx⟩ := hc
    exact ⟨_,first_power a (n := flagSum a.N a.t a.J) ⟨x,x,x,hx⟩⟩
  rintro _ ⟨k,n,hk,⟨x,y,z,hxyz⟩,rfl⟩
  have ht : a.t = 2*a.J + (a.t-2*a.J) := by omega
  let g : Fin k → b.space →ₗ[ℂ] a.space := fun _ => attach E ht u
  refine ⟨k,n,hk,⟨fun i => (x i).compLinearMap g,fun i => (y i).compLinearMap g,
    fun i => (z i).compLinearMap g,?_⟩,rfl⟩
  intro X Y Z
  have hv := hxyz (fun i => g i (X i)) (fun i => g i (Y i)) (fun i => g i (Z i))
  simp only [g,restriction E ht] at hv
  exact hv

end SpechtRankSeparation.Outside
