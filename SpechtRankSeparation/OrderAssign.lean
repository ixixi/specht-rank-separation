module
public import SpechtRankSeparation.OrderLocal

/-! Normalize one copy sum on each Fourier label. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.Order
open Bidir Pools Active Split Pivot Fourier Vacant
variable {n r H b l m d k : ℕ}

theorem assign (hn : 4*r ≤ 2*l*b) (hp : 4*(2*l*b+1) ≤ 3^(2*H)*(2*l*b-4*r+1)) :
    Nonempty (Local (2*l*b+4*H) (r+H) ((2*l).choose l) (blockCount b l r) (length (2*l*b))) := by
  let m := (2*l).choose l
  let d := blockCount b l r
  obtain ⟨U,V,h,_,hd⟩ := full l
  let L := fun (i : Fin m) (x : Fin d) => occupy (h 0 i).1 x
  let R := fun (i : Fin m) (x : Fin d) => occupy (h 0 i).2.1 x
  let B := fun a : Row m d => L a.1.1 a.2.1.2.1
  let C := fun a : Row m d => R a.1.1 a.2.2.2.2
  let B₀ := fun a : Row m d => L a.1.1 a.2.2.2.1
  let C₀ := fun a : Row m d => R a.1.1 a.2.1.2.2
  let A := fun a : Row m d => B₀ a ∪ C₀ a
  have d₀ (a) : Disjoint (B₀ a) (C₀ a) := occupy_disjoint _ _ (h _ _).2.2 _ _
  have on (a z c : Row m d) (e : a.1.1=z.1.1) (f : z.1.1=c.1.1) :
      compatible (A a) (B z) (C c) ↔
        a.2.2.2.1 = z.2.1.2.1 ∧ a.2.1.2.2 = c.2.2.2.2 := by
    constructor
    · intro hc
      have he := hc.1
      simp only [A,B₀,C₀,B,C,← f,← e] at he
      exact occupy_unique _ _ (h _ _).2.2 _ _ _ _ he
    · rintro ⟨h₁,h₂⟩
      simp only [compatible,A,B,C,B₀,C₀,← f,← e,← h₁,← h₂]
      exact ⟨trivial,d₀ a⟩
  refine local_of_sets A B C (fun _ => occupy_card _ _) (fun _ => occupy_card _ _) ?_ on B₀ C₀
    (fun a => ⟨occupy_card _ _,occupy_card _ _,rfl,d₀ a⟩) ?_ hn hp
  · intro a z c hc
    have he := congrArg (image (blk (p := 2*l) (b := b))) hc.1
    simp only [A,B₀,C₀,B,C,L,R,image_union,occupy_image] at he
    exact (hd _ _ _ _ _ _ he).2.2
  · intro a z c e f hc
    obtain ⟨h₁,h₂⟩ := (on a z c e f).mp hc
    simp only [B,C,B₀,C₀,← f,← e,← h₁,← h₂,and_self]

namespace Local
variable (P : Local n r m d k)

def value (a b c : Row m d) := ∑ i, P.T i a b c

def global (a b c : Row m d) := P.value a b c *
  (P.value (rot b) (rot c) (rot a) * P.value (rot (rot c)) (rot (rot a)) (rot (rot b)))

def normA (a : Row m d) (i : Copy m) := P.norm a * Center.a a i

theorem one (x y z : Row m d) :
    Lead (ok x y z) (Center.A x + Center.B y + Center.C z)
      (filterCoeff (P.normA x) (Center.b y) (Center.c z) * P.value x y z) := by
  have he : filterCoeff (P.normA x) (Center.b y) (Center.c z) =
      P.norm x * filterCoeff (Center.a x) (Center.b y) (Center.c z) := by
    simp only [normA,filterCoeff,mul_sum,mul_assoc]
  rw [he,mul_comm (P.norm x),mul_assoc]
  apply local_lead
  · intro h
    rw [value,sum_eq_zero (fun i _ => P.off x y z h i),mul_zero]
  exact P.on x y z

theorem minor (P : Local n r m d k) :
    Minor P.global (Labels m) (Edge m d) (Copies m) := by
  refine ⟨fun x => ⟨x,Center.A x + Center.C (rot x) + Center.B (rot (rot x)),
      stack (P.normA x) (Center.c (rot x)) (Center.b (rot (rot x)))⟩,
    fun y => ⟨y,Center.B y + Center.A (rot y) + Center.C (rot (rot y)),
      stack (Center.b y) (P.normA (rot y)) (Center.c (rot (rot y)))⟩,
    fun z => ⟨z,Center.C z + Center.B (rot z) + Center.A (rot (rot z)),
      stack (Center.c z) (Center.b (rot z)) (P.normA (rot (rot z)))⟩,?_⟩
  intro x y z
  have h := (P.one x y z).mul ((P.one (rot y) (rot z) (rot x)).mul
    (P.one (rot (rot z)) (rot (rot x)) (rot (rot y))) Iff.rfl) (matches_cycle x y z)
  simp only [global,product_filter]
  convert h using 1
  · ring
  · ring

end Local
end SpechtRankSeparation.Order
