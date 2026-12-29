module

public import SpechtRankSeparation.Vacant
public import SpechtRankSeparation.Bidir
public import SpechtRankSeparation.BlockGlobal

/-! Separating the public center labels from receiver-only assignments.
The sender need not know a private label ahead of the Fourier step. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.Bidir
open Active Pools Fourier Vacant
variable {b p l P Q d n t K r : ℕ}

structure Family (n t P Q d : ℕ) where
  localMap : Fin P → Fourier.Center n t Q d
  cross : ∀ a b c i j k u v w z, ¬ (a = b ∧ b = c) →
      total ((localMap a).X i u v).val ((localMap b).Y j w).val ((localMap c).Z k z).val = 0

def word (m K : ℕ) : Fin (m^K) ≃ (Fin K → Fin m) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

theorem word_ext {m : ℕ} {u v : Fin (m^K)} (h : ∀ i, word m K u i = word m K v i) :
    u = v := (word m K).injective (funext h)

abbrev Sender (P Q d : ℕ) := Fin P × Fin Q × Fin d × Fin d
abbrev Receiver (P Q d : ℕ) := Fin P × Fin Q × Fin d

open scoped Classical in
theorem assigned_full (hn : 4*r ≤ p*b) (L : Layout p l P Q) (K : ℕ) :
    ∃ (G : Family (K*(p*b)+8*r) (r*(K+2)) (P^K) (Q^K) ((blockCount b l r)^K))
      (S : Sender (P^K) (Q^K) ((blockCount b l r)^K) → Fin K → Points (p*b) (2*r))
      (U V : Receiver (P^K) (Q^K) ((blockCount b l r)^K) → Fin K → Points (p*b) r),
      ∀ a b c i j k u v w z,
        total ((G.localMap a).X i u v).val ((G.localMap b).Y j w).val
          ((G.localMap c).Z k z).val =
        if ∀ g, compatible (S (a,i,u,v) g).val (U (b,j,w) g).val (V (c,k,z) g).val
        then 1 else 0 := by
  obtain ⟨U,V,hL,_,ho⟩ := L
  let E := word P K
  let I := word Q K
  let D := blockCount b l r
  let J := word D K
  let Lf (i : Fin K) (a : Receiver (P^K) (Q^K) (D^K)) :=
    occupy (hL (E a.1 i) (I a.2.1 i)).1 (J a.2.2 i)
  let Rf (i : Fin K) (a : Receiver (P^K) (Q^K) (D^K)) :=
    occupy (hL (E a.1 i) (I a.2.1 i)).2.1 (J a.2.2 i)
  let Sf (i : Fin K) (a : Sender (P^K) (Q^K) (D^K)) :=
    Lf i (a.1,a.2.1,a.2.2.1) ∪ Rf i (a.1,a.2.1,a.2.2.2)
  have hd (i : Fin K) (a : Sender (P^K) (Q^K) (D^K)) :
      Disjoint (Lf i (a.1,a.2.1,a.2.2.1)) (Rf i (a.1,a.2.1,a.2.2.2)) :=
    occupy_disjoint _ _ (hL _ _).2.2 _ _
  have hs (i a) : (Sf i a).card = 2*r := by
    rw [show Sf i a = _ from rfl, card_union_of_disjoint (hd i a)]
    simp [Lf,Rf,occupy_card,two_mul]
  obtain ⟨X,Y,Z,h⟩ := extract hn Sf Lf Rf hs (fun _ _ => occupy_card _ _) (fun _ _ => occupy_card _ _)
  have key (a b c j k w u v i z) (H : ∀ g, compatible (Sf g (a,j,u,v)) (Lf g (b,k,i)) (Rf g (c,w,z))) :
      a = b ∧ b = c ∧ k = w := by
    have he (g : Fin K) := congrArg (image (blk (p := p) (b := _))) (H g).1
    simp only [Sf,Lf,Rf,image_union,occupy_image] at he
    have h' (g) := ho _ _ _ _ _ _ (he g)
    exact ⟨word_ext fun g => (h' g).1, word_ext fun g => (h' g).2.1,
      word_ext fun g => (h' g).2.2⟩
  have on (a j u v i z) :
      total (X (a,j,u,v)).val (Y (a,j,i)).val (Z (a,j,z)).val =
        if u = i ∧ v = z then 1 else 0 := by
    rw [h]
    have iff : (∀ g, compatible (Sf g (a,j,u,v)) (Lf g (a,j,i)) (Rf g (a,j,z))) ↔
        u = i ∧ v = z := by
      constructor
      · intro h'
        have he (g) := occupy_unique _ _ (hL (E a g) (I j g)).2.2
          (J u g) (J v g) (J i g) (J z g) (h' g).1
        exact ⟨word_ext fun g => (he g).1,word_ext fun g => (he g).2⟩
      · rintro ⟨rfl,rfl⟩ g
        exact ⟨rfl,hd g (a,j,u,v)⟩
    simp only [iff]
  refine ⟨⟨fun a => ⟨fun j u v => X (a,j,u,v), fun j w => Y (a,j,w), fun j z => Z (a,j,z),
    ?_,?_,on a⟩,?_⟩,
    fun a i => ⟨Sf i a, mem_powersetCard.mpr ⟨subset_univ _,hs i a⟩⟩,
    fun a i => ⟨Lf i a, mem_powersetCard.mpr ⟨subset_univ _,occupy_card _ _⟩⟩,
    fun a i => ⟨Rf i a, mem_powersetCard.mpr ⟨subset_univ _,occupy_card _ _⟩⟩,?_⟩
  · intro j k l u v w z
    exact noTriple_of_degree (X _).property.1 (Y _).property.1 (Z _).property.1
  · intro j k l u v w z hne
    rw [h]
    exact ite_eq_right fun H => hne (key _ _ _ _ _ _ _ _ _ _ H).2.2
  · intro a b c j k l u v w z hne
    dsimp only
    rw [h]
    exact ite_eq_right fun H => hne ⟨(key _ _ _ _ _ _ _ _ _ _ H).1,(key _ _ _ _ _ _ _ _ _ _ H).2.1⟩
  · exact fun _ _ _ _ _ _ _ _ _ _ => h _ _ _

theorem assigned (hn : 4*r ≤ p*b) (L : Layout p l P Q) (K : ℕ) :
    Nonempty (Family (K*(p*b)+8*r) (r*(K+2)) (P^K) (Q^K) ((blockCount b l r)^K)) := by
  obtain ⟨G,_⟩ := assigned_full hn L K
  exact ⟨G⟩

end SpechtRankSeparation.Bidir
