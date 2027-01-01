module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0173
public import OAI.Computability.BorderVNP.PlaneProof.S0180
public import OAI.Computability.BorderVNP.PlaneProof.S0199
public import OAI.Computability.QuantumFactoring.BitStackListMapWith
public import OAI.Computability.QuantumFactoring.BitStackListMapIdx
public import OAI.Computability.BorderVNP.PlaneProof.S0195
public import OAI.Computability.BorderVNP.PlaneProof.S0130
public import OAI.Computability.BorderVNP.PlaneProof.S0171
public import OAI.Computability.BorderVNP.PlaneProof.S0198
public import OAI.Computability.BorderVNP.PlaneProof.S0179
public import OAI.Computability.BorderVNP.PlaneProof.S0197
public import OAI.Computability.BorderVNP.PlaneProof.S0186

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellCQFListMapCost

/-! # Actual cost of the private cell compiler's environment-indexed list maps

The program builds a quoted argument from the common environment, the current index, and
the selected list entry. Its child cost is charged only on that particular argument.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B T : Type} (ea : A → List Bool) (eb : B → List Bool)

private abbrev mapEnvCode := prodCode ea (listCode eb)

private noncomputable abbrev mapIndex :=
  unaryToBits.comp (first unaryCode (mapEnvCode ea eb))

private noncomputable abbrev mapEnv := second unaryCode (mapEnvCode ea eb)

private noncomputable abbrev mapParam :=
  (first ea (listCode eb)).comp (mapEnv ea eb)

private noncomputable abbrev mapList :=
  (second ea (listCode eb)).comp (mapEnv ea eb)

private noncomputable abbrev mapGet (d : B) :=
  (listGet eb d).comp ((mapIndex ea eb).pair (mapList ea eb))

private noncomputable abbrev mapArg (d : B) :=
  (mapParam ea eb).pair (mapGet ea eb d)

private noncomputable abbrev mapIdxArg (d : B) :=
  (mapParam ea eb).pair ((mapIndex ea eb).pair (mapGet ea eb d))

private noncomputable abbrev mapInput (d : B) :=
  ((NativeAIG.Emission.listUnaryLength eb d).comp (second ea (listCode eb))).pair
    (identity (mapEnvCode ea eb))

private theorem map_arg_bounds (d : B) : ∃ K : ℕ, ∀ x : A × List B, ∀ i < x.2.length,
    (mapArg ea eb d).cost (i,x) ≤ K*((mapEnvCode ea eb x).length+1)^9 ∧
    (mapIdxArg ea eb d).cost (i,x) ≤ K*((mapEnvCode ea eb x).length+1)^9 := by
  let U := unaryToBits.bound.eval 1
  let G := (listGet eb d).bound.eval 1
  let K := 10^32 * (U + 4^9 * G + 1)
  refine ⟨K,fun x i hi => ?_⟩
  let s := (mapEnvCode ea eb x).length+1
  let r := s^9
  have hs : 0 < s := Nat.zero_lt_succ _
  have sr : s ≤ r := by simpa only [pow_one] using
    (Nat.pow_le_pow_right hs (show 1 ≤ 9 by decide))
  have s2 : s^2 ≤ r := Nat.pow_le_pow_right hs (by decide)
  have hbits : i.bits.length ≤ i := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hn := list_length_le_code eb x.2
  have henv : (mapEnvCode ea eb x).length = 2*(ea x.1).length + (listCode eb x.2).length + 1 := by
    simp only [mapEnvCode,prodCode,pairBits_length]
  have hi1 : i+1 ≤ s := by dsimp [s]; omega
  have hl : (listCode eb x.2).length+1 ≤ s := by dsimp [s]; omega
  have ha : (ea x.1).length+1 ≤ s := by dsimp [s]; omega
  have ht : (prodCode unaryCode (mapEnvCode ea eb) (i,x)).length+1 ≤ 4*s := by
    simp only [prodCode,pairBits_length,unaryCode,List.length_replicate]
    dsimp only [s] at hi1 ⊢
    omega
  have hb : (prodCode Nat.bits (listCode eb) (i,x.2)).length+1 ≤ 4*s := by
    simp only [prodCode,pairBits_length]; omega
  have hu := cost_unaryToBits i
  simp only [unaryCode,List.length_replicate] at hu
  have ui := hu.trans (Nat.mul_le_mul_left U ((Nat.pow_le_pow_left hi1 2).trans s2))
  have gi := (cost_listGet eb d (i,x.2)).trans
    (Nat.mul_le_mul_left G (Nat.pow_le_pow_left hb 9))
  rw [Nat.mul_pow] at gi
  have fi := cost_first unaryCode (mapEnvCode ea eb) (i,x)
  have ei := cost_second unaryCode (mapEnvCode ea eb) (i,x)
  have ax := cost_first ea (listCode eb) x
  have lx := cost_second ea (listCode eb) x
  have ci := cost_comp unaryToBits (first unaryCode (mapEnvCode ea eb)) (i,x)
  have ca := cost_comp (first ea (listCode eb)) (mapEnv ea eb) (i,x)
  have cl := cost_comp (second ea (listCode eb)) (mapEnv ea eb) (i,x)
  have cp := cost_pair (mapIndex ea eb) (mapList ea eb) (i,x)
  have cg := cost_comp (listGet eb d) ((mapIndex ea eb).pair (mapList ea eb)) (i,x)
  have cp' := cost_pair (mapIndex ea eb) (mapGet ea eb d) (i,x)
  have b := cost_pair (mapParam ea eb) (mapGet ea eb d) (i,x)
  have bi := cost_pair (mapParam ea eb) ((mapIndex ea eb).pair (mapGet ea eb d)) (i,x)
  change unaryToBits.cost i ≤ U*r at ui
  change (listGet eb d).cost (i,x.2) ≤ G*(4^9*r) at gi
  change (mapEnv ea eb).cost (i,x) ≤ _ at ei
  rw [Nat.mul_left_comm G (4^9) r] at gi
  change (mapIndex ea eb).cost (i,x) ≤ unaryToBits.cost i+(4*(unaryCode i).length+2)+_ at ci
  change (mapParam ea eb).cost (i,x) ≤ (first ea (listCode eb)).cost x+
    (4*(mapEnvCode ea eb x).length+2)+_ at ca
  change (mapList ea eb).cost (i,x) ≤ (second ea (listCode eb)).cost x+
    (4*(mapEnvCode ea eb x).length+2)+_ at cl
  change (mapGet ea eb d).cost (i,x) ≤ (listGet eb d).cost (i,x.2)+
    (4*(prodCode Nat.bits (listCode eb) (i,x.2)).length+2)+_ at cg
  change (first ea (listCode eb)).cost x ≤ 16*s at ax
  change (second ea (listCode eb)).cost x ≤ 64*s at lx
  change (mapArg ea eb d).cost (i,x) ≤ _ at b
  change (mapIdxArg ea eb d).cost (i,x) ≤ _ at bi
  change (mapArg ea eb d).cost (i,x) ≤ K*r ∧ (mapIdxArg ea eb d).cost (i,x) ≤ K*r
  have hr : 1 ≤ r := hs.trans_le sr
  have henv' : (mapEnvCode ea eb x).length+1 = s := rfl
  simp only [unaryCode,List.length_replicate] at ci
  simp only [K,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul] at *
  norm_num at gi ⊢
  omega

private theorem map_input_bounds (d : B) : ∃ K : ℕ, ∀ x : A × List B,
    (mapInput ea eb d).cost x ≤ K*((mapEnvCode ea eb x).length+1)^2 := by
  let U := (NativeAIG.Emission.listUnaryLength eb d).bound.eval 1
  refine ⟨10^12*(U+1),fun x => ?_⟩
  let s := (mapEnvCode ea eb x).length+1
  have hl : (listCode eb x.2).length+1 ≤ s := by simp only [s,mapEnvCode,prodCode,pairBits_length]; omega
  have su : s ≤ s^2 := by simpa only [pow_one] using
    (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (show 1 ≤ 2 by decide))
  have hu := (cost_listUnaryLength eb d x.2).trans
    (Nat.mul_le_mul_left U (Nat.pow_le_pow_left hl 2))
  have hp := cost_second ea (listCode eb) x
  have hc := cost_comp (NativeAIG.Emission.listUnaryLength eb d) (second ea (listCode eb)) x
  have hi := cost_identity (mapEnvCode ea eb) x
  have h := cost_pair ((NativeAIG.Emission.listUnaryLength eb d).comp (second ea (listCode eb)))
    (identity (mapEnvCode ea eb)) x
  change (mapInput ea eb d).cost x ≤ 10^9*(_+_+(mapEnvCode ea eb x).length+1) at h
  change (second ea (listCode eb)).cost x ≤ 64*s at hp
  change _ ≤ (NativeAIG.Emission.listUnaryLength eb d).cost x.2+(4*(listCode eb x.2).length+2)+_ at hc
  change (mapInput ea eb d).cost x ≤ 10^12*(U+1)*s^2
  have hs : 0 < s := Nat.zero_lt_succ _
  have hs' : (mapEnvCode ea eb x).length+1=s := rfl
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul]
  norm_num
  omega

/-- The tabulation wrapper charges the current argument preparation, the selected
child and the encoded table prefix. The constant depends only on the fixed
preparation code, result encoder and fallback value. -/
private theorem map_finish {D : Type} {ed : D → List Bool} {et : T → List Bool}
    {select : ℕ × (A × List B) → D} (arg : Procedure (prodCode unaryCode (mapEnvCode ea eb)) ed select)
    (d : B) (e : T) (H : ℕ)
    (hw : ∀ x : A × List B, ∀ i < x.2.length, (ed (select (i,x))).length ≤ 8*((mapEnvCode ea eb x).length+1))
    (hc : ∀ x : A × List B, ∀ i < x.2.length, arg.cost (i,x) ≤ H*((mapEnvCode ea eb x).length+1)^9) :
    ∃ K : ℕ, ∀ {f : D → T} (p : Procedure ed et f) (x : A × List B) {L C : ℕ},
    (∀ i < x.2.length, (et (f (select (i,x)))).length ≤ L) →
    (∀ i < x.2.length, p.cost (select (i,x)) ≤ C) →
    ((tabulate (f:=fun x i => f (select (i,x))) e (p.comp arg)).comp (mapInput ea eb d)).cost x ≤
      K*(x.2.length+1)*(C+((mapEnvCode ea eb x).length+1)^9+
        (tabSpan (mapEnvCode ea eb) x.2.length x L)^2+1) := by
  obtain ⟨I,hI⟩ := map_input_bounds ea eb d
  let M := 10^75*((listReverse et e).bound.eval 1+1)
  refine ⟨M*(H+35)+I+20,?_⟩
  intro f p x L C hL hC
  let s := (mapEnvCode ea eb x).length+1
  let n := x.2.length
  let span := tabSpan (mapEnvCode ea eb) n x L
  let V := C+s^9+span^2+1
  have hs : 0 < s := Nat.zero_lt_succ _
  have hsr : s ≤ s^9 := by simpa only [pow_one] using (Nat.pow_le_pow_right hs (show 1 ≤ 9 by decide))
  have hs2 : s^2 ≤ s^9 := Nat.pow_le_pow_right hs (by decide)
  have hn : n ≤ s := by
    have := list_length_le_code eb x.2
    simp only [n,s,mapEnvCode,prodCode,pairBits_length]; omega
  have hword : (prodCode unaryCode (mapEnvCode ea eb) (n,x)).length ≤ 4*s := by
    simp only [prodCode,pairBits_length,unaryCode,List.length_replicate]
    simp only [s,mapEnvCode,prodCode,pairBits_length] at hn ⊢; omega
  have hstep (i : ℕ) (hi : i < n) : (p.comp arg).cost (i,x) ≤ (H+34)*s^9+C := by
    have hp := cost_comp p arg (i,x)
    have hw' := hw x i hi
    have hc' := hc x i hi
    have hv := hC i hi
    change (ed (select (i,x))).length ≤ 8*s at hw'
    change arg.cost (i,x) ≤ H*s^9 at hc'
    rw [Nat.add_mul]
    omega
  have htab := cost_tabulate (f:=fun x i => f (select (i,x))) e (p.comp arg) n x hL hstep
  have hspan : (H+34)*s^9+C+span^2+1 ≤ (H+35)*V := by
    have hmono := Nat.mul_le_mul_left (H+34) (show s^9 ≤ V by dsimp [V]; omega)
    have hrest : C+span^2+1 ≤ V := by dsimp [V]; omega
    rw [show (H+35)*V=(H+34)*V+V by ring]
    omega
  have hb := htab.trans (Nat.mul_le_mul_left (M*(n+1)) hspan)
  let tab := tabulate (f:=fun x i => f (select (i,x))) e (p.comp arg)
  change tab.cost (n,x) ≤ M*(n+1)*((H+35)*V) at hb
  rw [show M*(n+1)*((H+35)*V)=(M*(H+35))*((n+1)*V) by ring] at hb
  have horig := cost_comp tab (mapInput ea eb d) x
  change (tab.comp (mapInput ea eb d)).cost x ≤ tab.cost (n,x)+
    (4*(prodCode unaryCode (mapEnvCode ea eb) (n,x)).length+2)+(mapInput ea eb d).cost x at horig
  have hVi : V ≤ (n+1)*V := by simpa using (Nat.mul_le_mul_right V (show 1 ≤ n+1 by omega))
  have hrV : s^9 ≤ V := by dsimp [V]; omega
  have him := (hI x).trans (Nat.mul_le_mul_left I ((hs2.trans hrV).trans hVi))
  change (tab.comp (mapInput ea eb d)).cost x ≤ (M*(H+35)+I+20)*(n+1)*V
  let Z := (n+1)*V
  rw [Nat.mul_assoc]
  change _ ≤ (M*(H+35)+I+20)*Z
  rw [Nat.add_mul (M*(H+35)+I) 20 Z, Nat.add_mul (M*(H+35)) I Z]
  change tab.cost (n,x) ≤ (M*(H+35))*Z at hb
  change (mapInput ea eb d).cost x ≤ I*Z at him
  change V ≤ Z at hVi
  omega

/-- Mapping a list with a common environment invokes the child once on each
actual list entry. A ninth power bounds indexed argument preparation, and a
quadratic term bounds manipulation of the partially constructed output table. -/
theorem cost_listMapWith (et : T → List Bool) (d : B) (e : T) :
    ∃ K : ℕ, ∀ {f : A → B → T} (p : Procedure (prodCode ea eb) et (fun y => f y.1 y.2))
      (x : A × List B) {L C : ℕ},
      (∀ b ∈ x.2, (et (f x.1 b)).length ≤ L) → (∀ b ∈ x.2, p.cost (x.1,b) ≤ C) →
      (listMapWith d e p).cost x ≤ K*(x.2.length+1)*
        (C+((prodCode ea (listCode eb) x).length+1)^9+
          (tabSpan (prodCode ea (listCode eb)) x.2.length x L)^2+1) := by
  obtain ⟨H,hH⟩ := map_arg_bounds ea eb d
  have hmem (x : A × List B) (i : ℕ) (hi : i < x.2.length) : (x.2.drop i).headD d ∈ x.2 := by
    rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem hi
  obtain ⟨K,hK⟩ := map_finish ea eb (et:=et) (mapArg ea eb d) d e H (by
    intro x i hi
    have := code_le_of_mem eb (hmem x i hi)
    change (prodCode ea eb (x.1,(x.2.drop i).headD d)).length ≤ _
    simp only [mapEnvCode,prodCode,pairBits_length]
    omega) (fun x i hi => (hH x i hi).1)
  refine ⟨K,?_⟩
  intro f p x L C hL hC
  unfold listMapWith
  rw [cost_congrFun]
  exact hK p x (fun i hi => hL _ (hmem x i hi)) (fun i hi => hC _ (hmem x i hi))

/-- The indexed list-map compiler passes the true binary position and the
corresponding encoded element to its child on each visited position. -/
theorem cost_listMapIdxWith (et : T → List Bool) (d : B) (e : T) :
    ∃ K : ℕ, ∀ {f : A → ℕ → B → T}
      (p : Procedure (prodCode ea (prodCode Nat.bits eb)) et (fun y => f y.1 y.2.1 y.2.2))
      (x : A × List B) {L C : ℕ},
      (∀ i : Fin x.2.length, (et (f x.1 i x.2[i])).length ≤ L) →
      (∀ i : Fin x.2.length, p.cost (x.1,i.val,x.2[i]) ≤ C) →
      (listMapIdxWith d e p).cost x ≤ K*(x.2.length+1)*
        (C+((prodCode ea (listCode eb) x).length+1)^9+
          (tabSpan (prodCode ea (listCode eb)) x.2.length x L)^2+1) := by
  obtain ⟨H,hH⟩ := map_arg_bounds ea eb d
  have hentry (x : A × List B) (i : ℕ) (hi : i < x.2.length) : (x.2.drop i).headD d = x.2[i] := by
    rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem hi,Option.getD_some]
  obtain ⟨K,hK⟩ := map_finish ea eb (et:=et) (mapIdxArg ea eb d) d e H (by
    intro x i hi
    have h := code_le_of_mem eb (List.getElem_mem hi)
    have hb : i.bits.length ≤ i := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
    have hn := list_length_le_code eb x.2
    change (prodCode ea (prodCode Nat.bits eb) (x.1,i,(x.2.drop i).headD d)).length ≤ _
    rw [hentry x i hi]
    simp only [mapEnvCode,prodCode,pairBits_length]
    omega) (fun x i hi => (hH x i hi).2)
  refine ⟨K,?_⟩
  intro f p x L C hL hC
  unfold listMapIdxWith
  rw [cost_congrFun]
  apply hK p x
  · intro i hi
    change (et (f x.1 i ((x.2.drop i).headD d))).length ≤ L
    rw [hentry x i hi]
    exact hL ⟨i,hi⟩
  · intro i hi
    change p.cost (x.1,i,(x.2.drop i).headD d) ≤ _
    rw [hentry x i hi]
    exact hC ⟨i,hi⟩

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  cost_listMapWith
  cost_listMapIdxWith)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryCapacity

/-! # Restricting adaptive histories to their physical capacity invariant

Taking a subtype of the child states lets the encoder bound its words only
on admissible packs. For any fixed tuple of admissible leaves, the restricted
and original trees contain exactly the same profile choices, with identical
output states after forgetting the proofs of the capacity invariant.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Capacity

open Shortening Shortening.Adaptive Packing

variable {k b : ℕ} {A : ℕ → Type*}

/-- The next physical state satisfies its bound for every term above bounded children. -/
def Closed (S : System k b A) (good : ∀ n, A n → Prop) : Prop :=
  ∀ j (hj : j < b) (c : Fin k → A j), (∀ i, good j (c i)) →
    ∀ u, good (j+1) ((S.choose j hj c).term u)

/-- Restrict only the states. Every local profile index, including multiplicities
of equal output states, is retained. -/
def restrict (S : System k b A) (good : ∀ n, A n → Prop) (closed : Closed S good) :
    System k b (fun n => {x // good n x}) where
  choose j hj c :=
    let old := S.choose j hj (fun i => (c i).val)
    ⟨old.Index,old.finite,fun u => ⟨old.term u,closed j hj _ (fun i => (c i).property) u⟩⟩

/-- Forget the capacity proofs on the original input leaves. -/
def eraseLeaves {X : Type*} {p : X → Prop} : (n : ℕ) → Leaves k {x // p x} n → Leaves k X n
  | 0, x => x.val
  | n+1, x => fun i => eraseLeaves n (x i)

/-- Admissible original leaves can be supplied directly to the restricted system. -/
def liftLeaves {X : Type*} {p : X → Prop} :
    (n : ℕ) → (x : Leaves k X n) → allLeaves p n x → Leaves k {x // p x} n
  | 0, x, h => ⟨x,h⟩
  | n+1, x, h => fun i => liftLeaves n (x i) (h i)

/-- Forgetting the capacity proofs recovers the supplied input tuple exactly. -/
theorem erase_lift {X : Type*} {p : X → Prop} (n : ℕ) (x : Leaves k X n) (h : allLeaves p n x) :
    eraseLeaves n (liftLeaves n x h) = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact funext fun i => ih (x i) (h i)

private def transport (S : System k b A) {j : ℕ} (hj : j < b)
    {c c' : Fin k → A j} (h : c = c') :
    (S.choose j hj c).Index ≃ (S.choose j hj c').Index :=
  h ▸ Equiv.refl _

private theorem term_transport (S : System k b A) {j : ℕ} (hj : j < b)
    {c c' : Fin k → A j} (h : c = c') (u : (S.choose j hj c).Index) :
    (S.choose j hj c').term (transport S hj h u) = (S.choose j hj c).term u := by
  subst c'
  rfl

/-- The restricted histories are in bijection with the original histories on these leaves.
Corresponding profiles retain exactly the same physical state at the root. -/
theorem history_equiv (S : System k b A) (good : ∀ n, A n → Prop) (closed : Closed S good)
    (n : ℕ) (hn : n ≤ b) (x : Leaves k {a // good 0 a} n) :
    ∃ E : ((restrict S good closed).histories n hn x).Index ≃
        (S.histories n hn (eraseLeaves n x)).Index,
      ∀ q, state n hn (eraseLeaves n x) (E q) =
        (state (S := restrict S good closed) n hn x q).val := by
  induction n with
  | zero => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | succ n ih =>
    let H := restrict S good closed
    have hj : n ≤ b := by omega
    have hl : n < b := by omega
    choose f hf using fun i : Fin k => ih hj (x i)
    let children := Equiv.piCongrRight f
    let old (p : ∀ i, (H.histories n hj (x i)).Index) :=
      fun i => (state (S := H) n hj (x i) (p i)).val
    let new (p : ∀ i, (S.histories n hj (eraseLeaves n (x i))).Index) :=
      fun i => state (S := S) n hj (eraseLeaves n (x i)) (p i)
    have childEq (p : ∀ i, (H.histories n hj (x i)).Index) : old p = new (children p) :=
      funext fun i => (hf i (p i)).symm
    let fiber (p : ∀ i, (H.histories n hj (x i)).Index) :=
      transport S hl (childEq p)
    let E := Equiv.sigmaCongr (β₁ := fun p => (S.choose n hl (old p)).Index) (β₂ := fun p => (S.choose n hl (new p)).Index) children fiber
    exact ⟨E,fun ⟨p,u⟩ => term_transport S hl (childEq p) u⟩

section Physical

open Crossing PackedHistoryCircuit.Physical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (good : ∀ n, A n → Prop) (closed : Closed F.system good)

/-- Run exactly the original placed program on the subtype of physically bounded states. -/
noncomputable def boundedProgram : Program (B := B) e
    (fun n (x : {a // good n a}) => view n x.val) where
  step i c := F.step i (fun a => (c a).val)
  advance i c q := ⟨F.advance i (fun a => (c a).val) q,
    closed i.val i.isLt _ (fun a => (c a).property) q⟩
  tensor i c q := F.tensor i (fun a => (c a).val) q
  length i c q := F.length i (fun a => (c a).val) q
  concentration i c q := F.concentration i (fun a => (c a).val) q

/-- The codec of the bounded physical program requires room only on admissible child tuples. -/
theorem boundedProgram_fits {w : ℕ → ℕ}
    (room : ∀ (i : Fin b) (c : Fin k → A i.val), (∀ a, good i.val (c a)) →
      ∀ s, matchedBlocks F i c s < 2^w i.val) : Fits (boundedProgram F good closed) w :=
  fun i c s => room i _ (fun a => (c a).property) s

/-- Applying the physical state restriction preserves every branch of the genuine
tensor expansion on the original leaf tuple, including its entire root state. -/
theorem boundedProgram_history_equiv (n : ℕ) (hn : n ≤ b) (x : Leaves k {a // good 0 a} n) :
    let R := (boundedProgram F good closed).system
    ∃ E : (R.histories n hn x).Index ≃ (F.system.histories n hn (eraseLeaves n x)).Index,
      ∀ q, state (S := F.system) n hn (eraseLeaves n x) (E q) =
        (state (S := R) n hn x q).val :=
  history_equiv F.system good closed n hn x

end Physical
end PackedHistoryCircuit.Capacity

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankInstalledAddresses

/-! # Certified physical addresses in the installed packet program

The returned site offset and cable starts are the addresses actually read
by the private checker in the sewn pack's owning cell. The proof uses the
same shared/private or crossing/supplied selection as the concrete address
circuit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep ParseBatchSort VPVNP.VerifierNetwork
open CellAddressCircuit CellAddressPhysical CellAddresses

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev L := (output e p bin perm positive first q).layout

variable {n s k u C d h w : ℕ} (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k)
variable (seed : S ↪ Fin n) (portID : P ↪ Fin u)
variable (cell : (L e p bin perm positive first q).Site → Fin C)
variable (aux : (L e p bin perm positive first q).Site → ℕ)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (ids : Frame σ (Fin (siteCapacity e s n) × Fin w))
variable {x : σ → Bool}
variable (rep : Represents (L e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
  (outputRows e p bin perm positive first q oldEdge seed) portID F x)
variable (fit : ∀ c, let N := L e p bin perm positive first q
  guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include rep fit in
/-- The geometry packet carries the absolute start of the owning site's auxiliary slab. -/
theorem installed_site_value (a : S) (v : TemplateSite e) :
    let N := L e p bin perm positive first q
    let t : N.Site := .inr ⟨a,v⟩
    value (fun j => (install e seed s k counts (CellAddressViews.frame F) ids).eval x (a,.inr ⟨v,none⟩,j)) =
      siteBase N cell (cell t) (siteRows e p oldSite seed) aux ⟨t,rfl⟩ := by
  rw [install_value]
  change value (fun j => (CellAddressViews.frame F).eval x (.inr (.inl (siteSlot e s (seed a) v)),j)) = _
  rw [siteSlot_actual e p oldSite seed]
  exact CellAddressViews.site_value _ _ _ _ _ _ F rep fit _

include rep fit in
/-- The chosen source/destination reference gives the canonical word start inside its
own cell, both for shared internal cables and for nonlocal supplied cables. -/
theorem installed_endpoint_value (a : S) (v : TemplateSite e) (r : Bases e v) (edge : TemplateEdge e)
    (src : Bool) (hr : reference e v r = some (edge,src)) :
    let N := L e p bin perm positive first q
    let z : N.Edge := .inr (.inr ⟨a,edge⟩)
    let edgeID := outputRows e p bin perm positive first q oldEdge seed
    value (fun j => (install e seed s k counts (CellAddressViews.frame F) ids).eval x (a,.inr ⟨v,some (some r)⟩,j)) =
      if src then wireBase N cell (cell (N.src z)) edgeID portID aux ⟨N.src z,rfl⟩ ⟨z,.inl rfl⟩
      else wireBase N cell (cell (N.dst z)) edgeID portID aux ⟨N.dst z,rfl⟩ ⟨z,.inr rfl⟩ := by
  rw [install_value]
  cases src
  · simp only [rawWord,hr]
    change value (fun j => (CellAddressViews.frame F).eval x (.inl (.inl (.inr (edgeSlot e k (seed a) edge))),j)) = _
    rw [edgeSlot_actual e p bin perm positive first q oldEdge seed]
    exact CellAddressViews.dest_value _ _ _ _ _ _ F rep fit _
  · simp only [rawWord,hr]
    change value (fun j => (CellAddressViews.frame F).eval x (.inl (.inl (.inl (edgeSlot e k (seed a) edge))),j)) = _
    rw [edgeSlot_actual e p bin perm positive first q oldEdge seed]
    exact CellAddressViews.source_value _ _ _ _ _ _ F rep fit _

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankProfileRowSize

/-! # Public scalar field count per site template

The alphabet size is fixed by the paid crossing identity before the input length
is selected. The number of scalars in a single origin or terminal row therefore
has a uniform bound independent of the values loaded from the physical header.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Relocation preserves the number of source scalars in every wiring record. -/
@[simp] theorem Record.packet_length_shift (r : Record) (off : ℕ) :
    (Packet.record (r.shift off)).length = (Packet.record r).length := by
  cases r with
  | profile c p w hs rs => simp only [shift,Packet.record_profile_length,List.length_map]
  | zero | equal | box => rfl

end CellSparse

namespace Packing.BankCircuit

open CellSparse Crossing.Profile.Cell

/-- One source profile plus one scalar-field-bounded equality or zero pin per spoke. -/
theorem originList_row_size {D A : ℕ} (b : ℕ) (w : Header D A → ℕ) (first : Fin D × Bool) :
    ∀ r ∈ originList b w first, (Packet.record r).length ≤ 16*(A+1) := by
  simp only [originList,originRecords,List.forall_mem_append,List.forall_mem_cons,allRows,List.forall_mem_ofFn_iff,
    Packet.record_profile_length,List.length_ofFn,List.length_nil,Nat.mul_zero,Nat.add_zero]
  refine ⟨⟨by omega,fun _ => ?_⟩,fun _ => ?_⟩
  · change 9 ≤ _; omega
  · change 6 ≤ _; omega

/-- A terminal carries one route and one advertised multiplicity per fixed alphabet symbol. -/
theorem terminalList_row_size {D A : ℕ} (b : ℕ) (w : Header D A → ℕ) :
    ∀ r ∈ terminalList b w, (Packet.record r).length ≤ 16*(A+1) := by
  simp only [terminalList,terminalRecord,Crossing.Profile.Cell.routes,List.forall_mem_cons,allRows,
    List.forall_mem_ofFn_iff,Packet.record_profile_length,List.length_ofFn]
  exact ⟨by omega,fun _ => show 6 ≤ 16*(A+1) by omega⟩

end Packing.BankCircuit

namespace Packing.BankPacket

open CellSparse BankCircuit

/-- The bound holds for each actual emitted and relocated physical origin row. -/
theorem origin_read_row_size {D A : ℕ} (b : ℕ) (x : SiteInput D A → ℕ) (first : Fin D × Bool) :
    ∀ r ∈ (origin (A := A) b first).map (RecordCode.read x), (Packet.record r).length ≤ 16*(A+1) := by
  rw [origin_read,List.forall_mem_append,List.forall_mem_map]
  simp only [Record.packet_length_shift,allRows,List.forall_mem_ofFn_iff]
  exact ⟨originList_row_size _ _ _,fun _ => show 9 ≤ 16*(A+1) by omega⟩

/-- Each actual terminal row satisfies the same bound after its address shifts and ties. -/
theorem terminal_read_row_size {D A : ℕ} (b : ℕ) (x : SiteInput D A → ℕ) :
    ∀ r ∈ (terminal (D := D) (A := A) b).map (RecordCode.read x), (Packet.record r).length ≤ 16*(A+1) := by
  rw [terminal_read,List.forall_mem_append,List.forall_mem_map]
  simp only [Record.packet_length_shift,List.forall_mem_cons,List.forall_mem_ofFn_iff]
  exact ⟨terminalList_row_size _ _, show 9 ≤ 16*(A+1) by omega, fun _ => show 9 ≤ 16*(A+1) by omega⟩

end Packing.BankPacket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedPaidBoxWordLimit

/-! # A fixed public word bound for each paid box of a crossing identity -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.BoxRoster

open Crossing CellSparse CellPacketGeometry
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Maximum encoded length of a single known paid box. One word counts its
factor and the next three describe the truth table before its lanes and entries. -/
noncomputable def paidWordLimit : ℕ :=
  Finset.univ.sup fun a : Fin e.count => Finset.univ.sup fun v : (e.net a).Site =>
    (3 + PaidBox.arity e a v + 2^PaidBox.arity e a v) + 1

/-- The complete public one-copy factor stream obeys the fixed identity's
word bound for every numbering of its scalar table entries. -/
theorem paidBoxWords_le {Orig : Type} (number : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) :
    (SiteWords.boxWords (Orig := Orig) [Sum.inl [PaidBox.tableFactor e number a v]]).length ≤ paidWordLimit e := by
  simp only [SiteWords.boxWords,List.map_cons,List.map_nil,Packet.Source.boxPart,List.flatMap_cons,
    Packet.Source.Part.publicBuffer,List.flatMap_nil,List.append_nil,Packet.fieldList,List.length_cons,
    BankCharges.factor_length]
  exact (Finset.le_sup (s := Finset.univ)
    (f := fun z : (e.net a).Site => (3 + PaidBox.arity e a z + 2^PaidBox.arity e a z) + 1)
    (Finset.mem_univ v)).trans (Finset.le_sup (s := Finset.univ)
      (f := fun b : Fin e.count => Finset.univ.sup fun z : (e.net b).Site =>
        (3 + PaidBox.arity e b z + 2^PaidBox.arity e b z) + 1) (Finset.mem_univ a))

end Packing.Inherited.BoxRoster

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFreePassing

/-! # Passing assignments are independent of unused receiver lanes

A port group supplies only its injected fine lanes to the original box.
Thus changing the other entries of its buffer preserves the pass check,
each unary use bit, and each local scalar multiplicity on an individual
fully assigned path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing CellEntries BorderVNP.Cube Physical
open scoped Classical BigOperators

variable {D B n d b h K s : ℕ} {P A Team Param Gadget : Type}
    [Fintype Team] [Fintype Param]
    {N : Network D P (fun _ => 1)}
    (width : A → ℕ) (lane : P ↪ (a : A) × Fin (width a)) (owner : A → N.Site)
    (aligned : ∀ p, owner (lane p).1 = N.attach p)
    (t : Tracked Team Param Gadget B N)
    (x y : Ports width) (agree : ∀ p, x (lane p).1 (lane p).2 = y (lane p).1 (lane p).2)

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1500
include agree

local notation "G" => N.packExternal width owner
local notation "tg" => t.packExternal width lane owner aligned

omit [Fintype Team] [Fintype Param] in
private theorem external_read {T : Type*} (f : N.Tables T) (v : N.Site)
    (a : Ports (fun j : {e : N.Edge // N.src e = v ∨ N.dst e = v} => N.width j.val)) :
    N.externalTables width lane owner aligned f v a (fun p => x p.val) =
      N.externalTables width lane owner aligned f v a (fun p => y p.val) := by
  unfold Network.externalTables
  apply congrArg (f v a)
  funext p j
  exact agree p.val

variable (packet : PacketPlacement (D := D) (P := A) (bits := width) Team n d b h K (N.packExternal width owner)) (pos : TableEntry n b h K s → Gadget)

/-- On the packed external input words the identity on all path bits
gives a bijection of the native and canonical passing assignments. -/
noncomputable def groupedPassingEquiv : packet.Passing (tg) x pos ≃ packet.Passing (tg) y pos :=
  Physical.inputPassingEquiv (N := (G)) (tg) packet pos x y (external_read (N := N) width lane owner aligned x y agree t.tags)

/-- The original power selections and all scalar counts of the path agree
after changing its unused grouped lanes. -/
theorem grouped_passing_tally (a : packet.Passing (tg) x pos) :
    packet.tally (tg) y pos (groupedPassingEquiv (N := N) width lane owner aligned t x y agree packet pos a) =
      packet.tally (tg) x pos a :=
  Physical.inputPassingEquiv_tally (N := (G)) (tg) packet pos x y
    (external_read (N := N) width lane owner aligned x y agree t.tags)
    (external_read (N := N) width lane owner aligned x y agree t.words.selected) a

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end
