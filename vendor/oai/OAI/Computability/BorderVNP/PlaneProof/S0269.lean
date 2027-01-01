module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0256
public import OAI.Computability.BorderVNP.PlaneProof.S0257
public import OAI.Computability.BorderVNP.PlaneProof.S0208
public import OAI.Computability.BorderVNP.PlaneProof.S0089
public import OAI.Computability.BorderVNP.PlaneProof.S0248
public import OAI.Computability.BorderVNP.PlaneProof.S0046
public import OAI.Computability.BorderVNP.PlaneProof.S0258
public import OAI.Computability.BorderVNP.PlaneProof.S0249
public import OAI.Computability.BorderVNP.PlaneProof.S0108

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedParallelOrder

/-! # Site-local incidence order in a parallel pack

A copy receives one rectangular block of public cable rows and one block of
external port rows. Its site's internal cables, source ends, destination ends
and exterior ports retain their individual order within each of the four
blocks. Thus the original compressed input addresses can be reused.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Parallel

open Crossing Shortening PublicParallel CellAddresses
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0040 (endRow)
open scoped Classical

variable {copies D M np : ℕ} {P : Type} {bits : P → ℕ} (N : Fin copies → Network D P bits)
    (rows : ∀ i, (N i).Edge ↪ Fin M) (portID : P ↪ Fin np) (i : Fin copies) (v : (N i).Site)

/-- Row-major public port slots in a disjoint union, in child then port order. -/
def portRows (copies : ℕ) (p : P ↪ Fin np) : Fin copies × P ↪ Fin (copies*np) :=
  ((Function.Embedding.refl (Fin copies)).prodMap p).trans finProdFinEquiv.toEmbedding

private abbrev union := Network.parallel N

private noncomputable def fiber {I : Type} {X : I → Type*} (i : I)
    (localPred : X i → Prop) (globalPred : (Σ j,X j) → Prop)
    (iff' : ∀ x, localPred x ↔ globalPred ⟨i,x⟩)
    (tag : ∀ z, globalPred z → z.1 = i) :
    {x // localPred x} ≃ {z // globalPred z} :=
  Equiv.ofBijective (fun x => ⟨⟨i,x.val⟩,(iff' x.val).1 x.property⟩) ⟨by
    intro x y eq
    exact Subtype.ext (Sigma.mk.inj_iff.mp (congrArg Subtype.val eq) |>.2 |> eq_of_heq), by
    rintro ⟨⟨j,x⟩,hx⟩
    obtain rfl := tag ⟨j,x⟩ hx
    exact ⟨⟨x,(iff' x).2 hx⟩,rfl⟩⟩

/-- Each incident cable at the global copy-site is a cable of that copy. -/
noncomputable def incident : Incident (N i) v ≃ Incident (union N) ⟨i,v⟩ :=
  fiber (X := fun j => (N j).Edge) i (fun e => (N i).src e = v ∨ (N i).dst e = v)
    (fun z => (union N).src z = ⟨i,v⟩ ∨ (union N).dst z = ⟨i,v⟩)
    (fun e => by simp only [union,Network.parallel,Sigma.mk.inj_iff,heq_eq_eq,true_and])
    (fun _ h => h.elim (congrArg Sigma.fst) (congrArg Sigma.fst))

private noncomputable def loops : (N i).InsideEdge id v ≃ (union N).InsideEdge id ⟨i,v⟩ :=
  fiber (X := fun j => (N j).Edge) i (fun e => (N i).src e = v ∧ (N i).dst e = v)
    (fun z => (union N).src z = ⟨i,v⟩ ∧ (union N).dst z = ⟨i,v⟩)
    (fun e => by simp only [union,Network.parallel,Sigma.mk.inj_iff,heq_eq_eq,true_and])
    (fun _ h => congrArg Sigma.fst h.1)

private def boundaryIncident {Q : Type} {widths : Q → ℕ} (L : Network D Q widths) (u : L.Site) :
    Boundary L id u ≃ {z : Incident L u // L.src z.val ≠ L.dst z.val} where
  toFun e := ⟨⟨e.val.val,e.property⟩,e.val.property⟩
  invFun z := ⟨⟨z.val.val,z.property⟩,z.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def boundary : Boundary (N i) id v ≃ Boundary (union N) id ⟨i,v⟩ :=
  (boundaryIncident (N i) v).trans (((incident N i v).subtypeEquiv (fun z => by
    change ((N i).src z.val ≠ (N i).dst z.val) ↔ (Sigma.mk i ((N i).src z.val) : Σ j,(N j).Site) ≠ ⟨i,(N i).dst z.val⟩
    exact ⟨fun h he => h (eq_of_heq (Sigma.mk.inj_iff.mp he).2), fun h he => h (congrArg (Sigma.mk i) he)⟩)).trans (boundaryIncident (union N) ⟨i,v⟩).symm)

/-- Every global exterior port at the copy-site is one of its original exterior ports. -/
noncomputable def attached : Attached (N i) v ≃ Attached (union N) ⟨i,v⟩ :=
  Equiv.ofBijective (fun u => ⟨(i,u.val),congrArg (Sigma.mk i) u.property⟩) ⟨by
    intro x y h
    exact Subtype.ext (congrArg Prod.snd (congrArg Subtype.val h)), by
    rintro ⟨⟨j,p⟩,hp⟩
    obtain rfl : j=i := congrArg Sigma.fst hp
    exact ⟨⟨p,by simpa [union,Network.parallel] using hp⟩,rfl⟩⟩

private noncomputable def supplied : Supplied (N i) id v ≃ Supplied (union N) id ⟨i,v⟩ :=
  Equiv.sumCongr (boundary N i v) (attached N i v)

private theorem supplyWidth (u : Supplied (N i) id v) :
    suppliedWidth (union N) id ⟨i,v⟩ (supplied N i v u) = suppliedWidth (N i) id v u := by cases u <;> rfl

private theorem guessed : guessedSize (union N) id ⟨i,v⟩ = guessedSize (N i) id v := by
  unfold guessedSize
  rw [← (loops N i v).sum_comp]
  rfl

variable [Fintype P]

/-- Parallel composition retains the child's full virtual-site bit capacity. -/
theorem incoming_eq : incoming (Network.parallel N) ⟨i,v⟩ = incoming (N i) v := by
  unfold incoming
  rw [guessed N i v]
  congr 1
  unfold suppliedSize
  rw [← (supplied N i v).sum_comp]
  exact Finset.sum_congr rfl (fun z _ => supplyWidth N i v z)

private theorem flat_lt {m : ℕ} (a b : Fin m) : flat i a < flat i b ↔ a < b := by
  simp only [Fin.lt_def,flat_val,Nat.add_lt_add_iff_right]

private theorem sum_lt {a b c d : ℕ} (f : Fin a → Fin c) (g : Fin b → Fin d)
    (hf : ∀ x y, f x < f y ↔ x < y) (hg : ∀ x y, g x < g y ↔ x < y)
    (x y : Fin a ⊕ Fin b) :
    finSumFinEquiv (Sum.map f g x) < finSumFinEquiv (Sum.map f g y) ↔ finSumFinEquiv x < finSumFinEquiv y := by
  rcases x with x|x <;> rcases y with y|y
  · exact hf x y
  · change (f x).val < c+(g y).val ↔ x.val < a+y.val
    exact iff_of_true ((f x).isLt.trans_le (Nat.le_add_right _ _)) (x.isLt.trans_le (Nat.le_add_right _ _))
  · change c+(g x).val < (f y).val ↔ a+x.val < y.val
    exact iff_of_false (not_lt_of_ge ((f y).isLt.le.trans (Nat.le_add_right _ _))) (not_lt_of_ge (y.isLt.le.trans (Nat.le_add_right _ _)))
  · change c+(g x).val < c+(g y).val ↔ a+x.val < a+y.val
    rw [Nat.add_lt_add_iff_left,Nat.add_lt_add_iff_left]
    exact hg x y

private def endpointLift (i : Fin copies) : Fin (M+M) → Fin (copies*M+copies*M) :=
  fun r => finSumFinEquiv (Sum.map (flat i) (flat i) (finSumFinEquiv.symm r))

private theorem endpoint_lt (x y : Fin (M+M)) :
    endpointLift i x < endpointLift i y ↔ x < y := by
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y,rfl⟩ := finSumFinEquiv.surjective y
  simp only [endpointLift,Equiv.symm_apply_apply]
  exact sum_lt _ _ (flat_lt i) (flat_lt i) x y

private noncomputable def key {Q : Type} {widths : Q → ℕ} (L : Network D Q widths)
    (c : L.Site) (edge : L.Edge ↪ Fin M) (port : Q ↪ Fin np) : Supplied L id c → Fin (M+M) ⊕ Fin np :=
  Sum.elim (fun e => .inl (finSumFinEquiv (endRow L id c edge e))) (fun p => .inr (port p.val))

omit [Fintype P] in
private theorem key_eq (u : Supplied (N i) id v) :
    key (union N) ⟨i,v⟩ (parallelName rows) (portRows copies portID) (supplied N i v u) =
      Sum.map (endpointLift i) (flat i) (key (N i) v (rows i) portID u) := by
  rcases u with e|p
  · have hrow : endRow (union N) id ⟨i,v⟩ (parallelName rows) (boundary N i v e) =
        Sum.map (flat i) (flat i) (endRow (N i) id v (rows i) e) := by
      by_cases hs : (N i).src e.val.val = v
      · have hg : (union N).src (boundary N i v e).val.val = ⟨i,v⟩ := congrArg (Sigma.mk i) hs
        change (if (union N).src (boundary N i v e).val.val = ⟨i,v⟩ then Sum.inl _ else Sum.inr _) =
          Sum.map _ _ (if (N i).src e.val.val = v then Sum.inl _ else Sum.inr _)
        rw [ite_eq_left hg,ite_eq_left hs]
        rfl
      · have hg : (union N).src (boundary N i v e).val.val ≠ ⟨i,v⟩ :=
          fun h => hs (Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq)
        simp only [endRow,Function.Embedding.coeFn_mk,id_eq,hg,hs,ite_false,Sum.map_inr]
        rfl
    change Sum.inl (finSumFinEquiv (endRow _ _ _ _ _)) = Sum.inl (endpointLift i (finSumFinEquiv _))
    rw [hrow]
    simp only [endpointLift,Equiv.symm_apply_apply]
  · rfl

omit [Fintype P] in
private theorem supply_lt (x y : Supplied (N i) id v) :
    suppliedRow (union N) id ⟨i,v⟩ (parallelName rows) (portRows copies portID) (supplied N i v x) <
      suppliedRow (union N) id ⟨i,v⟩ (parallelName rows) (portRows copies portID) (supplied N i v y) ↔
    suppliedRow (N i) id v (rows i) portID x < suppliedRow (N i) id v (rows i) portID y := by
  have keyVal {Q : Type} {widths : Q → ℕ} {M' n' : ℕ} (L : Network D Q widths) (c : L.Site)
      (r : L.Edge ↪ Fin M') (p : Q ↪ Fin n') (z : Supplied L id c) :
      suppliedRow L id c r p z = (finSumFinEquiv (key L c r p z)).val := by cases z <;> rfl
  let l := key (N i) v (rows i) portID
  have hg (t : Supplied (N i) id v) :
      suppliedRow (union N) id ⟨i,v⟩ (parallelName rows) (portRows copies portID) (supplied N i v t) =
      (finSumFinEquiv (Sum.map (endpointLift i) (flat i) (l t))).val :=
    (keyVal (union N) _ _ _ (supplied N i v t)).trans (congrArg (fun r => (finSumFinEquiv r).val) (key_eq N rows portID i v t))
  exact Iff.trans (Iff.of_eq (congrArg₂ (fun a b : ℕ => a < b) (hg x) (hg y))) ((sum_lt _ _ (endpoint_lt i) (flat_lt i) (l x) (l y)).trans
    (Iff.of_eq (congrArg₂ (fun a b : ℕ => a < b) (keyVal (N i) v (rows i) portID x).symm (keyVal (N i) v (rows i) portID y).symm)))

private theorem start_eq {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (a : A ↪ ℕ) (b : B ↪ ℕ)
    (wa : A → ℕ) (wb : B → ℕ) (lt : ∀ x y, b (e x) < b (e y) ↔ a x < a y)
    (width : ∀ x, wb (e x) = wa x) (x : A) :
    CellSlabs.start b wb (e x) = CellSlabs.start a wa x := by
  unfold CellSlabs.start
  rw [←e.sum_comp]
  exact Finset.sum_congr rfl (fun y _ => by simp only [lt,width])

private theorem supply_start (u : Supplied (N i) id v) :
    CellSlabs.start (suppliedRow (union N) id ⟨i,v⟩ (parallelName rows) (portRows copies portID))
      (suppliedWidth (union N) id ⟨i,v⟩) (supplied N i v u) =
    CellSlabs.start (suppliedRow (N i) id v (rows i) portID) (suppliedWidth (N i) id v) u :=
  start_eq (supplied N i v) _ _ _ _ (supply_lt N rows portID i v) (supplyWidth N i v) u

omit [Fintype P] in
private theorem ext_base :
    externalBase (union N) id ⟨i,v⟩ (fun _ => 0) = externalBase (N i) id v (fun _ => 0) := by
  simp only [externalBase,siteSize,Finset.sum_const_zero,Nat.add_zero,guessed N i v]

/-- The full local address of a shared loop or supplied endpoint in the parallel pack. -/
theorem wireStart_eq (z : Incident (N i) v) :
    wireStart (Network.parallel N) (parallelName rows) (portRows copies portID) ⟨i,v⟩ (incident N i v z) =
    wireStart (N i) (rows i) portID v z := by
  unfold wireStart wireBase
  by_cases h : (N i).src z.val = (N i).dst z.val
  · have h' : id ((union N).src (incident N i v z).val) = id ((union N).dst (incident N i v z).val) :=
      congrArg (Sigma.mk i) h
    rw [dite_eq_left h',dite_eq_left (show id ((N i).src z.val) = id ((N i).dst z.val) from h)]
    have both : (N i).src z.val = v ∧ (N i).dst z.val = v := by rcases z.property with hv|hv <;> simp_all
    exact start_eq (loops N i v) _ _ _ _ (fun x y => flat_lt i (rows i x.val) (rows i y.val))
      (fun _ => rfl) ⟨z.val,both⟩
  · have h' : id ((union N).src (incident N i v z).val) ≠ id ((union N).dst (incident N i v z).val) :=
      fun eqn => h (Sigma.mk.inj_iff.mp eqn |>.2 |> eq_of_heq)
    rw [dite_eq_right h',dite_eq_right (show id ((N i).src z.val) ≠ id ((N i).dst z.val) from h),ext_base N i v]
    exact congrArg (_ + ·) (supply_start N rows portID i v (.inl ⟨⟨z.val,h⟩,z.property⟩))

/-- The full local address of a supplied argument port in the parallel pack. -/
theorem portStart_eq (u : Attached (N i) v) :
    portStart (Network.parallel N) (parallelName rows) (portRows copies portID) ⟨i,v⟩ (attached N i v u) =
    portStart (N i) (rows i) portID v u := by
  unfold portStart portBase
  rw [ext_base N i v]
  exact congrArg (_ + ·) (supply_start N rows portID i v (.inr u))

end Packing.Inherited.Parallel

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAEvalClock

/-! # Applying the team clock to the linked native passes

The core runs in the explicitly checked routing allowance. Public descriptors
are charged at the public-work scale plus the label/owner tables; local packet,
cell and entry work is charged at the exterior scale times a fixed polynomial
in the address length. The resulting cap has one threshold independent of
the batch size and of the contents of the directories.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open Filter TeamScales

/-- Public descriptor/geometry work at the chosen alphabet size. -/
noncomputable def publicWork (a : ℕ) (α : ℝ) (r n R : ℕ) : ℝ :=
  r*(n:ℝ)^(19/20:ℝ) + ((Routing.labelCount a α n:ℝ)+R)^10

/-- Per-team individual bit work and the finite-dimensional tables, with
their polynomial word-length overhead as in (8.3). -/
noncomputable def localWork (a D : ℕ) (α ξ : ℝ) (r n R : ℕ) : ℝ :=
  ((exterior ξ r n:ℝ) + ((Routing.labelCount a α n:ℝ)+R)^10) * (logWidth r n:ℝ)^D

/-- Once the public record and local bit counts of an evaluator have been
bounded at their respective scales, its measured core and both kinds of work
fit the actual rounded tick limit, uniformly over the stretched-exponential
range of processors. -/
theorem eventually_eval_clock (a D : ℕ) (ha : 1 ≤ a) {α ξ : ℝ} (hα : 0 ≤ α)
    (small : α*(a:ℝ)<1/10^6) (hξ : 0 < ξ) (hξ' : ξ<1/25) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∀ᶠ n : ℕ in atTop, ∀ r R N core publicSteps localSteps : ℕ, 1 ≤ r → 1 ≤ R →
        (r:ℝ) ≤ 2^((n:ℝ)^ω) → (R:ℝ) ≤ (n:ℝ)^(2*α) →
        core ≤ 2048*(exterior ξ r n+(R+1)^3+N+r+1) →
        (N:ℝ) ≤ A*publicWork a α r n R →
        (publicSteps:ℝ) ≤ B*publicWork a α r n R →
        (localSteps:ℝ) ≤ B*localWork a D α ξ r n R →
        core+publicSteps+localSteps ≤ ticks ξ r n := by
  obtain ⟨ω,hω,rate⟩ := Routing.eventually_team_ticks a D ha hα small hξ hξ'
  refine ⟨ω,hω,?_⟩
  intro A B hA hB
  let C := 2048*(11+A)+2*B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  filter_upwards [rate C hC,eventually_ge_atTop 1] with n bound hn
  intro r R N core pubN locN hr hR batch teams hcore hrows hp hl
  let X : ℝ := exterior ξ r n
  let z : ℝ := Routing.labelCount a α n
  let g : ℝ := (z+R)^10
  let b : ℝ := r*(n:ℝ)^(19/20:ℝ)
  let p : ℝ := (logWidth r n:ℝ)^D
  let E : ℝ := b+(X+g)*p
  have npos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rpos : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have Rpos : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have zpos : 0 ≤ z := by dsimp [z]; positivity
  have Xpos : 0 ≤ X := by dsimp [X]; positivity
  have gpos : 0 ≤ g := by dsimp [g]; positivity
  have bR : (r:ℝ) ≤ b := by
    exact (mul_one (r:ℝ)) ▸ mul_le_mul_of_nonneg_left (Real.one_le_rpow npos (by norm_num : 0 ≤ (19/20:ℝ))) (by positivity)
  have ppos : 1 ≤ p := by
    apply one_le_pow₀
    exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1
  have gX : X+g ≤ (X+g)*p := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ppos (show 0 ≤ X+g by positivity)
  have bpos := rpos.trans bR
  have rb : (r:ℝ) ≤ E := by dsimp [E]; linarith
  have one : 1 ≤ E := rpos.trans rb
  have xb : X ≤ E := by dsimp [E]; linarith
  have gb : g ≤ E := by dsimp [E]; linarith
  have cubes : ((R:ℝ)+1)^3 ≤ 8*g := by
    have c : (R:ℝ)+1 ≤ 2*(z+R) := by linarith
    have a := pow_le_pow_left₀ (by positivity) c 3
    have hi := pow_le_pow_right₀ (show 1 ≤ z+(R:ℝ) by linarith) (show 3 ≤ 10 by decide)
    dsimp [g]
    nlinarith only [a,hi]
  have publicLe : publicWork a α r n R ≤ E := by change b+g ≤ b+(X+g)*p; linarith
  have localLe : localWork a D α ξ r n R ≤ E := by change (X+g)*p ≤ b+(X+g)*p; linarith
  have nr := hrows.trans (mul_le_mul_of_nonneg_left publicLe hA)
  have pp := hp.trans (mul_le_mul_of_nonneg_left publicLe hB)
  have ll := hl.trans (mul_le_mul_of_nonneg_left localLe hB)
  have hc : (core:ℝ) ≤ 2048*(X+((R:ℝ)+1)^3+N+r+1) := by dsimp [X]; exact_mod_cast hcore
  have finish := bound r R hr batch teams
  change C*E < (r:ℝ)*(n:ℝ)^(1-ξ/2) at finish
  apply Nat.le_floor
  push_cast
  apply le_trans _ finish.le
  dsimp only [C]
  linarith only [hc,xb,cubes,gb,nr,rb,one,pp,ll]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometrySchema

/-! # Physical row numbering and wiring of both geometry sort inputs

The shared source frame supplies per-word cell and payload pins, a current cell key
for each chunk and the ordinary geometry operand pins. The fixed pin map inserts
all public markers and padding, fans each chunk key to its three adjacent raw rows,
and preserves the numerical geometry operands used by private-slot descriptors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open VPVNP.VerifierNetwork PackedHistogram ParseBatchSort ParseBatchCounts Packing.Word

/-- Live source fields before inserting sort markers and power-of-two padding. -/
abbrev Pins (N M k w : ℕ) (E : Type*) :=
  (Fin N × (Fin k ⊕ Fin w)) ⊕ ((Fin M × Fin k) ⊕ ((E × Fin w) ⊕ Unit))

/-- Fixed raw ordering of the three fields of all source descriptors. -/
def coords (M : ℕ) : List (Fin M × Fin 3) :=
  (List.finRange M).flatMap fun i => [(i,0),(i,1),(i,2)]

/-- Exactly three sortable scalar words per chunk. -/
theorem coords_length (M : ℕ) : (coords M).length = 3*M := by
  have h (xs : List (Fin M)) :
      (xs.flatMap fun i => ([(i,0),(i,1),(i,2)] : List (Fin M × Fin 3))).length = 3*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.length_cons,ih]; omega
  simpa [coords] using h (List.finRange M)

variable {C N M p d k w : ℕ} {E σ : Type*} [Fintype σ] [Fintype E]

private noncomputable def natBit (n : ℕ) (j : Fin k) := (numberWords k).symm (Fin.ofNat (2^k) n) j

private noncomputable def keyPin {T : Type*} {n : ℕ}
    (wire : Fin n → Fin k → T) (r : Markers.Row C n) (j : Fin k) : Expr T :=
  match r with
  | .start c | .stop c => .const (natBit c.val j)
  | .data i => .input (wire i j)
  | .pad => .const (natBit C j)

private def valuePin {T : Type*} {n : ℕ}
    (wire : Fin n → Fin w → T) (r : Markers.Row C n) (j : Fin w) : Expr T :=
  match r with
  | .data i => .input (wire i j)
  | _ => .const false

private noncomputable def field (C N M p d k w : ℕ) (E : Type*) :
    Columns p d k w E → Expr (Pins N M k w E)
  | .inl (i,.inl j) => keyPin (fun a b => .inl (a,.inl b)) (Markers.row C N i.val) j
  | .inl (i,.inr j) => valuePin (fun a b => .inl (a,.inr b)) (Markers.row C N i.val) j
  | .inr (.inl (i,j)) => keyPin (fun z b => .inr (.inl (((coords M)[z.val]).1,b)))
      (Markers.row C (coords M).length i.val) j
  | .inr (.inr x) => .input (.inr (.inr x))

/-- Every source pin is selected wire the actual upstream frame or hardwired to a
single constant bit. Dynamic ownership never changes the circuit or its row count. -/
noncomputable def source (C p d : ℕ) (upstream : Frame σ (Pins N M k w E)) : Frame σ (Columns p d k w E) :=
  upstream.step (field C N M p d k w E)

/-- The descriptor expression in a physical raw lane. The empty cells still have
markers and holes, which carry zero payload. -/
def expression (C d : ℕ) (fit : C+N+C ≤ 2^p) (dest H : ℕ) (ref : Fin M → Reference N E)
    (r : Fin (2^d)) : WidthExpr (E ⊕ Fin (2^p)) :=
  match Markers.row C (coords M).length r.val with
  | .data i => let z := (coords M)[i.val]; (ref z.1).fields fit dest H z.2
  | _ => .const 0

private theorem keyPin_value {T : Type*} {n : ℕ} (wire : Fin n → Fin k → T) (x : T → Bool)
    (owner : Fin n → Fin C) (correct : ∀ i, value (x ∘ wire i) = (owner i).val)
    (r : Markers.Row C n) (fit : C < 2^k) :
    wordValue x (keyPin wire r) = Markers.key owner r := by
  cases r with
  | start c | stop c => simp [wordValue,keyPin,Markers.key,natBit,
      BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
      Nat.mod_eq_of_lt (c.isLt.trans fit)]
  | data i => exact correct i
  | pad => simp [wordValue,keyPin,Markers.key,natBit,
      BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,Nat.mod_eq_of_lt fit]

private theorem valuePin_value {T : Type*} {n : ℕ} (wire : Fin n → Fin w → T) (x : T → Bool)
    (r : Markers.Row C n) : wordValue x (valuePin wire r) = Markers.word (fun i => value (x ∘ wire i)) r := by
  have zero (b : ℕ) : value (fun _ : Fin b => false) = 0 := by induction b <;> simp_all [value]
  cases r <;> simp [valuePin,wordValue,Markers.word,Function.comp_def,
    BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,zero]

/-- Values of the raw words, dynamic keys and retained physical slot operands in
the two geometry sorts. The only semantic inputs concern the actual upstream
pins of the original site and chunk keys. -/
theorem source_values (upstream : Frame σ (Pins N M k w E)) (x : σ → Bool)
    (wordOwner : Fin N → Fin C) (partOwner : Fin M → Fin C) (fit : C < 2^k)
    (pw : ∀ i, value (fun j => upstream.eval x (.inl (i,.inl j))) = (wordOwner i).val)
    (pr : ∀ i, value (fun j => upstream.eval x (.inr (.inl (i,j)))) = (partOwner i).val) :
    let z := (source C p d upstream).eval x
    let raw := fun i => z (.inl i)
    let word := fun i => value fun j => upstream.eval x (.inl (i,.inr j))
    (∀ i, Stable.key raw i = Markers.key wordOwner (Markers.row C N i.val)) ∧
    (∀ i, Stable.weight raw i = Markers.word word (Markers.row C N i.val)) ∧
    (∀ i : Fin (2^d), value (fun j => z (.inr (.inl (i,j)))) =
      Markers.key (fun q => partOwner ((coords M)[q.val]).1) (Markers.row C (coords M).length i.val)) ∧
    ∀ y, z (.inr (.inr y)) = upstream.eval x (.inr (.inr y)) := by
  intro z raw word
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_,fun y => ?_⟩
  · simpa only [Stable.key,raw,z,source,Frame.step_eval,field,wordValue] using
      keyPin_value (fun a b => .inl (a,.inl b)) (upstream.eval x) wordOwner pw (Markers.row C N i.val) fit
  · simpa only [Stable.weight,raw,z,source,Frame.step_eval,field,wordValue,word,Function.comp_def] using
      valuePin_value (fun a b => .inl (a,.inr b)) (upstream.eval x) (Markers.row C N i.val)
  · simpa only [z,source,Frame.step_eval,field,wordValue] using
      keyPin_value (fun q b => .inr (.inl (((coords M)[q.val]).1,b))) (upstream.eval x)
        (fun q => partOwner ((coords M)[q.val]).1) (fun q => pr _) (Markers.row C (coords M).length i.val) fit
  · simp [z,source,field,BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]

omit [Fintype E] in
/-- Every raw row expression fits before knowing the first sorting permutation. -/
theorem expression_fits (fit : C+N+C ≤ 2^p) (dest H : ℕ) (ref : Fin M → Reference N E)
    (up : Columns p d k w E → Bool) (π : Equiv.Perm (Fin (2^p))) (r : Fin (2^d))
    (space : dest+2^p < 2^w) (header : H < 2^w) (one : 1 < 2^w) :
    (expression C d fit dest H ref r).Fits w (operands up π) := by
  unfold expression
  cases Markers.row C (coords M).length r.val with
  | data i => exact (ref _).fits fit dest H up π _ space header one
  | _ => exact Nat.two_pow_pos _

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomReportSources

/-! # Source names and physical bytes in the bottom report directory

A weighted verifier vertex carries a parameter and a binary exponent position.
These two immutable names are stored in the opaque site's sidecar. The private
truth factor uses only the selected wire and the relative report lane. Placement
determines the compact absolute use-bit addresses after the site is delivered.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing CellSparse GridBoxes
open scoped Classical

/-- An original report label carrying two immutable source names. -/
def sourceTag (parameter place : ℕ) : Port := ⟨parameter,place,0⟩

/-- The private serialized sidecar, in the same order as the compact report records. -/
def positions (next : ℕ) (fs : List Factor) : List TallySidecar.Position :=
  (sidecar next fs).map (fun x => ⟨x.1.base,x.1.copyStride,x.2⟩)

/-- The actual packet stores one three-word sidecar position per designated unary row. -/
@[simp] theorem positions_length (next : ℕ) (fs : List Factor) :
    (positions next fs).length = count fs := by simp [positions]

/-- Ordered relative lane addresses of the real private sidecar. -/
theorem positions_ranks (next : ℕ) (fs : List Factor) :
    (positions next fs).map TallySidecar.Position.stagedReportRel = List.range' next (count fs) := by
  simpa only [positions,List.map_map,Function.comp_def] using sidecar_ranks next fs

/-- The names recovered from a physical private factor. -/
def factorTag : Factor → Option Port
  | .unary _ p => some p
  | _ => none

/-- Original labels survive the staging pass exactly in their stored source order. -/
theorem sidecar_tags (next : ℕ) (fs : List Factor) :
    (sidecar next fs).map Prod.fst = fs.filterMap factorTag := by
  induction fs generalizing next with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [sidecar,List.filterMap_cons,factorTag,ih]

/-- The source names actually serialized are those from the original unary entries. -/
theorem positions_labels (next : ℕ) (fs : List Factor) :
    (positions next fs).map (fun p => (p.parameter,p.place)) =
      (fs.filterMap factorTag).map (fun t => (t.base,t.copyStride)) := by
  rw [← sidecar_tags next]
  simp [positions,List.map_map,Function.comp_def]

/-- Word-level scan of the staged site's actual delivered bytes. -/
theorem received_position_words {description w : ℕ} (m : VPVNP.BurstRAM.Memory w)
    (slot H bodyCap orig : ℕ) (fs : List Factor)
    (hbox : (Packet.Source.boxBody (stage orig fs)).length ≤ bodyCap)
    (hsize : H+bodyCap+(TallySidecar.bits H (positions orig fs)).length ≤ description)
    (received : ∀ j : Fin description, (m (slot+j.val)).val =
      (Packet.Source.siteWithTally H bodyCap (stage orig fs) (TallySidecar.bits H (positions orig fs)) j).toNat) :
    DiagonalTallyBits.WordsAt m (slot+H+bodyCap) (TallySidecar.words H (positions orig fs)) :=
  TallySidecar.delivered_words m slot H bodyCap (stage orig fs) (positions orig fs) hbox hsize received

/-- Labels on the abstract local rule, before its incidence lanes are placed. -/
def ruleTag {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits} {v : N.Site} :
    Rule N v → Option Port
  | .truth _ => none
  | .unary _ p => some p

/-- Encoding actual fine-site rules at a cell preserves all and only the weighted tags. -/
theorem factorTag_rule {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → C) (c : C) {m n : ℕ} (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)
    (v : {v : N.Site // cell v = c}) (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val)))
    (r : Rule N v.val) :
    factorTag (ruleFactor N cell c edges ports v order r) = ruleTag r := by cases r <;> rfl

/-- The staged private sidecar of a real grid cell enumerates its actual unary sources
in the original site directory order; ordinary Boolean checks do not add entries. -/
theorem grid_labels {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → C) (c : C) {m n s : ℕ} (sites : N.Site ↪ Fin s)
    (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n) (rules : ∀ v : {v : N.Site // cell v = c}, Rule N v.val)
    (next : ℕ) :
    (positions next (factors N cell c sites edges ports rules)).map (fun p => (p.parameter,p.place)) =
      ((siteList N cell c sites).filterMap (fun v => ruleTag (rules v))).map (fun p => (p.base,p.copyStride)) := by
  rw [positions_labels]
  simp [factors,List.filterMap_map,factorTag_rule]

open VPVNP VPVNP.BooleanTranscript ParseBatch ParseBatchTrees ParseBatchVerifier

/-- A designated source contributes the correct name and place for the *rewired*
physical verifier, independently of the truth table at all ordinary sites. -/
theorem verifier_tag_at {X W J R : Type} [Fintype X] [Fintype W] [Fintype J] [CommSemiring R]
    {s : ℕ} (c : Circuit (X ⊕ W) s) (weighted : J → W) (weight : J → Bool → R)
    (parameter place : J → ℕ) (j : J) :
    ruleTag (verifierRule c weighted weight (fun k => sourceTag (parameter k) (place k))
      (BooleanLayout.weightSite c weighted j)) = some (sourceTag (parameter j) (place j)) := by
  have h : ∃ k, BooleanLayout.weightSite c weighted k = BooleanLayout.weightSite c weighted j := ⟨j,rfl⟩
  have he := (BooleanLayout.weightSite c weighted).injective h.choose_spec
  simp only [verifierRule,dite_eq_left h,ruleTag,he]

/-- An ordinary rewired verifier site never generates a weighted sidecar row. -/
theorem verifier_tag_other {X W J R : Type} [Fintype X] [Fintype W] [Fintype J] [CommSemiring R]
    {s : ℕ} (c : Circuit (X ⊕ W) s) (weighted : J → W) (weight : J → Bool → R)
    (tag : J → Port) (v : (BooleanLayout.layout c weighted).Site)
    (h : ¬ ∃ k, BooleanLayout.weightSite c weighted k = v) :
    ruleTag (verifierRule c weighted weight tag v) = none := by
  simp only [verifierRule,dite_eq_right h,ruleTag]

/-- In the original parse batch, the emitted private metadata uses the actual
grammar parameter of this weighted vertex and the integer index of its exponent bit. -/
theorem query_tag_at {m g n r : ℕ} (d : Fin n) (trees : VerifierNetwork.Frame (BatchPins m g n r d) Unit)
    (code : GrammarLabel (Fin m × Bool) (Fin g) n → ℕ) (j : WeightSites m g r d) :
    ruleTag (queryRule d trees (fun p k => sourceTag (code p) k)
      (BooleanLayout.weightSite (verifier d trees) weightedPin j)) =
      some (sourceTag (code j.1) j.2.val) := by
  have h : ∃ k : WeightSites m g r d, BooleanLayout.weightSite (verifier d trees) weightedPin k =
      BooleanLayout.weightSite (verifier d trees) weightedPin j := ⟨j,rfl⟩
  have he := (BooleanLayout.weightSite (verifier d trees) weightedPin).injective h.choose_spec
  simp only [queryRule,dite_eq_left h,ruleTag,he]

/-- Subdivision preserves each original sidecar tag; intermediate hop checks
never become listed sources. -/
theorem routed_tag {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (routes : N.WireRoutes)
    (original : ∀ v, Rule N v) (v : (N.subdivide routes).Site) :
    ruleTag (routedRule N routes original v) = v.elim (fun x => ruleTag (original x)) (fun _ => none) := by
  cases v with
  | inl v => cases h : original v <;> simp only [routedRule,h,ruleTag,Sum.elim_inl]
  | inr => rfl

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellTeamBitDelivery

/-! # Charging source bits to genuinely split physical delivery rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open scoped Classical

/-- One bit of a source field or of an emitted interval. -/
abbrev FieldBit {I : Type*} (width : I → ℕ) := (i : I) × Fin (width i)

/-- Source-bit positions inject into real receiving row offsets. A source is
allowed to span multiple rows, including two adjacent processor literals. -/
structure BitDelivery {I A C : Type*} (cell : I → C) (bits : I → ℕ) (recv : A → C) (width : A → ℕ) where
  /-- Actual target row and offset for every source-field bit. -/
  index : FieldBit bits ↪ FieldBit width
  /-- The physical recipient is the cell hosting that original source. -/
  route : ∀ x, recv (index x).1=cell x.1

private theorem bit_sum {I C : Type*} [Fintype I] (cell : I → C) (width : I → ℕ) (owner : C → ℕ) (team : ℕ) :
    assignedSum (fun x : FieldBit width => owner (cell x.1)) team (fun _ => 1) = assignedSum (owner ∘ cell) team width := by
  simp only [assignedSum,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : owner (cell i)=team <;> simp [h]

/-- Charge the team's selected source bits to the true sum of the corresponding
native delivery widths even when the physical rows split a field. -/
theorem BitDelivery.load_le {I A C : Type*} [Fintype I] [Fintype A] {cell : I → C} {bits : I → ℕ}
    {recv : A → C} {width : A → ℕ} (d : BitDelivery cell bits recv width) (owner : C → ℕ) (team : ℕ) :
    assignedSum (owner ∘ cell) team bits ≤ assignedSum (owner ∘ recv) team width := by
  rw [←bit_sum cell bits owner team,←bit_sum recv width owner team]
  exact assignedSum_subitems d.index (fun x : FieldBit bits => cell x.1) (fun x : FieldBit width => recv x.1)
    owner team (fun _ => 1) (fun _ => 1) d.route (fun _ => le_rfl)

/-- Equal-size one-copy entries at each selected cell can be charged bitwise. -/
theorem BitDelivery.ordinal_load {C A : Type*} [Fintype C] [Fintype A] {recv : A → C} {width : A → ℕ}
    (num : C → ℕ) (desc : ℕ) (d : BitDelivery (fun i : (c : C) × Fin (num c) => i.1) (fun _ => desc) recv width)
    (owner : C → ℕ) (team : ℕ) : desc*assignedSum owner team num ≤ assignedSum (owner ∘ recv) team width := by
  apply le_trans _ (d.load_le owner team)
  simp only [assignedSum,Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  by_cases h : owner c=team <;> simp [h,Nat.mul_comm]

end Cube.TeamRowClock

namespace Packing.Directory

open Cube.TeamRowClock

/-- A logical delivery row and a physical compact RAM row agree on the two fields
used in the load. The ordinal map allows the surrounding runtime to reserve
additional data rows alongside this source directory. -/
structure RowLocations {A C : Type*} (rows : List Row) (encode : C → ℕ) (recv : A → C) (width : A → ℕ) where
  /-- Where the positive-width rows occur in the installed native array. -/
  ordinal : Fin rows.length ↪ A
  /-- The first projected field is the true receiving cell number. -/
  cell : ∀ i, encode (recv (ordinal i))=(rows.get i).cell
  /-- The native stored width is precisely the compact row width. -/
  span : ∀ i, width (ordinal i)=(rows.get i).width

/-- A real compact row and offset, retaining its full processor/source coordinates. -/
abbrev Layout.RowBit (d : Layout) (pp lp : ℕ → ℕ × ℕ) :=
  FieldBit (fun i : Fin (d.directory pp lp).length => ((d.directory pp lp).get i).width)

private theorem private_source {d : Layout} (pp lp : ℕ → ℕ × ℕ) (tail : 0<d.literal/2) (short : d.description≤d.literal/2)
    (x : FieldBit (fun _ : Fin d.entries => d.description)) :
    ∃ y : d.RowBit pp lp, let r := (d.directory pp lp).get y.1
      r.cell=(pp x.1).1 ∧ (r.team*d.processors+r.processor)*(d.literal/2)+
        (r.offset+y.2.val-(d.literal-d.literal/2)) = x.1.val*d.description+x.2.val := by
  obtain ⟨row,hr,j,hj,recv,_,source⟩ := d.private_delivered pp lp x.1 tail short x.2
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hr
  subst row
  exact ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,recv,source⟩

/-- The bit-addressed embedding for the actual two-piece private field format.
Distinct source bits have distinct returned row offsets by their original linear
processor-tail addresses. -/
noncomputable def Layout.privateBitDelivery {I A C : Type*} (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (cell : I → C) (entry : I ↪ Fin d.entries) (encode : C ↪ ℕ) (recv : A → C) (width : A → ℕ)
    (rows : RowLocations (d.directory pp lp) encode recv width)
    (placed : ∀ i, (pp (entry i)).1=encode (cell i)) (tail : 0<d.literal/2) (short : d.description≤d.literal/2) :
    BitDelivery cell (fun _ => d.description) recv width := by
  let get (x : FieldBit (fun _ : I => d.description)) :=
    (private_source pp lp tail short ⟨entry x.1,x.2⟩).choose
  let row (x : FieldBit (fun _ : I => d.description)) := (d.directory pp lp).get (get x).1
  let send (x : FieldBit (fun _ : I => d.description)) : FieldBit width :=
    ⟨rows.ordinal (get x).1,Fin.cast (rows.span (get x).1).symm (get x).2⟩
  have source (x : FieldBit (fun _ : I => d.description)) :
      (row x).cell=(pp (entry x.1)).1 ∧
      ((row x).team*d.processors+(row x).processor)*(d.literal/2)+
        ((row x).offset+(get x).2.val-(d.literal-d.literal/2)) = (entry x.1).val*d.description+x.2.val :=
    (private_source pp lp tail short ⟨entry x.1,x.2⟩).choose_spec
  refine ⟨⟨send,?_⟩,fun x => encode.injective ((rows.cell _).trans ((source x).1.trans (placed x.1)))⟩
  intro x y eq
  have index : (get x).1=(get y).1 := rows.ordinal.injective (congrArg Sigma.fst eq)
  have pos : (get x).2.val=(get y).2.val := congrArg (fun z : FieldBit width => z.2.val) eq
  have same : row x=row y := congrArg (d.directory pp lp).get index
  have key := (source x).2
  rw [same,pos,(source y).2] at key
  have quotient (z : FieldBit (fun _ : I => d.description)) :
      ((entry z.1).val*d.description+z.2.val)/d.description=(entry z.1).val := by
    rw [Nat.mul_comm (entry z.1).val,Nat.mul_add_div (Nat.zero_lt_of_lt z.2.isLt),Nat.div_eq_of_lt z.2.isLt,Nat.add_zero]
  have first := entry.injective (Fin.ext ((quotient y).symm.trans ((congrArg (·/d.description) key).trans (quotient x))))
  apply Sigma.ext first.symm
  apply heq_of_eq
  apply Fin.ext
  rw [first] at key
  omega

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketSupplementalCost

/-! # Sparse resource bounds with true sidecar-dependent use-check records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement

open VPVNP.BurstRAM CellSparse CellSparse.Packet CellSparse.Packet.Source RationalHitting.StackLanguage

variable {w : ℕ} {Site : Type}

/-- Each physical integer word contributes at most a word-width factor. Each
opaque body is scanned just once together with its one length header. -/
def chunkUnits (w : ℕ) : Chunk → ℕ
  | .words _ xs => (w+1)*(xs.length+1)
  | .box _ H bs => H+bs.length+1

private theorem chunk_work (w : ℕ) (c : Chunk) : c.work w = 60*chunkUnits w c := by
  cases c <;> simp [Chunk.work,chunkUnits]
  ring

private theorem source_length (m : Memory w) (c : Chunk) (src : c.Stored (readings m)) :
    c.bits.length ≤ 2*chunkUnits w c := by
  cases c with
  | box a H bs => simp only [Chunk.bits,chunkUnits]; omega
  | words a xs =>
    have bound (x : ℕ) (hx : x ∈ xs) : x < 2^w := by
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
      exact (src ⟨i,hi⟩).symm.trans_lt (m (a+i)).isLt
    have h := CellPacketEncode.packet_length_le xs bound
    change (CellPacketEncode.packet xs).length ≤ 2*((w+1)*(xs.length+1))
    nlinarith

private theorem totals (m : Memory w) (cs : List Chunk) (src : ∀ c ∈ cs, c.Stored (readings m)) :
    (cs.flatMap Chunk.bits).length ≤ 2*(cs.map (chunkUnits w)).sum ∧
      cs.length ≤ (cs.map (chunkUnits w)).sum ∧
      (cs.map (Chunk.work w)).sum = 60*(cs.map (chunkUnits w)).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨length,count,work⟩ := ih fun b h => src b (List.mem_cons_of_mem _ h)
    have head := source_length m c (src c List.mem_cons_self)
    have pos : 0 < chunkUnits w c := by cases c <;> simp [chunkUnits]
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,List.length_cons,chunk_work w c,work]
    omega

/-- Resource units of the revised packet, including four tail descriptors and the
supplemental words actually produced from the original descriptions. -/
def units (p : Placed Site) (extra : List Record) (w description : ℕ) :=
  p.units w description + (w+1)*(3+(extra.flatMap record).length)

private theorem parts_units (p : Placed Site) (ps : List (CellSparse.Packet.Source.Part Site))
    (base description : ℕ) (room : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description) :
    ((chunks p.slot p.headerWidth p.factors base ps).map (chunkUnits w)).sum ≤
      (w+1)*((ps.flatMap Part.publicBuffer).length+ps.length)+(description+1)*(privateKeys ps).length := by
  induction ps generalizing base with
  | nil => simp [chunks,privateKeys]
  | cons a ps ih =>
    cases a with
    | publicWords xs =>
      have h := ih (base+xs.length)
      simp only [chunks,List.map_cons,List.sum_cons,chunkUnits,List.flatMap_cons,Part.publicBuffer,
        List.length_append,List.length_cons,privateKeys,List.filterMap_cons_none] at h ⊢
      linarith
    | original j =>
      have h := ih base
      have key : (privateKeys (Part.original j::ps)).length = (privateKeys ps).length+1 := rfl
      rw [key]
      simp only [chunks,List.map_cons,List.sum_cons,chunkUnits,List.flatMap_cons,Part.publicBuffer,
        List.nil_append,List.length_cons] at h ⊢
      nlinarith only [h,room j,Nat.zero_le w]

private theorem revised_units (p : Placed Site) (l : Layout) (base : ℕ) (extra : List Record)
    (description : ℕ) (room : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description) :
    (((task l p base extra).chunks.map (chunkUnits w)).sum+1+(task l p base extra).external.length) ≤
      units p extra w description := by
  have h := parts_units (w := w) p (prefixParts p) p.publicBase description room
  have shape : p.parts = prefixParts p ++ [.publicWords (fieldList record p.rows++fieldList vector p.reports)] := by
    simp [Placed.parts,plan,prefixParts]
  simp only [task,List.map_append,List.sum_append,prefixChunks,tailChunks,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,chunkUnits,List.length_cons,List.length_nil,units,Placed.units,shape,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,Part.publicBuffer,List.append_nil,List.length_append,
    privateKeys,List.filterMap_append,List.filterMap_cons_none,List.filterMap_nil,fieldList] at h ⊢
  change _ + 1 + p.external.length ≤ _
  nlinarith only [h,Nat.zero_le w]

/-- The original bounds on true native initializer ticks, scratch words and
burst words still hold with the additional three descriptors and the dynamically
emitted use-check records. A separate 42-tick fixed arithmetic prepass suffices. -/
theorem limits (p : Placed Site) (l : Layout) (base : ℕ) (extra : List Record)
    (m : Memory w) (description : ℕ) (hw : 0 < w)
    (src : (task l p base extra).Stored m)
    (room : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description) :
    let t := task l p base extra
    let U := units p extra w description
    t.cost w ≤ 300*U ∧ t.payload.length ≤ 4*U ∧ (t.burst w).length ≤ (8*U)/w+1 := by
  intro t U
  have compact := revised_units (w := w) p l base extra description room
  change (t.chunks.map (chunkUnits w)).sum+1+t.external.length ≤ U at compact
  obtain ⟨packet,count,work⟩ := totals m t.chunks src.chunks
  change t.packet.length ≤ _ at packet
  have finish := finishCost_le t.packet t.external
  have length : t.payload.length = 2*t.packet.length+1+t.external.length := by
    simp [Task.payload,envelope,codeWord_length]
  have scratch : t.payload.length ≤ 4*U := by omega
  refine ⟨?_,scratch,?_⟩
  · rw [Task.cost,chunksCost_eq,work]
    omega
  · rw [Task.burst,CompactFrame.length_pack,←CompactFrame.wordCount,CompactFrame.wordCount_terminator hw]
    exact Nat.succ_le_succ (Nat.div_le_div_right (by omega))

end RoutingISA.CellPacket.Supplement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATypedBatchMemory

/-! # Chronological live memory in the typed packet task scan

Each task reads the declared public ranges and the delivered opaque box words before
writing its scratch string, compact burst and two call-row columns. Protection of
later reads and earlier results suffices even when read-only inputs overlap.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM Packing.Directory.ISA CellDispatch

/-- The four writes of a task leave this particular shared address untouched. -/
def Task.Outside (t : Task) (w a : ℕ) : Prop :=
  (a < t.cell.scratchBase ∨ t.cell.scratchBase+t.cell.payload.length ≤ a) ∧
  (a < t.cell.burstBase ∨ t.cell.burstBase+(t.cell.burst w).length ≤ a) ∧
  a ≠ t.callRow+1 ∧ a ≠ t.callRow+2

/-- Addresses needed before the two writes of the cell argument and the publication stores. -/
def Task.SourceAt (t : Task) (table i a : ℕ) : Prop :=
  (table+7*i ≤ a ∧ a < table+7*i+7) ∨
  (t.cell.descriptorBase ≤ a ∧ a < t.cell.descriptorBase+3*t.cell.chunks.length) ∨
  (t.cell.externalBase ≤ a ∧ a < t.cell.externalBase+t.cell.external.length) ∨
  ∃ c ∈ t.cell.chunks, c.base ≤ a ∧ a < c.endSource

/-- Memory separation needed by the actual chronology of a team batch. -/
structure Allocated (w table count : ℕ) (tasks : ℕ → Task) : Prop where
  /-- Any future source remains available until the reading task starts. -/
  reads : ∀ i j, i < j → j < count → ∀ a, (tasks j).SourceAt table j a → (tasks i).Outside w a
  /-- Publishing the two columns cannot overwrite this task's own output words. -/
  self : ∀ i < count, ∀ k < ((tasks i).cell.burst w).length,
    (tasks i).cell.burstBase+k ≠ (tasks i).callRow+1 ∧ (tasks i).cell.burstBase+k ≠ (tasks i).callRow+2
  /-- Later tasks preserve the actual packed output and the two published argument fields. -/
  output : ∀ i j, i < j → j < count → ∀ a,
    ((tasks i).cell.burstBase ≤ a ∧ a < (tasks i).cell.burstBase+((tasks i).cell.burst w).length) ∨
      a = (tasks i).callRow+1 ∨ a = (tasks i).callRow+2 → (tasks j).Outside w a

private theorem write_other {w : ℕ} (t : Task) (m : Memory w) (a : ℕ) (h : t.Outside w a) :
    t.publish (t.cell.image m) a = m a := by
  obtain ⟨scratch,burst,first,last⟩ := h
  rw [Task.publish,Function.update_of_ne last,Function.update_of_ne first,CellPacket.Task.image,
    putWords_outside _ _ _ _ burst,putWords_outside _ _ _ _ (by simpa only [List.length_map] using scratch)]

/-- A word is preserved through any number of intervening tasks that do not write its address. -/
theorem preserve {w : ℕ} (m : Memory w) (tasks : ℕ → Task) {i j : ℕ} (ij : i ≤ j) (a : ℕ)
    (h : ∀ k, i ≤ k → k < j → (tasks k).Outside w a) :
    written m tasks j a = written m tasks i a := by
  induction j with
  | zero => have := Nat.eq_zero_of_le_zero ij; subst i; rfl
  | succ j ih =>
    by_cases last : i = j+1
    · rw [last]
    · rw [written,write_other _ _ _ (h _ (by omega) (by omega))]
      exact ih (by omega) (fun k hk hj => h k hk (by omega))

/-- Originally supplied public task rows, chunk descriptors, private box data and
external assignment bits are still present on entry to each task of an allocated scan. -/
theorem Allocated.live {w table count : ℕ} {tasks : ℕ → Task} (layout : Allocated w table count tasks)
    (m : Memory w) (init : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m)
    (i : ℕ) (hi : i < count) :
    (tasks i).Stored (written m tasks i) table i ∧ (tasks i).cell.Stored (written m tasks i) := by
  obtain ⟨row,src⟩ := init i hi
  have keep (a : ℕ) (h : (tasks i).SourceAt table i a) : written m tasks i a = m a :=
    preserve m tasks (i := 0) (Nat.zero_le _) a (fun k _ hk => layout.reads k i hk hi a h)
  have field (k : ℕ) (hk : k < 7) : written m tasks i (table+7*i+k) = m (table+7*i+k) :=
    keep _ (.inl ⟨by omega,by omega⟩)
  constructor
  · unfold Task.Stored
    simp only [show written m tasks i (table+7*i)=m (table+7*i) from field 0 (by decide),
      field 1 (by decide),field 2 (by decide),field 3 (by decide),field 4 (by decide),
      field 5 (by decide),field 6 (by decide)]
    exact row
  · constructor
    · intro j
      have hj := j.isLt.trans_eq (CellPacket.descriptors_length _)
      change (written m tasks i ((tasks i).cell.descriptorBase+j.val)).val = _
      rw [keep _ (.inr (.inl ⟨by omega,by omega⟩))]
      exact src.descriptors j
    · intro c hc
      have k (a : ℕ) (lo : c.base ≤ a) (high : a < c.endSource) :
          readings (written m tasks i) a = readings m a :=
        congrArg Fin.val (keep a (.inr (.inr (.inr ⟨c,hc,lo,high⟩))))
      have input := src.chunks c hc
      cases c with
      | words base xs =>
        intro j
        rw [k (base+j.val) (Nat.le_add_right ..) (by simp [CellPacket.Chunk.endSource])]
        exact input j
      | box base h bs =>
        obtain ⟨size,head,body⟩ := input
        refine ⟨size,fun j => ?_,fun j => ?_⟩
        · rw [k (base+j.val) (Nat.le_add_right ..) (by dsimp [CellPacket.Chunk.endSource]; have := j.isLt; omega)]
          exact head j
        · rw [k (base+h+j.val) (by dsimp [CellPacket.Chunk.base]; omega)
            (by dsimp [CellPacket.Chunk.endSource]; have := j.isLt; omega)]
          exact body j
    · intro j hj
      rw [keep _ (.inr (.inr (.inl ⟨by omega,by omega⟩)))]
      exact src.external j hj

/-- At the end of the whole scan the true published registers and all words they name
still equal the output of the corresponding physical task. -/
theorem Allocated.output_words {w table count : ℕ} {tasks : ℕ → Task}
    (layout : Allocated w table count tasks) (m : Memory w) (i : ℕ) (hi : i < count)
    (room : (tasks i).cell.Room w) :
    let t := tasks i
    let mt := written m tasks count
    (mt (t.callRow+1)).val = t.cell.burstBase ∧ (mt (t.callRow+2)).val = (t.cell.burst w).length ∧
      TeamRAM.previous mt (.burst (mt (t.callRow+1)).val (mt (t.callRow+2)).val) = t.cell.burst w := by
  let t := tasks i
  let xs := t.cell.burst w
  let mt := written m tasks count
  have saved (a : ℕ) (ha : (t.cell.burstBase ≤ a ∧ a < t.cell.burstBase+xs.length) ∨
        a = t.callRow+1 ∨ a = t.callRow+2) : mt a = t.publish (t.cell.image (written m tasks i)) a :=
    preserve m tasks (i := i+1) hi a (fun j hj hk => layout.output i j (by omega) hk a ha)
  have baseFit : t.cell.burstBase < 2^w := by
    have size := room.burstFit
    have h : 0 < xs.length := by
      change 0 < (CompactFrame.pack w t.cell.payload).length
      rw [CompactFrame.length_pack,Nat.div_pos_iff]
      have := room.positive; omega
    change t.cell.burstBase + xs.length ≤ 2^w at size
    omega
  have ptr : (mt (t.callRow+1)).val=t.cell.burstBase := by
    rw [saved _ (.inr (.inl rfl)),Task.publish,Function.update_of_ne (by omega),Function.update_self]
    exact DiagonalResidueRAM.word_val _ _ baseFit
  have cnt : (mt (t.callRow+2)).val=xs.length := by
    rw [saved _ (.inr (.inr rfl)),Task.publish,Function.update_self]
    exact DiagonalResidueRAM.word_val _ _ room.countFit
  refine ⟨ptr,cnt,?_⟩
  change TeamRAM.previous mt (.burst (mt (t.callRow+1)).val (mt (t.callRow+2)).val) = xs
  rw [ptr,cnt]
  change List.ofFn (fun k : Fin xs.length => mt (t.cell.burstBase+k.val)) = xs
  have val (k : Fin xs.length) : mt (t.cell.burstBase+k.val) = xs[k] := by
    rw [saved _ (.inl ⟨by omega,by have := k.isLt; omega⟩)]
    have h := layout.self i hi k k.isLt
    rw [Task.publish,Function.update_of_ne h.2,Function.update_of_ne h.1,CellPacket.Task.image]
    exact putWords_read ..
  simp_rw [val]
  exact List.ofFn_getElem ..

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end
