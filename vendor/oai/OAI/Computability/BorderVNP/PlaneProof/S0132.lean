module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0124
public import OAI.Computability.BorderVNP.PlaneProof.S0093
public import OAI.Computability.BorderVNP.PlaneProof.S0102
public import OAI.Computability.BorderVNP.PlaneProof.S0056
public import OAI.Computability.BorderVNP.PlaneProof.S0080
public import OAI.Computability.BorderVNP.PlaneProof.S0109
public import OAI.Computability.BorderVNP.PlaneProof.S0096
public import Mathlib.MeasureTheory.Constructions.Pi
public import OAI.Computability.BorderVNP.PlaneProof.S0050
public import OAI.Computability.BorderVNP.PlaneProof.S0110

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ResidueEntryBudgetJoint

/-! # The complete Boolean entry verifier satisfies the polynomial budget -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryBudget

open VPVNP ResidueFourier ResidueEntryInput ResidueEntryOutput ResidueEntryVerifierCore
open ExactQuantumFactoring BooleanNetwork ResidueEntryField

variable {σ J K : Type*} [Fintype σ] [Fintype J] [Field K]
  {idx D d w m b p dag : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

/-- Bound the actual numbered tape verifier using its gate-free grid, threshold and
column address routing, the index preprocessor, and the shared arithmetic DAG. -/
theorem joint_count (q H width : ℕ) (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K (GadgetInput σ idx J m) dag) (u : Fin D → K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) :
    (verifier B hp C (fieldNet (b := b) q H width B u) (valid p) yNet (project w B π)).net.count ≤
      jointBudget (Fintype.card (Option σ)) idx D d w (Fintype.card J) m dag := by
  let h := Fintype.card (Option σ)
  have hb := build_count B hp C (fieldNet (b := b) q H width B u)
    (valid p) yNet (project w B π) (ResidueEntryInput.budget h idx D d w) (fieldNet_count q H width B u)
  have hv := valid_count (σ := σ) (idx := idx) (D := D) (J := J) (m := m)
    (d := d) (w := w) (b := b) p
  have hπ := project_count (σ := σ) (idx := idx) (J := J) (m := m) (b := b) (w := w) B π
  simp only [yNet_count,Nat.add_zero,gadget_card] at hb
  apply hb.trans
  dsimp only [jointBudget,guardBudget,projectBudget,h]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_left hv _) hπ) _) _

/-- A DAG gate upper bound controls both the instantiated Boolean circuit and its
complete serialized advice on the exact query and guess types. -/
theorem joint_resources (q H width k : ℕ) (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K (GadgetInput σ idx J m) dag) (u : Fin D → K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) (hk : dag ≤ k) :
    let g := (verifier B hp C (fieldNet (b := b) q H width B u) (valid p) yNet (project w B π)).net.count
    let h := Fintype.card (Option σ)
    let L := Fintype.card J
    let T := jointBudget h idx D d w L m k
    g ≤ T ∧ adviceBits (Fintype.card (Query σ idx D J m)) (Fintype.card (Guess σ d w b)) g ≤
      adviceBits (queryWidth h idx D L m) (guessWidth h d w b) T := by
  dsimp only
  have h := (joint_count (b := b) q H width B hp C u π).trans (jointBudget_mono_dag _ _ _ _ _ _ _ hk)
  refine ⟨h,?_⟩
  rw [ResidueEntryInput.query_card,ResidueEntryInput.guess_card]
  exact adviceBits_mono _ _ h

end ResidueEntryBudget

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzMoves

/-!
# Allowed site moves in the actual product cover

A site has one congruence address in each surface factor. All nonidentity site
moves with displacement at most a fixed constant form a finite set, independent
of the level. The constant can be chosen to include both routing generators and
all outcomes of rounding a sufficiently short segment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open UpperHalfPlane Set Matrix BorderVNP.Epoch

variable {I : Type*} [Fintype I]

/-- The base site in the product universal cover. -/
def productOrigin (I : Type*) : HyperbolicHost I := WithLp.toLp 2 (fun _ => UpperHalfPlane.I)

/-- An integral site translation moves every coordinate by its own quaternion. -/
noncomputable def translatePoint (s : I → gamma 1) (x : HyperbolicHost I) : HyperbolicHost I :=
  WithLp.toLp 2 (fun i => gammaSL 1 (s i) • x i)

/-- The distance between product points is invariant under the integral translation. -/
theorem translatePoint_isometry (s : I → gamma 1) : Isometry (translatePoint s) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, host_dist_sq,host_dist_sq]
  exact Finset.sum_congr rfl (fun i _ => congrArg (·^2) (dist_smul (gammaSL 1 (s i)) (x i) (y i)))

/-- Displacement of a site move upstairs, before passing to any particular quotient. -/
noncomputable def moveLength (s : I → gamma 1) : ℝ :=
  dist (productOrigin I) (translatePoint s (productOrigin I))

/-- Freeness identifies exactly the moves of positive length. -/
theorem moveLength_pos {s : I → gamma 1} : 0 < moveLength s ↔ s ≠ 1 := by
  rw [moveLength,dist_pos]
  constructor
  · intro h he
    apply h
    subst s
    apply PiLp.ext
    intro i
    change UpperHalfPlane.I = gammaSL 1 1 • UpperHalfPlane.I
    simp
  · intro h he
    apply h
    funext i
    exact eq_one_of_fix (s i) UpperHalfPlane.I (congrArg (fun x : HyperbolicHost I => x i) he.symm)

private theorem finite_choices {G : Type*} {s : Set G} (h : s.Finite) :
    (Set.pi univ (fun _ : I => s)).Finite := by
  classical
  have := h.fintype
  apply (finite_range (fun a : I → s => fun i => (a i).val)).subset
  intro a ha
  exact ⟨fun i => ⟨a i,ha i (mem_univ i)⟩,rfl⟩

/-- All bounded-displacement integral product moves form a finite catalog. -/
theorem finite_bounded_moves (L : ℝ) : {s : I → gamma 1 | moveLength s ≤ L}.Finite := by
  have h := finite_sites 1 (ProperSpace.isCompact_closedBall UpperHalfPlane.I L)
  apply (finite_choices (I := I) h).subset
  intro s hs i _
  change dist (gammaSL 1 (s i) • UpperHalfPlane.I) UpperHalfPlane.I ≤ L
  rw [dist_comm]
  exact (PiLp.dist_apply_le (productOrigin I) (translatePoint s (productOrigin I)) i).trans hs

/-- Positive-length allowed moves at a prescribed displacement budget. -/
noncomputable def allowedMoves (I : Type*) [Fintype I] (L : ℝ) : Finset (I → gamma 1) := by
  classical
  exact (finite_bounded_moves (I := I) L).toFinset.erase 1

/-- The catalog admits every nontrivial displacement up to and including its budget. -/
theorem mem_allowedMoves {L : ℝ} {s : I → gamma 1} :
    s ∈ allowedMoves I L ↔ s ≠ 1 ∧ moveLength s ≤ L := by
  classical
  rw [allowedMoves,Finset.mem_erase,(finite_bounded_moves _).mem_toFinset]; rfl

/-- Rounding each factor produces the product tile address of an endpoint. -/
noncomputable def productAddress (d : ℕ) (x : SurfaceHost I (d+1)) : I → Deck (d+1) :=
  fun i => surfaceAddress d (x i)

/-- Reduction of an integral product move to any cover level. -/
def reduceMove (d : ℕ) (s : I → gamma 1) : I → Deck (d+1) := fun i => (s i : Deck (d+1))

/-- At one level-independent budget, all routing generators and all nonlocal outcomes of
rounding a segment of length at most `h` belong to the same allowed-move catalog. -/
theorem exists_move_budget (h : ℝ) : ∃ L : ℝ, 0 < L ∧
    (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) →
      s ∈ allowedMoves I L) ∧
    ∀ d (x y : SurfaceHost I (d+1)), dist x y ≤ h → productAddress d x ≠ productAddress d y →
      ∃ s ∈ allowedMoves I L, productAddress d y = productAddress d x * reduceMove d s := by
  classical
  obtain ⟨_,M,_,_,hM⟩ := finite_rounding_moves h
  let G := {u : gamma 1 | u = 1 ∨ u.val ∈ routingGenerators}
  have hG : G.Finite := (Set.finite_singleton 1).union
    (routingGenerators.finite_toSet.preimage Subtype.val_injective.injOn)
  let T := Set.pi univ (fun _ : I => G ∪ (M : Set (gamma 1)))
  have hT : T.Finite := finite_choices (I := I) (hG.union M.finite_toSet)
  obtain ⟨b,hb⟩ := (hT.image (moveLength (I := I))).bddAbove
  let L := max b 0 + 1
  have bound (s : I → gamma 1) (hs : s ∈ T) : moveLength s ≤ L :=
    (hb ⟨s,hs,rfl⟩).trans ((le_max_left b 0).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨L,by dsimp [L]; positivity,?_,?_⟩
  · intro s hs hg
    exact mem_allowedMoves.mpr ⟨hs,bound _ (fun i _ => Or.inl (hg i))⟩
  · intro d x y hxy hne
    choose s hs he using (fun i => hM d (x i) (y i) ((PiLp.dist_apply_le x y i).trans hxy))
    have heq : productAddress d y = productAddress d x * reduceMove d s := funext he
    have hn : s ≠ 1 := by
      intro h
      apply hne
      rw [heq,h]
      funext i
      change surfaceAddress d (x i) = surfaceAddress d (x i) * ((1 : gamma 1) : Deck (d+1))
      simp
    exact ⟨s,mem_allowedMoves.mpr ⟨hn,bound _ (fun i _ => Or.inr (hs i))⟩,heq⟩

/-- Uniformly at every sufficiently deep level, the product site wire has exactly its
catalogued length, whatever its initial address. -/
theorem eventually_move_length (L : ℝ) : ∃ l, ∀ d ≥ l, ∀ a : I → gamma 1,
    ∀ s ∈ allowedMoves I L,
      dist (productProjection d (translatePoint a (productOrigin I)))
        (productProjection d (translatePoint a (translatePoint s (productOrigin I)))) = moveLength s := by
  obtain ⟨l,hl⟩ := eventually_productProjection_isometry (I := I) L
  refine ⟨l,?_⟩
  intro d hd a s hs
  let x := translatePoint a (productOrigin I)
  let y := translatePoint a (translatePoint s (productOrigin I))
  have hlen : dist x y = moveLength s := (translatePoint_isometry a).dist_eq _ _
  have hL : 0 ≤ L := (dist_nonneg.trans hlen.le).trans (mem_allowedMoves.mp hs).2
  have hy : y ∈ Metric.closedBall x L := by rw [Metric.mem_closedBall,dist_comm,hlen]; exact (mem_allowedMoves.mp hs).2
  exact ((hl d hd x).dist_eq ⟨x,Metric.mem_closedBall_self hL⟩ ⟨y,hy⟩).trans hlen

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellFragmentWords

/-! # Word records inside the sparse generator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape RationalHitting.StackLanguage

variable {K : Type} [DecidableEq K]

private theorem bank_set (r : Fragment K) (s : Stacks K) (k : K) (xs : List Bool) :
    Function.update (r.bank s) (.inl k) xs = r.bank (Function.update s k xs) := by
  funext i
  cases i with
  | inl j => by_cases h : j = k <;> simp [bank, h]
  | inr j => simp [bank]

private theorem bank_temp (r : Fragment K) (s : Stacks K) (k : r.Scratch) :
    Function.update (r.bank s) (.inr k) [] = r.bank s := Function.update_eq_self (.inr k) (r.bank s)

/-- Copy a stack verbatim, overwriting the destination. -/
def copyWord (src dst : K) : Fragment K where
  Scratch := Unit
  body := Structured.lower (copy (.inl src) (.inl dst) (.inr ()))

/-- A copy reads the source once and clears any preceding destination value. -/
theorem copyWord_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) :
    ∃ t ≤ 2*(7*(s src).length+2*(s dst).length+7),
      (copyWord src dst).Runs t s (Function.update s dst (s src)) := by
  let r := copyWord src dst
  have h := eval_copy (a := Sum.inl src) (b := Sum.inl dst) (tmp := Sum.inr ())
    (by simpa) (by simp) (by simp) (r.bank s)
  obtain ⟨t,ht,hr⟩ := Structured.run h
  erw [bank_set r s dst (s src), bank_temp r _ ()] at hr
  exact ⟨t, ht, hr⟩

/-- Add a framed copy of the source to the front of the destination, consuming the source. -/
def prepend (src dst : K) : Fragment K where
  Scratch := Unit
  body := Structured.lower (prependRecord (.inl src) (.inl dst) (.inr ()))

/-- Framing one input field uses six source scans plus fixed control overhead. -/
theorem prepend_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) :
    ∃ t ≤ 2*(6*(s src).length+5), (prepend src dst).Runs t s
      (Function.update (Function.update s src []) dst (codeWord (s src) ++ s dst)) := by
  let r := prepend src dst
  have h := eval_prependRecord (a := Sum.inl src) (b := Sum.inl dst) (tmp := Sum.inr ())
    (by simpa) (by simp) (by simp) (r.bank s) rfl
  obtain ⟨t,ht,hr⟩ := Structured.run h
  erw [bank_set r s src [], bank_set r _ dst (codeWord (s src) ++ s dst)] at hr
  exact ⟨t,ht,hr⟩

private def splitPorts (src dst : K) : Fin 3 → K ⊕ Unit := threeRegs (.inl src) (.inl dst) (.inr ())

/-- Remove one self-delimiting word from the source, putting its digits in order on the
empty destination and retaining the unconsumed suffix on the source. -/
def split (src dst : K) : Fragment K where
  Scratch := Unit
  body := (Structured.lower (splitPair (K := Fin 3) 1 0 2)).onPorts (splitPorts src dst)

/-- Extraction costs depend on the extracted word; subsequent records are never scanned. -/
theorem split_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) (x rest : List Bool)
    (hs : s src = codeWord x ++ rest) (he : s dst = []) :
    ∃ t ≤ 2*(7*x.length+10), (split src dst).Runs t s
      (Function.update (Function.update s src rest) dst x) := by
  obtain ⟨t, ht, hr⟩ := Structured.run (eval_splitPair (K := Fin 3) (a := 1) (b := 0) (tmp := 2)
    (by decide) (by decide) (by decide) x rest)
  refine ⟨t, ht, ?_⟩
  apply (Structured.lower (splitPair (K := Fin 3) 1 0 2)).runs_onPorts_framed (ports := splitPorts src dst) (threeRegs_inj (a := (Sum.inl src : K ⊕ Unit)) (b := .inl dst) (c := .inr ()) (by simpa : Sum.inl src ≠ (Sum.inl dst : K ⊕ Unit))
    (by simp) (by simp)) hr
  · intro i
    fin_cases i
    · change s src = single (0 : Fin 3) (codeWord x ++ rest) 0
      simpa using hs
    · change s dst = single (0 : Fin 3) (codeWord x ++ rest) 1
      simpa [single] using he
    · change [] = single (0 : Fin 3) (codeWord x ++ rest) 2
      simp [single]
  · intro i
    fin_cases i
    · change Function.update (Function.update s src rest) dst x src = both (1 : Fin 3) 0 x rest 0
      simp [both, hd]
    · change Function.update (Function.update s src rest) dst x dst = both (1 : Fin 3) 0 x rest 1
      simp [both, single]
    · change [] = both (1 : Fin 3) 0 x rest 2
      simp [both, single]
  · intro j hn
    cases j with
    | inr j => rfl
    | inl j =>
      have h₁ : src ≠ j := by intro h; exact hn 0 (by simp [splitPorts, threeRegs, h])
      have h₂ : dst ≠ j := by intro h; exact hn 1 (by simp [splitPorts, threeRegs, h])
      change Function.update (Function.update s src rest) dst x j = s j
      rw [Function.update_of_ne h₂.symm, Function.update_of_ne h₁.symm]

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochNeighbors

/-!
# Uniformly bounded neighborhoods for the concrete output midpoints

The same finite list of relative deck moves works on every sufficiently deep
level. A source and destination within a fixed radius have tile addresses
related by one such move per surface factor. In particular, expanding a seed
into its actual paid profile changes the tile concentration by a bounded
factor independent of the number of tiles and of the wire widths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Cover Shortening Crossing Finset
open scoped Classical

variable {I T B : Type*} [Fintype I] [Group T] [Fintype T] [Fintype B]

/-- Donor addresses for an output tile: all relative bins of any tile that can
reach the output by one of the finite list of local moves. -/
noncomputable def donorNeighbors (moves : Finset T) (o : T) : Finset (T × B) :=
  (moves.image (fun m => o*m⁻¹)) ×ˢ Finset.univ

omit [Fintype T] in
/-- The number of eligible donor addresses is uniform in the output tile. -/
theorem donorNeighbors_card (moves : Finset T) (o : T) :
    (donorNeighbors (B := B) moves o).card ≤ moves.card * Fintype.card B := by
  rw [donorNeighbors, card_product, card_univ]
  exact Nat.mul_le_mul_right _ card_image_le

omit [Fintype T] in
/-- A local move puts the donor in the destination's bounded list. -/
theorem mem_donorNeighbors (moves : Finset T) {m : T} (hm : m ∈ moves) {a : T × B} {o : T}
    (ho : o = a.1*m) : a ∈ donorNeighbors moves o :=
  mem_product.mpr ⟨mem_image.mpr ⟨m,hm,by rw [ho,mul_inv_cancel_right]⟩,mem_univ _⟩

/-- Each donor can enter at most one output tile per move. -/
theorem donorNeighbors_fanOut (moves : Finset T) (a : T × B) :
    (univ.filter fun o => a ∈ donorNeighbors moves o).card ≤ moves.card := by
  apply (card_le_card (t := moves.image (fun m => a.1*m)) ?_).trans card_image_le
  intro o ho
  obtain ⟨m,hm,ha⟩ := mem_image.mp (mem_product.mp (mem_filter.mp ho).2).1
  exact mem_image.mpr ⟨m,hm,by rw [← ha,inv_mul_cancel_right]⟩

variable {d : ℕ}

/-- The tile name of a position in the product quotient. -/
noncomputable def productTileName (d : ℕ) (x : SurfaceHost I (d+1)) : I → Deck (d+1) :=
  fun i => surfaceAddress d (x i)

/-- A single multiplicity bound works for the tile names of all nearby point
pairs in every cover, including product directions with zero components. -/
theorem exists_local_deck_moves (ρ : ℝ) :
    ∃ M : ℕ, ∀ d, ∃ moves : Finset (I → Deck (d+1)), moves.card ≤ M ∧
      ∀ x y : SurfaceHost I (d+1), dist x y ≤ ρ →
        ∃ m ∈ moves, productTileName d y = productTileName d x * m := by
  classical
  obtain ⟨_,base,_,_,h⟩ := finite_rounding_moves ρ
  refine ⟨base.card ^ Fintype.card I, ?_⟩
  intro d
  let project (f : I → ↥base) (i : I) : Deck (d+1) := ((f i).val : Deck (d+1))
  let moves := univ.image project
  refine ⟨moves,?_,?_⟩
  · exact card_image_le.trans (by simp)
  · intro x y hxy
    choose m hm he using fun i => h d (x i) (y i) ((PiLp.dist_apply_le x y i).trans hxy)
    let f (i : I) : ↥base := ⟨m i,hm i⟩
    exact ⟨project f,mem_image_of_mem _ (mem_univ f),funext he⟩

variable {D : ℕ}

/-- Every inserted site, including local selector boxes, lies within one
radius of the representative crossing center in the lifted hyperbolic host. -/
theorem SeedChart.dist_atSite_center (c : SeedChart I D) (hr : 0 ≤ c.radius)
    (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1) : dist (c.atSite z) c.center ≤ c.radius := by
  rw [show c.center = shiftTo c.center (productChart 0) from (shiftTo_chart_zero _).symm]
  change dist (shiftTo c.center (productChart (c.radius • c.axes z)))
    (shiftTo c.center (productChart 0)) ≤ _
  rw [(shiftTo_isometry _).dist_eq]
  apply (productChart_dist_le _ _).trans
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,c.axes.norm_map]
  exact mul_le_of_le_one_right hr hz

/-- The intended geodesic terminal is exactly one radius from the seed center. -/
theorem SeedChart.dist_atTerminal_center (c : SeedChart I D) (hr : 0 ≤ c.radius)
    (p : Fin D × Bool) : dist (c.atTerminal p) c.center = c.radius := by
  have h0 (u : PiLp 2 (fun _ : I => ℂ)) : productLine u 0 = productChart 0 := by
    ext1 i
    change tangentLine (unitDirection (u i)) (0 * ‖u i‖) = tangentChart 0
    simp [tangentLine]
  let v := c.axes (antipodalPosition p)
  have hv : ‖v‖ = 1 := by
    rw [show ‖v‖ = ‖antipodalPosition p‖ from c.axes.norm_map _]
    rcases p with ⟨i,b⟩; cases b <;> simp [antipodalPosition]
  calc
    _ = dist (shiftTo c.center (productLine v c.radius)) (shiftTo c.center (productLine v 0)) := by
      rw [h0,shiftTo_chart_zero]; rfl
    _ = _ := by rw [(shiftTo_isometry _).dist_eq,dist_productLine,sub_zero,abs_of_nonneg hr,hv,mul_one]

/-- A midpoint of a new quotient cable stays within a bounded neighborhood
when both endpoints are near the representative. This needs only the two
actual endpoint distances; the network may have cycles winding in the quotient. -/
theorem midpoint_near_center {Q : Type*} [PseudoMetricSpace Q] {a b o mid : Q}
    {r err : ℝ} (ha : dist a o ≤ r) (hb : dist b o ≤ r+err)
    (hm : dist mid a ≤ dist a b / 2) :
    dist mid o ≤ 2*r + err/2 := by
  have htriangle := dist_triangle a o b
  rw [dist_comm o b] at htriangle
  linarith only [dist_triangle mid a o, htriangle,ha,hb,hm]

end Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverSiteMotionNeighbors

/-!
# Uniform fan-in and fan-out at the final site rounding

Fix a segment radius and a denominator. The source point determines one source
site, and the motion sends its neighborhood into a bounded neighborhood of
the image of that site. Conversely, every destination site has a fixed finite
number of inverse images. Lifting its neighborhood to those points bounds
the number of possible source tiles independently of the level and pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Finset Set UpperHalfPlane BorderVNP.Cover.Frame
open scoped Classical

/-- The surface address at any specified positive level, including noncanonical sums
of depths. -/
noncomputable def addressAt : (d : ℕ) → 0 < d → Surface d → Deck d
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | d+1, _ => surfaceAddress d

/-- The surface site of an address at any positive level. -/
noncomputable def siteAt : (d : ℕ) → 0 < d → Deck d → Surface d
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | d+1, _ => deckSite d

/-- Every endpoint is within a fixed distance of its own site, uniformly in the depth. -/
theorem uniform_site_distance : ∃ R ≥ (0:ℝ), ∀ d (x : Surface (d+1)), dist x (roundedSite d x) ≤ R := by
  obtain ⟨R,hR,hb⟩ := dirichlet_bounded 1
  refine ⟨R,hR,?_⟩
  rintro d ⟨x⟩
  let u := Frame.toBaseTile x
  change dist (projectPoint _ x) (projectPoint _ (gammaSL 1 u⁻¹ • I)) ≤ R
  apply (dist_projectPoint_le _ _ _).trans
  rw [← dist_smul (gammaSL 1 u),map_inv,smul_inv_smul]
  exact hb (toBaseTile_mem x).1

private theorem site_distance_all : ∃ R ≥ (0:ℝ), ∀ l (hl : 0 < l) (x : Surface l),
    dist x (siteAt l hl (addressAt l hl x)) ≤ R := by
  obtain ⟨R,hR,h⟩ := uniform_site_distance
  refine ⟨R,hR,?_⟩
  rintro (_|l) hl x
  · omega
  · exact h l x

private theorem rounding_moves_all (r : ℝ) : ∃ M : Finset (gamma 1), ∀ l (hl : 0 < l)
    (x y : Surface l), dist x y ≤ r → ∃ m ∈ M,
      addressAt l hl y = addressAt l hl x * (m : Deck l) := by
  obtain ⟨_,M,_,_,h⟩ := finite_rounding_moves r
  refine ⟨M,?_⟩
  rintro (_|l) hl x y hxy
  · omega
  · exact h l x y hxy

/-- Uniform forward and inverse tile neighborhoods for moving all points within `ρ`
of a source point. The choices cover every possible source and endpoint at once. -/
theorem single_motion_neighbors (ρ : ℝ) (a : ℕ) : ∃ N : ℕ, ∀ d {g : SL} (hg : Clears g a),
    ∃ (forward : Deck (d+2+2*a) → Finset (Deck (d+2)))
      (backward : Deck (d+2) → Finset (Deck (d+2+2*a))),
      (∀ s, (forward s).card ≤ N) ∧ (∀ t, (backward t).card ≤ N) ∧
      ∀ x y : Surface (d+2+2*a), dist x y ≤ ρ →
        let s := addressAt (d+2+2*a) (by omega) x
        let t := addressAt (d+2) (by omega) (surfaceMotion hg (d+2) y)
        t ∈ forward s ∧ s ∈ backward t := by
  classical
  obtain ⟨R,_,hR⟩ := site_distance_all
  obtain ⟨M,hM⟩ := rounding_moves_all (R+ρ)
  let D : ℕ := (7^3)^(2*a)
  refine ⟨D*M.card,?_⟩
  intro d g hg
  let inLevel := d+2+2*a
  let outLevel := d+2
  let f := surfaceMotion hg (d+2)
  let X (t : Deck (d+2)) := {z : Surface (d+2+2*a) // f z = siteAt outLevel (by dsimp [outLevel]; omega) t}
  have hx (t : Deck (d+2)) : Nat.card (X t) = D := surfaceMotion_card hg d _
  let finX (t : Deck (d+2)) : Fintype (X t) := by
    have : Finite (X t) := Nat.finite_of_card_ne_zero ((hx t).trans_ne (by dsimp [D]; positivity))
    exact Fintype.ofFinite _
  let forward (s : Deck (d+2+2*a)) := M.image (fun m : gamma 1 =>
    addressAt outLevel (by dsimp [outLevel]; omega) (f (siteAt inLevel (by dsimp [inLevel]; omega) s)) * (m : Deck (d+2)))
  let backward (t : Deck (d+2)) := (Finset.univ : Finset (X t × ↥M)).image
    (fun p => addressAt inLevel (by dsimp [inLevel]; omega) p.1.val * (p.2.val : Deck (d+2+2*a)))
  refine ⟨forward,backward,?_,?_,?_⟩
  · intro s
    exact card_image_le.trans (Nat.le_mul_of_pos_left _ (by dsimp [D]; positivity))
  · intro t
    have hc : Fintype.card (X t) = D := (Nat.card_eq_fintype_card.symm).trans (hx t)
    exact card_image_le.trans (by simp [hc])
  · intro x y hxy
    dsimp only
    let z := f y
    let S := addressAt inLevel (by dsimp [inLevel]; omega) x
    let T := addressAt outLevel (by dsimp [outLevel]; omega) z
    have hforward : dist (f (siteAt inLevel (by dsimp [inLevel]; omega) S)) z ≤ R+ρ := by
      apply (surfaceMotion_dist_le hg _ _ _).trans
      have hxR := hR inLevel (by dsimp [inLevel]; omega) x
      rw [dist_comm] at hxR
      exact (dist_triangle _ x y).trans (add_le_add hxR hxy)
    obtain ⟨m,hm,e⟩ := hM outLevel (by dsimp [outLevel]; omega) _ _ hforward
    have hback : siteAt outLevel (by dsimp [outLevel]; omega) T ∈ Metric.closedBall (f x) (R+ρ) := by
      have hzR := hR outLevel (by dsimp [outLevel]; omega) z
      rw [dist_comm] at hzR
      have hzX : dist z (f x) ≤ ρ := by
        rw [dist_comm]; exact (surfaceMotion_dist_le hg _ _ _).trans hxy
      exact (dist_triangle _ z _).trans (add_le_add hzR hzX)
    rw [← surfaceMotion_closedBall hg (d+2) x] at hback
    obtain ⟨w,hw,hwf⟩ := hback
    obtain ⟨v,hv,ev⟩ := hM inLevel (by dsimp [inLevel]; omega) w x hw
    exact ⟨mem_image.mpr ⟨m,hm,e.symm⟩,
      mem_image.mpr ⟨(⟨w,hwf⟩,⟨v,hv⟩),mem_univ _,ev.symm⟩⟩

/-- The same relation simultaneously controls all coordinates of the product host. -/
private theorem product_neighbors (ρ : ℝ) (a : ℕ) (I : Type*) [Fintype I] [DecidableEq I] : ∃ N : ℕ,
    ∀ d (g : I → SL) (hg : ∀ k, Clears (g k) a),
      ∃ sources : (I → Deck (d+2)) → Finset (I → Deck (d+2+2*a)),
        (∀ t, (sources t).card ≤ N) ∧
        (∀ s, (Finset.univ.filter fun t => s ∈ sources t).card ≤ N) ∧
        ∀ x y : I → Surface (d+2+2*a), (∀ k, dist (x k) (y k) ≤ ρ) →
          (fun k => addressAt (d+2+2*a) (by omega) (x k)) ∈
            sources (fun k => addressAt (d+2) (by omega) (surfaceMotion (hg k) (d+2) (y k))) := by
  classical
  obtain ⟨B,hB⟩ := single_motion_neighbors ρ a
  refine ⟨B^(Fintype.card I),?_⟩
  intro d g hg
  choose f b hf hb hr using fun k => hB d (hg k)
  let src (t : I → Deck (d+2)) := (Fintype.piFinset (fun k => b k (t k))).filter
    fun s => ∀ k, t k ∈ f k (s k)
  refine ⟨src,?_,?_,?_⟩
  · intro t
    apply (card_filter_le _ _).trans
    rw [Fintype.card_piFinset,← Finset.card_univ,← Finset.prod_const]
    exact prod_le_prod fun k _ => hb k _
  · intro s
    apply (card_le_card (t := Fintype.piFinset (fun k => f k (s k))) ?_).trans
    · rw [Fintype.card_piFinset,← Finset.card_univ,← Finset.prod_const]
      exact prod_le_prod fun k _ => hf k _
    · intro t ht
      exact Fintype.mem_piFinset.mpr (mem_filter.mp (mem_filter.mp ht).2).2
  · intro x y hxy
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun k => (hr k _ _ (hxy k)).2),
      fun k => (hr k _ _ (hxy k)).1⟩

/-- The same relation simultaneously controls all coordinates of the product host. -/
theorem finite_product_motion_neighbors (ρ : ℝ) (a : ℕ) (I : Type*) [Fintype I] : ∃ N : ℕ,
    ∀ d (g : I → SL) (hg : ∀ k, Clears (g k) a),
      ∃ sources : (I → Deck (d+2)) → Finset (I → Deck (d+2+2*a)),
        (∀ t, (sources t).card ≤ N) ∧
        (∀ s, (Finset.univ.filter fun t => s ∈ sources t).card ≤ N) ∧
        ∀ x y : I → Surface (d+2+2*a), (∀ k, dist (x k) (y k) ≤ ρ) →
          (fun k => addressAt (d+2+2*a) (by omega) (x k)) ∈
            sources (fun k => addressAt (d+2) (by omega) (surfaceMotion (hg k) (d+2) (y k))) :=
  product_neighbors ρ a I

/-- The same relation simultaneously controls all coordinates of the product host. -/
theorem product_motion_neighbors (ρ : ℝ) (a q : ℕ) : ∃ N : ℕ,
    ∀ d (g : Fin q → SL) (hg : ∀ k, Clears (g k) a),
      ∃ sources : (Fin q → Deck (d+2)) → Finset (Fin q → Deck (d+2+2*a)),
        (∀ t, (sources t).card ≤ N) ∧
        (∀ s, (Finset.univ.filter fun t => s ∈ sources t).card ≤ N) ∧
        ∀ x y : Fin q → Surface (d+2+2*a), (∀ k, dist (x k) (y k) ≤ ρ) →
          (fun k => addressAt (d+2+2*a) (by omega) (x k)) ∈
            sources (fun k => addressAt (d+2) (by omega) (surfaceMotion (hg k) (d+2) (y k))) :=
  product_neighbors ρ a (Fin q)

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverSiteRoundingLaw

/-!
# Ideal position probabilities for site rounding

Take the normalized hyperbolic area of the canonical base tile in every
coordinate. One open null-boundary test contains all failures of simultaneous
site rounding and has probability at most a constant times the segment length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Finset MeasureTheory UpperHalfPlane
open scoped ENNReal

/-- The ideal position marginal in the product host, after returning each coordinate
to the base tile by its integral address. -/
noncomputable def productPositionLaw (q : ℕ) : Measure (Fin q → ℍ) :=
  Measure.pi fun _ => Frame.positionLaw 0

/-- A common linear probability estimate for every quotient level and every endpoint
pair in the product. The number of surface factors enters only by the union bound. -/
theorem product_rounding_test : ∃ C ≥ (0 : ℝ), ∀ (q : ℕ) (r : ℝ), 0 < r → 4*r ≤ 1 →
    ∃ T : Set (Fin q → ℍ), IsOpen T ∧ productPositionLaw q (frontier T) = 0 ∧
      productPositionLaw q T ≤ ENNReal.ofReal (q*C*r) ∧
      ∀ d (x y : Fin q → Surface (d+1)), (∀ i, dist (x i) (y i) ≤ r) →
        (fun i => roundedSite d (x i)) ≠ (fun i => roundedSite d (y i)) →
        (fun i => relativePosition d (x i)) ∈ T := by
  obtain ⟨K,hK,hT⟩ := surface_rounding_test
  let m := ((volume : Measure ℍ) (planeTile 0))⁻¹
  have hm : m ≠ ∞ := ENNReal.inv_ne_top.mpr (Frame.planeTile_volume_ne_zero 0)
  refine ⟨m.toReal*K,by positivity,?_⟩
  intro q r hr hr'
  obtain ⟨S,ho,hn,hp,hc⟩ := hT r hr hr'
  let E (i : Fin q) := (Function.eval i : (Fin q → ℍ) → ℍ) ⁻¹' S
  let T := ⋃ i, E i
  have he (i : Fin q) : MeasurePreserving (Function.eval i) (productPositionLaw q) (Frame.positionLaw 0) :=
    measurePreserving_eval (fun _ => Frame.positionLaw 0) i
  have hnull : Frame.positionLaw 0 (frontier S) = 0 := by
    apply le_zero_iff.mp
    exact (Frame.positionLaw_le 0 _).trans (by simp [hn])
  have hmass : Frame.positionLaw 0 S ≤ ENNReal.ofReal (m.toReal*K*r) := by
    calc
      Frame.positionLaw 0 S ≤ m * volume S := Frame.positionLaw_le 0 S
      _ ≤ m * ENNReal.ofReal (K*r) := by gcongr
      _ = ENNReal.ofReal (m.toReal*K*r) := by
        rw [mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hm]
  refine ⟨T,isOpen_iUnion (fun i => ho.preimage (continuous_apply i)),?_,?_,?_⟩
  · have hsub : frontier T ⊆ ⋃ i, frontier (E i) := by
      simpa [T] using (Finset.univ : Finset (Fin q)).frontier_biUnion_subset E
    apply measure_mono_null hsub (measure_iUnion_null fun i => ?_)
    have hfront : frontier (E i) ⊆ (Function.eval i : (Fin q → ℍ) → ℍ) ⁻¹' frontier S :=
      (show Continuous (Function.eval i : (Fin q → ℍ) → ℍ) from continuous_apply i).frontier_preimage_subset S
    apply measure_mono_null hfront
    rw [(he i).measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet, hnull]
  · calc
      _ ≤ ∑ i : Fin q, productPositionLaw q (E i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ : Fin q, ENNReal.ofReal (m.toReal*K*r) := Finset.sum_le_sum fun i _ => by
        rw [(he i).measure_preimage ho.measurableSet.nullMeasurableSet]; exact hmass
      _ = _ := by simp [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  · intro d x y hxy hne
    obtain ⟨i,hi⟩ : ∃ i, roundedSite d (x i) ≠ roundedSite d (y i) := by
      by_contra! h
      exact hne (funext h)
    exact mem_iUnion.mpr ⟨i,hc d _ _ (hxy i) hi⟩

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverConfigurationLaw

/-!
# Actual product-frame law for one ordered speed tuple

Each component contributes its base-tile position and physical angle; the
spin parameter is squared on passage to tangent directions. The independent
product of these coordinates splits into independent positions and angles.
The uniform permutation of the component speeds then gives the invariant
configuration law of the canonical bins.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Set Filter Hecke Epoch
open scoped Topology ENNReal Classical

variable {I : Type*} [Fintype I]

/-- Normalized law of centers in the product of the tie-resolved position tiles. -/
noncomputable def productPositions (I : Type*) [Fintype I] : Measure (HyperbolicHost I) :=
  (Measure.pi (fun _ : I => positionLaw 0)).map (WithLp.toLp 2)

instance (I : Type*) [Fintype I] : IsProbabilityMeasure (productPositions I) :=
  (Measure.isProbabilityMeasure_map_iff ((WithLp.measurable_toLp 2 _).aemeasurable)).mpr inferInstance

/-- The single factor contributes a base-tile position and the physical unit tangent angle. -/
noncomputable def positionAngle (q : Cosets (lattice 1)) : UpperHalfPlane × Circle :=
  let z := frameCoordinates (quotientRepresentative q)
  (z.1,z.2^2)

/-- The spin-to-angle map retains the product Haar law. -/
theorem positionAngle_preserving :
    MeasurePreserving positionAngle baseHaar ((positionLaw 0).prod angularHaar) :=
  (physicalAngle_preserving 0).comp quotient_coordinates_preserving

/-- Chart for a fixed ordered speed tuple in the full product host. -/
noncomputable def segmentChart (speed : I → ℝ) (p : Equiv.Perm I) (q : I → Cosets (lattice 1)) :
    HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) :=
  (WithLp.toLp 2 (fun i => (positionAngle (q i)).1), fromAngles speed p (fun i => (positionAngle (q i)).2))

omit [Fintype I] in
private theorem fromAngles_continuous (speed : I → ℝ) (p : Equiv.Perm I) :
    Continuous (fromAngles speed p) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  exact (continuous_const_smul (speed (p i))).comp (continuous_subtype_val.comp (continuous_apply i))

/-- Ideal law for a specified permutation before averaging over permutations. -/
noncomputable def classLaw (speed : I → ℝ) (p : Equiv.Perm I) :=
  (productPositions I).prod ((Measure.pi (fun _ : I => angularHaar)).map (fromAngles speed p))

/-- Recovery of the whole configuration from independent quotient Haar frames. -/
theorem segmentChart_preserving (speed : I → ℝ) (p : Equiv.Perm I) :
    MeasurePreserving (segmentChart speed p) (Measure.pi (fun _ : I => baseHaar)) (classLaw speed p) := by
  have each := measurePreserving_pi (fun _ : I => baseHaar)
    (fun _ => (positionLaw 0).prod angularHaar) (fun _ => positionAngle_preserving)
  have split := measurePreserving_arrowProdEquivProdArrow UpperHalfPlane Circle I
    (fun _ => positionLaw 0) (fun _ => angularHaar)
  have base : MeasurePreserving (WithLp.toLp 2 : (I → UpperHalfPlane) → HyperbolicHost I)
      (Measure.pi (fun _ : I => positionLaw 0)) (productPositions I) :=
    ⟨WithLp.measurable_toLp _ _,rfl⟩
  have dir : MeasurePreserving (fromAngles speed p) (Measure.pi (fun _ : I => angularHaar))
      ((Measure.pi (fun _ : I => angularHaar)).map (fromAngles speed p)) :=
    ⟨(fromAngles_continuous speed p).measurable,rfl⟩
  exact (base.prod dir).comp (split.comp each)

/-- The segment chart is continuous away from the finite union of factor seams. -/
theorem segmentChart_ae_continuous (speed : I → ℝ) (p : Equiv.Perm I) :
    ∀ᵐ q ∂Measure.pi (fun _ : I => baseHaar), ContinuousAt (segmentChart speed p) q := by
  have h (i : I) : ∀ᵐ q ∂Measure.pi (fun _ : I => baseHaar), ContinuousAt quotientRepresentative (q i) :=
    (Measure.quasiMeasurePreserving_eval _ i).ae quotientRepresentative_ae_continuous
  filter_upwards [Filter.eventually_all.mpr h] with q hq
  have each (i : I) : ContinuousAt (fun r : I → Cosets (lattice 1) => positionAngle (r i)) q := by
    have hc : ContinuousAt (fun r : I → Cosets (lattice 1) => frameCoordinates (quotientRepresentative (r i))) q :=
      frameCoordinates.continuous.continuousAt.comp
        ((hq i).comp (f := fun r : I → Cosets (lattice 1) => r i) (continuous_apply i).continuousAt)
    exact hc.fst.prodMk (hc.snd.pow 2)
  exact ((PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr fun i => (each i).fst)).prodMk
    ((fromAngles_continuous speed p).continuousAt.comp (continuousAt_pi.mpr fun i => (each i).snd))

private theorem mixed_product {X Y J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype J] (loc : Measure X) (m : J → Measure Y) [∀ j, SFinite (m j)] (c : ℝ≥0∞) :
    loc.prod (c • ∑ j, m j) = c • ∑ j, loc.prod (m j) := by
  rw [← Measure.sum_fintype m, ← Measure.sum_fintype (fun j => loc.prod (m j))]
  rw [Measure.prod_smul_right, Measure.prod_sum_right]

/-- Averaging the ordered speed tuple produces exactly the ideal joint law. -/
theorem jointLaw_eq_mixture (speed : I → ℝ) :
    (productPositions I).prod (idealDirectionLaw speed) =
      (Fintype.card (Equiv.Perm I) : ℝ≥0∞)⁻¹ • ∑ p, classLaw speed p := by
  let m (p : Equiv.Perm I) := (Measure.pi (fun _ : I => angularHaar)).map (fromAngles speed p)
  have (p : Equiv.Perm I) : IsFiniteMeasure (m p) := by unfold m; infer_instance
  exact mixed_product (productPositions I) m _

/-- Null boundaries of canonical bins are null in every permutation component. -/
theorem class_frontier_null (speed : I → ℝ) (p : Equiv.Perm I)
    {B : Set (HyperbolicHost I × PiLp 2 (fun _ : I => ℂ))}
    (hn : ((productPositions I).prod (idealDirectionLaw speed)) (frontier B) = 0) :
    classLaw speed p (frontier B) = 0 := by
  rw [jointLaw_eq_mixture, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hn
  have hsum := hn.resolve_left (ENNReal.inv_ne_zero.mpr (by simp))
  rw [Measure.finsetSum_apply, Finset.sum_eq_zero_iff] at hsum
  exact hsum p (Finset.mem_univ _)

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedPoolWords

/-! # The public bin directory for one simultaneous replacement

The prior scan supplies one binary population at every bin. Permuted counts are shared
between the computations of all direction pools, and each seed's block number and width
are retained once. Reading the width of the inverse seed permutation gives the prefix to
take at the corresponding direction of an old bin.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open VPVNP.VerifierNetwork ParseBatchSort Shortening.SeedIntervals
open scoped Classical

/-- Repeat a single Boolean fragment at a fixed array of input wire maps, sharing all
earlier gates and retaining each row of outputs. -/
theorem copies {I O σ A : Type*} [Fintype I] [Fintype O] [Fintype σ] [Fintype A]
    (f : Frame I O) (pins : A → I → σ) :
    ∃ joint : Frame σ (A × O), joint.size ≤ 1 + Fintype.card A * f.size ∧
      ∀ x a j, joint.eval x (a,j) = f.eval (x ∘ pins a) j := by
  let row (a : A) := f.subst (Frame.initial (pins a))
  obtain ⟨g,hg,he⟩ := Crossing.exists_parallelFrames row
  refine ⟨g.select (fun p => ⟨p.1,p.2⟩),?_,?_⟩
  · simpa [row] using hg
  · intro x a j
    rw [Frame.select_eval,he,Frame.subst_eval]
    congr 1
    funext i
    simp [Function.comp_apply]

/-- Count, direction-pool width, number of blocks, common seed width, and the selected
prefix for each direction in an old bin. -/
abbrev LocalWord (D : ℕ) := Fin 4 ⊕ Fin D

/-- Numerical values of the public words of the actual geometric allocator. -/
noncomputable def localWord {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ}
    (N : Crossing.Network D P bits) {A : Type} (bin : N.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (m : ℕ) (a : A) : LocalWord D → ℕ :=
  Sum.elim ![count N bin a, count N bin a / D, blocks N bin perm m a, common N bin perm m a]
    (take N bin perm m a)

/-- All bin records are computed by one DAG of linear size in the number of bins and
polynomial size in the binary word width. Every output denotes the actual geometric quantity. -/
theorem directory_frames (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C e : ℕ, ∀ w {A : Type} [Fintype A] (perm : Fin D → Equiv.Perm A),
      ∃ f : Frame (A × Fin w) (A × LocalWord D × Fin w),
        f.size ≤ 2 + Fintype.card A * (C*(w+1)^e) ∧
        ∀ {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
          (bin : N.Edge → Option A) (x : A × Fin w → Bool),
          (∀ a, value (fun j => x (a,j)) = count N bin a) →
          ∀ a f', value (fun j => f.eval x (a,f',j)) = localWord N bin perm m a f' := by
  obtain ⟨C,e, hs⟩ := seed_frames D m hm
  obtain ⟨C',e', hq⟩ := fixed_division_frames D (NeZero.pos _)
  refine ⟨C'+C,max e e',fun w A _ perm => ?_⟩
  obtain ⟨s,sc,se⟩ := hs w
  obtain ⟨d,dc,de⟩ := hq w
  obtain ⟨seeds,hsize,hseed⟩ := copies s (fun (a : A) (i : Fin D × Fin w) => (perm i.1 a,i.2))
  obtain ⟨pools,psize,hpool⟩ := copies d (fun (a : A) (j : Fin w) => (a,j))
  let raw := Crossing.parallelFrame (Frame.initial (id : A × Fin w → _))
    (Crossing.parallelFrame pools seeds)
  let pins : A × LocalWord D × Fin w → (A × Fin w) ⊕ ((A × Fin w) ⊕ (A × (Fin w ⊕ Fin w))) :=
    fun ⟨a,word,j⟩ => word.elim
      (fun k => ![Sum.inl (a,j), Sum.inr (.inl (a,j)),
        Sum.inr (.inr (a,.inl j)), Sum.inr (.inr (a,.inr j))] k)
      (fun i => Sum.inr (.inr ((perm i).symm a,.inr j)))
  refine ⟨raw.select pins,?_,?_⟩
  · have p : (w+1)^e ≤ (w+1)^(max e e') := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have p' : (w+1)^e' ≤ (w+1)^(max e e') := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have h1 := sc.trans (Nat.mul_le_mul_left C p)
    have h2 := dc.trans (Nat.mul_le_mul_left C' p')
    simp only [Frame.select_size,raw,Crossing.parallelFrame_size,Frame.initial_size,zero_add]
    calc
      _ ≤ (1 + Fintype.card A * (C' * (w+1)^(max e e'))) +
        (1 + Fintype.card A * (C * (w+1)^(max e e'))) :=
        Nat.add_le_add (psize.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _))
          (hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _))
      _ = _ := by ring
  · intro P bits N bin x hx a k
    have hbs (a : A) :
        value (fun j => seeds.eval x (a,.inl j)) = blocks N bin perm m a ∧
        value (fun j => seeds.eval x (a,.inr j)) = common N bin perm m a := by
      simp only [hseed, Function.comp_def]
      simpa only [Function.comp_def,hx,blocks,common] using
        se (fun p => x (perm p.1 a,p.2))
    have hp (a : A) : value (fun j => pools.eval x (a,j)) = count N bin a / D := by
      simp only [hpool, Function.comp_def]
      simpa only [Function.comp_apply, hx] using de (fun j => x (a,j))
    cases k with
    | inr i =>
      simpa [pins,raw,localWord,take] using (hbs ((perm i).symm a)).2
    | inl i =>
      fin_cases i
      · simpa [pins,raw,localWord] using hx a
      · simpa [pins,raw,localWord] using hp a
      · simpa [pins,raw,localWord] using (hbs a).1
      · simpa [pins,raw,localWord] using (hbs a).2

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenStaticTerminalCircuit

/-!
# Writing terminal-site names from the inverse seed permutation

For each candidate hook the axis is known from the static layout. A shared
Boolean circuit supplies the seed number. Two fixed-scale additions compute
the positive and negative terminal rows; the orientation selector can choose
either one without duplicating the circuit producing the seed numbers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticTerminalCircuit

open Packing Packing.Word ParseBatchSort VPVNP.VerifierNetwork StaticRows
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : Crossing.PaidIdentity K D m)

/-- The physical template row of one of the two signed terminals on the given axis. -/
noncomputable def terminalCode (d : Fin D) (side : Bool) : Fin (Fintype.card (TemplateSite e)) :=
  Fintype.equivFin (TemplateSite e) (.inr (.inl (d,side)))

/-- The reserved rectangle's address at a dynamic seed number. -/
noncomputable def address (oldSites : ℕ) (d : Fin D) (side : Bool) (seed : ℕ) : ℕ :=
  oldSites + ((terminalCode e d side).val + Fintype.card (TemplateSite e) * seed)

/-- This arithmetic address is the actual terminal site in the sewn network's
static row embedding. -/
theorem address_eq_siteRow {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} {oldSites seeds : ℕ} (old : p.layout.Site ↪ Fin oldSites)
    (seed : A ↪ Fin seeds) (a : A) (d : Fin D) (side : Bool) :
    address e oldSites d side (seed a).val =
      (siteRows e p old seed (.inr ⟨a,.inr (.inl (d,side))⟩)).val := rfl

/-- All addresses fit a single word whenever the static site rectangle fits. -/
theorem address_fits (oldSites seeds w : ℕ) (d : Fin D) (side : Bool) {seed : ℕ}
    (hs : seed < seeds) (hcapacity : siteCapacity e oldSites seeds ≤ 2^w) :
    address e oldSites d side seed < 2^w := by
  apply lt_of_lt_of_le _ hcapacity
  unfold address siteCapacity
  apply Nat.add_lt_add_left
  calc
    (terminalCode e d side).val + Fintype.card (TemplateSite e) * seed
        < Fintype.card (TemplateSite e) + Fintype.card (TemplateSite e) * seed :=
      Nat.add_lt_add_right (terminalCode e d side).isLt _
    _ = Fintype.card (TemplateSite e) * (seed+1) := by ring
    _ ≤ seeds * Fintype.card (TemplateSite e) := by
      rw [Nat.mul_comm seeds]
      exact Nat.mul_le_mul_left _ hs

private noncomputable def expression (oldSites : ℕ) (d : Fin D) (side : Bool) : WidthExpr Unit :=
  .binary .add (.const (oldSites + (terminalCode e d side).val))
    (PoolCircuit.scaleExpr () (Fintype.card (TemplateSite e)))

/-- Number of word-expression nodes per signed terminal; it depends only on the fixed template. -/
def nodeBudget : ℕ := (PoolCircuit.scaleExpr () (Fintype.card (TemplateSite e))).nodes + 2

private theorem expression_value (oldSites : ℕ) (d : Fin D) (side : Bool) (x : Unit → ℕ) :
    (expression e oldSites d side).eval x = address e oldSites d side (x ()) := by
  simp only [expression, WidthExpr.eval, Op.apply, PoolCircuit.scale_eval, address, Nat.add_assoc]

private theorem expression_fits (oldSites w : ℕ) (d : Fin D) (side : Bool) (x : Unit → ℕ)
    (hx : x () < 2^w) (haddr : address e oldSites d side (x ()) < 2^w) :
    (expression e oldSites d side).Fits w x := by
  unfold address at haddr
  refine ⟨by change oldSites + _ < _; omega, PoolCircuit.scale_fits _ _ _ _ hx (by omega), ?_⟩
  simpa only [Op.apply, WidthExpr.eval, PoolCircuit.scale_eval, Nat.add_assoc] using haddr

private theorem expression_nodes (oldSites : ℕ) (d : Fin D) (side : Bool) :
    (expression e oldSites d side).nodes = nodeBudget e := by
  change 1 + (PoolCircuit.scaleExpr () (Fintype.card (TemplateSite e))).nodes + 1 =
    (PoolCircuit.scaleExpr () (Fintype.card (TemplateSite e))).nodes + 2
  omega

/-- Compute both signed endpoint addresses for every candidate in parallel.
All candidates share the source frame, so its gates are charged once. -/
theorem exists_terminalFrame {U σ : Type*} [Fintype U] [Fintype σ] (oldSites : ℕ)
    (axis : U → Fin D) (w : ℕ) (source : Frame σ (U × Fin w)) :
    ∃ f : Frame σ (U × Bool × Fin w),
      f.size ≤ source.size + 1 + Fintype.card U * (2 * nodeBudget e * (100*(w+1)^2)) ∧
      ∀ (x : σ → Bool) (u : U) (side : Bool),
        let seed := value (fun j => source.eval x (u,j))
        address e oldSites (axis u) side seed < 2^w →
        value (fun j => f.eval x (u,side,j)) = address e oldSites (axis u) side seed := by
  let single (v : U × Bool) :=
    ((expression e oldSites (axis v.1) v.2).frame w).subst
      (Frame.initial (fun z : Unit × Fin w => (v.1,z.2)))
  obtain ⟨joint,hsize,heval⟩ := Crossing.exists_parallelFrames single
  let out (z : U × Bool × Fin w) : Σ _ : U × Bool, Fin w := ⟨(z.1,z.2.1),z.2.2⟩
  refine ⟨(joint.select out).subst source, ?_, ?_⟩
  · have hs (v : U × Bool) : (single v).size ≤ nodeBudget e * (100*(w+1)^2) := by
      simp only [single, Frame.subst_size, Frame.initial_size, zero_add]
      simpa only [expression_nodes] using (expression e oldSites (axis v.1) v.2).frame_size w
    have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hs v)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      nsmul_eq_mul] at h
    change (∑ v : U × Bool, (single v).size) ≤ (Fintype.card U * 2) *
      (nodeBudget e * (100*(w+1)^2)) at h
    have hsum : joint.size ≤ 1 + Fintype.card U * (2 * nodeBudget e * (100*(w+1)^2)) := by
      apply hsize.trans
      exact Nat.add_le_add_left (by simpa only [Nat.mul_assoc] using h) 1
    simp only [Frame.subst_size, Frame.select_size]
    omega
  · intro x u side seed h
    let z (i : Unit × Fin w) := source.eval x (u,i.2)
    let fields (i : Unit) := value (fun j => z (i,j))
    have hv : (fun j => ((joint.select out).subst source).eval x (u,side,j)) =
        ((expression e oldSites (axis u) side).frame w).eval z := by
      funext j
      simp [Frame.subst_eval, out, heval, single, z]
      congr 1
      funext i
      simp
    rw [hv]
    exact ((expression e oldSites (axis u) side).frame_value w z
      (expression_fits e oldSites w (axis u) side fields (value_lt _) h)).trans
      (expression_value e oldSites (axis u) side fields)

end Shortening.StaticTerminalCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDeckScoreCost

/-! # Output-linear bit costs of one conditional deck digit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

/-- Sorting-and-scan overhead is cubic in the index and record widths per physical lane. -/
theorem queryCost_le (b k w : ℕ) : queryCost b k w ≤ 2^b * (150*(b+k+w+1)^3) := by
  unfold queryCost
  apply Nat.mul_le_mul_left
  ring_nf
  omega

/-- Logarithmic batch widths together with the numerical input width control all score words. -/
def workBits (B G H : Type*) [Fintype B] [Fintype G] [Fintype H] (k w : ℕ) :=
  batchBits G H + batchBits (B × H) Unit + k + w + 1

private theorem padded_le (U Q : Type*) [Fintype U] [Fintype Q] :
    2^(batchBits U Q) ≤ 2*(Fintype.card U + Fintype.card Q + 1) := by
  by_cases h : 0 < Fintype.card U + Fintype.card Q
  · exact (PackedHistogram.layout_size U Q h).le.trans (by omega)
  · have hz : Fintype.card U + Fintype.card Q = 0 := by omega
    simp [batchBits, hz]

/-- A per-child estimate linear in the tile counts, up to a polynomial in the input word
width and the logarithms of the batch lengths. The factor involving the number of relative
bins is fixed throughout the product-cover tower. -/
theorem childCost_le (B G H : Type*) [Fintype B] [Fintype G] [Fintype H] (k w C e : ℕ) :
    childCost B G H k w C e ≤
      2 + 600*Fintype.card B*(Fintype.card G+Fintype.card H+1)*(workBits B G H k w)^3 +
      Fintype.card B*Fintype.card H*C*(w+1)^e +
      2400*(Fintype.card B*Fintype.card H+2)*(workBits B G H k w)^3 := by
  let b₁ := batchBits G H
  let b₂ := batchBits (B × H) Unit
  let L := workBits B G H k w
  have h₁ : b₁+k+w+1 ≤ L := by simp [b₁, L, workBits]
  have hwidth : scoreBits B H w = 2*w+b₂ := by simp [sumBits, batchBits, b₂]
  have h₂ : b₂+0+scoreBits B H w+1 ≤ 2*L := by rw [hwidth]; dsimp [L,workBits,b₂]; omega
  have q₁ : queryCost b₁ k w ≤ (2*(Fintype.card G + Fintype.card H + 1))*(150*L^3) :=
    (queryCost_le ..).trans (Nat.mul_le_mul (padded_le G H)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _)))
  have q₂ : queryCost b₂ 0 (scoreBits B H w) ≤
      (2*(Fintype.card B*Fintype.card H+2))*(150*(2*L)^3) := by
    apply (queryCost_le ..).trans
    apply Nat.mul_le_mul _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ _))
    simpa only [Fintype.card_prod, Fintype.card_unit, Nat.add_assoc] using padded_le (B × H) Unit
  change 1 + (2*Fintype.card B)*queryCost b₁ k w +
    (1 + Fintype.card (B × H)*(C*(w+1)^e) + queryCost b₂ 0 (scoreBits B H w)) ≤ _
  calc
    _ ≤ 1 + (2*Fintype.card B)*((2*(Fintype.card G+Fintype.card H+1))*(150*L^3)) +
        (1 + Fintype.card (B × H)*(C*(w+1)^e) + (2*(Fintype.card B*Fintype.card H+2))*(150*(2*L)^3)) := by
      gcongr
    _ = _ := by simp only [Fintype.card_prod, L]; ring

end PackedDeckScore

end BorderVNP
end Computability
end OAI

end
