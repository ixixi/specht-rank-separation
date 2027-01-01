module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0240
public import OAI.Computability.BorderVNP.PlaneProof.S0211
public import OAI.Computability.BorderVNP.PlaneProof.S0186
public import OAI.Computability.BorderVNP.PlaneProof.S0195
public import OAI.Computability.BorderVNP.PlaneProof.S0218
public import OAI.Computability.BorderVNP.PlaneProof.S0227
public import OAI.Computability.BorderVNP.PlaneProof.S0226
public import OAI.Computability.BorderVNP.PlaneProof.S0204
public import OAI.Computability.BorderVNP.PlaneProof.S0129
public import OAI.Computability.BorderVNP.PlaneProof.S0241
public import OAI.Computability.BorderVNP.PlaneProof.S0096

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedGridLanes

/-! # Trivalence and the size of the physical fine tables after routing -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Shortening Finset
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] (N : Network D P (fun _ => 1))

private theorem degree_eq (v : N.Site) : N.bitDegree v =
    (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card +
      (univ.filter fun p => N.attach p = v).card := by
  unfold bitDegree
  simp only [card_eq_sum_ones,sum_filter]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr]
  conv_lhs => arg 2; rw [Fintype.sum_prod_type_right,Fintype.sum_bool]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  rw [Nat.add_comm (∑ a : P, _) _, Nat.add_comm (∑ e : N.Edge, _) (∑ e : N.Edge, _)]
  congr 1

private theorem local_records_one (v : N.Site) :
    localRecords N false (fun _ => 0) (fun _ => 0) (· = v) = 1+N.bitDegree v := by
  rw [degree_eq]
  simp only [localRecords,testedWidth,boxCost,recordCost, Bool.false_eq_true, ite_false,
    Nat.add_zero,Nat.zero_add,card_eq_sum_ones,sum_filter]
  simp only [sum_ite_eq',mem_univ,ite_true]
  omega

/-- A loop has two port incidences and only one shared tensor argument. Thus the number
of one-bit input lanes of a table is at most the incidence degree used by Lemma 2.3. -/
theorem lane_count_le (unit : ∀ e, N.width e = 1) (v : N.Site) :
    Fintype.card (CellBox.Lane N v) ≤ N.bitDegree v := by
  rw [degree_eq]
  simp only [CellBox.Lane,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,unit,
    sum_const,card_univ,nsmul_eq_mul,Nat.mul_one,Fintype.card_subtype]
  apply Nat.add_le_add_right
  simp only [card_eq_sum_ones,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases hs : N.src e = v <;> by_cases hd : N.dst e = v <;> simp [hs,hd]

/-- Every physical cable of a routed trivalent batch is still a bit cable, and every
equality box has two port incidences. The incidence count of an old site is preserved. -/
theorem trivalent_subdivide (tri : N.Trivalent) (routes : N.WireRoutes) :
    (N.subdivide routes).Trivalent := by
  refine ⟨fun e => tri.1 e.1, fun v => ?_⟩
  have hr := BorderVNP.Cover.subdivision_records_eq N routes false (fun _ => 0)
    (fun _ => 0) (· = v)
  have hs := (N.subdivide routes).local_records_one v
  have hz : (Sum.elim (fun _ : N.Site => 0) (fun _ : (e : N.Edge) × Fin (routes.interior e) => 0)) =
      (fun _ => (0:ℕ)) := by funext i; cases i <;> rfl
  rw [hz] at hr
  replace hr := hs.symm.trans hr
  cases v with
  | inl a =>
    have he : (fun i : N.Site => (Sum.inl i : (N.subdivide routes).Site) = .inl a) = (· = a) := by
      funext i; simp
    erw [he,local_records_one] at hr
    simp only [reduceCtorEq,ite_false,sum_const_zero,Nat.add_zero] at hr
    have hd := tri.2 a
    omega
  | inr p =>
    have hs : localRecords N false (fun _ => 0) (fun _ => 0)
        (fun i => (Sum.inl i : (N.subdivide routes).Site) = .inr p) = 0 := by
      simp [localRecords,testedWidth]
    erw [hs,Nat.zero_add] at hr
    have hh : (∑ q : (e : N.Edge) × Fin (routes.interior e), if
        (Sum.inr q : (N.subdivide routes).Site) = .inr p then 1+2*recordCost false (N.width q.1) else 0) = 3 := by
      simp [recordCost]
    let cost (q : (e : N.Edge) × Fin (routes.interior e)) := if
        (Sum.inr q : (N.subdivide routes).Site) = .inr p then 1+2*recordCost false (N.width q.1) else 0
    have htot := (Fintype.sum_sigma cost).symm.trans hh
    have h3 : 1 + (N.subdivide routes).bitDegree (.inr p) = 3 := by
      apply hr.trans
      apply Eq.trans _ htot
      apply sum_congr rfl
      intro e _
      apply sum_congr rfl
      intro j _
      dsimp only [cost]
      split <;> split <;> simp_all [recordCost]
      exact ‹¬_› rfl
    omega

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFlatReplay

/-! # Flattening a replay on the physically installed terminal pack -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Replay

open Crossing Shortening Adaptive Packing PlacedStep
open scoped BigOperators Classical

universe u

variable {k steps exp D m : ℕ} [NeZero D] {I P Team Param Gadget E : Type}
    [Fintype I] [Fintype Team] [Fintype Param] [Field E]
    {bits : P → ℕ} {A : ℕ → Type u} {B : Fin steps → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ} {e : PaidIdentity E D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) E I (depth n)}

/-- Finiteness of the physical leaf port set at every tree height. -/
local instance flatReplayBatchFinite {n : ℕ} : Fintype (Port k Team n) := batchFinite k Team n

/-- Reorder each flat leaf's independently chosen private table into the
ordered physical tree of the geometry. -/
def flatInputs (leaf : A 0 → Network D P bits) :
    (n : ℕ) → (a : Fin (k^n) → A 0) → (∀ j, Tracked Team Param Gadget exp (leaf (a j))) →
      Inputs leaf Team Param Gadget exp n (leavesEquiv k (A 0) n a)
  | 0, _, t => t 0
  | n+1, a, t => fun i => flatInputs leaf n (fun j => a (copyIndex k n (i,j)))
      (fun j => t (copyIndex k n (i,j)))

omit [NeZero D] in
/-- The flat leaf values are precisely the independent input product. -/
theorem flat_input_value (leaf : A 0 → Network D P bits) (values : Gadget → E)
    (n : ℕ) (a : Fin (k^n) → A 0) (t : ∀ j, Tracked Team Param Gadget exp (leaf (a j)))
    (x : Ports (fun q : Fin (k^n) × P => bits q.2)) :
    inputValue leaf values n (leavesEquiv k (A 0) n a) (flatInputs leaf n a t) (nestedPorts bits k n x) =
      ∏ i, ((t i).valued values).tensor (fun p => x (i,p)) := by
  induction n with
  | zero => exact (Fintype.prod_unique (fun i : Fin 1 => ((t i).valued values).tensor (fun p => x (i,p)))).symm
  | succ n ih =>
    let f := fun i : Fin (k^(n+1)) => ((t i).valued values).tensor (fun p => x (i,p))
    have he := (copyIndex k n).prod_comp f
    rw [Fintype.prod_prod_type] at he
    refine Eq.trans ?_ he
    exact Finset.prod_congr rfl fun i _ => ih (fun j => a (copyIndex k n (i,j)))
      (fun j => t (copyIndex k n (i,j))) (fun p => x (copyIndex k n (i,p.1),p.2))

variable (F : Adaptive.Program (B := B) e view) (save : ProgramStorage F) (pos : e.Entry → Gadget)

/-- Replay the last step before its storage renumbering. This is the pack on
which the terminal geometric width and incidence estimates are stated. -/
noncomputable def executedTag :
    (n : ℕ) → (hn : n ≤ steps) → (a : Leaves k (A 0) n) →
      Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a →
      (q : (F.system.histories n hn a).Index) →
      Tracked (Port k Team n) Param Gadget exp (F.executed n ((F.system.histories n hn a).term q)).pack.layout
  | 0, _, _, t, _ => t
  | n+1, hn, a, t, q => by
    let hj := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => state F n hj.le (a j) (q.1 j)
    exact Tracked.output e pos (F.step i c)
      (fun j => replay F save pos n hj.le (a j) (t j) (q.1 j)) q.2

/-- All earlier stages may use the physical storage adapter, and the last
stage can be read on its true unrenumbered terminal layout. -/
theorem executed_tensor (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (t : Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a)
    (q : (F.system.histories n hn a).Index) (values : Gadget → E) (x : Ports (width bits k n)) :
    ((replay F save pos n hn a t q).valued values).tensor x =
      ((executedTag F save pos n hn a t q).valued values).tensor x := by
  cases n with
  | zero => rfl
  | succ n =>
    let hj := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => state F n hj.le (a j) (q.1 j)
    exact Storage.tracked_tensor (save i c q.2) _ values x

/-- The tagged terminal summand on the true final site pack, with row-major
batch labels and the identical public wires as the geometric bound. -/
noncomputable def terminal (a : Fin (k^steps) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout) (q : F.Hist a) :
    Tracked (Fin (k^steps) × Team) Param Gadget exp (flattenPack steps (F.terminal a q).pack).layout := by
  let s := executedTag F save pos steps le_rfl (leavesEquiv k (A 0) steps a)
    (flatInputs _ steps a t) q
  exact ⟨s.flat.tags,s.flat.words.relabel (portEquiv k Team steps).symm⟩

/-- The full one-epoch parameter-ring expansion, with its real histogram
indices, true terminal layouts and all original batch labels. -/
theorem terminal_sum (values : Gadget → E) (lookup : ∀ i, values (pos i) = e.entry i)
    (a : Fin (k^steps) → A 0) (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout)
    (x : Ports (fun q : Fin (k^steps) × P => bits q.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ q : F.Hist a, ((terminal F save pos a t q).valued values).tensor x := by
  let leaf := fun a => (view 0 a).pack.layout
  let tree := leavesEquiv k (A 0) steps a
  let t' := flatInputs leaf steps a t
  refine (flat_input_value leaf values steps a t x).symm.trans ?_
  refine (sum_replay F save pos values lookup steps le_rfl tree t' (nestedPorts bits k steps x)).trans ?_
  apply Finset.sum_congr rfl
  intro q _
  exact executed_tensor F save pos steps le_rfl tree t' q values (nestedPorts bits k steps x)

end Diagonal.CellEntries.Replay

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochRoundClosure

/-!
# Closing the one-epoch site estimate on actual physical histories

A fixed site budget and length-to-site coefficient are chosen before the
round count. A finite terminal template set, and the preparation constants
of those rounds, determine the common final motion list, site weight and
fan-in threshold. The resulting site potential is bounded on each attained
profile by half the largest of the original flat leaf potentials, plus the
tile-count term in (6.1). The exact tensor identity is on these same physical
layouts, with the original flat port ordering.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Shortening BorderVNP.Shortening.Adaptive BorderVNP.Shortening.PlacedStep
open BorderVNP.Packing BorderVNP.Shortening.Catalog BorderVNP.Crossing BorderVNP.Cover Filter Topology Finset
open scoped Classical

universe u

/-- Finiteness of the actual recursively nested port list. -/
@[instance_reducible] noncomputable def portFintype {k b : ℕ} {P : Type} [Fintype P] : Fintype (Port k P b) :=
  Fintype.ofEquiv (Fin (k^b) × P) (portEquiv k P b).symm

attribute [local instance] portFintype

/-- A physical starting state generated by exact subdivision of an input site pack. -/
structure InitialSites {I : Type} [Fintype I] {D d : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} [CommSemiring R]
    (p : PlacedPack D P bits R I d) (L : ℝ) {δ : ℝ} (hδ : 0 < δ) where
  /-- Original input algebraic pack. -/
  pack : Pack D P bits R
  /-- Site names and allowed moves of every active cable. -/
  routes : SiteRoutes pack I d L
  /-- The stored initial state is exactly its tensor-preserving subdivision. -/
  realizes : p = routes.initialPlacedPack hδ

/-- The flat tensor of all actual routed inputs agrees with the flat tensor of
their initial geodesic equality subdivisions. -/
theorem input_tensor {I : Type} [Fintype I] {D k b l : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} [CommSemiring K]
    {L δ : ℝ} {hδ : 0 < δ} (state : Fin (k^b) → PlacedPack D P bits K I l)
    (sites : ∀ a, InitialSites (state a) L hδ)
    (x : Ports (fun z : Fin (k^b) × P => bits z.2)) :
    (parallelPacks (fun i => (sites i).pack)).tensor x =
      (parallelPacks (fun i => (state i).pack)).tensor x := by
  calc
    _ = ∏ i, (sites i).pack.tensor (fun p => x (i,p)) := Network.parallel_value _ _ x
    _ = ∏ i, (state i).pack.tensor (fun p => x (i,p)) := by
      apply prod_congr rfl
      intro i _
      have hs := congrArg (fun z : PlacedPack D P bits K I l => z.pack.tensor) (sites i).realizes
      exact congrFun (((sites i).routes.tensor_subdivided δ).symm.trans hs.symm) _
    _ = _ := (Network.parallel_value _ _ x).symm

/-- The site conclusion of (6.1) on all concrete histograms. The remaining inputs are the
physical measurement witnesses of each prepared combining step and the finite terminal
segment catalog established on those very steps. -/
theorem actual_site_epoch {I : Type} [Fintype I] {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (hm : 0 < m) :
    ∃ L > (0:ℝ), (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) →
      s ∈ allowedMoves I L) ∧
    ∃ ν > (0:ℝ), ∃ h > (0:ℝ), ∃ b : ℕ, 0 < b ∧
    ∀ {δ : ℝ} (hδ : 0 < δ) (templates : Set (SegmentType I)), templates.Finite →
    ∃ (a H : ℕ) (A Cout : ℝ),
    ∀ (B : Fin b → Type) [∀ i, Fintype (B i)] (u v : Fin b → ℝ), (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) →
    ∃ weight > (0:ℝ), ∃ E > (0:ℝ), ∀ᶠ k : ℕ in atTop, ∃ hk : 0 < k,
    ∀ {P : Type} [Fintype P] {bits : P → ℕ} {states : ℕ → Type u} (depth : ℕ → ℕ)
      (view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j))
      (F : Program (B := B) e view)
      (V : ℝ), 0 ≤ V → (∀ i : Fin b, (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ V) →
      (∀ i c, Nonempty (Measurements (F.step i c) hk h ν (u i) (v i))) →
      ∀ (d : ℕ), depth b+1 = d+2+2*a → ∀ (flat : Fin (k^b) → states 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ),
      (∀ i : F.Hist flat, FitsCatalog (F.terminal flat i) templates (1/4)) →
      ∃ output : ∀ i : F.Hist flat, SiteOutput (F.terminal flat i) (d+1) L A Cout H,
        (∀ i, (output i).routes.potential weight / (k : ℝ)^b ≤
          maximumLeaf hk id (fun z => (sites z).routes.potential weight) / 2 + E*V) ∧
        ∀ x : Ports (fun z : Fin (k^b) × P => bits z.2),
          (parallelPacks (fun i => (sites i).pack)).tensor x =
            ∑ i : F.Hist flat, (flattenPack b (F.terminal flat i).pack).tensor x := by
  classical
  obtain ⟨C,hC,prepare⟩ := terminal_catalog_rounding
  obtain ⟨L,hL,hgen,final⟩ := prepare I (1/4) (by norm_num)
  obtain ⟨ν,hν,h,hh,scale⟩ := exists_physical_epoch (I := I) e hm
  obtain ⟨b,hb,epoch⟩ := scale L (Fintype.card I*C) hL.le (mul_nonneg (Nat.cast_nonneg (Fintype.card I)) hC)
  refine ⟨L,hL,hgen,ν,hν,h,hh,b,hb,?_⟩
  intro δ hδ templates hT
  obtain ⟨a,H,Cout,hout,finish⟩ := final templates hT
  refine ⟨a,H,Fintype.card I*C,Cout,?_⟩
  intro B _ u v hu hv
  obtain ⟨weight,hw,E,hE,event⟩ := epoch B u v (Fintype.card (Hop I L δ)) Cout hu hv (Nat.cast_nonneg _) hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [event] with k ek
  obtain ⟨hk,bound⟩ := ek
  refine ⟨hk,?_⟩
  intro P _ bits states depth view F V hV htiles hrows d hd flat sites fits
  let M := maximumLeaf hk id (fun z => (sites z).routes.potential weight)
  have hM : 0 ≤ M := by
    let i : Fin (k^b) := ⟨0,pow_pos hk _⟩
    obtain ⟨hn,hx⟩ := (sites i).routes.nonneg_width_concentration
    exact (add_nonneg hn (mul_nonneg hw.le hx)).trans (leaf_le_maximum hk id (fun z => (sites z).routes.potential weight) i)
  have start (i : Fin (k^b)) : (view 0 (flat i)).length ≤ M*L ∧ (view 0 (flat i)).concentration ≤
      M*(Fintype.card (Hop I L δ)/weight) := by
    rw [(sites i).realizes]
    exact ((sites i).routes.initial_placed_bounds hδ hL.le hw (leaf_le_maximum hk id (fun z => (sites z).routes.potential weight) i)).2
  let leaf := leavesEquiv k (states 0) b flat
  have est := bound depth view F M V hM hV htiles hrows leaf (allLeaves_of_flat _ b flat start)
  let output (i : F.Hist flat) : SiteOutput (F.terminal flat i) (d+1) L (Fintype.card I*C) Cout H := (finish hd (F.terminal flat i)
    (F.executed_canonical hb _) (fits i)).some
  refine ⟨output,?_,fun x => (input_tensor (fun j => view 0 (flat j)) sites x).trans (F.terminal_tensor flat x)⟩
  intro i
  obtain ⟨_,hW,hX⟩ := F.executed_coordinates b ((F.system.histories b le_rfl leaf).term i)
  apply le_trans _ (est i)
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold SiteRoutes.potential
  exact (add_le_add (output i).width_le (mul_le_mul_of_nonneg_left (output i).concentration_le hw.le)).trans_eq
    (by
      change Fintype.card I*C*(F.executed b _).length + weight*(Cout*(F.executed b _).concentration) = _
      rw [hW,hX]; ring)

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenActualRecordTemplate

/-!
# Actual measured stage preparations retaining the record certificate

The selected physical child labels, Hecke samples, canonical charts and
histogram network are shared by the length, concentration and record proofs.
Thus the same finite templates suffice for every tile depth, every positive
fan-in and every choice of input tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Framed Adaptive CombiningStep
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

set_option maxHeartbeats 900000 in
/-- A prepared bin system supplies a jointly measured stage and a uniform
physical record factor. The source labels and motion of a child tuple are
chosen once for all histogram branches and all site payloads. -/
theorem PreparedBins.stageTemplate_records {S : Finset (HyperbolicHost (Cube D))} {h H ν θ η : ℝ}
    (B : PreparedBins D S h η) (hm : 0 < m) (hh : 0 ≤ h) (hH : h ≤ H) (ht : 0 ≤ θ)
    (hθ : θ ≤ ν) (hsafe : θ ≤ 4) (hη : η ≤ θ/4) :
    ∃ t : StageTemplate e (Cube D) h H ν S, ∃ C : ℕ, t.HasRecordFactor C := by
  obtain ⟨n,l,u,v,hu,hv,run⟩ := (B.eventually_measured (K := K) hh hη).exists
  obtain ⟨C,records⟩ := B.result_localRecords_of_children e n hm hh ht
  have joint (d : ℕ) (hd : max 1 l ≤ d) {k : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
      (prep : ∀ i, Catalog.PlacedAt S h (child i)) :
      ∃ s : PlacedStep m B.Bin d child, Nonempty (PlacedStep.Measurements s hk H ν u v) ∧
        s.RecordFactor e C ∧ ∀ q : s.Index e, Catalog.PlacedAt (B.successorSites n e) h (s.result e q) := by
    cases d with
    | zero => omega
    | succ d =>
      let : NeZero k := ⟨Nat.ne_of_gt hk⟩
      obtain ⟨L,ω,g,hold,hchart,hproject,⟨measure⟩⟩ := run (d+1) ((le_max_right ..).trans hd) (m := m) hk child
        (fun i => (prep i).sites) (fun i => (prep i).short) (fun i => (prep i).midpoint)
      let s := B.placedStep child L ω g
      have wide : Nonempty (PlacedStep.Measurements s hk H ν u v) :=
        ⟨{measure with fits := s.placed.fits_mono _ s.bin s.perm s.positive hH hθ measure.fits}⟩
      refine ⟨s,wide,?_,?_⟩
      · intro fp
        exact records d child L ω g hold hchart hproject measure.fits
      · intro q
        obtain ⟨sites,cap⟩ := B.result_catalog child L ω g e (fun i => (prep i).sites)
          hold hchart hproject hsafe measure.fits q
        exact Catalog.PlacedAt.result e s q _ _ sites cap
  let t : StageTemplate e (Cube D) h H ν S := {
    Bin := B.Bin
    nextSites := B.successorSites n e
    word := n
    floor := max 1 l
    meanFactor := u
    motionFactor := v
    nonneg := ⟨hu,hv⟩
    run := fun d hd {_} hk {_ _} child prep => (joint d hd hk child prep).imp fun _ hs => ⟨hs.1,hs.2.2⟩ }
  exact ⟨t,C,joint⟩

/-- The common short scale works for every subsequent finite catalog, with
both measured rows and all physical records certified on one selected operation. -/
theorem exists_record_templates {H ν : ℝ} (hm : 0 < m) (hH : 0 < H) (hν : 0 < ν) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1/8 ∧ ∀ S : Finset (HyperbolicHost (Cube D)),
      ∃ t : StageTemplate e (Cube D) h H ν S, ∃ C : ℕ, t.HasRecordFactor C := by
  let θ := min ν 1
  have ht : 0 < θ := lt_min hν zero_lt_one
  let η := θ/4
  obtain ⟨h₀,hp,charts⟩ := exists_preparedBins (D := D) (show 0 < η from div_pos ht (by norm_num))
  let h := min (min H h₀) (1/8)
  have hh : 0 < h := lt_min (lt_min hH hp) (by norm_num)
  have small : h ≤ min H h₀ := min_le_left ..
  refine ⟨h,hh,min_le_right ..,?_⟩
  intro S
  obtain ⟨B⟩ := charts h ⟨hh,small.trans (min_le_right ..)⟩ S
  exact B.stageTemplate_records e hm hh.le (small.trans (min_le_left ..)) ht.le (min_le_left ..)
    ((min_le_right ν 1).trans (by norm_num)) le_rfl

/-- The entire relative site sequence and all its record constants are
chosen from the original catalog and finite number of rounds before
the fan-in, depth and physical leaf tuple. -/
theorem exists_record_path {H ν : ℝ} (hm : 0 < m) (hH : 0 < H) (hν : 0 < ν) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1/8 ∧ ∀ (b : ℕ) (initial : Finset (HyperbolicHost (Cube D))),
      ∃ path : StagePath b e (Cube D) h H ν, path.catalog 0 = initial ∧
      ∃ C : Fin b → ℕ, ∀ i, (path.pattern i).HasRecordFactor (C i) := by
  obtain ⟨h,hh,hshort,prep⟩ := exists_record_templates e hm hH hν
  refine ⟨h,hh,hshort,?_⟩
  intro b initial
  obtain ⟨path,hpath,hcert⟩ := exists_stage_path_with (e := e) b initial
    (fun _ t => ∃ C : ℕ, t.HasRecordFactor C) prep
  choose C hC using hcert
  exact ⟨path,hpath,C,hC⟩

end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalGridInput

/-! # The real input read by each packed bottom copy

A global assignment is extended once to the physical array of grouped tile words.
Selecting an outer pack and a bottom slice recovers the original team's fine input,
including its literal, shared exterior and pin fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Crossing Packing TeamContraction ParseBatch.Prewire

variable {R r t pins link inner n V : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (groups copies : ℕ) (h : groups*copies = R+1)

/-- Encoding an outer group and a bottom copy recovers the very same grouped
word and lane used by the copy's native external reader. -/
theorem groupedLane_copy (u : Fin groups) (i : Fin copies) (p : Fin r × Fin (publicWidth G)) :
    let a := Network.repeatLane (fun _ : Fin V => blockWidth (r*n) V) (wiredLane G V hV) copies (i,p)
    groupedLane G V hV groups copies h ((teamBlocks groups copies h).symm (u,i),p) =
      ⟨(u,a.1),a.2⟩ := by
  let e := teamBlocks groups copies h
  let f (t : Fin groups × Fin copies) :=
    let a := Network.repeatLane (fun _ : Fin V => blockWidth (r*n) V) (wiredLane G V hV) copies (t.2,p)
    (⟨(t.1,a.1),a.2⟩ : (Σ _ : Fin groups × Fin V, Fin (copies*blockWidth (r*n) V)))
  exact congrArg f (e.apply_symm_apply (u,i))

/-- Reading any bottom pack after extending the whole physical input recovers
the individual bits assigned to the teams in that pack. -/
theorem grouped_read (x : Ports (fun _ : PublicPort R r (G.program.length+t) link => 1))
    (u : Fin groups) (i : Fin copies) (p : Fin r × Fin (publicWidth G)) :
    let g := blockWidth (r*n) V
    let z := FineView.extend (groupedLane G V hV groups copies h) x
    Network.readExternal (fun _ : Fin V => copies*g)
      (Network.repeatLane (fun _ : Fin V => g) (wiredLane G V hV) copies)
      (fun a => z (u,a)) (i,p) 0 = x ((teamBlocks groups copies h).symm (u,i),p) 0 := by
  let a := Network.repeatLane (fun _ : Fin V => blockWidth (r*n) V) (wiredLane G V hV) copies (i,p)
  let z := FineView.extend (groupedLane G V hV groups copies h) x
  let bit (y : Σ _ : Fin groups × Fin V, Fin (copies*blockWidth (r*n) V)) := z y.1 y.2
  change bit ⟨(u,a.1),a.2⟩ = _
  rw [← groupedLane_copy G hV groups copies h u i p]
  exact FineView.extend_lane _ x _

/-- The copy selected by an outer pack and bottom-slice number sees precisely
the true prewired processor bit on the given shared exterior assignment and pin. -/
theorem grouped_publicBits (pin : Fin pins → Bool) (ext : Exterior R r link → Bool)
    (u : Fin groups) (i : Fin copies) (p : Fin r × Fin (publicWidth G)) :
    let g := blockWidth (r*n) V
    let z := FineView.extend (groupedLane G V hV groups copies h)
      (fun p _ => publicBits G p.1 pin ext p.2)
    Network.readExternal (fun _ : Fin V => copies*g)
      (Network.repeatLane (fun _ : Fin V => g) (wiredLane G V hV) copies)
      (fun a => z (u,a)) (i,p) 0 = publicBits G ((teamBlocks groups copies h).symm (u,i)) pin ext p :=
  grouped_read G hV groups copies h _ u i p

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicStageTrace

/-!
# A publicly selected sample produces its own measured stable-order crossing

The labels and sample choices are inputs, as are the public sparse row
IDs. The witness returns the physical geometry for this very tuple. The
joint bin counts, means and old vertex motions are evaluated before
reordering; its output and hooks are the ones selected after reordering.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Filter
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical Topology BorderVNP.Epoch.Cube

variable {D : ℕ} [NeZero D] {K : Type*} [Field K] {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η)
variable {k m d n rows : ℕ} {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)

/-- The physical (6.2) test for the decoded endpoint labels and the selected
motions, in the exact true finite sample law used by the child count banks. -/
def SampleDeviation (hk : 0 < k) (v : ℝ) : Prop :=
  let input := fun i => (child i).pack
  let active := fun i => (child i).active
  Real.sqrt (Fintype.card (Cube D → Deck (d+1))) * Real.sqrt (binEnergy fun a =>
    SeedIntervals.count (raw child).layout (B.publicBin child L ω) a / k -
    binMean input (B.tag (d := d+1) (n := n) input active L.kind L.lift) (sampleProb (d+1) n) a) ≤
    v * PlacedStep.childMaximum child hk / Real.sqrt k

variable (slot : (raw child).layout.Edge ↪ Fin rows)

/-- The traced actual step for prescribed labels, samples and public cable
rows. Its bin function and all new slot attachments are those of the
canonical installation on the publicly sorted merged network. -/
structure DenseTrace (s : Stage m B.Bin d child) where
  /-- Canonical placement with endpoint lifts for this sorted interval allocation. -/
  geometry : B.DensePlacement child L ω slot m
  /-- The chosen physical network step is exactly the installation from these data. -/
  realizes : s = B.densePlacedStep child L ω slot geometry
  /-- The old sites are the actual selected whole-pack motions. -/
  moved : geometry.old = movedOld (fun i => (child i).pack) ω (childSites child)
  /-- The fixed chart lookup uses the selected relative bins. -/
  chart : geometry.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart
  /-- Every inserted site uses the canonical tile deck projection. -/
  project : geometry.project = fun a => tileProject a.1

omit [Field K] in
set_option maxHeartbeats 1200000 in
/-- Fixed-sample geometry and measured (6.3) inputs for any actual public
row order. Only the measured deviation of the prescribed samples is
required. The shape, wire-width selection and moves never depend on local
field entries. -/
theorem eventually_dense_samples {θ : ℝ} (hh : 0 ≤ h) (hη : η ≤ θ/4) :
    ∀ᶠ n in atTop, ∃ floor : ℕ, ∃ u : ℝ, 0 ≤ u ∧ ∀ d ≥ floor, ∀ {k m rows : ℕ} (hk : 0 < k)
      {P : Type} {bits : P → ℕ} (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
      (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
      (slot : (raw child).layout.Edge ↪ Fin rows) (v : ℝ), B.SampleDeviation child L ω hk v →
      ∃ s : Stage m B.Bin d child, Nonempty (B.DenseTrace child L ω slot s) ∧
        Nonempty (Stage.Measurements s hk h θ u v) := by
  obtain ⟨l₂,dense⟩ := B.dense_fitted (K := K) hh hη
  filter_upwards [B.eventually_measured_samples (K := K) hh hη] with n run
  obtain ⟨l₁,u,hu,measured⟩ := run
  refine ⟨max l₁ l₂,u,hu,?_⟩
  intro d hd k m rows hk P bits child L ω slot v dev
  obtain ⟨rawG,old₁,chart₁,proj₁,⟨M⟩⟩ := measured d ((le_max_left ..).trans hd) (m := m) hk child L ω v dev
  obtain ⟨g,old₂,chart₂,proj₂,fit⟩ := dense d ((le_max_right ..).trans hd) (m := m) child L ω slot
  let s := B.densePlacedStep child L ω slot g
  let r := B.placedStep child L ω rawG
  refine ⟨s,⟨⟨g,rfl,old₂,chart₂,proj₂⟩⟩,?_⟩
  exact Stage.measurements_dense s r M rfl rfl (old₂.trans old₁.symm) (chart₂.trans chart₁.symm)
    (proj₂.trans proj₁.symm) fit

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochRoundDenseRecords

/-!
# Per-tile records of the publicly sorted dense physical step

The stable sorting of the merged real cable list preserves every moved
vertex record and both incident endpoint records. The dense midpoint
measurements feed the quotient sewing estimate on the selected dense
partition. The output records below are consequently those installed
on that same sorted histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open BorderVNP.Cover BorderVNP.Crossing BorderVNP.Shortening BorderVNP.Epoch BorderVNP.Shortening.SeedIntervals
open BorderVNP.Shortening.CombiningStep BorderVNP.Packing
open scoped Classical

variable {D m k d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (e : PaidIdentity K D m) (q : s.Index e)

/-- Prior record counts installed on the dense histogram's retained and new boxes. -/
noncomputable def resultPrior (prior : ∀ i, (child i).pack.layout.Site → ℕ) :
    (s.result e q).pack.layout.Site → ℕ :=
  sewnPrior e s.matched (p := pieces (m := m) s.input s.label s.perm)
    (partition s.input.layout s.label s.perm m) (bundle s.input.layout s.label s.perm m s.orient) q
    (fun v => prior v.1 v.2)

/-- Retained private data and term-table uses for the actual selected dense histogram. -/
noncomputable def resultPayload (payload : ∀ i, (child i).pack.layout.Site → ℕ) :
    (s.result e q).pack.layout.Site → ℕ :=
  sewnPayload e s.matched (p := pieces (m := m) s.input s.label s.perm)
    (partition s.input.layout s.label s.perm m) (bundle s.input.layout s.label s.perm m s.orient) q
    (fun v => payload v.1 v.2)

/-- The dense physical output's actual public or expanded records at a product tile. -/
noncomputable def resultLocalRecords [Fintype P] (expanded : Bool)
    (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (o : I → Deck (d'+1)) :=
  localRecords (s.result e q).pack.layout expanded (s.resultPrior e q prior) (s.resultPayload e q payload)
    (fun v => productTileName d' ((s.result e q).site v) = o)

/-- The uniform record-factor contract for the public-order normalized physical step. -/
def RecordFactor (C : ℕ) : Prop :=
  ∀ [Fintype P] (q : s.Index e) (ex : Bool) (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (M : ℕ),
    (∀ i t, localRecords (child i).pack.layout ex (prior i) (payload i)
      (fun v => productTileName d ((child i).site v) = t) ≤ M) →
    ∀ o, 1+s.resultLocalRecords e q ex prior payload o ≤ C*k*(1+M)

end PackedHistoryCircuit.Normalized.Stage

namespace Shortening.PreparedBins

open BorderVNP.Cover BorderVNP.Cover.Frame BorderVNP.Crossing BorderVNP.Epoch BorderVNP.Hecke
open BorderVNP.Packing Framed PackMotions CombiningStep BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (e : PaidIdentity K D m)

/-- For all sufficiently deep outputs, any physically measured stable-order step with the
chosen whole-pack motion satisfies the record certificate on its own installed histograms.
One factor works for all child layouts, row injections, fan-ins and original bit widths. -/
theorem dense_result_localRecords (n : ℕ) (hm : 0 < m) {ν : ℝ} (hh : 0 ≤ h) (hν : 0 ≤ ν) :
    ∃ C : ℕ, ∀ (d : ℕ), 0 < d → ∀ {k : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
      (s : Stage m B.Bin d child)
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n),
      s.placed.old = movedOld (fun i => (child i).pack) ω (childSites child) →
      ∀ {u v : ℝ}, Stage.Measurements s hk h ν u v → s.RecordFactor e C := by
  obtain ⟨C,cap⟩ := physical_quotient_record_cap (I := Cube D) (B := B.Bin) e hm h ν hh hν
  obtain ⟨N,move⟩ := moved_children_localRecords D n
  refine ⟨C*(1+N),?_⟩
  intro d hd k hk P bits child s ω hold u v measured
  cases d with
  | zero => omega
  | succ d =>
    intro _ q ex prior payload M oldCap o
    have moved := move d child ω prior payload ex M oldCap
    have dense (t : Cube D → Deck (d+2)) : localRecords s.input.layout ex
        (fun v => prior v.1 v.2) (fun v => payload v.1 v.2)
        (fun v => productTileName (d+1) (s.placed.old v) = t) ≤ N*k*M := by
      apply (Names.localRecords_denseLayout (raw child).layout s.slot ex (fun v => prior v.1 v.2)
        (fun v => payload v.1 v.2) (fun v => productTileName (d+1) (s.placed.old v) = t)).le.trans
      rw [hold]
      exact moved t
    have out := cap (d+1) s.input s.label s.perm s.orient s.placed measured.fits measured.oldMid
      (fun c a hc => (measured.midpoint c a hc).2) measured.center q ex
      (fun v => prior v.1 v.2) (fun v => payload v.1 v.2) (N*k*M) dense o
    have hbase : 1 ≤ (1+N)*k := by simpa using Nat.mul_le_mul (show 1 ≤ 1+N by omega) hk
    have hinc : N*k ≤ (1+N)*k := Nat.mul_le_mul_right k (by omega)
    calc
      _ ≤ C*(1+N*k*M) := out
      _ ≤ C*((1+N)*k+(1+N)*k*M) := Nat.mul_le_mul_left C (Nat.add_le_add hbase (Nat.mul_le_mul_right M hinc))
      _ = _ := by ring

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenDensePath

/-!
# Installing a prepared program on the requested public row names

The input and saved-output directories supply their stable sparse row slots.
Any certificate carried by the selected measured stage, such as its exact
frame samples or a physical record bound, remains attached to that stage in
the program. All stored successor networks are the dense reindexing of the
particular profile reached in that public row order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Shortening Packing Catalog
open scoped Classical

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {hCap hSaving ν : ℝ} {e : PaidIdentity K D m}

/-- A sparse public cable directory records the entire slot rectangle and the
stable occupied row of every real cable, including zero-width cables. -/
structure CableSlots {D : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (p : Pack D P bits K) where
  /-- Total number of rows, including padding. -/
  rows : ℕ
  /-- The occupied row of each real cable. -/
  number : p.layout.Edge ↪ Fin rows

/-- Canonical finite slots when an external consumer does not prescribe a directory. -/
noncomputable def CableSlots.all {D : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (p : Pack D P bits K) : CableSlots p :=
  ⟨Fintype.card p.layout.Edge,(Fintype.equivFin _).toEmbedding⟩

variable {S : Finset (HyperbolicHost I)}

/-- Move from the calculated input level of a stage to the level in its schedule. -/
theorem StageTemplate.atLevel (t : StageTemplate e I hCap hSaving ν S) {old next : ℕ}
    (he : old = next+2*t.word) (hf : t.floor ≤ next) (hk : 0 < k)
    (child : Fin k → PlacedPack D P bits K I old) (hc : ∀ i, PlacedAt S hCap (child i))
    (dir : CableSlots (raw child)) :
    ∃ s : Stage m t.Bin next child, s.rowCount = dir.rows ∧ (∀ x, (s.slot x).val = (dir.number x).val) ∧
      Nonempty (Stage.Measurements s hk hSaving ν t.meanFactor t.motionFactor) ∧
      ∀ q : s.Index e, PlacedAt t.nextSites hCap (s.result e q) := by
  subst old
  exact t.run next hf hk child hc dir.rows dir.number

namespace StagePath

variable (path : StagePath b e I hCap hSaving ν) (last high : ℕ)
variable (before : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val),
  CableSlots (raw (fun j => (c j).val)))
variable (after : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val)
  (s : Stage m (path.pattern i).Bin (path.depth last high (i.val+1)) (fun j => (c j).val))
  (q : s.Index e), CableSlots (s.result e q).pack)

/-- A program on the prepared levels and relative states of this exact path. -/
abbrev ProgramAt (P : Type) (bits : P → ℕ) (k last high : ℕ) :=
  Program (B := fun i => (path.pattern i).Bin) e (fun j (p : path.State P bits k last high j) => p.val)

set_option maxHeartbeats 1200000 in
/-- Install each selected measured stage along with any additional local
certificate. This chooses the stable input and storage directories before
reading the corresponding profile index. -/
theorem exists_program_with (hk : 0 < k)
    (cert : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val),
      Stage m (path.pattern i).Bin (path.depth last high (i.val+1)) (fun j => (c j).val) → Prop)
    (choose : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val),
      ∃ s : Stage m (path.pattern i).Bin (path.depth last high (i.val+1)) (fun j => (c j).val),
        s.rowCount = (before i c).rows ∧ (∀ x, (s.slot x).val = ((before i c).number x).val) ∧
        Nonempty (Stage.Measurements s hk hSaving ν (path.pattern i).meanFactor (path.pattern i).motionFactor) ∧
        cert i c s ∧ ∀ q : s.Index e, PlacedAt (path.pattern i).nextSites hCap (s.result e q)) :
    ∃ F : path.ProgramAt P bits k last high,
      (∀ i c, (F.stage i c).rowCount = (before i c).rows ∧ ∀ x, ((F.stage i c).slot x).val = ((before i c).number x).val) ∧
      (∀ i c, Nonempty (Stage.Measurements (F.stage i c) hk hSaving ν (path.pattern i).meanFactor (path.pattern i).motionFactor)) ∧
      (∀ i c, cert i c (F.stage i c)) ∧
      ∀ i c q, (F.advance i c q).val = ((F.stage i c).result e q).dense ((after i c (F.stage i c) q).number) := by
  choose s cap slot M extra closed using choose
  let good := fun j (p : PlacedPack D (Adaptive.Port k P j) (Adaptive.width bits k j) K I (path.depth last high j)) =>
    PlacedAt (path.catalog j) hCap p
  let size := fun i c q => (after i c (s i c) q).rows
  let number := fun i c q => (after i c (s i c) q).number
  have hc (i : Fin b) (c : Fin k → path.State P bits k last high i.val) (q : (s i c).Index e) :
      good (i.val+1) (((s i c).result e q).dense (number i c q)) := by
    change PlacedAt (path.catalog (i.val+1)) hCap _
    rw [path.next i]
    exact placedAt_dense _ (closed i c q) _
  exact ⟨Program.ofDenseClosed good s size number hc,fun i c => ⟨cap i c,slot i c⟩,M,extra,fun _ _ _ => rfl⟩

/-- A sufficient starting threshold supplies the calculated stage depths,
including the final site motion. -/
theorem levels_at_start (lastFloor : ℕ) (hh : path.threshold last lastFloor ≤ high) :
    path.depth last high 0 = high ∧
      lastFloor ≤ high - Adaptive.Levels.totalDrop (fun i => (path.pattern i).word) last ∧
      (∀ i : Fin b, (path.pattern i).floor ≤ path.depth last high (i.val+1)) ∧
      (∀ j, Fintype.card (I → Deck (path.depth last high j+1)) ≤ Fintype.card (I → Deck (high+1))) := by
  let w := fun i => (path.pattern i).word
  let l := high - Adaptive.Levels.totalDrop w last
  obtain ⟨hs,hl,hf⟩ := Adaptive.Levels.of_start w last lastFloor (fun i => (path.pattern i).floor) hh
  exact ⟨hs,hl,hf,fun j => (Adaptive.Levels.tiles_le_start w I l last j).trans_eq
    (congrArg (fun v => Fintype.card (I → Deck (v+1))) hs)⟩

end StagePath
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochTerminalLoads

/-!
# Terminal incidence for every candidate motion

Both ends of a charged cable read the same retained mass. This estimate
applies to the candidate selected by minimizing nonlocal integer width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open Cover Cover.Frame Shortening Finset
open scoped Classical

/-- Every cleared motion on the finite product satisfies the endpoint load bound,
including when the retained weights are chosen by testing the moved addresses. -/
theorem all_motion_loads (I : Type) [Fintype I] (ρ : ℝ) (a : ℕ) :
    ∃ N : ℕ, ∀ d (g : I → SL) (hg : ∀ i, Clears (g i) a)
      {W : Type} [Fintype W] (center : W → I → Surface (d+2+2*a))
      (ends : W × Bool → I → Surface (d+2+2*a)) (width keep : W → ℝ),
      (∀ j, 0 ≤ width j) → (∀ j, 0 ≤ keep j ∧ keep j ≤ width j) →
      (∀ b k, dist (center b.1 k) (ends b k) ≤ ρ) →
      let before (j : W) (i : I) := addressAt (d+2+2*a) (by omega) (center j i)
      let after (b : W × Bool) (i : I) := surfaceAddress (d+1) (surfaceMotion (hg i) (d+2) (ends b i))
      tileConcentration (tileMass after (fun b => keep b.1)) ≤
        2*N * tileConcentration (tileMass before width) := by
  classical
  let ι := (Fintype.equivFin I).symm
  obtain ⟨N,hN⟩ := rounding_load_bounds ρ a (Fintype.card I)
  refine ⟨N,?_⟩
  intro d g hg W _ center ends width keep hw hk hd before after
  let inp := ι.symm.arrowCongr (Equiv.refl (Deck (d+2+2*a)))
  let out := ι.symm.arrowCongr (Equiv.refl (Deck (d+2)))
  have H := (hN d (fun k => g (ι k)) (fun k => hg (ι k)) width (fun z : W × Bool => keep z.1)
    hw (fun z => hk z.1) (fun j k => center j (ι k)) (fun j k => ends j (ι k))
    (fun b k => hd b (ι k))).2
  change tileConcentration (tileMass (fun j => out (after j)) (fun b => keep b.1)) ≤
    N*Fintype.card Bool * tileConcentration (tileMass (fun j => inp (before j)) width) at H
  rw [Framed.relabel_tile_concentration out after,Framed.relabel_tile_concentration inp before] at H
  simpa only [Fintype.card_bool,Nat.cast_ofNat,mul_comm (N:ℝ) 2] using H

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedPieces

/-! # Physical interval list for a retained site

Each original cable contributes its compressed bands, using the chosen
source or destination hook when cut. A loop uses the source hook once.
Each attached exterior port contributes one intact interval. Both endpoints
of a slice are stable local addresses in consecutive incidence generations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.SeedIntervals Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P A : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (binName : S → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev G := (output e p bin perm positive first q).layout

/-- The clipped descriptor actually emitted for a charged or uncharged old cable. -/
noncomputable def priorDescriptor (z : p.layout.Edge) (b : Band D) : CutDescriptor :=
  match h : bin z with
  | none => frozenDescriptor p.layout 0 z b
  | some c => descriptor p.layout bin perm m binName (⟨z,h⟩ : {u // bin u = some c}) b

variable (v : p.layout.Site) (z : Incident p.layout v) (b : Band D)

omit [Fintype P] [Fintype S] [Field K] in
/-- The emitted interval width is exactly the live physical band width. -/
theorem priorSpan : (layout p.layout bin perm m).width (z.val,b) = (priorDescriptor (m := m) p bin perm binName z.val b).span := by
  unfold priorDescriptor
  split
  · rename_i h
    exact frozen_width p.layout bin perm m 0 z.val h b
  · rename_i c h
    exact descriptor_width p.layout bin perm m binName (⟨z.val,h⟩ : {u // bin u = some c}) b

omit [Fintype P] [Fintype S] [Field K] in
/-- Clipping preserves the public within-cable order, including empty frozen bands. -/
theorem priorOrdinal (k : Fin ((layout p.layout bin perm m).width (z.val,b))) :
    ((p.layout.bandOrder (label p.layout bin perm m) z.val b k).val).val =
      (priorDescriptor (m := m) p bin perm binName z.val b).localStart+k.val := by
  unfold priorDescriptor
  split
  · rename_i h
    cases b with
    | none => simpa [frozenDescriptor,CutDescriptor.localStart,cutOffset] using frozen_oldBit p.layout bin perm m z.val h k
    | some u =>
      have hk := k.isLt.trans_eq (frozen_width p.layout bin perm m 0 z.val h (some u))
      simp [frozenDescriptor,CutDescriptor.span,overlapWidth,cutOffset] at hk
  · rename_i c h
    exact bandOrder_eq_oldBit p.layout bin perm m binName (⟨z.val,h⟩ : {u // bin u = some c}) b k

omit [Fintype P] [Fintype S] [Field K] in
/-- The end of a clipped descriptor fits even if its band is empty. -/
theorem priorEnd :
    let row := priorDescriptor (m := m) p bin perm binName z.val b
    row.localStart+row.span ≤ p.layout.width z.val := by
  intro row
  have hw : row.width = p.layout.width z.val := by dsimp only [row,priorDescriptor]; split <;> rfl
  rw [← hw]
  simp only [CutDescriptor.localStart,CutDescriptor.span,overlapWidth,cutOffset]
  omega

variable {old next np : ℕ} (oldID : p.layout.Edge ↪ Fin old)
variable (nextID : (G e p bin perm positive first q).Edge ↪ Fin next) (portID : P ↪ Fin np)

/-- All compact equality rows of the site: one per incident cable band and one per attached port. -/
abbrev LayerRow := (Incident p.layout v × Band D) ⊕ Attached p.layout v

/-- Exterior attachments are inherited by the same old fine site. -/
def portOfOld (u : Attached p.layout v) : Attached (G e p bin perm positive first q) (.inl v) :=
  ⟨u.val,congrArg Sum.inl u.property⟩

/-- Public interval between the exact old and successor incidence arrays. -/
noncomputable def layerSlice : LayerRow p v → Slice
  | .inl (z,b) =>
    let d := priorDescriptor (m := m) p bin perm binName z.val b
    ⟨wireStart p.layout oldID portID v z + d.localStart,
      wireStart (G e p bin perm positive first q) nextID portID (.inl v)
        (oldBandWire e p bin perm positive first q v z b),d.span⟩
  | .inr u =>
    ⟨portStart p.layout oldID portID v u,portStart (G e p bin perm positive first q) nextID portID
      (.inl v) (portOfOld e p bin perm positive first q v u),bits u.val⟩

/-- The lane in the new physical array which the old tensor table reads. -/
noncomputable def laneOfOld : InputLane p.layout v → InputLane (G e p bin perm positive first q) (.inl v)
  | .inl ⟨z,k⟩ =>
    let u := (p.layout.bandIndex (label p.layout bin perm m) z.val).symm k
    .inl ⟨oldBandWire e p bin perm positive first q v z u.1,Fin.cast
      (oldBandWire_width e p bin perm positive first q v z u.1).symm u.2⟩
  | .inr ⟨u,k⟩ => .inr ⟨portOfOld e p bin perm positive first q v u,k⟩

omit [Fintype P] in
/-- The physical source selected at a specific compressed band is exactly that successor cable and lane. -/
theorem lane_band (k : Fin ((layout p.layout bin perm m).width (z.val,b))) :
    laneOfOld e p bin perm positive first q v (.inl ⟨z,(p.layout.bandOrder (label p.layout bin perm m) z.val b k).val⟩) =
      .inl ⟨oldBandWire e p bin perm positive first q v z b,
        Fin.cast (oldBandWire_width e p bin perm positive first q v z b).symm k⟩ := by
  let E := p.layout.bandIndex (label p.layout bin perm m) z.val
  let g (u : Σ b : Band D, Fin ((layout p.layout bin perm m).width (z.val,b))) :
      InputLane (G e p bin perm positive first q) (.inl v) :=
    .inl ⟨oldBandWire e p bin perm positive first q v z u.1,
      Fin.cast (oldBandWire_width e p bin perm positive first q v z u.1).symm u.2⟩
  exact congrArg g (E.symm_apply_apply ⟨b,k⟩)

/-- The physical reconstruction map between flattened incidence words. -/
noncomputable def layerRead : Fin (incoming p.layout v) → Fin (incoming (G e p bin perm positive first q) (.inl v)) :=
  (sourceOrder (G e p bin perm positive first q) nextID portID (.inl v)) ∘
    (laneOfOld e p bin perm positive first q v) ∘ (sourceOrder p.layout oldID portID v).symm

/-- The whole compressed interval table of a retained site. -/
noncomputable def layerCuts : List Slice :=
  List.ofFn fun i : Fin (Fintype.card (LayerRow p v)) =>
    layerSlice e p bin perm binName positive first q v oldID nextID portID ((Fintype.equivFin _).symm i)

/-- Every actual old-site row occurs in this table, and all table rows come from such a physical interval. -/
theorem mem_layerCuts {x : Slice} :
    x ∈ layerCuts e p bin perm binName positive first q v oldID nextID portID ↔
      ∃ r, x = layerSlice e p bin perm binName positive first q v oldID nextID portID r := by
  simp only [layerCuts,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨r,rfl⟩
    exact ⟨Fintype.equivFin _ r,by simp⟩

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end
