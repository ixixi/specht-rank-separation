module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0152
public import OAI.Computability.BorderVNP.PlaneProof.S0016
public import OAI.Computability.BorderVNP.PlaneProof.S0037
public import OAI.Computability.BorderVNP.PlaneProof.S0056
public import OAI.Computability.BorderVNP.PlaneProof.S0040
public import OAI.Computability.BorderVNP.PlaneProof.S0006
public import OAI.Computability.BorderVNP.PlaneProof.S0143
public import OAI.Computability.BorderVNP.PlaneProof.S0102
public import OAI.Computability.BorderVNP.PlaneProof.S0081

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzSitePack

/-!
# Subdividing the charged cables of a site pack

At an initial site each charged cable has an allowed move from its starting
address to its final address. The identity subdivision retains every external
port, gives every hop a fresh shared index, and inserts equality tables only on
charged wires. The independent physical placement of the resulting network
uses the corresponding translated geodesic catalog.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open BorderVNP.Epoch BorderVNP.Shortening BorderVNP.Crossing
open scoped Classical

variable {I : Type*} [Fintype I] {L h : ℝ} {D d : ℕ} {P R : Type*} {bits : P → ℕ}

/-- Concrete site addresses and allowed moves for the designated charged edges. -/
structure SiteRoutes (p : Pack D P bits R) (I : Type*) [Fintype I] (d : ℕ) (L : ℝ) where
  /-- Integral representatives of the product site addresses. -/
  origin : p.layout.Site → I → gamma 1
  /-- Exactly the nonlocal charged cables to subdivide. -/
  active : p.layout.Edge → Bool
  /-- Each such wire is one of the fixed site moves. -/
  step : (e : p.layout.Edge) → active e → allowedMoves I L
  /-- Final and initial tile addresses agree with the registered move at this cover level. -/
  aligned : ∀ e (he : active e), reduceMove d (origin (p.layout.dst e)) =
    reduceMove d (origin (p.layout.src e)) * reduceMove d (step e he).val

namespace SiteRoutes

variable {p : Pack D P bits R} (r : SiteRoutes p I d L)

/-- Equality sites for internal index subdivision. Placement in the hyperbolic host is
provided separately by `physical`, as in the general pack representation. -/
noncomputable def routes (h : ℝ) : Network.WireRoutes p.layout where
  interior e := if r.active e then ⌈L/h⌉₊ else 0
  place _ _ := ⟨0,by simp⟩

/-- The exact pack with the equality factors and all the split cable indices. -/
noncomputable def subdivided [CommSemiring R] (h : ℝ) : Pack D P bits R :=
  ⟨p.layout.subdivide (r.routes h),p.layout.subdivideTables (r.routes h) p.table⟩

/-- Subdivision preserves the complete tensor on all external port assignments. -/
theorem tensor_subdivided [CommSemiring R] (h : ℝ) : (r.subdivided h).tensor = p.tensor := by
  funext x
  exact p.layout.value_subdivide (r.routes h) p.table x

/-- The product site corresponding to the address of an original pack vertex. -/
noncomputable def site (v : p.layout.Site) : SurfaceHost I (d+1) :=
  productProjection (d+1) (translatePoint (r.origin v) (productOrigin I))

private theorem site_of_move {e : p.layout.Edge} (he : r.active e) :
    productProjection (d+1) (translatePoint (r.origin (p.layout.src e))
      (translatePoint (r.step e he).val (productOrigin I))) = r.site (p.layout.dst e) := by
  apply PiLp.ext
  intro i
  have hr := congrFun (r.aligned e he) i
  change ((r.origin (p.layout.dst e) i : gamma 1) : Deck (d+1)) =
    ↑(r.origin (p.layout.src e) i) * ↑((r.step e he).val i) at hr
  rw [← QuotientGroup.mk_mul] at hr
  have hs := congrArg (deckSite d) hr.symm
  change projectPoint (d+1) (gammaSL 1 (r.origin (p.layout.src e) i) •
    (gammaSL 1 ((r.step e he).val i) • UpperHalfPlane.I)) = _
  rw [← mul_smul,← map_mul]
  exact hs

/-- The actual quotient location of every old vertex and every inserted equality vertex. -/
noncomputable def physical (h : ℝ) :
    (p.layout.subdivide (r.routes h)).Site → SurfaceHost I (d+1) :=
  Sum.elim r.site (fun j => if he : r.active j.1 then
    productProjection (d+1) (translatePoint (r.origin (p.layout.src j.1))
      ((moveLine (r.step j.1 he)).atTime (((j.2.val:ℝ)+1)*hopLength h (r.step j.1 he))))
    else r.site (p.layout.src j.1))

/-- Every charged index in the subdivided tensor network belongs to the geometric catalog. -/
theorem hop_index {e : p.layout.Edge} (he : r.active e)
    (j : Fin ((r.routes h).interior e + 1)) : j.val < hopCount L h := by
  simpa only [routes,he,ite_true,hopCount] using j.isLt

/-- The source slot of every charged hop is the translated initial endpoint in the catalog. -/
theorem physical_source {e : p.layout.Edge} (he : r.active e)
    (j : Fin ((r.routes h).interior e + 1)) :
    r.physical h ((p.layout.subdivide (r.routes h)).src ⟨e,j⟩) =
      productProjection (d+1) (translatePoint (r.origin (p.layout.src e))
        (hopPosition (r.step e he, ⟨j.val,r.hop_index he j⟩) 0)) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · change r.site (p.layout.src e) = _
    rw [hopPosition_first _ _ rfl]
    rfl
  · simp only [Network.subdivide,Fin.cases_succ,physical,Sum.elim_inr,he,reduceDIte,
      hopPosition,Fin.val_succ,Nat.cast_add,Nat.cast_one,add_zero]

/-- The target slot of every charged hop is the translated final endpoint in the catalog. -/
theorem physical_target {e : p.layout.Edge} (he : r.active e)
    (j : Fin ((r.routes h).interior e + 1)) :
    r.physical h ((p.layout.subdivide (r.routes h)).dst ⟨e,j⟩) =
      productProjection (d+1) (translatePoint (r.origin (p.layout.src e))
        (hopPosition (r.step e he, ⟨j.val,r.hop_index he j⟩) 1)) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Network.subdivide,Fin.lastCases_last,physical,Sum.elim_inl]
    rw [hopPosition_last _ _ (by simp [routes,he,hopCount])]
    exact (r.site_of_move he).symm
  · simp only [Network.subdivide,Fin.lastCases_castSucc,physical,Sum.elim_inr,he,reduceDIte,
      hopPosition,Fin.val_castSucc]

/-- Every physically placed charged hop has length at most the chosen subdivision scale. -/
theorem physical_hop_le {e : p.layout.Edge} (he : r.active e) (hh : 0 < h)
    (j : Fin ((r.routes h).interior e + 1)) :
    dist (r.physical h ((p.layout.subdivide (r.routes h)).src ⟨e,j⟩))
      (r.physical h ((p.layout.subdivide (r.routes h)).dst ⟨e,j⟩)) ≤ hopLength h (r.step e he) := by
  rw [r.physical_source he,r.physical_target he]
  exact (productProjection_dist_le _ _ _).trans_eq (((translatePoint_isometry _).dist_eq _ _).trans
    (dist_hopPosition hh _))

/-- The true network length of the subdivided pack is bounded by the initial total charged
width times the site-move budget. -/
theorem chargedLength_subdivided (hh : 0 < h) :
    chargedLength (p.layout.subdivide (r.routes h)) (r.physical h) (fun j => r.active j.1) ≤
      L * ∑ e, if r.active e then (p.layout.width e : ℝ) else 0 := by
  classical
  unfold chargedLength
  erw [Fintype.sum_sigma]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  by_cases he : r.active e
  · simp only [he,ite_true]
    calc
      _ ≤ ∑ _j : Fin ((r.routes h).interior e + 1), (p.layout.width e : ℝ) * hopLength h (r.step e he) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (r.physical_hop_le he hh j) (Nat.cast_nonneg _)
      _ = (p.layout.width e:ℝ)*moveLength (r.step e he).val := by
        have hn : (hopCount L h : ℝ) ≠ 0 := by simp [hopCount]; positivity
        have hc : (r.routes h).interior e + 1 = hopCount L h := by simp [routes,he,hopCount]
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hc,hopLength]
        field_simp
      _ ≤ _ := by
        rw [mul_comm L]
        exact mul_le_mul_of_nonneg_left (mem_allowedMoves.mp (r.step e he).2).2 (Nat.cast_nonneg _)
  · simp [he]

end SiteRoutes
end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridBoxFactors

/-! # Private one-copy factors for the initial cells

Boolean rows and selected unary uses are read directly from the fine site's wire lanes.
Each lane points into the concatenation of the cell's private guessed wires and its
supplied boundary/port bits. Copy visits reuse one stored factor at the advertised stride.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse CellAddresses
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)
variable {m n : ℕ} (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- The private guessed slab followed by the cell's supplied arguments. -/
noncomputable def stride := guessedSize N cell c + suppliedSize N cell c

/-- An individual fine input has one actual relative address within this cell copy. -/
noncomputable def lane (v : {v : N.Site // cell v = c}) :
    CellBox.Lane N v.val → Fin (stride N cell c)
  | .inl ⟨e,k⟩ => finSumFinEquiv (wire N cell c edgeID portID v e k)
  | .inr ⟨p,k⟩ => finSumFinEquiv (.inr (port N cell c edgeID portID v p k))

/-- The bank of a cell copy is obtained by concatenation, so that a shared internal
wire always reads the same bit at its two endpoints. -/
noncomputable def copyBits (g : Fin (guessedSize N cell c) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) (i : Fin (stride N cell c)) : Bool :=
  (finSumFinEquiv.symm i).elim g x

/-- A Boolean check is a local table. A unary factor tests its actual selected wire
against the use bit supplied for this copy in the external report. -/
inductive Rule (N : Network D P bits) (v : N.Site) where
  | truth (table : (CellBox.Lane N v → Bool) → Bool)
  | unary (selected : CellBox.Lane N v) (report : Port)

/-- Truth-table rows in little-endian lane order, with the empty-input row included. -/
noncomputable def boolRows {L : Type} {d : ℕ} (order : L ≃ Fin d) (f : (L → Bool) → Bool) : List Bool :=
  List.ofFn fun k : Fin (2^d) => f (fun l => finTwoEquiv (finFunctionFinEquiv.symm k (order l)))

/-- Actual private factor passed to the sparse cell reader. The source order and
relative addresses are fixed independently of the copy count. -/
noncomputable def ruleFactor (v : {v : N.Site // cell v = c})
    (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val))) :
    Rule N v.val → Factor
  | .truth f => .truth (List.ofFn fun i => (lane N cell c edgeID portID v (order.symm i)).val)
      (boolRows order f)
  | .unary l report => .unary (lane N cell c edgeID portID v l).val report

/-- Truth of the private factor on an actual assignment at the given offset and copy. -/
noncomputable def accepts (v : {v : N.Site // cell v = c}) (bank : ℕ → Bool) (off copy : ℕ) :
    Rule N v.val → Bool
  | .truth f => f (fun l => bank (off+(lane N cell c edgeID portID v l).val))
  | .unary l report => bank (off+(lane N cell c edgeID portID v l).val) == bank (report.atBit copy 0)

/-- The local sparse reader passes exactly the specified Boolean table or unary use
check at the physical addresses. Such initial factors have neither a sign nor a gadget ID. -/
theorem observe_rule (v : {v : N.Site // cell v = c})
    (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val)))
    (a : Rule N v.val) (bank : ℕ → Bool) (off copy : ℕ) :
    (ruleFactor N cell c edgeID portID v order a).observe bank off copy =
      if accepts N cell c edgeID portID v bank off copy a then some (false,none) else none := by
  cases a with
  | unary l report => simp [ruleFactor,Factor.observe,accepts]
  | truth f =>
    let addr (i) := (lane N cell c edgeID portID v (order.symm i)).val
    let bs (i) := finTwoEquiv.symm (bank (off+addr i))
    let row := finFunctionFinEquiv bs
    have hw : word bank ((List.ofFn addr).map (off + ·)) = row.val := by
      rw [List.map_ofFn]
      exact CellSparse.word_ofFn _ _
    have hf : (boolRows order f)[row.val]? = some (f fun l => bank (off+(lane N cell c edgeID portID v l).val)) := by
      rw [List.getElem?_eq_getElem (by simpa only [boolRows,List.length_ofFn] using row.isLt)]
      simp only [boolRows,List.getElem_ofFn,Fin.eta,row,bs,addr,Equiv.symm_apply_apply,Equiv.apply_symm_apply]
    change (if (boolRows order f)[word bank ((List.ofFn addr).map (off + ·))]? = some true
      then some (false,none) else none) = _
    rw [hw,hf]
    cases hb : f (fun l => bank (off+(lane N cell c edgeID portID v l).val)) <;> simp [accepts,hb]

/-- The serialized one-copy factor uses at most fourteen scalar words at degree three.
Unary uses need one relative wire address and the three fields of the report port. -/
theorem factor_words_le (v : {v : N.Site // cell v = c})
    (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val)))
    (degree : Fintype.card (CellBox.Lane N v.val) ≤ 3) (a : Rule N v.val) :
    (Packet.factor (ruleFactor N cell c edgeID portID v order a)).length ≤ 14 := by
  cases a with
  | unary => simp [Packet.factor,Packet.port,ruleFactor]
  | truth =>
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) degree
    simp only [Packet.factor,Packet.vector,ruleFactor,boolRows,List.length_append,List.length_cons,
      List.length_nil,List.length_map,List.length_ofFn]
    omega

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPhysicalRows

/-!
# Both shortening estimates on the actual output at a quotient level

The paid identity fixes a length-saving factor and a scale before any
round is prepared. After choosing the round's relative bins, minimum length
and motion list, its coefficient is independent of the absolute tile count,
input fan-in, and profile counts. The only additive term is proportional to
the number of tiles, from discarding the incomplete pools.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch Cover SeedIntervals Finset
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {I : Type} [Fintype I]

/-- Tile-normalized Euclidean norm of a finite population. -/
noncomputable def tileNorm {T : Type*} [Fintype T] (f : T → ℝ) :=
  Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy f)

/-- Dividing each population by the positive input multiplicity divides
the actual concentration by the same multiplicity. -/
theorem tileNorm_div {T : Type*} [Fintype T] (f : T → ℝ) {k : ℝ} (hk : 0 < k) :
    tileNorm (fun t => f t / k) = tileNorm f / k := by
  have hE : binEnergy (fun t => f t / k) = binEnergy f / k^2 := by
    simp only [binEnergy, div_pow, sum_div]
  rw [tileNorm, tileNorm, hE, Real.sqrt_div (show 0 ≤ binEnergy f from sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq hk.le,
    mul_div_assoc]

variable {B : Type} [Fintype B] {d : ℕ} {P : Type*} {bits : P → ℕ}

/-- The output coordinate X, using only positive-length charged cables,
counted in tiles of their physical quotient midpoints. -/
noncomputable def Placement.outputConcentration
    (p : Pack D P bits K) (bin : p.layout.Edge → Option ((I → Deck (d+1)) × B))
    (perm : Fin D → Equiv.Perm ((I → Deck (d+1)) × B)) (e : PaidIdentity K D m)
    (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1)))
    (q : Counts e p bin perm) : ℝ :=
  let tile := fun x => productTileName d (g.outputMidpoint p bin perm e positive q x)
  tileNorm fun o => testedWidth (physical p bin perm e positive q).width (g.inTile p bin perm e positive q tile o)

set_option maxHeartbeats 1500000 in
/-- A uniform coefficient for both lines of (6.3) at one prepared round.
The mean factor may be the inverse of its minimum positive segment
length, and the motion factor comes from its bounded tile predecessors.
The same estimates hold on every realized branch in every sufficiently
deep quotient satisfying the displayed input midpoint and bin identities. -/
theorem physical_rows (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ {B : Type} [Fintype B]
      (meanFactor motionFactor : ℝ), 0 ≤ meanFactor → 0 ≤ motionFactor →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (d k : ℕ), 0 < k → ∀ {P : Type*} {bits : P → ℕ}
      (p : Pack D P bits K) (bin : p.layout.Edge → Option ((I → Deck (d+1)) × B))
      (perm : Fin D → Equiv.Perm ((I → Deck (d+1)) × B)) (positive : p.layout.Edge → Bool)
      (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))), g.fits p bin perm positive h ν →
      ∀ (oldMid : p.layout.Edge → SurfaceHost I (d+1)) (addr : p.layout.Edge → ((I → Deck (d+1)) × B)),
      (∀ c a, bin c = some a → addr c = a ∧ a.1 = productTileName d (oldMid c) ∧
        dist (oldMid c) (g.old (p.layout.src c)) ≤ dist (g.old (p.layout.src c)) (g.old (p.layout.dst c))/2) →
      (∀ a, (perm 0 a).1 = productTileName d (g.project a (g.chart a).center)) →
      ∀ (mean : ((I → Deck (d+1)) × B) → ℝ) (Xmax V : ℝ), 0 ≤ Xmax →
        (Fintype.card (I → Deck (d+1)) : ℝ) ≤ V →
        let W := g.input p bin perm / k
        W / 2 ≤ matchedLength perm (fun a => 2*(g.chart a).radius) mean →
        Real.sqrt (Fintype.card (I → Deck (d+1))) * Real.sqrt (binEnergy mean) ≤ meanFactor * W →
        Real.sqrt (Fintype.card (I → Deck (d+1))) *
          Real.sqrt (binEnergy fun a => count p.layout bin a / k - mean a) ≤ motionFactor * Xmax / Real.sqrt k →
        ∀ q : Counts e p bin perm,
        g.result e p bin perm positive q / k ≤ max 0 (1-(ν/2)/2) * W +
          C * (Real.sqrt k)⁻¹ * Xmax + C * V ∧
        g.outputConcentration p bin perm e positive q / k ≤ C * (W + (Real.sqrt k)⁻¹ * Xmax) := by
  obtain ⟨ν,hν,h,hh,length⟩ := normalized_length (I := I) e hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro B _ u v hu hv
  obtain ⟨M,locality⟩ := physical_midpoint_support (I := I) (B := B) e h ν hh.le hν.le
  let G : ℝ := ((1 + profileWidthBound e : ℕ) : ℝ) *
    Real.sqrt (((M * Fintype.card B : ℕ) : ℝ) * M)
  let E := (ν/2) * ((D : ℝ) * (2*h * Real.sqrt (Fintype.card B)))
  let R := (ν/2) * ((Fintype.card B : ℝ) * (2*h * (D*m : ℕ)))
  let C := max (max (E*v) R) (max (G*u) (G*v))
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hC : 0 ≤ C := (mul_nonneg hE hv).trans ((le_max_left ..).trans (le_max_left ..))
  have hEv : E*v ≤ C := (le_max_left ..).trans (le_max_left ..)
  have hR : R ≤ C := (le_max_right ..).trans (le_max_left ..)
  have hGu : G*u ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hGv : G*v ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,hC,?_⟩
  intro d k hk P bits p bin perm positive g fits oldMid addr hbin hctr mean X V hX hV W half hmean dev q
  let T := I → Deck (d+1)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  let t := (Real.sqrt k)⁻¹
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hw : 0 ≤ W := by
    apply div_nonneg _ hk'.le
    unfold Placement.input chargedLength
    apply sum_nonneg
    intro x _; split_ifs <;> positivity
  obtain ⟨near,hin,hout,hs⟩ := locality d
  obtain ⟨hret,hhook,hnew⟩ := hs p bin perm positive g fits oldMid addr hbin hctr q
  let tile := fun x => productTileName d (g.outputMidpoint p bin perm e positive q x)
  have hlen := length p bin perm positive g fits k hk' mean _ half dev q
  have hconc := normalized_concentration p bin perm e hm positive g q tile addr
    (fun c a hc => (hbin c a hc).1) near hret hhook hnew (M*Fintype.card B) M hin (fun a => by
      apply le_trans _ (hout a)
      apply Nat.le_of_eq
      apply congrArg Finset.card
      ext o
      simp) mean hk' hmean dev
  let n := fun o => (testedWidth (physical p bin perm e positive q).width (g.inTile p bin perm e positive q tile o) : ℝ)
  change tileNorm (fun o => n o / k) ≤ G * (u*W + v*X/Real.sqrt k) at hconc
  rw [tileNorm_div n hk'] at hconc
  have hsum : (∑ a, (2*(g.chart a).radius) * (D*m : ℕ)) ≤
      (Fintype.card T : ℝ) * ((Fintype.card B : ℝ) * (2*h * (D*m : ℕ))) := by
    calc
      _ ≤ ∑ _ : T × B, 2*h * (D*m : ℕ) := sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fits.1 a).2 (by norm_num)) (Nat.cast_nonneg _)
      _ = _ := by simp [Fintype.card_prod]; ring
  have hsum0 : 0 ≤ ∑ a, (2*(g.chart a).radius) * (D*m : ℕ) :=
    sum_nonneg fun a _ => mul_nonneg (mul_nonneg (by norm_num) (fits.1 a).1) (Nat.cast_nonneg _)
  have hround : (ν/2) * ((∑ a, (2*(g.chart a).radius) * (D*m : ℕ)) / k) ≤ C*V := by
    have hr0 : 0 ≤ R := by dsimp [R]; positivity
    calc
      _ ≤ (ν/2) * ((Fintype.card T : ℝ) * ((Fintype.card B : ℝ) * (2*h * (D*m : ℕ)))) :=
        mul_le_mul_of_nonneg_left ((div_le_self hsum0 hk1).trans hsum) (by positivity)
      _ = R * Fintype.card T := by dsimp [R]; ring
      _ ≤ R * V := mul_le_mul_of_nonneg_left hV hr0
      _ ≤ C * V := mul_le_mul_of_nonneg_right hR ((Nat.cast_nonneg _).trans hV)
  constructor
  · refine hlen.trans (add_le_add (add_le_add ?_ ?_) hround)
    · exact mul_le_mul_of_nonneg_right (le_max_right ..) hw
    · calc
        _ = E*v * t * X := by dsimp [E,t]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEv ht) hX
  · change tileNorm n / k ≤ _
    refine hconc.trans ?_
    calc
      _ = G*u * W + (G*v)*(t*X) := by dsimp [t]; ring
      _ ≤ C * W + C*(t*X) :=
        add_le_add (mul_le_mul_of_nonneg_right hGu hw) (mul_le_mul_of_nonneg_right hGv (mul_nonneg ht hX))
      _ = _ := by ring

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverSiteRoundingResult

/-!
# The final site-rounding estimates of Lemma 6.1

The last motion is fixed globally for the pack. Its positive nonlocal width
is the width of segments whose endpoints go to distinct sites. Each such
width contributes at both sites to the incidence histogram. The two bounds
below use exactly the same motion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Finset UpperHalfPlane BorderVNP.Cover.Frame

private theorem center_return : toBaseTile I = 1 := by
  let u := toBaseTile I
  have h := (toBaseTile_mem I).1 u
  have he : gammaSL 1 u • I = I := dist_le_zero.mp (by change dist (gammaSL 1 u • I) I ≤ dist (gammaSL 1 u • I) (gammaSL 1 u • I) at h; rwa [dist_self] at h)
  exact eq_one_of_fix u I he

/-- The site's own deck address is precisely the label used to define it. -/
theorem surfaceAddress_site (d : ℕ) (t : Deck (d+1)) : surfaceAddress d (deckSite d t) = t := by
  induction t using QuotientGroup.induction_on with
  | _ b =>
    change (((toBaseTile (gammaSL 1 b • I))⁻¹ : gamma 1) : Deck (d+1)) = _
    rw [toBaseTile_smul,center_return,one_mul,inv_inv]

/-- Rounding does not change the tile address. -/
theorem surfaceAddress_roundedSite (d : ℕ) (x : Surface (d+1)) :
    surfaceAddress d (roundedSite d x) = surfaceAddress d x := surfaceAddress_site d _

private theorem productRoundingFailure_mem {q : ℕ} (d : ℕ) (x y : Fin q → Surface (d+1)) :
    0 ≤ productRoundingFailure d x y ∧ productRoundingFailure d x y ≤ 1 := by
  classical
  unfold productRoundingFailure
  split_ifs <;> norm_num

/-- Joint site rounding bounds the nonlocal bits and the concentration of their two
endpoint incidences simultaneously. The first constant is independent of the length
list, the cover level, the motion denominator, and the network. -/
theorem site_rounding_bounds : ∃ C ≥ (0:ℝ), ∀ {L : Type} [Fintype L] (r : L → ℝ),
    (∀ l, 0 ≤ r l) → (∀ l, 4*r l ≤ 1) →
    ∃ (a m : ℕ) (u : Fin m → SL) (hu : ∀ i, Clears (u i) a),
    ∀ (q : ℕ) (ρ : ℝ), ∃ N : ℕ, ∀ d {W : Type*} [Fintype W] (ℓ : W → L) (w : W → ℝ),
      (∀ j, 0 ≤ w j) →
      ∀ (c : W → Fin q → Surface (d+2+2*a)) (p : W × Bool → Fin q → Surface (d+2+2*a)),
      (∀ j k, dist (p (j,false) k) (p (j,true) k) ≤ r (ℓ j)) →
      (∀ b k, dist (c b.1 k) (p b k) ≤ ρ) →
      ∃ σ : Fin q → Fin m,
      let out (b : W × Bool) (k : Fin q) := surfaceMotion (hu (σ k)) (d+2) (p b k)
      let keep (j : W) := w j * productRoundingFailure (d+1) (out (j,false)) (out (j,true))
      let centers (j : W) (k : Fin q) := addressAt (d+2+2*a) (by omega) (c j k)
      let ends (b : W × Bool) (k : Fin q) := surfaceAddress (d+1) (roundedSite (d+1) (out b k))
      (∑ j, keep j) ≤ q*C * ∑ j, w j * r (ℓ j) ∧
        tileConcentration (tileMass ends (fun b => keep b.1)) ≤
          2*N * tileConcentration (tileMass centers w) := by
  classical
  obtain ⟨C,hC,choice⟩ := exists_rounding_choice
  refine ⟨C,hC,?_⟩
  intro L _ r hnon hsmall
  obtain ⟨a,m,u,hu,hs⟩ := choice r hnon hsmall
  refine ⟨a,m,u,hu,?_⟩
  intro q ρ
  obtain ⟨N,hload⟩ := rounding_load_bounds ρ a q
  refine ⟨N,?_⟩
  intro d W _ ℓ w hw c p hd hr
  obtain ⟨σ,hσ⟩ := hs q (d+1) ℓ w hw (fun j => p (j,false)) (fun j => p (j,true)) hd
  refine ⟨σ,?_⟩
  intro out keep centers ends
  have hkeep (b : W × Bool) : 0 ≤ keep b.1 ∧ keep b.1 ≤ w b.1 := by
    have h := productRoundingFailure_mem (d+1) (out (b.1,false)) (out (b.1,true))
    exact ⟨mul_nonneg (hw _) h.1, (mul_le_mul_of_nonneg_left h.2 (hw _)).trans_eq (mul_one _)⟩
  have hl := (hload d (fun k => u (σ k)) (fun k => hu (σ k)) w (fun b => keep b.1) hw hkeep c p hr).2
  have he : ends = fun b k => surfaceAddress (d+1) (out b k) :=
    funext fun b => funext fun k => surfaceAddress_roundedSite (d+1) (out b k)
  rw [he]
  exact ⟨hσ,by simpa [centers,out,mul_comm (2:ℝ)] using hl⟩

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenProfileCatalog

/-!
# Catalogs for the output of an arbitrary actual combining step

Every histogram uses the same bank sites and terminal positions. A moved old
site and an inserted site therefore have relative types in a finite catalog
chosen before the input fan-in or profile multiplicities. The old site case
covers every retained local box, including ends of uncharged cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Catalog

open Crossing Epoch Cover Cover.Frame Hecke Set CombiningStep
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] {D m : ℕ} {K : Type*} [Field K]

/-- Sites of the common one-copy banks and control spokes, before any histogram is selected. -/
abbrev BankSite (e : PaidIdentity K D m) :=
  Unit ⊕ (Fin D × Bool) ⊕ Σ a, (e.net a).Site

/-- The histogram-independent position of a bank or terminal site. -/
noncomputable def bankPosition (e : PaidIdentity K D m) :
    BankSite e → EuclideanSpace ℝ (Fin D)
  | .inl _ => 0
  | .inr (.inl u) => antipodalPosition u
  | .inr (.inr ⟨a,v⟩) => (e.net a).position v

/-- Every physical profile site occupies its fixed bank position for every count tuple. -/
theorem profile_position (e : PaidIdentity K D m) (j : ℕ) (hist : Fin e.count → ℕ)
    (v : (e.profile j hist).Site) :
    (e.profile j hist).position v = bankPosition e (show BankSite e from v) := by
  change BankSite e at v
  rcases v with _ | _ | ⟨_,_⟩ <;> rfl

/-- A round's finite choices, prepared from the previous catalog. Chart
representatives use lifted base-tile coordinates; their tile address is separate. -/
structure Pattern (I : Type*) [Fintype I] (D : ℕ) where
  /-- Number of whole-pack motions in the finite frame list. -/
  moves : ℕ
  /-- Common congruence depth needed to clear all motion denominators. -/
  depth : ℕ
  /-- Permutation of surface factors for each motion. -/
  perm : Fin moves → Equiv.Perm I
  /-- Frame motion on each factor. -/
  matrix : Fin moves → I → SL
  /-- Each motion uses this fixed low residue window. -/
  clears : ∀ n i, Clears (matrix n i) depth
  /-- Number of relative bin representatives. -/
  bins : ℕ
  /-- Placement of the canonical crossing at a relative representative. -/
  chart : Fin bins → SeedChart I D

/-- Relative sites in every moved copy, obtained from the finite low frame tables. -/
noncomputable def Pattern.movedSites (p : Pattern I D) (S : Finset (HyperbolicHost I)) :
    Finset (HyperbolicHost I) :=
  let h := finite_moved_points p.perm p.matrix p.clears S.finite_toSet
  h.choose_spec.1.toFinset

/-- The low-window table covers every retained site after every possible deck translation. -/
theorem Pattern.mem_movedSites (p : Pattern I D) (S : Finset (HyperbolicHost I))
    (n : Fin p.moves) (x : HyperbolicHost I) (hx : normalize x ∈ S) (deck : I → gamma 1) :
    normalize (translatePoint deck (motion (p.perm n) (p.matrix n) x)) ∈ p.movedSites S := by
  let h := finite_moved_points p.perm p.matrix p.clears S.finite_toSet
  exact h.choose_spec.1.mem_toFinset.mpr (h.choose_spec.2 n x hx deck)

/-- Relative positions of all retained and inserted sites after one step.
Its parameters contain neither fan-in nor histogram counts. -/
noncomputable def Pattern.nextSites (p : Pattern I D) (e : PaidIdentity K D m) (S : Finset (HyperbolicHost I)) :
    Finset (HyperbolicHost I) :=
  p.movedSites S ∪ Finset.univ.image (fun t : Fin p.bins × BankSite e =>
    normalize ((p.chart t.1).atSite (bankPosition e t.2)))

/-- Prepare all successive relative site catalogs before selecting the fan-in.
The next motion and chart list can be chosen from the current catalog. -/
noncomputable def siteCatalogs (e : PaidIdentity K D m) (initial : Finset (HyperbolicHost I))
    (round : ℕ → Finset (HyperbolicHost I) → Pattern I D) : ℕ → Finset (HyperbolicHost I)
  | 0 => initial
  | n+1 =>
    let s := siteCatalogs e initial round n
    (round n s).nextSites e s

variable {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A] [NeZero D]
variable (e : PaidIdentity K D m) (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
variable (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (d : ℕ)

/-- The catalog applies to the concrete post-step quotient sites. Retained
old records are moved in their own copy; every joint histogram bank is
installed at the canonical representative of its seed's relative bin. -/
theorem actual_sites (pat : Pattern I D) (initial : Finset (HyperbolicHost I))
    (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1)))
    (q : Counts e p bin perm)
    (copyMotion : p.layout.Site → Fin pat.moves) (oldLift : p.layout.Site → HyperbolicHost I)
    (oldDeck : p.layout.Site → I → gamma 1) (ho : ∀ v, normalize (oldLift v) ∈ initial)
    (hm : ∀ v, g.old v = productProjection (d+1) (translatePoint (oldDeck v)
      (motion (pat.perm (copyMotion v)) (pat.matrix (copyMotion v)) (oldLift v))))
    (code : A → Fin pat.bins) (chartEq : ∀ a, g.chart a = pat.chart (code a))
    (deck : A → I → gamma 1)
    (hp : ∀ a z, g.project a z = productProjection (d+1) (translatePoint (deck a) z)) :
    ∀ v : (physical p bin perm e positive q).Site,
      relative d (g.postSites p bin perm e positive q v) ∈ pat.nextSites e initial := by
  rintro (v | ⟨a,v⟩)
  · change relative d (g.old v) ∈ _
    erw [hm v,relative_projection]
    exact Finset.mem_union_left _ (pat.mem_movedSites initial _ _ (ho v) _)
  · change relative d (g.project a ((g.chart a).atSite
      ((e.profile (SeedIntervals.blocks p.layout bin perm m a) (q a).val).position v))) ∈ _
    erw [hp,relative_projection,normalize_translate,chartEq,profile_position e _ _ v]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(code a,(v : BankSite e)),Finset.mem_univ _,rfl⟩)

/-- The next segment catalog follows from the finite site list using bounded
relative carries. It represents actual distances even for winding quotient
graphs, by choosing one jointly lifted endpoint pair per charged edge. -/
theorem actual_segments (pat : Pattern I D) (initial : Finset (HyperbolicHost I)) (L : ℝ) :
    ∃ V : Set (SegmentType I), V.Finite ∧ ∀ {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A]
      (p : Pack D P bits K) (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
      (positive : p.layout.Edge → Bool) (d : ℕ)
      (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))) (q : Counts e p bin perm),
      (∀ v, relative d (g.postSites p bin perm e positive q v) ∈ pat.nextSites e initial) →
      ∀ c : (physical p bin perm e positive q).Edge,
      let N := physical p bin perm e positive q
      let z := g.postSites p bin perm e positive q
      z (N.src c) ≠ z (N.dst c) → dist (z (N.src c)) (z (N.dst c)) ≤ L →
        ∃ s ∈ V, Realizes (z (N.src c)) (z (N.dst c)) s.ends := by
  obtain ⟨V,hV,h⟩ := finite_segments (pat.nextSites e initial).finite_toSet L
  refine ⟨V,hV,?_⟩
  intro P bits A _ p bin perm positive d g q hs c N z hne hlen
  exact h d _ _ (hs (N.src c)) (hs (N.dst c)) hne hlen

end Shortening.Catalog

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPackCatalogMean

/-!
# Half-mean coverage from a finite catalog of segment types

The type tag records the length and ordered speed tuple; direction bins may
have different cardinalities for different types. The averaging length is
chosen for the whole finite catalog before the cover level, the input
networks, their widths and all carried deck addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Crossing Epoch Cover Cover.Frame Hecke MeasureTheory Set Filter Packing
open scoped Classical BigOperators Topology

universe u v

variable {D : ℕ} [NeZero D] {I T : Type} [Fintype I] [Fintype T]
variable {B : T → Type} [∀ t, Fintype (B t)]
variable (speed : T → I → ℝ) (radiusLength : T → ℝ)
variable (code : ∀ t, HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) → B t)
variable (perm : ∀ t, Fin D → Equiv.Perm (B t))

/-- Public relative address includes the old segment's geometric type. -/
def catalogCode (t : T) (x : HyperbolicHost I × PiLp 2 (fun _ : I => ℂ)) : Σ t, B t :=
  ⟨t, code t x⟩

/-- The crossing-direction permutation retains both the destination tile and the length tag. -/
def catalogPerm (depth : ℕ) (j : Fin D) : Equiv.Perm ((I → Deck depth) × (Σ t, B t)) :=
  (Equiv.refl _).prodCongr (Equiv.sigmaCongrRight fun t => perm t j)

/-- Length field in the tagged public address. -/
def catalogLength (depth : ℕ) (a : (I → Deck depth) × (Σ t, B t)) : ℝ := radiusLength a.2.1

omit [Fintype I] [Fintype T] [∀ t, Fintype (B t)] in
private theorem tagged_preimage (t : T) (b : B t) :
    catalogCode code t ⁻¹' {⟨t,b⟩} = code t ⁻¹' {b} := by
  ext x
  simp [catalogCode]

omit [Fintype I] [Fintype T] [∀ t, Fintype (B t)] in
private theorem tagged_empty {t t' : T} (h : t ≠ t') (b : B t') :
    catalogCode code t ⁻¹' {⟨t',b⟩} = ∅ := by
  ext x
  simp [catalogCode, Sigma.ext_iff, h]

/-- For every sufficiently long common Hecke averaging table, at every output depth and for
every finite collection of physically placed packs, the actual bin mean matches at least half
the normalized charged length. This uses the geometric finite-motion estimate itself, with
no aggregate mean or single-wire variation assumption on the input packs. -/
theorem eventually_catalog_half
    (hB : ∀ t b, MeasurableSet (code t ⁻¹' {b}))
    (hn : ∀ t b, ((productPositions I).prod (idealDirectionLaw (speed t)))
      (frontier (code t ⁻¹' {b})) = 0)
    (hperm : ∀ t j b, ((productPositions I).prod (idealDirectionLaw (speed t)))
      (code t ⁻¹' {perm t j b}) = ((productPositions I).prod (idealDirectionLaw (speed t))) (code t ⁻¹' {b}))
    (hpos : ∀ t, 0 ≤ radiusLength t) :
    ∀ᶠ n in atTop, ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type u}
      (input : Fin copies → Pack D P bits K) (charged : ∀ i, (input i).layout.Edge → Bool)
      (kind : Active input charged → T) (depth : ℕ)
      (frame : Active input charged → Equiv.Perm I → I → SL)
      (carry : Active input charged → Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck depth)
      {Q : Type v} [PseudoMetricSpace Q]
      (place : ∀ i, PackSample (lattice 1) elliptic I depth n → (input i).layout.Site → Q)
      (ω : Fin copies → PackSample (lattice 1) elliptic I depth n),
      (∀ (w : Active input charged) s,
        dist (place w.1 s ((input w.1).layout.src w.2.val)) (place w.1 s ((input w.1).layout.dst w.2.val)) =
          radiusLength (kind w)) →
      let mb := sampledBin input charged (speed ∘ kind) (catalogCode code ∘ kind) frame carry
      (chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
        (fun c => (jointBin input mb ω c).isSome) / copies) / 2 ≤
        matchedLength (catalogPerm (I := I) perm depth) (catalogLength radiusLength depth)
          (binMean input mb (sampleProb depth n)) := by
  let μ (t : T) := (productPositions I).prod (idealDirectionLaw (speed t))
  have hmeas (t : T) (b : Σ t, B t) : MeasurableSet (catalogCode code t ⁻¹' {b}) := by
    rcases b with ⟨u,b⟩
    by_cases h : t = u
    · subst u; rw [tagged_preimage]; exact hB t b
    · rw [tagged_empty code h b]; exact MeasurableSet.empty
  have hnull (t : T) (b : Σ t, B t) : μ t (frontier (catalogCode code t ⁻¹' {b})) = 0 := by
    rcases b with ⟨u,b⟩
    by_cases h : t = u
    · subst u; rw [tagged_preimage]; exact hn t b
    · rw [tagged_empty code h b, frontier_empty, measure_empty]
  have h := pack_bin_variation D (NeZero.pos D) speed (catalogCode code) hmeas hnull
  filter_upwards [h] with n hmix copies P bits K input charged kind depth frame carry Q inst place ω hmove
  let mb := sampledBin input charged (speed ∘ kind) (catalogCode code ∘ kind) frame carry
  let : ∀ w : Active input charged, IsProbabilityMeasure ((μ ∘ kind) w) := fun _ => by
    dsimp [μ]; infer_instance
  apply half_binMean_of_measure input charged mb (sampleProb depth n) place ω (catalogPerm perm depth)
    (catalogLength radiusLength depth) (radiusLength ∘ kind) (μ ∘ kind) (catalogCode code ∘ kind)
    (sampledBin_mask _ _ _ _ _ _) hmove (fun a => hpos a.2.1) (fun _ _ => rfl) _
    (fun w b => hmeas (kind w) b) (fun _ _ _ => rfl) _ _
  · intro w s a ha
    have he : sampleAddress input charged (speed ∘ kind) (catalogCode code ∘ kind) frame carry w s = a := by
      simpa [mb,sampledBin,w.2.property] using ha
    subst a
    rfl
  · rintro w j ⟨tile, u, b⟩
    change μ (kind w) (catalogCode code (kind w) ⁻¹' {⟨u,perm u j b⟩}) =
      μ (kind w) (catalogCode code (kind w) ⁻¹' {⟨u,b⟩})
    by_cases he : kind w = u
    · subst u; rw [tagged_preimage, tagged_preimage]; exact hperm _ j b
    · rw [tagged_empty code he, tagged_empty code he]
  · intro w
    dsimp only [mb]
    simp_rw [finiteWireLaw_eq_actualBinMass]
    exact hmix (kind w) depth (frame w) (carry w)

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochSampleMean

/-!
# Spatial norm of the mean of whole-pack samples

On p. 20 the post-translation makes the tile marginal exactly uniform. Summing over
the relative bins therefore gives the same mean width in every tile, independently
of the pre-translation addresses or coincidences between the moving segments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open MeasureTheory Set Finset BorderVNP.Cover
open scoped Classical

variable {G I W B : Type*} [Group G] (Γ : Subgroup G) (z : G)
    [Fintype (Cosets (intersection Γ z))] [MeasurableSpace (Cosets Γ)]
    [Fintype I] [Fintype B] {d n : ℕ}

/-- Sum the exact finite-motion bin means over the fibers of a measurable relative
bin classifier. Every wire record contributes one bit divided by the number of tiles. -/
theorem sum_packBinCount_mean_bins (wire : Finset W) (x : W → Equiv.Perm I → I → G)
    (a : W → Equiv.Perm I → ProductSample Γ z I n → I → Deck d) (tile : I → Deck d)
    (code : W → Equiv.Perm I → (I → Cosets Γ) → B)
    (hc : ∀ e π b, MeasurableSet (code e π ⁻¹' {b})) :
    (∑ b, ∑ s : PackSample Γ z I d n, (packWeight Γ z s : ℝ) *
      (packBinCount Γ z wire x a tile (fun e π => code e π ⁻¹' {b}) s : ℝ)) =
      wire.card / Fintype.card (I → Deck d) := by
  have hb (b : B) := packBinCount_mean Γ z wire x a tile
    (fun e π => code e π ⁻¹' {b}) (fun e π => hc e π b)
  push_cast at hb
  simp_rw [hb, ← mul_sum]
  rw [sum_comm]
  have hwire (e : W) :
      (∑ b, ∑ π, (productLaw Γ z n (x e π)).toMeasure.real (code e π ⁻¹' {b})) =
        Fintype.card (Equiv.Perm I) := by
    rw [sum_comm]
    have hπ (π : Equiv.Perm I) :
        (∑ b, (productLaw Γ z n (x e π)).toMeasure.real (code e π ⁻¹' {b})) = 1 := by
      simpa using sum_measureReal_preimage_singleton (μ := (productLaw Γ z n (x e π)).toMeasure)
        univ (f := code e π) (fun b _ => hc e π b)
    simp_rw [hπ]
    simp
  simp_rw [hwire]
  simp only [sum_const, nsmul_eq_mul]
  have hp : (Fintype.card (Equiv.Perm I) : ℝ) ≠ 0 := by positivity
  have ht : (Fintype.card (I → Deck d) : ℝ) ≠ 0 := by positivity
  field_simp

/-- For any finite candidate distribution, a uniform independent post-translation
gives exactly `1 / card T` mass in each tile. The carry and the relative bin may
both depend on the candidate. -/
theorem candidate_tile_marginal {M T : Type*} [Fintype M] [Group T] [Fintype T]
    (prob : M → ℝ) (hp : ∑ c, prob c = 1) (carry : M → T) (relative : M → B) (tile : T) :
    (∑ b : B, ∑ c, ∑ h : T, if (h * carry c, relative c) = (tile,b)
      then prob c / Fintype.card T else 0) = 1 / Fintype.card T := by
  rw [sum_comm]
  have hc (c : M) :
      (∑ b : B, ∑ h : T, if (h * carry c, relative c) = (tile,b)
        then prob c / Fintype.card T else 0) = prob c / Fintype.card T := by
    rw [sum_comm]
    have hh (h : T) :
        (∑ b : B, if (h * carry c, relative c) = (tile,b) then prob c / Fintype.card T else 0) =
          if h * carry c = tile then prob c / Fintype.card T else 0 := by
      by_cases he : h * carry c = tile <;> simp [Prod.mk.injEq, he]
    simp_rw [hh]
    calc
      _ = ∑ h : T, if h = tile then prob c / Fintype.card T else 0 :=
        Equiv.sum_comp (Equiv.mulRight (carry c)) _
      _ = _ := by simp
  simp_rw [hc]
  rw [← sum_div, hp]

end Hecke

namespace Shortening.PackMotions

open Cover Cover.Frame Hecke Epoch Crossing Packing MeasureTheory Set Finset
open scoped Classical BigOperators

variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} {B I : Type} [Fintype I] [Fintype B]
variable (input : Fin copies → Pack D P bits K) (charged : ∀ i, (input i).layout.Edge → Bool)
section Candidates

variable {M T : Type} [Fintype M] [Group T] [Fintype T]
variable (tag : ∀ i, M × T → (input i).layout.Edge → Option (T × B))
variable (prob : Fin copies → M → ℝ) (carry : Active input charged → M → T)
variable (relative : Active input charged → M → B)

/-- Arbitrary pack-specific candidate distributions with uniform post-translation
give the same exact spatial mean of the actual charged-width tables. -/
theorem candidateBinMean_tile_mass (t : T) (hp : ∀ i, ∑ c, prob i c = 1)
    (hmask : ∀ i s e, (tag i s e).isSome = charged i e)
    (htag : ∀ (w : Active input charged) c h,
      tag w.1 (c,h) w.2.val = some (h * carry w c, relative w c)) :
    (∑ b, binMean input tag (fun i s => prob i s.1 / Fintype.card T) (t,b)) =
      (∑ w : Active input charged, normalizedWidth input charged w) / Fintype.card T := by
  rw [binMean_eq_binCounts input charged _ _ hmask]
  simp only [binCounts]
  rw [sum_comm]
  have hm (w : Active input charged) :
      (∑ b, finiteWireLaw input charged tag (fun i s => prob i s.1 / Fintype.card T) w (t,b)) =
        1 / Fintype.card T := by
    simp only [finiteWireLaw, Fintype.sum_prod_type, htag, Option.some.injEq]
    exact candidate_tile_marginal (prob w.1) (hp w.1) (carry w) (relative w) t
  simp_rw [← mul_sum, hm]
  rw [← sum_mul]
  ring

/-- Uniform post-translation bounds the normalized spatial norm for any finite
candidate distribution, allowing distinct distributions for different packs. -/
theorem candidateBinMean_norm_le_width (hpos : ∀ i c, 0 ≤ prob i c) (hp : ∀ i, ∑ c, prob i c = 1)
    (hmask : ∀ i s e, (tag i s e).isSome = charged i e)
    (htag : ∀ (w : Active input charged) c h,
      tag w.1 (c,h) w.2.val = some (h * carry w c, relative w c)) :
    Real.sqrt (Fintype.card T) *
      Real.sqrt (binEnergy (binMean input tag (fun i s => prob i s.1 / Fintype.card T))) ≤
      ∑ w : Active input charged, normalizedWidth input charged w := by
  apply uniform_tile_mean_norm
  · intro t b
    unfold binMean motionMean
    exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun s _ => mul_nonneg
      (div_nonneg (hpos i s.1) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · exact sum_nonneg fun w _ => by unfold normalizedWidth; positivity
  · intro t
    exact (candidateBinMean_tile_mass input charged tag prob carry relative t hp hmask htag).le

end Candidates

variable {depth n : ℕ} (speed : Active input charged → I → ℝ)
variable (code : Active input charged → HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) → B)
variable (frame : Active input charged → Equiv.Perm I → I → SL)
variable (carry : Active input charged → Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck depth)
variable (hc : ∀ w b, MeasurableSet (code w ⁻¹' {b}))
include hc

/-- The actual finite sample's relative-bin masses sum to one tile's share of the
single-wire distribution. This applies `packBinCount_mean` to the one-wire record. -/
theorem sampledWire_tile_mass (w : Active input charged) (t : I → Deck depth) :
    (∑ b : B, finiteWireLaw input charged (sampledBin input charged speed code frame carry)
      (sampleProb depth n) w (t,b)) = 1 / Fintype.card (I → Deck depth) := by
  let f := fun (_ : Unit) π y => code w (segmentChart (speed w) π y)
  have hm (e : Unit) π b : MeasurableSet (f e π ⁻¹' {b}) :=
    (hc w b).preimage (segmentChart_preserving (speed w) π).measurable
  have h := sum_packBinCount_mean_bins (lattice 1) elliptic ({()} : Finset Unit)
    (fun _ => frame w) (fun _ => carry w) t f hm
  simp only [Finset.card_singleton, Nat.cast_one] at h
  rw [← h]
  apply sum_congr rfl
  intro b _
  rw [finiteWireLaw_eq_actualBinMass, actualBinMass]
  apply sum_congr rfl
  intro s _
  congr 1
  simp only [packBinCount, natCast_card_filter, sum_singleton, Set.indicator_apply,
    Set.mem_preimage, Set.mem_singleton_iff, Pi.one_apply, f]
  split_ifs <;> simp_all

/-- The exact tile marginal of the mean in (6.2), including the widths of every
active cable in each input and the normalization by the number of inputs. -/
theorem sampledBinMean_tile_mass (t : I → Deck depth) :
    (∑ b, binMean input (sampledBin input charged speed code frame carry) (sampleProb depth n) (t,b)) =
      (∑ w : Active input charged, normalizedWidth input charged w) / Fintype.card (I → Deck depth) := by
  rw [binMean_eq_binCounts input charged _ _ (sampledBin_mask input charged speed code frame carry)]
  simp only [binCounts]
  rw [sum_comm]
  simp_rw [← mul_sum, sampledWire_tile_mass input charged speed code frame carry hc]
  rw [← sum_mul]
  ring

/-- The true `binMean` satisfies the tile-normalized Euclidean bound used in (6.3). -/
theorem sampledBinMean_norm_le_width :
    Real.sqrt (Fintype.card (I → Deck depth)) * Real.sqrt
      (binEnergy (binMean input (sampledBin input charged speed code frame carry) (sampleProb depth n))) ≤
      ∑ w : Active input charged, normalizedWidth input charged w := by
  apply uniform_tile_mean_norm
  · intro t b
    unfold binMean motionMean
    exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun s _ => mul_nonneg
      ((sampleProb_probability (I := I) depth n i).1 s).le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · exact sum_nonneg fun w _ => by unfold normalizedWidth; positivity
  · intro t
    exact (sampledBinMean_tile_mass input charged speed code frame carry hc t).le

/-- A positive minimum segment length turns the total width bound into the
normalized charged-length estimate on p. 20. -/
theorem sampledBinMean_norm_le_length (wireLength : Active input charged → ℝ)
    {ellMin : ℝ} (hmin : 0 < ellMin) (hl : ∀ w, ellMin ≤ wireLength w) :
    Real.sqrt (Fintype.card (I → Deck depth)) * Real.sqrt
      (binEnergy (binMean input (sampledBin input charged speed code frame carry) (sampleProb depth n))) ≤
      (∑ w : Active input charged, normalizedWidth input charged w * wireLength w) / ellMin := by
  apply (sampledBinMean_norm_le_width input charged speed code frame carry hc).trans
  rw [le_div_iff₀ hmin, sum_mul]
  exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hl w) (by unfold normalizedWidth; positivity)

/-- The actual mean estimate with the charged length of the moved disjoint union
itself on the right, for every simultaneous choice of the pack motions. -/
theorem sampledBinMean_norm_le_chargedLength {Q : Type*} [PseudoMetricSpace Q]
    (place : ∀ i, PackSample (lattice 1) elliptic I depth n → (input i).layout.Site → Q)
    (ω : Fin copies → PackSample (lattice 1) elliptic I depth n)
    (wireLength : Active input charged → ℝ) {ellMin : ℝ} (hmin : 0 < ellMin)
    (hl : ∀ w, ellMin ≤ wireLength w)
    (hmove : ∀ (w : Active input charged) m, dist (place w.1 m ((input w.1).layout.src w.2.val))
      (place w.1 m ((input w.1).layout.dst w.2.val)) = wireLength w) :
    Real.sqrt (Fintype.card (I → Deck depth)) * Real.sqrt
      (binEnergy (binMean input (sampledBin input charged speed code frame carry) (sampleProb depth n))) ≤
      chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
        (fun e => (jointBin input (sampledBin input charged speed code frame carry) ω e).isSome) /
          copies / ellMin := by
  rw [normalized_joint_length input charged _ place ω wireLength
    (sampledBin_mask input charged speed code frame carry) hmove]
  exact sampledBinMean_norm_le_length input charged speed code frame carry hc wireLength hmin hl

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI

end
