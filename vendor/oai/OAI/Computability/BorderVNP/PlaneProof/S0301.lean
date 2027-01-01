module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0291
public import OAI.Computability.BorderVNP.PlaneProof.S0255
public import OAI.Computability.BorderVNP.PlaneProof.S0292
public import OAI.Computability.BorderVNP.PlaneProof.S0026
public import OAI.Computability.BorderVNP.PlaneProof.S0248
public import OAI.Computability.BorderVNP.PlaneProof.S0241
public import OAI.Computability.BorderVNP.PlaneProof.S0281
public import OAI.Computability.BorderVNP.PlaneProof.S0272
public import OAI.Computability.BorderVNP.PlaneProof.S0271
public import OAI.Computability.BorderVNP.PlaneProof.S0288
public import OAI.Computability.BorderVNP.PlaneProof.S0218
public import OAI.Computability.BorderVNP.PlaneProof.S0066
public import OAI.Computability.BorderVNP.PlaneProof.S0013
public import OAI.Computability.BorderVNP.PlaneProof.S0290

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedHistorySubdivisionLive

/-! # Correct pointer, width and charge at every real subdivision cable -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicEndpoints Crossing Cover Cover.AddressCircuit Epoch Packing.Names
open ParseBatchSort
open scoped Classical

variable {D q d w : ℕ} {P : Type*} {K : Type*} [CommSemiring K] {bits : P → ℕ}
    {I : Type*} [Fintype I] {L h : ℝ} (enum : Fin q ≃ I) (p : Pack D P bits K)
    (r : SiteRoutes p I d L) {s : Shape} (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool} (ready : Ready enum p r row dummy x)

/-- Every true hop has its prescribed stripe number even when the old row is frozen. -/
theorem live_edgeIndex (e : p.layout.Edge) (j : Fin ((r.routes h).interior e+1)) :
    (row.siteRoutes r h).edge ⟨e,j⟩ =
      edgeIndex s.edges ⌈L/h⌉₊ (row.edge e,j.castLE (Nat.succ_le_succ (Rows.route_interior_le r h e))) := Fin.ext rfl

omit [CommSemiring K] in
include ready in
theorem original_pointer (e : p.layout.Edge) (side : Bool) :
    (Pointer.old side).value x (row.edge e) = (row.site (if side then p.layout.src e else p.layout.dst e)).val := by
  cases side
  · exact (ready.names.addresses (row.edge e) false).trans
      (congrArg (fun v => (row.site v).val) (dst_slot p.layout row.edge dummy e))
  · exact (ready.names.addresses (row.edge e) true).trans
      (congrArg (fun v => (row.site v).val) (src_slot p.layout row.edge dummy e))

include ready in
/-- The static equality-site offsets and dynamic original endpoints reproduce the
source and destination of the actual equality-subdivided network. -/
theorem physical_pointer (fit : (s.subdivide ⌈L/h⌉₊).sites ≤ 2^w) (e : p.layout.Edge)
    (j : Fin ((r.routes h).interior e+1)) (side : Bool) :
    (pointer s.sites ⌈L/h⌉₊ (row.edge e).val j.val (r.active e) side).value x (row.edge e) =
      ((row.siteRoutes r h).site (if side then (r.subdivided h).layout.src ⟨e,j⟩ else (r.subdivided h).layout.dst ⟨e,j⟩)).val := by
  let extra := ⌈L/h⌉₊
  have interior (he : r.active e) : (r.routes h).interior e = extra := by simp [SiteRoutes.routes,he,extra]
  let site := (row.siteRoutes r h).site
  have old (side : Bool) : (Pointer.old side).value x (row.edge e) =
      (site (.inl (if side then p.layout.src e else p.layout.dst e))).val :=
    original_pointer enum p r row dummy ready e side
  have eqsite (i : Fin ((r.routes h).interior e)) :
      (Pointer.equality (s.sites+extra*(row.edge e).val+i.val)).value x (row.edge e) = (site (.inr ⟨e,i⟩)).val := by
    have hv : (site (.inr ⟨e,i⟩)).val = s.sites+extra*(row.edge e).val+i.val := by
      change s.sites+(i.val+extra*(row.edge e).val) = _
      omega
    change _ % 2^w = _
    rw [← hv]
    exact Nat.mod_eq_of_lt ((site (.inr ⟨e,i⟩)).isLt.trans_le fit)
  have srcFirst : (r.subdivided h).layout.src ⟨e,0⟩ = Sum.inl (p.layout.src e) := by
    simp [SiteRoutes.subdivided,Network.subdivide]
  have dstLast : (r.subdivided h).layout.dst ⟨e,Fin.last ((r.routes h).interior e)⟩ = Sum.inl (p.layout.dst e) := by
    simp [SiteRoutes.subdivided,Network.subdivide]
  have srcInner (i : Fin ((r.routes h).interior e)) :
      (r.subdivided h).layout.src ⟨e,i.succ⟩ = Sum.inr ⟨e,i⟩ := by simp [SiteRoutes.subdivided,Network.subdivide]
  have dstInner (i : Fin ((r.routes h).interior e)) :
      (r.subdivided h).layout.dst ⟨e,i.castSucc⟩ = Sum.inr ⟨e,i⟩ := by simp [SiteRoutes.subdivided,Network.subdivide]
  by_cases he : r.active e
  · cases side with
    | true =>
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [pointer,he,ite_true,Fin.val_zero]
        exact (old true).trans (congrArg (fun v => (site v).val) srcFirst.symm)
      · simp only [pointer,he,ite_true,Fin.val_succ,Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one]
        exact (eqsite i).trans (congrArg (fun v => (site v).val) (srcInner i).symm)
    | false =>
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [pointer,he,ite_true,Bool.false_eq_true,ite_false,Fin.val_last,interior he,extra]
        exact (old false).trans (congrArg (fun v => (site v).val) dstLast.symm)
      · have hi : i.val ≠ ⌈L/h⌉₊ := ne_of_lt (i.isLt.trans_eq (interior he))
        simp only [pointer,he,ite_true,Bool.false_eq_true,ite_false,Fin.val_castSucc,hi]
        exact (eqsite i).trans (congrArg (fun v => (site v).val) (dstInner i).symm)
  · have hz : (r.routes h).interior e = 0 := by simp [SiteRoutes.routes,he]
    have hj : j.val=0 := by have := j.isLt; omega
    cases side with
    | true =>
      rw [show j = 0 from Fin.ext hj]
      simp only [pointer,he,Fin.val_zero,ite_true]
      exact (old true).trans (congrArg (fun v => (site v).val) srcFirst.symm)
    | false =>
      rw [show j = Fin.last _ from Fin.ext (hj.trans hz.symm)]
      simp only [pointer,he,Fin.val_last,hz,ite_true]
      exact (old false).trans (congrArg (fun v => (site v).val) dstLast.symm)

include ready in
/-- Every real wire survives with its full width, independent of its new subdivision length. -/
theorem live_width (e : p.layout.Edge) (j : Fin ((r.routes h).interior e+1)) :
    let f := cableFrame (allowedMoves I L) q (d+1) s.sites s.edges w ⌈L/h⌉₊
    value (fun b => f.eval x ((row.siteRoutes r h).edge ⟨e,j⟩,.inr (.inl b))) = p.layout.width e := by
  intro f
  rw [live_edgeIndex,cableFrame_width,ready.active]
  have hd : j.val=0 ∨ r.active e=true := by
    by_cases he : r.active e
    · exact Or.inr he
    · have hj := j.isLt
      simp [SiteRoutes.routes,he] at hj
      exact Or.inl (congrArg Fin.val hj)
  simp only [Fin.val_castLE,ite_eq_left hd]
  exact (ready.names.widths (row.edge e)).trans (width_slot p.layout row.edge dummy e)

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalPhysical

/-!
# Terminal score and selected routes on the physical pack

The sum over padded cable slots counts each physical width once. Distinct
moved addresses imply that the original charged wire had positive length.
The compiled least alignment agrees with the move carried by the calibrated
site output, even when two integral moves coincide at the current level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Shortening Epoch Epoch.Round Catalog PublicRelative PublicSegments
open PublicEndpoints PublicCapacity Crossing
open scoped Classical

variable {D q d lev V E w a : ℕ} {P : Type} {R : Type*} {bits : P → ℕ}
  {enum : Fin q ≃ Cube D} {hl : lev+1=d+2+2*a}
  {g : Cube D → Cover.Frame.SL} {hg : ∀ i, Cover.Frame.Clears (g i) a}
  {p : PlacedPack D P bits R (Cube D) lev} {dir : Normalized.Directory p V E} {L : ℝ}
  {y : RouteRows.Pins (allowedMoves (Cube D) L) q (d+2) V E w → Bool}

/-- Rounding a coincident pair never separates its addresses. Consequently
the old charge field gives the same test as the positive-length mask. -/
private theorem charge_iff (e : p.pack.layout.Edge) :
    (p.charged e ∧ addressAfter hl hg (p.site (p.pack.layout.src e)) ≠
      addressAfter hl hg (p.site (p.pack.layout.dst e))) ↔
    (p.active e ∧ addressAfter hl hg (p.site (p.pack.layout.src e)) ≠
      addressAfter hl hg (p.site (p.pack.layout.dst e))) := by
  rw [p.active_iff]
  constructor
  · rintro ⟨hc,hn⟩; exact ⟨⟨hc,fun h => hn (congrArg (addressAfter hl hg) h)⟩,hn⟩
  · exact fun h => ⟨h.1.1,h.2⟩

/-- Exact physical integer width represented by the word-sum of this candidate. -/
theorem CandidateRows.score (h : CandidateRows enum hl hg dir L y) :
    (∑ i, if y (.inr (.inl i)) then ParseBatchSort.value (fun j => y (.inr (.inr (.inr (i,.inl j))))) else 0) =
      terminalScore p.pack (fun v => productMotion (d+2) (Equiv.refl _) hg (levelCast hl (p.site v))) p.active := by
  unfold terminalScore
  symm
  apply Fintype.sum_of_injective dir.cables dir.cables.injective
  · intro i hi
    simp [h.hole i hi]
  · intro e
    rw [h.active,h.names.widths]
    change (if p.active e ∧ addressAfter hl hg (p.site (p.pack.layout.src e)) ≠
      addressAfter hl hg (p.site (p.pack.layout.dst e)) then p.pack.layout.width e else 0) =
      if p.charged e && decide _ then storedWidth p.pack.layout dir.cables dir.dummy (dir.cables e) else 0
    have hw := Packing.Names.width_slot p.pack.layout dir.cables dir.dummy e
    change storedWidth p.pack.layout dir.cables dir.dummy (dir.cables e) = p.pack.layout.width e at hw
    rw [hw]
    simp only [Bool.and_eq_true,decide_eq_true_eq,charge_iff (hl := hl) (hg := hg)]

/-- The same reserved sparse rows, now interpreted as rows of the site pack. -/
def boundaryRows (dir : Normalized.Directory p V E) : Rows ⟨V,E⟩ p.pack.layout :=
  ⟨dir.sites,dir.cables⟩

set_option maxHeartbeats 1200000 in
/-- The returned data form the next subdivision's public route-row input. -/
theorem CandidateRows.ready (h : CandidateRows enum hl hg dir L y) (r : SiteRoutes p.pack (Cube D) (d+1) L)
    (hs : ∀ v, reduceMove (d+1) (r.origin v) = addressAfter hl hg (p.site v))
    (ha : ∀ e, r.active e ↔ p.active e ∧ addressAfter hl hg (p.site (p.pack.layout.src e)) ≠
      addressAfter hl hg (p.site (p.pack.layout.dst e))) (hm : r.FirstAligned) :
    RouteRows.Ready enum p.pack r (boundaryRows dir) dir.dummy y := by
  refine ⟨h.names,?_,h.present,?_,h.hole,?_⟩
  · intro v j
    change y (.inr (.inr (.inl (dir.sites v,j)))) = _
    rw [h.origins v j,← hs]
    rfl
  · intro e
    change y (.inr (.inl (dir.cables e))) = _
    rw [h.active]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact (charge_iff e).trans (ha e).symm
  · intro e he t
    apply Bool.eq_iff_iff.mpr
    let src := addressAfter hl hg (p.site (p.pack.layout.src e))
    let dst := addressAfter hl hg (p.site (p.pack.layout.dst e))
    have hx := h.moves e t
    change y (.inl (dir.cables e,.inr t)) = true ↔ dst = src * reduceMove (d+1) t.val ∧ _ at hx
    change y (.inl (dir.cables e,.inr t)) = true ↔ decide _ = true
    rw [hx,decide_eq_true_eq]
    let τ := r.step e he
    let ord := Fintype.equivFin ↥(allowedMoves (Cube D) L)
    have hit : dst = src * reduceMove (d+1) τ.val := by
      change addressAfter hl hg (p.site (p.pack.layout.dst e)) =
        addressAfter hl hg (p.site (p.pack.layout.src e)) * _
      rw [← hs,← hs]; exact r.aligned e he
    have min (j : Fin (Fintype.card ↥(allowedMoves (Cube D) L))) (hj : j ∈ SiteRoutes.alignedIndices L (d+1) src dst) :
        ord τ ≤ j := hm e he j (by rw [hs,hs]; exact hj)
    have mem (v : ↥(allowedMoves (Cube D) L)) (hv : dst = src*reduceMove (d+1) v.val) :
        ord v ∈ SiteRoutes.alignedIndices L (d+1) src dst := by
      simpa only [SiteRoutes.alignedIndices,Finset.mem_filter,Finset.mem_univ,true_and,ord,Equiv.symm_apply_apply] using hv
    constructor
    · rintro ⟨ht,hmin⟩
      exact ord.injective (le_antisymm (hmin (ord τ) (mem τ hit)) (min (ord t) (mem t ht)))
    · rintro rfl; exact ⟨hit,min⟩

end PackedHistoryCircuit.Terminal

namespace PackedHistoryCircuit.RouteRows

open Cover Cover.AddressCircuit Shortening Shortening.Adaptive Shortening.PublicCapacity
open scoped Classical

/-- Relabelling the external ports at an epoch boundary keeps the exact stored
site and cable rows. Each flattened port is still attached to its original site. -/
theorem Ready.flatten {I P : Type} [Fintype I] {K : Type*} {q d D k b w : ℕ} {L : ℝ}
    {enum : Fin q ≃ I} {bits : P → ℕ} {p : Pack D (Port k P b) (width bits k b) K}
    {r : SiteRoutes p I d L} {s : Shape} {rows : Rows s p.layout} {dummy : Fin s.edges → p.layout.Site}
    {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool}
    (h : Ready enum p r rows dummy x) :
    Ready enum (flattenPack b p) r.flatten rows.flatten dummy x :=
  ⟨⟨h.names.addresses,h.names.widths⟩,h.origins,h.present,h.active,h.hole,h.move⟩

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSeedTapeRate

/-! # Literal space for the full original private site tape

One string carries the length header, the padded one-copy box body, and one three-word
sidecar record per possible weighted occurrence. The zero-count sidecar still carries
its own header. All bottom copies at the same site share this string.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew

/-- Common one-copy tape width, independent of the verifier and its private routes. -/
noncomputable def seedDescriptionWidth (n r q depth H bodyCap : ℕ) :=
  H + bodyCap + H*(1 + 3*seedSiteCapacity n r q depth)

/-- Every actual sidecar fits the published site tape. -/
theorem sidecar_room {n r q depth : ℕ} (H bodyCap : ℕ) (ps : List TallySidecar.Position)
    (fits : ps.length ≤ seedSiteCapacity n r q depth) :
    H+bodyCap+(TallySidecar.bits H ps).length ≤ seedDescriptionWidth n r q depth H bodyCap := by
  rw [TallySidecar.bits_length]
  unfold seedDescriptionWidth
  gcongr

private theorem seedTape_le (n r q depth H bodyCap A L D : ℕ) (head : H ≤ A*L^D)
    (body : bodyCap ≤ A*(seedChannelWidth n r q depth+1)*L^D) :
    seedDescriptionWidth n r q depth H bodyCap ≤ 9*A*(seedChannelWidth n r q depth+1)*L^D := by
  let C := seedChannelWidth n r q depth
  have cap := (seed_capacity_le n r q depth).2
  change seedSiteCapacity n r q depth ≤ 2*C at cap
  change bodyCap ≤ A*(C+1)*L^D at body
  change H+bodyCap+H*(1+3*seedSiteCapacity n r q depth) ≤ 9*A*(C+1)*L^D
  nlinarith only [head,body,Nat.mul_le_mul_left H (Nat.mul_le_mul_left 3 cap),
    Nat.mul_le_mul_right (6*C) head,Nat.zero_le (A*L^D),Nat.zero_le (A*L^D*C)]

private theorem batch_mono {r n : ℕ} (hn : 1 ≤ n) {v w : ℝ} (small : v ≤ w)
    (rmax : (r:ℝ) ≤ 2^((n:ℝ)^v)) : (r:ℝ) ≤ 2^((n:ℝ)^w) :=
  rmax.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hn) small))

/-- At the actual selected cover level a padded box with a bounded number of word fields
per incident fine factor fits in one processor half-literal. All original bundles'
full strings, including their sidecars, simultaneously fit in the reserved tails.
The same bound supplies the per-site payload used by the expanded record accounting. -/
theorem eventually_seed_tapes {α τ : ℝ} (hα : 0 < α) (hα' : α < 1/1000) (hτ : 0 < τ)
    (hτ' : τ < α/100) (q D : ℕ) [NeZero q] :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ r : ℕ, 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → ∀ depth : ℕ, depth+1 = initialDepth (Fin q) r n →
      ∀ H bodyCap K : ℕ, H ≤ A*(logWidth r n)^D →
        bodyCap ≤ A*(seedChannelWidth n r q depth+1)*(logWidth r n)^D →
        let V := GridHosts.tileCount q depth
        let dB := seedDescriptionWidth n r q depth H bodyCap
        (dB:ℝ) ≤ B*(n:ℝ)^(1/10+τ/20)*(logWidth r n:ℝ)^(D+3) ∧
        ((V*dB : ℕ):ℝ) ≤ B*volume τ r n*(logWidth r n:ℝ)^(D+3) ∧
        dB ≤ literal α n/2 ∧ K^epochs τ n * V * dB ≤ teams α τ K n*r*(literal α n/2) := by
  obtain ⟨u,hu,seed⟩ := eventually_seed_capacity q hτ
  obtain ⟨v,hv,tails⟩ := eventually_private_directory_fits hα hα' hτ hτ' (D+3)
  obtain ⟨w,hw,poly⟩ := exists_polylog_budget (D+3) (show 0 < τ/2000 by positivity)
  let ω := min (min u v) w
  refine ⟨ω,lt_min (lt_min hu hv) hw,fun A => ?_⟩
  let C : ℝ := (96*(4*q+1)+1:ℝ)*factor (Fin q)
  let B := (9*A:ℝ)*(C+1)
  have hB : 0 ≤ B := by dsimp [B,C]; positivity
  refine ⟨B,hB,?_⟩
  have short := eventually_le_rounded_width
    (show 1/10+τ/20+τ/2000 < 1-α/3 by linarith) (show 0 < 1-α/3 by linarith)
    (show (0:ℝ) < 1/2 by norm_num) B
  filter_upwards [seed,tails B hB,poly,short,eventually_ge_atTop 1,
    eventually_rpow_gap (show (0:ℝ) < 9/10 by norm_num) (sites (Fin q) 1)] with n seedN tailN polyN shortN hn coverN
  intro r hr rmax depth hd H bodyCap K head body V dB
  let L := logWidth r n
  let θ := (1/10+τ/20:ℝ)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  have hr1 : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hLN : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    exact (show 1 = Nat.clog 2 2 by decide).le.trans (Nat.clog_mono_right 2 (by nlinarith))
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hLN
  have hθ : 1 ≤ (n:ℝ)^θ := Real.one_le_rpow hn1 (by dsimp [θ]; positivity)
  have hc := (seedN r hr (batch_mono hn ((min_le_left _ _).trans (min_le_left _ _)) rmax) depth hd).1
  have hc1 : (seedChannelWidth n r q depth:ℝ)+1 ≤ (C+1)*(n:ℝ)^θ*L^3 := by
    have one := one_le_mul_of_one_le_of_one_le hθ (one_le_pow₀ hl (n:=3))
    change (seedChannelWidth n r q depth:ℝ) ≤ C*(n:ℝ)^θ*L^3 at hc
    linarith
  have raw := seedTape_le n r q depth H bodyCap A L D head body
  have sized : (dB:ℝ) ≤ B*(n:ℝ)^θ*L^(D+3) := calc
    _ ≤ (9*A:ℝ)*((seedChannelWidth n r q depth:ℝ)+1)*L^D := by exact_mod_cast raw
    _ ≤ (9*A:ℝ)*((C+1)*(n:ℝ)^θ*L^3)*L^D := by gcongr
    _ = _ := by rw [pow_add]; dsimp [B]; ring
  have cover : (sites (Fin q) 1:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) :=
    (by simpa only [Real.rpow_zero,mul_one] using coverN : (sites (Fin q) 1:ℝ) ≤ (n:ℝ)^(9/10:ℝ)).trans
      (le_mul_of_one_le_left (by positivity) hr1)
  have hV := (initial_sites (Fin q) cover).2
  rw [←hd] at hV
  have siteEq : sites (Fin q) (depth+1) = V := by
    dsimp only [V,sites,GridHosts.tileCount]
    simp only [← Nat.card_eq_fintype_card]
  rw [siteEq] at hV
  have total : ((V*dB:ℕ):ℝ) ≤ B*volume τ r n*(L:ℝ)^(D+3) := calc
    _ ≤ (r*(n:ℝ)^(9/10:ℝ))*(B*(n:ℝ)^θ*L^(D+3)) := by push_cast; gcongr
    _ = _ := by
      rw [volume, show (1+τ/20:ℝ) = 9/10+θ by dsimp [θ]; ring,Real.rpow_add hn0 (9/10) θ]; ring
  have small := polyN r hr (batch_mono hn (min_le_right _ _) rmax)
  have smallTape : (dB:ℝ) ≤ (1/2:ℝ)*literal α n := calc
    _ ≤ B*(n:ℝ)^θ*(n:ℝ)^(τ/2000) := sized.trans (mul_le_mul_of_nonneg_left small (by positivity))
    _ = B*(n:ℝ)^(θ+τ/2000) := by rw [Real.rpow_add hn0 θ (τ/2000)]; ring
    _ ≤ _ := shortN
  have fit : dB ≤ literal α n/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    exact_mod_cast (show (dB:ℝ)*2 ≤ literal α n by linarith)
  exact ⟨sized,total,fit,tailN r K V dB hr (batch_mono hn ((min_le_left _ _).trans (min_le_right _ _)) rmax) total⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomGridSite

/-! # The complete one-copy directory and public birth program of a bottom site

The original fine factors, relocation checks and both padding tests are private.
The site-local public layer consists of one repeat box and one interval tie per
incident public word. The weighted sidecar remains the filtered list of genuine
original factors even after all padding and relocation checks are inserted.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

/-- Private one-copy report padding also fixes the unused lanes before the final
absolute use-link descriptors are added to the cell. -/
def reportZeros (orig used cap : ℕ) : List Factor :=
  (List.range (cap-used)).map (fun k => GridPadding.zeroFactor (orig+used+k))

/-- Before and after assembly with the final report links, the private padding gives
one possible bit at every unused relative report address. -/
theorem reportZeros_pass (orig used cap off copy : ℕ) (bank : ℕ → Bool) :
    ((reportZeros orig used cap).all (fun f => (f.observe bank off copy).isSome)) = true ↔
      ∀ k < cap-used, bank (off+(orig+used+k)) = false := by
  simp only [reportZeros,List.all_eq_true,List.forall_mem_map,List.mem_range,GridPadding.observe_zero]
  constructor
  · intro h k hk
    cases he : bank (off+(orig+used+k)) <;> simp_all
  · intro h k hk
    simp [h k hk]

/-- Every source in an arbitrary private box is listed at most once per factor. -/
theorem count_le_length (fs : List Factor) : count fs ≤ fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [count] <;> omega

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "fs" => GridBoxes.factors N cell v siteID edgeID portID rules
local notation "wireChecks" => wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v

/-- Actual integer bounds, including the two public capacities, for the cell's
physical work slab in each copy. -/
noncomputable def slab (capFine capReport : ℕ) (hf : GridBoxes.stride N cell v ≤ capFine)
    (hs : Fintype.card {u : N.Site // cell u = v} ≤ capReport) : Slab where
  guessed := guessedSize N cell v
  supplied := suppliedSize N cell v
  capFine := capFine
  incoming := incoming G v
  used := count fs
  capReport := capReport
  fineFits := hf
  reportFits := (count_le_length fs).trans (by simpa only [factors,List.length_map,siteList_length] using hs)

/-- One immutable private list for all copies of the box. -/
noncomputable def stored (capFine capReport : ℕ) : List Factor :=
  let orig := capFine+incoming G v
  stage orig fs ++ wireChecks capFine ++ reportZeros orig (count fs) capReport

private theorem stage_shift (off next : ℕ) (rows : List Factor) :
    ∀ f ∈ stage next rows, Factor.shift off f = f := by
  induction rows generalizing next with
  | nil => simp [stage]
  | cons r rows ih => cases r <;> exact List.forall_mem_cons.mpr ⟨rfl,ih _⟩

/-- All stored factors have only relative reads. Relocating the immutable
box to any final cell changes neither its bytes nor any source field. -/
theorem stored_shift (capFine capReport off : ℕ) :
    ∀ f ∈ stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
      rules capFine capReport, Factor.shift off f = f := by
  simp only [stored,List.forall_mem_append]
  refine ⟨⟨stage_shift off _ fs,?_⟩,?_⟩
  · intro f hf
    have none := List.filterMap_eq_nil_iff.mp (wiring_tags N cell position pack width owner lane aligned
      edgeID portID channelID groupID v capFine) f hf
    cases f <;> simp_all [factorTag,Factor.shift]
  · intro f hf
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hf
    rfl

/-- The actual persistent bottom birth site, with one local work slab per copy.
The public layer has no information about the privately selected fine routes. -/
noncomputable def born (copies capFine capReport : ℕ) : Site :=
  let orig := capFine+incoming G v
  let stride := bottomStride orig capReport
  ⟨copies*stride, incoming (BottomRepeat.wide G copies) v,
    [stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport],
    [[.box 0 0 copies stride] ++ BottomRepeat.ties G channelID groupID v copies capFine stride]⟩

/-- At birth the complete public description uses only the single box record and
one row for each true cable or grouped port. -/
theorem born_rows (copies capFine capReport : ℕ) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport).rows.length = 1+Fintype.card (BottomRepeat.Row G v) := by
  simp only [born,Site.rows,List.reverse_singleton,List.flatten_cons,List.flatten_nil,
    List.append_nil,List.singleton_append,List.length_cons,BottomRepeat.ties_length]
  exact Nat.add_comm _ _

/-- The private evaluator visits exactly the immutable stored list at each actual
copy stride, once, with no extra occurrence coming from its public word ties. -/
theorem born_occurrences (copies capFine capReport : ℕ) :
    let s := born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
      v rules copies capFine capReport
    let stride := bottomStride (capFine+incoming G v) capReport
    s.directory.occurrences = (List.range copies).flatMap (fun i =>
      (s.boxes[0]?.getD []).map fun f => (⟨f,i*stride,i⟩ : Occurrence)) := by
  intro s stride
  simp only [Directory.occurrences,Site.directory,s,Site.rows,born,List.reverse_singleton,List.flatten_cons,
    List.flatten_nil,List.append_nil,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.getD_eq_getElem?_getD,List.getElem?_cons_zero,Option.getD_some,Nat.zero_add]
  have discard {T : Type} (xs ys : List T) (h : ys = []) : xs ++ ys = xs := by simp [h]
  apply discard
  apply List.flatMap_eq_nil_iff.mpr
  intro r hr
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
  rfl

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSiteGrid

/-! # Integral site routes and potential of the initial public neighbor grid

Only the grid channels crossing between distinct physical sites are charged.
The repeated-width grid is regular, so its endpoint concentration is bounded
by twice its total possible cable width. The construction uses the integral
routing generators present in the epoch schedule.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs

open Crossing Shortening Cover Epoch Finset
open scoped Classical

variable {D q d : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}

/-- The vertex and channel numbering of a public directed Cayley grid. This
description applies also after grouping its exterior slots into intervals. -/
structure GridShape (N : Network D P bits) (q d : ℕ) where
  /-- All physical vertices, indexed by the product deck. -/
  vertex : N.Site ≃ (Fin q → Deck (d+1))
  /-- One physical cable for every site and every direction. -/
  channel : N.Edge ≃ ((Fin q → Deck (d+1)) × DeckGrid.Direction q)
  /-- The site component of the channel is its source. -/
  source : ∀ e, vertex (N.src e) = (channel e).1
  /-- The target is the source translated by the public direction letter. -/
  target : ∀ e, vertex (N.dst e) = (channel e).1 * DeckGrid.step q (d+1) (channel e).2

namespace GridShape

/-- Reindexing the deck coordinates from the finite numbered grid to the cube. -/
def coordinate (ord : Cube D ≃ Fin q) : (Fin q → Deck (d+1)) ≃ (Cube D → Deck (d+1)) :=
  ord.symm.arrowCongr (Equiv.refl _)

private noncomputable def representative (d : ℕ) (g : Deck (d+1)) : gamma 1 :=
  (QuotientGroup.mk'_surjective ((gamma (d+1)).subgroupOf (gamma 1)) g).choose

private theorem representative_eq (g : Deck (d+1)) : (representative d g : Deck (d+1)) = g :=
  (QuotientGroup.mk'_surjective ((gamma (d+1)).subgroupOf (gamma 1)) g).choose_spec

private def letter (ord : Cube D ≃ Fin q) (j : DeckGrid.Direction q) : Cube D → gamma 1 :=
  fun i => if ord i = j.1 then ⟨j.2.val,routingGenerators_mem _ j.2.property⟩ else 1

private theorem reduce_letter (ord : Cube D ≃ Fin q) (j : DeckGrid.Direction q) :
    reduceMove d (letter ord j) = coordinate ord (DeckGrid.step q (d+1) j) := by
  funext i
  by_cases hi : ord i = j.1 <;> simp [coordinate,reduceMove,letter,DeckGrid.step,productStep,hi]

variable {N : Network D P bits} (S : GridShape N q d) (ord : Cube D ≃ Fin q)
variable [Field K] (F : Factory D K) (table : N.Tables K)

/-- Integral lifts of every public grid vertex. Their reductions are the
numbered grid sites in the cube coordinate convention. -/
noncomputable def origin (v : N.Site) : Cube D → gamma 1 :=
  fun i => representative d (S.vertex v (ord i))

/-- Reducing a vertex lift recovers its exact public physical site. -/
theorem origin_reduction (v : N.Site) :
    reduceMove d (S.origin ord v) = coordinate ord (S.vertex v) :=
  funext fun i => representative_eq (S.vertex v (ord i))

/-- The actual bottom site pack for the public grid. Every nonlocal directed
cable is registered, including the padded ones with zero endpoint factors. -/
noncomputable def routesWith {L : ℝ} (allow : ∀ a : Cube D → gamma 1, a ≠ 1 →
    (∀ i, a i = 1 ∨ (a i).val ∈ routingGenerators) → a ∈ allowedMoves (Cube D) L) :
    SiteRoutes (Pack.mk N table) (Cube D) d L where
  origin := S.origin ord
  active e := decide (S.vertex (N.src e) ≠ S.vertex (N.dst e))
  step e he := by
    let j := (S.channel e).2
    refine ⟨letter ord j,allow _ ?_ ?_⟩
    · intro eq
      have red := reduce_letter (d := d) ord j
      rw [eq] at red
      have hj : DeckGrid.step q (d+1) j = 1 := by
        apply (coordinate ord).injective
        exact red.symm
      have h := of_decide_eq_true he
      apply h
      rw [S.source,S.target,show DeckGrid.step q (d+1) (S.channel e).2 = 1 from hj,mul_one]
    · intro i
      by_cases hi : ord i = j.1
      · exact Or.inr (by simp [letter,hi])
      · exact Or.inl (by simp [letter,hi])
  aligned e _ := by
    change reduceMove d (S.origin ord (N.dst e)) =
      reduceMove d (S.origin ord (N.src e)) * reduceMove d (letter ord (S.channel e).2)
    rw [S.origin_reduction,S.origin_reduction,S.source,S.target,reduce_letter]
    rfl

/-- Initial physical routes at the generator budget of this outer factory. -/
noncomputable def routes : SiteRoutes (Pack.mk N table) (Cube D) d F.L :=
  S.routesWith ord table F.generators

/-- In the actual routed grid a cable is charged precisely when it connects
distinct sites. -/
theorem active_iff (e : N.Edge) : (S.routes ord F table).active e ↔ N.src e ≠ N.dst e := by
  change decide (S.vertex (N.src e) ≠ S.vertex (N.dst e)) = true ↔ _
  simp

private theorem sum_active_le {V : Type*} [Fintype V] (act : V → Bool) (f : V → ℝ)
    (hf : ∀ e, 0 ≤ f e) : (∑ e : {e : V // act e}, f e) ≤ ∑ e : V, f e := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun e => act e = true) f]
  exact le_add_of_nonneg_right (sum_nonneg fun e _ => hf e)

omit [Field K] in
/-- With uniform width bound W, all sites have at most two ends of width W
per direction, counting both source and destination separately. -/
theorem incidence_le_of_reduction {L : ℝ} (s : SiteRoutes (Pack.mk N table) (Cube D) d L)
    (horigin : ∀ v, reduceMove d (s.origin v) = coordinate ord (S.vertex v)) {W : ℕ} (hwidth : ∀ e, N.width e ≤ W) (tile : Cube D → Deck (d+1)) :
    s.incidence tile ≤ 2 * Fintype.card (DeckGrid.Direction q) * (W : ℝ) := by
  let G := Fin q → Deck (d+1)
  let J := DeckGrid.Direction q
  let g := (coordinate ord).symm tile
  have end_le (endp : N.Edge → N.Site) (shift : J → Equiv.Perm G)
      (he : ∀ e, S.vertex (endp e) = shift (S.channel e).2 (S.channel e).1) :
      (∑ e : s.Active, if reduceMove d (s.origin (endp e.val)) = tile then (N.width e : ℝ) else 0) ≤
        Fintype.card J * (W : ℝ) := by
    let f (e : N.Edge) := if reduceMove d (s.origin (endp e)) = tile then (N.width e : ℝ) else 0
    have loc (e : N.Edge) : reduceMove d (s.origin (endp e)) = tile ↔
        shift (S.channel e).2 (S.channel e).1 = g := by
      rw [show reduceMove d (s.origin (endp e)) = coordinate ord (S.vertex (endp e)) from
        horigin _,he,← (coordinate ord).eq_symm_apply]
    calc
      _ ≤ ∑ e : N.Edge, f e := sum_active_le s.active f (fun e => by dsimp [f]; split <;> positivity)
      _ ≤ ∑ e : N.Edge, if shift (S.channel e).2 (S.channel e).1 = g then (W : ℝ) else 0 := by
        apply sum_le_sum
        intro e _
        dsimp only [f]
        by_cases h : shift (S.channel e).2 (S.channel e).1 = g
        · rw [ite_eq_left ((loc e).mpr h),ite_eq_left h]
          exact_mod_cast hwidth e
        · rw [ite_eq_right (fun eq => h ((loc e).mp eq)),ite_eq_right h]
      _ = ∑ e : G × J, if shift e.2 e.1 = g then (W : ℝ) else 0 :=
        S.channel.sum_comp (fun e => if shift e.2 e.1 = g then (W : ℝ) else 0)
      _ = _ := by
        rw [Fintype.sum_prod_type_right]
        have leg (j : J) : (∑ z : G, if shift j z = g then (W : ℝ) else 0) = W := by
          calc
            _ = ∑ z : G, if z = g then (W : ℝ) else 0 :=
              Equiv.sum_comp (shift j) (fun z => if z = g then (W : ℝ) else 0)
            _ = _ := by
              rw [sum_eq_single g]
              · exact ite_eq_left rfl
              · intro z _ hz; exact ite_eq_right hz
              · intro hg; exact False.elim (hg (mem_univ _))
        simp [leg]
  have hl := end_le N.src (fun _ => Equiv.refl G) S.source
  have hr := end_le N.dst (fun j => Equiv.mulRight (DeckGrid.step q (d+1) j)) S.target
  apply (add_le_add hl hr).trans_eq
  dsimp [J]
  ring

/-- Incidence of the grid using the schedule's chosen integral lifts. -/
theorem incidence_le {W : ℕ} (hwidth : ∀ e, N.width e ≤ W) (tile : Cube D → Deck (d+1)) :
    (S.routes ord F table).incidence tile ≤ 2 * Fintype.card (DeckGrid.Direction q) * (W : ℝ) := by
  exact S.incidence_le_of_reduction ord table _ (S.origin_reduction ord) hwidth tile

omit [Field K] in
set_option maxHeartbeats 1000000 in
/-- Nonlocal cable bits and weighted site concentration of the physical grid.
The bound includes all padded and repeated channels, independently of the
private equality/box factors installed at the vertices. -/
theorem potential_le_of_reduction {L weight : ℝ} (s : SiteRoutes (Pack.mk N table) (Cube D) d L)
    (horigin : ∀ v, reduceMove d (s.origin v) = coordinate ord (S.vertex v)) (hwgt : 0 ≤ weight)
    {W : ℕ} (hwidth : ∀ e, N.width e ≤ W) :
    s.potential weight ≤
      (1+2*weight) * CoverScale.sites (Cube D) d * Fintype.card (DeckGrid.Direction q) * (W : ℝ) := by
  let V := CoverScale.sites (Cube D) d
  let J := Fintype.card (DeckGrid.Direction q)
  let A := 2 * (J : ℝ) * W
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hbits : s.nonlocalWidth ≤ (V : ℝ)*J*W := by
    have hcard : Fintype.card N.Edge = V * J := by
      rw [Fintype.card_congr S.channel,Fintype.card_prod,Fintype.card_congr (coordinate (d := d) ord)]
      exact congrArg (· * J) (card_eq_sites (Cube D) d _)
    calc
      _ ≤ ∑ _ : N.Edge, (W : ℝ) := by
        apply sum_le_sum
        intro e _
        split
        · exact_mod_cast hwidth e
        · positivity
      _ = _ := by simp [hcard,mul_assoc]
  have hinc : s.incidenceConcentration ≤ V * A := by
    have bound (tiles : Fintype (Cube D → Deck (d+1))) :
        @tileConcentration _ tiles s.incidence ≤ (V : ℝ)*A := by
      let _ := tiles
      have he : @binEnergy _ tiles s.incidence ≤ (V : ℝ)*A^2 := by
        calc
          _ ≤ ∑ _ : Cube D → Deck (d+1), A^2 := by
            apply sum_le_sum
            intro tile _
            have h0 : 0 ≤ s.incidence tile := by
              unfold SiteRoutes.incidence
              apply add_nonneg <;> apply sum_nonneg <;> intro e _ <;> split <;> positivity
            exact pow_le_pow_left₀ h0 (S.incidence_le_of_reduction ord table s horigin hwidth tile) 2
          _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,card_eq_sites (Cube D) d tiles]; rfl
      unfold tileConcentration
      rw [card_eq_sites (Cube D) d tiles]
      calc
        _ ≤ Real.sqrt V * Real.sqrt (V * A^2) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _)
        _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq hA,← mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)]
    exact bound _
  have hw := mul_le_mul_of_nonneg_left hinc hwgt
  change s.nonlocalWidth + weight * s.incidenceConcentration ≤ _
  dsimp only [A] at hw
  change _ ≤ (1+2*weight) * V * J * W
  linarith only [hbits,hw]


/-- Potential of the public grid in the outer epoch factory. -/
theorem potential_le {W : ℕ} (hwidth : ∀ e, N.width e ≤ W) :
    (S.routes ord F table).potential F.weight ≤
      (1+2*F.weight) * CoverScale.sites (Cube D) d * Fintype.card (DeckGrid.Direction q) * (W : ℝ) := by
  exact S.potential_le_of_reduction ord table _ (S.origin_reduction ord) F.weight_pos.le hwidth

end GridShape
end Packing.PhysicalEpochs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSiteDecay

/-!
# Physical cable width at the last epoch

The potential of a site-routed pack counts its actual nonlocal bits together
with its weighted endpoint concentration. Applying the recurrence to each
dependent selected history gives the uniform exterior budget at the depth
chosen from the team size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs.Factory

open Shortening Shortening.Adaptive Cover Epoch Filter TeamScales Finset
open scoped Classical
attribute [local instance] Epoch.Round.portFintype

variable {D : ℕ} {K : Type*} [Field K] (F : Factory D K)
variable {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ}
variable (deep : F.floor + 1 + F.drop*T ≤ start)

include deep in
private theorem volume_le {t : ℕ} (ht : t ≤ T) :
    CoverScale.sites (Cube D) (F.depth start t) ≤ CoverScale.sites (Cube D) start := by
  have hmul := Nat.mul_le_mul_left F.drop ht
  have hs : 1 ≤ F.depth start t := by
    unfold depth
    omega
  let d := F.depth start t
  have hadd : d + F.drop*t = start := by dsimp [d,depth]; omega
  conv_rhs => rw [← hadd,CoverScale.sites_add _ hs]
  apply Nat.le_mul_of_pos_left
  exact pow_pos (zero_lt_one.trans (CoverScale.one_lt_factor _)) _

set_option maxHeartbeats 1200000 in
/-- Dividing by the number of original copies allows the same scalar
recurrence to dominate every physical branch, including the incidence
contribution to its potential. The copy count at the bottom is independent
of the representation of the bottom external slots. -/
theorem normalized_bound {b : ℕ} (hb : 0 < b) (bottom : F.State bits start 0)
    (I : ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hbase : bottom.route.potential F.weight / b ≤ I 0)
    (hvol : F.E * CoverScale.sites (Cube D) start ≤ A)
    (hstep : ∀ t < T, I t / 2 + A ≤ I (t+1)) (t : ℕ)
    (q : (F.histories deep bottom t).Index) :
    ((F.histories deep bottom t).term q).route.potential F.weight / ((b : ℝ) * F.fan^t) ≤ I t := by
  let count (t : ℕ) : ℝ := b * (F.fan : ℝ)^t
  have hk : 0 < F.k := by have := F.k_two; omega
  have hfan : 0 < F.fan := pow_pos hk _
  have hc t : 1 ≤ count t :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hb)
      (one_le_pow₀ (by exact_mod_cast hfan))
  apply (div_le_iff₀ (zero_lt_one.trans_le (hc t))).mpr
  refine history_induction bottom (F.epoch deep) (fun n p => p.route.potential F.weight ≤ I n * count n) ?_ ?_ t q
  · simpa [count] using (div_le_iff₀ (show 0 < (b : ℝ) by exact_mod_cast hb)).mp hbase
  intro n child hchild
  by_cases ht : n < T
  · let H := F.output deep ht child
    let Z : ProfileSum (F.State bits start (n+1)) :=
      ⟨Fin H.terms,inferInstance,fun j => ⟨H.pack j,reindexRoutes (F.levels deep ht).2.1 (H.routes j)⟩⟩
    rw [show F.epoch deep n child = Z from dite_eq_left ht]
    intro j
    change (reindexRoutes _ (H.routes j)).potential F.weight ≤ _
    rw [reindexRoutes_potential]
    have he := H.bound j
    have hmax : maximumLeaf hk id
        (fun i => (reindexRoutes (F.levels deep ht).2.2.symm (child i).route).potential F.weight) ≤ I n * count n := by
      apply sup'_le
      intro i _
      exact (reindexRoutes_potential _ _ _).le.trans (hchild i)
    have hv (tiles : Fintype (Cube D → Deck (F.depth start (n+1)-1+1+F.drop+1))) :
        F.E * (@Fintype.card _ tiles : ℝ) ≤ A := by
      rw [card_eq_sites (Cube D) _ tiles]
      rw [(F.levels deep ht).2.2]
      apply le_trans _ hvol
      apply mul_le_mul_of_nonneg_left _ F.E_pos.le
      exact_mod_cast F.volume_le deep ht.le
    have hden : (F.k : ℝ)^F.stages = (F.fan : ℝ) := (Nat.cast_pow F.k F.stages).symm
    have hcst := le_mul_of_one_le_right hA (hc n)
    have hn := mul_le_mul_of_nonneg_right (hstep n ht) (zero_lt_one.trans_le (hc n)).le
    have hy : (H.routes j).potential F.weight / (F.fan : ℝ) ≤ I (n+1)*count n := by
      rw [← hden]
      apply he.trans
      apply (add_le_add (div_le_div_of_nonneg_right hmax (by norm_num : (0:ℝ) ≤ 2)) (hv _)).trans
      apply (add_le_add_right hcst _).trans
      convert hn using 1; ring
    calc
      _ ≤ (I (n+1)*count n) * (F.fan : ℝ) :=
        (div_le_iff₀ (by exact_mod_cast hfan)).mp hy
      _ = _ := by dsimp [count]; rw [pow_succ]; ring
  · let Z : ProfileSum (F.State bits start (n+1)) := ⟨Empty,inferInstance,Empty.elim⟩
    rw [show F.epoch deep n child = Z from dite_eq_right ht]
    exact fun q => Empty.elim q

private noncomputable def envelope (x A : ℝ) : ℕ → ℝ
  | 0 => x
  | t+1 => envelope x A t / 2 + A

/-- Little-o of the rounded exterior budget, simultaneously for all physical
histories and all positive batch sizes up to the prescribed stretched
exponential. The initial cost is measured on the very bottom bundle fed to
the first epoch. -/
theorem eventually_nonlocal_width {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1/2) (u : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ (C ε : ℝ), 0 ≤ C → 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
    ∀ {P : Type} [Fintype P] {bits : P → ℕ} {b start : ℕ} (_hb : 0 < b)
      (deep : F.floor + 1 + F.drop * epochs τ n ≤ start)
      (_hv : (CoverScale.sites (Cube D) start : ℝ) ≤ r * (n : ℝ) ^ (9/10 : ℝ))
      (bottom : F.State bits start 0),
      bottom.route.potential F.weight / b ≤ C * volume τ r n * (logWidth r n : ℝ)^u →
      ∀ q : (F.histories deep bottom (epochs τ n)).Index,
        ((F.histories deep bottom (epochs τ n)).term q).route.nonlocalWidth /
          ((b : ℝ) * F.fan ^ epochs τ n) ≤ ε * exterior (τ/5) r n := by
  obtain ⟨ω,hω,h⟩ := eventually_charged_width hτ hτ' u
  refine ⟨ω,hω,?_⟩
  intro C ε hC hε
  filter_upwards [h C F.E ε hC F.E_pos.le hε] with n hn
  intro r hr hr' P _ bits b start hb deep hv bottom hbot q
  let a := F.E * r * (n : ℝ)^(9/10 : ℝ)
  let f := envelope (bottom.route.potential F.weight / b) a
  have hv' : F.E * CoverScale.sites (Cube D) start ≤ a := by
    simpa only [a,mul_assoc] using mul_le_mul_of_nonneg_left hv F.E_pos.le
  have hh := F.normalized_bound deep hb bottom f (show 0 ≤ a by dsimp [a]; exact mul_nonneg (mul_nonneg F.E_pos.le (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (le_refl _) hv' (fun _ _ => le_refl _) _ q
  have hcost := hn r hr hr' f hbot (fun _ _ => le_refl _)
  apply le_trans _ (hh.trans hcost)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact le_add_of_nonneg_right (mul_nonneg F.weight_pos.le
    ((F.histories deep bottom (epochs τ n)).term q).route.nonneg_width_concentration.2)

end Packing.PhysicalEpochs.Factory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridOwnerBank

/-! # Physical private bank addresses of the chosen grid term's fine assignments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse CellAddresses Diagonal.CellEntries
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {Cell Q : Type} [Fintype Cell] [DecidableEq Cell]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)
    {m n : ℕ} (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Public supplied cable subwords and external inputs in one actual private cell. -/
noncomputable def publicWords (c : Cell) (a : {q : Q // src q = c ∨ dst q = c} → Fin H → Bool)
    (x : ∀ p : {p : P // cell (N.attach p) = c}, Fin (bits p.val) → Bool) :
    ∀ u : Supplied N cell c, Fin (suppliedWidth N cell c u) → Bool
  | .inl e, i => a ⟨packing.channel e.val, e.property.imp
        ((packing.src_eq e.val).trans) ((packing.dst_eq e.val).trans)⟩ (packing.address ⟨e.val,i⟩).2
  | .inr p, i => x p i

/-- The actual one-copy storage of the chosen seed term: guessed internal words,
followed by the corresponding actual public boundary subwords. -/
noncomputable def physicalBits (c : Cell) (a : {q : Q // src q = c ∨ dst q = c} → Fin H → Bool)
    (x : ∀ p : {p : P // cell (N.attach p) = c}, Fin (bits p.val) → Bool) : Fin (stride N cell c) → Bool :=
  copyBits N cell c ((guessedWords N cell c edgeID).symm (hidden c))
    ((suppliedWords N cell c edgeID portID).symm (publicWords cell position packing c a x))

/-- Each address read by the actual sparse fine-site descriptor sees precisely
the wire or argument named by the fixed grid term at that vertex. -/
theorem accepts_ownerRead (rules : ∀ v, Rule N v) (v : N.Site) (a x) (bank : ℕ → Bool) (off copy : ℕ)
    (aligned : ∀ i, bank (off+i.val) = physicalBits cell position hidden packing edgeID portID (cell v) a x i) :
    accepts N cell (cell v) edgeID portID ⟨v,rfl⟩ bank off copy (rules v) =
      ownerRead cell position hidden packing (guard rules (fun p => bank (p.atBit copy 0))) v a x := by
  let c := cell v
  let values := publicWords cell position packing c a x
  let gs := (guessedWords N cell c edgeID).symm (hidden c)
  let xs := (suppliedWords N cell c edgeID portID).symm values
  have gx (e : N.InsideEdge cell c) (k : Fin (N.width e.val)) :
      guessedWords N cell c edgeID gs e k = hidden c e k :=
    congrFun (congrFun ((guessedWords N cell c edgeID).apply_symm_apply (hidden c)) e) k
  have sx (u : Supplied N cell c) (k : Fin (suppliedWidth N cell c u)) :
      xs (suppliedOrdinal N cell c edgeID portID u k) = values u k :=
    congrFun (congrFun ((suppliedWords N cell c edgeID portID).apply_symm_apply values) u) k
  rw [accepts_passes]
  unfold ownerRead fineFactor guard
  apply congrArg (fun read => (rules v).passes read (fun p => bank (p.atBit copy 0)))
  funext l
  rw [aligned]
  rcases l with ⟨e,k⟩ | ⟨p,k⟩
  · simp only [physicalBits,lane,copyBits,Equiv.symm_apply_apply,readLane]
    by_cases h : cell (N.src e.val) = cell (N.dst e.val)
    · simp only [wire,h,dite_true]
      apply gx
    · simp only [wire,h,dite_false,Sum.elim_inr]
      exact sx (.inl _) _
  · simp only [physicalBits,lane,copyBits,Equiv.symm_apply_apply,Sum.elim_inr,readLane,port]
    exact sx (.inr _) _

end Packing.GridBoxes

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type}

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance ownerBankDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

/-- All true fine verifier sites, including the equality sites on its chosen paths. -/
noncomputable abbrev routedFine := (wiredFine G d D W.trees).subdivide (wireRoutes position W.route)

/-- The named physical weight vertex remains an original site after subdivision. -/
noncomputable abbrev routedPowerSite (j : WeightSites n g r d) : (W.routedFine position).Site :=
  .inl (BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) j)

/-- The exact sparse Boolean and unary rules on the retained physical fine vertices. -/
noncomputable abbrev routedRules (report : WeightSites n g r d → Port) :=
  routedRule (wiredFine G d D W.trees) (wireRoutes position W.route) (W.originalRule report)

/-- Reading the physical report lane of a passing sparse site gives exactly the
selected bit of the corresponding named seed term. The fine data slab can start
at any offset in the surrounding bank, for any copy. -/
theorem seed_report_bank (z : W.Hidden position) (report : WeightSites n g r d → Port) (j : WeightSites n g r d)
    {m p : ℕ} (edgeID : (W.routedFine position).Edge ↪ Fin m) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p)
    (bank : ℕ → Bool) (off copy : ℕ) (a x)
    (hp : W.seedTags (Gadget := Gadget) position z ((W.seedWords (Gadget := Gadget) position z).site ((),j)) a x ≠ 0)
    (aligned : ∀ i, bank (off+i.val) = physicalBits (cell position W.route) position z
      (routedPacking position W.route (fun _ => le_rfl)) edgeID portID (cell position W.route (W.routedPowerSite position j)) a x i)
    (ok : accepts (W.routedFine position) (cell position W.route) (cell position W.route (W.routedPowerSite position j))
      edgeID portID ⟨W.routedPowerSite position j,rfl⟩ bank off copy (W.routedRules position report (W.routedPowerSite position j)) = true) :
    bank ((report j).atBit copy 0) =
      (W.seedWords (Gadget := Gadget) position z).selected ((W.seedWords (Gadget := Gadget) position z).site ((),j)) a x ((),j) :=
  W.seed_report position report z j (fun p => bank (p.atBit copy 0)) a x hp
    ((accepts_ownerRead (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
      edgeID portID (W.routedRules position report) (W.routedPowerSite position j) a x bank off copy aligned).symm.trans ok)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end
