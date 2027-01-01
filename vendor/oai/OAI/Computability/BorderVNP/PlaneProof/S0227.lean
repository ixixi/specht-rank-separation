module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0219
public import OAI.Computability.BorderVNP.PlaneProof.S0019
public import OAI.Computability.BorderVNP.PlaneProof.S0212
public import OAI.Computability.BorderVNP.PlaneProof.S0178
public import OAI.Computability.BorderVNP.PlaneProof.S0218
public import OAI.Computability.BorderVNP.PlaneProof.S0196
public import OAI.Computability.BorderVNP.PlaneProof.S0097
public import OAI.Computability.BorderVNP.PlaneProof.S0220
public import OAI.Computability.BorderVNP.PlaneProof.S0197
public import OAI.Computability.BorderVNP.PlaneProof.S0172

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenCompiledSampleChoice

/-! # Equation (6.2) for the compiled choices of actual geometric pack samples -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Packing PackMotions PackedDeckEnergy
open scoped Classical BorderVNP.Epoch.Cube

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)

private theorem named_energy {l : ℕ} (F : (Cube D → Deck l) × B.Bin → ℝ) :
    binEnergy (fun a : (Fin q → Deck l) × B.Bin => F (a.1 ∘ enum.symm,a.2)) = binEnergy F :=
  Equiv.sum_comp ((enum.arrowCongr (Equiv.refl (Deck l))).prodCongr (Equiv.refl B.Bin)) (fun a => (F a)^2)

include enum in
private theorem card_names (l : ℕ) :
    Fintype.card (Fin q → Deck l) = Fintype.card (Cube D → Deck l) :=
  Fintype.card_congr (enum.arrowCongr (Equiv.refl (Deck l)))

/-- The finite candidate probabilities of the actual uniform speed permutation
and independent Hecke words, in the order of the physical count banks. -/
noncomputable def indexedProbability (j : Fin m) : ℚ :=
  PackedDeckMean.motionProbability (lattice 1) elliptic (index j)

/-- Normalized deviation at the physical names equals the deviation at the
canonical bit-key names, for the same choices and the true pack sample law. -/
theorem sampled_deviation_eq {copies l : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (kind : Active input active → B.types) (lift : Active input active → Cube D → gamma 1)
    (choice : Fin copies → Fin m) (deck : Fin copies → Fin q → Deck l) :
    let C := B.deckCounts input active kind lift enum index
    let tags := B.tag (d := l) (n := n) input active kind lift
    let ω := fun i => deckSample enum index (choice i,deck i)
    binEnergy (fun a => SeedIntervals.count (parallelPacks input).layout (jointBin input tags ω) a / copies -
      binMean input tags (sampleProb l n) a) =
    binEnergy (fun a : (Fin q → Deck l) × B.Bin => (∑ i, moved C i (choice i,deck i) a)/copies -
      (∑ i, motionMean (motionWeight (fun _ => indexedProbability index)) (moved C) i a)/copies) := by
  dsimp only
  rw [← named_energy B enum]
  apply congrArg binEnergy
  funext a
  rw [B.joint_deck_count input active kind lift enum index choice deck a.1 a.2,
    B.deck_binMean input active kind lift enum index a.1 a.2,Nat.cast_sum]
  rfl

/-- A fixed circuit family reads the actual unshifted candidate histograms
and selects forward geometric samples. Its choices achieve (6.2) for the
joint physical bins, at the same level-independent gate constants as the
deck computation. -/
theorem compiledSample_frames :
    ∃ P Dg p : ℕ, 0 < P ∧ ∀ copies l w : ℕ, 0 < copies → 1 ≤ l → P < 2^w →
      ∃ f : VPVNP.VerifierNetwork.Frame (PackTables B.Bin q l m w copies) (PackTracePins B.Bin q l m w copies),
        f.size ≤ 1+copies*(Fintype.card (Cube D → Deck l)*Dg*(l+w+1)^p) ∧
        ∀ {Port : Type} {bits : Port → ℕ} {K : Type*} (input : Fin copies → Pack D Port bits K)
          (active : ∀ i, (input i).layout.Edge → Bool) (kind : Active input active → B.types)
          (lift : Active input active → Cube D → gamma 1) (z : PackTables B.Bin q l m w copies → Bool)
          (H : ℕ), tableCount z = B.deckCounts input active kind lift enum index →
          (∀ i j b g, B.deckCounts (d := l) input active kind lift enum index i j b g ≤ H) →
          packRunWidth (Fintype.card (Cube D → Deck l)) P copies H ≤ w →
          ∃ (choice : Fin copies → Fin m) (deck : Fin copies → Fin q → Deck l),
            let tags := B.tag (d := l) (n := n) input active kind lift
            let ω := fun i => deckSample enum index (choice i,deck i)
            (∀ i j, f.eval z (.inr (i,.inl j)) = true ↔ j = choice i) ∧
            (∀ i b, f.eval z (.inr (i,.inr b)) = keyWord q l (deck i) b) ∧
            (∀ b g, ParseBatchSort.value (fun s => f.eval z (.inl (.inl (b,g,s)))) =
              SeedIntervals.count (parallelPacks input).layout (jointBin input tags ω) (g ∘ enum.symm,b)) ∧
            ∀ R : ℝ, 0 ≤ R →
              (∀ i j, (Fintype.card (Cube D → Deck l) : ℝ) * binEnergy (fun a =>
                (SeedIntervals.count (input i).layout (tags i ((index j).1,(index j).2,1)) a : ℝ)) ≤ R^2) →
              Real.sqrt (Fintype.card (Cube D → Deck l)) * Real.sqrt (binEnergy fun a =>
                SeedIntervals.count (parallelPacks input).layout (jointBin input tags ω) a / copies -
                binMean input tags (sampleProb l n) a) ≤ R / Real.sqrt copies := by
  let prob := indexedProbability index
  have hp (j) : 0 ≤ prob j := (PackedDeckMean.motionProbability_pos _ _ (index j)).le
  have hs : ∑ j, prob j = 1 := by
    obtain ⟨den,weights,hd,hs,_,he,_⟩ := PackedDeckMean.quaternion_candidate_numerators index
    have each (j : Fin m) : prob j = (weights j : ℚ)/den := he j
    simp_rw [each]
    rw [← Finset.sum_div,← Nat.cast_sum,hs,div_self (Nat.cast_ne_zero.mpr hd.ne')]
  obtain ⟨P,Dg,p,hP,make⟩ := packConcentration_frames B.Bin q m prob hp hs
  refine ⟨P,Dg,p,hP,?_⟩
  intro copies l w hk hl hw
  obtain ⟨f,hf,hout⟩ := make copies l w hk hl hw
  have hcard := card_names enum l
  refine ⟨f,by rwa [← hcard],?_⟩
  intro Port bits K input active kind lift z H hz hcounts hwidth
  obtain ⟨choice,deck,flags,keys,counts,_,bound⟩ := hout z H (by rwa [hz]) (by rwa [hcard])
  refine ⟨choice,deck,flags,keys,?_,?_⟩
  · intro b g
    rw [B.joint_deck_count input active kind lift enum index choice deck]
    simpa [hz] using counts b g
  · intro R hr hR
    have cap (i : Fin copies) (j : Fin m) : (Fintype.card (Fin q → Deck l) : ℝ) *
        binEnergy (fun a : (Fin q → Deck l) × B.Bin => (tableCount z i j a.2 a.1 : ℝ)) ≤ R^2 := by
      rw [hz,hcard]
      have hh := hR i j
      rw [← named_energy B enum] at hh
      exact hh
    have hbound := bound R hr cap
    rw [hz,hcard] at hbound
    rw [B.sampled_deviation_eq enum index input active kind lift choice deck]
    exact hbound

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenDenseMeasurements

/-!
# The measured shortening rows for the publicly sorted input

Reordering the disjoint input preserves its full bin count vector and
charged length. The record and motion estimates therefore use the same
input mean, while the output length and midpoint population are evaluated
on the actual stable-order partition and its newly fitted hooks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Packing Shortening CombiningStep Epoch SeedIntervals Finset
open scoped Classical

variable {D m k d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}

/-- Input measurements on the physical union sorted by public cable rows. -/
structure Measurements (s : Stage m B d' child) (hk : 0 < k) (h ν u v : ℝ) where
  /-- The same expected bin population as before reindexing. -/
  mean : ((I → Deck (d'+1)) × B) → ℝ
  /-- Source midpoint attached to each sorted cable. -/
  oldMid : s.input.layout.Edge → SurfaceHost I (d'+1)
  /-- Address attached to each sorted cable. -/
  addr : s.input.layout.Edge → ((I → Deck (d'+1)) × B)
  /-- Total length of the measured, moved, reordered input. -/
  keeps : s.placed.input s.input s.label s.perm = ∑ i, (child i).length
  /-- Actual endpoint hooks in the stable-order allocation fit their own charts. -/
  fits : s.placed.fits s.input s.label s.perm s.orient h ν
  /-- Each sorted address and midpoint describe the actual moved input cable. -/
  midpoint : ∀ c a, s.label c = some a → addr c = a ∧ a.1 = productTileName d' (oldMid c) ∧
    dist (oldMid c) (s.placed.old (s.input.layout.src c)) ≤
      dist (s.placed.old (s.input.layout.src c)) (s.placed.old (s.input.layout.dst c))/2
  /-- Every seed retains its own midpoint tile under the direction permutations. -/
  center : ∀ a, (s.perm 0 a).1 = productTileName d' (s.placed.project a (s.placed.chart a).center)
  /-- Coverage by the actual sampled mean before matching. -/
  half : (s.placed.input s.input s.label s.perm / k) / 2 ≤
    matchedLength s.perm (fun a => 2*(s.placed.chart a).radius) mean
  /-- Tile-normalized Euclidean norm of that mean. -/
  norm : Real.sqrt (Fintype.card (I → Deck (d'+1))) * Real.sqrt (binEnergy mean) ≤
    u * (s.placed.input s.input s.label s.perm / k)
  /-- Equation (6.2) for the very same samples on the sorted bin counts. -/
  deviation : Real.sqrt (Fintype.card (I → Deck (d'+1))) *
    Real.sqrt (binEnergy fun a => count s.input.layout s.label a / k - mean a) ≤
      v * PlacedStep.childMaximum child hk / Real.sqrt k

variable (s : Stage m B d' child) (r : PlacedStep m B d' child)

omit [Field K] in
set_option maxHeartbeats 1200000 in
/-- Transport only the input measurements. The fit for the actual dense
allocation is supplied by its independently rebuilt canonical placement. -/
theorem measurements_dense {hk : 0 < k} {h ν u v : ℝ}
    (M : PlacedStep.Measurements r hk h ν u v) (hbin : s.bin = r.bin) (hperm : s.perm = r.perm)
    (hold : s.placed.old = r.placed.old) (hchart : s.placed.chart = r.placed.chart)
    (hproject : s.placed.project = r.placed.project) (fit : s.placed.fits s.input s.label s.perm s.orient h ν) :
    Nonempty (Measurements s hk h ν u v) := by
  let ep := Names.denseSlot (raw child).layout s.slot
  let moved : PlacedPack D (Fin k × P) (fun z => bits z.2) K I d' :=
    ⟨raw child,r.placed.old,fun c => (r.bin c).isSome,M.oldMid⟩
  have len : s.placed.input s.input s.label s.perm = r.placed.input (raw child) r.bin r.perm := by
    unfold Placement.input
    rw [hold]
    change chargedLength (DirectoryCircuit.densePack (raw child) s.slot).layout r.placed.old
      (fun c => (s.bin (ep.symm c)).isSome) = _
    rw [hbin]
    exact moved.dense_length s.slot
  have src (x : (raw child).layout.Edge) : s.input.layout.src (ep x) = (raw child).layout.src x :=
    Names.src_slot _ _ _ x
  have dst (x : (raw child).layout.Edge) : s.input.layout.dst (ep x) = (raw child).layout.dst x :=
    Names.dst_slot _ _ _ x
  refine ⟨{
    mean := M.mean
    oldMid := M.oldMid ∘ ep.symm
    addr := M.addr ∘ ep.symm
    keeps := len.trans (r.input_length M.keeps)
    fits := fit
    midpoint := ?_
    center := ?_
    half := ?_
    norm := ?_
    deviation := ?_ }⟩
  · intro c a hc
    obtain ⟨x,rfl⟩ := ep.surjective c
    have htag : r.bin x = some a := by
      change s.bin (ep.symm (ep x)) = some a at hc
      simpa only [Equiv.symm_apply_apply,hbin] using hc
    change M.addr (ep.symm (ep x)) = a ∧ a.1 = productTileName d' (M.oldMid (ep.symm (ep x))) ∧
      dist (M.oldMid (ep.symm (ep x))) (s.placed.old (s.input.layout.src (ep x))) ≤
        dist (s.placed.old (s.input.layout.src (ep x))) (s.placed.old (s.input.layout.dst (ep x)))/2
    rw [ep.symm_apply_apply,src,dst,hold]
    exact M.midpoint x a htag
  · simpa only [hperm,hproject,hchart] using M.center
  · simpa only [len,hperm,hchart] using M.half
  · simpa only [len] using M.norm
  · change Real.sqrt _ * Real.sqrt (binEnergy fun a =>
      count (Names.denseLayout (raw child).layout s.slot) (CutCircuit.denseBin _ s.slot s.bin) a / k - M.mean a) ≤ _
    simp only [CutCircuit.dense_count,hbin]
    exact M.deviation

/-- Both physical rows, with a single coefficient per prepared bin and motion
catalog, valid for every chosen stable row order and attained histogram. -/
theorem measured_rows (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ (B : Type) [Fintype B] (u v : ℝ), 0 ≤ u → 0 ≤ v →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k d d' : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K I d) (s : Stage m B d' child), Measurements s hk h ν u v →
      ∀ V : ℝ, (Fintype.card (I → Deck (d'+1)) : ℝ) ≤ V → ∀ q : s.Index e,
      let W := (∑ i, (child i).length) / k
      let X := PlacedStep.childMaximum child hk
      (s.result e q).length / k ≤ max 0 (1-(ν/2)/2)*W + C*(Real.sqrt k)⁻¹*X + C*V ∧
      (s.result e q).concentration / k ≤ C*(W+(Real.sqrt k)⁻¹*X) := by
  obtain ⟨ν,hν,h,hh,uniform⟩ := physical_rows (I := I) e hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro B _ u v hu hv
  obtain ⟨C,hC,bound⟩ := uniform (B := B) u v hu hv
  refine ⟨C,hC,?_⟩
  intro k d d' hk P bits child s M V hv q W X
  let z : Fin k := ⟨0,hk⟩
  have hX : 0 ≤ PlacedStep.childMaximum child hk := by
    unfold PlacedStep.childMaximum
    exact (PlacedPack.nonneg (child z)).2.trans
      (Finset.le_sup' (s := (Finset.univ : Finset (Fin k))) (fun i => (child i).concentration) (mem_univ z))
  have h := bound d' k hk s.input s.label s.perm s.orient s.placed M.fits M.oldMid M.addr M.midpoint M.center
    M.mean _ V hX hv M.half M.norm M.deviation q
  rw [M.keeps] at h
  exact h

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenDenseCatalog

/-!
# Successor catalog for interval allocation in the public dense order

The merged cables are reindexed by their stable public slots before intervals
are allocated. The actual profile inserted on these selected endpoints has
the finite canonical site catalog and preserves the same short-radius cap.
The proof tracks retained sites through their original whole-pack motion
and installed sites through the local projection of their own seed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Framed Packing PackMotions CombiningStep
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D m d k n : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (s : Stage m B.Bin d child)
    (ω : Fin k → Hecke.PackSample (lattice 1) elliptic (Cube D) (d+1) n)

private theorem projection_levelCast {I : Type} {a l : ℕ} (hl : a = l) (x : HyperbolicHost I) :
    levelCast hl (productProjection a x) = productProjection l x := by cases hl; rfl

/-- The dense directory preserves the actual positions of old sites. Thus each
retained site uses its original word number, even when its incident cables
have different sorted ordinals in the merged pack. -/
noncomputable def densePublicPlacement (sitesMem : ∀ i v, Catalog.relative (d+2*n) ((child i).site v) ∈ S)
    (hold : s.placed.old = movedOld (fun i => (child i).pack) ω (childSites child))
    (hchart : s.placed.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart)
    (hproject : s.placed.project = fun a => tileProject a.1) :
    Catalog.PublicPlacement (publicPattern (fun t : B.types => t.val.radius) B.chart n) S
      s.input s.label s.perm d s.placed := by
  let r := fun t : B.types => t.val.radius
  choose lifts hlifts hmem using fun i => exists_catalog_site_lifts (d+2*n) S ((child i).site) (sitesMem i)
  have hl (i) (v : (child i).pack.layout.Site) : productProjection ((d+1)+2*n) (lifts i v) = childSites child i v := by
    change _ = levelCast (Nat.add_right_comm d (2*n) 1) ((child i).site v)
    rw [←hlifts i v,projection_levelCast]
  exact {
    copyMotion := fun v => publicMoveCode r B.chart n ((ω v.1).1,(ω v.1).2.1)
    oldLift := fun v => lifts v.1 v.2
    oldDeck := fun v => deckRep (ω v.1).2.2
    oldType := fun v => hmem v.1 v.2
    moved := fun v => by
      rw [hold]
      change sampleMove (ω v.1) (childSites child v.1 v.2) = _
      rw [←hl,publicMoveCode_perm,publicMoveCode_matrix]
      exact sampleMove_projection (ω v.1) (lifts v.1 v.2)
    code := seedCode r B.chart n
    chartEq := fun a => hchart ▸ (publicPattern_chart r B.chart a).symm
    deck := fun a => deckRep a.1
    projects := fun a z => by rw [hproject]; rfl }

/-- Each output profile in the publicly ordered interval allocation has all
its relative sites in the same finite successor catalog and all its charged
cables within the common cap. The tracked output center is its true quotient
midpoint on this very sewn network. -/
theorem dense_result_catalog (e : PaidIdentity K D m)
    (sitesMem : ∀ i v, Catalog.relative (d+2*n) ((child i).site v) ∈ S)
    (hold : s.placed.old = movedOld (fun i => (child i).pack) ω (childSites child))
    (hchart : s.placed.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart)
    (hproject : s.placed.project = fun a => tileProject a.1) {ν : ℝ} (hν : ν ≤ 4)
    (fits : s.placed.fits s.input s.label s.perm s.orient h ν) (q : s.Index e) :
    Catalog.PlacedAt (B.successorSites n e) h (s.result e q) := by
  let r := fun t : B.types => t.val.radius
  let pat := publicPattern r B.chart n
  let pub := B.densePublicPlacement child s ω sitesMem hold hchart hproject
  have sites := Catalog.actual_sites e s.input s.label s.perm s.orient d pat S s.placed q
    pub.copyMotion pub.oldLift pub.oldDeck pub.oldType pub.moved pub.code pub.chartEq pub.deck pub.projects
  have short (c : s.input.layout.Edge) (hc : (s.label c).isSome = true) :
      dist (s.placed.old (s.input.layout.src c)) (s.placed.old (s.input.layout.dst c)) ≤ 2*h := by
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hc
    rw [s.placed.bin_length c a ha]
    exact mul_le_mul_of_nonneg_left (fits.1 a).2 (by norm_num)
  have bound := preserved_wire_cap e s.input s.label s.perm s.orient s.placed hν fits short q
  refine ⟨sites,bound,?_⟩
  intro c _
  let out := s.result e q
  exact (surfaceMidpoint_dist (out.site (out.pack.layout.src c)) (out.site (out.pack.layout.dst c))).1.le

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketPhysical

/-! # The private tape clock with the original cell packet and boundary bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactPacket

open Filter TeamScales CellSparse CellMacro CellMacro.Generator RationalHitting.StackLanguage

/-- Translation and boundary injection add an exact term to the private validation work. -/
theorem packet_work (d : Directory) (p t : ℕ) (ext : List Bool) :
    let s := d.program p
    let metadata := Packet.bits d p
    let ops := (CompactMachine.withExternal ext s).expand []
    generationCost 8 metadata ext s t + (2*(stream ops).length+1) + budget ops =
      generatedWork s + (t+14*metadata.length+12*ext.length+22) := by
  dsimp only
  obtain ⟨hs,hb⟩ := CompactMachine.byteCosts_withExternal ext (d.program p) []
  rw [hs,hb]
  unfold generationCost generatedWork work
  omega

private theorem packet_envelope {X L M E m : ℕ} (hX : X = M+E+1) (hL : 1 ≤ L)
    (hm : m ≤ E) : m ≤ X^96*L ∧ (M+1)^2+E+1 ≤ 3*X^96 := by
  have hx : 1 ≤ X := by omega
  have hx1 : X ≤ X^96 := by simpa only [pow_one] using Nat.pow_le_pow_right hx (show 1 ≤ 96 by decide)
  have hx2 := Nat.pow_le_pow_right hx (show 2 ≤ 96 by decide)
  have hm2 := (Nat.pow_le_pow_left (show M+1 ≤ X by omega) 2).trans hx2
  have hmul := Nat.le_mul_of_pos_right (X^96) hL
  omega

private theorem packet_reorder (a b c : ℕ) : a*(3*b*c) = 3*a*(b*c) := by ring

/-- Both private-machine resource limits for an original sparse packet. The count and
width assumptions describe its transported data, and the translation parameter is the
actual time of the typed packet reader. -/
theorem eventually_typed_clock (A B j : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w p t : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
      ∀ (D : Directory) (ext : List Bool), ext.length ≤ E →
      D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
      Packet.storedMass D ≤ A*(M+1)^2 → Packet.RawFields D p (B*(n+2)^j) →
      t ≤ B*(M+E+1)^96*(n.size+1)^j →
      (CompactFrame.pack w (Packet.input D p ext)).length ≤ width n (1/2) ∧
      let s := D.program p
      let ops := (CompactMachine.withExternal ext s).expand []
      2*(3*((CompactFrame.pack w (Packet.input D p ext)).length*w)+
        generationCost 8 (Packet.bits D p) ext s t + (2*(stream ops).length+1) + budget ops) ≤ n^25 := by
  let P := 4*(8*A+4)*((B+3).size+j+1)
  let C := B+42*(P+2)+34
  obtain ⟨ω,hω,room⟩ := eventually_compiled_load A C (max j 1)
  refine ⟨ω,hω,?_⟩
  filter_upwards [room] with n hn
  intro r M E w p t hr hrω hM hE hw hwn D ext hExt st hf hc hg hstore hraw ht
  let X := M+E+1
  let Y := (M+1)^2+E+1
  let L := (n.size+1)^(max j 1)
  have hL : 1 ≤ L := Nat.one_le_pow _ _ (by omega)
  have hL₁ : n.size+1 ≤ L := by
    simpa only [pow_one] using Nat.pow_le_pow_right
      (show 1 ≤ n.size+1 by omega) (le_max_right j 1)
  have hLj : (n.size+1)^j ≤ L := Nat.pow_le_pow_right (by omega) (le_max_left ..)
  have hlen := Packet.input_length_le D p ext st hstore hraw le_rfl
  change (Packet.input D p ext).length ≤ P*(M+1)^2*(n.size+1)+1+ext.length at hlen
  have hY : (M+1)^2 ≤ Y := by dsimp [Y]; omega
  have hYext : 1+ext.length ≤ Y := by dsimp [Y]; omega
  have hYL := Nat.le_mul_of_pos_right Y hL
  have hp1 : P*(M+1)^2*(n.size+1) ≤ P*(Y*L) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hY) hL₁
  have hbytes : (Packet.input D p ext).length ≤ (P+2)*(Y*L) := by rw [Nat.add_mul]; omega
  have hmeta : (Packet.bits D p).length ≤ (Packet.input D p ext).length := by
    simp [Packet.input,codeWord_length]; omega
  obtain ⟨hext,hY96⟩ := packet_envelope (X := X) rfl hL hExt
  let T := X^96*L
  have hdata : (Packet.bits D p).length ≤ 3*(P+2)*T := by
    apply hmeta.trans (hbytes.trans ?_)
    calc (P+2)*(Y*L) ≤ (P+2)*((3*X^96)*L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L hY96)
         _ = _ := packet_reorder (P+2) (X^96) L
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le (Nat.one_le_pow _ X (by dsimp [X]; omega)) hL
  have htime : t ≤ B*T := by rw [show B*T = B*X^96*L from (Nat.mul_assoc ..).symm]; exact ht.trans (Nat.mul_le_mul_left _ hLj)
  have hextra : t+14*(Packet.bits D p).length+12*ext.length+22 ≤ C*X^96*L := by
    rw [show C*X^96*L = C*T from Nat.mul_assoc ..]
    dsimp only [C]; simp only [Nat.add_mul,Nat.mul_assoc] at hdata ⊢
    change ext.length ≤ T at hext
    omega
  have hpre := hbytes.trans (Nat.mul_le_mul_right (Y*L) (show P+2 ≤ C by dsimp [C]; omega))
  rw [← Nat.mul_assoc] at hpre
  obtain ⟨hq,hclock⟩ := hn r M E w p hr hrω hM hE hw hwn D st hf hc hg _ _ hpre hextra
  refine ⟨hq,?_⟩
  dsimp only
  have h := packet_work D p t ext
  dsimp only at h
  omega

end RoutingISA.CompactPacket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankMergeCharges

/-! # Static and expanded charges for the merged crossing-bank directory

The new site fragments share the cell's final table order. Their public guard
counts depend only on the fixed profile and gadget shapes. A paid site has
one resolved box block whose factor is visited once for every paid copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open CellSparse BankPacket Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0171 (ordered zero ties)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0171 (tie)

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Exact static guard charge of a site's frozen record tape. -/
noncomputable def guardNodes (first : Fin D × Bool) (v : TemplateSite e) : ℕ :=
  Directory.recordNodes ((format e first v).2.map (RecordCode.read (fun _ => 0)))

/-- All operands that vary with the history or the relocation leave the public
guard size fixed, including the profile's selector width. -/
theorem emitted_recordNodes (first : Fin D × Bool) (v : TemplateSite e) (x : (format e first v).1 → ℕ) :
    Directory.recordNodes ((format e first v).2.map (RecordCode.read x)) = guardNodes e first v := by
  rcases v with _ | _ | ⟨i,v⟩ <;>
    simp [guardNodes,Directory.recordNodes,format,origin,terminal,Paid.rows,ordered,zero,ties,tie,
      Record.guardMassBound,RecordCode.read,Word.WidthExpr.eval,List.map_ofFn,Function.comp_def]

/-- Exact charge for the one-copy table entry stored at each seed site. -/
theorem emitted_tableNodes (position : e.Entry → ℕ) (v : TemplateSite e) :
    Directory.tableNodes (metadata e position v) = stored e v := by
  rcases v with _ | _ | ⟨i,v⟩ <;> simp [Directory.tableNodes,metadata,stored,paid_staticMass]

/-- One-copy factor sweep size at the paid sites; origin and terminal profiles
have no private factor sweeps. -/
noncomputable def sweepNodes : TemplateSite e → ℕ
  | .inl _ | .inr (.inl _) => 0
  | .inr (.inr ⟨i,v⟩) =>
    5 + 10000*((PaidBox.arity e i v+1)*(2^(PaidBox.arity e i v)+1))

private def resolve (boxes : List (List Factor)) : Record → Option BoxBlock
  | .box id base copies stride => some ⟨base,copies,stride,boxes.getD id []⟩
  | _ => none

private theorem skip_ofFn {n : ℕ} {α β : Type*} (f : α → Option β) (g : Fin n → α)
    (h : ∀ i, f (g i) = none) : (List.ofFn g).filterMap f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b hb
  obtain ⟨a,ha,he⟩ := List.mem_filterMap.mp hb
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  rw [h i] at he
  cases he

private theorem origin_blocks {A : ℕ} (x : SiteInput D A → ℕ) (first : Fin D × Bool)
    (boxes : List (List Factor)) :
    Directory.resolvedRows boxes ((origin m first).map (RecordCode.read x)) = [] := by
  change (_ : List Record).filterMap (resolve boxes) = _
  simp [origin,ordered,zero,ties,List.map_ofFn,Function.comp_def,RecordCode.read,resolve]
  rintro r (⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩) <;> rfl

private theorem terminal_blocks {A : ℕ} (x : SiteInput D A → ℕ) (boxes : List (List Factor)) :
    Directory.resolvedRows boxes ((terminal m).map (RecordCode.read x)) = [] := by
  change (_ : List Record).filterMap (resolve boxes) = _
  simp [terminal,ordered,zero,ties,List.map_ofFn,Function.comp_def,RecordCode.read,resolve]
  rintro r (⟨_,rfl⟩ | rfl | ⟨_,rfl⟩) <;> rfl

/-- Resolution of the sole public paid-box reference in the full cell's
directory; the bundle ties and lane equalities introduce no other block. -/
theorem paid_blocks {n : ℕ} (w : Fin n → ℕ) (x : Paid.Input n (∑ r,w r) → ℕ)
    (boxes : List (List Factor)) :
    Directory.resolvedRows boxes ((Paid.rows w).map (RecordCode.read x)) =
      [⟨x (.inl ()) + x (.inr (.inr (.inl (some none)))), x (.inr (.inr (.inl none))),
        ∑ r,w r, boxes.getD (x (.inr (.inl ()))) []⟩] := by
  change (_ : List Record).filterMap (resolve boxes) = _
  simp [Paid.read_rows,PaidBox.decode,Paid.withBoxID,Record.shift,resolve,List.map_ofFn,Function.comp_def]
  rw [skip_ofFn _ _ (fun _ => rfl),skip_ofFn _ _ (fun _ => rfl)]
  rfl

/-- The runtime operands name the site's own one-copy table in the merged list.
At paid sites they also carry the multiplicity of the selected histogram. -/
def ResolvedOperands (position : e.Entry → ℕ) (first : Fin D × Bool) (boxes : List (List Factor))
    (h : Fin e.count → ℕ) : (v : TemplateSite e) → ((format e first v).1 → ℕ) → Prop
  | .inl _, _ | .inr (.inl _), _ => True
  | .inr (.inr ⟨i,v⟩), x =>
    boxes.getD (x (.inr (.inl ()))) [] = [PaidBox.tableFactor e position i v] ∧
      x (.inr (.inr (.inl none))) = h i

/-- Static resolved sweep cost and expanded traversal count of the actual site
rows, as used in the merged cell compiler. -/
theorem emitted_blocks (position : e.Entry → ℕ) (first : Fin D × Bool) (boxes : List (List Factor))
    (j : ℕ) (h : Fin e.count → ℕ) (v : TemplateSite e) (x : (format e first v).1 → ℕ)
    (hx : ResolvedOperands e position first boxes h v x) :
    let bs := Directory.resolvedRows boxes ((format e first v).2.map (RecordCode.read x))
    Directory.blockNodes bs = sweepNodes e v ∧
      (bs.map fun b => b.copies*b.factors.length).sum = bankUses e j h v := by
  rcases v with _ | _ | ⟨i,v⟩
  · dsimp only [format]
    rw [origin_blocks (m := m) (A := e.count) x first boxes]
    exact ⟨rfl,rfl⟩
  · dsimp only [format]
    rw [terminal_blocks (m := m) (D := D) (A := e.count) x boxes]
    exact ⟨rfl,rfl⟩
  · obtain ⟨hid,hcount⟩ := hx
    dsimp only [format]
    rw [paid_blocks (PaidBox.widths (e.net i) v) x boxes,hid,hcount]
    simp [Directory.blockNodes,sweepNodes,bankUses,paid_staticMass]

open CellSparse.Packet.Source ParseBatchSort BankBoxOrdinal

/-- The stable public box-number scan establishes the lookup and count conditions
for the installed paid packet in a cell containing both inherited and paid boxes. -/
theorem ordinal_resolvedOperands {Site : Type} {s k w : ℕ}
    (position : e.Entry → ℕ) (first : Fin D × Bool) (h : Fin e.count → ℕ)
    (i : Fin e.count) (v : (e.net i).Site) (r : Fin s)
    (x : BankBoxOrdinal.Input s k w → Bool) (owner : Fin s → ℕ)
    (boxes : Fin s → List (Box Site)) (fs : Site → List Factor)
    (ho : ∀ a, ownerWord x a = owner a) (hc : ∀ a, countWord x a = (boxes a).length)
    (room : ∀ c, (table owner boxes c).length < 2^w)
    (atSite : boxes r = [.inl [PaidBox.tableFactor e position i v]]) (off : ℕ)
    (physical : Fin (Fintype.card (PaidBox.Bundle (e.net i) v)) → ℕ) :
    let id := value (fun b => (frame s k w).eval x (r,b))
    let merged := resolved owner boxes fs (owner r)
    ResolvedOperands e position first merged h (.inr (.inr ⟨i,v⟩))
      (PaidBinding.fields (PaidBox.widths (e.net i) v) (h i) off id physical) := by
  dsimp only [ResolvedOperands]
  refine ⟨?_,rfl⟩
  let j : Fin (boxes r).length := ⟨0,by simp [atSite]⟩
  have hj : (boxes r).get j = .inl [PaidBox.tableFactor e position i v] := by
    change (boxes r)[0]'j.isLt = _
    simp only [atSite,List.getElem_cons_zero]
  have he := resolved_getD x owner boxes ho hc room fs r j
  simpa only [j,Nat.add_zero,hj,factors,Sum.elim_inl,id_eq,PaidBinding.fields,
    Sum.elim_inr] using he

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev L := (output e p bin perm positive first q).layout

/-- Static sums of the actual resolved rows and stored tables on a tested set
of physical sites. The constants depend only on the paid identity's template. -/
theorem merged_static_tile_le (position : e.Entry → ℕ)
    (x : ∀ (_ : A) (v : TemplateSite e), (format e first v).1 → ℕ)
    (tables : A → TemplateSite e → List (List Factor))
    (hx : ∀ a v, ResolvedOperands e position first (tables a v) (q a).val v (x a v))
    (prior payload : (L e p bin perm positive first q).Site → ℕ)
    (test : (L e p bin perm positive first q).Site → Prop) :
    let rows := fun (z : Σ _ : A, TemplateSite e) =>
      (format e first z.2).2.map (RecordCode.read (x z.1 z.2))
    let mass := localRecords (L e p bin perm positive first q) false prior payload test
    let tested := fun (cost : (Σ _ : A, TemplateSite e) → ℕ) =>
      testedWidth (Sum.elim (fun _ : p.layout.Site => 0) cost) test
    tested (fun z => Directory.recordNodes (rows z)) ≤ (∑ v, guardNodes e first v) * mass ∧
      tested (fun z => Directory.blockNodes (Directory.resolvedRows (tables z.1 z.2) (rows z))) ≤
        (∑ v, sweepNodes e v) * mass ∧
      tested (fun z => Directory.tableNodes (metadata e position z.2)) ≤ (∑ v, stored e v) * mass := by
  intro rows mass tested
  have hg (z : Σ _ : A, TemplateSite e) : Directory.recordNodes (rows z) = guardNodes e first z.2 :=
    emitted_recordNodes e first _ _
  have hs (z : Σ _ : A, TemplateSite e) :
      Directory.blockNodes (Directory.resolvedRows (tables z.1 z.2) (rows z)) = sweepNodes e z.2 :=
    (emitted_blocks e position first _ 0 (q z.1).val _ _ (hx z.1 z.2)).1
  have ht (z : Σ _ : A, TemplateSite e) : Directory.tableNodes (metadata e position z.2) = stored e z.2 :=
    emitted_tableNodes e position _
  rw [funext hg, funext hs, funext ht]
  exact ⟨static_tile_le e p bin perm positive first q _ false prior payload test,
    static_tile_le e p bin perm positive first q _ false prior payload test,
    static_tile_le e p bin perm positive first q _ false prior payload test⟩

/-- The expanded paid visits are counted once per actual copy at its own
site, and fit directly in the local payload charge of the physical output. -/
theorem merged_visits_tile_le (position : e.Entry → ℕ)
    (x : ∀ (_ : A) (v : TemplateSite e), (format e first v).1 → ℕ)
    (tables : A → TemplateSite e → List (List Factor))
    (hx : ∀ a v, ResolvedOperands e position first (tables a v) (q a).val v (x a v))
    (prior payload : p.layout.Site → ℕ) (test : (L e p bin perm positive first q).Site → Prop) :
    let j := SeedIntervals.blocks p.layout bin perm m
    let visits := fun (z : Σ _ : A, TemplateSite e) =>
      ((Directory.resolvedRows (tables z.1 z.2)
        ((format e first z.2).2.map (RecordCode.read (x z.1 z.2)))).map fun b => b.copies*b.factors.length).sum
    let uses := fun (z : Σ _ : A, TemplateSite e) => bankUses e (j z.1) (q z.1).val z.2
    testedWidth (Sum.elim (fun _ : p.layout.Site => 0) visits) test ≤
      localRecords (L e p bin perm positive first q) true (Sum.elim prior (fun _ => 0)) (Sum.elim payload uses) test := by
  intro j visits uses
  have hu : visits = uses := funext fun z => (emitted_blocks e position first _ (j z.1) _ _ _ (hx z.1 z.2)).2
  rw [hu]
  have h : testedWidth (Sum.elim (fun _ : p.layout.Site => 0) uses) test ≤
      testedWidth (fun v => boxCost true (Sum.elim prior (fun _ => 0) v) (Sum.elim payload uses v)) test := by
    apply Finset.sum_le_sum
    intro v _
    by_cases ht : test v
    · simp only [ht,ite_true]
      rcases v with old | seed <;> simp [boxCost,recordCost]
    · simp only [ht,ite_false,le_refl]
  exact h.trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellDirectoryRetained

/-! # Retaining a site's private records through box-table relocation

New hook records follow the retained records at an old site. Rebasing an old box
ordinal preserves the lookup of its one-copy factors in the new cell. The proof
keeps the sparse syntax and the expanded multiplicities as separate counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Directory

theorem recordNodes_append (a b : List Record) :
    recordNodes (a++b) = recordNodes a+recordNodes b := by simp [recordNodes]; omega

theorem tableNodes_append (a b : List (List Factor)) :
    tableNodes (a++b) = tableNodes a+tableNodes b := by simp [tableNodes]; omega

theorem blockNodes_append (a b : List BoxBlock) :
    blockNodes (a++b) = blockNodes a+blockNodes b := by simp [blockNodes]

theorem resolvedRows_append (table : List (List Factor)) (a b : List Record) :
    resolvedRows table (a++b) = resolvedRows table a++resolvedRows table b := List.filterMap_append

private theorem recordNodes_rebase (rs : List Record) (base : ℕ) :
    recordNodes (rs.map (Record.rebaseBox base)) = recordNodes rs := by
  simp only [recordNodes,List.length_map,List.map_map,Function.comp_def,Record.rebaseBox_guardMassBound]

/-- Complete accounting of the old site's retained rows followed by its new public rows.
The first factor-lookup hypothesis is a valid local box reference. The second is the
actual ordinal guarantee of the stable owner sort. -/
theorem retained_charges (old : Directory) (table : List (List Factor)) (offset : ℕ)
    (extra : List Record) (h : ∀ r ∈ old.records, r.BoxRefFits old.boxes.length)
    (get : ∀ i < old.boxes.length, table.getD (offset+i) [] = old.boxes.getD i []) :
    let rs := old.records.map (Record.rebaseBox offset) ++ extra
    let fresh := resolvedRows table extra
    recordNodes rs = recordNodes old.records + recordNodes extra ∧
      blockNodes (resolvedRows table rs) = blockNodes old.blocks + blockNodes fresh ∧
      ((resolvedRows table rs).map fun b => b.copies*b.factors.length).sum =
        old.visitCount + (fresh.map fun b => b.copies*b.factors.length).sum := by
  dsimp only
  have eqn : resolvedRows table (old.records.map (Record.rebaseBox offset)) = old.blocks :=
    old.blocks_rebaseBoxes_of_getD table offset h get
  rw [recordNodes_append,recordNodes_rebase,resolvedRows_append,eqn,blockNodes_append,List.map_append,List.sum_append]
  exact ⟨rfl,rfl,rfl⟩

/-- A stable sort by physical owner supplies the exact prefix base and factor lookup
needed by each retained old site. -/
theorem retained_sorted {s : ℕ} (owner : Fin s → ℕ) (old : Fin s → Directory)
    (v : Fin s) (extra : List Record) (valid : ∀ r ∈ (old v).records, r.BoxRefFits (old v).boxes.length) :
    let boxes := fun i => (old i).boxes
    let table := Packing.BankBoxOrdinal.table owner boxes (owner v)
    let offset := Packing.BankBoxOrdinal.base owner (fun i => (boxes i).length) v
    let rs := (old v).records.map (Record.rebaseBox offset) ++ extra
    let fresh := resolvedRows table extra
    recordNodes rs = recordNodes (old v).records + recordNodes extra ∧
      blockNodes (resolvedRows table rs) = blockNodes (old v).blocks + blockNodes fresh ∧
      ((resolvedRows table rs).map fun b => b.copies*b.factors.length).sum =
        (old v).visitCount + (fresh.map fun b => b.copies*b.factors.length).sum := by
  intro boxes table offset
  apply retained_charges _ _ _ _ valid
  intro i hi
  have h := Packing.BankBoxOrdinal.table_get owner boxes v ⟨i,hi⟩
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem _ _ hi]
  rw [show table[offset+i]? = some ((old v).boxes[i]) from h]
  rfl

/-- A pure wire hook adds no factor visits, regardless of its copy and lane counts.
Its descriptor still contributes to public syntax in every occupied site. -/
theorem resolvedRows_wires (table : List (List Factor)) (rows : List Record)
    (hw : ∀ r ∈ rows, ∀ id base copies stride, r ≠ .box id base copies stride) :
    resolvedRows table rows = [] := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have hh := ih fun s hs => hw _ (.tail _ hs)
    cases r with
    | box id base c stride => exact (hw _ List.mem_cons_self _ _ _ _ rfl).elim
    | zero | equal | profile => exact hh

end CellSparse.Directory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankSiteFactorCheck

/-! # Exact field factors checked by the emitted profile-site records

On the arbitrary three-block assignment in each owning cell, the actual
origin and terminal tapes accept exactly when their sewn field factor is one
and the allocated site words are the unique padded physical staging words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankSite

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell BankPacket BankCircuit BankJoint CellSparse
open scoped Classical

private theorem finite_stages {D ns : ℕ} {C R P : Type} [Fintype R] [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → C) (aux : N.Site → ℕ) (W : CellBanks N cell aux)
    (siteID : N.Site ↪ Fin ns) (v : N.Site) (L : BankLayout R) (data : L.Data)
    (hcap : aux v = Fintype.card R * L.stride) :
    let c := cell v
    Stages L (fun t => W.read v (CellAddresses.siteBase N cell c siteID aux ⟨v,rfl⟩+t)) data ↔
      ∀ i : Fin (aux v), CellAddresses.siteWords N cell c siteID aux (W.staged c) ⟨v,rfl⟩ i =
        paddedBank L data i.val := by
  intro c
  have read (i : Fin (aux v)) := CellAddresses.site_at N cell c aux siteID (W.guessed c) (W.staged c)
    (W.supplied c) ⟨v,rfl⟩ i
  constructor
  · intro h i
    exact (read i).symm.trans (h (Fin.cast hcap i))
  · intro h i
    exact (read (Fin.cast hcap.symm i)).trans (h (Fin.cast hcap.symm i))

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (a : S)
variable {C : Type} (cell : (G e p bin perm positive first q).Site → C)
variable (aux : (G e p bin perm positive first q).Site → ℕ)
variable {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (boxID : TemplateSite e → ℕ)
variable (W : CellBanks (G e p bin perm positive first q) cell aux) (boxes : List (List Factor))
variable (ext : Ports bits)

local notation3 "G₀" => G e p bin perm positive first q
local notation3 "j₀" => blocks p.layout bin perm m a
local notation3 "raw₀" => physicalRaw e p bin perm positive first q a cell aux siteID edgeID portID boxID
local notation3 "v₀" => seedSite e p bin perm positive first q a
local notation3 "pack₀" => output e p bin perm positive first q
local notation3 "y₀" => W.wires edgeID portID

/-- The exact sparse origin check, its unique finite staging vector, and the
actual field factor of the same sewn site. -/
theorem physical_origin_iff
    (hcap : aux (v₀ (.inl ())) = Fintype.card (Fin D × Bool) * (originLayout (Fin D × Bool) j₀ e.count).stride) :
    let v := v₀ (.inl ())
    let y := y₀ v
    let data := fun u i k => finTwoEquiv (selectors e p bin perm positive first q a y u i k)
    (∀ r ∈ emitted e first raw₀ (.inl ()),r.Valid boxes (W.read v)) ↔
      (∀ i : Fin (aux v), CellAddresses.siteWords G₀ cell (cell v) siteID aux (W.staged (cell v)) ⟨v,rfl⟩ i =
        paddedBank (originLayout (Fin D × Bool) j₀ e.count) data i.val) ∧ (G₀).read (pack₀).table y ext v = 1 := by
  intro v y data
  have ht := emitted_origin_accept e raw₀ first j₀ (q a).val (fun _ => rfl) boxes (W.read v)
  dsimp only at ht
  have hs := funext (origin_spoke e p bin perm positive first q a cell aux siteID edgeID portID boxID W)
  let L := originLayout (Fin D × Bool) j₀ e.count
  let actual : L.Data := fun u i k => W.read v ((physicalPort m (originWords e raw₀) (.inl u)).atBit i k)
  have hd : actual = data := by
    funext u i k
    exact (finTwoEquiv.apply_symm_apply _).symm.trans
      (congrArg finTwoEquiv (congrFun (congrFun (congrFun hs u) i) k))
  rw [ht,hs]
  apply and_congr
  · change Stages L _ actual ↔ _
    rw [hd]
    exact finite_stages G₀ cell aux W siteID v L data hcap
  · change _ ↔ (G₀).read (pack₀).table y ext (.inr ⟨a,.inl ()⟩) = 1
    rw [origin_factor e p bin perm positive first q a y ext]
    simp
    rfl

variable (binName : S → ℕ) (siteName : p.layout.Site → ℕ)

/-- The emitted terminal tape and its actual incident hook equalities evaluate
the sewn field factor on its canonical cable bits, with exactly one possible
auxiliary word at every bit of the site's slab. -/
theorem physical_terminal_iff (t : Fin D × Bool)
    (hcap : aux (v₀ (.inr (.inl t))) = Fintype.card (Unit ⊕ Unit ⊕ Fin e.count) *
      (terminalLayout j₀ m (q a).val).stride) :
    let v := v₀ (.inr (.inl t))
    let y := y₀ v
    let gathered := (bundle p.layout bin perm m positive a).gather (cuts e p bin perm positive first q a y) t
    let data := terminalData (q a).val (selectors e p bin perm positive first q a y t)
      (feederBlocks e p bin perm positive first q a y t) gathered
    ((∀ r ∈ emitted e first raw₀ (.inr (.inl t)),r.Valid boxes (W.read v)) ∧
      ∀ d z src, let r := endpointRecord p.layout bin perm m binName siteName positive a d z src
        (d,r.side) = t → (terminalHook e p bin perm positive first q a cell aux siteID edgeID portID binName d z src).Valid
          boxes (W.read v)) ↔
      (∀ i : Fin (aux v), CellAddresses.siteWords G₀ cell (cell v) siteID aux (W.staged (cell v)) ⟨v,rfl⟩ i =
        paddedBank (terminalLayout j₀ m (q a).val) data i.val) ∧ (G₀).read (pack₀).table y ext v = 1 := by
  intro v y gathered data
  have hhooks := terminal_hook_reads e p bin perm positive first q a cell aux siteID edgeID portID boxID W binName siteName t boxes
  dsimp only at hhooks
  rw [hhooks]
  let x := terminalWords e raw₀ t
  have hx : localHeader x = headerWord m (fun i => i.elim j₀ (q a).val) := rfl
  have ht := terminal_accept_iff m j₀ (q a).val x hx boxes (W.read v)
    (profileCounts_total e _ q a) gathered
  dsimp only at ht
  have hs := terminal_spoke e p bin perm positive first q a cell aux siteID edgeID portID boxID W t
  have hf := terminal_feeders e p bin perm positive first q a cell aux siteID edgeID portID boxID W t
  dsimp only at hs hf
  apply ht.trans
  dsimp only [x]
  rw [hs,hf]
  apply and_congr
  · exact finite_stages G₀ cell aux W siteID v _ data hcap
  · change _ ↔ (G₀).read (pack₀).table y ext (.inr ⟨a,.inr (.inl t)⟩) = 1
    rw [terminal_factor e p bin perm positive first q a y ext t]
    simp
    rfl

end Packing.BankSite

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicRelativeSerializer

/-!
# Wiring the physical site batch into the next endpoint table

The serializer sees the tile and successor catalog wires produced by the
placement circuit. Its other inputs are the interval directory and the public
histogram. All cable rows share this one site batch, including the repeated
requests for the reserved site of an unused cable row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Epoch Catalog Crossing CombiningStep Cover Cover.AddressCircuit StaticRows PublicEndpoints
open PublicEndpoints.Successor PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] {P : Type*} {bits : P → ℕ}

/-- The two raw cable-field arrays forwarded alongside the generated site payload. -/
abbrev CableFields (e : PaidIdentity K D m) (A : Type*) (edges w : ℕ) :=
  (Serializer.Row edges D × Serializer.DirectoryInput w) ⊕ (A × Option (Fin e.count) × Fin w)

variable {X B : Type*} [Fintype X] [Fintype B] {A : Type} [Fintype A] {sites edges seeds w : ℕ}

/-- Run the geometric circuit once. All directory and histogram columns
are forwarded by wires to the shared successor serializer. -/
noncomputable def preparedSource (e : PaidIdentity K D m)
    (sf : Frame X (Fin (siteCapacity e sites seeds) × B)) :
    Frame (X ⊕ CableFields e A edges w) (Source e B A sites edges seeds w) :=
  parallelFrame (sf.subst (Frame.initial Sum.inl)) (Frame.initial Sum.inr)

/-- The source preparation costs exactly the number of gates in the site batch. -/
theorem preparedSource_size (e : PaidIdentity K D m) (sf : Frame X (Fin (siteCapacity e sites seeds) × B)) :
    (preparedSource (A := A) (edges := edges) (w := w) e sf).size = sf.size := by simp [preparedSource]

/-- Directory and histogram words keep their exact values; the site field
bank contains the outputs of the single geometry circuit. -/
theorem preparedSource_eval (e : PaidIdentity K D m) (sf : Frame X (Fin (siteCapacity e sites seeds) × B))
    (geo : X → Bool) (c : CableFields e A edges w → Bool) :
    (preparedSource e sf).eval (Sum.elim geo c) = Sum.elim (sf.eval geo) c := by
  have h : (Frame.initial (Sum.inl : X → X ⊕ CableFields e A edges w)).eval (Sum.elim geo c) = geo :=
    funext fun _ => by simp
  funext j
  cases j <;> simp [preparedSource,Frame.subst_eval,h]

variable {q : ℕ} {I : Type*} [Fintype I] [NeZero D]

/-- Both circuits at the prescribed static dimensions. For every genuine
directory and histogram the combined circuit gives the sewn network's exact
stable endpoint/width table, occupancy bits, and computed site payloads. -/
theorem serializer_frames (enum : Fin q ≃ I) (pat : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) :
    ∃ C k : ℕ, ∀ (d : ℕ), 1 ≤ d → ∀ (copies sites edges seeds w : ℕ) (home : Fin sites → Fin copies)
      (seed : A ≃ Fin seeds), siteCapacity e sites seeds ≤ 2^w → edgeCapacity e edges seeds ≤ 2^w →
      let B := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ (sf : Frame (BatchPorts q pat S d copies sites seeds) (Fin (siteCapacity e sites seeds) × B))
        (f : Frame (BatchPorts q pat S d copies sites seeds ⊕ CableFields e A edges w)
          (Next B (siteCapacity e sites seeds) (edgeCapacity e edges seeds) w)),
        BatchRows enum pat e S d home sf ∧
        f.size ≤ (1+siteCapacity e sites seeds)*C*(d+1)^k + cost e edges seeds w ∧
        ∀ (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
          (positive : N.layout.Edge → Bool) (old : N.layout.Site ↪ Fin sites) (rows : N.layout.Edge ↪ Fin edges)
          (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
          (first : Fin D × Bool) (hist : Counts e N bin perm) geo c,
          SourceData e N bin perm positive old rows seed dummy first hist (Sum.elim (sf.eval geo) c) →
            Result e N bin perm positive old rows seed dummy first hist (Sum.elim (sf.eval geo) c)
              (f.eval (Sum.elim geo c)) := by
  obtain ⟨C,k,frames⟩ := batchRow_frames enum pat e S
  refine ⟨C,k,?_⟩
  intro d hd copies sites edges seeds w home seed hs he B
  obtain ⟨sf,hgeo,hsize⟩ := frames d hd copies sites seeds home
  obtain ⟨wire,hw,hout⟩ := Successor.exists_frame e B sites edges w seed hs he
  refine ⟨sf,wire.subst (preparedSource e sf),hgeo,?_,?_⟩
  · rw [Frame.subst_size,preparedSource_size]
    exact Nat.add_le_add hsize hw
  · intro N bin perm positive old rows dummy first hist geo c src
    have hv : (wire.subst (preparedSource e sf)).eval (Sum.elim geo c) = wire.eval (Sum.elim (sf.eval geo) c) := by
      funext j; rw [Frame.subst_eval,preparedSource_eval]
    rw [hv]
    exact hout N bin perm positive old rows dummy first hist _ src

/-- Reindex the row's product-address wires to the factor order used by the
oriented segment reader. The finite successor tag is already the same type. -/
def segmentField (enum : Fin q ≃ I) (S : Finset (HyperbolicHost I)) {l lev : ℕ} (hl : lev+1=l) :
    FieldBit (↥S) I (lev+1) → ProductSlots q l ⊕ ↥S :=
  Sum.elim Sum.inr (fun s => .inl (enum.symm s.1,hl ▸ s.2))

omit [NeZero D] in
/-- The actual quotient encoding from the site serializer agrees bit by bit
with the canonical payload expected by the sparse endpoint type join. -/
theorem quotientRow_siteBits (enum : Fin q ≃ Cube D) (S : Finset (HyperbolicHost (Cube D)))
    {l lev : ℕ} (hl : lev+1=l) (x : SurfaceHost (Cube D) (lev+1)) (hx : relative lev x ∈ S) :
    quotientRow enum S lev hl x ∘ segmentField enum S hl = siteBits x hx := by
  subst l
  funext j
  rcases j with t | ⟨i,j⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,segmentField,Sum.elim_inl,quotientRow,siteBits,
      Sum.elim_inr,decide_eq_true_eq,Subtype.ext_iff]
  · simp only [Function.comp_apply,segmentField,Sum.elim_inr,quotientRow,Sum.elim_inl,
      productWires,Equiv.apply_symm_apply,siteBits]

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end
