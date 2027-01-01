module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0438B
public import OAI.Computability.BorderVNP.PlaneProof.S0350
public import OAI.Computability.BorderVNP.PlaneProof.S0439
public import OAI.Computability.BorderVNP.PlaneProof.S0415B
public import OAI.Computability.BorderVNP.PlaneProof.S0270
public import OAI.Computability.BorderVNP.PlaneProof.S0098
public import OAI.Computability.BorderVNP.PlaneProof.S0415
public import OAI.Computability.BorderVNP.PlaneProof.S0434
public import OAI.Computability.BorderVNP.PlaneProof.S0439B
public import OAI.Computability.BorderVNP.PlaneProof.S0360

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedSeedParseTapes

/-! # Actual padded original tapes on any batch meeting the parse volume

The private description bound follows directly from the given one-copy
verifier volume and the rounded initial cover. Thus it applies on a joint
schedule whose processor count has already been selected.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0301 (seedTape_le)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0350 (box_bounds)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0438B (log_cube_le)

/-- Pay both the routed channel and its complete fixed-width private tape
on the real cover at every batch with the stated verifier-volume bound. -/
theorem eventually_seed_stored_of_parse {τ : ℝ} (ht : 0 < τ) (hs : τ < 1/100)
    (q degree head : ℕ) [NeZero q] :
    ∀ᶠ n : ℕ in atTop, ∀ (r d : ℕ), 1 ≤ r →
      (GridHosts.tileCount q d:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) →
      (r:ℝ)*(n:ℝ)^(9/10:ℝ)/factor (Fin q) < GridHosts.tileCount q d →
      (batchVolume n r:ℝ) ≤ volume τ r n →
      let H := seedChannelWidth n r q d
      let cap := seedBoxCapacity n r q d degree
      let dB := seedDescriptionWidth n r q d (head*logWidth r n) (BottomGridBank.bodyBudget cap)
      cap ≤ n ∧ (1+H+dB:ℝ) ≤ (n:ℝ)^(1/10+τ/5) := by
  let A : ℝ := (96*(4*q+1)+1:ℝ)*factor (Fin q)
  let B := max head (4*(1+19*(11+2*degree)))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have capRoom := eventually_rpow_gap (by linarith : 1/10+τ/10 < 1) ((11+2*degree:ℝ)*A)
  have pay := eventually_rpow_gap (by linarith : 1/10+τ/10+τ/20 < 1/10+τ/5) ((1+9*B:ℝ)*(A+1))
  filter_upwards [capRoom,pay,eventually_ge_atTop 8] with n hc hp hn
  intro r d hr small large parse H cap dB
  have hn1 : 1 ≤ n := by omega
  have realn : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
  have pos := zero_lt_one.trans_le realn
  let L := logWidth r n
  have hlog : (L:ℝ)^3 ≤ (n:ℝ)^(τ/20) := log_cube_le hn1 hr parse
  have hL : (L:ℝ) ≤ (n:ℝ)^(τ/20) := by
    have one : 1 ≤ L := by
      dsimp only [L]; rw [Shortening.PublicCapacity.public_logWidth]
      exact (show 1=Nat.clog 2 2 by decide).le.trans (Nat.clog_mono_right 2 (by nlinarith))
    have cmp : (L:ℝ) ≤ (L:ℝ)^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by exact_mod_cast one : 1 ≤ (L:ℝ)) (by decide : 1 ≤ 3)
    exact cmp.trans hlog
  have hH : (H:ℝ) ≤ A*(n:ℝ)^(1/10+τ/10) := by
    have g := seedChannelWidth_le (q := q) hn1 hr ht.le small large parse
    calc
      _ ≤ A*(n:ℝ)^(1/10+τ/20)*(L:ℝ)^3 := g
      _ ≤ A*(n:ℝ)^(1/10+τ/20)*(n:ℝ)^(τ/20) := by gcongr
      _ = _ := by rw [mul_assoc,←Real.rpow_add pos]; congr 2; ring
  have capN : cap ≤ n := by
    have capH : (cap:ℝ) ≤ (11+2*degree:ℝ)*H := by exact_mod_cast seedBoxCapacity_le n r q d degree
    have h := capH.trans (mul_le_mul_of_nonneg_left hH (by positivity))
    rw [Real.rpow_one] at hc
    have bound : (cap:ℝ) ≤ n := h.trans (by simpa only [mul_assoc] using hc)
    exact_mod_cast bound
  have body : BottomGridBank.bodyBudget cap ≤ B*(H+1)*L^1 := by
    rw [pow_one]
    exact (box_bounds hn hr capN).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right ..)))
  have hhead : head*L ≤ B*L^1 := by rw [pow_one]; exact Nat.mul_le_mul_right _ (le_max_left ..)
  have tape : (dB:ℝ) ≤ 9*B*(H+1)*(L:ℝ) := by
    have h := seedTape_le n r q d (head*L) (BottomGridBank.bodyBudget cap) B L 1 hhead body
    rw [pow_one] at h
    exact_mod_cast h
  have h1 := Real.one_le_rpow realn (show 0 ≤ 1/10+τ/10 by linarith)
  have L1 := Real.one_le_rpow realn (show 0 ≤ τ/20 by linarith)
  have hplus : (H:ℝ)+1 ≤ (A+1)*(n:ℝ)^(1/10+τ/10) := by linarith only [hH,h1]
  have exactSum : 1+H+dB ≤ (1+9*B:ℝ)*((A+1)*(n:ℝ)^(1/10+τ/10))*(n:ℝ)^(τ/20) := by
    have t := tape.trans (mul_le_mul (mul_le_mul_of_nonneg_left hplus (by positivity)) hL (by positivity) (by positivity))
    have u := hplus.trans (le_mul_of_one_le_right (by positivity) L1)
    linarith only [t,u]
  refine ⟨capN,exactSum.trans ?_⟩
  calc
    _ = ((1+9*B:ℝ)*(A+1))*(n:ℝ)^(1/10+τ/10+τ/20) := by rw [Real.rpow_add pos (1/10+τ/10) (τ/20)]; ring
    _ ≤ _ := hp

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCommonRouteHeader

/-! # A single physically parsed broadcast width before choosing a terminal history

The public volume, block count and declaration bound depend only on the
calibrated length. The reference packet controls the number of true tally
coordinates for each chart. All evaluation branches use the same positive
header format and the unit branch has the same physical width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical _root_.OAI.Computability.BorderVNP.Cube.RouteRecords TeamContraction.ProcessorSlots

/-- The encoded branch and the raw native parse use exactly the same full
header width. The three parsed fields exhaust the transmitted positions after the branch bit. -/
theorem emitted_length {a d cap teams dim reserve : ℕ} (profile : Fin reserve → Bool)
    (raw : Broadcast a d cap) (tally : ℕ) (claims : Fin teams → Fin dim → ℕ) :
    (emittedHeader profile raw tally claims 0).length = width reserve a d cap teams dim tally := by
  rw [emittedHeader_length,width]
  omega

/-- At an admitted length, the public width of the raw input header is bounded
before any encoded word, branch selector or subtotal has been chosen. -/
theorem width_le_of_packet {α : ℝ} {a n r teams dim tally w pin cap reserve rest : ℕ}
    (fit : HeaderFitsAt α a n) (hr : 1 ≤ r) (profile : (reserve:ℝ) ≤ r*(n:ℝ)^(19/20:ℝ))
    (p : ReferencePacket w pin) (room : p.bits.length+rest+1+teams*(dim*tally) ≤ r) (capFit : cap < 2^w) :
    (width reserve a (alphabet α n) cap teams dim tally : ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) := by
  have bound := header_room_of_packet p room
  let raw : Broadcast a (alphabet α n) cap := ⟨fun _ => false,fun _ _ _ => false⟩
  let bits : Fin reserve → Bool := fun _ => false
  let claim : Fin teams → Fin dim → ℕ := fun _ _ => 0
  rw [← emitted_length bits raw tally claim]
  exact fit (extra := 0) hr (by simpa using profile) capFit bound.1 bound.2 bits raw claim

end TeamContraction.JointHeader.PositiveFields

namespace Diagonal

open Filter TeamScales Crossing Branch VPVNP VPVNP.BurstRAM
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamContraction.JointHeader TeamContraction.ProcessorSlots _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

open scoped Classical

universe u
variable {D m : ℕ} [NeZero D] {F : Type u} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
variable {extra E dlog Q A B j : ℕ} {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

set_option maxRecDepth 4000 in
/-- Choose the same calibrated packet reservation for all physical terminal
histories and then bound the full positive header of every actual field
reader. The threshold is chosen before the ground field, curve and payload. -/
theorem JointSchedule.eventually_common_route_header {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let T := f (adviceScale b.σ b.ρ n)
      let R := b.physical.teamsPred n+1
      let symbols := Cube.alphabet s.α n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let blocks := blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1))
      let cap := declarationCap cube.pred symbols blocks cube.b cube.h cube.width
      let reserve := SeedPlan.profileReserve r n
      let tally := b.physical.tally n
      cap+1 < 2^b.physical.word n ∧
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))} {common : CommonField e aux q l size ord}
        (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart R r (b.physical.multBits n) tally (b.physical.word n) (T+6)),
        reader.charge ≤ c*(T+1)^k →
        let dim := pairedTableParameters (l+1) size+Fintype.card (e.Entry ⊕ ι)
        let len := PositiveFields.width reserve cube.pred symbols cap R dim tally
        0 < len ∧ (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) ∧
          ∀ bits : List Bool, bits.length = len → bits.head? = some true →
            ∃! p : PositiveFields reserve cube.pred symbols cap R dim tally, p.bits = bits := by
  filter_upwards [s.eventually_routed_headers,b.eventually_declaration_room cube,eventually_ge_atTop 1,
    b.physical.eventually_nativePackets (G := e) (aux := aux) (q := q) f hf c k 1] with n header decl hn native
  intro r T R symbols X blocks cap reserve tally
  have word : cap+1 < 2^b.physical.word n := (decl X le_rfl).2
  refine ⟨word,?_⟩
  intro l size ord common chart prime alg reader charge dim len
  let packet := reader.nativePacket 0 0 0 0 0 (fun _ => 0)
  have budget := native chart reader charge 0 0 0 0 0 (fun _ => 0)
  change 1*(packet.bits.length+jointBudget packet.bits.length (b.physical.word n)+reader.charge+1+R*(dim*tally)) < r at budget
  have enough : packet.bits.length+(jointBudget packet.bits.length (b.physical.word n)+reader.charge)+1+R*(dim*tally) ≤ r := by omega
  have profile : (reserve:ℝ) ≤ r*(n:ℝ)^(19/20:ℝ) := by
    exact (Nat.floor_le (by positivity : 0 ≤ (r:ℝ)*(n:ℝ)^(92/100:ℝ))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hn : (1:ℝ) ≤ n) (by norm_num)) (by positivity))
  exact ⟨by dsimp only [len,PositiveFields.width]; omega,
    PositiveFields.width_le_of_packet header.1 (stretch_one ..) profile packet enough (Nat.lt_of_succ_lt word),
    fun bits size tag => PositiveFields.unique_parse bits size tag⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedArenaRate

/-! # A single word bound for the routed signed task, tally and entry arrays -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open DiagonalTallyAllocation Filter

/-- All addresses after the fixed finite cube tables fit a fixed cubic
polynomial in the actual source-format and sparse window maxima. -/
theorem Layout.end_le (l : Layout) (W u v k q : ℕ) (report : l.p.report.Le q)
    (cells : l.cube.cells ≤ q) (teams : l.cube.teams ≤ q) (cables : l.cube.cables ≤ q)
    (rows : l.cube.maxRows ≤ q) (params : l.p.parameters ≤ q)
    (scratch : l.p.scratchStride ≤ q) (burst : l.p.burstStride ≤ q)
    (word : W ≤ q) (query : u ≤ q) (guess : v ≤ q) (gates : k ≤ q) :
    l.endAddress W u v k ≤ CubeConstants.arenaEnd l.cube.stop l.id + 192*(q+1)^3 := by
  let x := CubeConstants.arenaEnd l.cube.stop l.id
  have fr : l.before.start ≤ x+32*(q+1)^2 :=
    l.fragments.polynomial_room cables rows cells scratch
  have pr : l.before.limit ≤ l.before.start+23*(q+1)^2 := l.before.polynomial_room report
  have stages : l.after.start = l.before.limit + 3*l.cube.cells+7*l.cube.cells+
      l.p.scratchStride*l.cube.cells+l.p.burstStride*l.cube.cells := rfl
  have hr := l.after.polynomial_room (K:=q) report
  have pair := Nat.mul_le_mul scratch cells
  have bpair := Nat.mul_le_mul burst cells
  have op : l.p.report.operands ≤ q*q+q+q := by
    unfold Bounds.operands
    have cg := Nat.mul_le_mul report.cells report.gadgets
    have hu := report.uses
    have hv := report.vertices
    omega
  have dim : l.dim ≤ 2*q := by unfold Layout.dim; have := report.gadgets; omega
  have td := Nat.mul_le_mul teams dim
  have dw := Nat.mul_le_mul dim word
  change l.after.fresh+2*l.p.report.operands+l.dim+l.cube.teams*l.dim+l.dim+l.dim+1+
    l.dim*W+1+2+u+v+k+(6+3*k+u) ≤ x + 192*(q+1)^3
  nlinarith only [fr,pr,hr,stages,pair,bpair,op,dim,td,dw,cells,query,guess,gates,
    Nat.zero_le (q*q*q),Nat.zero_le (q*q),Nat.zero_le q]

variable {ι : Type*} {scale : ι → ℕ}

/-- The numeric inputs may range over different histories and batch sizes. The
two envelopes here cover the preceding arena and the input/output dimensions.
The concrete final address has one exponent over the entire family. -/
theorem polynomial_end (L : ι → Layout) (W u v k q : ι → ℕ)
    (base : CubeArena.Poly scale (fun i ↦ CubeConstants.arenaEnd (L i).cube.stop (L i).id))
    (bound : CubeArena.Poly scale q) (report : ∀ i,(L i).p.report.Le (q i))
    (scalar : ∀ i, (L i).cube.cells ≤ q i ∧ (L i).cube.teams ≤ q i ∧ (L i).cube.cables ≤ q i ∧
      (L i).cube.maxRows ≤ q i ∧ (L i).p.parameters ≤ q i ∧ (L i).p.scratchStride ≤ q i ∧
      (L i).p.burstStride ≤ q i ∧ W i ≤ q i ∧ u i ≤ q i ∧ v i ≤ q i ∧ k i ≤ q i) :
    CubeArena.Poly scale (fun i ↦ (L i).endAddress (W i) (u i) (v i) (k i)) := by
  apply (base.add ((CubeArena.Poly.const 192).mul ((bound.add (CubeArena.Poly.const 1)).pow 3))).mono
  intro i
  obtain ⟨c,r,m,rows,par,sc,bu,hw,hq,hv,hk⟩ := scalar i
  exact (L i).end_le _ _ _ _ _ (report i) c r m rows par sc bu hw hq hv hk

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportOwnedAllocation

/-! # Realizing the report reservation bounds from the stable global bundle directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open DiagonalTallyAllocation RoutingISA Packing.BundleDirectory

variable {l : ReportLayout} {N C : ℕ} {Team : Type*} (cs : List (ReportCell l))
    (owner : Fin N → Fin C) (team : Fin C → Team) (t : Team)
    (cells : Fin cs.length ≃ {c : Fin C // team c=t})
    (source : Fin N → ReportBundle)
    (grouped : ∀ i : Fin cs.length, cs[i].bundles=(sourceRows owner (cells i).val.val).map source)

include cells grouped in
/-- The total number of visited bundles is the cardinality of the team's genuine
source rows. Each global source ordinal contributes at most one row. -/
theorem ownedBundleCount_le : (cs.map fun c => c.bundles.length).sum ≤ N := by
  let e := ownedBundleEquiv cs owner team t cells source grouped
  have cap := Fintype.card_le_of_injective (fun u : OwnedBundle cs => (e u).val)
    (Subtype.val_injective.comp e.injective)
  rw [← Fin.sum_univ_fun_getElem]
  simpa only [OwnedBundle,Fintype.card_sigma,Fintype.card_fin,Fin.getElem_fin] using cap

include cells grouped in
/-- Physical weighted-copy count across the owned rows is at most the total over
genuine global sources. This allows unequal clone multiplicities. -/
theorem teamWeighted_le_sources : teamWeighted cs ≤ ∑ r, (source r).useCount := by
  classical
  let e := ownedBundleEquiv cs owner team t cells source grouped
  have read (u : OwnedBundle cs) :
      cs[u.1].bundles[u.2].useCount=(source (e u).val).useCount :=
    congrArg ReportBundle.useCount (ownedBundleEquiv_read cs owner team t cells source grouped u)
  have eq : teamWeighted cs = ∑ u : OwnedBundle cs, (source (e u).val).useCount := by
    simp_rw [← read]
    rw [show (∑ u : OwnedBundle cs, cs[u.1].bundles[u.2].useCount) =
      ∑ i : Fin cs.length, ∑ j : Fin cs[i].bundles.length, cs[i].bundles[j].useCount from Fintype.sum_sigma _]
    simp_rw [show ∀ i : Fin cs.length, (∑ j : Fin cs[i].bundles.length, cs[i].bundles[j].useCount) =
      weightedCopies cs[i].bundles from fun i => Fin.sum_univ_fun_getElem ..]
    exact (Fin.sum_univ_fun_getElem cs (fun c => weightedCopies c.bundles)).symm
  rw [eq,e.sum_comp (fun u => (source u.val).useCount)]
  let selected := Finset.univ.filter (fun r => team (owner r)=t)
  calc
    _ = ∑ r ∈ selected, (source r).useCount := (Finset.sum_subtype selected
      (p := fun r => team (owner r)=t) (by simp [selected]) (fun r => (source r).useCount)).symm
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- For the real source slots and a common clone multiplicity the global bound
is exactly the number of copies times the size of the one-copy marked-slot set. -/
theorem source_uses_eq_copies {Slots : Type*} [Fintype Slots] (row : Slots → Fin N) (copies : ℕ)
    (clone : ∀ r, (source r).header.copies=copies)
    (marks : ∀ r, Fin (source r).positions.length ≃ {v : Slots // row v=r}) :
    (∑ r, (source r).useCount)=copies*Fintype.card Slots := by
  classical
  have pos (r : Fin N) : (source r).positions.length=Fintype.card {v : Slots // row v=r} := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (marks r)
  have total := Fintype.card_congr (Equiv.sigmaFiberEquiv row)
  rw [Fintype.card_sigma] at total
  simp_rw [ReportBundle.useCount,clone,pos]
  rw [← Finset.sum_mul,total,Nat.mul_comm]

/-- A length-only stride can reserve one six-word zero row and nine words per
marked position for each original bundle of the individual global cell. -/
theorem supplementWords_le (bs : List ReportBundle) (W : ℕ) (marks : ∀ b∈bs,b.positions.length ≤ W) :
    supplementWords bs ≤ bs.length*(9*W+6) := by
  induction bs with
  | nil => simp [supplementWords]
  | cons b bs ih =>
    obtain ⟨here,tail⟩ := List.forall_mem_cons.mp marks
    have rest := ih tail
    unfold supplementWords at rest ⊢
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.succ_mul bs.length]
    omega

/-- Instantiate every report output reservation from the native owned-cell
numbering, stable original bundle rows and their true global volume bounds. -/
theorem ReportAllocation.of_sourceRows_le (pre : BeforeTasks) (post : AfterTasks) (banks : CellBanks.Layout)
    (frame control h H body zeroAddr : ℕ) (cs : List (ReportCell (reportLayout pre post frame control h H body zeroAddr)))
    {N C : ℕ} (owner : Fin N → Fin C) (team : Fin C → Team) (t : Team)
    (cells : Fin cs.length ≃ {c : Fin C // team c=t}) (source : Fin N → ReportBundle)
    (numbers : ∀ i, cs[i].number=(cells i).val.val)
    (grouped : ∀ i : Fin cs.length, cs[i].bundles=(sourceRows owner (cells i).val.val).map source)
    (physical : C ≤ banks.cells) (bankCells : banks.cells ≤ pre.bound.cells) (postCells : post.bound.cells=pre.bound.cells)
    (frameBefore : frame+96 ≤ banks.bankStart) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (preBefore : pre.limit ≤ post.start)
    (receive : ∀ c∈cs, c.external=banks.bank c.number ∧ c.supplied+c.tailWidth ≤ banks.stride)
    (supp : ∀ v : Fin C, supplementWords ((sourceRows owner v.val).map source) ≤ pre.bound.supplementStride)
    (bundles : N ≤ post.bound.bundles) (marks : ∀ r, (source r).positions.length ≤ post.bound.marked)
    (copies : (∑ r, (source r).useCount) ≤ post.bound.uses) :
    ReportAllocation pre post banks (reportLayout pre post frame control h H body zeroAddr) cs post.reportCursor := by
  obtain ⟨ix,num⟩ := ownedIndex_of_equiv team t cells numbers
  let cast : Fin C ↪ Fin banks.cells := ⟨Fin.castLE physical,Fin.castLE_injective physical⟩
  refine ⟨bankCells,postCells,frameBefore,bankBefore,preBefore,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    ⟨ix.trans cast,num⟩,receive,?_,
    (ownedBundleCount_le cs owner team t cells source grouped).trans bundles,?_,
    (teamWeighted_le_sources cs owner team t cells source grouped).trans copies⟩
  · intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
    exact (grouped ⟨i,hi⟩) ▸ supp (cells ⟨i,hi⟩).val
  · intro c hc b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
    change b∈cs[(⟨i,hi⟩ : Fin cs.length)].bundles at hb
    rw [grouped,List.mem_map] at hb
    obtain ⟨r,_,rfl⟩ := hb
    exact marks r

/-- Specialization where the physical and padded cell counts coincide. -/
theorem ReportAllocation.of_sourceRows (pre : BeforeTasks) (post : AfterTasks) (banks : CellBanks.Layout)
    (frame control h H body zeroAddr : ℕ) (cs : List (ReportCell (reportLayout pre post frame control h H body zeroAddr)))
    {N C : ℕ} (cellLimit : C ≤ pre.bound.cells) (owner : Fin N → Fin C) (team : Fin C → Team) (t : Team)
    (cells : Fin cs.length ≃ {c : Fin C // team c=t}) (source : Fin N → ReportBundle)
    (numbers : ∀ i, cs[i].number=(cells i).val.val)
    (grouped : ∀ i : Fin cs.length, cs[i].bundles=(sourceRows owner (cells i).val.val).map source)
    (bankCells : banks.cells=pre.bound.cells) (postCells : post.bound.cells=pre.bound.cells)
    (frameBefore : frame+96 ≤ banks.bankStart) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (preBefore : pre.limit ≤ post.start)
    (receive : ∀ c∈cs, c.external=banks.bank c.number ∧ c.supplied+c.tailWidth ≤ banks.stride)
    (supp : ∀ v : Fin C, supplementWords ((sourceRows owner v.val).map source) ≤ pre.bound.supplementStride)
    (bundles : N ≤ post.bound.bundles) (marks : ∀ r, (source r).positions.length ≤ post.bound.marked)
    (copies : (∑ r, (source r).useCount) ≤ post.bound.uses) :
    ReportAllocation pre post banks (reportLayout pre post frame control h H body zeroAddr) cs post.reportCursor :=
  ReportAllocation.of_sourceRows_le pre post banks frame control h H body zeroAddr cs owner team t cells source
    numbers grouped (bankCells ▸ cellLimit) bankCells.le postCells frameBefore bankBefore preBefore
    receive supp bundles marks copies

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end
