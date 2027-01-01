module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0434
public import OAI.Computability.BorderVNP.PlaneProof.S0207
public import OAI.Computability.BorderVNP.PlaneProof.S0415
public import OAI.Computability.BorderVNP.PlaneProof.S0427B
public import OAI.Computability.BorderVNP.PlaneProof.S0360
public import OAI.Computability.BorderVNP.PlaneProof.S0433
public import OAI.Computability.BorderVNP.PlaneProof.S0221
public import OAI.Computability.BorderVNP.PlaneProof.S0323
public import OAI.Computability.BorderVNP.PlaneProof.S0386
public import OAI.Computability.BorderVNP.PlaneProof.S0300
public import OAI.Computability.BorderVNP.PlaneProof.S0186

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryBoxVolume

/-! # Public volume of the actual selected terminal box directory

Known paid tables use a number of words bounded by the fixed paid identity.
An opaque original description occupies one descriptor and no public factor
words. Consequently the full static table is linear in padded site rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited FrozenTape CellSparse PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {start T : ℕ} (dir : Directory.Layout) (count : dir.entries=(fan S)^T*dir.sites) (number : e.Entry → ℕ)
    (pos : 0<(SelectedSchedule.boundaryShape S start T).sites)

local notation "sites" => (SelectedSchedule.boundaryShape S start T)
local notation "boxes" => scheduledBoxes dir count number pos

/-- A padded original/public site carries at most one box descriptor. -/
theorem scheduledBoxes_count : (∑ i, (boxes i).length) ≤ (sites).sites := by
  have bound (i : Fin (sites).sites) : (boxes i).length ≤ 1 := by
    rcases scheduledBoxes_cases dir count number pos i with h | ⟨_,_,h⟩ | ⟨_,h⟩ <;> simp [h]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)

/-- The emitted public table words are bounded without charging any byte of
the separately received original factor descriptions. -/
theorem scheduledBoxes_words : (∑ i, (boxWords (boxes i)).length) ≤ BoxRoster.paidWordLimit e*(sites).sites := by
  have bound (i : Fin (sites).sites) : (boxWords (boxes i)).length ≤ BoxRoster.paidWordLimit e := by
    rcases scheduledBoxes_cases dir count number pos i with h | ⟨a,v,h⟩ | ⟨j,h⟩
    · rw [h]; exact Nat.zero_le _
    · rw [h]; exact BoxRoster.paidBoxWords_le e number a v
    · rw [h]; exact Nat.zero_le _
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)

variable {C g digits : ℕ} {R B U V : Type} (old : Schema R B) (last : Schema U V)

/-- Complete sparse source charge for the true frozen and final record tapes,
the opaque-pointer column and the signed report layout, including the spare. -/
theorem scheduledBoxes_sourceVolume :
    sourceVolume old last boxes (FinalReports.Spare.reports (C:=C) (g:=g) (digits:=digits) (E:=Fin dir.entries)) ≤
      (3+BoxRoster.paidWordLimit e)*(1+(sites).sites+C*(1+g*(1+digits))+
        old.rows.length+tagWords old+last.rows.length+tagWords last+dir.entries) := by
  rw [FinalReports.Spare.sourceVolume_eq,Fintype.card_fin]
  let mass := 1+(sites).sites+C*(1+g*(1+digits))+old.rows.length+tagWords old+last.rows.length+tagWords last+dir.entries
  have descriptors := scheduledBoxes_count dir count number pos
  have words := scheduledBoxes_words dir count number pos
  have layout : C*(1+g*(1+digits)) = C+C*g+C*g*digits := by ring
  have smaller : (sites).sites ≤ mass := by dsimp [mass]; omega
  have large := Nat.mul_le_mul_left (BoxRoster.paidWordLimit e) smaller
  change _ ≤ (3+BoxRoster.paidWordLimit e)*mass
  rw [Nat.add_mul]
  dsimp only [mass] at large ⊢
  omega

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCubeSelectedWorkspace

/-! # The selected native cube allocation on the real rounded terminal arrays -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open GeometryAdvice

/-- The demand stream is reserved before the geometry packet. Its candidate
count therefore fits the already checked geometry end, including empty rows. -/
theorem candidates_le_geometry_stop (dir : Packing.Directory.Layout) (next profile gates outputs width w : ℕ) :
    dir.candidates ≤ Allocation.stop (next+7*dir.candidates) profile gates outputs width w := by
  dsimp only [Allocation.stop,Allocation.packed,Allocation.dense,Allocation.dest,Allocation.temp]
  omega

/-- Primitive arrays of the concrete arena. The native router has one possible
row per candidate and one per strict symbol pair. The cell stride covers all
supplied bits, the report interval and the opaque descriptions. -/
def selectedSizes (base symbols traffic cells cables candidates teams r n profile : ℕ) : Sizes :=
  ⟨base,symbols,traffic,cells,cables,candidates+symbols.choose 2,teams,3*(r*n)^2+1,profile⟩

theorem selectedSizes_bound {base symbols traffic cells cables candidates teams r n profile : ℕ}
    (hr : 1 ≤ r) (baseFit : base ≤ 2*r*n) (sy : symbols ≤ n) (volume : traffic ≤ (r*n+1)^2)
    (cs : cells ≤ r*n) (es : cables ≤ r*n) (cand : candidates ≤ base) (team : teams ≤ n) :
    (selectedSizes base symbols traffic cells cables candidates teams r n profile).Le (4*(r*n+1)^2) := by
  have rn : n ≤ r*n := Nat.le_mul_of_pos_left _ hr
  have sq : r*n ≤ (r*n+1)^2 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have pair : symbols.choose 2 ≤ (r*n+1)^2 := by
    rw [Nat.choose_two_right,pow_two]
    apply (Nat.div_le_self _ _).trans
    exact Nat.mul_le_mul ((sy.trans rn).trans (Nat.le_succ _)) ((Nat.sub_le symbols 1).trans ((sy.trans rn).trans (Nat.le_succ _)))
  have stride : (r*n)^2 ≤ (r*n+1)^2 := Nat.pow_le_pow_left (Nat.le_succ (r*n)) 2
  have pos : 1 ≤ (r*n+1)^2 := Nat.pow_pos (Nat.succ_pos _)
  dsimp only [selectedSizes,Sizes.Le]
  rw [Nat.mul_assoc] at baseFit
  omega

end RoutingISA.CubeArena

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA.CubeArena _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ}

set_option maxRecDepth 4000 in
/-- On the actual terminal cell and cable counts, one address word accommodates
the entire selected arena. The only placement input is the end of the concrete
geometry workspace, bounded by the selected cover workspace theorem. The row
extent covers the true compact directory for every placement. -/
theorem JointSchedule.eventually_selected_cube_workspace {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      ∀ (dir : Directory.Layout) (next profile gates outputs width : ℕ),
        let base := GeometryAdvice.Allocation.stop (next+7*dir.candidates) profile gates outputs width w
        base ≤ 2*r*n →
        let sizes := selectedSizes base symbols X cells cables dir.candidates R r n profile
        let arena := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        0 < arena.header.d ∧ 0 < arena.header.blocks ∧ 1000000 < 2^w ∧ 1000000*X < 2^w ∧
          arena.stop < 2^w ∧ ∀ pp lp, (dir.directory pp lp).length+symbols.choose 2 ≤ arena.maxRows := by
  filter_upwards [b.eventually_cube_primitives cube,eventually_compiled_dimensions S s,
    eventually_selected_word cube.pred cube.b cube.h cube.copies cube.width 4 2 E,eventually_ge_atTop 1]
    with n scalars geometry selected hn
  intro r R w X symbols start V T cells cables dir next profile gates outputs width base baseFit sizes arena
  have hr := stretch_one b.ρ n
  have bounds := geometry r hr
  have small := bounds.2.2.1
  have teams := (b.sizes hn).1
  change R = TeamScales.teams s.α s.τ (S.fanIn^S.rounds) n at teams
  rw [← teams] at small
  change routingRows (boundary S start T) cells ((S.fanIn^S.rounds)^T*V) (R*V) ≤ r*n at small
  unfold routingRows CellAddressCircuit.count at small
  have cellFit : cells ≤ r*n := by omega
  have cableFit : cables ≤ r*n := by dsimp only [cables]; omega
  have tuple : sizes.Le (4*(r*n+1)^2) :=
    selectedSizes_bound hr baseFit scalars.2.1 scalars.2.2.2.2.1 cellFit cableFit
      (candidates_le_geometry_stop dir next profile gates outputs width w) scalars.2.2.1
  refine ⟨scalars.1,scalars.2.2.2.2.2.1,scalars.2.2.2.2.2.2.1,scalars.2.2.2.2.2.2.2,
    ?_,fun pp lp => Nat.add_le_add_right (dir.directory_length_le pp lp) _⟩
  exact selected r sizes hr tuple

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSeedRouteHeader

/-! # Route capacity of the real sparse seed profile and cube declaration

The seed compiler counts every guess bit on the actual repeated grid. A length-only
reserved profile puts those bits in their native tree order and fills unused positions
with zeros. The independent finite reference packet supplies the word-width and
team-subtotal bounds needed by the joint route header.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch Packing Shortening Diagonal EnrichedOuter TeamScales
open VPVNP VPVNP.VerifierNetwork TeamContraction TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
variable {n r d T copies headerFactor Q : ℕ}

/-- The physical bit positions that are actually counted by the seed compiler. -/
abbrev SeedSlot (S : SiteSchedule e) (n r d T : ℕ) :=
  Slot (fan S) (Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n)) T

/-- All seed choices fit the actual sublinear sparse history bound, independent
of the private field data used by any later history. -/
theorem profile_card_lt (plan : SeedPlan S n r d T copies headerFactor Q) :
    (Fintype.card (SeedSlot S n r d T) : ℝ) < r*(n:ℝ)^(92/100:ℝ) := by
  let f : Frame Unit (Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0) :=
    Frame.initial (fun _ => ())
  have small : f.size ≤ 2 := by simp [f]
  exact (Nat.cast_le (α := ℝ)).mpr (Nat.le_add_left _ _) |>.trans_lt (plan.within f small)

/-- A uniform reserved profile length depending only on the external length and processor count. -/
noncomputable def profileReserve (r n : ℕ) : ℕ := ⌊(r:ℝ)*(n:ℝ)^(92/100:ℝ)⌋₊

/-- The real child-then-root tree enumeration fits the uniform profile reservation. -/
theorem profile_order_fits (plan : SeedPlan S n r d T copies headerFactor Q) (widths : ℕ → ℕ)
    (order : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j)) :
    broadcastWidth (fan S) widths T ≤ profileReserve r n := by
  have card : Fintype.card (SeedSlot S n r d T) = broadcastWidth (fan S) widths T :=
    (Fintype.card_congr (broadcastOrder (fan S) widths order T)).trans (Fintype.card_fin _)
  rw [← card]
  exact Nat.le_floor (plan.profile_card_lt.le)

/-- The physical seed flags, including private-input-dependent acceptance, are
preserved exactly by the zero-padded encoding used in the header. -/
theorem profile_valid (plan : SeedPlan S n r d T copies headerFactor Q) (widths : ℕ → ℕ)
    (order : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (bits : SeedSlot S n r d T → Bool) (ok : (SeedSlot S n r d T → Bool) → Prop) (passed : ok bits) :
    let live := broadcastOrder (fan S) widths order T
    validProfile live (plan.profile_order_fits widths order) ok
      (paddedProfile (reserve := profileReserve r n) live bits) :=
  ((acceptedPadded (broadcastOrder (fan S) widths order T) (plan.profile_order_fits widths order) ok) ⟨bits,passed⟩).property

/-- Every complete real seed header, including all padded profile positions, the
binary cube declaration and the true team subtotal array, fits the link bound.
The enumeration and padding are the ones consumed by the native profile RAM. -/
theorem header_capacity (plan : SeedPlan S n r d T copies headerFactor Q) {α : ℝ} {a w pin teams dim tally cap rest : ℕ}
    (fits : BorderVNP.Cube.RouteRecords.HeaderFitsAt α a n) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (packet : ReferencePacket w pin) (room : packet.bits.length+rest+1+teams*(dim*tally) ≤ r) (capFit : cap < 2^w)
    (widths : ℕ → ℕ) (order : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (bits : SeedSlot S n r d T → Bool) (raw : BorderVNP.Cube.Physical.Broadcast a (BorderVNP.Cube.alphabet α n) cap)
    (claims : Fin teams → Fin dim → ℕ) :
    let live := broadcastOrder (fan S) widths order T
    let profile := paddedProfile (reserve := profileReserve r n) live bits
    validProfile live (plan.profile_order_fits widths order) (fun _ => True) profile ∧
      ((BorderVNP.Cube.RouteRecords.emittedHeader profile raw tally claims 0).length : ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) := by
  intro live profile
  have room' := BorderVNP.Cube.RouteRecords.header_room_of_packet packet room
  have bound : (profileReserve r n : ℝ) ≤ r*(n:ℝ)^(19/20:ℝ) := by
    apply (Nat.floor_le (by positivity : 0 ≤ (r:ℝ)*(n:ℝ)^(92/100:ℝ))).trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) (by norm_num)) (by positivity)
  exact ⟨plan.profile_valid widths order bits (fun _ => True) trivial,
    fits (extra := 0) hr (by simpa using bound) capFit room'.1 room'.2 profile raw claims⟩

/-- For a larger profile used by the selected geometry program, the serialized
input-reference words alone pay for every reserved Boolean profile position. -/
theorem header_capacity_of_geometry {α : ℝ} {a w pin teams dim tally cap rest reserve k o b W : ℕ}
    (fits : BorderVNP.Cube.RouteRecords.HeaderFitsAt α a n) (hr : 1 ≤ r)
    (packet : ReferencePacket w pin) (room : packet.bits.length+rest+1+teams*(dim*tally) ≤ r)
    (capFit : cap < 2^w) (word : 1 ≤ W)
    (geometry : GeometryAdviceRate.packetWords k reserve o b*W ≤ r*width n (95/100:ℝ))
    (profile : Fin reserve → Bool) (raw : BorderVNP.Cube.Physical.Broadcast a (BorderVNP.Cube.alphabet α n) cap)
    (claims : Fin teams → Fin dim → ℕ) :
    ((BorderVNP.Cube.RouteRecords.emittedHeader profile raw tally claims 0).length : ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) := by
  have charged : reserve ≤ r*width n (95/100:ℝ) := by
    have includeBits : reserve ≤ GeometryAdviceRate.packetWords k reserve o b := by unfold GeometryAdviceRate.packetWords; omega
    exact (includeBits.trans (Nat.le_mul_of_pos_right _ word)).trans geometry
  have scale : ((r*width n (95/100:ℝ):ℕ):ℝ) ≤ (r:ℝ)*(n:ℝ)^(19/20:ℝ) := by
    rw [Nat.cast_mul,show (19/20:ℝ) = 95/100 by norm_num]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)
  have bound := ((Nat.cast_le (α := ℝ)).mpr charged).trans scale
  have room' := BorderVNP.Cube.RouteRecords.header_room_of_packet packet room
  exact fits (extra := 0) hr (by simpa using bound) capFit room'.1 room'.2 profile raw claims

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

namespace Diagonal

open Filter TeamScales Crossing Epoch TeamContraction.ProcessorSlots
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule PackedHistoryCircuit.Normalized.EnrichedOuter
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

universe u
variable {D m : ℕ} [NeZero D] {F : Type u} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
variable {extra E dlog Q A B j : ℕ}

/-- The actual simultaneous epoch calibration, rounded packet count, and common
processor word admit every genuine seed profile and compact cube declaration,
with the reference packet and the transmitted team subtotals in their real widths. -/
theorem JointSchedule.eventually_seed_route_header {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let symbols := Cube.alphabet s.α n
      ∀ W : ℝ, W ≤ (R*exterior ((s.τ:ℝ)/5) r n : ℕ) →
      let blocks := blocksFor W (cube.h*cube.b) (symbols^(cube.pred+1))
      ∀ {d T copies headerFactor batch pin dim tally rest : ℕ}
        (_plan : SeedPlan S n r d T copies headerFactor batch)
        (packet : ReferencePacket (b.physical.word n) pin),
        packet.bits.length+rest+1+R*(dim*tally) ≤ r →
        ∀ (widths : ℕ → ℕ)
          (order : ∀ k, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) k ≃ Fin (widths k))
          (bits : SeedPlan.SeedSlot S n r d T → Bool)
          (select : Packet cube.pred symbols blocks → Selector cube.pred cube.copies cube.h)
          (claims : Fin R → Fin dim → ℕ),
          let nativeOrder := broadcastOrder (fan S) widths order T
          let profile := paddedProfile (reserve := SeedPlan.profileReserve r n) nativeOrder bits
          ((RouteRecords.emittedHeader profile (broadcast cube.b cube.width select) tally claims 0).length : ℝ) ≤
            r*(n:ℝ)^(24/25:ℝ) := by
  filter_upwards [s.eventually_routed_headers,b.eventually_declaration_room cube,eventually_ge_atTop 1] with n room cap hn
  intro r R symbols W wire blocks d T copies headerFactor batch pin dim tally rest plan packet packetRoom widths order bits select claims
  have words : declarationCap cube.pred symbols blocks cube.b cube.h cube.width+1 < 2^b.physical.word n := (cap W wire).2
  exact (plan.header_capacity room.1 hn (stretch_one ..) packet packetRoom (Nat.lt_of_succ_lt words) widths order bits
    (broadcast cube.b cube.width select) claims).2

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedReaderArena

/-! # Physical addresses of the row, column and tally operands of the chosen reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM DiagonalResidueRAM ResidueEntryInput TeamContraction.ProcessorSlots

/-- Place gate valuations immediately after all serialized tally digits. -/
noncomputable def Layout.valuation (l : Layout) (w : ℕ) := l.tallyBits+l.dim*w+1

/-- Start of the six header words, three words per gate, and the actual gather addresses. -/
noncomputable def Layout.entry (l : Layout) (w u v k : ℕ) := gateBase (l.valuation w) u v+k

/-- One-past high-water word of the entire signed computation. -/
noncomputable def Layout.endAddress (l : Layout) (w u v k : ℕ) :=
  l.entry w u v k+(6+3*k+u)

/-- The matrix circuit's advised addresses are the same real row and column
arrays as the raw pin preparation, and the fixed output of the aligned tally. -/
noncomputable def Layout.readerPlacement {w : ℕ} (l : Layout) (A : StartupArena) (u v k raw team subt : ℕ)
    (old : Fin 81 → Word w) : Diagonal.ReaderPlacement w :=
  Diagonal.ReaderPlacement.inArena A (l.valuation w) (l.entry w u v k) l.tallyBits
    (l.extension raw team subt old)

/-- All true gather addresses lie before the entry valuation bank, including
all full-width tally digits at their actual native stride. -/
theorem Layout.source_lt_valuation {J : Type*} [Fintype J] (l : Layout) {w pin row col : ℕ}
    (g : Fintype.card J=l.p.report.gadgets)
    (rows : row+(l.p.parameters+2)*pin ≤ l.tallyBits)
    (cols : col+(l.p.parameters+2)*pin ≤ l.tallyBits) (x : Board.Physical l.p.parameters pin w J) :
    sourceAddress row col l.tallyBits x < l.valuation w := by
  have bit (k : ℕ) (hk : k<l.dim) (j : Fin w) :
      l.tallyBits+k*w+j.val<l.valuation w := by
    have t := Nat.mul_le_mul_right w hk
    rw [Nat.succ_mul] at t
    have := j.isLt
    unfold valuation
    omega
  rcases x with ⟨side,j⟩ | ⟨i | t,j⟩
  · cases side <;> simp only [sourceAddress,ite_false,ite_true,Bool.false_eq_true,valuation] <;>
      have := j.isLt <;> omega
  · exact bit _ (by have := i.isLt; unfold dim; omega) j
  · apply bit
    have hi := (Fintype.equivFin J t).isLt
    unfold dim
    omega

/-- A single physical end bound and the actual delivered packet's lower
location give the complete native entry layout, including every source probe. -/
theorem Layout.reader_layout {J : Type*} [Fintype J] (l : Layout) {w pin row col dense v k : ℕ}
    (g : Fintype.card J=l.p.report.gadgets)
    (rows : row+(l.p.parameters+2)*pin ≤ l.tallyBits)
    (cols : col+(l.p.parameters+2)*pin ≤ l.tallyBits) :
    let u := Fintype.card (Board.Physical l.p.parameters pin w J)
    let src := fun i : Fin u ↦ sourceAddress row col l.tallyBits ((Fintype.equivFin _).symm i)
    dense+(6+3*k+u)*w ≤ l.tallyBits → l.endAddress w u v k < 2^w →
      DiagonalResidueRAM.Layout (l.valuation w) (l.entry w u v k) dense src v k w := by
  intro u src low high
  have vst : l.valuation w ≤ l.entry w u v k := by unfold entry gateBase; omega
  have cap : l.entry w u v k < 2^w := by unfold endAddress at high; omega
  have denseSt : dense+(6+3*k+u)*w ≤ l.entry w u v k := by
    apply low.trans
    exact (show l.tallyBits ≤ l.valuation w by unfold valuation; omega).trans vst
  have all (i : Fin u) : src i < l.valuation w := l.source_lt_valuation g rows cols _
  exact ⟨le_rfl,high,denseSt.trans_lt cap,.inl denseSt,fun i ↦ (all i).trans_le (vst.trans cap.le),
    fun i ↦ .inl (all i),fun i ↦ .inl ((all i).trans_le vst)⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end
