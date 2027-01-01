module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0447B
public import OAI.Computability.BorderVNP.PlaneProof.S0457B
public import OAI.Computability.BorderVNP.PlaneProof.S0208
public import OAI.Computability.BorderVNP.PlaneProof.S0468B
public import OAI.Computability.BorderVNP.PlaneProof.S0427B
public import OAI.Computability.BorderVNP.PlaneProof.S0467
public import OAI.Computability.BorderVNP.PlaneProof.S0438
public import OAI.Computability.BorderVNP.PlaneProof.S0454
public import OAI.Computability.BorderVNP.PlaneProof.S0255

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedRawWriterRoom

/-! # Unchecked-declaration arithmetic on the actual selected signed cube arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA RoutingISA.CubeArena ExternalSew
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ}

/-- Arithmetic bounds used before the accepting cube/label tests. In particular they
apply to declarations whose replay returns zero or whose later data checks fail. -/
structure SelectedRawWriterRoom (ar : CubeArena.Layout) (dir : Directory.Layout)
    (w X next profile gates outputs width : ℕ) : Prop where
  template : ar.header = CubeHeaderInstall.geometryInputs (next+7*dir.candidates) profile gates outputs width w
    ar.header.d ar.n ar.header.blocks ar.b ar.h ar.s
  million : 1000000 < 2^w
  scaled : 1000000*X*dir.teams < 2^w
  totalScaled : 1000000*(dir.teams*X)*dir.teams < 2^w
  rawSpace : 1000000*(ar.stop+3*dir.teams*(dir.processors*dir.literal))+2*ar.stop < 2^w
  labels : ∀ wires ≤ 2*dir.teams*X,
    _root_.OAI.Computability.BorderVNP.Cube.LabelIndex.wordEnvelope ar.alphabet
      (wires+dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^w

  two : 2 ≤ ar.header.d
  replay : ∀ frame, frame+112 ≤ ar.header.header → ar.ReplayRoom w frame

  placement : let origin := GeometryAdvice.Allocation.dest (next+7*dir.candidates) profile gates outputs width
    let tabs := Packing.RoutingOutputs.bases origin ar.cables ar.cells dir.entries
    dir.description ≤ dir.literal →
    ar.cables*3+Packing.RoutingOutputs.count ar.cables ar.cells dir.entries (dir.teams*dir.sites)+
      (ar.cells+(dir.entries+ar.cells)+37) ≤ outputs →
    ∀ extent ≤ ar.cellStride,
      Directory.ISA.wordBound (Directory.ISA.placementBound dir tabs.privatePairs tabs.livePairs extent) < 2^w

/-- The scale selected before the field, chart and raw declaration pays the exact
directory volume of the frozen program, the largest candidate histogram and all
intermediate label-index products. Only the allocated end of the geometry table
enters the address bound; its real gate program can use any index up to that end. -/
theorem JointSchedule.eventually_selected_raw_writer_room {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let w := b.physical.word n
      let ξ := (s.τ:ℝ)/5
      let X := exterior ξ r n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*((R+1)*V)
      ∀ desc next profile gates outputs width : ℕ,
        let dir := freeDirectory R r (literal s.α n) (b.physical.link n) V (blockWidth (r*n) V) ((epochCopies S)^T*V) desc
        let base := GeometryAdvice.Allocation.stop (next+7*dir.candidates) profile gates outputs width w
        let sizes := selectedSizes base (_root_.OAI.Computability.BorderVNP.Cube.alphabet s.α n) ((R+1)*X) cells cables dir.candidates (R+1) r n profile
        base ≤ 2*r*n → SelectedRawWriterRoom (sizes.selected cube.pred cube.b cube.h cube.copies cube.width)
          dir w X next profile gates outputs width := by
  let order := cube.pred+1
  let limit := LocalRow.templateLimit cube.pred cube.b cube.h cube.copies cube.width
  filter_upwards [b.eventually_cube_primitives cube,b.eventually_selected_histogram_room cube,
    b.eventually_word_capacity 1000000 3,b.eventually_word_capacity 9216 (4+6*order),
    b.eventually_word_capacity limit 0,b.eventually_declaration_room cube,b.eventually_selected_placement_words,
    eventually_ge_atTop 2] with n prim hist big env fixed caps placement large
  have hn : 1 ≤ n := by omega
  intro r R w ξ X start V T cells cables desc next profile gates outputs width dir base sizes baseFit
  let Z := r*n+1
  let ar := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
  have hr : 1 ≤ r := stretch_one ..
  have nz : n ≤ Z := (Nat.le_mul_of_pos_left _ hr).trans (Nat.le_succ _)
  have team : R+1 ≤ Z := prim.2.2.1.trans nz
  have traffic : (R+1)*X ≤ Z^2 := prim.2.2.2.2.1
  have aPos : 0 ≤ (s.α:ℝ) := by exact_mod_cast s.alpha_pos.le
  have literalFit : literal s.α n ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
      (show (1:ℝ)-(s.α:ℝ)/3 ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
  have volume : (R+1)*(r*literal s.α n) ≤ Z^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul team ((Nat.mul_le_mul_left _ literalFit).trans (Nat.le_succ _))
  have scaled : 1000000*((R+1)*X)*(R+1) < 2^w := by
    have small := Nat.mul_le_mul traffic team
    calc
      _ = 1000000*(((R+1)*X)*(R+1)) := by ring
      _ ≤ 1000000*(Z^2*Z) := Nat.mul_le_mul_left _ small
      _ = 1000000*Z^3 := by ring
      _ < _ := big.2.2.1
  have largeN : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have αpos : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have sy : 2 ≤ ar.header.d := Nat.lt_ceil.mpr (by
    simp only [Nat.cast_one]; exact Real.one_lt_rpow largeN (by linarith only [αpos]))
  refine ⟨rfl,prim.2.2.2.2.2.2.1,?_,scaled,?_,?_,sy,?_,?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left X (Nat.succ_pos _)))).trans_lt scaled
  · change 1000000*(ar.stop+3*(R+1)*(r*literal s.α n))+2*ar.stop < 2^w
    have mass := Nat.mul_le_mul_left (3*(R+1)) (Nat.mul_le_mul_left r literalFit)
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 1000000
      (Nat.add_le_add_left mass ar.stop)) (2*ar.stop)).trans_lt (hist dir next profile gates outputs width baseFit)
  · intro wires fit
    have zy : 1 ≤ Z^order := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have zz : 1 ≤ Z^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have labels : ar.alphabet ≤ Z^order :=
      Nat.pow_le_pow_left (prim.2.1.trans nz) order
    have vol : wires+dir.teams*((dir.fields+1)*(dir.processors*dir.literal))+1 ≤ 6*Z^2 := by
      change wires+((R+1)*(3*(r*literal s.α n)))+1 ≤ _
      change wires ≤ 2*(R+1)*X at fit
      have wide : wires ≤ 2*((R+1)*X) := by simpa [Nat.mul_assoc] using fit
      have v := Nat.mul_le_mul_left 3 volume
      have eqn : (R+1)*(3*(r*literal s.α n)) = 3*((R+1)*(r*literal s.α n)) := by ring
      omega
    change 4*(wires+dir.teams*((dir.fields+1)*(dir.processors*dir.literal))+1)^2*(ar.alphabet+1)^6 < 2^w
    calc
      _ ≤ 4*(6*Z^2)^2*(2*Z^order)^6 := Nat.mul_le_mul
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left vol 2)) (Nat.pow_le_pow_left (by omega) 6)
      _ = 9216*Z^(4+6*order) := by rw [pow_add Z 4 (6*order), Nat.mul_comm 6 order, pow_mul Z order 6]; ring
      _ < _ := env.2.2.1
  · intro frame before
    have space : 1000000*(ar.stop+3*(R+1)*(r*n))+2*ar.stop < 2^w :=
      hist dir next profile gates outputs width baseFit
    have fixedWord : limit < 2^w := by simpa using fixed.2.2.1
    have cap := (caps (((R+1)*X:ℕ):ℝ) (le_refl _)).2
    change ar.ReplayRoom w frame
    refine ⟨rfl,by omega,Nat.mul_pos prim.2.2.2.2.2.1 cube.block_pos,
      FixedCube.packet_bank_pos cube,before,by omega,fixedWord,?_⟩
    exact Nat.lt_trans (Nat.lt_succ_self _) cap
  · intro origin tabs short table extent fits
    exact placement desc next profile gates outputs width cables cells (short.trans literalFit) baseFit table extent fits

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenSeedInputs

/-! # True terminal geometry, widths and immutable rows from the signed seed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "V" => CoverScale.sites (Cube D) (d+1)
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "header" => WorkWords.grouped V extent
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "dB" => seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
local notation3 (prettyPrint := false) "geom" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "a₀" => Boundary.seedState S G d order position copies table geom
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 "fmt" => Boundary.seedFormat G order position copies
local notation3 "source" => plan.frozenStart G order position σ

/-- The same admissible physical leaf chosen by the geometry execution.
The new public record and width wires use precisely its geometry inputs. -/
noncomputable def frozenLeaf :
    Admissible (Boundary.Good (S:=S) (start:=d+1) («w»:=w) (shape:=boundaryShape S (d+1))
      (bits:=fun _ : Fin tiles => extent) (boundaryBudget S mass)) 0 :=
  ⟨a₀,((plan.execute G order position σ).choose_spec.2.2 W tag sites edges ports table x).choose⟩

local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

/-- Full expanded cap of the genuine seeded programs bounds the public-history
width loads, including all true copy slabs at the original tile. -/
theorem frozenLeaf_bankCap : SiteCap (a₀).route (old₀).bankFields true mass := by
  have expanded := ((plan.execute G order position σ).choose_spec.2.2 W tag sites edges ports table x).choose_spec.2.1
  exact Boundary.seedBirthPrograms_bankCap S order position W tag sites edges ports table geom dB expanded

/-- The schedule's actual grouped port rectangle uses the same tile numbers
as the physical seed, even when its cardinality proof casts the finite type. -/
theorem frozenLeaf_ports : (PortTable.mk _ key header).Widths (fun _ : Fin tiles => extent) w ∧
    (header).Reads (a₀).pack.layout (a₀).rows.site key := by
  have allKeys : ∀ i : Fin V, i ∈ Set.range key := fun i => (finCongr (seedPortCount (D:=D) d)).surjective i
  have reads := WorkWords.seed_header_reads S G order position table geom
  have fits := WorkWords.seed_widths S plan
  exact ⟨⟨fun _ => rfl,fun i hi => (hi (allKeys i)).elim,fun i => fits.fit ((finCongr (seedPortCount (D:=D) d)).symm i)⟩,
    ⟨fun a => reads.attach a,fun _ => rfl,fun i hi => (hi (allKeys i)).elim⟩⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedOriginalBankCapacity

/-! # The complete original-description interval inside an actually selected signed cell bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Epoch TeamScales Packing DeckGrid Inherited Filter ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The actual stride pays for the supplied lanes, the signed report gap and
all one-copy original descriptions. The estimate is uniform over the later
choice of owner map, so also applies to the specific reached cells. -/
theorem JointSchedule.eventually_signed_original_bank (b : JointSchedule s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let T := epochs s.τ n
      let axes := Fintype.card (Cube D)
      let tiles := GridHosts.tileCount axes d
      let J := (epochCopies S)^T*tiles
      let B₀ := initialMass (D:=D) n r d (width n s.α) header
      let cap := 15*(S.publicProgramFactor^T*B₀)
      let bytes := seedDescriptionWidth n r axes d (header*logWidth r n)
        (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
      ∀ {C : ℕ} (owner : Fin J → Fin C) (c : Fin C) (gap supplied : ℕ),
        gap ≤ n^2 → supplied ≤ cap →
          supplied+gap+(∑ j, if owner j=c then bytes else 0) ≤ 3*(r*n)^2+1 := by
  filter_upwards [b.eventually_programSeedStorage header,b.eventually_lengths 0,eventually_ge_atTop 15] with n stored geom hn
  intro r d T axes tiles J B₀ cap bytes C owner c gap supplied hg hsup
  have pos : 1≤n := by omega
  have hr : 1≤r := stretch_one ..
  have rn : n≤r*n := Nat.le_mul_of_pos_left n hr
  have exponent : 2*(s.α:ℝ)≤1 := by linarith [s.alpha_small]
  have num : b.physical.teamsPred n+1 ≤ n := by
    exact_mod_cast geom.teams.2.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast pos) exponent).trans_eq (Real.rpow_one _))
  have teams : width n s.α * (epochCopies S)^T ≤ n := by
    rw [(b.sizes pos).1] at num
    exact num
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast pos
  have one : width n (1/5:ℝ) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have alpha : 0≤(s.α:ℝ) := by exact_mod_cast s.alpha_pos.le
  have ls : literal s.α n ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : 1-(s.α:ℝ)/3 ≤ 1)).trans_eq (Real.rpow_one _))
  have paid : J*bytes ≤ width n s.α*(epochCopies S)^T*r*(literal s.α n/2) := stored.2.2.2.2
  have tot : J*bytes ≤ (r*n)^2 := by
    calc
      _ ≤ n*r*n := paid.trans (Nat.mul_le_mul (Nat.mul_le_mul_right r teams) ((Nat.div_le_self _ _).trans ls))
      _ ≤ _ := by rw [Nat.mul_comm n r,pow_two]; exact Nat.mul_le_mul_left _ rn
  have upto : (∑ j, if owner j=c then bytes else 0) ≤ J*bytes := by
    calc
      _ ≤ ∑ _ : Fin J, bytes := Finset.sum_le_sum fun i _ => by split <;> simp
      _ = J*bytes := by simp
  have measured : 7*(S.publicProgramFactor^T*B₀) ≤ width n (1/5:ℝ) := stored.2.1
  have bb : S.publicProgramFactor^T*B₀ ≤ n := by omega
  have leak : supplied ≤ (r*n)^2 := hsup.trans <| (Nat.mul_le_mul (hn.trans rn) (bb.trans rn)).trans_eq (pow_two _).symm
  exact (Nat.add_le_add (Nat.add_le_add leak (hg.trans (Nat.pow_le_pow_left rn 2))) (upto.trans tot)).trans (by omega)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryChosenReceipt

/-! # The original private tape at its emitted address on the fixed interpreter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Transmission RoutingISA.Pins
open CellSparse Packet CellPacketGeometry.History Packing Packing.Inherited Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical CellPacketGeometry.History.Native

section
variable {pc reg k routines R r w a d link n e : ℕ}
variable (program : UniversalMachine.Program) (P : TeamOpcode.Program pc reg k routines)
variable (S : SiteData R r reg k w a) (D : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool) (fit : fitsWith program reg k r w a R link n e)
variable (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
variable (wire : Routing.WireLayout (R+1) r link) (pp lp : ℕ → ℕ × ℕ)
variable (owner : ℕ → Fin (R+1)) (origin stride : ℕ) (H : Fin (R+1) → TeamHistory w)
variable (ib hb sb : Fin (R+1) → ℕ)

local notation "start" => freeStartWith program r k reg w n
local notation "sites" => S.joint D start pack boot geom bootBits geomBits strings
local notation "wired" => wiringWith program P sites d link n e fit
local notation "PL" => fun u => Wiring.pinLayout (wired) u (ib u) (hb u) (sb u)
local notation "Transfer" => ReturnedDelivery (wired) pin ext wire D pp lp owner origin stride H PL

/-- A protected private row is copied from the installed source literal on its
actual local or remote route. The unused head of that literal is unconstrained. -/
theorem joint_private_received_of_row (delivery : Transfer)
    (literal : ∀ (u : Fin (R+1)) (p : Fin r),
      ((wired).processorFields u pin ext (ib u) (hb u) (sb u)).literal p =
        List.ofFn (fun i : Fin D.literal => D.literalBit (wired).literalHead strings u p i))
    (teams : D.teams = R+1) (tail : 0 < D.literal/2) (short : D.description ≤ D.literal/2)
    (capacity : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (entry : Fin D.entries) (b : Fin D.description) :
    (H (owner (pp entry).1)).history.val.2.2 (origin+(pp entry).1*stride+(pp entry).2+b.val) =
      Fin.ofNat _ (strings entry b).toNat := by
  obtain ⟨row,mem,j,hj,field,team,proc,off,hc,hs,bit⟩ :=
    D.private_literal_row pp lp (wired).literalHead strings entry b delivery.positive tail short capacity
  let u : Fin (R+1) := ⟨row.team,teams ▸ team⟩
  have count : D.processors = r := (delivery.dimensions u).1
  let p : Fin r := ⟨row.processor,count ▸ proc⟩
  let o : Fin (PL u).literal := ⟨row.offset+j,(delivery.dimensions u).2 ▸ off⟩
  have read := (delivery.receipt row mem j hj u rfl).read
  have src := (delivery.loaded u).literal p o
  change (H u).initial (row.processor*(PL u).stride+(row.offset+j)) =
    TeamTapeInputEmit.headerWord w (((wired).processorFields u pin ext (ib u) (hb u) (sb u)).literal p) (row.offset+j) at src
  have lit := literal u p
  rw [lit] at src
  have source : row.sourceBase (PL u)+j = row.processor*(PL u).stride+(row.offset+j) := by
    rw [Packing.Directory.Row.sourceBase,ite_eq_left field,Nat.add_assoc]
  rw [source] at read
  have exactBit : TeamTapeInputEmit.headerWord w
      (List.ofFn (fun x : Fin D.literal => D.literalBit (wired).literalHead strings u p x)) (row.offset+j) =
        Fin.ofNat _ (strings entry b).toNat := by
    simp [TeamTapeInputEmit.headerWord,off,u,p,bit]
  have result := read.trans (src.trans exactBit)
  rw [hc,Nat.add_assoc (origin+(pp entry).1*stride),hs,← Nat.add_assoc (origin+(pp entry).1*stride)] at result
  exact result


/-- Every bit of the installed one-copy site description, including its
tally suffix, is present at the actual receiver of this fixed processor
program. The sorter, packet prefix and literal offset belong to that same
program. -/
theorem joint_private_received_with (delivery : Transfer) (room : JointRoom D start a boot geom)
    (teams : D.teams = R+1) (tail : 0 < D.literal/2) (short : D.description ≤ D.literal/2)
    (capacity : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (entry : Fin D.entries) (b : Fin D.description) :
    (H (owner (pp entry).1)).history.val.2.2 (origin+(pp entry).1*stride+(pp entry).2+b.val) =
      Fin.ofNat _ (strings entry b).toNat := by
  exact joint_private_received_of_row program P S D pack boot geom bootBits geomBits strings fit
    pin ext wire pp lp owner origin stride H ib hb sb delivery (fun u p =>
      joint_literal_with program P S D pack boot geom bootBits geomBits strings fit u pin ext (ib u) (hb u) (sb u) room p)
    teams tail short capacity entry b

end

section
variable {pc reg k routines g R r w a d link n e : ℕ}
variable (program : UniversalMachine.Program) (P : TeamOpcode.Program pc reg k routines)
variable (S : SiteData R r reg k w a) (dir : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (strings : Fin dir.entries → Fin dir.description → Bool)
variable (fit : fitsWith program reg k r w a R link n e) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
variable (wire : Routing.WireLayout (R+1) r link) (lp : ℕ → ℕ × ℕ) (team : ℕ → Fin (R+1))
variable (arena stride : ℕ) (H : Fin (R+1) → TeamHistory w) (ib hb sb : Fin (R+1) → ℕ)

local notation "start" => freeStartWith program r k reg w n
local notation3 "wired" => wiringWith program P (S.joint dir start pack boot geom bootBits geomBits strings) d link n e fit
local notation3 "PL" => fun u => Wiring.pinLayout (wired) u (ib u) (hb u) (sb u)

variable {D sites edges ports C levels ownerBits L : ℕ} {Port σ O : Type} [Fintype Port] [Fintype σ] {bits : Port → ℕ}
    (N : Network D Port bits) (cell : N.Site → Fin C) (state : N.Site → Site)
    (sid : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin edges) (portID : Port ↪ Fin ports)
    (F : Fields sites edges ports C levels ownerBits w σ) (x : σ → Bool)
    (physical : Represents N cell (fun v => (state v).size) sid edgeID portID F x)
    (codes : ∀ c, (F.cells c).val=c.val)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^w)
    (boxes : Fin sites → List (Source.Box O)) (entry : Fin dir.entries → Fin sites)
    (host : Fin dir.entries → N.Site) (hosts : ∀ i, entry i=sid (host i))
    (live : Fin L → Port) (frame origin gap digits : ℕ) (before placed : ℕ → ℕ)

local notation3 "l" => RoutingOutputs.privateLayout frame origin edges C dir.entries dir.description gap
local notation3 "pp" => Packing.Directory.ISA.placement placed (l).raw

include physical codes sizeFit hosts in
/-- Every charged original bit is delivered at the address selected by the
actual public pointer circuit, on this exact receiving team. These are the
original factor bytes and report sidecar even when the ensuing private
validator has zero value. -/
theorem chosen_descriptor_bits (geo : RoutingOutputs.Image F (sid ∘ host) (portID ∘ live) x origin before)
    (image : (l).Image before dir.entries placed) (placedFit : (l).Fits w before)
    (delivery : ReturnedDelivery (wired) pin ext wire dir (pp) lp team arena stride H PL)
    (jointRoom : JointRoom dir start a boot geom) (teams : dir.teams=R+1)
    (tail : 0 < dir.literal/2) (short : dir.description ≤ dir.literal/2)
    (volume : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    (j : Fin dir.entries)
    (address : opaquePointer (fun c => arena+c*stride) (fun c => before ((l).supplied+c)) ((l).owner before)
      gap dir.description j < 2^w) (b : Fin dir.description) :
    (readings (H (team (cell (host j)).val)).history.val.2.2)
      ((ParseBatchSort.value fun t => (SignedFields.frame F boxes entry arena stride gap dir.description g digits).eval
        x (.inr j,t))+b.val) = (strings j b).toNat := by
  have facts := geo.placed N cell (fun v => (state v).size) sid edgeID portID F physical codes sizeFit host live origin before
  have owns : (l).owner before j.val = (cell (host j)).val := by
    simpa only [RoutingOutputs.privateLayout,PrivatePlacement.Layout.owner,Packing.Directory.ISA.placement,
      Nat.mul_comm j.val 2] using congrArg Prod.fst (facts.1 j)
  rw [SignedFields.pointer_opaque F N cell (fun v => (state v).size) sid edgeID portID physical codes sizeFit
    boxes entry host hosts live frame origin arena stride gap dir.description before g digits geo placedFit j address]
  have coords := opaquePlacement (l) image placedFit j
  change (pp) j = _ at coords
  have received := joint_private_received_with program P S dir pack boot geom bootBits geomBits strings fit pin ext wire
    (pp) lp team arena stride H ib hb sb delivery jointRoom teams tail short volume j b
  have stored := congrArg Fin.val received
  rw [Fin.val_ofNat,Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le
    (Nat.one_lt_pow delivery.word.ne' (by decide : 1 < 2)))] at stored
  have owner : ((pp) j.val).1 = (cell (host j)).val := (congrArg Prod.fst coords).trans owns
  rw [owner] at stored
  simpa only [coords,owns,opaquePointer,readings,show (l).gap=gap from rfl,
    show (l).desc=dir.description from rfl,Nat.add_assoc] using stored

end
end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end
