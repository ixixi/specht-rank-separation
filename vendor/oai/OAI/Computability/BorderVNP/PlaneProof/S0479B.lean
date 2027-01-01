module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0343
public import OAI.Computability.BorderVNP.PlaneProof.S0472B
public import OAI.Computability.BorderVNP.PlaneProof.S0452
public import OAI.Computability.BorderVNP.PlaneProof.S0208
public import OAI.Computability.BorderVNP.PlaneProof.S0238
public import OAI.Computability.BorderVNP.PlaneProof.S0357
public import OAI.Computability.BorderVNP.PlaneProof.S0439B
public import OAI.Computability.BorderVNP.PlaneProof.S0433

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalSewnRoster

/-! # The actual appended sewing interval rows in the public chronological tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open CellPacketGeometry.History PackedHistoryCircuit.Normalized.SelectedSchedule Shortening.PublicCapacity
open scoped BigOperators

namespace Sewn

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0343 (tags count)

/-- Each of the two row shapes contributes once at each allocated interval
ordinal, irrespective of which physical owner is active. -/
theorem schema_scalar_volume (n w : ℕ) :
    (schema n w).rows.length + tagWords (schema n w) = 17*n := by
  have fields (xs : List (Fin n)) :
      (((xs.flatMap fun i => [(i,false),(i,true)]).map fun r => ((schema n w).tags r).length).sum) =
        15*xs.length := by
    induction xs with
    | nil => simp
    | cons i tail ih =>
      change 6+ (9+(((tail.flatMap fun i => [(i,false),(i,true)]).map fun r => ((schema n w).tags r).length).sum)) =
        15*(tail.length+1)
      omega
  have h := fields (List.finRange n)
  simp only [List.length_finRange] at h
  have rows : (schema n w).rows.length = 2*n := by
    simp [schema,List.length_flatMap,Nat.mul_comm]
  unfold tagWords
  rw [rows]
  change 2*n+(((List.finRange n).flatMap fun i => [(i,false),(i,true)]).map fun r => ((schema n w).tags r).length).sum =
    17*n
  omega

end Sewn

namespace ProgramSchemas

open Crossing Cover Epoch DeckGrid PackedHistoryCircuit PackedHistoryCircuit.Normalized
open Diagonal Diagonal.ExternalSew TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Both true sparse schemas consumed by the signed and field packet join:
the complete chosen history followed by its sewn endpoint intervals, then
the final absolute binding rows. The constant is uniform in processor count,
degree of padding and every realized public or private input branch. -/
theorem eventually_sewn_roster {a x : ℕ} (scale : EpochScales S a x) (H : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let depth := start-1
      let T := epochs scale.τ n
      let w := 60*logWidth r n
      ∀ {qe qa : ℕ} (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) depth) ≃ (Fin (Fintype.card (Cube D)) → Deck (depth+2)))
        (position : (Fin (Fintype.card (Cube D)) → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (channels : ((Fin (Fintype.card (Cube D)) → Deck (depth+2)) × Direction (Fintype.card (Cube D))) ↪ Fin qe)
        (groups : Fin (GridHosts.tileCount (Fintype.card (Cube D)) depth) ↪ Fin qa) (copies holes : ℕ),
        holes ≤ H*GridHosts.tileCount (Fintype.card (Cube D)) depth → ∀ cells original live : ℕ,
        let base := Format.bottom (Seed.rows n r order position channels groups copies) holes w
        let G := epoch S start w base T
        let shape := boundaryShape S start T
        let F := G.schema.append (Sewn.schema (2*shape.edges+6*live) w)
        let L := FinalTies.tieSchema (shape.edges+4*live) live w
        F.rows.length+tagWords F+L.rows.length+tagWords L ≤
          C*routingRows shape cells original live*(logWidth r n)^2 := by
  obtain ⟨C,accepted⟩ := eventually_seed_roster S scale H
  refine ⟨C+17,?_⟩
  filter_upwards [accepted,eventually_ge_atTop 1] with n fit hn
  intro r hr start depth T w qe qa order position channels groups copies holes h cells original live base G shape F L
  let R := routingRows shape cells original live
  have prior := fit r hr order position channels groups copies holes h cells original live
  change G.schema.rows.length+tagWords G.schema+L.rows.length+tagWords L+_+_ ≤ C*R*(logWidth r n)^2 at prior
  have slots : 2*shape.edges+6*live ≤ R := by unfold R routingRows CellAddressCircuit.count; omega
  have sew := Sewn.schema_scalar_volume (2*shape.edges+6*live) w
  have pow : 1≤(logWidth r n)^2 := Nat.succ_le_of_lt (pow_pos (GeometryAdviceRate.indexWidths hr hn).1 _)
  have newCap := Nat.mul_le_mul_left 17 (slots.trans (Nat.le_mul_of_pos_right R pow))
  dsimp only [F]
  rw [Schema.append_length,Schema.append_words]
  change _ ≤ (C+17)*R*(logWidth r n)^2
  have bound : (C+17)*R*(logWidth r n)^2 = C*R*(logWidth r n)^2+17*(R*(logWidth r n)^2) := by ring
  rw [bound]
  omega

end ProgramSchemas
end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPhysicalGeometryComponents

/-! # Paying for the true sparse terminal emitter on the augmented geometry history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork GeometryAdviceRate
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
variable {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}


/-- The total Boolean circuit and output width from the charged history and
the additional terminal emitter. The reserved profile is exactly the floor
of the geometry budget, independent of the current branch. -/
theorem geometry_size_of_components {n r hist active emit o field mult rows degree U : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r)
    (paid : ((mult*hist+active:ℕ):ℝ) ≤ r*(n:ℝ)^(92/100:ℝ))
    (rowFit : (rows:ℝ) ≤ r*(n:ℝ)^(92/100:ℝ))
    (cost : hist+emit+o*field ≤ mult*hist+U*rows*(logWidth r n)^degree) :
    let reserve := SeedPlan.profileReserve r n
    ((hist+emit+3*(reserve-active)+3+reserve+o*field:ℕ):ℝ) ≤
      ((U:ℝ)+8)*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^degree := by
  intro reserve
  let Z := (r:ℝ)*(n:ℝ)^(92/100:ℝ)
  let L := logWidth r n
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have zpos : 1 ≤ Z := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hr) (Real.one_le_rpow one (by norm_num))
  have logs : 1 ≤ (L:ℝ)^degree := one_le_pow₀ (by exact_mod_cast (indexWidths hr hn).1)
  have reserveFit : (reserve:ℝ) ≤ Z := Nat.floor_le (by positivity)
  have padding : ((reserve-active:ℕ):ℝ) ≤ Z := ((Nat.cast_le (α := ℝ)).mpr (Nat.sub_le reserve active)).trans reserveFit
  have gates : ((hist+emit+o*field:ℕ):ℝ) ≤ Z + U*Z*(L:ℝ)^degree := by
    apply ((Nat.cast_le (α := ℝ)).mpr cost).trans
    rw [Nat.cast_add,Nat.cast_mul (U*rows),Nat.cast_mul U,Nat.cast_pow]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rowFit (Nat.cast_nonneg U)) (by positivity))
    exact ((Nat.cast_le (α := ℝ)).mpr (Nat.le_add_right (mult*hist) active)).trans paid
  have zlog : Z ≤ Z*(L:ℝ)^degree := le_mul_of_one_le_right (zero_le_one.trans zpos) logs
  rw [mul_assoc ((U:ℝ)+8) (r:ℝ) ((n:ℝ)^(92/100:ℝ))]
  change _ ≤ ((U:ℝ)+8)*Z*(L:ℝ)^degree
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at gates ⊢
  nlinarith only [gates,padding,reserveFit,zpos,zlog]

/-- Combine the charged augmented history, the reserved profile and the terminal
routing-row polynomial on the same actual branch. A public projection charged
to the history can occur in the emitter through the fixed multiplier Q. -/
theorem JointSchedule.eventually_geometry_component_charge
    (b : JointSchedule.{u} s (E+1) dlog Q A B j) (degree U : ℕ) (power : degree+(E+2) ≤ dlog) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let w := b.physical.word n
      let R := b.physical.teamsPred n+1
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let t := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start t)
      let J := (epochCopies S)^t*V
      let rows := routingRows (boundary S start t) cells J (R*V)
      let reserve := SeedPlan.profileReserve r n
      ∀ {X Y P : Type*} [Fintype X] [Fintype Y] [Fintype P] {active o field mult : ℕ}
        (history : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ reserve)
        (emit : Frame ((X ⊕ Fin reserve) ⊕ P) (Fin o × Fin field)) (x : X → Bool),
        1 ≤ field → ((mult*history.size+active:ℕ):ℝ) ≤ r*(n:ℝ)^(92/100:ℝ) →
        history.size+emit.size+o*field ≤ mult*history.size+U*rows*(logWidth r n)^degree →
        let g := (geometryTable history order fit emit x).size
        let bits := packetWords g reserve o field*w
        (GeometryAdviceRate.ticks g reserve o field w+bits+reserve+deliveryScanTicks J R V:ℕ) <
          (r:ℝ)*(n:ℝ)^(93/100:ℝ) ∧
          GeometryAdviceRate.ticks g reserve o field w+bits ≤ r*TeamScales.width n (95/100:ℝ) := by
  filter_upwards [b.eventually_geometry_reconstruction_charge degree power (U+8) (by positivity),
    eventually_compiled_dimensions S s,eventually_ge_atTop 1] with n clock dimensions hn
  intro r w R start V t cells J rows reserve X Y P _ _ _ active o field mult hist ord fit emit x fieldPos paid cost g bits
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr := stretch_one b.ρ n
  have rr := (dimensions r hr).2.1
  have count := (b.sizes hn).1
  change R = TeamScales.teams s.α s.τ (S.fanIn^S.rounds) n at count
  rw [← count] at rr
  have rowFit : (rows:ℝ) ≤ r*(n:ℝ)^(92/100:ℝ) := rr.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le one (by norm_num)) (Nat.cast_nonneg r))
  exact clock hist ord fit emit x fieldPos (geometry_size_of_components hn hr paid rowFit cost)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedProfilePlacement

/-! # The signed profile's two physical stripes and its reserved geometry addresses

The signed reference is already carried in the single distributed reference bit.
The optional first stripe therefore has zero width. The second stripe stores the
whole reserved geometry table. Its inputs, outputs and resulting native memory
use the same allocation, after the seven-word demand rows on the true bottom grid.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA GeometryAdvice GeometryAdviceRate
open TeamContraction TeamContraction.ProcessorSlots VPVNP
open scoped Classical BorderVNP.Epoch.Cube

/-- The signed reference reader uses the dedicated one-bit field per processor. -/
def signedBootStripe (start : ℕ) : Stripe := ⟨start,0,0,0⟩

universe u
variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra}

set_option maxHeartbeats 1200000 in
/-- At a single threshold, every paid reserved table occupies the correct second
stripe and has an addressable end sentinel. The directory has exactly one row
per expanded leaf and initial tile, two true input fields and the selected
cover block width. All supplied gate numbers may already include padding. -/
theorem JointSchedule.eventually_signed_profile_placement (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (power : E+2 ≤ dlog) (physical : UniversalMachine.Program) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let w := b.physical.word n
      let link := b.physical.link n
      let lit := literal s.α n
      let start := freeStartWith physical r 32 64 w n
      let free := FieldProcessor.freeWidth physical s.α 32 64 r w n
      let V := CoverScale.sites (Epoch.Cube D) (CoverScale.initialDepth (Epoch.Cube D) r n)
      let entries := (epochCopies S)^epochs s.τ n*V
      ∀ (desc len copied reserve gates outputs bits : ℕ), (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) → copied ≤ r →
        1 ≤ bits → packetWords gates reserve outputs bits*w ≤ r*width n (95/100:ℝ) →
        let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
        let arena : StartupArena := ⟨R+1,r,lit,link,len,copied⟩
        let fresh := arena.next+7*dir.candidates
        let ell := stripeWidth (packetWords gates reserve outputs bits*w) r
        JointRoom dir start free (signedBootStripe start) (Allocation.stripe fresh reserve gates outputs bits (lit/4) ell) ∧
        Allocation.stop fresh reserve gates outputs bits w < 2^w := by
  filter_upwards [b.eventually_geometry_literal_stripe power physical 32 64,
    b.eventually_cube_startup_workspace cube,b.eventually_word_capacity 2 1,eventually_ge_atTop 1]
      with n stripes space cap hn
  intro r R w link lit start free V entries desc len copied reserve gates outputs bits head hc hb cost dir arena fresh ell
  have h := stripes _ cost
  have hs : start < lit/4 := h.1
  have hu : start ≤ lit := hs.le.trans (Nat.div_le_self ..)
  have hr : 1 ≤ r := stretch_one ..
  have ha : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have exp : 1-(s.α:ℝ)/3 ≤ 1 := by linarith
  have litBound : lit ≤ n := Nat.floor_le_of_le (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ)) exp)
  have cell := space dir len copied (r*n) reserve gates outputs bits head hc (Nat.mul_pos hr hn)
    (Nat.mul_le_mul_left _ litBound) le_rfl rfl rfl rfl (by exact Nat.le_refl 2) rfl rfl hb cost
  have bound : 2*(r*n+1)^1 < 2^w := cap.2.2.1
  refine ⟨⟨?_,le_rfl,hs.le,?_⟩,?_⟩
  · change start+(lit-start) = lit
    omega
  · exact h.2.2.2
  · have address : 2*r*n < 2^w := by
      rw [Nat.mul_assoc]
      simpa only [pow_one] using (Nat.mul_le_mul_left 2 (Nat.le_succ (r*n))).trans_lt (by simpa only [pow_one] using bound)
    exact cell.2.1.trans_lt address

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomStartup

/-! # Fitting the signed arena from the actual startup fields and geometry packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena BorderVNP.Cube
open TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {F : Type*} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ}

/-- The real length-only startup, physical processor slots, and public
geometry packet bound give the signed allocation directly. The final
address bound and the common scalar ceiling precede every chart and
terminal execution. -/
theorem JointSchedule.eventually_signed_from_startup {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k headerFactor : ℕ) :
    ∃ C power : ℕ, ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let W := b.physical.word n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      let bundles := (epochCopies S)^T*V
      let axes := Fintype.card (Epoch.Cube D)
      let marked := DeckGrid.seedSiteCapacity n r axes (start-1)
      let body := BottomGridBank.bodyBudget (DeckGrid.seedBoxCapacity n r axes (start-1) (Fintype.card (DeckGrid.Direction axes)))
      let lim := f (adviceScale b.σ b.ρ n)
      let pin := lim+6
      Nonempty (SeedPlan S n r (start-1) T (width n s.α) headerFactor Q) →
      ∀ (dir : Directory.Layout) (len copied slots profile program outputs codeWidth : ℕ),
        (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) → copied ≤ r → 0<slots → r*literal s.α n ≤ slots →
        slots ≤ r*n → dir.teams=R → dir.processors=r → dir.entries=bundles → dir.fields≤2 →
        dir.block=blockWidth slots V → dir.literal=literal s.α n → 1≤codeWidth →
        GeometryAdviceRate.packetWords program profile outputs codeWidth*W ≤ r*width n (95/100:ℝ) →
        let initial : StartupArena := ⟨R,r,literal s.α n,b.physical.link n,len,copied⟩
        let base := GeometryAdvice.Allocation.stop (initial.next+7*dir.candidates) profile program outputs codeWidth W
        let p := selectedSizes base symbols X cells cables dir.candidates R r n profile
        let arena := p.selected cube.pred cube.b cube.h cube.copies cube.width
        ∀ (id : TableEntry arena.n arena.b arena.h arena.K arena.s → ℕ) (geometry : GeometryDirectories)
          {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
          {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
          [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
          (reader : ChosenReader chart R r W W W pin),
          reader.charge≤c*(lim+1)^k →
          let par := pairedTableParameters (l+1) size
          let expBits := Nat.clog 2 (r*(2*l+1)+1)
          let labels := Fintype.card (G.Entry ⊕ ι)
          let query := Fintype.card (Board.Physical par pin W (G.Entry ⊕ ι))
          let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
          let params := physicalParameters arena geometry n bundles marked par expBits labels W
            (headerFactor*logWidth r n) body
          let task : SignedTaskArena.Layout := ⟨arena,id,params⟩
          let envelope := C*(r*n+1)^power
          p.Le envelope ∧ task.ScalarRoom W query guesses reader.gates envelope ∧
            task.endAddress W query guesses reader.gates < 2^W := by
  obtain ⟨C,power,physical⟩ := b.eventually_signed_physical_room (aux:=aux) (q:=q) cube f hf c k headerFactor
  refine ⟨C,power,?_⟩
  filter_upwards [physical,b.eventually_cube_startup_workspace cube] with n selected workspace
  intro l eqn r R W X symbols start V T cells cables bundles axes marked body lim pin seed
    dir len copied slots profile program outputs codeWidth lenFit copiedFit positive enough slotBound
    teams processors entries fields block literals widthFit packet initial base p arena id dirs size ord
    common chart prime alg reader charge
  have ready := workspace dir len copied slots profile program outputs codeWidth lenFit copiedFit positive
    enough slotBound teams processors entries fields block literals widthFit packet
  exact selected l eqn seed dir initial.next profile program outputs codeWidth ready.2.1 id dirs chart reader charge

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallySignedFinish

/-! # The linked signed evaluator's actual post-cell execution and subtotal check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyAllocation DiagonalTallyMaterialize
open DiagonalTallyCellReports
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0079 (seq_assoc)

/-- The linked evaluator finishes the exact cube selection and operand program, then
runs the aligned subtotal calculation, with the same trace and final RAM state. -/
theorem signedFinish_split {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt} :
    Runs pub mac (Evaluator.finishExpansion Evaluator.signedOccurrences) s m es t mt ↔
      Runs pub mac (.seq (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
        alignedAllocateAndEvaluate) s m es t mt := by
  let sel := [DiagonalTallyPacketEmit.producePacketIDs,DiagonalTallyCubeSuffix.appendCubeOperands]
  let work := [alignTallies,allocateTallies,prepareTallies]
  have split {x mx ys y my} :
      Runs pub mac Evaluator.signedOccurrences x mx ys y my ↔
        Runs pub mac (.seq (.block sel) (.block work)) x mx ys y my :=
    Runs.block_append_iff (a:=sel) (b:=work) (by decide) (by decide)
  change Runs pub mac (.seq Evaluator.signedOccurrences complete) s m es t mt ↔
    Runs pub mac (.seq (.block sel) alignedAllocateAndEvaluate) s m es t mt
  conv_lhs => rw [Runs.seq_iff]; simp only [split,← Runs.seq_iff]
  rw [← seq_assoc]
  simp only [Runs.seq_iff,alignedAllocateAndEvaluate_iff_finish,Evaluator.finishExpansion,work,Code.block]

/-- Length-only scalar seed prior to the lookup and suffix program. Their native
frame-35 update supplies the remaining realized count. -/
structure SelectedSeed {w : ℕ} (post : AfterTasks) (pub : Arg → Word w) (m : Memory w)
    (raw dim teams team width : ℕ) : Prop where
  /-- Physical dimension and static local-bank endpoint. -/
  dimensions : (m ((pub 0).val+33)).val=dim ∧ (m ((pub 0).val+34)).val=post.localBase
  /-- The common raw fields and native team word. -/
  common : (m ((pub 0).val+36)).val=raw ∧ (m ((pub 0).val+38)).val=teams ∧
    (m ((pub 0).val+39)).val=team ∧ (m ((pub 0).val+40)).val=width
  /-- Physical descriptor pointer and the uniform machine word width. -/
  words : (m ((pub 0).val+44)).val=post.descriptors ∧ (m ((pub 0).val+101)).val=w

/-- Build the actual allocator inputs at the end of selected cube ID generation and
operand writing, with every common bit retained from the physically supplied old
tape and every fresh-bank inequality derived from the fixed reservation. -/
theorem SelectedSeed.alignedInput {w : ℕ} (post : AfterTasks) (pub : Arg → Word w) (m mt : Memory w)
    (raw dim teams team width : ℕ) (os : List Operand) (xs : List (List Bool))
    (seed : SelectedSeed post pub m raw dim teams team width)
    (preserved : ∀ k,k<post.start → k≠(pub 0).val+35 → mt k=m k)
    (frame : (pub 0).val+101<post.start) (rawLo : (pub 0).val+45 ≤ raw)
    (rawHi : raw+(teams*dim)*width ≤ post.start)
    (room : post.localBase+dim+teams*dim+dim+dim+1+dim*w<2^w)
    (validTeam : team<teams) (fitTeams : teams<2^w) (widthFit : width ≤ w) (wpos : 0<w)
    (operands : supplied mt post.fresh post.descriptors os) (count : (mt ((pub 0).val+35)).val=os.length)
    (capacity : os.length ≤ post.bound.operands)
    (separated : ∀ k, operandReads post.descriptors os k → outsidePointers (pub 0).val k ∧ k≠(pub 0).val+34)
    (coords : ∀ o∈os,o.pair.1<dim)
    (sums : ∀ c<dim,(post.arenaFor os.length raw dim teams team width).localRow os c<2^w)
    (rawData : DiagonalTallyBits.WordsAt m raw xs) (length : xs.length=teams*dim) (sizes : ∀ b∈xs,b.length=width) :
    AlignedAllocationInput (post.arenaFor os.length raw dim teams team width) pub mt os xs post.descriptors := by
  have read (i : ℕ) (lo : i ≤ 101) (ne : i≠35) : mt ((pub 0).val+i)=m ((pub 0).val+i) :=
    preserved _ (by omega) (by omega)
  have before : post.start ≤ post.fresh := by
    rw [post.footprint]; omega
  have localBefore : post.fresh ≤ post.localBase := Nat.le_add_right ..
  have fit := post.arena_fits (frame:=(pub 0).val) (raw:=raw) (dim:=dim) (teams:=teams) (team:=team) (width:=width) (w:=w) capacity (by omega) (by omega) room validTeam fitTeams widthFit wpos
  refine ⟨post.aligned_seed pub mt raw dim teams team width os.length capacity ?_ ?_ count ?_ ?_ ?_ ?_ ?_ ?_,
    fit,by omega,supplied_mono _ (post.arena_lower capacity raw dim teams team width) _ _ operands,
    separated,?_,rfl,coords,sums,?_,length,sizes⟩
  · rw [read 33 (by decide) (by decide)]; exact seed.dimensions.1
  · rw [read 34 (by decide) (by decide)]; exact seed.dimensions.2
  · rw [read 36 (by decide) (by decide)]; exact seed.common.1
  · rw [read 38 (by decide) (by decide)]; exact seed.common.2.1
  · rw [read 39 (by decide) (by decide)]; exact seed.common.2.2.1
  · rw [read 40 (by decide) (by decide)]; exact seed.common.2.2.2
  · rw [read 44 (by decide) (by decide)]; exact seed.words.1
  · rw [read 101 (by decide) (by decide)]; exact seed.words.2
  · intro k lo _
    change raw ≤ k at lo
    unfold outsidePointers
    omega
  · apply DiagonalTallyBits.words_congr _ _ raw width _ rawData sizes
    intro k lo hi
    rw [length] at hi
    exact preserved k (by omega) (by omega)

/-- Every accepting linked native suffix verifies the actual row, even if the
common-claim tape was chosen arbitrarily. The initial selected-operand run is
unique on its original physical memory and contains no private guesses. -/
theorem signedFinish_sound {w : ℕ} (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s u : Bank w) (m mu : Memory w) (earlier : List (TeamRAM.Event w)) (os : List Operand) (xs : List (List Bool))
    (p : ℕ) (prepared : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      s m earlier u mu) (input : AlignedAllocationInput a pub mu os xs p)
    {es t mt} (run : Runs pub mac (Evaluator.finishExpansion Evaluator.signedOccurrences) s m es t mt) :
    ∀ c<a.dim,word w (a.localRow os c)=claimWord a.frame xs a.team c := by
  obtain ⟨v,mv,_,_,_,ids,tail⟩ := Runs.seq_iff.mp (signedFinish_split.mp run)
  obtain ⟨_,rfl,rfl⟩ := ids.unique_of_deterministic (by decide) prepared
  exact alignedAllocateAndEvaluate_sound a pub mac _ _ os xs p input tail

/-- Conversely, the true broadcast produces every bit of the summed natural row at
the fixed physical query location in the evaluator's linked program. -/
theorem signedFinish_runs {w : ℕ} (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s u : Bank w) (m mu : Memory w) (earlier : List (TeamRAM.Event w)) (os : List Operand) (p budget : ℕ)
    (rows : Fin a.teams → Fin a.dim → ℕ)
    (prepared : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      s m earlier u mu) (cost : traceCost earlier ≤ budget) (input : AlignedAllocationInput a pub mu os (broadcast a.width rows) p)
    (localCounts : ∀ c, a.localRow os c.val=rows ⟨a.team,input.fit.team⟩ c)
    (rowFit : ∀ i c,rows i c<2^a.width) (sumFit : ∀ c, ∑ i, rows i c<2^w) :
    ∃ es t mt,Runs pub mac (Evaluator.finishExpansion Evaluator.signedOccurrences) s m es t mt ∧
      traceCost es ≤ budget+(alignTallies.slots+allocateTallies.slots+a.work w os) ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin a.dim,∀ j<w,mt ((a.bitFrame w).dst+(c.val*w+j))=word w (((∑ i,rows i c).testBit j).toNat) := by
  obtain ⟨last,t,mt,run,clock,_,output⟩ := alignedAllocateAndEvaluate_natural_runs a pub mac u mu os p rows
    input.seed input.fit input.frameFit input.operands input.operandsDisjoint input.broadcastDisjoint input.count input.coords
    input.raw localCounts rowFit sumFit
  have full := signedFinish_split.mpr (prepared.seq run)
  refine ⟨_,t,mt,full,?_,ordinary_run (by decide) full,output⟩
  rw [show traceCost (earlier++last)=traceCost earlier+traceCost last from VPVNP.RAMBuckets.cost_append ..]
  exact Nat.add_le_add cost clock

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end
