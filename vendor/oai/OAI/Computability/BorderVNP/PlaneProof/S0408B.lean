module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0360
public import OAI.Computability.BorderVNP.PlaneProof.S0400B
public import OAI.Computability.BorderVNP.PlaneProof.S0339
public import OAI.Computability.BorderVNP.PlaneProof.S0323
public import OAI.Computability.BorderVNP.PlaneProof.S0398
public import OAI.Computability.BorderVNP.PlaneProof.S0232
public import OAI.Computability.BorderVNP.PlaneProof.S0352
public import OAI.Computability.BorderVNP.PlaneProof.S0401
public import OAI.Computability.BorderVNP.PlaneProof.S0343
public import OAI.Computability.BorderVNP.PlaneProof.S0401B
public import OAI.Computability.BorderVNP.PlaneProof.S0393
public import OAI.Computability.BorderVNP.PlaneProof.S0314

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalShape

/-! # Length-only dimensions of the terminal native geometry

The allocated arrays include the entire final product cover and every
reserved old cable and sewn exterior slot. Their dimensions depend only
on the calibrated schedule and the processor count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Cover.AddressCircuit BorderVNP.Epoch Packing Shortening Shortening.PublicCapacity Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {a x : ℕ} (scale : EpochScales S a x)

/-- All circuit sizes and numeric widths passed to the full routed-cell
word emitter on the actual final cover. Padding and empty cells are charged
for every branch before any count profile is read. -/
theorem eventually_compiled_dimensions :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let T := epochs scale.τ n
      let d := EnrichedOuter.depth S start T
      let C := CoverScale.sites (Cube D) d
      let A := teams scale.α scale.τ (S.fanIn^S.rounds) n*V
      let J := (S.fanIn^S.rounds)^T*V
      let old := boundary S start T
      let M := old.edges+4*A
      let R := routingRows old C J A
      let W := (360*Fintype.card (Cube D)+60)*logWidth r n
      C≤V ∧ (R:ℝ) ≤ r*(n:ℝ)^(91/100:ℝ) ∧ R≤r*n ∧
        keyWidth (Fintype.card (Cube D)) (d+1)≤W ∧ 60*logWidth r n≤W ∧ Nat.clog 2 R≤W ∧
        ∀ controls extra, 3*M+(RoutingOutputs.count M C J A+((C+(J+C))+(controls+extra))) ≤ 3*R+controls+extra := by
  filter_upwards [eventually_routing_rows S scale,eventually_ge_atTop 1] with n bound hn
  intro r hr start V T d C A J old M R W
  have smaller : d+1 ≤ start+1 := by dsimp only [d,EnrichedOuter.depth]; omega
  have cells : C≤V := tiles_mono (Cube D) smaller
  have rows : (R:ℝ) ≤ r*(n:ℝ)^(91/100:ℝ) := bound r hr C cells
  have small : R≤r*n := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_mul,← Real.rpow_one (n:ℝ)]
    exact rows.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1≤(n:ℝ)) (by norm_num)) (Nat.cast_nonneg r))
  have allocated : 1+CellAddressCircuit.count old.sites M A C+J+A ≤ R := le_rfl
  have inRows : C≤R := by unfold CellAddressCircuit.count at allocated; omega
  have words := TerminalCells.sorting_width (Cube D) hr hn (d:=d) inRows small
  exact ⟨cells,rows,small,words.1,words.2.1,words.2.2,fun _ _ => TerminalCells.output_count allocated⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalProgramRate

/-! # Native clock for the emitted terminal rows of the actual grid history

The selected circuit uses a linear number of row operations up to fixed
powers of the machine word. The full original grid rectangle, exterior
four-slot cable table, original and live placements, and all output bits
are charged before applying the native advice clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Packing Shortening Diagonal TeamScales Filter
open VPVNP.VerifierNetwork GeometryAdviceRate
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {a x : ℕ} (scale : EpochScales S a x)

/-- The physical geometry interpreter and its serialized advice take strictly
less than the paper's 0.93 bound. The true terminal rectangle controls the
row-dependent part, including scalar outputs and their actual bit widths.
The separately charged shared work permits a cumulative staging-width pass
through the interior history. -/
theorem eventually_terminal_program (D₁ D₂ : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ H A B : ℝ, 0≤H → 0≤A → 0≤B →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let start := CoverScale.initialDepth (Cube D) r n
      let tiles := CoverScale.sites (Cube D) start
      let T := epochs scale.τ n
      let fan := S.fanIn^S.rounds
      let live := teams scale.α scale.τ fan n*tiles
      ∀ C ≤ tiles, let R := routingRows (boundary S start T) C (fan^T*tiles) live
      ∀ {X Y V : Type} [Fintype X] [Fintype Y] [Fintype V] {active reserve o b : ℕ}
        (W shared : ℕ) (history : Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ reserve)
        (emit : Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (input : X → Bool),
        1≤b → (W:ℝ) ≤ B*(logWidth r n:ℝ)^D₂ →
        ((history.size+3*(reserve-active)+3+reserve+shared:ℕ):ℝ) ≤ H*r*(n:ℝ)^(92/100:ℝ) →
        ((emit.size+o*b:ℕ):ℝ) ≤ shared+A*R*(logWidth r n:ℝ)^D₁ →
        let table := geometryTable history order fit emit input
        ((GeometryAdviceRate.ticks table.size reserve o b W+packetWords table.size reserve o b*W:ℕ):ℝ) <
          r*(n:ℝ)^(93/100:ℝ) := by
  have hα : (93/100:ℝ)<1-(scale.α:ℝ)/3 := by linarith [scale.alpha_small]
  obtain ⟨ω,positive,clock⟩ := eventually_paper_clock D₁ D₂ hα
  refine ⟨ω,positive,fun H A B hH hA hB => ?_⟩
  filter_upwards [eventually_routing_rows S scale,clock (H+A) B (add_nonneg hH hA) hB,eventually_ge_atTop 1]
    with n rowN time hn
  intro r hr hrω start tiles T fan live C cfits R X Y V _ _ _ active reserve o b W shared history order fit emit input hb hw his rows table
  have lo := rowN r hr C cfits
  change (R:ℝ) ≤ r*(n:ℝ)^(91/100:ℝ) at lo
  have hi := lo.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ)≤n) (by norm_num : (91/100:ℝ)≤92/100)) (Nat.cast_nonneg r))
  have hL : (1:ℝ) ≤ logWidth r n := by exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1
  have one : (1:ℝ) ≤ (logWidth r n:ℝ)^D₁ := one_le_pow₀ hL
  have size : ((history.size+emit.size+3*(reserve-active)+3+reserve+o*b:ℕ):ℝ) ≤
      (H+A)*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^D₁ := by
    rw [show history.size+emit.size+3*(reserve-active)+3+reserve+o*b =
      (history.size+3*(reserve-active)+3+reserve)+(emit.size+o*b) by omega,Nat.cast_add]
    have hsum : ((history.size+3*(reserve-active)+3+reserve:ℕ):ℝ)+((emit.size+o*b:ℕ):ℝ) ≤
        H*r*(n:ℝ)^(92/100:ℝ)+A*R*(logWidth r n:ℝ)^D₁ := by
      push_cast only [Nat.cast_add] at his rows ⊢
      linarith only [his,rows]
    calc
      _ ≤ H*r*(n:ℝ)^(92/100:ℝ)+A*R*(logWidth r n:ℝ)^D₁ := hsum
      _ ≤ H*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^D₁ +
        A*((r:ℝ)*(n:ℝ)^(92/100:ℝ))*(logWidth r n:ℝ)^D₁ := add_le_add
          (le_mul_of_one_le_right (by positivity) one)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hA) (by positivity))
      _ = _ := by ring
  exact time r (history.size+emit.size+3*(reserve-active)+3) table.size reserve o b W hr hrω hb
    (exportRows_size history order fit emit input) size hw

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveHeaderRead

/-! # All common-header coordinates of a nonzero physical evaluation product -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Pins RoutingISA.Evaluator ProcessorSlots Routing
open scoped BigOperators Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
  (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)

/-- Original RAM word at a given position in the team's physical reference block. -/
noncomputable def headerReading (u : Fin (R+1)) (i : ℕ) : ℕ :=
  let f := G.transferFrame u (args u).header (args u).dst
  readings (modeMemory (w:=w) G args pin ext u) (f.addr f.partner i)

/-- Two accepted broadcasts agree at each physically reserved coordinate, through
the actual words shared by the two team input images. -/
theorem headerReading_eq {u v : Fin (R+1)} {base : ℕ} (i : ℕ)
    (fu : (G.transferFrame u (args u).header (args u).dst).Fits w base)
    (iu : i < (args u).header) (iv : i < (args v).header)
    (hu : (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w:=w) G args pin ext u)))
    (hv : (G.transferFrame v (args v).header (args v).dst).Agrees (readings (modeMemory (w:=w) G args pin ext v))) :
    headerReading (w:=w) G args pin ext u i = headerReading (w:=w) G args pin ext v i := by
  by_cases same : u=v
  · rw [same]
  let p : Fin (r*link) := ⟨i,by simpa only [BroadcastFrame.capacity,Wiring.transferFrame,Nat.mul_comm] using iu.trans_le fu.cap⟩
  let A := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
  let B := G.processorFields v pin ext (args v).ibase (args v).hbase (args v).starbase
  have shared := G.read_exterior_swap u v same pin ext _ _ _ _ _ _ (processorMemory A w) (processorMemory B w)
    (A.containsInput_initial w) (B.containsInput_initial w) p
  exact (hu v v.isLt (fun eq => same (Fin.ext eq.symm)) i iu).symm.trans
    ((congrArg Fin.val shared).trans (hv u u.isLt (fun eq => same (Fin.ext eq)) i iv))

/-- Every reference word is the bit of any chosen physical block, on the genuine
initial RAM image of the team. Hence there is one common entire bit list. -/
theorem headerReading_observed (L : WireLayout (R+1) r link) (hw : 0 < w)
    (width : ∀ u, (args u).header = L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (guard : ∀ u, (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w:=w) G args pin ext u)))
    (fixed : Block (R+1)) (u : Fin (R+1)) (i : Fin L.header) :
    headerReading (w:=w) G args pin ext u i = ((L.exteriorEquiv ext).broadcast fixed i).toNat := by
  let lo := fixed.val.1
  let hi := fixed.val.2
  have lohi : lo < hi := fixed.property
  have near := headerReading_eq G args pin ext i.val (fit u) (i.isLt.trans_eq (width u).symm)
    (i.isLt.trans_eq (width lo).symm) (guard u) (guard lo)
  let A := G.processorFields lo pin ext (args lo).ibase (args lo).hbase (args lo).starbase
  have read := G.read_message_header L lo hi lohi.ne pin ext _ _ _ (processorMemory A w) (A.containsInput_initial w) hw i
  have edge : blockOf lo hi lohi.ne = fixed := by apply Subtype.ext; simp [blockOf,lohi,lo,hi]
  rw [edge] at read
  have same := guard lo hi hi.isLt (fun eq => lohi.ne (Fin.ext eq.symm)) i.val (i.isLt.trans_eq (width lo).symm)
  exact near.trans (same.symm.trans read)

/-- All positive agreeing teams read the same observed list, beginning with the
positive tag. Every equality refers to the original physical processor RAM. -/
theorem observed_positive (L : WireLayout (R+1) r link) (hw : 0<w)
    (sizes : ∀ i, (args i).header = L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
    (guards : ∀ i, (G.transferFrame i (args i).header (args i).dst).Agrees (readings (modeMemory (w:=w) G args pin ext i)))
    (tag : modeTag (w:=w) G args pin ext 0 ≠ 0) (fixed : Block (R+1)) :
    (∀ b, (L.exteriorEquiv ext).broadcast b = (L.exteriorEquiv ext).broadcast fixed) ∧
      (JointHeader.observed L ext fixed).head? = some true ∧
      ∀ u (j : Fin L.header), headerReading (w:=w) G args pin ext u j = ((L.exteriorEquiv ext).broadcast fixed j).toNat := by
  have read := headerReading_observed G args pin ext L hw sizes base fit guards
  have room := (fit 0).branch.trans_eq (sizes 0)
  have first := read fixed 0 ⟨0,room⟩
  change modeTag (w:=w) G args pin ext 0 = _ at first
  have on : (L.exteriorEquiv ext).broadcast fixed ⟨0,room⟩ = true := by
    cases z : (L.exteriorEquiv ext).broadcast fixed ⟨0,room⟩ with
    | false => exact (tag (first.trans (congrArg Bool.toNat z))).elim
    | true => rfl
  refine ⟨?_,?_,read fixed⟩
  · intro b
    funext j
    exact (show Function.Injective Bool.toNat by decide) ((read b 0 j).symm.trans (read fixed 0 j))
  · change (List.ofFn ((L.exteriorEquiv ext).broadcast fixed)).head? = some true
    rw [List.head?_eq_some_head (by simp [room.ne']),List.head_ofFn]
    exact congrArg some on

namespace ProcessorSlots

/-- A nonzero product of the actual positive evaluators determines the full common
header on every unordered block. Every true residual native machine received exactly
that copied list, with the tick charge subtracted from its original window. -/
theorem positive_product_header (physical : UniversalMachine.Program) {a e : ℕ} (eval : Code)
    (mac : TeamOpcode.Macros w 8) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n e) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (L : WireLayout (R+1) r link)
    (fixed : Block (R+1)) (hw : 0 < w) (width : ∀ u, (args u).header = L.header) (he : eval.withoutAccept = true) :
    let P := (withStartup eval).program
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let val := positiveMaskedNativeValue G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext
    let bits := JointHeader.observed L ext fixed
    (∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
    (∀ u, packetUnitBudget (args u).advice.count w (G.transferFrame u (args u).header (args u).dst)
      (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase) ≤ S.limit.val) →
    (∏ u, val u) ≠ 0 →
    (∀ b, (L.exteriorEquiv ext).broadcast b = JointHeader.headerBits bits (JointHeader.observed_length ..)) ∧
      bits.head? = some true ∧ ∀ u, let f := G.transferFrame u (args u).header (args u).dst
        ∃ used bank mem, used ≤ jointBudget (args u).advice.count w+f.readTicks+2 ∧
          (G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase).ContainsInput mem ∧
          Frame (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase) (readings (S.publicWords u)) (readings mem) ∧
          JointHeader.FlatAt mem (args u).dst bits ∧
          val u = boundedValue eval (S.publicWords u) mac bank mem (S.limit.val-used) S.burst.val (n^25) := by
  intro P G val bits fitted time nz
  have live (u : Fin (R+1)) : val u ≠ 0 := fun hz => nz (Finset.prod_eq_zero (Finset.mem_univ u) hz)
  have residual := fun u => positiveMasked_residual physical eval mac S pack fit args pin ext u he (fitted u) (time u) (live u)
  obtain ⟨common,active,read⟩ := observed_positive G args pin ext L hw width (fun u => ((S.publicWords u) 0).val)
    (fun u => (fitted u).physical) (fun u => (residual u).2.1) (residual 0).1 fixed
  refine ⟨fun b => (common b).trans (JointHeader.observed_bits ..).symm,active,?_⟩
  · intro u f
    obtain ⟨used,bank,mem,ticks,physical',frame,copied,eq⟩ := (residual u).2.2
    refine ⟨used,bank,mem,ticks,physical',frame,JointHeader.flatAt_of_values hw mem (args u).dst bits ?_,eq⟩
    intro i
    have j : i.val < L.header := i.isLt.trans_eq (JointHeader.observed_length ..)
    exact (copied i.val (j.trans_eq (width u).symm)).trans ((read u ⟨i.val,j⟩).trans (by simp [bits,JointHeader.observed]))

end ProcessorSlots
end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPaddingArenaFields

/-! # Reading the actual joint cube arena's eight padding literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA RoutingISA.CubeArena VPVNP.BurstRAM Tally
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0352 (public_bounds)

/-- The padding verifier is a projection of the full native arena's literal field encoder. -/
theorem arena_operand (L : CubeArena.Layout) {j v : ℕ}
    (field : (arenaPointers L).operand L.n L.header.d L.b L.h L.K L.s j = some v) : L.operand j = some v := by
  unfold Pointers.operand at field
  split at field <;> simp_all [CubeArena.Layout.operand,arenaPointers,CubeArena.Layout.alphabet]

/-- The actual length-only 81-word cube extension spells every padding operand exactly,
using one whole-arena room bound and the fixed packet stride bound. -/
theorem arena_literal {w : ℕ} (L : CubeArena.Layout) (old : Fin 81 → Word w)
    (fit : L.stop < 2^w) (bankFit : bankWidth L.n L.b L.h L.K L.s < 2^w)
    (j : Fin 81) (v : ℕ) (field : (arenaPointers L).operand L.n L.header.d L.b L.h L.K L.s (31+j.val) = some v) :
    (L.extension old j).val = v := by
  obtain ⟨widths,powers,owners,triples,vertices⟩ := public_bounds L
  have singles := L.separated.2.1.trans vertices
  have Z : L.alphabet ≤ L.alphabet^2 := by
    by_cases zero : L.alphabet=0
    · simp [zero]
    · rw [pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero zero)
  have range : v < 2^w := by
    unfold Pointers.operand at field
    split at field <;> simp only [Option.some.injEq,reduceCtorEq] at field <;> try contradiction
    all_goals subst v
    all_goals first
      | exact bankFit
      | exact (show selectorWidth L.n L.K L.h ≤ bankWidth L.n L.b L.h L.K L.s from by unfold bankWidth supplyBase; omega).trans_lt bankFit
      | change L.alphabet < _; omega
      | dsimp only [arenaPointers]; omega
  simp [CubeArena.Layout.extension,arena_operand L field,TeamTapeInputEmit.word,Nat.mod_eq_of_lt range]

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowPinnedBoot

/-! # Resident cube pins and copied declaration through public placement

The private placement changes slots and counters. Publishing the delivery rows also
changes primary word nine. The team identifier, broadcast pointer, extended frame,
and physical copy of the common header survive these writes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader TeamContraction.ProcessorSlots
open PackedHistoryCircuit

/-- Physical words needed from the original pin loader and common broadcast. -/
structure BootPins {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (ext : Fin 81 → Word w) (bits : List Bool) (m : Memory w) : Prop where
  /-- The executing team's identifier. -/
  team : frameField (readings pub) (readings m) 0 = f.team
  /-- The common number of physical teams, used by group assignment. -/
  teams : frameField (readings pub) (readings m) 1 = f.teams
  /-- Address of the common broadcast copy. -/
  saved : frameField (readings pub) (readings m) 25 = f.dst
  /-- All extended words, with their original unsigned spelling. -/
  extension : ∀ j : Fin 81, m ((pub 0).val+31+j.val) = ext j
  /-- Every bit of the actual common header. -/
  copy : FlatAt m f.dst bits

variable {w : ℕ} {pub : Arg → Word w} {f : BroadcastFrame} {ext : Fin 81 → Word w}
variable {bits : List Bool} {m : Memory w}

/-- The real branch input already contains the chosen pins and common copy. -/
theorem BootPins.ofProfile {D : ℕ} {L : Pins.Layout} {F : Pins.ProcessorFields L}
    {A : AdviceLayout} {rp : ReferencePacket w D} (p : ProfileOperands F f A rp pub bits m)
    (pins : rp.extension = ext) : BootPins pub f ext bits m :=
  ⟨p.frame.broadcast.1,p.frame.broadcast.2.1,p.frame.broadcast.2.2.2.2.2.2,fun j => (p.extension j).trans (congrFun pins j),p.header⟩

/-- The original boot state can be transported across writes outside its actual reads. -/
theorem BootPins.congr {m' : Memory w} (pins : BootPins pub f ext bits m)
    (fields : ∀ k ∈ [0,1,25], m' ((pub 0).val+k) = m ((pub 0).val+k))
    (extended : ∀ j : Fin 81, m' ((pub 0).val+31+j.val) = m ((pub 0).val+31+j.val))
    (copied : ∀ j : Fin bits.length, m' (f.dst+j.val) = m (f.dst+j.val)) : BootPins pub f ext bits m' :=
  ⟨(congrArg Fin.val (fields 0 (by simp))).trans pins.team,
    (congrArg Fin.val (fields 1 (by simp))).trans pins.teams,
    (congrArg Fin.val (fields 25 (by simp))).trans pins.saved,
    fun j => (extended j).trans (pins.extension j),fun j => (copied j).trans (pins.copy j)⟩

/-- Transport through a pass writing only above a common cutoff. -/
theorem BootPins.below {m' : Memory w} (pins : BootPins pub f ext bits m) {limit : ℕ}
    (frame : (pub 0).val+112 ≤ limit) (stream : f.dst+bits.length ≤ limit)
    (keep : ∀ a < limit, readings m' a = readings m a) : BootPins pub f ext bits m' := by
  apply pins.congr
  · intro k hk
    simp at hk
    exact Fin.ext (keep _ (by omega))
  · intro j
    exact Fin.ext (keep _ (by have := j.isLt; omega))
  · intro j
    exact Fin.ext (keep _ (by have := j.isLt; omega))

/-- The successful guarded geometry interpreter preserves the full pin vector and copied bits. -/
theorem BootPins.geometry {o fresh dest clock : ℕ} {output : Fin o → ℕ} {bank after : Bank w}
    {trace : List (TeamRAM.Event w)} {mac : TeamOpcode.Macros w 8} {result : Memory w}
    (pins : BootPins pub f ext bits m) (run : GeometryReturn pub mac bank m fresh dest clock output trace after result)
    (frame : (pub 0).val+112 ≤ fresh) (stream : f.dst+bits.length ≤ fresh) : BootPins pub f ext bits result :=
  pins.below frame stream fun a h => congrArg Fin.val (run.preserved a h)

/-- Private-slot placement and the compacting delivery writer preserve the joint boot
operands, including the common-header bits beyond the primary frame. -/
theorem BootPins.placedDirectory {m' : Memory w} (pins : BootPins pub f ext bits m)
    (origin cableCount cells entries desc gap deliveries : ℕ) (rows : List Packing.Directory.Row)
    (place : (Packing.RoutingOutputs.privateLayout (pub 0).val origin cableCount cells entries desc gap).Image
      (readings m) entries (readings m'))
    (frame : (pub 0).val+112 ≤ origin) (stream : f.dst+bits.length ≤ origin)
    (before : (pub 0).val+112 ≤ deliveries) (copied : f.dst+bits.length ≤ deliveries)
    (apart : (pub 0).val+9 < f.dst ∨ f.dst+bits.length ≤ (pub 0).val+9) :
    BootPins pub f ext bits (Packing.Directory.ISA.publish m' (pub 0).val deliveries rows) := by
  have low (a : ℕ) (h : a < origin) : readings m' a = readings m a :=
    Packing.RoutingOutputs.private_before_ends place a (by dsimp [Packing.RoutingOutputs.bases]; omega)
  have prev := pins.below frame stream low
  apply prev.congr
  · intro k hk
    simp at hk
    exact Packing.CableTriples.published_outside m' _ _ _ _ (by omega) (.inl (by omega))
  · intro j
    exact Packing.CableTriples.published_outside m' _ _ _ _ (by omega) (.inl (by have := j.isLt; omega))
  · intro j
    have := j.isLt
    exact Packing.CableTriples.published_outside m' _ _ _ _ (by omega) (.inl (by omega))

/-- Decode any native arena operand from its actual joint extension. Geometry and the
secondary-header bootstrap override disjoint fields in the same 81-word literal. -/
theorem BootPins.arenaOperand (a : CubeArena.Layout) (old : Fin 81 → Word w)
    (fresh profile gates outputs width off ell : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits m)
    {k value : ℕ} (field : a.operand k = some value) (fit : value < 2^w) :
    frameField (readings pub) (readings m) k = value := by
  have clean : 31 ≤ k ∧ k ≤ 111 ∧ k ∉ [96,97,98,99,100,101,104,105,106,107,108] ∧
      k ∉ [59,60,61,63,109,110,111] := by
    unfold CubeArena.Layout.operand at field
    split at field <;> simp_all
  let j : Fin 81 := ⟨k-31,by omega⟩
  have shift : j.val+31 = k := by dsimp [j]; omega
  have addr : (pub 0).val+31+j.val = (pub 0).val+k := by omega
  have h := pins.extension j
  unfold jointFields at h
  rw [GeometryAdvice.Allocation.fields_other _ _ _ _ _ _ _ _ j (shift ▸ clean.2.2.1),
      pinFields_other _ _ _ _ _ _ _ _ j (shift ▸ clean.2.2.2),addr] at h
  have lit : (a.extension old j).val = value := by
    simp only [CubeArena.Layout.extension,Nat.add_comm 31 j.val,shift,field,Option.elim_some]
    exact Nat.mod_eq_of_lt fit
  exact (congrArg Fin.val h).trans lit


/-- The team budget scalar in primary word 31 comes from the original reference
packet. All three overlays preserve that first extension word. -/
theorem BootPins.budgetWord (a : CubeArena.Layout) (old : Fin 81 → Word w)
    (fresh profile gates outputs width off ell : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits m) :
    frameField (readings pub) (readings m) 31 = (old 0).val := by
  have resident := pins.extension 0
  unfold jointFields at resident
  rw [GeometryAdvice.Allocation.fields_other _ _ _ _ _ _ _ _ 0 (by decide),
    pinFields_other _ _ _ _ _ _ _ _ 0 (by decide),a.extension_other old 0 rfl] at resident
  exact congrArg Fin.val resident

/-- All resident fields and the copied stream below the header survive native power
installation, the secondary header stores, compact decoding and column totals. -/
theorem BootPins.powerHeader {m' : Memory w} (a : CubeArena.Layout) (pins : BootPins pub f ext bits m)
    (image : readings m' = powerHeaderImage a f.dst (readings m))
    (frame : (pub 0).val+112 ≤ a.header.header) (stream : f.dst+bits.length ≤ a.header.header) :
    BootPins pub f ext bits m' := by
  have ex := arenaExtents a
  have low : a.header.header ≤ a.header.packetBase := by unfold Inputs.packetBase; omega
  have p : a.packetEnd+8+a.h ≤ a.powerBase := ex.2.1
  apply pins.below frame stream
  intro addr haddr
  rw [image]
  unfold powerHeaderImage
  rw [headerImage_outside _ _ _ _ _ _ (.inl haddr)]
  simp [CubePowers.image,show ¬a.powerBase ≤ addr by have := ex.1; omega]

/-- Exact row operands, dense claims, and directional totals resulting from a successful
power-table and declaration run, relative to its actual starting memory. -/
def DecodedRows (a : CubeArena.Layout) (pub : Arg → ℕ) (saved : ℕ)
    (decl : Broadcast a.n a.header.d a.header.cap) (before : ℕ → ℕ) (z : NatState) : Prop :=
  let stat := a.header
  let dyn := stat.decoder saved
  z.mem = powerHeaderImage a saved before ∧ (rowLayout stat a.b a.h a.powerBase).Loaded a.n pub z.mem ∧
    z.mem stat.header = stat.header+13 ∧ z.mem (stat.header+1) = stat.header+13+stat.entries ∧
    z.mem (stat.header+5) = readCode (a.n+1) decl.1 ∧
    CubeLengths.StoredRows z.mem dyn.dense (fun pair j => readCode _ (decl.2 pair j)) ∧
    ∀ j : Fin (a.n+1), z.mem (dyn.totals+j.val) = ∑ pair, readCode _ (decl.2 pair j)

/-- Native clock for the powers, static header, compact decoder and aggregation. -/
def publicBootCost (a : CubeArena.Layout) (saved : ℕ) :=
  (16+5*(a.n+1))+(a.header.cost a.n (selectorWidth a.n a.K a.h)+
    (HeaderDecode.cost (a.header.decoder saved) + HeaderTotals.cost (a.n+1) (a.header.d*a.header.d)))

/-- Binary coordinate and row-field checks on a possibly malformed declaration. -/
def declarationInRange {n d cap : ℕ} (decl : Broadcast n d cap) : Prop :=
  readCode (n+1) decl.1 < n+1 ∧ ∀ pair j, readCode (cap+1) (decl.2 pair j) < cap+1

/-- Recover the public boot's frame and broadcast from the actual overlaid literal,
including the separately allocated power pointer in field 62. -/
theorem publicBoot_pinned (a : CubeArena.Layout) (old : Fin 81 → Word w)
    (fresh gates outputs width off ell : ℕ) (mac : TeamOpcode.Macros w 8) (r : Bank w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap) :
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    BootPins pub f (jointFields (a.extension old) fresh G.length gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw m →
    a.header = physical → (pub 0).val+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
    0 < a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
    TestRun pub mac (publicBoot a.n (selectorWidth a.n a.K a.h)) r m (publicBootCost a f.dst)
      (declarationInRange decl) (DecodedRows a (readings pub) f.dst decl (readings m)) := by
  intro raw physical pins eq frame stream alphabet blocks stride endRoom
  have axes : a.header.a = a.n+1 := congrArg Inputs.a eq
  have prof : a.header.profile = G.length := congrArg Inputs.profile eq
  have fit := staticFits_of_arena a w (pub 0).val frame alphabet stride endRoom
  have room := decoderFits_of_copy a.header w a.n (selectorWidth a.n a.K a.h) (pub 0).val f.dst
    G claims pad decl axes prof stream fit
  obtain ⟨block,labels⟩ := bootScalars_of_arena a w alphabet blocks endRoom
  have sumRoom := columnSum_room a w endRoom
  have geoFit : physical.Fits w a.n (selectorWidth a.n a.K a.h) (pub 0).val := eq ▸ fit
  have plen : G.length ≤ raw.length := by
    simp only [raw,TeamContraction.JointHeader.padded,TeamContraction.JointHeader.spelling,List.length_append,List.length_cons,List.length_replicate]; omega
  have bank : a.header.header < 2^w := by
    have b := fit.bank
    unfold Inputs.packetBase at b
    omega
  obtain ⟨loaded,bc⟩ := resident_inputs pub m (a.extension old) fresh G.length gates outputs width off ell
    a.header.d a.n a.header.blocks a.b a.h a.s pins.extension geoFit (by omega) block
  have powerFit : a.powerBase < 2^w := by have := (arenaExtents a).2.2; omega
  exact publicBoot_run pub mac r m a f.dst G claims pad decl (eq ▸ loaded) axes prof bc
    (pins.arenaOperand a old fresh G.length gates outputs width off ell rfl powerFit)
    pins.saved pins.copy frame stream alphabet endRoom labels fit room sumRoom

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end
