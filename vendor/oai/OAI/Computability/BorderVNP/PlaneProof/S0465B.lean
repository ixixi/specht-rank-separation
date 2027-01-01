module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0457
public import OAI.Computability.BorderVNP.PlaneProof.S0391
public import OAI.Computability.BorderVNP.PlaneProof.S0457B
public import OAI.Computability.BorderVNP.PlaneProof.S0413B
public import OAI.Computability.BorderVNP.PlaneProof.S0451B
public import OAI.Computability.BorderVNP.PlaneProof.S0400B
public import OAI.Computability.BorderVNP.PlaneProof.S0030
public import OAI.Computability.BorderVNP.PlaneProof.S0343

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenPrepCarryBudget

/-! # Rekeying every inherited record at the real subdivision boundary -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover BorderVNP.Epoch Shortening Shortening.PublicCapacity Diagonal Filter TeamScales
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Reserving additional physical sites only increases the cost of this concrete padded sort. -/
theorem lookupCost_mono_slots {a b : ℕ} (h : a≤b) (queries d w : ℕ) :
    lookupCost a queries d w ≤ lookupCost b queries d w := by
  let x := Nat.clog 2 (a+queries)
  let y := Nat.clog 2 (b+queries)
  have hxy : x≤y := Nat.clog_mono_right 2 (Nat.add_le_add_right h queries)
  unfold lookupCost
  change 2^x * _ ≤ 2^y * _
  gcongr

/-- For the actual old format at any outer level, all owner queries in the
input subdivision fit a fixed quartic logarithm per reserved source row.
The entire outer fan is included, even when the intermediate format has
accumulated many retired record slots. -/
theorem eventually_subdivision_carry {a x : ℕ} (scale : EpochScales S a x) (C₀ : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let w := 60*logWidth r n
      ∀ base : Format, Fintype.card base.Rows ≤ C₀*physicalRows (bottom (D:=D) start) →
      S.floor+1+S.drop*(epochs scale.τ n) ≤ start →
      ∀ t < epochs scale.τ n,
        let shape := boundaryShape S start t
        let fmt := epoch S start w base t
        EnrichedOuter.fan S * lookupCost shape.sites (Fintype.card fmt.Rows) w w ≤ rowWork C V (logWidth r n) 4 shape := by
  obtain ⟨C,hC⟩ := eventually_carry_cost S scale C₀
  let F := S.fanIn * (2*interiors S+1)
  refine ⟨EnrichedOuter.fan S*C*F,?_⟩
  filter_upwards [hC] with n bound
  intro r hr start V w base small deep t ht shape fmt
  let first : Fin S.rounds := ⟨0,S.rounds_pos⟩
  let sub := shape.subdivide (interiors S)
  let request := Fintype.card fmt.Rows
  have req : request ≤ priorSlots S start (Fintype.card base.Rows) t first.val := by
    change Fintype.card (epoch S start w base t).Rows ≤
      epochSlots S.fanIn S.rounds (subdividedSlots S start) (freshSlots S start) (Fintype.card base.Rows) t+subdividedSlots S start t
    rw [epoch_slots S start w base deep ht.le]
    exact Nat.le_add_right _ _
  have join := bound r hr (Fintype.card base.Rows) small t ht first request req
  change 1+S.fanIn*lookupCost sub.sites request w w ≤ rowWork C V (logWidth r n) 4 (sub.parallel S.fanIn) at join
  have monotone := lookupCost_mono_slots (Nat.le_add_right shape.sites (interiors S * shape.edges)) request w w
  have one : lookupCost shape.sites request w w ≤ rowWork C V (logWidth r n) 4 (sub.parallel S.fanIn) :=
    monotone.trans ((Nat.le_mul_of_pos_left _ S.positiveFanIn).trans ((Nat.le_add_left _ 1).trans join))
  have subvol : (sub.parallel S.fanIn).volume V ≤ F*shape.volume V :=
    ((sub.parallel_volume S.positiveFanIn V).trans (Nat.mul_le_mul_left _ (shape.subdivide_volume _ _))).trans_eq
      (Nat.mul_assoc _ _ _).symm
  calc
    _ ≤ EnrichedOuter.fan S*(C*((sub.parallel S.fanIn).volume V)*(logWidth r n)^4) :=
      Nat.mul_le_mul_left _ one
    _ ≤ EnrichedOuter.fan S*(C*(F*shape.volume V)*(logWidth r n)^4) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ subvol))
    _ = _ := by unfold rowWork; ring

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkJointRange

/-! # Word and rectangle inputs to the width compiler at the chosen processor exponent -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing DeckGrid Filter TeamScales
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The actual processor exponent selected for the diagonal argument provides the
public rectangle fits and the horizon-wide word bound for the inherited-width gates. -/
theorem JointSchedule.eventually_inheritedWidthInputs (b : JointSchedule.{u} s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let copies := TeamScales.width n s.α
      let T := epochs s.τ n
      let w := 60*logWidth r n
      WidthRanges S (d+1) T w ∧ 2*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies header) < 2^w := by
  filter_upwards [b.eventually_programSeedStorage header,
    eventually_ranges S s (fun _ => 0) (fun _ => 0)] with n stored ranges
  intro r d copies T w
  have hd : d+1 = CoverScale.initialDepth (Cube D) r n := by
    have h : 1 ≤ CoverScale.initialDepth (Cube D) r n := Nat.succ_pos _
    dsimp only [d]; omega
  constructor
  · rw [hd]
    exact WidthRanges.of_ranges S ((ranges r (stretch_one ..)).2)
  · have h : 7*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies header) < 2^w := stored.2.2.1
    omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenTerminalMeasure

/-! # Physical size of the actual terminal record and payload schemas

The measurement follows the named subdivision and combining writers at every attained
stage. It includes their carried child records and the complete public payload-bit types.
At the terminal physical directory, the final binding tape contributes one additional
nine-word interval row for each of the two reserved cable ends and each supplied port.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch Shortening Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal TeamScales Filter CellPacketGeometry.History
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0030 (epoch_le_logWidth)
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- One constant covers the bottom row factor, the retained/seed/hook template, and the
subdivision's endpoint and relay arity. It depends only on the fixed paid construction. -/
noncomputable def stageCoefficient (H : ℕ) := max H (max 18 (roundSlots e (0,false)))

/-- An attained epoch contains exactly the previous chronological writer's rows plus
the subdivision and all fresh nodes of its parallel tree, as measured by the actual format. -/
theorem attained_measure_le (start w T H : ℕ) (base : Format) (M : Measure)
    (deep : S.floor+1+S.drop*T ≤ start)
    (initial : M.count base ≤ H*(w+1)*physicalRows (boundaryShape S start 0)) :
    M.count (epoch S start w base T) ≤ ((T*(S.rounds+1)+1)*(stageCoefficient (e := e) H*(w+1)))*
      physicalRows (boundaryShape S start T) := by
  let C := stageCoefficient (e := e) H
  have hb : H ≤ C := le_max_left ..
  have hs : 18 ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hf : roundSlots e (0,false) ≤ C := (le_max_right ..).trans (le_max_right ..)
  apply (measure_bounds S start w M base T (C*(w+1))
    (initial.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb))) ?_ ?_).1 T le_rfl
  · intro t _
    let old := boundaryShape S start t
    have portRoom : portSlots S start t 0 ≤ old.sites := by
      simpa only [portSlots,pow_zero,one_mul] using (ports_fit S start).1 t
    have h := subdivision_measure_le M old _ (interiors S) w portRoom
    exact h.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs)).trans_eq (by
      change C*physicalRows (old.subdivide (interiors S))*(w+1) = C*(w+1)*physicalRows (old.subdivide (interiors S))
      ring))
  · intro t ht j hj
    let old := (before S start t j).parallel S.fanIn
    let A := Seeds S.source S.last (S.high (EnrichedOuter.offset S start t)) ⟨j,hj⟩
    have slots : portSlots S start t (j+1) ≤ old.sites := by
      change S.fanIn^(j+1)*_ ≤ S.fanIn*_
      rw [pow_succ',Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ((ports_fit S start).2 t j)
    have bound := fresh_measure_le e M old _ (seedCount S start t j) w A slots (stage_seeds S start deep ht ⟨j,hj⟩)
    rw [roundIncrement,dite_eq_left hj]
    exact bound.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hf)).trans_eq (by
      rw [before_next]; dsimp only [old]; ring))

/-- The true boundary's site and cable count is dominated by the terminal routing rectangle,
including unused exterior and original-source reservations. -/
theorem physicalRows_le_routing (s : Shape) (cells original live : ℕ) :
    physicalRows s ≤ routingRows s cells original live := by
  unfold physicalRows routingRows CellAddressCircuit.count
  omega

/-- Uniform terminal bounds on reserved slot type, traversed rows, immutable scalar tags
and physical payload bits. The constant precedes the length, team count and bottom geometry. -/
theorem eventually_measures {a x : ℕ} (scale : EpochScales S a x) (H : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let T := epochs scale.τ n
      let w := 60*logWidth r n
      ∀ (base : Format) (M : Measure), M.count base ≤ H*(w+1)*physicalRows (boundaryShape S start 0) →
      ∀ cells original live : ℕ, M.count (epoch S start w base T) ≤
        C*routingRows (boundaryShape S start T) cells original live*(logWidth r n)^2 := by
  let C := (S.rounds+2)*stageCoefficient (e := e) H*61
  refine ⟨C,?_⟩
  have τ : 0 ≤ (scale.τ:ℝ) := by exact_mod_cast scale.tau_pos.le
  have τ1 : (scale.τ:ℝ) ≤ 1 := by linarith [scale.tau_small,scale.alpha_small]
  filter_upwards [eventually_offsets S scale,eventually_ge_atTop 1] with n off hn
  intro r hr start T w base M initial cells orig live
  let L := logWidth r n
  have hL : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr]))
  have time : T ≤ L := by exact_mod_cast epoch_le_logWidth τ τ1 hn hr
  have count := attained_measure_le S start w T H base M (off r hr).1 initial
  let R := routingRows (boundaryShape S start T) cells orig live
  have reg := physicalRows_le_routing (boundaryShape S start T) cells orig live
  have levels : T*(S.rounds+1)+1 ≤ (S.rounds+2)*L := by
    nlinarith only [Nat.mul_le_mul_right (S.rounds+1) time,hL]
  have word : w+1 ≤ 61*L := by change 60*L+1 ≤ _; omega
  exact count.trans ((Nat.mul_le_mul (Nat.mul_le_mul levels (Nat.mul_le_mul_left _ word)) reg).trans_eq
    (by dsimp only [C,L]; ring))

/-- The actual final binding rows use nine scalar tags each, with two cable-end slots and a
port slot for each of the terminal public row reservations. -/
theorem final_roster_le (s : Shape) (cells original live w : ℕ) :
    let L := FinalTies.tieSchema (s.edges+4*live) live w
    L.rows.length+tagWords L ≤ 10*routingRows s cells original live := by
  intro L
  have tags : tagWords L = L.rows.length*9 := by
    change ((L.rows.map fun _ => 9).sum) = L.rows.length*9
    simp [Nat.mul_comm]
  rw [tags,show L.rows.length = _ from final_length w (s.edges+4*live) live]
  unfold routingRows CellAddressCircuit.count
  omega

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnRecordMeasures

/-! # Physical row and immutable field counts of the exterior sewing tape

Every candidate fragment reserves its clamp and equality record slots. The
six clamp tags and nine equality tags are charged separately in the roster,
while both records read the same nine-word scalar bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open CellPacketGeometry.History Shortening.PublicCapacity PackedHistoryCircuit.Normalized.SelectedSchedule
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0343 (tags count count_le)

/-- The chronological roster has two opcode slots at every possible fragment. -/
theorem schema_length (n w : ℕ) : (schema n w).rows.length = 2*n := by
  simp [schema,List.length_flatMap,Nat.mul_comm]

/-- The reserved row pin type has exactly the roster length. -/
theorem row_card (n : ℕ) : Fintype.card (Row n) = 2*n := by simp [Row,Nat.mul_comm]

/-- All immutable scalar bits use the one shared nine-word bank per fragment. -/
theorem payload_card (n w : ℕ) : Fintype.card (Payload n w) = 9*n*w := by simp [Payload]; ring

/-- The roster includes six clamp tags followed by nine equality tags for each candidate. -/
theorem schema_tagWords (n w : ℕ) : tagWords (schema n w) = 15*n := by
  have h (xs : List (Fin n)) : ((xs.flatMap (fun i => [(i,false),(i,true)])).map
      (fun r => (tags r.2).length)).sum = 15*xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.map_nil,
        tags,List.length_ofFn,count,Bool.false_eq_true,ite_false,ite_true,List.sum_cons,List.sum_nil,
        List.length_cons] at ih ⊢
      omega
  exact (h (List.finRange n)).trans (congrArg (15*·) (@List.length_finRange n))

/-- The appended exterior section fits the same nine-field and word-width limits as final bindings. -/
theorem schema_bounded (n w : ℕ) {cap W : ℕ} (nine : 9≤cap) (width : w≤W) :
    (Format.ofSchema (schema n w)).Bounded cap W := by
  refine ⟨(schema_length n w).trans (row_card n).symm,fun r => ?_,fun _ => width⟩
  change (tags r.2).length ≤ cap
  simpa only [tags,List.length_ofFn] using (count_le r.2).trans nine

/-- Exact increment of each frozen format measure when sewing is appended to the true predecessor history. -/
theorem append_count (S : Format) (n w : ℕ) (M : Measure) :
    M.count (S.append (Format.ofSchema (schema n w))) = M.count S +
      match M with
      | .slots | .rows => 2*n
      | .words => 15*n
      | .payload => 9*n*w := by
  rw [M.append]
  congr 1
  cases M
  · exact row_card n
  · exact schema_length n w
  · exact schema_tagWords n w
  · exact payload_card n w

/-- The actual old site lookup rows, both directions of each old cable, and all six
reserved original team/tile fragments fit the selected terminal routing rectangle. -/
theorem fragment_slots_le (s : Shape) (cells original replicas tiles : ℕ) :
    s.sites + (2*s.edges + 6*(replicas+1)*tiles) + 1 ≤ routingRows s cells original ((replicas+1)*tiles) := by
  unfold routingRows CellAddressCircuit.count
  rw [Nat.mul_assoc 6]
  omega

/-- Additional source volume of the actual sewn format in the history template. -/
theorem schema_volume (s : Shape) (cells original replicas tiles w : ℕ) :
    let n := 2*s.edges+6*(replicas+1)*tiles
    (schema n w).rows.length + tagWords (schema n w) ≤ 17*routingRows s cells original ((replicas+1)*tiles) ∧
      Fintype.card (Payload n w) ≤ 9*routingRows s cells original ((replicas+1)*tiles)*w := by
  intro n
  have total := fragment_slots_le s cells original replicas tiles
  have h : n ≤ routingRows s cells original ((replicas+1)*tiles) := by dsimp [n]; omega
  rw [schema_length,schema_tagWords,payload_card]
  exact ⟨(by omega),Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)⟩

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end
