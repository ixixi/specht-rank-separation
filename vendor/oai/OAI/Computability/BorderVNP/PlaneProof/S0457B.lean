module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0451
public import OAI.Computability.BorderVNP.PlaneProof.S0420B
public import OAI.Computability.BorderVNP.PlaneProof.S0451B
public import OAI.Computability.BorderVNP.PlaneProof.S0406
public import OAI.Computability.BorderVNP.PlaneProof.S0385
public import OAI.Computability.BorderVNP.PlaneProof.S0433B
public import OAI.Computability.BorderVNP.PlaneProof.S0452
public import OAI.Computability.BorderVNP.PlaneProof.S0194

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenHistoryBudget

/-! # The complete public tree including frozen records, widths and histogram words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter
open Inherited FrozenTape ProgramSchemas EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}

local notation3 "word" => 60*logWidth r n
local notation3 "tiles" => CoverScale.sites (Cube D) start

/-- Per-rectangle charges of the actual additional frozen-tape and work/extent
gates. The fixed multiple of the original selected pass allows reading its
old-only population table, routing and saved geometry on this same node. -/
structure TapeCosts {σ : Type} [Fintype σ] (multiplier C exponent : ℕ)
    (R : Compiled bits deep budget cap word) (base : Format)
    (f : Frame σ (outerPins S start word base 0))
    (pre : ∀ t, t<T → Frame (Fin (fan S) × outerPins S start word base t)
      (Fin (fan S) × stagePins S start word base t 0))
    (nodes : ∀ t, t<T → Steps S.fanIn S.rounds (stagePins S start word base t) (Count S start t (fun _ => word))) : Prop where
  /-- The original grouped grid, its two width fields and its immutable birth records. -/
  leaf : f.size+1 ≤ rowWork C tiles (logWidth r n) exponent (bottom (D:=D) start)
  /-- Full batched subdivisions, owner translations and added relay rows. -/
  subdivision : ∀ t ht, (pre t ht).size ≤ multiplier*(R.machine t ht).pre.size+
    rowWork C tiles (logWidth r n) exponent (boundaryShape S start t)
  /-- Actual selected branch on the same pins, including all chronology, delivery and width updates. -/
  round : ∀ t ht i (hi : i<S.rounds), (nodes t ht i hi).size+(2*S.fanIn+4) ≤
    multiplier*((R.machine t ht).step i hi).size+
      rowWork C tiles (logWidth r n) exponent ((before S start t i).parallel S.fanIn)

private theorem work_mono {c c' u u' V L : ℕ} (shape : Shape)
    (hc : c≤c') (hu : u≤u') (hL : 1≤L) : rowWork c V L u shape ≤ rowWork c' V L u' shape :=
  Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) (Nat.pow_le_pow_right hL hu)

private theorem add_work {k c f u v U V L : ℕ} (shape : Shape) (hu : u≤U) (hv : v≤U) (hL : 1≤L) :
    k*rowWork c V L u shape+rowWork f V L v shape ≤ rowWork (k*c+f) V L U shape := by
  have a := work_mono (V:=V) (L:=L) shape (le_refl c) hu hL
  have b := work_mono (V:=V) (L:=L) shape (le_refl f) hv hL
  exact (Nat.add_le_add (Nat.mul_le_mul_left k a) b).trans_eq (by unfold rowWork; ring)

variable (S) (A a B b J j multiplier fresh extra Q : ℕ)

set_option maxHeartbeats 1500000 in
/-- The complete augmented computation has the same guessed count pins as the
physical source. Each stage reads the public frozen chronology from its actual
predecessors. The seam forwards the root tape without another computation. -/
theorem eventually_tape_budget {p x : ℕ} (scales : EpochScales S p x) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let T := epochs scales.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      let w := 60*logWidth r n
      ∀ (P : Type) [Fintype P] (bits : P → ℕ) (deep : S.floor+1+S.drop*T ≤ start)
        (budget : ℕ → ℕ) (cap : ℕ → ℕ → ℕ) (R : Compiled bits deep budget cap w),
        Machine.LocalSizes (r:=r) (n:=n) A a B b J j R.machine → ∀ (base : Format) {σ : Type} [Fintype σ]
        (f : Frame σ (outerPins S start w base 0))
        (pre : ∀ t, t<T → Frame (Fin (fan S) × outerPins S start w base t) (Fin (fan S) × stagePins S start w base t 0))
        (nodes : ∀ t, t<T → Steps S.fanIn S.rounds (stagePins S start w base t) (Count S start t (fun _ => w))),
        TapeCosts (r:=r) (n:=n) multiplier fresh extra R base f pre nodes →
        ((Q*(compile (fun t ht => R.tapeStep base t ht (pre t ht) (nodes t ht)) T le_rfl (repeatLeaf (fan S) f T)).size+
          Fintype.card (Slot (fan S) (Machine.Guess S start (fun _ _ => w)) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ) := by
  obtain ⟨H,h,bounds⟩ := boundary_costs (Cube D) 60 (Fintype.card (Cube D)) (interiors S) A a B b (fan S)
  let c := H+J+(multiplier*H+fresh)+(multiplier*J+fresh)
  let exp := max extra (max h j)
  obtain ⟨ω,hω,fold⟩ := eventually_schedule_history S scales c exp Q
  refine ⟨ω,hω,?_⟩
  filter_upwards [fold,eventually_boundaries S scales,eventually_ge_atTop 1] with n sum available hn
  intro r hr room T start w P fp bits deep budget cap R original base σ _ f pre nodes measured
  let L := logWidth r n
  let V := CoverScale.sites (Cube D) start
  have hL : 1≤L := by
    change 1≤logWidth r n
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith only [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  have hx : extra≤exp := le_max_left ..
  have hh : h≤exp := (le_max_left h j).trans (le_max_right ..)
  have hj : j≤exp := (le_max_right h j).trans (le_max_right ..)
  apply sum r hr room σ (outerPins S start w base) (stagePins S start w base) (fun t => Count S start t (fun _ => w))
    f nodes pre (fun t ht => R.tapePost base t ht)
  constructor
  · exact measured.leaf.trans (work_mono _ (by dsimp [c]; omega) hx hL)
  · intro t ht
    let shape := boundaryShape S start t
    have high : S.high (offset S start t) ≤ start+1 := by rw [(levels S deep ht).2.2]; dsimp [EnrichedOuter.depth]; omega
    have preRaw := (bounds (r:=r) (n:=n) (z:=start+1) shape hr hn ((available r hr).1 t ht.le) high le_rfl).1
    have preSize := (original.subdivision t ht).trans preRaw
    have total := (measured.subdivision t ht).trans (Nat.add_le_add_right (Nat.mul_le_mul_left multiplier preSize) _)
    exact total.trans ((add_work shape hh hx hL).trans (work_mono shape (by dsimp [c]; omega) le_rfl hL))
  · intro t ht
    let shape := boundaryShape S start (t+1)
    have low : offset S start t ≤ start+1 := by dsimp [offset,EnrichedOuter.depth]; omega
    have postRaw := (bounds (r:=r) (n:=n) (z:=start+1) shape hr hn ((available r hr).1 (t+1) ht) low le_rfl).2
    rw [R.tapePost_size]
    exact (original.terminal t ht).trans (postRaw.trans (work_mono shape (by dsimp [c]; omega) hh hL))
  · intro t ht i hi
    let shape := (before S start t i).parallel S.fanIn
    have old : ((R.machine t ht).step i hi).size ≤ rowWork J V L j shape :=
      (Nat.le_add_right _ _).trans (original.round t ht i hi)
    have sum' := (measured.round t ht i hi).trans (Nat.add_le_add_right (Nat.mul_le_mul_left multiplier old) _)
    exact ⟨sum'.trans ((add_work shape hj hx hL).trans (work_mono shape (by dsimp [c]; omega) le_rfl hL)),
      (original.counts t ht i hi).trans (work_mono shape (by dsimp [c]; omega) hj hL)⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointSeedStorage

/-! # Original tape and per-cell budgets on the already selected processor sequence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing DeckGrid Filter TeamScales ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0398 (record_pos)

universe u
variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The numerical charges of the complete initialized original bank, throughout
the propagated public/expanded history and its final description deliveries. -/
def SeedStorage (q n r d copies T fan factor header : ℕ) (α : ℝ) : Prop :=
  let degree := Fintype.card (Direction q)
  let H := seedChannelWidth n r q d
  let cap := seedBoxCapacity n r q d degree
  let dB := seedDescriptionWidth n r q d (header*logWidth r n) (BottomGridBank.bodyBudget cap)
  let mass := factor^T*baseMass degree cap H copies dB
  5*copies*(factor^T*seedPublicBase degree) ≤ TeamScales.width n (1/100) ∧
    7*mass ≤ TeamScales.width n (1/5) ∧ 7*mass < 2^(60*logWidth r n) ∧
    dB ≤ literal α n/2 ∧ fan^T*GridHosts.tileCount q d*dB ≤ copies*fan^T*r*(literal α n/2)

/-- This works on the common chosen stretched sequence itself. The threshold
does not request a further restriction on the stretch exponent. -/
theorem JointSchedule.eventually_seedStorage (b : JointSchedule.{u} s E deg Q A B j) (factor header : ℕ)
    (positive : 1 ≤ factor) (rate : (s.τ:ℝ)*Real.logb 2 factor ≤ 2*(s.α:ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      SeedStorage (Fintype.card (Cube D)) n r d (TeamScales.width n s.α) (epochs s.τ n) (S.fanIn^S.rounds) factor header s.α := by
  let q := Fintype.card (Cube D)
  let _ : NeZero q := ⟨Fintype.card_pos.ne'⟩
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have caps := eventually_seed_actual_caps_of_parse α0 s.alpha_small τ0 s.tau_small positive rate
    q (Fintype.card (Direction q)) header
  filter_upwards [b.eventually_lengths 0,caps,eventually_ge_atTop 1] with n h room hn
  intro r d
  have hr : 1 ≤ r := stretch_one ..
  let start := CoverScale.initialDepth (Cube D) r n
  have hstart : 1 ≤ start := Nat.succ_pos _
  have hd : d+1=start := by dsimp only [d,start] at *; omega
  have tile : GridHosts.tileCount q d = CoverScale.sites (Cube D) start := by
    rw [←hd]
    simp only [q,GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  have fac : CoverScale.factor (Fin q) = CoverScale.factor (Cube D) := by
    simp only [q,CoverScale.factor,Fintype.card_fun,Fintype.card_fin]
  have raw := room r d hr
  obtain ⟨sparse,expanded,individual,total⟩ := raw (tile ▸ h.cover.2.2.2.1)
    (by rw [fac,tile]; exact h.cover.2.2.1) h.parse
  have small : TeamScales.width n (1/5) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ)) (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have bits := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)
  refine ⟨sparse,expanded,expanded.trans_lt (small.trans_lt (bits.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))),
    individual,total _⟩

/-- The geometric record propagation in every genuine terminal of the chosen plan. -/
theorem JointSchedule.eventually_geometricSeedStorage (b : JointSchedule.{u} s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      SeedStorage (Fintype.card (Cube D)) n r d (TeamScales.width n s.α) (epochs s.τ n) (S.fanIn^S.rounds) S.recordFactor header s.α := by
  have pos := record_pos S
  have h : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  exact b.eventually_seedStorage _ _ pos ((s.rate pos (epochGrowth_bounds S extra).2.2.2.1).trans (by linarith))

/-- The genuine propagated stored-program mass fits the physical selector
and final cell addressing width on that very same processor sequence. -/
theorem JointSchedule.eventually_programSeedStorage {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : SiteSchedule e} {s : EpochScales S a extra}
    (b : JointSchedule.{u} s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      SeedStorage (Fintype.card (Cube D)) n r d (TeamScales.width n s.α) (epochs s.τ n) (S.fanIn^S.rounds) S.publicProgramFactor header s.α := by
  have pos : 0 < S.publicProgramFactor := by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor
    positivity
  have alpha : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  exact b.eventually_seedStorage _ _ pos ((calibrated_program_rate S s).trans (by linarith))

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenAttainedMeasures

/-! # Physical tape bounds using only the reached epoch and round rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch Shortening Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0451B (combine_congr)

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : Normalized.SiteSchedule e) (start w : ℕ)

/-- Bounds on real increments are needed only up to the selected terminal epoch. The
estimate counts every earlier parallel child, with exact physical capacities at both
outer boundaries and inner source stages. -/
theorem measure_bounds (M : Measure) (base : Format) (T C : ℕ)
    (initial : M.count base ≤ C*physicalRows (boundaryShape S start 0))
    (subdiv : ∀ t < T, subIncrement S start w M t ≤ C*physicalRows (before S start t 0))
    (fresh : ∀ t < T, ∀ j < S.rounds, roundIncrement S start w M t j ≤ C*physicalRows (before S start t (j+1))) :
    (∀ t ≤ T, M.count (epoch S start w base t) ≤
      ((t*(S.rounds+1)+1)*C)*physicalRows (boundaryShape S start t)) ∧
    ∀ t < T, ∀ j ≤ S.rounds, M.count (stage S start w base t j) ≤
      ((t*(S.rounds+1)+j+2)*C)*physicalRows (before S start t j) := by
  let sub := fun t => if t<T then subIncrement S start w M t else 0
  let new := fun t j => if t<T ∧ j<S.rounds then roundIncrement S start w M t j else 0
  have su (t) : sub t ≤ C*physicalRows (before S start t 0) := by
    dsimp only [sub]; split
    · exact subdiv t (by assumption)
    · exact Nat.zero_le _
  have fr (t j) : new t j ≤ C*physicalRows (before S start t (j+1)) := by
    dsimp only [new]; split
    · rename_i h
      exact fresh t h.1 j h.2
    · exact Nat.zero_le _
  have bounds := historySlots_le S start (M.count base) C sub new initial su fr
  have compare (t baseSize j : ℕ) (ht : t<T) (hj : j≤S.rounds) :
      combineSlots S.fanIn (roundIncrement S start w M t) baseSize j =
        combineSlots S.fanIn (new t) baseSize j :=
    combine_congr _ _ _ _ _ (fun i h => (ite_eq_left (And.intro ht (h.trans_le hj))).symm)
  have prev (t : ℕ) (ht : t≤T) : M.count (epoch S start w base t) =
      epochSlots S.fanIn S.rounds sub new (M.count base) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have lt : t<T := ht
      rw [epoch_next,stage_from_epoch_count S start w M base t S.rounds le_rfl,ih lt.le,epochSlots]
      simp only [sub,ite_eq_left lt]
      exact compare t _ _ lt le_rfl
  refine ⟨fun t ht => (prev t ht).trans_le (bounds.1 t),?_⟩
  intro t ht j hj
  have atNode := stage_from_epoch_count S start w M base t j hj
  rw [prev t ht.le,compare t _ j ht hj] at atNode
  have source : sub t = subIncrement S start w M t := ite_eq_left ht
  rw [←source] at atNode
  exact atNode.trans_le (bounds.2 t j)

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenSchemaBounds

/-! # Complete rosters and field-size bounds on the true selected tape formats

Every source row type enumerates its complete fixed rectangle. The template's
nine-field bindings and finite main packets keep a uniform scalar-count cap,
and every stored field retains its producing stage's bit width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Shortening

/-- Physical roster completeness and the two bounds required by the final packet compiler. -/
structure Format.Bounded (S : Format) (cap W : ℕ) : Prop where
  /-- The physical roster contains as many entries as there are reserved row slots. -/
  roster : S.schema.rows.length = Fintype.card S.Rows
  /-- Each row's scalar tag vector fits the fixed relocation and packet-row capacity. -/
  fields : ∀ r, (S.schema.tags r).length ≤ cap
  /-- Its original scalar operands can be widened to the final word width. -/
  width : ∀ r, S.schema.width r ≤ W

variable {cap W : ℕ}

/-- Concatenating two real sources preserves completeness, field sizes, and widths. -/
theorem Format.Bounded.append {S T : Format} (hS : S.Bounded cap W) (hT : T.Bounded cap W) :
    (S.append T).Bounded cap W := by
  constructor
  · exact (S.schema.append_length T.schema).trans ((congrArg₂ (·+·) hS.roster hT.roster).trans
      (Measure.slots.append S T).symm)
  · rintro (r|t)
    · exact hS.fields r
    · exact hT.fields t
  · rintro (r|t)
    · exact hS.width r
    · exact hT.width t

/-- Parallel copies duplicate the whole roster while keeping each row's own word widths. -/
theorem Format.Bounded.parallel {S : Format} (hS : S.Bounded cap W) (k : ℕ) :
    (S.parallel k).Bounded cap W := by
  exact ⟨(S.schema.parallel_length k).trans ((congrArg (k*·) hS.roster).trans (Measure.slots.parallel S k).symm),
    fun r => hS.fields r.2,fun r => hS.width r.2⟩

/-- Every occupied bottom record or reserved hole has exactly its original scalar layout. -/
theorem Format.bounded_bottom {V : Type} [Fintype V] (rs : V → List CellSparse.Record) (holes w : ℕ)
    (tags : ∀ v, ∀ r ∈ rs v, (marked r).length ≤ cap) (width : w ≤ W) :
    (Format.bottom rs holes w).Bounded cap W :=
  ⟨bottom_length rs holes w,bottom_tags rs holes w cap tags,fun _ => width⟩

/-- Every new original endpoint or interior relay of the physical subdivision has nine scalar fields. -/
theorem Format.bounded_subdivision (m np extra w : ℕ) (nine : 9 ≤ cap) (hw : w ≤ W) :
    (Format.subdivision m np extra w).Bounded cap W := by
  refine ⟨subdivision_length w m np extra,fun r => ?_,fun _ => hw⟩
  change (List.ofFn Layer.kind).length ≤ _
  simpa only [List.length_ofFn] using nine

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The entire three-block update fits the stated cap even on malformed or rejected branch pins. -/
theorem bounded_fresh (A : Type) [Fintype A] (old np w : ℕ) (nine : 9 ≤ cap)
    (main : birthTagBound e (0,false) ≤ cap) (hw : w ≤ W) : (freshFormat e A old np w).Bounded cap W := by
  let l := Format.ofSchema (LayerRows.schema old D np w)
  let b := Format.ofSchema (Birth.schema e (0,false) A w)
  let h := Format.ofSchema (HookTape.schema old D w)
  have hl : l.Bounded cap W := by
    refine ⟨layer_length w old D np,fun _ => ?_,fun _ => hw⟩
    change (List.ofFn Layer.kind).length ≤ _
    simpa only [List.length_ofFn] using nine
  have hb : b.Bounded cap W := ⟨birth_length w e (0,false) A,
    fun r => (birth_tags w e (0,false) A r).trans main,fun _ => hw⟩
  have hh : h.Bounded cap W := ⟨hook_length w old D,fun _ => nine,fun _ => hw⟩
  exact hl.append (hb.append hh)

/-- Completeness of the original child tape and the fixed template caps suffice at the next round. -/
theorem Format.Bounded.round {S : Format} (h : S.Bounded cap W) (A : Type) [Fintype A] (k old np w : ℕ)
    (nine : 9 ≤ cap) (main : birthTagBound e (0,false) ≤ cap) (hw : w ≤ W) :
    (Format.round e A k old np w S).Bounded cap W :=
  (h.parallel k).append (bounded_fresh e A old np w nine main hw)

end Packing.Inherited.FrozenTape

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch Shortening Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : Normalized.SiteSchedule e) (start w : ℕ)
variable {cap W : ℕ} (nine : 9 ≤ cap) (main : birthTagBound e (0,false) ≤ cap) (hw : w ≤ W)

include nine main hw

/-- Preservation of exact rosters, tag cap and source width throughout one attained inner path. -/
theorem stage_from_epoch_bounded (base : Format) (t : ℕ) (prior : (epoch S start w base t).Bounded cap W)
    (j : ℕ) (hj : j ≤ S.rounds) : (stage S start w base t j).Bounded cap W := by
  induction j with
  | zero =>
    rw [stage_zero]
    exact prior.append (Format.bounded_subdivision _ _ _ w nine hw)
  | succ j ih =>
    rw [stage_next S start w base t ⟨j,hj⟩,innerRound]
    let A := Seeds S.source S.last (S.high (EnrichedOuter.offset S start t)) ⟨j,hj⟩
    let m := S.fanIn*(before S start t j).edges
    let n := Parallel.nestedCapacity S.fanIn (portSlots S start t 0) (j+1)
    have h := (ih (Nat.le_of_succ_le hj)).round e A S.fanIn m n w nine main hw
    apply Eq.mp _ h
    apply congrArg (fun T : Format => T.Bounded cap W)
    exact congrArg (fun fin => @Format.round _ _ _ _ _ e A fin S.fanIn m n w (stage S start w base t j))
      (Subsingleton.elim _ _)

/-- Roster length and per-row physical field bounds on every boundary and every inner stage. -/
theorem all_bounded (base : Format) (initial : base.Bounded cap W) :
    (∀ t, (epoch S start w base t).Bounded cap W) ∧
      ∀ t j, j ≤ S.rounds → (stage S start w base t j).Bounded cap W := by
  have outer (t : ℕ) : (epoch S start w base t).Bounded cap W := by
    induction t with
    | zero => exact initial
    | succ t ih =>
      rw [epoch_next]
      exact stage_from_epoch_bounded S start w nine main hw base t ih S.rounds le_rfl
  exact ⟨outer,fun t j hj => stage_from_epoch_bounded S start w nine main hw base t (outer t) j hj⟩

/-- The list traversed by the actual public geometry compiler has the exact cardinality charged
in the carry-cost proof, for every attained inner step of every complete epoch. -/
theorem stage_roster (base : Format) (initial : base.Bounded cap W) {T t : ℕ}
    (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) (j : ℕ) (hj : j ≤ S.rounds) :
    (stage S start w base t j).schema.rows.length = priorSlots S start (Fintype.card base.Rows) t j :=
  ((all_bounded S start w nine main hw base initial).2 t j hj).roster.trans
    (stage_slots S start w base deep ht j hj)

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCubePublicationRoom

/-! # Actual optimizer scores and compact directory words at the joint schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}

/-- A single selected logarithmic-power word pays the address field width
and the full squared logarithm of the native label arithmetic. -/
theorem JointSchedule.eventually_directory_word (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop, let L := logWidth (stretch b.ρ n) n
      16*(L+2) ≤ b.physical.word n ∧ L^2 ≤ b.physical.word n := by
  filter_upwards [eventually_ge_atTop (2^32),eventually_ge_atTop 1] with n large hn
  intro L
  let r := stretch b.ρ n
  have hr := stretch_one b.ρ n
  have lo : 32 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth n r,
      ← Nat.clog_pow 2 32 (by decide)]
    exact Nat.clog_mono_right _ (large.trans ((show n ≤ 2*n by omega).trans (Nat.le_mul_of_pos_right _ hr)))
  have lower : 16*(L+2) ≤ L^2 := by
    have k := Nat.mul_le_mul_right L lo
    rw [pow_two]
    omega
  have square : L^2 ≤ b.physical.word n :=
    Nat.pow_le_pow_right (by omega : 0 < L) (by omega : 2 ≤ (E+1)+1)
  exact ⟨lower.trans square,square⟩

/-- The true initial cover supplies at least one tile per processor, while
the number of inherited bundles never exceeds the physical team count. -/
theorem JointSchedule.eventually_directory_cover (b : JointSchedule.{u} s E dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let V := CoverScale.sites (Epoch.Cube D) (CoverScale.initialDepth (Epoch.Cube D) r n)
      r ≤ V ∧ V ≤ r*n ∧ (epochCopies S)^(epochs s.τ n) ≤ b.physical.teamsPred n+1 := by
  filter_upwards [b.eventually_lengths 0,eventually_rpow_gap (by norm_num : (0:ℝ) < 9/10)
    (CoverScale.factor (Epoch.Cube D)),eventually_ge_atTop 1] with n length cut hn
  intro r V
  rw [Real.rpow_zero,mul_one] at cut
  have fpos : (0:ℝ) < CoverScale.factor (Epoch.Cube D) := by
    exact_mod_cast zero_lt_one.trans (CoverScale.one_lt_factor (Epoch.Cube D))
  have low : (r:ℝ) ≤ V := ((le_div_iff₀ fpos).mpr (mul_le_mul_of_nonneg_left cut (by positivity))).trans
    length.cover.2.2.1.le
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have high := length.cover.2.2.2.1.trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le one (by norm_num : (9/10:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)) (Nat.cast_nonneg r))
  have copies : 1 ≤ TeamScales.width n s.α := by
    have αpos : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
    apply Nat.le_floor
    simpa using Real.one_le_rpow one αpos.le
  refine ⟨by exact_mod_cast low,by exact_mod_cast high,?_⟩
  rw [(b.sizes hn).1]
  exact Nat.le_mul_of_pos_left _ copies

/-- The calibrated signed geometry bounds both the concrete packed label score
and every compact seven-word directory field. The size test here is the output
length of the actual geometry exporter. Its address bounds use the real final
cell and cable counts supplied to that exporter. -/
theorem JointSchedule.eventually_cube_publication_room {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let w := b.physical.word n
      let R := b.physical.teamsPred n+1
      let ξ := (s.τ:ℝ)/5
      let X := exterior ξ r n
      let V := CoverScale.sites (Epoch.Cube D) (CoverScale.initialDepth (Epoch.Cube D) r n)
      ∀ (dir : Directory.Layout) (slots wires base profile gates outputs width cables cells gap : ℕ),
        dir.DestinationBounds → dir.teams = R → dir.processors = r → dir.sites = V →
        dir.entries = (epochCopies S)^(epochs s.τ n)*V → dir.literal = literal s.α n →
        dir.link = TeamScales.link ξ R n → dir.block = blockWidth slots V →
        0 < slots → r*dir.literal ≤ slots → slots ≤ r*n → dir.description ≤ dir.literal/2 →
        dir.entries*dir.description ≤ dir.teams*r*(dir.literal/2) → gap ≤ n^2 → wires ≤ 2*R*X →
        let live := dir.teams*dir.sites
        let fresh := base+7*dir.candidates
        let origin := GeometryAdvice.Allocation.dest fresh profile gates outputs width
        let stop := GeometryAdvice.Allocation.stop fresh profile gates outputs width w
        let table := RoutingOutputs.bases origin cables cells dir.entries
        cables*3+RoutingOutputs.count cables cells dir.entries live+((cells+(dir.entries+cells))+37) ≤ outputs →
        stop ≤ 2*r*n → stop < 2^w →
        Cube.LabelIndex.wordEnvelope (Cube.labelCount s.α (cube.pred+1) n)
          (wires+dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^w ∧
        fresh ≤ origin ∧ RoutingOutputs.controlsBase origin cables cells dir.entries live+36 < 2^w ∧
        TeamScales.width n (1/5)+gap+dir.entries*dir.description ≤ 3*(r*n)^2 ∧
        Directory.ISA.wordBound (Directory.ISA.placementBound dir table.privatePairs table.livePairs (3*(r*n)^2)) < 2^w := by
  have αpos : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τpos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have ξpos : 0 ≤ (s.τ:ℝ)/5 := by positivity
  have optimizer := Cube.LabelIndex.eventually_publication_words αpos (cube.pred+1) s.alpha_cube ξpos s.label_slack.1
  filter_upwards [b.eventually_directory_word,b.eventually_directory_cover,b.eventually_cube_primitives cube,
    optimizer,eventually_ge_atTop 1] with n machine cover scaled label hn
  intro r w R ξ X V dir slots wires base profile gates outputs width cables cells gap bound teams proc sites
    entries literalEq linkEq blockEq pos enough short desc tail gapFit wire live fresh origin stop table out stopBound stopFit
  have team : dir.teams ≤ n := teams ▸ scaled.2.2.1
  have actual := label dir w wires bound literalEq team (proc ▸ machine.2) (by simpa only [teams,proc] using wire)
  have bundles : dir.entries ≤ dir.teams*dir.sites := by
    rw [entries,teams,sites]
    exact Nat.mul_le_mul_right _ cover.2.2
  exact ⟨actual.2.2,output_directory_room dir hn (stretch_one ..) αpos.le ξpos team proc bound.fields
    literalEq (teams ▸ linkEq) (sites ▸ cover.1) (sites ▸ cover.2.1) (sites ▸ blockEq) pos enough short
    desc bundles tail gapFit machine.1 out stopBound stopFit⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end
