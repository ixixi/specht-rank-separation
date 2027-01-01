module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0473
public import OAI.Computability.BorderVNP.PlaneProof.S0472
public import OAI.Computability.BorderVNP.PlaneProof.S0475
public import OAI.Computability.BorderVNP.PlaneProof.S0474
public import OAI.Computability.BorderVNP.PlaneProof.S0394
public import OAI.Computability.BorderVNP.PlaneProof.S0368
public import OAI.Computability.BorderVNP.PlaneProof.S0476B
public import OAI.Computability.BorderVNP.PlaneProof.S0441

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointFiberColumn

/-! # The accepted native path fiber and its signed prime-field column -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 1200000

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueIndex TeamContraction ProcessorSlots
open RoutingISA RoutingISA.Evaluator CellMacro.Generator BorderVNP.Cube
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {teamPred r multBits tally w pin exp : ℕ} (reader : ChosenReader chart (teamPred+1) r multBits tally w pin)

local notation "h" => pairedTableParameters (k+1) s
local notation "Raw" => (Fin ((h+2)*pin) → Bool)
local notation "Idx" => Index (Fin (Module.finrank (ZMod R.p) chart.E)) (Fin h) (chart.pinRadius (teamPred+1) r)
local notation "Counts" => Tally (Fin (teamPred+1)) (Fin h) (G.Entry ⊕ ι) exp

variable {dim box lanes selectors symbols n : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    {gen : Fragment IO} {X : Type} [Fintype X] (S : X → Fin (teamPred+1) → PositiveTeam id gen n w)
    (joint : ∀ x (a : (u : Fin (teamPred+1)) → (S x u).Prefix), JoinedCells (fun u => (S x u).pub)
      (fun u => (S x u).postMemory) (fun u => (S x u).generated) a)
    (Path : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Type) [∀ b, Fintype (Path b)]
    (assigned : ∀ b, Path b → Tally (Fin (teamPred+1)) (Fin (pairedTableParameters (k+1) s)) (G.Entry ⊕ ι) exp)

/-- Path-level data for a live native column. The bijection accounts for the
entire exterior, all private pin guesses, public profiles, cube selectors,
shared and local bits, owned cell witnesses and subtotal checks. The memory
image refers to the actual output of the unique finishing run on that path. -/
structure NativeColumnFiber (j : Idx) where
  /-- Decode every accepted complete native assignment, with its inverse. -/
  path : AcceptedExterior S joint ≃ (Σ b : Raw, Path b)
  /-- Passing Boolean private validators contribute unit sign on these cells. -/
  cellSign : ∀ a : AcceptedExterior S joint, (joint a.1 a.2.val.1).privateWeight a.2.val.2 = 1
  /-- The finish stage retained each processor's literal team number. -/
  team : ∀ (a : AcceptedExterior S joint) u, ((S a.1 u).finish (a.2.val.1 u) (a.2.property.2 u)).val.2.2
    ((S a.1 u).pub 0).val = u.val
  /-- Physical lead input to the installed finite-field reader. -/
  image : ∀ a : AcceptedExterior S joint, let p := path a
    let t := assigned p.1 p.2
    ReaderImage reader (S a.1 0).pub ((S a.1 0).finish (a.2.val.1 0) (a.2.property.2 0)).val.2.2 p.1
      ((boxPinCodec h reader.rankFits reader.boxFits).encode j) t.exponents (fun l => ∑ u, t.counts u l)

/-- Sum the values of the complete physical preparations using their decoded
rows and genuine reader-memory images. An invalid substituted raw code is
handled by the reader's real zero contribution. -/
theorem NativeColumnFiber.sum {j : Idx} (F : NativeColumnFiber reader S joint Path assigned j)
    (bounds : ∀ b a, let t := assigned b a
      ResidueIndex.Fits (chart.pinRadius (teamPred+1) r) (parameterShift t.exponents) ∧
      (∀ i, t.exponents i < 2^tally) ∧ (∀ l, ∑ u, t.counts u l < 2^multBits) ∧
      (∀ l, ∑ u, t.counts u l < 2^tally)) :
    let codec := boxPinCodec h reader.rankFits reader.boxFits
    ((∑ a : AcceptedExterior S joint, positiveWeight (S a.1) (joint a.1) a.2.val : ℤ) : ZMod R.p) =
      ∑ i : Idx, ∑ a : Path (codec.encode i), entryWeight R.p (Module.finBasis (ZMod R.p) chart.E)
        (chart.pinRadius (teamPred+1) r) (R.p^reader.power) (pow_pos R.prime.pos reader.power)
        (signedEquations chart.E k s ord chart.advice) (assigned (codec.encode i) a).exponents i j
        ((assigned (codec.encode i) a).coefficient chart.gadgets) := by
  intro codec
  let amount := fun (b : Raw) (a : Path b) (i : Idx) => entryWeight R.p (Module.finBasis (ZMod R.p) chart.E)
    (chart.pinRadius (teamPred+1) r) (R.p^reader.power) (pow_pos R.prime.pos reader.power)
    (signedEquations chart.E k s ord chart.advice) (assigned b a).exponents i j ((assigned b a).coefficient chart.gadgets)
  rw [Int.cast_sum]
  refine (Fintype.sum_equiv F.path _ (fun p => (codec.decode p.1).elim 0 (amount p.1 p.2)) ?_).trans ?_
  · intro a
    let p := F.path a
    obtain ⟨range,powers,mult,gadgets⟩ := bounds p.1 p.2
    exact joint_entry reader (S a.1) (joint a.1) a.2.val a.2.property p.1 j (assigned p.1 p.2)
      (F.cellSign a) (F.team a) (F.image a) range powers mult gadgets
  · rw [Fintype.sum_sigma]
    exact codec.sum_decode_paths Path amount

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedBundleSortRoom

/-! # Dimensions of the actual six-word bundle sort and description prefix scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Epoch TeamScales Packing DeckGrid Inherited Filter ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

private theorem padded_scans {J desc h cells : ℕ} (hh : 64≤h) (volume : J*desc ≤ 3*h^2+1)
    (positive : 1≤desc) (short : desc ≤ h) (small : cells ≤ h) :
    2^Nat.clog 2 J*desc < h^3 ∧ 2^Nat.clog 2 (cells+6*J+cells) ≤ h^3 := by
  have size : J ≤ J*desc := Nat.le_mul_of_pos_right _ positive
  have sq : h ≤ h^2 := (Nat.le_mul_of_pos_left h (by omega)).trans_eq (pow_two _).symm
  have cube : 64*h^2 ≤ h^3 := (Nat.mul_le_mul_right _ hh).trans_eq (by ring)
  have cost := Nat.mul_le_mul_right desc (CellPacketGeometry.LiveWords.pow_clog_le J)
  rw [show 2*(J+1)*desc=2*(J*desc)+2*desc by ring] at cost
  have pad := CellPacketGeometry.LiveWords.pow_clog_le (cells+6*J+cells)
  omega

private theorem birth_le_field {siteMass storage birth other room : ℕ}
    (h : max (15*siteMass) storage + max (max birth other) (max 1 (15*siteMass))+1 < room) :
    birth < room := by omega

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- Header constituent widths, original-description scan, and the padded
sort of six fields plus two markers for every real cell all fit the very
same native word as the signed packet. -/
theorem JointSchedule.eventually_signed_bundle_sort_room (b : JointSchedule s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let T := epochs s.τ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let axes := Fintype.card (Cube D)
      let J := (epochCopies S)^T*GridHosts.tileCount axes d
      let copies := width n s.α
      let cap := seedBoxCapacity n r axes d (Fintype.card (Direction axes))
      let desc := seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget cap)
      ∀ w ≥ 60*logWidth r n, ∀ cells ≤ r*n,
        copies < 2^w ∧ cap < 2^w ∧ desc < 2^w ∧ 2^Nat.clog 2 J*desc < 2^w ∧
          cells < 2^(60*logWidth r n) ∧ 2^Nat.clog 2 (cells+6*J+cells) ≤ 2^w := by
  filter_upwards [b.eventually_signed_original_bank header,b.eventually_signed_description_fit header,
    b.eventually_frozen_operand_room header (fun _ => 0),eventually_ge_atTop 64] with n charges length operands hn
  intro r T d axes J copies cap desc w hw cells hc
  let H := logWidth r n
  let h := 2^H
  have hr := stretch_one b.ρ n
  have rn : r*n ≤ h := by
    have pos : 2*r*n ≤ 2^H := by
      rw [show 2*r*n = 2*n*r by ring]
      dsimp only [H]
      rw [Shortening.PublicCapacity.public_logWidth]
      exact Nat.le_pow_clog (by decide) _
    have le : r*n ≤ 2*r*n := by nlinarith only
    exact le.trans pos
  have nh : n≤h := (Nat.le_mul_of_pos_left _ hr).trans rn
  have digits := operands w hw
  have low : max 2 (max copies cap) < 2^w := birth_le_field digits.1
  have charged := charges (fun _ : Fin J => (0 : Fin 1)) 0 0 0 (Nat.zero_le _) (Nat.zero_le _)
  change 0+0+(∑ _ : Fin J, if (0 : Fin 1)=0 then desc else 0) ≤ 3*(r*n)^2+1 at charged
  have raw : J*desc ≤ 3*(r*n)^2+1 := by
    simpa only [ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.zero_add] using charged
  have bigger : 3*(r*n)^2+1 ≤ 3*h^2+1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rn 2)) 1
  have lib : 0 < BottomGridBank.bodyBudget cap := by
    unfold BottomGridBank.bodyBudget
    exact Nat.mul_pos (by omega) (by omega)
  have positive : 0<desc := lib.trans_le ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have fits := padded_scans (hn.trans nh) (raw.trans bigger) positive (length.trans nh) (hc.trans rn)
  have Hpos : 1≤H := (GeometryAdviceRate.indexWidths hr (by omega : 1≤n)).1
  have power : h^3 ≤ 2^(60*H) := (pow_mul 2 H 3).symm.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have farther : 2^(60*H) ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
  have up : h < 2^(60*H) := Nat.pow_lt_pow_right (by decide : 1<2) (by omega)
  exact ⟨by omega,by omega,(length.trans nh).trans_lt (up.trans_le farther),
    fits.1.trans_le (power.trans farther),(hc.trans rn).trans_lt up,fits.2.trans (power.trans farther)⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentRowsSparsePatch

/-! # The sparse reader after the native task and supplemental writers

The task producer replaces the owned count and emits the true seven-word
rows. The supplemental loop changes only the four descriptor triples and
the merged counter belonging to each of those rows. The sparse reader can
therefore read its controller, its dense pointers, and its physical inputs
from the chronological output of both programs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM CellPacket.Supplement.Batch TypedTaskBuilder DiagonalTallyAllocation

/-- The true typed producer image and the geometry of its supplemental patch. -/
structure SparsePatch {w : ℕ} (Site : Type) (rows : CellControlRows.Layout) (src : ℕ → ℕ) where
  /-- Word memory returned by the typed-task producer. -/
  built : Memory w
  /-- Descriptor geometry of each globally numbered cell. -/
  placed : ℕ → CellPacket.Placed Site
  /-- Address of the original public geometry records. -/
  geometry : ℕ → ℕ
  /-- Supplemental records of each cell. -/
  extra : ℕ → List CellSparse.Record
  room : rows.toLayout.Room src w
  image : readings built = rows.toLayout.published src
  span : ∀ c < rows.cells, src (rows.sorted+rows.padded+(rows.stops+c))-src (rows.sorted+rows.padded+c)-1 =
    3*((placed c).parts.length+3)

variable {w : ℕ} {Site : Type} {rows : CellControlRows.Layout} {src : ℕ → ℕ}

/-- Actual contents after all merged-count and descriptor stores. -/
noncomputable def SparsePatch.memory (x : SparsePatch (w:=w) Site rows src) : Memory w :=
  written x.built (fun i => (produced rows src x.placed x.geometry x.extra i).cell) (rows.before src rows.cells)

/-- Outside the actual sorted descriptor bank and the merged-count column,
any word retains the value emitted by the native seven-word writer. -/
theorem SparsePatch.preserved (x : SparsePatch (w:=w) Site rows src) (addr : ℕ)
    (sorted : addr < rows.sorted ∨ rows.sorted+rows.padded ≤ addr)
    (merged : addr < rows.merged ∨ rows.merged+rows.cells ≤ addr) :
    readings x.memory addr=readings x.built addr := by
  apply congrArg Fin.val (preserve x.built _ (i:=0) (Nat.zero_le _) addr ?_)
  intro j _ hj
  have bound := (global_spec rows.toLayout src hj).1
  obtain ⟨mrg,_,stop,start⟩ := produced_addresses rows src x.placed x.geometry x.extra x.room hj x.span
  let o := produced rows src x.placed x.geometry x.extra j
  change addr ≠ o.layout.merged ∧ (addr < o.layout.tail ∨ o.layout.tail+12 ≤ addr)
  change o.layout.merged=rows.merged+globalCell rows.toLayout src j at mrg
  rw [mrg]
  change globalCell rows.toLayout src j < rows.cells at bound
  exact ⟨by omega,by rcases sorted with h|h; exact .inl (h.trans_le start); exact .inr (stop.le.trans h)⟩

/-- The previous value survives both writers outside their explicit store intervals. -/
theorem SparsePatch.original (x : SparsePatch (w:=w) Site rows src) (addr : ℕ)
    (sorted : addr < rows.sorted ∨ rows.sorted+rows.padded ≤ addr)
    (merged : addr < rows.merged ∨ rows.merged+rows.cells ≤ addr)
    (clear : ¬ rows.outputAt addr) : readings x.memory addr=src addr := by
  rw [x.preserved addr sorted merged,x.image,task_published_outside _ _ addr clear]

/-- The addressed dense-bank start and full raw extent come from the two
words of the true owned seven-word row. -/
theorem SparsePatch.dense_task (x : SparsePatch (w:=w) Site rows src)
    (sorted : rows.sorted+rows.padded ≤ rows.tasks) (merged : rows.merged+rows.cells ≤ rows.tasks)
    {i : ℕ} (owned : i < rows.before src rows.cells) :
    let c := globalCell rows.toLayout src i
    readings x.memory (rows.tasks+7*i+2)=src (rows.banks+2*c+1) ∧
      readings x.memory (rows.tasks+7*i+3)=src (rows.offsets+2*rows.cables+c)+src (rows.tails+c) := by
  intro c
  obtain ⟨hc,ho,rank⟩ := global_spec rows.toLayout src owned
  have field (k : Fin 7) : readings x.memory (rows.tasks+7*i+k.val) =
      (rows.row src c)[k.val]'(by exact k.isLt) := by
    have above := x.room.outputs.2
    change rows.frame+112≤rows.tasks at above
    rw [x.preserved _ (.inr (by omega)) (.inr (by omega)),x.image,TypedTaskBuilder.Layout.published,
      Function.update_of_ne (by omega : rows.tasks+7*i+k.val ≠ rows.frame+90),←rank]
    exact rows.toLayout.image_word src x.room hc le_rfl ho k
  exact ⟨field 2,field 3⟩

variable (a : Layout) {team frame offsets ctl live ports : ℕ}
local notation "R" => a.controlRows team frame offsets ctl live ports

/-- Absolute address order of the geometry and the count reservations. -/
structure Layout.SparsePlacement (a : Layout) (frame ctl : ℕ) : Prop where
  beforeControl : frame+112 ≤ ctl
  primary : frame+112 ≤ a.p.sorted
  controller : ctl+37 ≤ a.p.sorted ∨ a.p.sorted+a.p.padded ≤ ctl
  beforeBank : ctl+37 ≤ a.cube.cellBank
  sortedBank : a.p.sorted+a.p.padded ≤ a.cube.cellBank
  cells : a.cube.cells ≤ a.p.report.cells

/-- Order of the occupied native bank, fragment arrays, merged counters,
six-word headers and typed tables in the single signed reservation. -/
theorem Layout.sparse_order (cells : a.cube.cells ≤ a.p.report.cells) :
    a.cube.cellBank ≤ a.cube.stop ∧ a.cube.stop ≤ a.fragments.start ∧ a.fragments.limit ≤ a.before.merged ∧
    a.before.merged+a.cube.cells ≤ a.before.six ∧ a.before.six+6*a.cube.cells ≤ a.before.limit ∧
    a.before.limit ≤ (a.tasks 0 0 0 0).tasks := by
  have below : a.cube.stop ≤ a.fragments.start := by
    change a.cube.stop ≤ CubeConstants.arenaEnd a.cube.stop a.id
    unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  have bounds : a.before.bound.cells=a.p.report.cells := rfl
  refine ⟨Nat.le_add_right ..,below,?_,?_,?_,Nat.le_add_right ..⟩
  · change a.before.start ≤ a.before.merged
    unfold BeforeTasks.merged BeforeTasks.counters BeforeTasks.supplement BeforeTasks.tailWidths; omega
  · unfold BeforeTasks.six BeforeTasks.four; omega
  · unfold BeforeTasks.limit BeforeTasks.bundleTable BeforeTasks.ranges; omega

/-- The three frame words and six indirect controls are physically present
after the two writers, including the newly published count in slot 90. -/
theorem SparsePatch.loaded_in_arena (x : SparsePatch (w:=w) Site (R) src)
    (place : a.SparsePlacement frame ctl) (fields : (R).toLayout.Fields src)
    (controls : ∀ k : Fin 37, k.val ≠ 29 → src (ctl+k.val)=a.controls k.val) :
    (SparseExterior.batchLayout a frame ctl ((R).before src (R).cells)).Loaded (readings x.memory) := by
  have order := a.sparse_order place.cells
  have extent : a.fragments.start ≤ a.fragments.limit := by rw [a.fragments.footprint]; omega
  have below : a.cube.cellBank ≤ (R).merged := order.1.trans (order.2.1.trans (extent.trans order.2.2.1))
  have primary (k : ℕ) (hk : k<112) : readings x.memory (frame+k)=readings x.built (frame+k) :=
    x.preserved _ (.inl (lt_of_lt_of_le (by omega : frame+k<frame+112) place.primary))
      (.inl (by have := place.beforeControl; have := place.beforeBank; omega))
  have scalars (k : ℕ) (hk : k<37) (ne : k≠29) : readings x.memory (ctl+k)=a.controls k := by
    have address : ctl+k < a.cube.cellBank := lt_of_lt_of_le (show ctl+k < ctl+37 by omega) place.beforeBank
    have sorted : ctl+k < (R).sorted ∨ (R).sorted+(R).padded ≤ ctl+k := by
      change ctl+k<a.p.sorted ∨ a.p.sorted+a.p.padded≤ctl+k
      rcases place.controller with h|h <;> omega
    apply (x.original _ sorted (.inl (address.trans_le below)) ?_).trans (controls ⟨k,hk⟩ ne)
    have call : (R).merged ≤ (R).calls := (a.task_bounds team frame offsets ctl).1
    have tasks : (R).merged ≤ (R).tasks := (a.task_bounds team frame offsets ctl).2.1
    have head := place.beforeControl
    change ¬(((R).tasks ≤ ctl+k ∧ _) ∨ (∃ c < (R).cells,ctl+k=(R).calls+3*c) ∨ ctl+k=frame+90)
    rintro (⟨_,_⟩|⟨c,_,_⟩|_) <;> omega
  have base (k : ℕ) (small : k<112) (other : k≠90) : readings x.memory (frame+k)=src (frame+k) := by
    rw [primary k small,x.image]; exact (R).toLayout.published_field src x.room other small
  refine ⟨?_,(base 89 (by decide) (by decide)).trans fields.outer.2.2.2.2.2.2.1,
    (base 92 (by decide) (by decide)).trans fields.outer.2.2.2.2.2.2.2,scalars 17 (by decide) (by decide),
    scalars 31 (by decide) (by decide),scalars 32 (by decide) (by decide),scalars 34 (by decide) (by decide),
    scalars 35 (by decide) (by decide),scalars 36 (by decide) (by decide)⟩
  change readings x.memory (frame+90)=(R).before src (R).cells
  rw [primary 90 (by decide),x.image]
  exact Function.update_self ..

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end
