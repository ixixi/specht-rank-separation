module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0186
public import OAI.Computability.BorderVNP.PlaneProof.S0101
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0066
public import OAI.Computability.BorderVNP.PlaneProof.S0109
public import OAI.Computability.BorderVNP.PlaneProof.S0161
public import OAI.Computability.BorderVNP.PlaneProof.S0067
public import OAI.Computability.BorderVNP.PlaneProof.S0082
public import OAI.Computability.BorderVNP.PlaneProof.S0187

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISAExtendedFrame

/-!
# Installing the second part of the evaluator's scratch frame

The distributed literal stream starts with the residue reader's payload.
The next 81 words, at the physical width, initialize frame positions 31
through 111. The reference column follows in the same stream. This routine
packs only the 81 words, and all other shared words retain their contents.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ExtendedFrame

open VPVNP VPVNP.BurstRAM
open DiagonalTallyBits

/-- Read the delivered bit-bank base, residue payload word count, and machine
width. Compute the suffix address and initialize the ordinary packing ABI. -/
def setup : Code := .block [
  readFrame 48 62 63 28, readFrame 49 62 63 29, readFrame 52 62 63 30,
  .binary .mul 49 49 52, .binary .add 50 48 49, .publicWord 53 0,
  .constant 51 31, .binary .add 53 53 51, .constant 51 81, .constant 63 1]

/-- The fixed instruction fragment installing frame slots 31 through 111. -/
def install : Code := .seq setup pack

/-- The three length-only parameters installed by the preceding ordinary boot. -/
def Loaded (pub : Arg → ℕ) (mem : ℕ → ℕ) (dense entryWords width : ℕ) : Prop :=
  frameField pub mem 28 = dense ∧ frameField pub mem 29 = entryWords ∧ frameField pub mem 30 = width

/-- The dense suffix is in RAM after the entire extended frame. -/
structure Fits (w frame dense entryWords : ℕ) : Prop where
  /-- One sentinel beyond the frame also fits. -/
  frameBound : frame+112 < 2^w
  /-- Actual source and destination do not overlap. -/
  separate : frame+112 ≤ dense
  /-- All 81 machine-word encodings and their end sentinel fit. -/
  inputBound : dense+entryWords*w+81*w < 2^w

private theorem readFrame_safe {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0+f.val < 2^w := by
  simp (config := {decide:=true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits]
  omega

private theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (dense entryWords : ℕ)
    (loaded : Loaded (readings pub) (readings m) dense entryWords w)
    (fit : Fits w (pub 0).val dense entryWords) :
    ∃ es t, Runs pub mac setup s m es t m ∧ traceCost es ≤ setup.slots ∧
      readings t 50 = dense+entryWords*w ∧ readings t 53 = (pub 0).val+31 ∧
      readings t 51 = 81 ∧ readings t 52 = w ∧ readings t 63 = 1 := by
  obtain ⟨h28,h29,h30⟩ := loaded
  have bound : readings pub 0+112 < 2^w := fit.frameBound
  have source := fit.inputBound
  have hw : w ≠ 0 := by rintro rfl; simp at bound
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide:=true}) [setup,Code.block,Code.safeReadOnly,Code.evalNat,readFrame_safe,
      readFrameFixed,addressOp,addressOpFits,h28,h29,h30]
    omega
  obtain ⟨es,t,run,cost,he⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨es,t,run,cost,?_⟩
  rw [he]
  simp (config := {decide:=true}) [setup,Code.block,Code.evalNat,readFrameFixed,addressOp,h28,h29,h30,readings]

/-- Exact scratch image after the fixed-width words have been decoded. -/
def installed {w : ℕ} (m : Memory w) (frame : ℕ) (fields : Fin 81 → Word w) : Memory w :=
  outputMemory m (frame+31) ((List.ofFn fields).map BurstRAM.wordBits)

/-- Every addressed frame word receives its own decoded field. -/
theorem installed_at {w : ℕ} (m : Memory w) (frame : ℕ) (fields : Fin 81 → Word w)
    (i : Fin 81) : installed m frame fields (frame+31+i.val) = fields i := by
  have all := DiagonalResidueRAM.words_after_pack m (frame+31) (List.ofFn fields)
  exact (all ⟨i.val,by simpa only [List.length_ofFn] using i.isLt⟩).trans (by simp only [List.getElem_ofFn])

/-- All addresses outside the new frame preserve their former contents. -/
theorem installed_outside {w : ℕ} (m : Memory w) (frame : ℕ) (fields : Fin 81 → Word w)
    (a : ℕ) (h : a < frame+31 ∨ frame+112 ≤ a) : installed m frame fields a = m a :=
  outputMemory_outside m _ a _ (by simpa [Nat.add_assoc] using h)

/-- Actual native instructions install all 81 scalar fields, preserve the
other words, spend O(w) ticks and take no private guesses or negative signs. -/
theorem install_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (dense entryWords : ℕ) (fields : Fin 81 → Word w)
    (loaded : Loaded (readings pub) (readings m) dense entryWords w)
    (fit : Fits w (pub 0).val dense entryWords)
    (input : WordsAt m (dense+entryWords*w) ((List.ofFn fields).map BurstRAM.wordBits)) :
    ∃ es t, Runs pub mac install s m es t (installed m (pub 0).val fields) ∧
      traceCost es ≤ setup.slots+8*81*(w+1)+8 ∧ ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus := by
  obtain ⟨fs,t,first,cost,h50,h53,h51,h52,h63⟩ := setup_run pub mac s m dense entryWords loaded fit
  let xs := (List.ofFn fields).map BurstRAM.wordBits
  have length : xs.length = 81 := by simp [xs]
  have wordLengths : ∀ b ∈ xs, b.length = w := by
    intro b hb
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
    simp [BurstRAM.wordBits]
  obtain ⟨gs,z,last,trace,_,_,_⟩ := pack_runs pub mac t m xs h50 h53 (h51.trans length.symm) h52
    h63 le_rfl wordLengths (by rw [length]; exact fit.inputBound)
    (by rw [length]; exact fit.frameBound) (Or.inr (by rw [length]; have := fit.separate; omega)) input
  let run : Runs pub mac install s m (fs++gs) z (installed m (pub 0).val fields) := first.seq last
  refine ⟨_,z,run,?_,run.unsigned_events (by decide)⟩
  have len := last.deterministic_cost (by decide)
  have bound := ticks_le 81 w
  have ct := trace.1
  rw [length] at ct
  change RAMBuckets.cost _ (fs++gs) ≤ _
  rw [RAMBuckets.cost_append]
  change traceCost fs + traceCost gs ≤ _
  omega

/-- If the 81-word suffix was placed in the specified processor literals, the
actual advice copy satisfies the input premise of the decoder. -/
theorem suffix_delivered {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout)
    (before after : Memory w) (entryWords : ℕ) (fields : Fin 81 → Word w)
    (image : readings after = a.copied f (readings before) a.count)
    (room : entryWords*w + (((List.ofFn fields).map BurstRAM.wordBits).flatten.length) ≤ a.count)
    (bits : ∀ i : Fin (((List.ofFn fields).map BurstRAM.wordBits).flatten.length),
      (before (a.src f (entryWords*w+i.val))).val =
        (((List.ofFn fields).map BurstRAM.wordBits).flatten[i.val]).toNat) :
    WordsAt after (a.dst+entryWords*w) ((List.ofFn fields).map BurstRAM.wordBits) := by
  apply DiagonalResidueRAM.wordsAt_of_flat
  intro i
  have hi := i.isLt
  change readings after (a.dst+entryWords*w+i.val) = _
  rw [Nat.add_assoc,image,a.copied_at f (readings before) (by omega)]
  exact bits i

end RoutingISA.ExtendedFrame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridPlacement

/-! # Routing a degree-three bit network into a fixed public grid

The integral width bound depends on the endpoint multiplicity, the host diameter
and its site count. The same intermediate choices control the private equality
descriptions and the congestion of all public cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Shortening Finset
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
variable {G J : Type} [Group G] [Fintype G] (place : N.Site → G)
variable (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (step : J → G) (invStep : ∀ j, ∃ k, step k = (step j)⁻¹) (k h : ℕ)

/-- A public integer congestion bound shared by all allowed directed neighbor cables. -/
def cableWidth (G : Type) [Fintype G] (k h : ℕ) : ℕ :=
  8*k*(h+1) + Nat.clog 2 (Fintype.card G)

/-- The host and integer parameters determine the cap using only binary lengths. -/
theorem real_bound_le_cableWidth (G : Type) [Fintype G] [Nonempty G] (k h : ℕ) :
    8*(k:ℝ)*(h+1) + Real.log (Fintype.card G) ≤ cableWidth G k h := by
  simp only [cableWidth,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  apply add_le_add_right
  let m := Nat.clog 2 (Fintype.card G)
  have hh : (Fintype.card G : ℝ) ≤ (2:ℝ)^m := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card G)
  have ht : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ Real.log ((2:ℝ)^m) := Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) hh
    _ = m * Real.log 2 := Real.log_pow ..
    _ ≤ m := by simpa using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m)

/-- The actual ordered walks, with one common public upper bound on all visit totals. -/
structure Routed where
  /-- Sequence of adjacent host sites for every fine wire. -/
  walk : ∀ e : N.Edge, (CayleyPaths.graph step invStep).Walk (place (N.src e)) (place (N.dst e))
  /-- All inserted boxes at a tile, counting each visit separately. -/
  visits : ∀ g, (∑ e, (walk e).support.count g) ≤ cableWidth G k h

/-- Bounded endpoint multiplicity and the host word diameter suffice to choose all the
private routes simultaneously. The choice requires no table contents or scalar values. -/
theorem exists_routed
    (hs : ∀ g, (univ.filter fun e => place (N.src e) = g).card ≤ k)
    (hd : ∀ g, (univ.filter fun e => place (N.dst e) = g).card ≤ k)
    (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    Nonempty (Routed N place step invStep k h) := by
  obtain ⟨walk,hw⟩ := CayleyPaths.exists_walks step invStep (fun e => place (N.src e))
    (fun e => place (N.dst e)) k h hs hd short
  refine ⟨walk,fun g => ?_⟩
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_sum]
  exact (hw g).trans (real_bound_le_cableWidth G k h)

variable {N place step invStep k h} (r : Routed N place step invStep k h)

/-- The physical subdivision used for the exact equality factors in this placement. -/
abbrev wireRoutes := WalkLayout.routes N _ place r.walk position

/-- The private site-to-cell map on all original and inserted equality boxes. -/
abbrev cell := WalkLayout.cells N _ place r.walk position

/-- For a bit network the sum of all crossing widths leaving each cell is bounded by
its total visit count. -/
theorem outgoing_le (unit : ∀ e, N.width e ≤ 1) (g : G) :
    (N.subdivide (wireRoutes position r)).crossingLoad (cell position r) g ≤ cableWidth G k h := by
  apply (WalkLayout.crossingLoad_le N _ place r.walk position g).trans
  apply le_trans _ (r.visits g)
  exact sum_le_sum fun e _ => (Nat.mul_le_mul_right _ (unit e)).trans_eq (one_mul _)

/-- Bounds on private box descriptions can charge each retained original item and at
most five extra records/bit occurrences per route visit (one site and its two one-bit ends). -/
theorem private_records_le [Fintype P] (unit : ∀ e, N.width e ≤ 1)
    (expanded : Bool) (prior payload : N.Site → ℕ) (g : G) :
    localRecords (N.subdivide (wireRoutes position r)) expanded
      (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) (fun v => cell position r v = g) ≤
    localRecords N expanded prior payload (fun v => place v = g) + 5 * cableWidth G k h := by
  rw [WalkLayout.fine_records]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ e, 5 * (r.walk e).support.count g := by
      apply sum_le_sum
      intro e _
      apply Nat.mul_le_mul_right
      have hu := unit e
      cases expanded with
      | false => simp [recordCost]
      | true => simp [recordCost]; omega
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (r.visits g)

variable [Fintype J]
include r

/-- The fine routed network is realized on exactly the public equal-width grid. All
private choices occur inside its site tables. -/
theorem exists_tables {R : Type*} [CommSemiring R] (unit : ∀ e, N.width e ≤ 1) (table : N.Tables R) :
    ∃ t : (N.cayleyGrid place position step (cableWidth G k h)).Tables R,
      ∀ x, (N.cayleyGrid place position step (cableWidth G k h)).value t x = N.value table x := by
  have near (e : (N.subdivide (wireRoutes position r)).CrossingEdge (cell position r)) :=
    (WalkLayout.adjacent N (CayleyPaths.graph step invStep) place r.walk position e).2
  exact N.exists_grid_of_routes position step (cableWidth G k h) table (wireRoutes position r)
    (cell position r) near (outgoing_le position r unit)

/-- The bottom pack on the fixed grid computes the original `b` independent batches
on the same numbered external slots. Only the internal cable widths grow by `b`. -/
theorem exists_bottom_bundle {R : Type*} [CommSemiring R] (unit : ∀ e, N.width e ≤ 1)
    (table : N.Tables R) (b : ℕ) :
    ∃ t : (N.cayleyGrid place position step (cableWidth G k h)).Tables R,
      let M := N.cayleyGrid place position step (cableWidth G k h)
      (Pack.mk (M.repeatGrid b) (M.repeatTables b t)).tensor =
        (parallelPacks (fun _ : Fin b => (⟨N,table⟩ : ValuedPack R D bits))).tensor := by
  obtain ⟨t,ht⟩ := exists_tables position r unit table
  refine ⟨t,?_⟩
  funext x
  exact ((N.cayleyGrid place position step (cableWidth G k h)).value_repeatGrid b t x).trans
    ((prod_congr rfl fun i _ => ht (fun p => x (i,p))).trans
      (Network.parallel_value (fun _ : Fin b => N) (fun _ => table) x).symm)

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFinePack

/-! # Returning from grouped external words to the original public bits

A grouped network reads only the lanes assigned to its original ports. Passing its
tables through the fine view therefore recovers their tensor on every setting of
the width-one ports, including layouts with unused lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FineView

open Crossing CellEntries

variable {D : ℕ} {P A : Type} (N : Network D P (fun _ => 1)) (width : A → ℕ)
  (lane : P ↪ Σ a, Fin (width a)) (owner : A → N.Site)
  (aligned : ∀ p, owner (lane p).1 = N.attach p)

/-- Restricting the zero extension to its named lanes recovers every original bit. -/
theorem readExternal_extend (x : Ports (fun _ : P => 1)) :
    Network.readExternal width lane (extend lane x) = x := by
  funext p i
  obtain rfl := Subsingleton.elim i 0
  exact extend_lane lane x p

/-- Grouping the public ports and exposing their fine lanes again preserves the
original contraction for arbitrary local tables and public inputs. -/
theorem value_after_pack {K : Type*} [CommSemiring K] (table : N.Tables K)
    (x : Ports (fun _ : P => 1)) :
    (layout (N.packExternal width owner) lane).value
      (tables _ lane (N.externalTables width lane owner aligned table)) x = N.value table x := by
  rw [value, Network.value_packExternal, readExternal_extend]

variable {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}

/-- The same round trip preserves the polynomial tensor of a tracked term for every
interpretation of the gadgets and every fine input. -/
theorem tracked_tensor_after_pack {K : Type*} [CommSemiring K]
    (t : Tracked Team Param Gadget b N) (values : Gadget → K) (x : Ports (fun _ : P => 1)) :
    ((tracked (N.packExternal width owner) lane (t.packExternal width lane owner aligned)).valued
      values).tensor x = (t.valued values).tensor x := by
  rw [tracked_tensor]
  change (t.valued values).tensor (Network.readExternal width lane (extend lane x)) = _
  rw [readExternal_extend]

end Diagonal.ExternalSew.FineView

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPhysicalClosed

/-!
# Direct physical storage of every prepared histogram

When a finite pattern is preserved by every measured output, the placed
pack itself is the successor state. Its full layout and every local table
are retained definitionally. This supplies the direct program used when
replaying the public interval choices on arbitrary coefficient tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive.Program

open Crossing

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}

/-- Subtype state of actual placed packs whose relative and resource
invariants have been established at this stage. -/
abbrev Prepared (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (n : ℕ) := {p // good n p}

/-- Build the physical program from the closure of the chosen stage
preparations under actual histogram successors. There is no reindexing
in this constructor. -/
noncomputable def ofClosed (e : PaidIdentity K D m)
    (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (step : ∀ (i : Fin b) (c : Fin k → Prepared good i.val),
      PlacedStep m (B i) (depth (i.val+1)) (fun j => (c j).val))
    (closed : ∀ (i : Fin b) (c : Fin k → Prepared good i.val) (q : (step i c).Index e),
      good (i.val+1) ((step i c).result e q)) :
    Program (B := B) e (fun n (p : Prepared good n) => p.val) where
  step := step
  advance i c q := ⟨(step i c).result e q,closed i c q⟩
  tensor _ _ _ _ := rfl
  length _ _ _ := rfl
  concentration _ _ _ := rfl

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzSiteIncidence

/-!
# Incidence concentration for the actual geodesic catalog

The old site count charges each original active wire at both ends. The
subdivided segment count charges each oriented hop once, in the tile of its
midpoint. The normalized ℓ² concentration of these actual counts grows by at
most the size of the fixed subdivision catalog.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Crossing BorderVNP.Shortening Finset
open scoped Classical

variable {I : Type*} [Fintype I] {d D : ℕ} {L h : ℝ} {P R : Type*} {bits : P → ℕ}
  {p : Pack D P bits R} (r : SiteRoutes p I d L)

/-- The active wire indices, preserving distinct cables between the same two sites. -/
abbrev Active := {e : p.layout.Edge // r.active e}

/-- Width of the physical active wires incident at each site, counting both ends. -/
noncomputable def incidence (b : I → Deck (d+1)) : ℝ :=
  (∑ e : r.Active, if r.sourceAddress e.val = b then (p.layout.width e.val : ℝ) else 0) +
  ∑ e : r.Active, if reduceMove d (r.origin (p.layout.dst e.val)) = b then (p.layout.width e.val : ℝ) else 0

/-- The actual quotient tile of an oriented subsegment's midpoint. -/
noncomputable def segmentAddress (hh : 0 < h) (e : r.Active) (j : Fin (hopCount L h)) : I → Deck (d+1) :=
  productAddress d (productProjection (d+1) (translatePoint (r.origin (p.layout.src e.val))
    (framedHop hh (r.step e.val e.property,j)).center))

/-- Width of the subdivided segments binned by their actual geometric midpoint tiles. -/
noncomputable def midpointBits (hh : 0 < h) (b : I → Deck (d+1)) : ℝ :=
  ∑ e : r.Active, ∑ j : Fin (hopCount L h), if r.segmentAddress hh e j = b then (p.layout.width e.val : ℝ) else 0

/-- The initial `X` in the midpoint metric is bounded by the catalog size times the initial
`Xsite`. Both expressions use exactly the same level's tile-count normalization. -/
theorem initial_midpoint_concentration (hh : 0 < h) :
    Real.sqrt (Fintype.card (I → Deck (d+1))) * Real.sqrt (∑ b, (r.midpointBits hh b)^2) ≤
      Fintype.card (Hop I L h) * (Real.sqrt (Fintype.card (I → Deck (d+1))) *
        Real.sqrt (∑ b, (r.incidence b)^2)) := by
  classical
  let start (e : r.Active) := r.sourceAddress e.val
  let kind (e : r.Active) := r.step e.val e.property
  let w (e : r.Active) : ℝ := p.layout.width e.val
  let rows := sourceRows start kind w
  let offset (t : Hop I L h) := reduceMove d (centerCarry hh t)
  have hp : ∀ a s, 0 ≤ rows a s := sourceRows_nonneg start kind (fun e => Nat.cast_nonneg _)
  have hb (b : I → Deck (d+1)) : r.midpointBits hh b = slotMass rows offset b := by
    unfold midpointBits
    change _ = slotMass (sourceRows start kind w) offset b
    rw [slotMass_rows]
    apply sum_congr rfl
    intro e _
    apply sum_congr rfl
    intro j _
    have haddr : r.segmentAddress hh e j = start e * offset (kind e,j) := centerAddress _ _ _ _
    rw [haddr]
  have hsrc (a : I → Deck (d+1)) : sourceMass rows a ≤ r.incidence a := by
    change sourceMass (sourceRows start kind w) a ≤ _
    rw [sourceMass_rows]
    unfold incidence
    apply le_add_of_nonneg_right
    exact sum_nonneg (fun e _ => by split_ifs <;> positivity)
  have henergy := slotMass_energy rows offset hp
  have he : (∑ a, sourceMass rows a^2) ≤ ∑ a, r.incidence a^2 :=
    sum_le_sum (fun a _ => pow_le_pow_left₀ (sum_nonneg (fun s _ => hp a s)) (hsrc a) 2)
  have hz := Real.sqrt_le_sqrt (henergy.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _)))
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)] at hz
  simp_rw [hb]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenFramedPacks

/-!
# Canonical placement and actual bin tags of a parallel pack

The source catalog records both lifts of each active input cable, using one
common integral translation for the two ends. The same sampled motion is
applied to all sites of a copy. The resulting physical placement is indexed
by exactly the bins appearing in the rational Hecke and deck mean.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover BorderVNP.Cover.Frame Hecke Epoch Crossing Packing PackMotions
open scoped Classical

variable {D copies d n : ℕ} {P S : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (kind : Active input active → S) (shape : Active input active → Catalog.SegmentType (Cube D))
    (b : Active input active → Cube D → gamma 1)
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) d n)

/-- Physical segment records for the disjoint union of all copies with their individually
chosen whole-pack motions. -/
noncomputable def parallelData (c : (parallelPacks input).layout.Edge) :
    Option (CanonicalPlacement.Segment (Cube D → Deck d) S (relativeWindow (Cube D))) :=
  if h : active c.1 c.2 then
    let w : Active input active := ⟨c.1,c.2,h⟩
    some (record (shape w) (kind w) (b w) (ω c.1))
  else none

/-- The canonical bin of each cable in the parallel network is the exact sampled
bin counted by the arithmetic Hecke/deck mean. -/
theorem parallel_bin (r : S → ℝ) {η : ℝ} (C : ∀ s, BinChart D (relativeWindow (Cube D)) (r s) η) :
    CanonicalPlacement.bin r C (parallelPacks input) (parallelData input active kind shape b ω) =
      jointBin input (sampledBin input active (speed ∘ shape)
        (fun w x => (⟨kind w,(C (kind w)).code x⟩ : Σ k, Fin (C k).bins))
        (fun w => sourceFrame (shape w) (b w)) (fun w => movedCarry (shape w) (b w))) ω := by
  funext c
  by_cases hc : active c.1 c.2
  · simp [CanonicalPlacement.bin,parallelData,jointBin,sampledBin,hc]
    rfl
  · simp [CanonicalPlacement.bin,parallelData,jointBin,sampledBin,hc]

/-- The selected pack samples applied to the original sites of the input copies. -/
noncomputable def movedOld (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n))
    (v : (parallelPacks input).layout.Site) : SurfaceHost (Cube D) d :=
  sampleMove (ω v.1) (sites v.1 v.2)

/-- On sufficiently deep covers the chart records of all copies realize the actual moved
sites and preserve true quotient lengths. The depth threshold is selected before the
motion words, deck labels, catalog, and network. -/
theorem parallel_realizes (R : ℝ) (hR : 0 ≤ R) :
    ∃ l, ∀ d ≥ l, ∀ n copies {P : Type} {bits : P → ℕ} (input : Fin copies → Pack D P bits K)
      (active : ∀ i, (input i).layout.Edge → Bool)
      (kind : Active input active → S) (shape : Active input active → Catalog.SegmentType (Cube D))
      (b : Active input active → Cube D → gamma 1) (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) d n)
      (r : S → ℝ) (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n)),
      (∀ w, (shape w).radius = r (kind w)) → (∀ w, 2*(shape w).radius ≤ R) →
      (∀ w : Active input active, productProjection _ (translatePoint (b w) (shape w).ends.1) =
        sites w.1 ((input w.1).layout.src w.2.val)) →
      (∀ w : Active input active, productProjection _ (translatePoint (b w) (shape w).ends.2) =
        sites w.1 ((input w.1).layout.dst w.2.val)) →
      CanonicalPlacement.Realizes r (parallelPacks input) (parallelData input active kind shape b ω)
        (movedOld input ω sites) (tileProject (d := d)) := by
  obtain ⟨l,hl⟩ := eventually_length (I := Cube D) R hR
  refine ⟨l,?_⟩
  intro d hd n copies P bits input active kind shape b ω r sites hk hr hs ht
  have get {c : (parallelPacks input).layout.Edge} {y}
      (hy : parallelData input active kind shape b ω c = some y) :
      ∃ h : active c.1 c.2, let w : Active input active := ⟨c.1,c.2,h⟩
        y = record (shape w) (kind w) (b w) (ω c.1) := by
    by_cases h : active c.1 c.2
    · exact ⟨h,(Option.some.inj (by simpa [parallelData,h] using hy)).symm⟩
    · simp [parallelData,h] at hy
  constructor
  · intro c y hy
    obtain ⟨h,rfl⟩ := get hy
    let w : Active input active := ⟨c.1,c.2,h⟩
    have he := projects (shape w) (kind w) (b w) (ω c.1) true
    simp only [ite_true] at he
    rw [hs w] at he
    change tileProject _ (endpoint _ _ (r (kind w)) true) = _
    rw [← hk w]
    exact he
  · intro c y hy
    obtain ⟨h,rfl⟩ := get hy
    let w : Active input active := ⟨c.1,c.2,h⟩
    have he := projects (shape w) (kind w) (b w) (ω c.1) false
    simp only [Bool.false_eq_true,ite_false] at he
    rw [ht w] at he
    change tileProject _ (endpoint _ _ (r (kind w)) false) = _
    rw [← hk w]
    exact he
  · intro c y hy
    obtain ⟨h,rfl⟩ := get hy
    let w : Active input active := ⟨c.1,c.2,h⟩
    have he := hl d hd n (shape w) (b w) (ω c.1) (hr w)
    rw [hs w,ht w,hk w] at he
    exact he

end Shortening.Framed

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenCatalogFixed

/-!
# A successor catalog at the fixed epoch cap

A charged input segment of length at most twice the chart scale produces
only charged segments obeying that very same cap. The finite successor
catalog and its positive minimum are selected uniformly at the fixed cap.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Catalog

open Crossing Cover Epoch CombiningStep Set
open scoped Classical

variable {I : Type*} [Fintype I] {D m : ℕ} [NeZero D] {K : Type*} [Field K]

/-- The successor catalog and its positive lower length cutoff hold uniformly
through every actual histogram branch. All data in the conclusion are chosen
before the quotient level, fan-in, site records and histogram counts. -/
theorem prepared_step_preserving_cap (pat : Pattern I D) (initial : Finset (HyperbolicHost I)) (e : PaidIdentity K D m)
    (h ν : ℝ) (hν : ν ≤ 4) :
    ∃ V : Set (SegmentType I), V.Finite ∧ ∃ μ : ℝ, 0 < μ ∧
      ∀ {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A]
        (p : Pack D P bits K) (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
        (positive : p.layout.Edge → Bool) (d : ℕ)
        (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))),
        PublicPlacement pat initial p bin perm d g →
        (∀ c, (bin c).isSome = true → dist (g.old (p.layout.src c)) (g.old (p.layout.dst c)) ≤ 2*h) →
        g.fits p bin perm positive h ν → ∀ q : Counts e p bin perm,
        let out := physical p bin perm e positive q
        let z := g.postSites p bin perm e positive q
        (∀ v : out.Site, relative d (z v) ∈ pat.nextSites e initial) ∧
        ∀ c : out.Edge, postMask p bin perm e positive q c = true →
          dist (z (out.src c)) (z (out.dst c)) ≤ 2*h ∧
          (z (out.src c) ≠ z (out.dst c) → μ ≤ dist (z (out.src c)) (z (out.dst c)) ∧
            ∃ v ∈ V, Realizes (z (out.src c)) (z (out.dst c)) v.ends) := by
  obtain ⟨V,hV,seg⟩ := finite_segments (pat.nextSites e initial).finite_toSet (2*h)
  obtain ⟨μ,hμ,hmin⟩ := minimum_length hV
  refine ⟨V,hV,μ,hμ,?_⟩
  intro P bits A _ p bin perm positive d g data oldLen fits q out z
  have sites := actual_sites e p bin perm positive d pat initial g q data.copyMotion data.oldLift
    data.oldDeck data.oldType data.moved data.code data.chartEq data.deck data.projects
  have lengths := preserved_wire_cap e p bin perm positive g hν fits oldLen q
  refine ⟨sites,?_⟩
  intro c hc
  have hlen := lengths c hc
  refine ⟨hlen,?_⟩
  intro hne
  obtain ⟨v,hv,hxy⟩ := seg d _ _ (sites (out.src c)) (sites (out.dst c)) hne hlen
  exact ⟨hmin d _ _ v hv hxy,v,hv,hxy⟩

end Shortening.Catalog

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPhysicalEpoch

/-!
# Quantitative contraction on the actual physical histories of one epoch

The fixed crossing determines the saving and wire scale. The number of
rounds is chosen next. Each round may use its own relative bins, minimum
length and motion list. Only after these data are fixed are the site weight
and the fan-in chosen. Every attained public histogram over a given tuple
of original leaves satisfies the bound with the maximum cost of that tuple.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Cover Filter Topology PlacedStep
open scoped Classical

universe u

variable {I P : Type} [Fintype I] {D m : ℕ} [NeZero D] {K : Type*} [Field K]

/-- The normalized length and concentration of every actual adaptive history.
The initial coefficients L and A are independent of the number of rounds.
The measurements are on the chosen input motions, before any matching or
profile expansion, and the bound is on the installed output networks. -/
theorem exists_physical_epoch (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ (L A : ℝ), 0 ≤ L → 0 ≤ A → ∃ b : ℕ, 0 < b ∧
    ∀ (B : Fin b → Type) [∀ i, Fintype (B i)] (u v : Fin b → ℝ) (Cin Cout : ℝ),
    (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → 0 ≤ Cin → 0 ≤ Cout →
    ∃ weight : ℝ, 0 < weight ∧ ∃ E : ℝ, 0 < E ∧ ∀ᶠ k : ℕ in atTop, ∃ hk : 0 < k,
    ∀ {P : Type} {bits : P → ℕ} {states : ℕ → Type u} (depth : ℕ → ℕ)
      (view : ∀ n, states n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))
      (F : Program (B := B) e view) (M V : ℝ), 0 ≤ M → 0 ≤ V →
      (∀ i : Fin b, (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ V) →
      (∀ i c, Nonempty (Measurements (F.step i c) hk h ν (u i) (v i))) →
      ∀ a : Leaves k (states 0) b,
      allLeaves (fun z => (view 0 z).length ≤ M * L ∧ (view 0 z).concentration ≤ M * (Cin/weight)) b a →
      ∀ q : (F.system.histories b le_rfl a).Index,
        let p := view b ((F.system.layer b).state ((F.system.histories b le_rfl a).term q))
        (A*p.length + weight*Cout*p.concentration) / (k : ℝ)^b ≤ M/2 + E*V := by
  obtain ⟨ν,hν,h,hh,calibrate⟩ := measured_rows (I := I) e hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro L A hL hA
  obtain ⟨b,hb,bound⟩ := exists_epoch_of_stage_bounds hν hL hA
  refine ⟨b,hb,?_⟩
  intro B _ u v Cin Cout hu hv hin hout
  choose C hC rows using fun i : Fin b => calibrate (B i) (u i) (v i) (hu i) (hv i)
  obtain ⟨weight,hw,E,hE,late⟩ := bound C Cin Cout hC hin hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [late] with k atK
  obtain ⟨hk,atK⟩ := atK
  refine ⟨hk,?_⟩
  intro P bits states depth view F M V hM hV htiles measure a ha q
  let W := fun n x => (view n x).length
  let X := fun n x => (view n x).concentration
  let test := fun z : states 0 => W 0 z ≤ M*L ∧ X 0 z ≤ M*(Cin/weight)
  let T := F.system.batchFrom W X test
  have stage := F.stageBounds (hk := hk) (C := C) (V := V)
    (r := max 0 (1-(ν/2)/2)) (fun i c q => rows i hk (fun j => view i.val (c j))
      (F.step i c) (measure i c).some V (htiles i) q)
  have restricted := F.system.stageBounds_batchFrom W X test stage
  let t := (F.system.histories b le_rfl a).term q
  let node : T.Packs b := ⟨t,F.system.fromInputs_histories test b le_rfl a ha q⟩
  exact atK T M V hM hV (fun j _ z => (view j ((F.system.layer j).state z.val)).nonneg)
    restricted (fun z => z.property) node

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryPhysicalCodec

/-! # Fixed public words for the measured physical shortening steps

The guess pins at a stage are addressed by deck tile, relative bin, identity
term and bit position. Given the actual child states, the matched block
counts determine which settings of these pins are valid. Every valid setting
recovers the unique physical summand and the associated successor state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Physical

open Shortening Shortening.Adaptive Packing BankCircuit Crossing Cover VPVNP.VerifierNetwork
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ} {e : PaidIdentity K D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view)

/-- Absolute addresses of the canonical seed bins at this physical round. -/
abbrev Seed (I : Type) {b : ℕ} (B : Fin b → Type) (depth : ℕ → ℕ) (i : Fin b) :=
  (I → Deck (depth (i.val+1)+1)) × B i

/-- The computed number of complete crossing blocks at a seed after the actual
children are combined and their bins are measured. -/
noncomputable def matchedBlocks (i : Fin b) (c : Fin k → A i.val) : Seed I B depth i → ℕ :=
  SeedIntervals.blocks (parallelPacks fun j => (view i.val (c j)).pack).layout
    (F.step i c).bin (F.step i c).perm m

/-- The fixed public word widths fit the matched block count at each physical node. -/
def Fits (w : ℕ → ℕ) : Prop := ∀ i c a, matchedBlocks F i c a < 2^w i.val

/-- Every count fits if the child network's combined cable widths fit. The paper
uses the descriptor and expanded-weight bounds to allocate this binary word. -/
theorem fits_of_widths {w : ℕ → ℕ} (hm : 0 < m) (hw : ∀ (i : Fin b) (c : Fin k → A i.val),
    let p := parallelPacks fun j => (view i.val (c j)).pack
    (∑ z, p.layout.width z) < 2^w i.val) : Fits F w := by
  intro i c a
  let p := parallelPacks fun j => (view i.val (c j)).pack
  have hd := CombiningStep.blocks_le_donor p (F.step i c).bin (F.step i c).perm hm a
  apply hd.trans_lt
  rw [SeedIntervals.count_eq_sum]
  apply lt_of_le_of_lt _ (hw i c)
  exact Finset.sum_le_sum fun z _ => by split <;> first | exact le_rfl | exact Nat.zero_le _

/-- Public relative bin labels, extended by an empty type beyond the prepared stages. -/
def RelativeAt {b : ℕ} (B : Fin b → Type) (j : ℕ) : Type :=
  if h : j < b then B ⟨j,h⟩ else Empty

instance relativeFintype {b : ℕ} (B : Fin b → Type) [∀ i, Fintype (B i)] (j : ℕ) :
    Fintype (RelativeAt B j) := by unfold RelativeAt; split <;> infer_instance

private def relativeEquiv (i : Fin b) : RelativeAt B i.val ≃ B i :=
  Equiv.cast (dite_eq_left i.isLt)

/-- All guess pins of one node, with the count of terms fixed by the paid identity. -/
abbrev Pin (I : Type) {b : ℕ} (B : Fin b → Type) (depth : ℕ → ℕ)
    (terms : ℕ) (w : ℕ → ℕ) (j : ℕ) :=
  ((I → Deck (depth (j+1)+1)) × RelativeAt B j) × Fin terms × Fin (w j)

/-- Static bit address of one physical seed's term-count word. -/
def guessPin (w : ℕ → ℕ) (i : Fin b) (a : Seed I B depth i) (t : Fin e.count)
    (l : Fin (w i.val)) : Pin I B depth e.count w i.val :=
  ((a.1,(relativeEquiv i).symm a.2),t,l)

/-- Physical stage pins and finite-round history pins differ only by the
extension of the relative-bin family outside the prepared depth. -/
def pinEquiv (w : ℕ → ℕ) (i : Fin b) :
    (Seed I B depth i × Fin e.count × Fin (w i.val)) ≃ Pin I B depth e.count w i.val :=
  ((Equiv.refl _).prodCongr (relativeEquiv i).symm).prodCongr (Equiv.refl _)

omit [NeZero D] [Fintype I] [∀ i, Fintype (B i)] in
/-- The history bit addressed by a physical triple is the bit at the actual guess pin. -/
theorem pinEquiv_apply (w : ℕ → ℕ) (i : Fin b) (a : Seed I B depth i)
    (t : Fin e.count) (l : Fin (w i.val)) :
    pinEquiv (e := e) w i (a,t,l) = guessPin (e := e) w i a t l := rfl

/-- Uncurrying the static public pins recovers the exact histogram words
checked by the bank circuit. -/
def fields (w : ℕ → ℕ) (i : Fin b) :
    (Pin I B depth e.count w i.val → Bool) ≃ HistogramBits e (A := Seed I B depth i) (w i.val) where
  toFun x a t l := x (guessPin (e := e) w i a t l)
  invFun x j := x (j.1.1,relativeEquiv i j.1.2) j.2.1 j.2.2
  left_inv x := by funext ⟨⟨a,s⟩,t,l⟩; simp [guessPin]
  right_inv x := by funext ⟨a,s⟩ t l; simp [guessPin]

/-- The exact bijection of the bank guard specializes to the actual dependent
choice type of the physical tree at this child tuple. -/
noncomputable def indices {w : ℕ → ℕ} (hw : Fits F w) (i : Fin b) (c : Fin k → A i.val) :
    {u : HistogramBits e (A := Seed I B depth i) (w i.val) // Accepted e (matchedBlocks F i c) u} ≃
      (F.system.choose i.val i.isLt c).Index :=
  branches e (matchedBlocks F i c) (hw i c)

/-- Encode the physical step's actual histogram choices on fixed, child-independent
pins. This codec can be used directly by the full adaptive tree. -/
noncomputable def codec {w : ℕ → ℕ} (hw : Fits F w) :
    Codec F.system (Pin I B depth e.count w) where
  word j hj c q := (fields (B := B) (depth := depth) (I := I) (e := e) w ⟨j,hj⟩).symm
    ((indices F hw ⟨j,hj⟩ c).symm q).val
  injective j hj c := (fields (B := B) (depth := depth) (I := I) (e := e) w ⟨j,hj⟩).symm.injective.comp
    (Subtype.val_injective.comp (indices F hw ⟨j,hj⟩ c).symm.injective)

/-- The local encoder image is exactly the guard on the *computed* matched
sizes. Thus even invalid guesses and empty seeds have fixed semantics. -/
theorem word_image {w : ℕ → ℕ} (hw : Fits F w) (i : Fin b) (c : Fin k → A i.val)
    (x : Pin I B depth e.count w i.val → Bool) :
    (∃ q, (codec F hw).word i.val i.isLt c q = x) ↔
      Accepted e (matchedBlocks F i c) (fields (e := e) w i x) := by
  let f := fields (I := I) (B := B) (depth := depth) (e := e) w i
  let ix := indices F hw i c
  constructor
  · rintro ⟨q,rfl⟩
    change Accepted e (matchedBlocks F i c) (f (f.symm (ix.symm q).val))
    exact (f.apply_symm_apply _).symm ▸ (ix.symm q).property
  · intro hx
    let u := (⟨f x,hx⟩ : {v // Accepted e (matchedBlocks F i c) v})
    refine ⟨ix u,?_⟩
    change f.symm (ix.symm (ix u)).val = x
    rw [ix.symm_apply_apply]
    exact f.symm_apply_apply x

/-- Feed the matched-size wires and the public guess wires to the physical bank guard.
At each child tuple, simultaneous success of its seed flags is precisely membership
in the local codec's image. The new gates include one real count checker per seed. -/
theorem exists_image_checks {w : ℕ → ℕ} (hw : Fits F w) (i : Fin b)
    {σ : Type*} [Fintype σ] (source : Frame σ (Seed I B depth i × Option (Fin e.count) × Fin (w i.val))) :
    ∃ f : Frame σ (Seed I B depth i),
      f.size ≤ source.size + 1 + Fintype.card (Seed I B depth i) * guardBudget e.count (w i.val) ∧
      ∀ (x : σ → Bool) (c : Fin k → A i.val) (g : Pin I B depth e.count w i.val → Bool),
        (∀ a, ParseBatchSort.value (fun l => source.eval x (a,none,l)) = matchedBlocks F i c a) →
        (∀ a t l, source.eval x (a,some t,l) = fields (e := e) w i g a t l) →
        ((∀ a, f.eval x a = true) ↔ ∃ q, (codec F hw).word i.val i.isLt c q = g) := by
  obtain ⟨f,hs,he⟩ := exists_checks e (w i.val) source
  refine ⟨f,hs,?_⟩
  intro x c g hm hg
  rw [he x, word_image F hw]
  rw [funext hm, funext fun a => funext fun t => funext (hg a t)]

/-- Accepted local words reconstruct the genuine successor pack, including
its tensor, charged wire length, and midpoint concentration. -/
theorem decoded_state {w : ℕ → ℕ} (hw : Fits F w) (i : Fin b) (c : Fin k → A i.val)
    (u : {v : HistogramBits e (A := Seed I B depth i) (w i.val) // Accepted e (matchedBlocks F i c) v}) :
    let q := indices F hw i c u
    let state := view (i.val+1) ((F.system.choose i.val i.isLt c).term q)
    let pack := (F.step i c).result e q
    state.pack.tensor = pack.pack.tensor ∧ state.length = pack.length ∧
      state.concentration = pack.concentration := by
  let q := indices F hw i c u
  exact ⟨funext (F.tensor i c q),F.length i c q,F.concentration i c q⟩

end PackedHistoryCircuit.Physical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckPackSequence

/-!
# A sequence of public pack motions

The stage network reads the new candidates and the previous two banks.
Every stage retains the earlier finite-motion flags and pullback keys. One
initial false gate provides zero counts and numerators. Subsequent stages
add the cost of the stage once each.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Candidate count rows for all input packs. -/
abbrev PackTables (B : Type*) (q l m w K : ℕ) :=
  Fin K × Fin m × B × (Fin q → Deck l) × Fin w

/-- The latest banks and the finite-motion flags and pullback keys of all
already processed packs. -/
abbrev PackTracePins (B : Type*) (q l m w t : ℕ) :=
  PriorPins B q l w ⊕ (Fin t × (Fin m ⊕ Fin (keyWidth q l)))

/-- A chosen motion's ordinal and key inside a completed pack's output. -/
def motionPin {B : Type*} {q l m w : ℕ} : Fin m ⊕ Fin (keyWidth q l) → BankStatePins B q l m w :=
  Sum.elim (fun i => .inl (.inl (.inl (.inr i)))) (fun b => .inl (.inr b))

/-- Pin of the current stage input in the retained original table and prior
banks. Only the indicated pack's candidate rows are read. -/
def stagePin {B : Type*} {q l m w K : ℕ} (i : Fin K) :
    Input B (Fin q → Deck l) m w → PackTables B q l m w K ⊕ PriorPins B q l w
  | .inl (none,p) => .inr (.inl p)
  | .inl (some c,p) => .inl (i,c,p)
  | .inr p => .inr (.inr p)

/-- Assemble the current stage's actual inputs from its finite candidates
and the running physical and mean banks. -/
def stageAssignment {B : Type*} {q l m w K : ℕ} (z : PackTables B q l m w K → Bool)
    (prior : PriorPins B q l w → Bool) (i : Fin K) : Input B (Fin q → Deck l) m w → Bool :=
  Sum.elim z prior ∘ stagePin i

/-- Deterministic running banks, starting at zero. Out-of-range steps stop
reading candidate rows; the compiled run only uses the first K steps. -/
noncomputable def priorAt {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) : ℕ → PriorPins B q l w → Bool
  | 0 => fun _ => false
  | r+1 => if hr : r < K then step.eval (stageAssignment z (priorAt step z r) ⟨r,hr⟩) ∘ nextPriorPin
           else priorAt step z r

/-- Complete physical state computed at one of the valid pack indices. -/
noncomputable def stateAt {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (i : Fin K) : BankStatePins B q l m w → Bool :=
  step.eval (stageAssignment z (priorAt step z i.val) i)

theorem priorAt_succ {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (i : Fin K) :
    priorAt step z (i.val+1) = stateAt step z i ∘ nextPriorPin := by simp [priorAt,stateAt,i.isLt]

/-- Expected values of the trace ports after a specified prefix. -/
noncomputable def traceAssignment {B : Type*} [Fintype B] {q l m w K r : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (hr : r ≤ K) : PackTracePins B q l m w r → Bool :=
  Sum.elim (priorAt step z r) fun p => stateAt step z (Fin.castLE hr p.1) (motionPin p.2)

/-- Compile the successive pack motions as one circuit, retaining all selected
flags and keys. The K input arrays remain shared between the layers. -/
theorem traceFrame {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w)) (r : ℕ) (hr : r ≤ K) :
    ∃ f : Frame (PackTables B q l m w K) (PackTracePins B q l m w r),
      f.size ≤ 1 + r*step.size ∧ ∀ z, f.eval z = traceAssignment step z hr := by
  induction r with
  | zero =>
    let gate := (Frame.initial (Empty.elim : Empty → PackTables B q l m w K)).step (fun _ : Unit => .const false)
    let f : Frame (PackTables B q l m w K) (PackTracePins B q l m w 0) := gate.select (fun _ => ())
    have hs := Frame.step_size_le (Frame.initial (Empty.elim : Empty → PackTables B q l m w K))
      (fun _ : Unit => .const false) 1 (fun _ => le_rfl)
    refine ⟨f,by simpa [f,gate] using hs,?_⟩
    intro z
    funext p
    rcases p with p | ⟨i,_⟩
    · simp [f,gate,traceAssignment,priorAt,StatementCircuit.Expr.eval]
    · exact i.elim0
  | succ r ih =>
    obtain ⟨old,hsize,hold⟩ := ih (by omega)
    let i : Fin K := ⟨r,by omega⟩
    let Mid := PackTables B q l m w K ⊕ PackTracePins B q l m w r
    let feed : Frame Mid (Input B (Fin q → Deck l) m w) :=
      Frame.initial (fun p => (stagePin i p).elim Sum.inl (fun a => .inr (.inl a)))
    let run := (step.subst feed).withInput
    let route : PackTracePins B q l m w (r+1) → Mid ⊕ BankStatePins B q l m w :=
      Sum.elim (fun a => .inr (nextPriorPin a))
        (fun p => Fin.lastCases (.inr (motionPin p.2)) (fun j => .inl (.inr (.inr (j,p.2)))) p.1)
    let f := (run.select route).subst old.withInput
    refine ⟨f,?_,?_⟩
    · have hh : old.withInput.size = old.size := Frame.withInput_size old
      simpa [f,run,feed,hh,Nat.succ_mul,Nat.add_assoc] using Nat.add_le_add_right hsize step.size
    · intro z
      let mid := old.withInput.eval z
      have input : feed.eval mid = stageAssignment z (priorAt step z r) i := by
        funext p
        rcases p with ⟨_|c,p⟩ | p <;> simp [feed,mid,stageAssignment,stagePin,hold,traceAssignment]
      funext p
      rcases p with p | ⟨j,b⟩
      · change f.eval z (.inl p) = priorAt step z (r+1) p
        have hnext : priorAt step z (r+1) = stateAt step z i ∘ nextPriorPin := priorAt_succ step z i
        rw [hnext]
        simp [f,run,route,← show mid = old.withInput.eval z from rfl,input,stateAt,i]
      · induction j using Fin.lastCases with
        | last =>
          have hi : Fin.castLE hr (Fin.last r) = i := by apply Fin.ext; rfl
          simp [f,run,route,← show mid = old.withInput.eval z from rfl,input,traceAssignment,stateAt,hi]
        | cast j =>
          simp only [f,Frame.subst_eval,Frame.select_eval,run,route,Sum.elim_inr,Fin.lastCases_castSucc,
            Frame.withInput_eval_inl]
          exact (Frame.withInput_eval_inr old z (.inr (j,b))).trans (congrFun (hold z) (.inr (j,b)))

/-- The full compiled tower of pack choices and the verified one-pack
transition used at every stage. -/
theorem packSequence_frames (B : Type) [Fintype B] (q m : ℕ) (prob : Fin m → ℚ)
    (hn : ∀ i, 0 ≤ prob i) (hsum : ∑ i, prob i = 1) :
    ∃ P D p : ℕ, 0 < P ∧ ∀ K l w : ℕ, 1 ≤ l → P < 2^w →
      ∃ (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
        (f : Frame (PackTables B q l m w K) (PackTracePins B q l m w K)),
        f.size ≤ 1 + K*(Fintype.card (Fin q → Deck l)*D*(l+w+1)^p) ∧
        (∀ x base N A, PackInputFits q l m w P N A x base →
          ∃ j h, BankState P prob x base (step.eval x) j h) ∧
        ∀ z, f.eval z = traceAssignment step z (le_rfl : K ≤ K) := by
  obtain ⟨P,D,p,hP,make⟩ := bankState_frames B q m prob hn hsum
  refine ⟨P,D,p,hP,?_⟩
  intro K l w hl hw
  obtain ⟨step,hs,he⟩ := make l w hl hw
  obtain ⟨f,hf,htrace⟩ := traceFrame step K le_rfl
  exact ⟨step,f,hf.trans (Nat.add_le_add_left (Nat.mul_le_mul_left K hs) _),he,htrace⟩

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end
