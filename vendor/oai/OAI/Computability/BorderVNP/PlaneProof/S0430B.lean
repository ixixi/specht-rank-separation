module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0420
public import OAI.Computability.BorderVNP.PlaneProof.S0420B
public import OAI.Computability.BorderVNP.PlaneProof.S0350
public import OAI.Computability.BorderVNP.PlaneProof.S0424
public import OAI.Computability.BorderVNP.PlaneProof.S0404
public import OAI.Computability.BorderVNP.PlaneProof.S0381
public import OAI.Computability.BorderVNP.PlaneProof.S0424B
public import OAI.Computability.BorderVNP.PlaneProof.S0396
public import OAI.Computability.BorderVNP.PlaneProof.S0404B
public import OAI.Computability.BorderVNP.PlaneProof.S0391

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyControlWordRoom

/-! # Word bounds for the native report controls -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace DiagonalTallyAllocation

/-- The reference and operand reservations for one cell contain the gadget
bits and the gadget-coordinate words counted by control 16. -/
theorem AfterTasks.stride_le_localBase (a : AfterTasks) (cells : 0 < a.bound.cells) :
    1 + a.bound.gadgets*(1+a.bound.countWidth) ≤ a.localBase := by
  have one := Nat.le_mul_of_pos_left a.bound.gadgets cells
  have bits := Nat.mul_le_mul_right a.bound.countWidth one
  rw [localBase, a.footprint]
  simp only [Bounds.operands, Nat.mul_add, Nat.mul_one]
  omega

/-- The before-task control addresses fit below the physical limit.
Control 16 takes its count stride from the same layout as the post-task bank. -/
theorem BeforeTasks.controls_fit {w : ℕ} (a : BeforeTasks) (post : AfterTasks)
    (bounds : post.bound = a.bound) (cells : 0 < a.bound.cells)
    (beforeFits : a.limit < 2^w) (postFits : post.localBase < 2^w)
    (previous : ℕ → ℕ) (prevFits : ∀ i < 37, previous i < 2^w) :
    ∀ i < 37, a.controls previous i < 2^w := by
  have supplement := Nat.le_mul_of_pos_left a.bound.supplementStride cells
  have stride : a.bound.supplementStride < 2^w := by
    rw [a.footprint] at beforeFits
    omega
  have digit := post.stride_le_localBase (bounds.symm ▸ cells)
  rw [bounds] at digit
  unfold BeforeTasks.limit BeforeTasks.bundleTable BeforeTasks.ranges BeforeTasks.six BeforeTasks.four
    BeforeTasks.merged BeforeTasks.counters BeforeTasks.supplement at beforeFits
  intro i hi
  unfold BeforeTasks.controls
  split <;> first
    | exact prevFits _ hi
    | exact stride
    | exact digit.trans_lt postFits
    | omega
    | (simp only [BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four,
        BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement]; omega)

/-- The post-task pointer fields and gadget count fit the allocated post-task
bank, while the two scanner format words and count bit width fit their types. -/
theorem AfterTasks.controls_fit {w : ℕ} (a : AfterTasks)
    (cells : 0 < a.bound.cells) (count : a.bound.countWidth ≤ w) {fieldWidth bodyCap : ℕ}
    (fieldFits : fieldWidth < 2^w) (bodyFits : bodyCap < 2^w) (postFits : a.localBase < 2^w)
    (previous : ℕ → ℕ) (prevFits : ∀ i < 37, previous i < 2^w) :
    ∀ i < 37, a.controls fieldWidth bodyCap previous i < 2^w := by
  have countFits : a.bound.countWidth < 2^w := count.trans_lt Nat.lt_two_pow_self
  have gadgetsFit : a.bound.gadgets < 2^w := by
    have stride := a.stride_le_localBase cells
    have gadget := Nat.le_mul_of_pos_right a.bound.gadgets (by omega : 0 < 1+a.bound.countWidth)
    omega
  unfold AfterTasks.localBase AfterTasks.fresh AfterTasks.descriptors AfterTasks.refs at postFits
  intro i hi
  unfold AfterTasks.controls
  split <;> first
    | exact prevFits _ hi
    | exact fieldFits
    | exact bodyFits
    | exact countFits
    | exact gadgetsFit
    | omega
    | (simp only [AfterTasks.refs]; omega)

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedSparseSchedule

/-! # Common stretched schedule for the physical sparse packet and signed cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales CellSparse RoutingISA CompactMachine Crossing PackedHistoryCircuit.Normalized

universe u v w

/-- The real compressed private packet, its restore-and-validate clock and its
signed value for all source directories at a fixed stretched length. -/
def SparseCellBudgetAt (A T B j H R k n r : ℕ) : Prop :=
  ∀ M E w p U : ℕ, M ≤ TeamScales.width n (1/5) → E ≤ TeamScales.width n (1/4) → 0 < w → w ≤ n →
    ∀ (D : Directory) (f : SparseExterior.Field), f.width+f.tail.length ≤ E →
    SparseExterior.Ordered f.width 0 f.spans → (∀ s ∈ f.spans, 0<s.bits.length) →
    D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
    D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
    Packet.storedMass D ≤ A*(M+1)^2 → Packet.RawFields D p U → U.size+1 ≤ B*(logWidth r n+1)^j →
    (∀ row ∈ D.records, (Packet.record row).length ≤ H) → (∀ fs ∈ D.boxes, ∀ z ∈ fs, z.TableBound T) →
    (∀ bs ∈ D.reportedCounts, bs.length ≤ R*(logWidth r n+1)^k) → D.ProfileWidths →
    (CompactFrame.pack w (Packet.input D p f.bytes)).length ≤ TeamScales.width n (1/2) ∧ SparseExterior.clock w D p f ≤ n^25 ∧
      ∑ o ∈ choices SparseExterior.driver n (CompactFrame.pack w (Packet.input D p f.bytes)), o.2.value =
        (CellInput.mk D p f.values).weight

/-- On a fixed length and processor count, the calibrated native call bounds
also give the exact signed value of the restored logical cell. -/
theorem sparseCellBudget_of_privateCalls {A T B j H R k n r : ℕ}
    (paid : SparseExterior.PrivateCallsAt A T B j H R k n r) : SparseCellBudgetAt A T B j H R k n r := by
  intro M E w p U hM hE hw hwn D f hext ord pos static compact rec counts store raw digits format tabs refs hprof
  have bound := paid M E w p U hM hE hw hwn D f hext ord pos static compact rec counts store raw digits format tabs refs
  exact ⟨bound.1,bound.2,SparseExterior.cell_value D p f hw hprof bound.2⟩

/-- A single stretching exponent works for all scalar widths, physical exterior
data and directory values satisfying the certified local geometry. -/
theorem sparse_admissible (A T B j H R k : ℕ) : ∃ ω : ℝ, 0 < ω ∧ AdmissibleRange ω (SparseCellBudgetAt A T B j H R k) := by
  obtain ⟨ω,hω,valid⟩ := SparseExterior.eventually_private_cell A T B j H R k
  refine ⟨ω,hω,?_⟩
  filter_upwards [valid] with n hn
  intro r hr stretch
  apply sparseCellBudget_of_privateCalls
  intro M E w p U
  exact hn r M E w p U hr stretch

variable {D m : ℕ} [NeZero D] {F : Type u} [Field F]

/-- The selected history receipt and the actual zero-restoring private driver
share the same prime-field cube, epochs, stretch and length threshold. -/
theorem exists_selected_sparse_schedule (K : Type*) [Field K] (e : PaidIdentity F D m)
    (hm : 0 < m) (minimum : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule e, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{v} z) ∧
    ∀ extra : ℕ, ∃ s : EpochScales S (cube.pred+1) extra, ∃ C p : ℕ,
    ∀ E d Q A T B j H R k : ℕ, ∀ limit : ℝ, 0 < limit →
    ∃ b : JointSchedule.{w} s (E+1) (max d p) Q A B j, b.ω ≤ limit ∧
      AdmissibleRange b.ω (selectedReceiptAt.{u,v} S s C p) ∧ AdmissibleRange b.ω (SparseCellBudgetAt A T B j H R k) ∧
      ∀ cut : ℕ, ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
        LengthBudget b cut n ∧ selectedReceiptAt.{u,v} S s C p n r ∧ SparseCellBudgetAt A T B j H R k n r := by
  obtain ⟨cube,hc,S,run,scales⟩ := exists_selected_physical_schedule.{u,v,w} K e hm minimum
  refine ⟨cube,hc,S,run,?_⟩
  intro extra
  obtain ⟨s,C,p,choose⟩ := scales extra
  refine ⟨s,C,p,?_⟩
  intro E d Q A T B j H R k limit hl
  obtain ⟨ω,hω,cell⟩ := sparse_admissible A T B j H R k
  obtain ⟨b,hb,frames,_,lengths⟩ := choose E d Q A T B j H R k (min limit ω) (lt_min hl hω)
  have valid := cell.shrink (hb.trans (min_le_right ..))
  refine ⟨b,hb.trans (min_le_left ..),frames,valid,?_⟩
  intro cut
  filter_upwards [lengths cut,valid.stretched b.rho_omega.le] with n hn localBudget
  exact ⟨hn.1,hn.2.1,localBudget⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalBottomSeedPhysicalBits

/-! # Exact fine prefix of a physically passing bottom-site occurrence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Diagonal.CellEntries Site.Programs
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0248 (bits_right)

/-- A retained checker presents the original public input immediately after
the original work. Each valid address reads the corresponding actual birth lane. -/
theorem birthBank_input {D ne np : ℕ} {P : Type} [Fintype P] {bitsP : P → ℕ}
    (N : Network D P bitsP) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np) (v : N.Site)
    (p : Lineage (Inherited.incoming N v)) (x : PowerInput N) (work : Fin p.birth.work → Bool) (j : Fin p.birth.incoming) :
    let current := inputWords N edges ports v (fun u => x.edges u.val) (fun u => x.ports u.val) ∘ Fin.cast p.size
    bits work (p.retention.readInput current) (p.birth.work+j.val) = birthInput N edges ports v p x j.val := by
  intro current
  refine (bits_right work (p.retention.readInput current) j).trans ?_
  simp only [birthInput,extendWork,dite_eq_left j.isLt,current]

end Packing.Inherited.Site.Lineage

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse CellAddresses BottomGridBank BottomReports Inherited GridBoxes
open GridPlacement Cover TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar Diagonal.CellEntries Diagonal.ExternalSew
open scoped Classical
set_option maxHeartbeats 1600000

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)

/-- Equality of deck tiles in the named native fine slab. -/
noncomputable local instance birthBitEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "Tile₀" => (Fin q → Deck (depth+2))
local notation "tiles" => GridHosts.tileCount q depth
local notation "lane₀" => GridHosts.wiredLane G tiles Fintype.card_pos
local notation "width₀" => (fun _ : Fin tiles => GridHosts.inputBlockWidth r n q depth)
local notation "net₀" => W.routedFine position
local notation "owner₀" => cell position W.route
local notation "packing₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "grouped₀" => W.seedGrouped position
local notation "wired₀" => wiredGrid G q depth order position
local notation "h₀" => seedChannelWidth n r q depth
variable {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin np) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2)) {copies : ℕ} (a : PowerInput ((wiredGrid G q depth order position).groupedRepeat
      (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) => GridHosts.inputBlockWidth r n q depth) order copies))
    (birthBank bank : ℕ → Bool) (base : ℕ) (i : Fin copies) (z : W.Hidden position)
local notation "slab" => W.seedSlab position code sites edges ports c
local notation "wide₀" => BottomRepeat.wide grouped₀ copies
local notation "slice₀" => copyInput (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
local notation "idx₀" => publicIndex net₀ owner₀ position packing₀ width₀ order lane₀ (W.seedLane_aligned position) edges ports channels groups c
local notation "input₀" => inputWords wide₀ channels groups c (fun e => PowerInput.edges a (Subtype.val e)) (fun p => PowerInput.ports a (Subtype.val p))

/-- A real checked copy's original fine bits consist of its free hidden choices
and the physically tied inputs of that same copy. Here the full restored input
may depend on the retained site and on the particular cube path. -/
theorem seedCopyInput_physicalBits
    (suffix : ∀ j : Fin (incoming wide₀ c), birthBank (copies*(slab).stride+j.val) = input₀ j)
    (window : ∀ j : Fin (slab).stride, bank (base+i.val*(slab).stride+j.val) = birthBank (i.val*(slab).stride+j.val))
    (guesses : ∀ j : Fin (slab).guessed, birthBank (i.val*(slab).stride+j.val) = ((guessedWords net₀ owner₀ c edges).symm (z c)) j)
    (reported : Fin (slab).used → Bool)
    (checks : (slab).Checks (fun j => birthBank (i.val*(slab).stride+j))
      (fun j => slice₀ copies (slab).stride birthBank i (idx₀ j)) (slice₀ copies (slab).stride birthBank i) reported)
    (j : Fin (stride net₀ owner₀ c)) :
    bank (base+i.val*(slab).stride+j.val) = physicalBits owner₀ position z packing₀ edges ports c
      (fun u => (W.seedCopyInput position a i).edges u.val) (fun u => (W.seedCopyInput position a i).ports u.val) j := by
  have boundary (k : Fin (slab).supplied) : slice₀ copies (slab).stride birthBank i (idx₀ k) =
      scalarFine net₀ owner₀ position packing₀ width₀ order lane₀ (W.seedLane_aligned position)
        edges ports channels groups c copies input₀ i k := suffix _
  have fine := W.seedCopyInput_fine position a i edges ports channels groups c
  refine (window ⟨j.val,(slab).fine_room j⟩).trans ?_
  obtain ⟨g,rfl⟩ := (finSumFinEquiv (m := guessedSize net₀ owner₀ c) (n := suppliedSize net₀ owner₀ c)).surjective j
  rcases g with k | k
  · simpa only [physicalBits,copyBits,finSumFinEquiv_symm_apply_castAdd,Sum.elim_inl,finSumFinEquiv_apply_left,Fin.val_castAdd] using guesses k
  · simp only [physicalBits,copyBits,finSumFinEquiv_apply_right,finSumFinEquiv_symm_apply_natAdd,Sum.elim_inr,Fin.val_natAdd]
    exact (checks.1 k).trans ((boundary k).trans (congrFun fine k))

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalBottomSeedCheckedWords

/-! # True supplied cable and exterior words of the original passing site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse CellAddresses BottomGridBank BottomReports Inherited GridBoxes
open GridPlacement Cover TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar Diagonal.CellEntries Diagonal.ExternalSew
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0354 (slice_words)
open scoped Classical
set_option maxHeartbeats 1600000

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)

/-- Equality of deck tiles in the original supplied-word checker. -/
noncomputable local instance checkedWordDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "Tile₀" => (Fin q → Deck (depth+2))
local notation "tiles" => GridHosts.tileCount q depth
local notation "lane₀" => GridHosts.wiredLane G tiles Fintype.card_pos
local notation "width₀" => (fun _ : Fin tiles => GridHosts.inputBlockWidth r n q depth)
local notation "net₀" => W.routedFine position
local notation "owner₀" => cell position W.route
local notation "packing₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "grouped₀" => W.seedGrouped position
local notation "wired₀" => wiredGrid G q depth order position
local notation "h₀" => seedChannelWidth n r q depth
variable {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin np) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2)) {copies : ℕ} (a : PowerInput ((wiredGrid G q depth order position).groupedRepeat
      (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) => GridHosts.inputBlockWidth r n q depth) order copies))
    (birthBank : ℕ → Bool) (i : Fin copies)
local notation "slab" => W.seedSlab position code sites edges ports c
local notation "wide₀" => BottomRepeat.wide grouped₀ copies
local notation "slice₀" => copyInput (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
local notation "input₀" => inputWords wide₀ channels groups c (fun e => PowerInput.edges a (Subtype.val e)) (fun p => PowerInput.ports a (Subtype.val p))

local notation "wire₀" => channelRead (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
local notation "port₀" => argumentRead (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order lane₀
    (W.seedLane_aligned position) channels groups c

/-- The channel and argument words used by the physical original-box test
are exactly the mathematical seed's cable and exterior bits for this copy. -/
theorem seedCopyInput_checkerWords
    (suffix : ∀ j : Fin (incoming wide₀ c), birthBank (copies*(slab).stride+j.val) = input₀ j) :
    wire₀ (slice₀ copies (slab).stride birthBank i) = (fun e => (W.seedCopyInput position a i).edges e.val) ∧
    port₀ (slice₀ copies (slab).stride birthBank i) = (fun p => (W.seedCopyInput position a i).ports p.val) := by
  let narrow := scalarSlice (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
    (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c copies input₀ i
  have eqn : slice₀ copies (slab).stride birthBank i = narrow := funext fun k => suffix _
  have words := slice_words (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
    (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
    copies (fun e => a.edges e.val) (fun p => a.ports p.val) i
  rw [eqn]
  let cables := fun e : Incident grouped₀ c => fun j => a.edges e.val (finProdFinEquiv (i,j))
  let arguments := fun p : Attached grouped₀ c => fun j => a.ports p.val (finProdFinEquiv (i,j))
  constructor
  · funext e j
    exact (congrFun words _).trans ((inputWords_wire grouped₀ channels groups c cables arguments e j).trans
      (W.seedCopyInput_edge position a i e.val j).symm)
  · funext p j
    let u : Attached grouped₀ c := ⟨(lane₀ p.val).1,(W.seedLane_aligned position p.val).trans p.property⟩
    exact (congrFun words _).trans ((inputWords_port grouped₀ channels groups c cables arguments u (lane₀ p.val).2).trans
      (W.seedCopyInput_port position a i p.val j).symm)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalEnrichedReportOwner

/-! # The actual numbered processor of each reported original power slot -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance filteredReportTeams {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j


open Inherited BorderVNP.Cube.Physical DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open GridPlacement CellSparse GridBoxes BottomReports
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

variable (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position)
    {cn cd blocks cb ch ck cs : ℕ} {C : ℕ}
    {cell : (network p fit position free count M bottom installed q).Site → Fin C}
    (slot : LiveBit (network p fit position free count M bottom installed q) cell ↪ Slot cn cd blocks (ch*cb))
    (path : Physical.Path (network p fit position free count M bottom installed q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))


variable {N : ℕ} (origin : Fin N ≃ Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2)))
    (label : Fin C → Label (cn+1) cd) (owners : Fin cd → Fin (R+1))
    {l : ReportLayout} (param : PairedParameters k s ≃ Fin l.parameters) (scalar : Gadget ≃ Fin l.gadgets)

local notation "fan₀" => EnrichedOuter.fan S
local notation "tag₀" => tags p fit W position free count M bottom installed y hy pos hg q z
local notation "batch₀" => SewnTape.teamNumber fan₀ T copies R count

/-- The actual final cell receiving the original named sidecar, obtained by
tracking this source tile through all selected public compression stages. -/
noncomputable def originalReportCell (j : Fin N) : Fin C :=
  cell ((enrichedOuterHosts M bottom q).site ⟨(origin j).1,Eq.mpr (congrArg Network.Site installed) (origin j).2⟩)

/-- The numbered tally and the actual native source map assign this occurrence
to the same processor on the current path, including selector-dependent labels. -/
theorem numbered_report_owner (i : Fin copies) (u : Fin (fan₀^T) × WeightSites (k+1) _ r (Fin.last k)) :
    let j := numberedOriginalReportSlots count param (i,u)
    let words := (tag₀).words.number batch₀ param scalar
    routedPowerOwner (numberTables param scalar (tag₀).tags) words label owners path j =
      owners (label (originalReportCell (cell := cell) p fit position free count M bottom installed q origin
        (W.weightRow position origin u)) (chosen cb cs path.2.2.2.1)) := by
  let old := originalReportSlots fan₀ T copies (Nat.clog 2 (r*(2*k+1)+1)) (i,u)
  let base₀ := base (Gadget := Gadget) p fit W position bottom installed
  let source := GridPlacement.cell position W.route (W.routedPowerSite position u.2)
  have named : origin (W.weightRow position origin u) = (u.1,source) := origin.apply_symm_apply _
  have where₀ : (base₀ (z u.1)).words.site ((i,()),u.2) = Eq.mpr (congrArg Network.Site installed) source :=
    (Tracked.castLayout_power_site installed.symm (W.bundle position copies (z u.1)) ((i,()),u.2)).trans
      (congrArg (Eq.mpr (congrArg Network.Site installed)) (W.bundle_power_site position (z u.1) i u.2))
  have here := enrichedSewn_power_owner (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom installed
    y hy pos base₀ hg q z (cell := cell) path label owners old
  have idx := (portEquiv fan₀ (Fin copies × Unit) T).apply_symm_apply (u.1,i,())
  change pathOwner label owners path (.inl ((tag₀).words.site ((numberSlot batch₀ param).symm (numberSlot batch₀ param old)))) = _
  rw [Equiv.symm_apply_apply]
  let process (v : ((packHistory bottom M.epoch T).term q).val.pack.layout.Site) :=
    owners (label (cell v) (chosen cb cs path.2.2.2.1))
  let kept := (enrichedOuterHosts M bottom q).site
  let address (b : Fin (fan₀^T) × (Fin copies × Unit)) :=
    process (kept ⟨b.1,(base₀ (z b.1)).words.site (b.2,u.2)⟩)
  let original (b : Fin (fan₀^T) × (Fin axes → Deck (gridDepth+2))) :=
    process (kept ⟨b.1,Eq.mpr (congrArg Network.Site installed) b.2⟩)
  have where' := congrArg (fun v : bottom.val.pack.layout.Site => process (kept ⟨u.1,v⟩)) where₀
  exact here.trans ((congrArg address idx).trans (where'.trans (congrArg original named).symm))


end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorTeamCost

/-! # The native compression time and the bytes passed to the typed initializer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open RoutingISA SparseExterior Packing.Directory BorderVNP.Cube

/-- Each descriptor emitted in the three native passes represents at least one live bit. -/
theorem stream_positive (l : HostScatter.Layout) (mem supplied : ℕ → ℕ) (rows : List Row)
    (data : ℕ → ℕ → Bool) (c : ℕ) (s : Span) (hs : s ∈ spans (stream l mem supplied rows) data c) :
    0 < s.bits.length := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
  have h := (stream_located l mem supplied rows q (List.mem_filter.mp hq).1).1
  simpa only [Quad.span,List.length_ofFn] using h

/-- The number of positive descriptors is bounded by the number of copied bits. -/
theorem span_count (ss : List Span) (pos : ∀ s ∈ ss, 0 < s.bits.length) : ss.length ≤ activeWidth ss := by
  induction ss with
  | nil => simp [activeWidth]
  | cons s ss ih =>
    have head := pos s (by simp)
    have tail := ih (fun x hx => pos x (by simp [hx]))
    simp only [activeWidth,List.map_cons,List.sum_cons,List.length_cons] at tail ⊢
    omega

end Diagonal.ExternalSew.Fragments

namespace RoutingISA.SparseExterior

open Cube.TeamRowClock Diagonal.ExternalSew.Fragments DiagonalTallyCellReports CellPacket
open scoped Classical

/-- The sparse field before the verbatim raw report suffix. -/
def Field.prefix (f : Field) := encode f.width [] 0 f.spans

/-- The report suffix has no framing cost beyond the already emitted end marker. -/
theorem Field.bytes_eq (f : Field) : f.bytes = f.prefix ++ f.tail := by
  have go (pos : ℕ) (ss : List Span) : encode f.width f.tail pos ss = encode f.width [] pos ss ++ f.tail := by
    induction ss generalizing pos with
    | nil => simp [encode]
    | cons s ss ih => simp [encode,ih,List.append_assoc]
  exact go 0 f.spans

private theorem prefix_charge (w : ℕ) (f : Field) (ordered : Ordered f.width 0 f.spans)
    (fit : f.width < 2^w) (pos : ∀ s ∈ f.spans, 0 < s.bits.length) :
    f.prefix.length ≤ (6*(w+1))*(activeWidth f.spans+1) := by
  have h := encode_length (w:=w) [] f.spans ordered fit
  change f.prefix.length ≤ (2*w+4)*(f.spans.length+1)+2*activeWidth f.spans+0 at h
  have pay := Nat.mul_le_mul_left (2*w+4) (Nat.add_le_add_right (span_count f.spans pos) 1)
  nlinarith only [h,pay,Nat.zero_le (w*activeWidth f.spans),Nat.zero_le w]

/-- Sum of the genuine compressed supplied fields, excluding their report suffixes.
Logical lengths of omitted zero runs are only read as word-sized integers. -/
theorem team_prefix {C : ℕ} (owner : Fin C → ℕ) (team w volume : ℕ) (f : Fin C → Field)
    (ordered : ∀ c, owner c=team → Ordered (f c).width 0 (f c).spans) (fit : ∀ c, owner c=team → (f c).width < 2^w)
    (pos : ∀ c, owner c=team → ∀ s ∈ (f c).spans, 0 < s.bits.length)
    (load : assignedSum owner team (fun c => activeWidth (f c).spans) ≤ volume) :
    assignedSum owner team (fun c => (f c).prefix.length) ≤ 6*(w+1)*(volume+C) := by
  let owned := Finset.univ.filter fun c => owner c=team
  have card : owned.card ≤ C := (Finset.card_le_card (Finset.filter_subset ..)).trans_eq (by simp)
  have sum := Finset.sum_le_sum (s:=owned) fun c hc =>
    let h := (Finset.mem_filter.mp hc).2
    prefix_charge w (f c) (ordered c h) (fit c h) (pos c h)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at sum
  rw [TypedBatch.assigned_eq_sum] at load ⊢
  exact sum.trans (Nat.mul_le_mul_left _ (Nat.add_le_add load card))

/-- The actual owned order reindexes all natural-valued physical row charges. -/
theorem owned_sum {C count : ℕ} (owner : Fin C → ℕ) (team : ℕ) (order : Fin count ≃ {c : Fin C // owner c=team})
    (weight : Fin C → ℕ) :
    (∑ i : Fin count, weight (order i).val) = assignedSum owner team weight := by
  have h := report_sum owner team order id weight
  simpa only [id_eq,List.map_ofFn,List.sum_ofFn,Function.comp_def] using h

/-- The raw report suffix contains the actual public count positions and one bit
per source-indexed original use. -/
theorem team_tails {Site : Type} {C count p R H B : ℕ} (owner : Fin C → ℕ) (team : ℕ)
    (order : Fin count ≃ {c : Fin C // owner c=team}) (l : ReportLayout) (r : Fin C → ReportCell l)
    (places : Fin C → Placed Site) (number : ∀ c, (places c).reports.length=l.gadgets)
    (width : ∀ c, ∀ v ∈ (places c).reports, v.length=l.countWidth)
    (pub : assignedSum owner team (fun c => ((places c).parts.flatMap CellSparse.Packet.Source.Part.publicBuffer).length) ≤ 2^p)
    (original : ((c : {c : Fin C // owner c=team}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) :
    assignedSum owner team (fun c => (r c).tailWidth) ≤ 2^p+R*(H*B) := by
  have uses := owned_use_le owner team (fun c => (r c).bundles) original
  have counts := count_public_capacity owner team order l places number width pub
  rw [←owned_sum owner team order] at uses ⊢
  simp only [ReportCell.tailWidth,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  have paid := Nat.mul_le_mul_left count (Nat.le_add_left (l.gadgets*l.countWidth) l.gadgets)
  omega

private theorem row_charge (o : Owned) (w : ℕ) (pos : ∀ s ∈ o.field.spans, 0 < s.bits.length) :
    o.charge w ≤ 200*(w+1)*(activeWidth o.field.spans+1)+7*o.field.tail.length := by
  have rows := Nat.mul_le_mul_left (20+11*w) (Nat.add_le_add_right (span_count o.field.spans pos) 1)
  change 1+readOwned.slots+(4+((20+11*w)*(o.field.spans.length+1)+7*activeWidth o.field.spans+7*o.field.tail.length))+publish.slots ≤ _
  have read : readOwned.slots=30 := by decide
  have out : publish.slots=6 := by decide
  rw [read,out]
  nlinarith only [rows,Nat.zero_le (w*activeWidth o.field.spans),Nat.zero_le w]

/-- The instruction-level budget in `prepare_run`, with charges for the true
owned cell spans, report bits and populated row headers. -/
theorem team_prepare {C count : ℕ} (owner : Fin C → ℕ) (team w volume reports : ℕ)
    (order : Fin count ≃ {c : Fin C // owner c=team}) (f : Fin C → Field) (os : ℕ → Owned)
    (fields : ∀ i : Fin count, (os i.val).field=f (order i).val)
    (pos : ∀ c, owner c=team → ∀ s ∈ (f c).spans, 0 < s.bits.length)
    (load : assignedSum owner team (fun c => activeWidth (f c).spans) ≤ volume)
    (tail : assignedSum owner team (fun c => (f c).tail.length) ≤ reports) :
    setup.slots+(∑ i ∈ Finset.range count, (os i).charge w)+1 ≤ 40+200*(w+1)*(C+volume)+7*reports := by
  have nrows : count ≤ C :=
    (Fintype.card_fin count ▸ Fintype.card_le_of_injective (fun i => (order i).val)
      (Subtype.val_injective.comp order.injective)).trans_eq (Fintype.card_fin C)
  have hs (i : Fin count) := row_charge (os i.val) w (fields i ▸ pos (order i).val (order i).property)
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hs i)
  simp only [fields,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id,mul_one] at sum
  rw [←owned_sum owner team order] at load tail
  have both := Nat.mul_le_mul_left (200*(w+1)) (Nat.add_le_add load nrows)
  rw [Nat.add_comm volume C] at both
  have seven := Nat.mul_le_mul_left 7 tail
  rw [← Fin.sum_univ_eq_sum_range]
  have st : setup.slots ≤ 39 := by decide
  omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end
