module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0261
public import OAI.Computability.BorderVNP.PlaneProof.S0100
public import OAI.Computability.BorderVNP.PlaneProof.S0195
public import OAI.Computability.BorderVNP.PlaneProof.S0168
public import OAI.Computability.BorderVNP.PlaneProof.S0259
public import OAI.Computability.BorderVNP.PlaneProof.S0028
public import OAI.Computability.BorderVNP.PlaneProof.S0252
public import OAI.Computability.BorderVNP.PlaneProof.S0229
public import Mathlib.Algebra.BigOperators.Intervals
public import OAI.Computability.BorderVNP.PlaneProof.S0123
public import OAI.Computability.BorderVNP.PlaneProof.S0256
public import OAI.Computability.BorderVNP.PlaneProof.S0098
public import OAI.Computability.BorderVNP.PlaneProof.S0214
public import OAI.Computability.BorderVNP.PlaneProof.S0218
public import OAI.Computability.BorderVNP.PlaneProof.S0260
public import OAI.Computability.BorderVNP.PlaneProof.S0257

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedRoutingHeaders

/-! # Frame fields for the routing result arrays

The public initialization table supplies fields 6, 7 and 11. The extended
literal header installs 64, 65 and 87, which point directly into the geometry
result. Other stage-specific fields can be selected independently.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- ABI entries for cable rows, private/live placements, and supplied wire offsets. -/
structure Header (head origin m C J : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Cable triples start at the geometry result. -/
  cables : mem (head+6) = origin
  /-- Sparse edge capacity includes hole slots. -/
  edges : mem (head+7) = m
  /-- Native cell ordinals range up to this count. -/
  cells : mem (head+11) = C
  /-- The private pairs are overwritten in place by the private prefix stage. -/
  privatePairs : mem (head+64) = (bases origin m C J).privatePairs
  /-- Live pairs already carry their final supplied offsets. -/
  livePairs : mem (head+65) = (bases origin m C J).livePairs
  /-- The cable source/destination supplied offsets follow the triples. -/
  ends : mem (head+87) = (bases origin m C J).ends

/-- Native boot copies public argument j+1 into frame slot j. -/
def core {W : ℕ} (other : Arg → Word W) (origin m C : ℕ) (i : Arg) : Word W :=
  match i.val with
  | 7 => word W origin
  | 8 => word W m
  | 12 => word W C
  | _ => other i

/-- The three array pointers carried in the 81-word extended header. -/
def extension {W : ℕ} (other : Fin 81 → Word W) (origin m C J : ℕ) (i : Fin 81) : Word W :=
  let h := bases origin m C J
  match i.val+31 with
  | 64 => word W h.privatePairs
  | 65 => word W h.livePairs
  | 87 => word W h.ends
  | _ => other i

/-- Inputs of the other native stages can be selected independently. -/
theorem extension_other {W : ℕ} (other : Fin 81 → Word W) (origin m C J : ℕ) (i : Fin 81)
    (outside : i.val+31 ∉ [64,65,87]) : extension other origin m C J i = other i := by
  unfold extension
  split <;> simp_all

/-- Read the routing header directly from the physical boot and extended-frame installer images. -/
theorem installed_header {W : ℕ} (pub : Arg → Word W) (ext : Fin 81 → Word W) (before : Memory W)
    (origin m C J : ℕ) (room : (bases origin m C J).livePairs < 2^W) :
    let args := core pub origin m C
    let mem := ExtendedFrame.installed (bootMemory args before 31) (args 0).val (extension ext origin m C J)
    Header (args 0).val origin m C J (readings mem) := by
  intro args mem
  have coreAt (i : Fin 31) : mem ((args 0).val+i.val) = args ⟨i.val+1,by omega⟩ := by
    have outside : (args 0).val+i.val < (args 0).val+31 := by have := i.isLt; omega
    rw [show mem ((args 0).val+i.val) = bootMemory args before 31 ((args 0).val+i.val) from
      ExtendedFrame.installed_outside _ _ _ _ (Or.inl outside)]
    simp [bootMemory,i.isLt]
  have extAt (j : Fin 81) : mem ((args 0).val+31+j.val) = extension ext origin m C J j :=
    ExtendedFrame.installed_at ..
  have v1 := congrArg Fin.val (coreAt 6)
  have v2 := congrArg Fin.val (coreAt 7)
  have v3 := congrArg Fin.val (coreAt 11)
  have v4 := congrArg Fin.val (extAt 33)
  have v5 := congrArg Fin.val (extAt 34)
  have v6 := congrArg Fin.val (extAt 56)
  dsimp only [bases] at room
  constructor
  · exact v1.trans (word_val _ _ (by omega))
  · exact v2.trans (word_val _ _ (by omega))
  · exact v3.trans (word_val _ _ (by omega))
  · simpa only [readings,Nat.add_assoc,show 31+(33 : Fin 81).val = 64 by decide] using v4.trans (word_val _ _ (by dsimp [bases]; omega))
  · simpa only [readings,Nat.add_assoc,show 31+(34 : Fin 81).val = 65 by decide] using v5.trans (word_val _ _ room)
  · simpa only [readings,Nat.add_assoc,show 31+(56 : Fin 81).val = 87 by decide] using v6.trans (word_val _ _ (by dsimp [bases]; omega))

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDirectoryAddressWidth

/-! # Word width of the real native directory traversal

The public array bases lie in the allocated workspace. Private descriptions occupy
reserved processor tails, and the cell report address gap is at most quadratic in the
processor size. These bounds suffice at the logarithmic native word width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open TeamScales

private theorem rounded_le_length {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : a ≤ 1) : width n a ≤ n := by
  apply Nat.floor_le_of_le
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ha).trans_eq (Real.rpow_one _)

/-- The scalar room, including every original placement offset and live lookup,
follows from the actual rounded field lengths, the reserved directory tails, and the
two public workspace base addresses. -/
theorem directory_slot_word_room {slots : ℕ} {n r pb lb gap W : ℕ} {α ξ : ℝ} (dir : Layout) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (teams : dir.teams ≤ n) (proc : dir.processors = r)
    (fields : dir.fields ≤ 2) (lit : dir.literal = literal α n) (linkEq : dir.link = link ξ dir.teams n)
    (sites : r ≤ dir.sites) (cover : dir.sites ≤ r*n) (block : dir.block = Packing.blockWidth slots dir.sites)
    (posSlots : 0 < slots) (literalSlots : r*dir.literal ≤ slots) (slotCap : slots ≤ r*n)
    (desc : dir.description ≤ dir.literal/2) (entries : dir.entries ≤ dir.teams*dir.sites)
    (tails : dir.entries*dir.description ≤ dir.teams*r*(dir.literal/2))
    (bases : pb ≤ 2*r*n ∧ lb ≤ 2*r*n) (extra : gap ≤ n^2) (word : 16*(logWidth r n+2) ≤ W) :
    let extent := 3*(r*n)^2
    width n (1/5)+gap+dir.entries*dir.description ≤ extent ∧
      wordBound (placementBound dir pb lb extent) < 2^W := by
  intro extent
  let U := r*n
  have hu : 1 ≤ U := one_le_mul_of_one_le_of_one_le hr hn
  have nU : n ≤ U := Nat.le_mul_of_pos_left _ hr
  have u2 : U ≤ U^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hu
  have n2 : n^2 ≤ U^2 := Nat.pow_le_pow_left nU _
  have literalBound : dir.literal ≤ n := lit ▸ rounded_le_length hn (by linarith : 1-α/3 ≤ 1)
  have descBound := desc.trans (Nat.div_le_self ..)
  have tailN := (Nat.div_le_self dir.literal 2).trans literalBound
  have linkBound : (dir.teams-1)*dir.link ≤ n := linkEq ▸
    (exterior_links_le ξ dir.teams n).trans (rounded_le_length hn (by linarith))
  have stride : dir.stride ≤ 3*U := by
    have h := Nat.mul_le_mul fields (literalBound.trans nU)
    change dir.fields*dir.literal+(dir.teams-1)*dir.link ≤ _
    omega
  have teamSites : dir.teams*dir.sites ≤ U^2 := by rw [sq]; exact Nat.mul_le_mul (teams.trans nU) cover
  have total : dir.entries*dir.description ≤ U^2 := by
    refine tails.trans ?_
    rw [Nat.mul_assoc,sq]
    exact Nat.mul_le_mul (teams.trans nU) (Nat.mul_le_mul_left r tailN)
  have sitesPos : 0 < dir.sites := hr.trans sites
  have blockBounds : 0 < dir.block ∧ dir.block ≤ U := by
    rw [block]
    have fits : slots ≤ dir.sites * Packing.blockWidth slots dir.sites := (ceilDiv_le_iff_le_mul sitesPos).mp le_rfl
    have pos : 0 < Packing.blockWidth slots dir.sites := by
      by_contra! h
      have : Packing.blockWidth slots dir.sites = 0 := by omega
      rw [this,Nat.mul_zero] at fits
      omega
    exact ⟨pos,(ceilDiv_le_iff_le_mul sitesPos).mpr (slotCap.trans (Nat.le_mul_of_pos_left _ sitesPos))⟩
  have candidate : dir.candidates ≤ 8*U^2 := by
    apply (dir.candidates_le blockBounds.1 fields ?_ (proc ▸ sites) entries).trans (Nat.mul_le_mul_left _ teamSites)
    rw [proc,block]
    exact literalSlots.trans ((ceilDiv_le_iff_le_mul sitesPos).mp le_rfl)
  have locals : width n (1/5)+gap+dir.entries*dir.description ≤ extent := by
    have wsmall := rounded_le_length hn (by norm_num : (1/5:ℝ) ≤ 1)
    change _ ≤ 3*U^2
    omega
  refine ⟨locals,?_⟩
  have bb : placementBound dir pb lb extent ≤ 32*U^2 := by
    dsimp only [placementBound]
    have hp : pb ≤ 2*U := by simpa only [U,Nat.mul_assoc] using bases.1
    have hl : lb ≤ 2*U := by simpa only [U,Nat.mul_assoc] using bases.2
    have ext : extent = 3*U^2 := rfl
    rw [ext]
    omega
  let L := logWidth r n
  have ul : U ≤ 2^L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    exact (show U ≤ 2*n*r by dsimp [U]; nlinarith).trans (Nat.le_pow_clog (by decide) _)
  have small : placementBound dir pb lb extent < 2^(2*L+6) := by
    have square := Nat.pow_le_pow_left ul 2
    rw [←pow_mul,Nat.mul_comm L 2] at square
    rw [pow_add]
    norm_num
    have pos := Nat.two_pow_pos (2*L)
    omega
  exact placement_word_room small (by change 16*(L+2) ≤ W at word; omega)

/-- The full rectangular processor slot reservation also satisfies the native word bound. -/
theorem directory_word_room {n r pb lb gap W : ℕ} {α ξ : ℝ} (dir : Layout) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (teams : dir.teams ≤ n) (proc : dir.processors = r)
    (fields : dir.fields ≤ 2) (lit : dir.literal = literal α n) (linkEq : dir.link = link ξ dir.teams n)
    (sites : r ≤ dir.sites) (cover : dir.sites ≤ r*n) (block : dir.block = Packing.blockWidth (r*n) dir.sites)
    (desc : dir.description ≤ dir.literal/2) (entries : dir.entries ≤ dir.teams*dir.sites)
    (tails : dir.entries*dir.description ≤ dir.teams*r*(dir.literal/2))
    (bases : pb ≤ 2*r*n ∧ lb ≤ 2*r*n) (extra : gap ≤ n^2) (word : 16*(logWidth r n+2) ≤ W) :
    let extent := 3*(r*n)^2
    width n (1/5)+gap+dir.entries*dir.description ≤ extent ∧
      wordBound (placementBound dir pb lb extent) < 2^W := by
  have hLit : dir.literal ≤ n := lit ▸ rounded_le_length hn (by linarith : 1-α/3 ≤ 1)
  exact directory_slot_word_room dir hn hr hα hξ teams proc fields lit linkEq sites cover block
    (Nat.mul_pos hr hn) (Nat.mul_le_mul_left r hLit) le_rfl desc entries tails bases extra word

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalNativeTally

/-! # The native allocated subtotal program serializes the physical path's monomial data

The native common prefix is expressed using current physical owners. After each local
row is checked, its column totals supply the original mathematical parameter powers and
gadget multiplicities at the exact little-endian addresses used by the residue reader.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM
open DiagonalTallyMaterialize RoutingISA
open DiagonalResidueRAM (word)
open scoped BigOperators Classical

variable {n d blocks b h K s D B T H U w : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry (Fin H) (Fin U)))
    (x : Ports bits) (pos : Packet n d blocks → TableEntry n b h K s → Fin U)
    (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
    (label : Cell → Label (n+1) d) (team : Fin d → Fin T)
    (a : Path N cell n d blocks b h K s) (t : Fin T)
    (o : Orders tags words label team a t) (uses : PowerSlot (Fin T) (Fin H) B → UseRead)
    (cells : ∀ c : Cell, CellRead {v : N.Site // cell v = c} U)
    (packets : Packet n d blocks × Vertex (n+1) → PacketRead)

/-- Actual RAM execution from the operand directory and physical broadcast. The low-to-high
word bits at the end are the totals of the physical path tally for this same assignment.
This remains valid when the selected gadget scalar is zero in the ambient field. -/
theorem allocate_path_tallies (arena : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (state : Bank w) (mem : Memory w) (ptr : ℕ) (hT : arena.teams = T) (dim : arena.dim = H+U)
    (own : arena.team = t.val)
    (useBit : ∀ i, (uses i).bit = words.localUse (pathEdges slot a) (fun _ p => x p.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v = c}) g,
      (((cells c).observed v).filterMap Prod.snd).count g.val =
        (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g) :
    ∀ os : List Operand, (os.map Operand.pair).Perm
      ((operands tags pos words label team a t o uses cells packets).map Operand.pair) →
    let rows := fun (i : Fin arena.teams) (j : Fin arena.dim) =>
      physicalRow slot tags x pos words label team a (Fin.cast hT i) (Fin.cast dim j)
    arena.seed pub mem ptr → arena.Fits w (pub 0).val → (pub 0).val+101 < 2^w →
    supplied mem arena.fresh ptr os →
    (∀ q, operandReads ptr os q → outsidePointers (pub 0).val q) →
    (∀ q, arena.raw≤q → q<arena.raw+(arena.teams*arena.dim)*arena.width → outsidePointers (pub 0).val q) →
    arena.count = o.nUse + o.nCell*U + o.nVertex →
    DiagonalTallyBits.WordsAt mem arena.raw (DiagonalTallyRAM.broadcast arena.width rows) →
    (∀ i c, rows i c < 2^arena.width) → (∀ c, ∑ i, rows i c < 2^w) →
    ∃ es z mz, Runs pub mac allocateAndEvaluate state mem es z mz ∧
      traceCost es ≤ allocateTallies.slots + arena.work w os ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) ∧
      ∀ c : Fin (H+U), ∀ j<w, mz ((arena.bitFrame w).dst+(c.val*w+j)) =
        word w (((∑ i : Fin T, tallyRow (pathTally slot tags x pos words label team a) i c).testBit j).toNat) := by
  intro os perm rows seed fit dir ops sep raw count bits rowFit sumFit
  have localCounts (c : Fin arena.dim) : arena.localRow os c.val = rows ⟨arena.team,fit.team⟩ c := by
    have castTeam : Fin.cast hT ⟨arena.team,fit.team⟩ = t := Fin.ext own
    unfold rows
    rw [castTeam]
    exact (increment_pair_perm perm arena.frame.localBase c.val).trans
      (increment_eq_row slot tags x pos words label team a t o uses cells packets arena.frame.localBase
        (Fin.cast dim c) useBit siteID)
  obtain ⟨es,z,mz,run,cost,good,result⟩ := allocateAndEvaluate_natural_runs arena pub mac state mem os ptr rows
    seed fit dir ops sep raw ((by simpa only [List.length_map] using perm.length_eq : os.length =
      (operands tags pos words label team a t o uses cells packets).length).trans
      ((operands_length tags pos words label team a t o uses cells packets).trans count.symm))
    (fun op hm => by
      obtain ⟨other,ho,eq⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map.mpr ⟨op,hm,rfl⟩))
      rw [←eq,dim]
      exact operands_coordinates tags pos words label team a t o uses cells packets other ho)
    bits localCounts rowFit sumFit
  refine ⟨es,z,mz,run,cost,good,fun c j hj => ?_⟩
  have value := result (Fin.cast dim.symm c) j hj
  have eq : (∑ i, rows i (Fin.cast dim.symm c)) =
      ∑ i : Fin T, tallyRow (pathTally slot tags x pos words label team a) i c := by
    change (∑ i, physicalRow slot tags x pos words label team a ((finCongr hT) i) (Fin.cast dim (Fin.cast dim.symm c))) = _
    rw [Fin.cast_cast,Fin.cast_eq_self,(finCongr hT).sum_comp (fun i => physicalRow slot tags x pos words label team a i c),
      sum_physicalRow]
  exact value.trans (congrArg (fun z : ℕ => word w (z.testBit j).toNat) eq)

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteScalarLibraryCalls

/-! # Two real private opcodes in the finite-field team

The compact signed validator stays at its original identifiers. Identifier one
runs the bit-major field reader on one tape of the same architecture. It gives a
positive signed RAM return and supplies the genuine field value to the weighted
processor when its actual count word burst is valid.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteScalarLibrary

open TeamSite TeamPrivateTape TeamPrivateValue VPVNP.BurstRAM
open scoped Classical

/-- Number of binary tracks for blank, zero, and one on a native tape. -/
abbrev AlphabetWidth := Fintype.card (Option Bool)
variable {Q : Type} {m w d : ℕ} (F : Type*) [Field F] [Fintype F]
/-- The finite control labels of both installed kinds of private routine. -/
abbrev Control (Q : Type) (F : Type*) [Fintype F] := Q ⊕ FiniteScalarRounds.Phase (Fintype.card F)

/-- Widen the scalar routine to the cell's existing tape count and symbol width. -/
noncomputable def scalarMacro (tape : Fin m) : Macro (Control Q F) (Option Bool) m AlphabetWidth :=
  let M := FiniteScalarRounds.routine F
  ⟨M.alphabet,M.digit,tape,rightTable tape M.table,.inr M.start⟩

/-- Overlay the scalar routine at identifier one without changing any existing
cell validation or administrative routine at the other identifiers. -/
noncomputable def combine (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth) :
    Fin 8 → Macro (Control Q F) (Option Bool) m AlphabetWidth :=
  fun i => if i=1 then scalarMacro F (lib i).inputTape else leftMacro (lib i)

/-- The installed field terminals on the exact same combined library. -/
noncomputable def returns (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth)
    (old : FieldProcessor.Returns Q (Option Bool) F m 8) :
    FieldProcessor.Returns (Control Q F) (Option Bool) F m 8 :=
  fun i => if i=1 then rightReturn (lib i).inputTape (FiniteScalarRounds.result F) else leftReturn (old i)

/-- A call at any original signed opcode retains its old RAM result. -/
theorem original_eval (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth) (j : Fin 8) (hj : j ≠ 1)
    (fuel : ℕ) (vs : List (Word w)) (choices : List Bool) :
    (combine F lib j).eval fuel vs choices = (lib j).eval fuel vs choices := by
  rw [combine,ite_eq_right hj,left_eval_eq]

/-- All non-scalar routine cutoffs still use the original native clock. -/
theorem original_bounded (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth) (j : Fin 8) (hj : j ≠ 1)
    (fuel : ℕ) (vs : List (Word w)) :
    (combine F lib j).bounded fuel vs ↔ (lib j).bounded fuel vs := by
  rw [combine,ite_eq_right hj]
  exact left_bounded ..

private theorem one_input (tape : Fin m) (bs : List Bool) :
    (fun _ : Fin 1 => input none some tape bs tape) = input none some (0 : Fin 1) bs := by
  funext i
  have hi : i=0 := Subsingleton.elim ..
  simp [input,hi]

/-- The added private opcode halts within one native tick per available input bit. -/
theorem scalar_bounded (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth)
    (fuel : ℕ) (vs : List (Word w)) (fits : vs.length*w < fuel) :
    (combine F lib 1).bounded fuel vs := by
  rw [combine,ite_eq_left rfl]
  unfold Macro.bounded scalarMacro
  rw [right_bounded]
  change TapeStops (FiniteScalarRounds.table F) none fuel _ (fun _ => input none some (lib 1).inputTape (TeamPrivateCall.inputBits vs) (lib 1).inputTape)
  rw [one_input]
  exact FiniteScalarRounds.bounded F vs fuel fits

/-- The field return of the actual combined opcode reads precisely the word
array produced by the existing compact writer. -/
theorem scalar_return (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth)
    (old : FieldProcessor.Returns Q (Option Bool) F m 8)
    (c : FiniteScalarRounds.Index F → Fin d → Bool) (hw : 0<w) (event : TeamRAM.Event w) (fuel : ℕ)
    (words : event.old = RoutingISA.CompactFrame.pack w (FiniteScalarRounds.stream F c))
    (fits : 2*d*Fintype.card F < fuel) :
    FieldProcessor.returned (combine F lib 1) (returns F lib old 1) fuel event =
      if event.choices.isEmpty then some (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (List.ofFn (c i))) else none := by
  simp only [combine,returns,ite_true,scalarMacro,FieldProcessor.returned,right_value]
  change FieldSelect.nativeReturn (FiniteScalarRounds.table F) none (FiniteScalarRounds.result F) fuel _
    (fun _ => input none some (lib 1).inputTape (TeamPrivateCall.inputBits event.old) (lib 1).inputTape) event.choices = _
  rw [one_input]
  exact FiniteScalarRounds.event_value F hw c event fuel words fits

/-- Non-scalar field outputs, even outside the prime field, are left unchanged. -/
theorem original_return (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth)
    (old : FieldProcessor.Returns Q (Option Bool) F m 8) (j : Fin 8) (hj : j≠1) (fuel : ℕ) (event : TeamRAM.Event w) :
    FieldProcessor.returned (combine F lib j) (returns F lib old j) fuel event =
      FieldProcessor.returned (lib j) (old j) fuel event := by
  simp only [combine,returns,hj,ite_false,FieldProcessor.returned,leftMacro,left_value]

end FiniteScalarLibrary

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAFiniteScalarBatch

/-! # Chronological finite-field scalar calls after the owned cell validators

The fixed stage reloads the prepared compact task table, obtains each actual
tail width by its global call-row number, and executes one field routine.
Its sole successful chronology includes all ordinary packing stores and one
field-returning burst per owned cell, with no new choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FiniteScalarBatch

open VPVNP.BurstRAM CellDispatch Finset

/-- Reload the concrete frame and task-directory operands after the signed validators. -/
def setup : Code := .block [readFrame 40 62 63 30,readFrame 41 62 63 89,readFrame 42 62 63 90,
  readFrame 50 62 63 14,readFrame 51 62 63 92,.constant 52 7,.binary .add 51 51 52,.load 51 51,
  .constant 52 3,.constant 43 0,.constant 44 7,.constant 47 1]

/-- Fixed scalar suffix entry with one loop iteration per owned typed task. -/
def code : Code := .seq setup (.whileLt 43 42 body)

/-- The scalar suffix writes only packed count words into the existing cell scratch arenas. -/
def written {w : ℕ} (m : Memory w) (rows : ℕ → Row) : ℕ → Memory w
  | 0 => m
  | i+1 => (rows i).image (written m rows i)

/-- Recognize a native private call, including a call on a zero-length interval. -/
def isBurst {w : ℕ} (e : TeamRAM.Event w) : Bool := match e.action with
  | .burst .. => true
  | .ordinary .. => false

/-- Every private call in the scalar suffix, in instruction order. -/
def bursts {w : ℕ} (es : List (TeamRAM.Event w)) := es.filter isBurst

/-- The one genuine scalar return at the indicated owned cell. -/
def Row.event (r : Row) (w : ℕ) := FiniteScalarCall.event r.task.cell.scratchBase (r.words w)

private theorem noBursts {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c s m es t mt} (run : Runs pub mac c s m es t mt) (h : c.deterministic=true) : bursts es=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro e he
  obtain ⟨p,action⟩ := FiniteDiagonal.ordinary_of_deterministic run h e he
  simp [isBurst,action]

private theorem rowBursts {w : ℕ} (r : Row) : bursts [r.event w,tick w] = [r.event w] := rfl

private theorem setup_run {w table count calls tails : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame : (pub 0).val+92 < 2^w)
    (width : (m ((pub 0).val+30)).val=w) (tableWord : (m ((pub 0).val+89)).val=table)
    (len : (m ((pub 0).val+90)).val=count) (callWord : (m ((pub 0).val+14)).val=calls)
    (control : (m ((pub 0).val+92)).val+7 < 2^w) (tailWord : (m ((m ((pub 0).val+92)).val+7)).val=tails) :
    ∃ es t, Runs pub mac setup s m es t m ∧ traceCost es ≤ setup.slots ∧ Ready table count calls tails 0 t := by
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide:=true}) [setup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,readings]
    have nz : w ≠ 0 := by rintro rfl; simp at frame
    omega
  obtain ⟨es,t,r,c,hr⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨_,t,r,c,?_⟩
  change (readings t 40=w ∧ readings t 41=table ∧ readings t 42=count ∧ readings t 43=0 ∧
    readings t 44=7 ∧ readings t 47=1) ∧ readings t 50=calls ∧ readings t 51=tails ∧ readings t 52=3
  rw [hr]
  simp (config := {decide:=true}) [setup,readFrame,Code.block,Code.evalNat,addressOp,readings,width,tableWord,len,callWord,tailWord]

private theorem loop {w table count calls tails : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (m : Memory w) (rows : ℕ → Row) (hw : 0 < w) (space : table+7*count ≤ 2^w)
    (source : ∀ i < count, Stored (rows i) (written m rows i) table calls tails i)
    (fit : ∀ i < count, Fits (rows i) w tails)
    (scalar : ∀ i < count, ∀ bs, mac 1 ((rows i).words w) bs = if bs.isEmpty then some .plus else none)
    (i : ℕ) (hi : i ≤ count) (s : Bank w) (ready : Ready table count calls tails i s) :
    ∃ es t, Runs pub mac (.whileLt 43 42 body) s (written m rows i) es t (written m rows count) ∧
      traceCost es ≤ (∑ j ∈ Ico i count, ((rows j).cost w+1))+1 ∧
      bursts es = (List.range' i (count-i)).map (fun j => (rows j).event w) ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      ∀ fs v mv, Runs pub mac (.whileLt 43 42 body) s (written m rows i) fs v mv →
        fs=es ∧ v=t ∧ mv=written m rows count := by
  have hindex := ready.1.2.2.2.1
  have hcount := ready.1.2.2.1
  by_cases endRow : i=count
  · rw [endRow]
    have guard : ¬ s 43 < s 42 := show ¬ (s 43).val < (s 42).val by omega
    refine ⟨[tick w],s,.whileDone guard,?_,?_,?_,fun _ _ _ r => while_last r guard⟩
    · change 1 ≤ _; omega
    · simp [bursts,isBurst,tick]
    · simp [tick]
  · have lt : i<count := by omega
    have guard : s 43 < s 42 := show (s 43).val < (s 42).val by omega
    obtain ⟨pre,u,v,ordinary,first,cost,next,unique⟩ := body_run (pub:=pub) (mac:=mac) (rows i) s
      (written m rows i) hw ready (source i lt) (fit i lt) lt space (scalar i lt)
    let one := pre++[(rows i).event w,tick w]
    change Runs pub mac body s (written m rows i) one v (written m rows (i+1)) at first
    obtain ⟨ys,t,rest,cy,byes,clean,only⟩ := loop pub mac m rows hw space source fit scalar (i+1) lt v next
    refine ⟨_,t,.whileStep guard first rest,?_,?_,?_,?_⟩
    · change 1+traceCost (one++ys) ≤ _
      rw [show traceCost (one++ys) = traceCost one+traceCost ys from VPVNP.RAMBuckets.cost_append ..,sum_eq_sum_Ico_succ_bot lt]
      change traceCost one ≤ (rows i).cost w at cost
      omega
    · have bp := noBursts ordinary (by decide)
      have br := rowBursts (w:=w) (rows i)
      have hr : count-i = (count-(i+1))+1 := by omega
      simp only [bursts] at bp br byes ⊢
      have firstFalse : isBurst (tick w) = false := rfl
      simp only [List.filter_cons,firstFalse,Bool.false_eq_true,ite_false,one,List.filter_append,bp,br,byes,List.nil_append,hr,
        List.range'_succ,List.map_cons,List.singleton_append]
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨rfl,rfl⟩
      · rcases List.mem_append.mp he with h | h
        · rcases List.mem_append.mp h with h | h
          · exact ordinary.unsigned_events (by decide) _ h
          · rcases List.mem_cons.mp h with rfl | h
            · exact ⟨rfl,rfl⟩
            · obtain rfl := List.mem_singleton.mp h; exact ⟨rfl,rfl⟩
        · exact clean _ h
    · intro fs b mb r
      obtain ⟨gs,a,ma,zs,rfl,step,ending⟩ := while_next r guard
      obtain ⟨rfl,rfl,rfl⟩ := unique _ _ _ step
      obtain ⟨rfl,rfl,rfl⟩ := only _ _ _ ending
      exact ⟨rfl,rfl,rfl⟩
termination_by count-i

/-- The actual native suffix has one returning chronology. The private calls are
exactly the ordered fixed-macro events on the bit-major reports, with no further
private guesses and with total RAM charge linear in the true supplied tail sizes. -/
theorem run {w table count calls tails : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (rows : ℕ → Row) (frame : (pub 0).val+92 < 2^w)
    (width : (m ((pub 0).val+30)).val=w) (tableWord : (m ((pub 0).val+89)).val=table)
    (len : (m ((pub 0).val+90)).val=count) (callWord : (m ((pub 0).val+14)).val=calls)
    (control : (m ((pub 0).val+92)).val+7 < 2^w) (tailWord : (m ((m ((pub 0).val+92)).val+7)).val=tails)
    (space : table+7*count ≤ 2^w)
    (source : ∀ i < count, Stored (rows i) (written m rows i) table calls tails i)
    (fit : ∀ i < count, Fits (rows i) w tails)
    (scalar : ∀ i < count, ∀ bs, mac 1 ((rows i).words w) bs = if bs.isEmpty then some .plus else none) :
    ∃ es t, Runs pub mac code s m es t (written m rows count) ∧
      traceCost es ≤ setup.slots+(∑ j ∈ Finset.range count, ((rows j).cost w+1))+1 ∧
      bursts es = (List.range count).map (fun j => (rows j).event w) ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      ∀ fs v mv, Runs pub mac code s m fs v mv → fs=es ∧ v=t ∧ mv=written m rows count := by
  obtain ⟨gs,u,init,cs,ready⟩ := setup_run pub mac s m frame width tableWord len callWord control tailWord
  have hw : 0 < w := by cases w with
    | zero => simp at frame
    | succ w => exact Nat.zero_lt_succ w
  obtain ⟨ys,t,rest,cy,bs,cl,only⟩ := loop pub mac m rows hw space source fit scalar 0 (Nat.zero_le _) u ready
  refine ⟨_,t,init.seq rest,?_,?_,?_,?_⟩
  · rw [show traceCost (gs++ys)=traceCost gs+traceCost ys from VPVNP.RAMBuckets.cost_append ..]
    rw [Nat.Ico_zero_eq_range] at cy
    omega
  · have zero := noBursts init (by decide)
    change bursts (gs++ys) = _
    rw [show bursts (gs++ys) = bursts gs++bursts ys from List.filter_append ..,zero,List.nil_append,bs]
    simp [List.range_eq_range']
  · exact fun e he => (List.mem_append.mp he).elim (init.unsigned_events (by decide) e) (cl e)
  · intro fs v mv r
    obtain ⟨zs,a,ma,ss,rfl,first,ending⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := init.unique_of_deterministic (by decide) first
    obtain ⟨rfl,rfl,rfl⟩ := only _ _ _ ending
    exact ⟨rfl,rfl,rfl⟩

end RoutingISA.FiniteScalarBatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalCubeDirectories

/-! # Expanding the field-valued host into all actual sparse private work tapes

The independently opened endpoints supply each inherited site's incoming
lanes in the same order as the public geometry. Each site's tensor entry
is the sum of its field-weighted observations over all private work bits.
Distributing these sums retains every successful sign and selected scalar
ID, as well as zero-valued observations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Crossing Packing Packing.Inherited BorderVNP.Cube.Physical
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits} {F : Type*} [Field F]

/-- The inherited sparse directories realizing the actual field table of
one selected packed host. -/
structure FieldSiteDirectory (N : Network D P bits) (T : N.Tables F) where
  /-- Edge directory capacity. -/
  edgeCapacity : ℕ
  /-- External port directory capacity. -/
  portCapacity : ℕ
  /-- The actual numbered edge and port rows. -/
  edgeID : N.Edge ↪ Fin edgeCapacity
  /-- Public row number of each external port. -/
  portID : P ↪ Fin portCapacity
  /-- Sparse field site attached at each original position. -/
  site : N.Site → Inherited.Site
  /-- Every numbered scalar entry has a fixed field value. -/
  values : ℕ → F
  /-- Incident rows supply the precise width recorded at the site. -/
  incoming : ∀ v, (site v).incoming = Inherited.incoming N v
  /-- Field-valued site realizations, propagated through the genuine history. -/
  models : ∀ v, (site v).Models N edgeID portID v (incoming v) (fieldWeight values) T

namespace FieldSiteDirectory

variable {T : N.Tables F} (S : FieldSiteDirectory N T) (L : FieldPacketPlan N F)

/-- All private work bits of all inherited sparse sites, in their actual local lengths. -/
abbrev Work := ∀ v : N.Site, Fin (S.site v).work → Bool

/-- The incoming lanes, after the two packet endpoints have been opened. -/
noncomputable def input (x : Ports bits) (a : L.Path) (v : N.Site) :
    Fin (S.site v).incoming → Bool :=
  fun k => inputWords N S.edgeID S.portID v
    (fun i => siteWord N L.cell v i a.1 (fun dir j => readEnd a.2.1 a.2.2.1 dir (L.slot j)))
    (fun p => x p.val) (Fin.cast (S.incoming v) k)

/-- Actual scalar contribution of one site's parsed list of signs and table positions. -/
noncomputable def siteValue (x : Ports bits) (a : L.Path) (v : N.Site)
    (work : Fin (S.site v).work → Bool) : F :=
  ((S.site v).observe (Inherited.bits work (S.input L x a v))).elim 0 (fieldWeight S.values)

/-- The row validity tests and private factors are now all evaluated at
fixed bits, without contracting any hidden original or paid site. -/
noncomputable def hostValue (x : Ports bits) (a : L.Path) (work : S.Work) : F :=
  if ∀ z ∉ Set.range L.slot, readEnd a.2.1 a.2.2.1 false z = false ∧ readEnd a.2.1 a.2.2.1 true z = false then
    ∏ v, S.siteValue L x a v (work v)
  else 0

/-- Product of the fully opened host and cube on one complete assignment. -/
noncomputable def pathValue (x : Ports bits) (a : L.Path) (work : S.Work) : F :=
  S.hostValue L x a work * cubeTermWeight L.table (fun _ _ => 1) a.2

/-- Each host entry at independently supplied endpoint words has the full
sum over the real site work bits, including all bottom private choices. -/
theorem host_eq_sum (x : Ports bits) (a : L.Path) :
    L.scalarHost T x a.1 a.2.1 a.2.2.1 = ∑ work : S.Work, S.hostValue L x a work := by
  by_cases hp : ∀ z ∉ Set.range L.slot, readEnd a.2.1 a.2.2.1 false z = false ∧
      readEnd a.2.1 a.2.2.1 true z = false
  · simp only [FieldPacketPlan.scalarHost,hostValue,ite_eq_left hp]
    let read (v : N.Site) := T v
      (fun i => siteWord N L.cell v i a.1 (fun dir j => readEnd a.2.1 a.2.2.1 dir (L.slot j)))
      (fun p => x p.val)
    trans ∏ v, read v
    · exact Fintype.prod_fiberwise L.cell read
    · refine (Finset.prod_congr rfl (fun v _ => (S.models v _ _).symm)).trans ?_
      exact Fintype.prod_sum (S.siteValue L x a)
  · simp only [FieldPacketPlan.scalarHost,hostValue,ite_eq_right hp,Finset.sum_const_zero]

/-- At every full cube assignment, the true scalar weight is the sum of
the sparse physical table products on the fine work assignments. -/
theorem weight_eq_sum (x : Ports bits) (a : L.Path) :
    L.weight T x a = ∑ work : S.Work, S.pathValue L x a work := by
  rw [L.weight_eq_cubeTermWeight]
  simp only [pathValue,← Finset.sum_mul]
  simp only [cubeTermWeight,one_mul]
  rw [S.host_eq_sum L x a]

end FieldSiteDirectory
end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FinitePrewireNetwork

/-! # Prewiring the terminals of any trivalent finite-field input network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FinitePrewire

open Crossing ParseBatch
open scoped BigOperators Classical

variable {D : ℕ} {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
    (f : X → (Y ⊕ I) ⊕ Bool) (B : Network D X (fun _ => 1))

/-- The freely visible Y bits are leaves. All original X terminals have become
internal join cables, with I variables summed by the bounded-degree fanout component. -/
noncomputable abbrev wired := sewn ((outer f).network.inDimension D) B

/-- Install the equality/clamp tests along with the *given* tensor tables of B. -/
noncomputable def wiredTables {A : Type*} [CommSemiring A] (table : B.Tables A) : (wired f B).Tables A :=
  sewnTables ((outer f).network.inDimension D) B ((outer f).tables (test f)) table

/-- Even if many old terminals share one private variable, this contraction
sums that variable once and pins every literal zero before routing. -/
theorem wired_value {A : Type*} [CommSemiring A] (table : B.Tables A) (y : Y → Bool) :
    (wired f B).value (wiredTables f B table) (fun p _ => y p) =
    ∑ h : I → Bool, B.value table (fun x _ => Prewire.readInput f y h x) := by
  refine (value_sewn ((outer f).network.inDimension D) B ((outer f).tables (test f)) table y).trans ?_
  have hv (x : X → Bool) :
      ((outer f).network.inDimension D).value ((outer f).tables (test (A := A) f))
        (fun p _ => p.elim y x) = ∑ h : I → Bool, if x = Prewire.readInput f y h then 1 else 0 :=
    outer_value f y x
  simp_rw [hv,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro h _
  simp [ite_mul]

/-- No local table of the proposed network increases in degree when its ports
become join edges. Several ports may originally be attached at the same site. -/
theorem wired_trivalent (hb : B.Trivalent) : (wired f B).Trivalent :=
  trivalent_sewn _ B (outer_trivalent f) hb

/-- The retained public field bits have distinct physical input leaves. -/
theorem wired_attach_injective : Function.Injective (wired f B).attach :=
  sewn_attach_injective _ B (outer f).distinct_input_leaves

/-- The full prewiring costs at most fifteen sites, edges and terminals per
old visible input bit, in addition to the proposed network's original volume. -/
theorem wired_volume (h : Fintype.card Y + Fintype.card I ≤ Fintype.card X) :
    (wired f B).bitVolume ≤ B.bitVolume + 15*Fintype.card X := by
  have hv := sewn_volume ((outer f).network.inDimension D) B
  have ho : ((outer f).network.inDimension D).bitVolume ≤ 15*Fintype.card X := outer_volume f h
  change (sewn ((outer f).network.inDimension D) B).bitVolume ≤ _
  omega

end FinitePrewire

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteSewnFieldRunCount

/-! # Maximal exterior staging intervals fit any genuine interval cover

Each physical row translates one old interval with a fixed displacement
or pins the entire interval to zero. It can therefore contain the final
lane of at most one maximal run of the actual partial source map.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0260 (start slope runStart interval)

private theorem cover_label {old next : ℕ} {read : Fin old → Option (Fin next)} {runs : List Interval}
    (cover : Covers runs read) (p : Interval) (hp : p ∈ runs) (k : Fin old)
    (h₁ : p.oldStart ≤ k.val) (h₂ : k.val < p.oldStart+p.width) :
    slope read k.val = p.source.map (fun j => (j : ℤ)-p.oldStart) := by
  have h := cover.agrees p hp (k.val-p.oldStart) (by omega) k (Nat.add_sub_of_le h₁).symm
  change (if h : k.val < old then (read ⟨k.val,h⟩).map (fun j => (j.val : ℤ)-k.val) else none) = _
  rw [dite_eq_left k.isLt]
  cases a : read k <;> cases b : p.source <;> simp_all
  omega

private theorem start_eq_of_constant {α : Type*} [DecidableEq α] (label : ℕ → α) (i j : ℕ) (hij : i ≤ j)
    (same : ∀ k, i ≤ k → k ≤ j → label k = label i) : start label j = start label i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have h : label (j+1) = label j := (same _ (by omega) le_rfl).trans (same _ hij (by omega)).symm
    rw [start,ite_eq_left h]
    exact ih fun k hl hr => same k hl (by omega)

/-- The canonical zero/equality rows never exceed the size of any physical
interval description covering the same partial source map. -/
theorem intervals_length_le {old next : ℕ} (read : Fin old → Option (Fin next)) (runs : List Interval)
    (cover : Covers runs read) : (intervals read).length ≤ runs.length := by
  let ends := Finset.univ.filter (fun k : Fin old => ∀ j : Fin old, runStart read j = runStart read k → j ≤ k)
  have existsRow (k : Fin old) : ∃ a : Fin runs.length,
      (runs.get a).oldStart ≤ k.val ∧ k.val < (runs.get a).oldStart+(runs.get a).width := by
    obtain ⟨p,hp,i,hi,hk⟩ := cover.covers k
    obtain ⟨a,ha⟩ := List.mem_iff_get.mp hp
    exact ⟨a,ha ▸ by omega⟩
  let assign (k : ↥ends) := (existsRow k.val).choose
  have bound (k : ↥ends) := (existsRow k.val).choose_spec
  have inj : Function.Injective assign := by
    intro a b h
    have ha := bound a
    have hb := bound b
    change (runs.get (assign a)).oldStart ≤ a.val.val ∧ a.val.val < (runs.get (assign a)).oldStart+(runs.get (assign a)).width at ha
    change (runs.get (assign b)).oldStart ≤ b.val.val ∧ b.val.val < (runs.get (assign b)).oldStart+(runs.get (assign b)).width at hb
    rw [h] at ha
    let row := runs.get (assign b)
    have mem : row ∈ runs := List.get_mem ..
    have same {i j : Fin old} (ij : i ≤ j) (ilo : row.oldStart ≤ i.val) (jhi : j.val < row.oldStart+row.width) :
        runStart read j = runStart read i := by
      apply Fin.ext
      apply start_eq_of_constant _ _ _ ij
      intro k hl hr
      let t : Fin old := ⟨k,hr.trans_lt j.isLt⟩
      exact (cover_label cover row mem t (by dsimp [t]; omega) (by dsimp [t]; omega)).trans
        (cover_label cover row mem i ilo (by omega)).symm
    have equal : runStart read a.val = runStart read b.val := by
      rcases le_total a.val b.val with h₁ | h₂
      · exact (same h₁ ha.1 hb.2).symm
      · exact same h₂ hb.1 ha.2
    have aMax := (Finset.mem_filter.mp a.property).2
    have bMax := (Finset.mem_filter.mp b.property).2
    exact Subtype.ext (le_antisymm (bMax a.val equal) (aMax b.val equal.symm))
  change (ends.sort.map (interval read)).length ≤ runs.length
  rw [List.length_map,Finset.length_sort,← Fintype.card_coe]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective assign inj

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryDescriptorInverse

/-! # Exact readback of the inverse descriptor permutation from the joint output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open ParseBatchSort Packing.Word VPVNP.VerifierNetwork
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0248 (joint_second descRows pre)

variable {σ E : Type*} [Fintype σ] [Fintype E] {p d k w : ℕ}

/-- The actual inverse descriptor array is the inverse of the second
permutation in the joint geometry output. Its ordinal bound holds
independently of the descriptor payload values. -/
theorem descriptorInverse_of_output (source : Frame σ (Columns p d k w E))
    (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) (x : σ → Bool) (dest : ℕ)
    (mem : ℕ → ℕ) (wide : 2^d ≤ 2^w)
    (output : ∀ i : Fin (Total p d), mem (dest+i.val) =
      value (fun j => (joint source expr).eval x (.inl (i,j)))) :
    ∃ π : Equiv.Perm (Fin (2^d)), ∀ i, mem (descriptorBank dest p+2^d+i.val) = (π.symm i).val := by
  let rows := (descRows (k := k) (w := w) expr).eval ((pre source).eval x)
  obtain ⟨π,_,_,inverse⟩ := sortedFrame_values rows wide
  refine ⟨π,fun i => ?_⟩
  have atWord := output (outputIndex (.inr (.inr i)))
  have bits := funext (joint_second source expr x (.inr i))
  simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,finSumFinEquiv_apply_right,Fin.val_natAdd] using
    (atWord.trans ((congrArg value bits).trans (inverse i)))

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomReportWindows

/-! # Relocating the two address windows of a supplemental report record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse

/-- The source work and the use suffix can move by independent offsets. A
physical supplemental row still makes exactly the same comparison as the
birth site's private view, including each bit of the unused zero suffix. -/
theorem reportRows_rebase_iff (birth physical : ℕ → Bool) (boxes : List (List Factor))
    (base orig cap copies cursor realCursor : ℕ) (fs : List Factor) (fit : count fs ≤ cap)
    (workAt : ∀ (i : Fin copies) (k : Fin (bottomStride orig cap)),
      physical (base+i.val*bottomStride orig cap+k.val) = birth (i.val*bottomStride orig cap+k.val))
    (use : ∀ (i : Fin copies) (k : Fin (count fs)),
      birth (cursor+k.val*copies+i.val) = physical (realCursor+k.val*copies+i.val)) :
    (∀ r ∈ reportRows 0 orig cap copies cursor fs, r.Valid boxes birth) ↔
      ∀ r ∈ reportRows base orig cap copies realCursor fs, r.Valid boxes physical := by
  rw [reportRows_valid _ _ _ _ _ _ _ _ fit, reportRows_valid _ _ _ _ _ _ _ _ fit]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  have src := workAt ⟨i,hi⟩ ⟨orig+k,Nat.add_lt_add_left hk orig⟩
  simp only [Nat.zero_add,Nat.add_assoc] at src ⊢
  rw [src]
  by_cases live : k < count fs
  · have read := use ⟨i,hi⟩ ⟨k,live⟩
    simpa only [stageValue,live,ite_true,Nat.add_assoc] using
      (Iff.of_eq (congrArg (birth (i*bottomStride orig cap+(orig+k)) = ·) read))
  · simp [stageValue,live]

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalUnitTraceLocal

/-! # Reindexing the bounded unit traces of one physical processor

At a zero reference tag the startup and unit test are deterministic on actual
memory. The unique accepting trace exists exactly at the prescribed pin and
incident exterior condition. Its native field weight is one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Evaluator RoutingISA.Pins
open scoped Classical

variable {w m g : ℕ} {Q Γ : Type} {K : Type*} [Field K]

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0220 (withoutAccept)

/-- The unique bounded successful trace of a zero-tag execution represents the
truth of its physical test and carries field value one. -/
theorem unitTrace_of_test {L : Layout} (fields : ProcessorFields L) (pub : Arg → Word w)
    (bank : Bank w) (eval : Code) (fallsThrough : eval.withoutAccept = true)
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ K m 8) (fuel : ℕ)
    {ct ticks burst clock : ℕ} (budget : ct ≤ ticks) {ok : Prop} {post : NatState → Prop}
    (test : TestRun pub (TeamSiteEvents.macros lib fuel) (withStartup eval)
      bank (processorMemory fields w) ct ok post)
    (zero : ∀ {es t mt}, Runs pub (TeamSiteEvents.macros lib fuel) (withStartup eval)
      bank (processorMemory fields w) es t mt → Runs pub (TeamSiteEvents.macros lib fuel)
      (withStartup unit) bank (processorMemory fields w) es t mt) :
    let M := processorMachine (withStartup eval) pub (TeamSiteEvents.macros lib fuel) bank fields
    Nonempty (NativePath M ticks burst clock ≃ PLift ok) ∧
      ∀ p : NativePath M ticks burst clock,
        FieldProcessor.pathProduct (withStartup eval).program pub lib ret fuel ⟨0,bank⟩ p.val = 1 := by
  intro M
  have runs (p : NativePath M ticks burst clock) : ∃ t mt, Runs pub (TeamSiteEvents.macros lib fuel)
      (withStartup eval) bank (processorMemory fields w) p.val t mt :=
    ((Code.execute_iff_runs (withoutAccept fallsThrough)).mp p.property.1).1
  have yes (p : NativePath M ticks burst clock) : ok := by
    obtain ⟨_,_,run⟩ := runs p
    exact (test.sound run).1
  refine ⟨⟨Equiv.ofBijective (fun p => (⟨yes p⟩ : PLift ok)) ⟨?_,?_⟩⟩,?_⟩
  · intro p q _
    obtain ⟨_,_,rp⟩ := runs p
    obtain ⟨_,_,rq⟩ := runs q
    exact Subtype.ext ((zero rp).unique_of_deterministic (by decide) (zero rq)).1
  · intro h
    obtain ⟨es,t,mt,run,_,_⟩ := test.complete h.down
    have lim := (startup_unit_effects eval test zero ⟨(es,t,mt),run⟩).1
    exact ⟨⟨es, run.execute, lim.cost.trans budget, fun e he => (lim.length e he).trans (Nat.zero_le _),
      fun e he => (lim.choices e he).trans (Nat.zero_le _)⟩,Subsingleton.elim ..⟩
  · intro p
    obtain ⟨_,_,run⟩ := runs p
    exact startup_unit_pathProduct eval lib ret fuel run (zero run)

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end
