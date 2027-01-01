module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0173
public import OAI.Computability.QuantumFactoring.BitStackListWords
public import OAI.Computability.QuantumFactoring.BitStackListFlatten
public import OAI.Computability.BorderVNP.PlaneProof.S0171
public import OAI.Computability.BorderVNP.PlaneProof.S0102
public import OAI.Computability.BorderVNP.PlaneProof.S0022
public import OAI.Computability.BorderVNP.PlaneProof.S0172
public import OAI.Computability.BorderVNP.PlaneProof.S0117
public import OAI.Computability.BorderVNP.PlaneProof.S0084
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0101

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellCQFListFlattenCost

/-! # Clocks of the physical word and list concatenation procedures

The measured clocks of the installed bit-stack programs depend on the actual encoded
input size. Their fixed clock coefficients are evaluated at one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

/-- The installed word join has a quadratic clock in its list-coded input. -/
theorem listJoinWords_degree : listJoinWords.bound.natDegree ≤ 2 := by cqf_degree

/-- The physical transitions to flatten the supplied list of bit strings. -/
theorem cost_listJoinWords (xs : List (List Bool)) :
    listJoinWords.cost xs ≤ listJoinWords.bound.eval 1 * ((listCode id xs).length+1)^2 :=
  listJoinWords.cost_pow xs listJoinWords_degree

/-- The nested list-code concatenator has clock degree at most five, for any element
encoding and its designated default. -/
theorem listFlatten_degree {α : Type} (ea : α → List Bool) (d : α) :
    (listFlatten ea d).bound.natDegree ≤ 5 := by cqf_degree

/-- The actual transitions on a given nested list are bounded in its own encoded length. -/
theorem cost_listFlatten {α : Type} (ea : α → List Bool) (d : α) (xss : List (List α)) :
    (listFlatten ea d).cost xss ≤ (listFlatten ea d).bound.eval 1 * ((listCode (listCode ea) xss).length+1)^5 :=
  (listFlatten ea d).cost_pow xss (listFlatten_degree ea d)

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  listJoinWords_degree
  cost_listJoinWords
  listFlatten_degree
  cost_listFlatten)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicPopulationNamed

/-! # Histogram at the geometric pack's original factor names

A product-cover row circuit numbers factors by `Fin q`, while the shortening
layout uses factors indexed by the cube. Reading the batch through this
enumeration returns the original allocator count at each seed, with the
same gate budget.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped BigOperators Classical

variable {I A B C : Type} {U σ : Type*} {q l r w D : ℕ}

/-- Packing the ordered tuple of tile factors does not identify distinct addresses. -/
def indexBins (enum : Fin q ≃ I) : ((I → Deck l) × B) ≃ ((Fin q → Deck l) × B) where
  toFun a := (a.1 ∘ enum, a.2)
  invFun a := (a.1 ∘ enum.symm, a.2)
  left_inv a := by ext j <;> simp [Function.comp_def]
  right_inv a := by ext j <;> simp [Function.comp_def]

variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)

/-- Injective recoding of an optional bin leaves its bit population unchanged. -/
theorem count_map (bin : N.Edge → Option A) (f : A ↪ C) (a : A) :
    SeedIntervals.count N (fun e => (bin e).map f) (f a) = SeedIntervals.count N bin a := by
  rw [SeedIntervals.count_eq_sum,SeedIntervals.count_eq_sum]
  apply Finset.sum_congr rfl
  intro e _
  cases he : bin e <;> simp [f.injective.eq_iff]

variable [Fintype U] [Fintype σ] [Fintype B] [Fintype I] [DecidableEq I]
    (enum : Fin q ≃ I) (row : U → Frame σ (ProductSlots q l ⊕ B))
    (code : B ↪ Fin (2^r)) (active : U → σ) (width : U → Fin w → σ)

/-- Return the complete moved histogram in the geometric layout's own factor order. -/
noncomputable def namedRows : Frame σ (((I → Deck l) × B) × Fin w) :=
  (movedRows row code active width).select fun aj => (indexBins enum aj.1, aj.2)

/-- The size bound counts the occupied or reserved rows plus all actual legal geometric bins. -/
theorem namedRows_size :
    let n := Fintype.card U + Fintype.card (I → Deck l)*Fintype.card B
    (namedRows enum row code active width).size ≤ 1 + (∑ u, (row u).size) +
      (Fintype.card U*r*(2*Fintype.card B+1) + 2*(n+1)*laneCost (Nat.clog 2 n) (r+keyWidth q l) w) := by
  have card : Fintype.card (Fin q → Deck l) = Fintype.card (I → Deck l) := by
    simp only [Fintype.card_fun, Fintype.card_congr enum]
  simpa only [namedRows,Frame.select_size,card] using movedRows_size row code active width

variable (bin : N.Edge → Option ((I → Deck l) × B)) (slot : N.Edge ↪ U)

/-- Use the one-hot classifier's full output equality at each active old edge.
The result is the literal `count` at the original geometric seed. -/
theorem namedRows_count (x : σ → Bool)
    (enabled : ∀ e, x (active (slot e)) = (bin e).isSome)
    (empty : ∀ u, u ∉ Set.range slot → x (active u) = false)
    (classifies : ∀ e a, bin e = some a → (row (slot e)).eval x =
      Sum.elim (productWires l (a.1 ∘ enum)) (fun b => decide (b = a.2)))
    (widthWord : ∀ e a, bin e = some a → value (x ∘ width (slot e)) = N.width e)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : (I → Deck l) × B) :
    value (fun j => (namedRows enum row code active width).eval x (a,j)) = SeedIntervals.count N bin a := by
  let f := (indexBins (l := l) (B := B) enum).toEmbedding
  let tags (e : N.Edge) := (bin e).map f
  have unmap (e : N.Edge) (b) (h : tags e = some b) : ∃ c, bin e = some c ∧ f c = b := by
    cases hc : bin e <;> simp_all [tags]
  have hcount (c) : SeedIntervals.count N tags (f c) = SeedIntervals.count N bin c := count_map N bin f c
  rw [← hcount]
  simp only [namedRows,Frame.select_eval]
  apply movedRows_count row code active width N tags slot x _ empty _ _ _ _ (f a)
  · intro e
    simpa only [tags,Option.isSome_map] using enabled e
  · intro e b he j
    obtain ⟨c,hc,rfl⟩ := unmap e b he
    rw [classifies e c hc]
    rfl
  · intro e b he c
    obtain ⟨b,hb,rfl⟩ := unmap e b he
    rw [classifies e b hb]
    simp [f,indexBins]
  · intro e b he
    obtain ⟨c,hc,_⟩ := unmap e b he
    exact widthWord e c hc
  · intro b
    obtain ⟨c,rfl⟩ := (indexBins enum).surjective b
    exact (hcount c).trans_lt (fits c)

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeSiteMacro

/-! # Installing the actual finite cell translator in the signed processor library

The same fixed control, alphabet, input tape, transition table and entry determine
both the site's literal macro and the compact word-RAM call. The clock remains a
runtime parameter. On every certified packed row the physical symbol machine halts
on all branches within that clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open VPVNP.BurstRAM CellMacro.Generator CellDispatch TeamPrivateTape

/-- Finite control of the private machine running the fixed compact cell generator. -/
abbrev SiteControl (gen : Fragment IO) := CellMacro.StackTape.Control (Label (frontend gen)) (tapeCount gen)

/-- The literal finite-alphabet, multitape private routine in the format consumed
by the signed universal processor. Its architecture does not depend on input length. -/
noncomputable def siteMacro (gen : Fragment IO) :
    TeamSite.Macro (SiteControl gen) (Option Bool) (tapeCount gen) PrivateCell.symbolWidth where
  alphabet := PrivateCell.alphabet
  digit := some
  inputTape := tapePorts gen (.inl .env)
  table := tapeTable gen
  start := entry gen

/-- In the signed evaluator only routine zero is fetched. All eight physical routine
slots may therefore contain the same fixed finite machine. -/
noncomputable def siteLibrary (gen : Fragment IO) :
    Fin 8 → TeamSite.Macro (SiteControl gen) (Option Bool) (tapeCount gen) PrivateCell.symbolWidth := fun _ => siteMacro gen

/-- The complete true burst input to the physical routine, for all word strings. -/
theorem siteMacro_initial {w : ℕ} (gen : Fragment IO) (words : List (Word w)) :
    (siteMacro gen).initial words = inputTracks gen words := rfl

/-- The native signed cell routine is exactly the literal site's evaluator at the
same fuel, including errors, rejected packets and unused choices. -/
theorem siteMacro_eval {w : ℕ} (gen : Fragment IO) (n : ℕ) (words : List (Word w)) (bits : List Bool) :
    (siteMacro gen).eval (nativeClock n) words bits = execute gen n words bits := rfl

/-- The genuine library read by the signed processor coincides at every instruction
slot with the installed compact macro evaluator. -/
theorem siteLibrary_installed {w : ℕ} (gen : Fragment IO) (n : ℕ) :
    TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n) =
      install gen n (TeamSiteEvents.macros (siteLibrary gen) (nativeClock n)) := by
  funext i
  by_cases h : i = 0
  · subst i
    rw [install,Function.update_self]
    rfl
  · rw [install,Function.update_of_ne h]

/-- Genuine packed private rows satisfy the physical site's all-branch stopping
predicate on the words fetched from that row, using its actual charged clock. -/
theorem siteMacro_bounded_row {w n : ℕ} (gen : Fragment IO) {f : Frame} {m : Memory w}
    {payload : ℕ → List Bool} {ops : ℕ → List CellMacro.Op} (rows : PackedRows f m gen n payload ops)
    {i : ℕ} (hi : i < f.count) (own : (m (f.address i)).val = f.team) :
    (siteMacro gen).bounded (nativeClock n) (TeamRAM.previous m (f.burst m i)) := by
  obtain ⟨t,r,time⟩ := rows.generate i hi own
  have stopped := (packed_value gen n rows.width (payload i) (ops i) r time).1
  rw [rows.words i hi own]
  exact (TeamPrivateValue.track_stops_iff _ _ _ _ _).mp stopped

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankProfileWidths

/-! # Width admissibility of the physical crossing profile templates

Origin and terminal sites encode an alphabet of size `A` using its ceiling
binary logarithm and supply exactly one histogram field for each alphabet
element. Relocating these ports and adding wiring ties preserves that fact.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Moving physical wire ports leaves the selector width and histogram lengths unchanged. -/
@[simp] theorem Record.profileWidthOK_shift (r : Record) (off : ℕ) :
    (r.shift off).ProfileWidthOK ↔ r.ProfileWidthOK := by cases r <;> rfl

end CellSparse

namespace Crossing.Profile.Cell

open CellSparse

variable {A : ℕ}

/-- A terminal uses the actual histogram alphabet as its selector bound. -/
theorem terminalRecord_widthOK (j b : ℕ) (p : Fin A → ℕ) (s orig : Port) (compact : Fin A → Port) :
    (terminalRecord j b p s orig compact).ProfileWidthOK := by
  simp only [terminalRecord,Record.ProfileWidthOK,List.length_ofFn]
  exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

/-- The reference profile and all selector equality records at an origin have admissible widths. -/
theorem originRecords_widthOK {P : Type} [Fintype P] (j : ℕ) (p : Fin A → ℕ) (first : P) (spokes : P → Port) :
    ∀ r ∈ originRecords j p first spokes, r.ProfileWidthOK := by
  simp only [originRecords,List.forall_mem_cons,List.forall_mem_ofFn_iff,Record.ProfileWidthOK,List.length_ofFn]
  exact ⟨Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le,fun _ => trivial⟩

end Crossing.Profile.Cell

namespace Packing.BankCircuit

open CellSparse Crossing.Profile.Cell

/-- Padding rows in an origin's physical header do not introduce a new profile. -/
theorem originList_widthOK {D A : ℕ} (b : ℕ) (w : Header D A → ℕ) (first : Fin D × Bool) :
    ∀ r ∈ originList b w first, r.ProfileWidthOK := by
  rw [originList,List.forall_mem_append]
  refine ⟨originRecords_widthOK _ _ _ _,?_⟩
  simp [allRows,readPadding,Record.ProfileWidthOK]

/-- The physical terminal header adds zero pins to its admissible profile record. -/
theorem terminalList_widthOK {D A : ℕ} (b : ℕ) (w : Header D A → ℕ) :
    ∀ r ∈ terminalList b w, r.ProfileWidthOK := by
  rw [terminalList,List.forall_mem_cons]
  refine ⟨terminalRecord_widthOK ..,?_⟩
  simp [allRows,readPadding,Record.ProfileWidthOK]

end Packing.BankCircuit

namespace Packing.BankPacket

open CellSparse BankCircuit

/-- The origin packet decoded from the native site operand fields meets the compiler width condition. -/
theorem origin_read_widthOK {D A : ℕ} (b : ℕ) (x : SiteInput D A → ℕ) (first : Fin D × Bool) :
    ∀ r ∈ (origin (A := A) b first).map (RecordCode.read x), r.ProfileWidthOK := by
  rw [origin_read,List.forall_mem_append,List.forall_mem_map]
  refine ⟨fun r hr => (r.profileWidthOK_shift _).mpr (originList_widthOK b _ first r hr),?_⟩
  simp [allRows,bind,Record.ProfileWidthOK]

/-- A decoded terminal packet meets the same condition after all address shifts and feeder ties. -/
theorem terminal_read_widthOK {D A : ℕ} (b : ℕ) (x : SiteInput D A → ℕ) :
    ∀ r ∈ (terminal (D := D) (A := A) b).map (RecordCode.read x), r.ProfileWidthOK := by
  rw [terminal_read,List.forall_mem_append,List.forall_mem_map]
  refine ⟨fun r hr => (r.profileWidthOK_shift _).mpr (terminalList_widthOK b _ r hr),?_⟩
  simp [bind,Record.ProfileWidthOK]

end Packing.BankPacket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAFiniteScalarCall

/-! # A native second call on the checked finite-field subtotal suffix

The ordinary writer reads the subtotal bits at the true source address. Its final
cursor names the word with the terminator; the RAM subtracts the output base and
adds one to supply the actual packed count to fixed routine one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FiniteScalarCall

open VPVNP.BurstRAM Packing.Directory.ISA CellDispatch

variable {w src dst : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Recover the true packed length from the last store address and the retained base. -/
def count : Code := .block [.binary .sub 15 7 5, .constant 1 1, .binary .add 15 15 1]

/-- Both the packer and the arithmetic precede the field-returning private call. -/
def prepare : Code := .seq CompactWrite.writer count

/-- Execute the finite-field scalar routine on the true contiguous packed subtotal suffix. -/
def code : Code := .seq prepare (.call 1 5 15)

/-- Exact native event of the deterministic scalar routine, in chronological word order. -/
def event (dst : ℕ) (words : List (Word w)) : TeamRAM.Event w := ⟨.burst dst words.length,words,[],.plus⟩

/-- The native outer writer and cursor arithmetic supply the true output operands. -/
theorem prepare_run (s : Bank w) (m : Memory w) (bits : List Bool) (hw : 0 < w)
    (width : readings s 2 = w) (base : readings s 3 = src) (len : readings s 4 = bits.length)
    (dest : readings s 5 = dst) (source : CompactWrite.Source m src bits)
    (separate : CompactWrite.Disjoint src bits.length dst (CompactFrame.pack w bits).length)
    (srcFit : src+bits.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w bits).length ≤ 2^w)
    (countFit : (CompactFrame.pack w bits).length < 2^w) :
    let words := CompactFrame.pack w bits
    let mem := putWords m dst words
    ∃ es t, Runs pub macros prepare s m es t mem ∧
      traceCost es ≤ CompactWrite.setup.slots+(CompactWrite.step.slots+1)*bits.length+2+count.slots ∧
      (t 5).val=dst ∧ (t 15).val=words.length := by
  intro words mem
  obtain ⟨fs,u,mu,pack,cost,memEq,cur⟩ := CompactWrite.writer_run_cursor (pub:=pub) (macros:=macros)
    s m bits hw width base len dest source separate srcFit dstFit
  have hm : mu = mem := funext fun a => Fin.ext (congrFun memEq a)
  subst mu
  have dest' : readings u 5 = dst := (congrArg Fin.val (pack.keepsReg (by decide : CompactWrite.writer.keeps 5 = true))).trans dest
  have clen : words.length = (2*bits.length)/w+1 := by
    rw [show words = CompactFrame.pack w bits from rfl,CompactFrame.length_pack,←CompactFrame.wordCount,
      CompactFrame.wordCount_terminator hw]
  have bound : (2*bits.length)/w+1 < 2^w := clen ▸ countFit
  change readings u 7 = dst + (2*bits.length)/w at cur
  have safe : count.safeReadOnly w (readings pub) (readings mem) (readings u) := by
    simp (config := {decide := true}) [count,Code.block,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,cur,dest']
    omega
  obtain ⟨ys,t,next,hc,hr⟩ := count.runReadOnly pub macros mem u safe
  refine ⟨_,t,pack.seq next,?_,?_,?_⟩
  · rw [show traceCost (fs++ys) = traceCost fs + traceCost ys from VPVNP.RAMBuckets.cost_append ..]
    omega
  · exact (congrArg Fin.val (next.keepsReg (by decide : count.keeps 5=true))).trans dest'
  · change readings t 15 = words.length
    rw [hr,clen]
    simp (config := {decide := true}) [count,Code.block,Code.evalNat,addressOp,cur,dest']

/-- The complete native scalar call has exactly one successful trace, independently of
the value of the field element. Its final event reads precisely the newly packed words. -/
theorem run (s : Bank w) (m : Memory w) (bits : List Bool) (hw : 0 < w)
    (width : readings s 2 = w) (base : readings s 3 = src) (len : readings s 4 = bits.length)
    (dest : readings s 5 = dst) (source : CompactWrite.Source m src bits)
    (separate : CompactWrite.Disjoint src bits.length dst (CompactFrame.pack w bits).length)
    (srcFit : src+bits.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w bits).length ≤ 2^w)
    (countFit : (CompactFrame.pack w bits).length < 2^w)
    (scalar : ∀ bs, macros 1 (CompactFrame.pack w bits) bs = if bs.isEmpty then some .plus else none) :
    let words := CompactFrame.pack w bits
    let mem := putWords m dst words
    ∃ pre t, Runs pub macros prepare s m pre t mem ∧ Runs pub macros code s m (pre++[event dst words]) t mem ∧
      traceCost (pre++[event dst words]) ≤ CompactWrite.setup.slots+(CompactWrite.step.slots+1)*bits.length+
        2+count.slots+1+words.length ∧
      ∀ es u mu, Runs pub macros code s m es u mu → es=pre++[event dst words] ∧ u=t ∧ mu=mem := by
  intro words mem
  obtain ⟨pre,t,prep,cost,pointer,size⟩ := prepare_run (pub:=pub) (macros:=macros)
    s m bits hw width base len dest source separate srcFit dstFit countFit
  change (t 15).val = words.length at size
  change Runs pub macros prepare s m pre t mem at prep
  have read : TeamRAM.previous mem (.burst dst words.length) = words := CompactWrite.previous_putWords ..
  have called : Runs pub macros (.call 1 5 15) t mem [event dst words] t mem := by
    rw [private_iff]
    dsimp only
    rw [pointer,size,read]
    exact ⟨dstFit,rfl,rfl,([], .plus),by simpa only [List.isEmpty_nil,ite_true] using scalar [],rfl⟩
  refine ⟨pre,t,prep,prep.seq called,?_,?_⟩
  · rw [show traceCost (pre++[event dst words]) = traceCost pre + traceCost [event dst words] from VPVNP.RAMBuckets.cost_append ..]
    change traceCost pre + (1 + words.length + 0) ≤ _
    omega
  · intro es u mu r
    obtain ⟨v,mv,gs,fs,rfl,first,last⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := prep.unique_of_deterministic (by decide) first
    obtain ⟨_,rfl,rfl,o,path,rfl⟩ := private_iff.mp last
    rw [pointer,size,read,scalar] at path
    obtain ⟨choices,sign⟩ : o.1=[] ∧ o.2=.plus := by
      cases h : o.1 <;> simp_all
    rw [pointer,size,read,choices,sign]
    exact ⟨rfl,rfl,rfl⟩

end RoutingISA.FiniteScalarCall

end BorderVNP
end Computability
end OAI

end
