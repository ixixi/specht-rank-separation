module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0120
public import OAI.Computability.BorderVNP.PlaneProof.S0083
public import OAI.Computability.BorderVNP.PlaneProof.S0117
public import OAI.Computability.BorderVNP.PlaneProof.S0094
public import OAI.Computability.BorderVNP.PlaneProof.S0056
public import OAI.Computability.BorderVNP.PlaneProof.S0018
public import OAI.Computability.BorderVNP.PlaneProof.S0100
public import OAI.Computability.BorderVNP.PlaneProof.S0112
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import Mathlib.Tactic.IntervalCases

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedAddresses

/-! # Stable order of the incidence words staged at a retained site

Regard each site as a virtual cell with zero staging. Its one shared word
for every loop comes first. All nonloop endpoints and attached ports follow
in the existing public endpoint order. The word starts are therefore
exactly the canonical outputs of the cell address pass.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellAddresses
open scoped Classical

variable {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (v : N.Site)

/-- The total length of the virtual site's canonical incoming array. -/
noncomputable def incoming := guessedSize N id v + suppliedSize N id v

/-- An exterior port word attached to the specified fine site. -/
abbrev Attached := {u : P // N.attach u = v}

/-- Start of a cable in the virtual site's incoming array, counting each self-loop once. -/
noncomputable def wireStart (z : Incident N v) : ℕ := wireBase N id v edgeID portID (fun _ => 0) ⟨v,rfl⟩ z

/-- Start of an attached exterior port in the same virtual array. -/
noncomputable def portStart (u : Attached N v) : ℕ := portBase N id v edgeID portID (fun _ => 0) ⟨v,rfl⟩ u

/-- Each physical input lane of a fine site's own tensor table. -/
abbrev InputLane := (Σ z : Incident N v, Fin (N.width z.val)) ⊕ (Σ u : Attached N v, Fin (bits u.val))

private abbrev GroupLane := (Σ z : N.InsideEdge id v, Fin (N.width z.val)) ⊕
  (Σ u : Supplied N id v, Fin (suppliedWidth N id v u))

private noncomputable def group : InputLane N v ≃ GroupLane N v where
  toFun
    | .inr ⟨u,k⟩ => .inr ⟨.inr u,k⟩
    | .inl ⟨z,k⟩ =>
      if h : N.src z.val = N.dst z.val then
        .inl ⟨⟨z.val,by rcases z.property with h'|h' <;> simp_all⟩,k⟩
      else .inr ⟨.inl ⟨⟨z.val,h⟩,z.property⟩,k⟩
  invFun
    | .inl ⟨z,k⟩ => .inl ⟨⟨z.val,.inl z.property.1⟩,k⟩
    | .inr ⟨.inl u,k⟩ => .inl ⟨⟨u.val.val,u.property⟩,k⟩
    | .inr ⟨.inr u,k⟩ => .inr ⟨u,k⟩
  left_inv := by
    rintro (⟨z,k⟩ | ⟨u,k⟩)
    · dsimp only
      by_cases h : N.src z.val = N.dst z.val <;> simp only [h,dite_true,dite_false]
    · rfl
  right_inv := by
    rintro (⟨z,k⟩ | ⟨u,k⟩)
    · dsimp only
      have h : N.src z.val = N.dst z.val := z.property.1.trans z.property.2.symm
      simp only [h,dite_true]
    · rcases u with u | u
      · dsimp only
        have h : N.src u.val.val ≠ N.dst u.val.val := u.val.property
        simp only [h,dite_false]
      · rfl

/-- Address bijection in the canonical physical order, including zero-width rows. -/
noncomputable def sourceOrder : InputLane N v ≃ Fin (incoming N v) :=
  (group N v).trans ((Equiv.sumCongr
    (CellSlabs.ordinal (guessedRow N id v edgeID) (fun z => N.width z.val))
    (CellSlabs.ordinal (suppliedRow N id v edgeID portID) (suppliedWidth N id v))).trans finSumFinEquiv)

omit [Fintype P] in
private theorem external_zero : externalBase N id v (fun _ => 0) = guessedSize N id v := by
  simp [externalBase,siteSize]

/-- The cable address computed by the virtual-cell view is the stable ordered lane. -/
theorem wireOrdinal (z : Incident N v) (k : Fin (N.width z.val)) :
    (sourceOrder N edgeID portID v (.inl ⟨z,k⟩)).val = wireStart N edgeID portID v z+k.val := by
  by_cases h : N.src z.val = N.dst z.val
  · simp [sourceOrder,group,h,wireStart,wireBase,Equiv.trans_apply]
    rfl
  · simp [sourceOrder,group,h,wireStart,wireBase,Equiv.trans_apply,external_zero,Nat.add_assoc]
    rfl

/-- An attached port's ordinal follows the same external base used by the public lookup. -/
theorem portOrdinal (u : Attached N v) (k : Fin (bits u.val)) :
    (sourceOrder N edgeID portID v (.inr ⟨u,k⟩)).val = portStart N edgeID portID v u+k.val := by
  simp [sourceOrder,group,portStart,portBase,Equiv.trans_apply,external_zero,Nat.add_assoc]
  rfl

/-- End of every cable row, also when no lane is present to witness its fit. -/
theorem wireEnd_le (z : Incident N v) : wireStart N edgeID portID v z+N.width z.val ≤ incoming N v := by
  unfold wireStart wireBase
  split
  · exact (CellSlabs.end_le_capacity _ _ _).trans (Nat.le_add_right _ _)
  · rw [external_zero,Nat.add_assoc]
    exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _

/-- End of every attached port row, including zero-width ports. -/
theorem portEnd_le (u : Attached N v) : portStart N edgeID portID v u+bits u.val ≤ incoming N v := by
  rw [portStart,portBase,external_zero,Nat.add_assoc]
  exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyRAMCode

/-!
# The tally stage of the common team evaluator

The frame at public argument zero supplies the ten words in slots 32–41. The
routine first accumulates its verified local record stream, then decodes the
common bit broadcast, verifies the team's row, and writes all global totals.
The same finite table runs at every width and on every team.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- Slots 32–35 give the local tally base, dimension, record base and record count. -/
def scatterSetup : Code := .block [
  readFrame 48 60 61 32, readFrame 49 60 61 33, readFrame 50 60 61 34,
  readFrame 52 60 61 35, .binary .add 51 52 52, .binary .add 51 50 51,
  .constant 63 1]

/-- Slots 36–38,40 give the input bit address, decoded base, team count, and bit width. -/
def packSetup : Code := .block [
  readFrame 50 60 61 36, readFrame 53 60 61 37, readFrame 51 60 61 38,
  readFrame 54 60 61 33, .binary .mul 51 51 54, readFrame 52 60 61 40, .constant 63 1]

/-- Compute the beginning of the current team's row using its public number in slot 39. -/
def verifySetup : Code := .block [
  readFrame 48 60 61 32, readFrame 49 60 61 33, readFrame 50 60 61 37,
  readFrame 54 60 61 39, .binary .mul 54 54 49, .binary .add 50 50 54,
  .binary .add 49 48 49, .constant 63 1]

/-- Start the column scan at coordinate zero. The final output bank is in slot 41. -/
def aggregateSetup : Code := .block [
  readFrame 49 60 61 33, readFrame 50 60 61 38, readFrame 58 60 61 41,
  readFrame 59 60 61 37, .constant 56 0, .constant 63 1]

/-- The complete fixed native subprogram for the two subtotal vectors. -/
def stage : Code := .block [
  scatterSetup, DiagonalTallyScatter.scatter, packSetup, DiagonalTallyBits.pack,
  verifySetup, verifyRow, aggregateSetup, aggregate]

/-- All tally instructions are deterministic. -/
theorem stage_deterministic : stage.deterministic = true := by decide

/-- Each successful path returns to its caller, where the Fourier reader can use the
computed coordinates. No internal instruction accepts early. -/
theorem stage_withoutAccept : stage.withoutAccept = true := by decide

/-- Distinct RAM histories never multiply the contribution of a valid subtotal row. -/
theorem stage_unique {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s t u : Bank w} {m mt mu : Memory w} {es fs}
    (a : Runs pub macros stage s m es t mt) (b : Runs pub macros stage s m fs u mu) :
    es = fs ∧ t = u ∧ mt = mu := a.unique_of_deterministic stage_deterministic b

/-- A run of the assembled table has exactly its recorded choice tape and trace. -/
theorem stage_execute_iff {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s t : Bank w} {m mt : Memory w} {es} (h : Runs pub macros stage s m es t mt)
    (bits : List (List Bool)) (fs : List (TeamRAM.Event w)) :
    TeamRAM.execute (stage.program.fetch pub macros) ⟨0,s⟩ m bits = some fs ↔
      fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  rw [Code.execute_iff_runs (c := stage) stage_withoutAccept]
  constructor
  · rintro ⟨⟨z,mz,run⟩,rfl⟩
    obtain ⟨rfl,_,_⟩ := stage_unique h run
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨t,mt,h⟩,rfl⟩

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyRAMValues

/-! # Natural exponents in the global tally array

On bounded inputs the native column scans compute the natural exponents of the
assigned monomial. The first coordinates store parameter exponents, followed by
the multiplicities of the fixed list of gadget entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Inside the written slice, each coordinate has precisely its designated total. -/
theorem writeTotals_at {w : ℕ} (f : TotalsFrame) (a : ℕ → Word w) (m : Memory w)
    (j len c : ℕ) (hl : j ≤ c) (hu : c < j+len) :
    writeTotals f a m j len (f.totals+c) = a c := by
  have outside (m : Memory w) (i l d : ℕ) (hd : d < i ∨ i+l ≤ d) :
      writeTotals f a m i l (f.totals+d) = m (f.totals+d) := by
    induction l generalizing i m with
    | zero => rfl
    | succ l ih =>
      rw [writeTotals, ih _ _ (by omega)]
      exact Function.update_of_ne (by omega) ..
  induction len generalizing j m with
  | zero => omega
  | succ l ih =>
    rw [writeTotals]
    rcases Nat.eq_or_lt_of_le hl with rfl | hlt
    · rw [outside _ _ _ _ (.inl (by omega)), Function.update_self]
    · exact ih _ _ (by omega) (by omega)

/-- Casting the natural subtotal sum into a machine word agrees with word addition. -/
theorem word_sum {w R : ℕ} (f : Fin R → ℕ) :
    (∑ i, word w (f i)) = word w (∑ i, f i) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Fin.sum_univ_succ (fun i => word w (f i)), Fin.sum_univ_succ f, ih, word_add]

/-- The emitted word can be read as the natural sum when that sum fits the selected width. -/
theorem totals_nat {w : ℕ} (f : TotalsFrame) (a : ℕ → ℕ → ℕ) (m : Memory w)
    (c : ℕ) (hc : c < f.dim) (hfit : (∑ i : Fin f.teams, a i.val c) < 2^w) :
    (writeTotals f (fun j => ∑ i : Fin f.teams, word w (a i.val j)) m 0 f.dim (f.totals+c)).val =
      ∑ i : Fin f.teams, a i.val c := by
  rw [writeTotals_at _ _ _ _ _ _ (by omega) (by omega),word_sum,word_val _ _ hfit]

/-- Natural tally row associated to one fully specified team's unary bits and
gadget counts. This is the precise data used by the final residue entry. -/
noncomputable def tallyRow {R h u b : ℕ} (t : Diagonal.Tally (Fin R) (Fin h) (Fin u) b)
    (i : Fin R) (j : Fin (h+u)) : ℕ :=
  Fin.append (fun p => ∑ k : Fin b, if t.powers i p k then 2^k.val else 0) (t.counts i) j

/-- The parameter part of the column sum is the exponent of the actual formal monomial. -/
theorem tallyRow_parameter {R h u b : ℕ} (t : Diagonal.Tally (Fin R) (Fin h) (Fin u) b)
    (p : Fin h) : (∑ i, tallyRow t i (Fin.castAdd u p)) = t.exponents p := by
  classical
  simp [tallyRow, Fin.append_left, Diagonal.Tally.exponents, Diagonal.batchExponent,
    Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- Each chosen gadget entry contributes its multiplicity even if that entry has value zero. -/
theorem tallyRow_gadget {R h u b : ℕ} (t : Diagonal.Tally (Fin R) (Fin h) (Fin u) b)
    (g : Fin u) : (∑ i, tallyRow t i (Fin.natAdd h g)) = ∑ i, t.counts i g := by
  simp only [tallyRow, Fin.append_right]

/-- Verifying every team's own broadcast row forces the entire array. -/
theorem unique_claims {R d : ℕ} (a : Fin R → Fin d → ℕ) :
    ∃! claim : Fin R → Fin d → ℕ, ∀ team coord, claim team coord = a team coord :=
  ⟨a, fun _ _ => rfl, fun _ h => funext fun i => funext fun j => h i j⟩

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenHookCellBank

/-!
# Hook equality records in the concrete compact cell bank

At either end of a hook, one equality record reads the appropriate slice of
that fine site's staging area and the actual physical wire. An internal
wire reads its canonical shared guess; a crossing wire reads the cell's
supplied endpoint word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing Packing CellSparse

/-- Relative start in the old site or the crossing-terminal staging word. -/
def CutDescriptor.stageOffset (d : CutDescriptor) (oldEnd : Bool) : ℕ :=
  if oldEnd then d.localStart else d.ordinal

variable {D edges ports sites : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (L : Network D P bits)
variable {C : Type} (cell : L.Site → C) (c : C) (edgeID : L.Edge ↪ Fin edges) (portID : P ↪ Fin ports)
variable (siteID : L.Site ↪ Fin sites) (aux : L.Site → ℕ)
variable (v : {v : L.Site // cell v = c}) (wire : {e : L.Edge // L.src e = v.val ∨ L.dst e = v.val})

/-- One fine site's staged word and its incident hook are tied inside the same cell's bank. -/
noncomputable def stagedHookRecord (d : CutDescriptor) (oldEnd : Bool) (base : ℕ) : Record :=
  let stage : Port := ⟨CellAddresses.siteBase L cell c siteID aux v + base,0,1⟩
  let canonical : Port := ⟨CellAddresses.wireBase L cell c edgeID portID aux v wire,0,1⟩
  d.hookRow oldEnd 1 stage canonical

/-- Exact sparse-record semantics on the three physical stack blocks, for both fine ends
and both internal and crossing physical hook cables. -/
theorem stagedHookRecord_valid (d : CutDescriptor) (oldEnd : Bool) (base : ℕ)
    (hw : L.width wire.val = d.span) (hroom : base + d.stageOffset oldEnd + d.span ≤ aux v.val)
    (boxes : List (List Factor)) (guessed : Fin (CellAddresses.guessedSize L cell c) → Bool)
    (staged : Fin (CellAddresses.siteSize L cell c aux) → Bool)
    (supplied : Fin (CellAddresses.suppliedSize L cell c) → Bool) :
    (stagedHookRecord L cell c edgeID portID siteID aux v wire d oldEnd base).Valid boxes
      (lookup (CellAddresses.bank L cell c aux guessed staged supplied)) ↔
    ∀ i : Fin d.span, CellAddresses.siteWords L cell c siteID aux staged v
        ⟨base + d.stageOffset oldEnd + i.val,by omega⟩ =
      (CellAddresses.wire L cell c edgeID portID v wire (Fin.cast hw.symm i)).elim guessed supplied := by
  let read := lookup (CellAddresses.bank L cell c aux guessed staged supplied)
  let stage : Port := ⟨CellAddresses.siteBase L cell c siteID aux v + base,0,1⟩
  let canonical : Port := ⟨CellAddresses.wireBase L cell c edgeID portID aux v wire,0,1⟩
  let sp := if oldEnd then d.oldPort stage else d.terminalPort stage
  have hs (i : Fin d.span) : read (sp.atBit 0 i.val) =
      CellAddresses.siteWords L cell c siteID aux staged v ⟨base + d.stageOffset oldEnd + i.val,by omega⟩ := by
    have he : sp.atBit 0 i.val = CellAddresses.siteBase L cell c siteID aux v + (base + d.stageOffset oldEnd + i.val) := by
      cases oldEnd <;> simp [sp,stage,CutDescriptor.oldPort,CutDescriptor.terminalPort,
        CutDescriptor.slice,CutDescriptor.stageOffset,Port.atBit,Nat.add_assoc]
    rw [he]
    exact CellAddresses.site_at L cell c aux siteID guessed staged supplied v ⟨base + d.stageOffset oldEnd + i.val, by omega⟩
  have hd (i : Fin d.span) : read (canonical.atBit 0 i.val) =
      (CellAddresses.wire L cell c edgeID portID v wire (Fin.cast hw.symm i)).elim guessed supplied := by
    have he : canonical.atBit 0 i.val = CellAddresses.wireBase L cell c edgeID portID aux v wire + i.val := by
      simp [canonical,Port.atBit]
    rw [he]
    exact CellAddresses.wire_at L cell c edgeID portID aux guessed staged supplied v wire (Fin.cast hw.symm i)
  change (∀ copy < 1, ∀ i < d.span, read (sp.atBit copy i) = read (canonical.atBit copy i)) ↔ _
  constructor
  · intro h i
    exact (hs i).symm.trans ((h 0 Nat.zero_lt_one i.val i.isLt).trans (hd i))
  · intro h copy hc i hi
    obtain rfl : copy = 0 := by omega
    exact (hs ⟨i,hi⟩).trans ((h ⟨i,hi⟩).trans (hd ⟨i,hi⟩).symm)

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISABroadcastCopy

/-!
# Exact memory image after copying the reference prefix

The evaluator copies one bit at a time from an actual physical block, checks
that its word encoding is zero or one, and uses at most a constant number of
word instructions per copied bit. Every other address retains its previous
contents.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The reference block after the first `count` positions have been copied. -/
def BroadcastFrame.copied (f : BroadcastFrame) (m : ℕ → ℕ) (count addr : ℕ) : ℕ :=
  if f.dst ≤ addr ∧ addr-f.dst < count then m (f.addr f.partner (addr-f.dst)) else m addr

private theorem copied_zero (f : BroadcastFrame) (m : ℕ → ℕ) : f.copied m 0 = m := by
  funext a
  simp [BroadcastFrame.copied]

private theorem copied_next (f : BroadcastFrame) (m : ℕ → ℕ) (i : ℕ) :
    Function.update (f.copied m i) (f.dst+i) (m (f.addr f.partner i)) = f.copied m (i+1) := by
  funext a
  by_cases h : a = f.dst+i
  · subst a; simp [BroadcastFrame.copied]
  · rw [Function.update_of_ne h]
    unfold BroadcastFrame.copied
    split_ifs with h₁ h₂ <;> first | rfl | omega

/-- Original physical words and frame fields precede the output copy. -/
theorem BroadcastFrame.copied_before (f : BroadcastFrame) (m : ℕ → ℕ) (count addr : ℕ)
    (h : addr < f.dst) : f.copied m count addr = m addr := by
  simp [copied,not_le.mpr h]

/-- Every copied bit equals the reference physical bit at the same offset. -/
theorem BroadcastFrame.copied_at (f : BroadcastFrame) (m : ℕ → ℕ) {i count : ℕ}
    (hi : i < count) : f.copied m count (f.dst+i) = m (f.addr f.partner i) := by
  simp [copied, hi]

/-- Writing the header copy never changes any of the seven header-control fields. -/
theorem BroadcastFrame.copied_image (f : BroadcastFrame) {w : ℕ} {pub : Arg → ℕ} {m : ℕ → ℕ}
    (fit : f.Fits w (pub 0)) (image : f.At pub m) (count : ℕ) : f.At pub (f.copied m count) := by
  have before (j : ℕ) (hj : j ≤ 25) :
      frameField pub (f.copied m count) j = frameField pub m j :=
    f.copied_before m count (pub 0+j) (by have := fit.frame; omega)
  simp only [At, before 0 (by decide), before 1 (by decide), before 2 (by decide), before 3 (by decide), before 4 (by decide), before 5 (by decide), before 25 (by decide)]
  exact image

/-- A team has a valid zero-or-one word at every reference prefix position. -/
def BroadcastFrame.ReferenceBits (f : BroadcastFrame) (m : ℕ → ℕ) : Prop :=
  ∀ i < f.header, m (f.addr f.partner i) < 2

private def CopyAt (f : BroadcastFrame) (original : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop :=
  f.Stable z.reg ∧ z.reg 10 = i ∧ z.mem = f.copied original i

private theorem copyHeaderBit_run {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (original : ℕ → ℕ) (bits : f.ReferenceBits original)
    (image : f.At (readings pub) original) (fit : f.Fits w (pub 0).val)
    (i : ℕ) (hi : i < f.header) (s : Bank w) (m : Memory w)
    (inv : CopyAt f original i (.ofWords s m)) :
    BoundedRun pub macros copyHeaderBit s m copyHeaderBit.slots (CopyAt f original (i+1)) := by
  obtain ⟨stable, cursor, memEq⟩ := inv
  change f.Stable (readings s) at stable
  change (s 10).val = i at cursor
  change readings m = f.copied original i at memEq
  have fm : f.At (readings pub) (readings m) := memEq ▸ f.copied_image fit image i
  have partner : (s 8).val = f.partner := stable.2.2.2.2.2.2.2.2.1
  obtain ⟨other,good⟩ := f.partner_spec fit.three
  obtain ⟨es,t,read,cost,hr⟩ := readPhysical_run f pub macros s m 8 10 12 (by decide) fm fit
    (partner ▸ good) (partner ▸ other) (cursor ▸ hi.trans_le fit.cap)
  have before : f.addr f.partner i < f.dst :=
    (f.addr_lt_input fit good other (hi.trans_le fit.cap)).trans_le
      (fit.input.trans (by have := fit.frame; omega))
  have h12 : (t 12).val = original (f.addr f.partner i) := by
    have e := congrArg Fin.val (hr 12 (by decide))
    simpa [readings,partner,cursor,← show readings m (f.addr f.partner i) =
      original (f.addr f.partner i) by rw [memEq, f.copied_before original i _ before]] using e
  have low (k : Reg) (hk : k.val < 30) (hne : k ≠ 12) : readings t k = readings s k :=
    congrArg Fin.val (by simpa [hne] using hr k hk)
  have st : f.Stable (readings t) := by
    simp only [BroadcastFrame.Stable, low 0 (by decide) (by decide), low 1 (by decide) (by decide), low 2 (by decide) (by decide), low 3 (by decide) (by decide), low 4 (by decide) (by decide), low 5 (by decide) (by decide), low 6 (by decide) (by decide), low 7 (by decide) (by decide), low 8 (by decide) (by decide), low 9 (by decide) (by decide), low 14 (by decide) (by decide)]
    exact stable
  have t10 : readings t 10 = i := (low 10 (by decide) (by decide)).trans cursor
  have t12 : readings t 12 = original (f.addr f.partner i) := h12
  have ⟨_,one,_,_,_,_,_,_,_,dest,two⟩ := st
  have inRange := bits i hi
  have hsafe : saveHeaderBit.fixedSafe w (readings pub) (.ofWords t m) := by
    simp (config := {decide:=true}) [saveHeaderBit,requireLt,Code.block,Code.fixedSafe,
      Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,NatState.ofWords,
      one,dest,two,t10,t12,inRange]
    have := fit.out; omega
  obtain ⟨fs,u,mu,save,ct,post⟩ := saveHeaderBit.runFixed pub macros t m hsafe
  refine ⟨_,u,mu,read.seq save,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cost ct),?_⟩
  rw [post]
  constructor
  · simpa (config := {decide:=true}) [saveHeaderBit, requireLt, Code.block, Code.fixedEval, Code.evalNat,
      addressOp,NatState.ofWords,BroadcastFrame.Stable,two,t12,inRange] using st
  · constructor
    · simp (config := {decide:=true}) [saveHeaderBit,requireLt,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,NatState.ofWords,two,t12,inRange,t10,one]
    · simpa (config := {decide:=true}) [saveHeaderBit,requireLt,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,NatState.ofWords,two,t12,inRange,t10,dest,memEq] using copied_next f original i

/-- The complete prefix copy has the exact memory image and preserves the
stable control registers at a cost linear in its declared width. -/
theorem copyHeader_run {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (bits : f.ReferenceBits (readings m)) (stable : f.Stable (readings s)) :
    BoundedRun pub macros copyHeader s m (2+f.header*(copyHeaderBit.slots+1))
      (fun z ↦ f.Stable z.reg ∧ z.mem = f.copied (readings m) f.header) := by
  let t := Function.update s 10 (s 0)
  have reset : Runs pub macros (.copy 10 0) s m [tick w] t m := Runs.localStep m rfl rfl
  have start : CopyAt f (readings m) 0 (.ofWords t m) := by
    refine ⟨?_,?_,(copied_zero ..).symm⟩
    · simpa (config := {decide:=true}) [t,NatState.ofWords,readings,BroadcastFrame.Stable,Function.update]
        using stable
    · simpa [t,NatState.ofWords,readings] using stable.1
  obtain ⟨es,u,mu,run,cost,hpost⟩ := run_counted_loop pub macros 10 6 copyHeaderBit
    f.header copyHeaderBit.slots (CopyAt f (readings m))
    (fun _ _ h ↦ ⟨h.2.1,h.1.2.2.2.2.2.2.1⟩)
    (fun i hi s' m' inv ↦ copyHeaderBit_run f pub macros (readings m) bits image fit i hi s' m' inv)
    0 (Nat.zero_le _) t m start
  refine ⟨_,u,mu,reset.seq run,?_,hpost.1,hpost.2.2⟩
  change 1+traceCost es ≤ _
  simp only [Nat.sub_zero] at cost
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISABroadcastCompareBit

/-! # Comparing one incident prefix word with the copied reference

A failed word comparison rejects in the native instruction table. A successful comparison
changes just the scratch registers and position cursor and never writes shared memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem headerStable_of_low {f : BroadcastFrame} {s t : Bank w}
    (hs : f.Stable (readings s)) (low : ∀ i : Reg, i.val ≤ 9 ∨ i = 14 → t i = s i) :
    f.Stable (readings t) := by
  have h (i : Reg) (hi : i.val ≤ 9 ∨ i = 14) : readings t i = readings s i :=
    congrArg Fin.val (low i hi)
  simp only [BroadcastFrame.Stable, h 0 (by decide), h 1 (by decide), h 2 (by decide),
    h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide),
    h 8 (by decide), h 9 (by decide), h 14 (by decide)]
  exact hs

private theorem eq_from_return {x y : Reg} {s m es t mt}
    (r : Runs pub macros (requireEq x y) s m es t mt) : s x = s y := by
  obtain ⟨_,_,h⟩ := r.splitEq
  by_contra hn
  rw [ite_eq_right hn] at h
  cases h with | atom ha _ _ => cases ha

/-- One returning comparison checks the actual physical word against the word at the
copied-header address. Conversely, equal words cause a return within the slot bound. -/
theorem compareHeaderBit_paths {m : Memory w} (f : BroadcastFrame)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    {s : Bank w} (stable : f.Stable (readings s)) (partner : (s 11).val < f.teams)
    (other : (s 11).val ≠ f.team) (more : (s 10).val < f.header) :
    ∃ t, f.Stable (readings t) ∧ t 11 = s 11 ∧ (t 10).val = (s 10).val+1 ∧
      ((m (f.addr (s 11).val (s 10).val) = m (f.dst + (s 10).val)) →
        ∃ es, Runs pub macros compareHeaderBit s m es t m ∧ traceCost es ≤ compareHeaderBit.slots) ∧
      ∀ {es u mu}, Runs pub macros compareHeaderBit s m es u mu → u = t ∧ mu = m ∧
        m (f.addr (s 11).val (s 10).val) = m (f.dst + (s 10).val) := by
  obtain ⟨gs,a,read,cost,low⟩ := readPhysical_run f pub macros s m 11 10 12 (by decide)
    image fit partner other (more.trans_le fit.cap)
  have a12 : a 12 = m (f.addr (s 11).val (s 10).val) := by simpa using low 12 (by decide)
  have keep (i : Reg) (hi : i.val < 30) (hd : i ≠ 12) : a i = s i := by simpa [hd] using low i hi
  let b := Function.update a (13 : Reg) (BinaryOp.add.eval (a 9) (a 10))
  have add : Runs pub macros (.binary .add 13 9 10) a m [tick w] b m := .localStep m rfl rfl
  have dest : (s 9).val = f.dst := stable.2.2.2.2.2.2.2.2.2.1
  have ptr : (b 13).val = f.dst + (s 10).val := by
    simp only [b, Function.update_self, BinaryOp.eval, Fin.val_add, keep 9 (by decide) (by decide),
      keep 10 (by decide) (by decide), dest]
    exact Nat.mod_eq_of_lt (by have := fit.out; omega)
  let c := Function.update b (15 : Reg) (m (b 13).val)
  have load : Runs pub macros (.load 15 13) b m
      [⟨.ordinary (some ((b 13).val, none)),[m (b 13).val],[],.plus⟩] c m :=
    Runs.load pub macros 15 13 b m
  have eqv : c 12 = c 15 ↔ m (f.addr (s 11).val (s 10).val) = m (f.dst + (s 10).val) := by
    rw [show c 12 = a 12 from by simp (config := {decide := true}) [c,b],
      show c 15 = m (b 13).val from Function.update_self .., a12, ptr]
  let t := Function.update c (10 : Reg) (BinaryOp.add.eval (c 10) (c 1))
  have inc : Runs pub macros (.binary .add 10 10 1) c m [tick w] t m := .localStep m rfl rfl
  have lowT (i : Reg) (hi : i.val < 30) (h10 : i ≠ 10) (h12 : i ≠ 12) (h13 : i ≠ 13) (h15 : i ≠ 15) :
      t i = s i := by simp [t,c,b,h10,h13,h15,keep i hi h12]
  have st : f.Stable (readings t) := by
    apply headerStable_of_low stable
    intro i hi
    have bound (x : Reg) (hx : 9 < x.val) (hx' : x ≠ 14) : i ≠ x := by
      rintro rfl
      rcases hi with h | h
      · omega
      · exact hx' h
    have small : i.val < 30 := by rcases hi with h | rfl <;> omega
    exact lowT i small (bound 10 (by decide) (by decide)) (bound 12 (by decide) (by decide))
      (bound 13 (by decide) (by decide)) (bound 15 (by decide) (by decide))
  have one : (s 1).val = 1 := stable.2.1
  have next : (t 10).val = (s 10).val + 1 := by
    simp (config := {decide := true}) only [t,c,b, Function.update_self,
      Function.update_of_ne (by decide : (10:Reg) ≠ 15), Function.update_of_ne (by decide : (10:Reg) ≠ 13),
      Function.update_of_ne (by decide : (1:Reg) ≠ 15), Function.update_of_ne (by decide : (1:Reg) ≠ 13),
      BinaryOp.eval, Fin.val_add, keep 10 (by decide) (by decide), keep 1 (by decide) (by decide), one]
    exact Nat.mod_eq_of_lt (by have := fit.out; omega)
  have forward (ok : m (f.addr (s 11).val (s 10).val) = m (f.dst + (s 10).val)) :
      ∃ es, Runs pub macros compareHeaderBit s m es t m ∧ traceCost es ≤ compareHeaderBit.slots := by
    have nop : Runs pub macros .nop c m [tick w] c m := .localStep m rfl rfl
    have ck : Runs pub macros (requireEq 12 15) c m [tick w,tick w] c m :=
      .ifEq (by simpa only [eqv.mpr ok, ite_true] using nop)
    refine ⟨_,read.seq (add.seq (load.seq (ck.seq inc))),?_⟩
    change traceCost (gs ++ _) ≤ (readPhysical 11 10 12).slots + _
    simp only [traceCost, VPVNP.RAMBuckets.cost_append]
    change traceCost gs + 5 ≤ (readPhysical 11 10 12).slots + 6
    omega
  refine ⟨t,st,lowT 11 (by decide) (by decide) (by decide) (by decide) (by decide),next,forward,?_⟩
  intro es u mu run
  obtain ⟨_,_,_,_,_,r₀,remaining⟩ := Runs.seq_iff.mp run
  obtain ⟨_,rfl,rfl⟩ := read.unique_of_deterministic (by decide) r₀
  obtain ⟨_,_,_,_,_,r₁,remaining⟩ := Runs.seq_iff.mp remaining
  obtain ⟨_,rfl,rfl⟩ := add.unique_of_deterministic rfl r₁
  obtain ⟨_,_,_,_,_,r₂,remaining⟩ := Runs.seq_iff.mp remaining
  obtain ⟨_,rfl,rfl⟩ := load.unique_of_deterministic rfl r₂
  obtain ⟨_,_,_,_,_,guard,_⟩ := Runs.seq_iff.mp remaining
  have ok := eqv.mp (eq_from_return guard)
  obtain ⟨_,normal,_⟩ := forward ok
  obtain ⟨_,hu,hm⟩ := run.unique_of_deterministic (by decide) normal
  exact ⟨hu,hm,ok⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAPaddingCommon

/-! # Memory conditions for incident padding and unit-branch scans -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Registers held across the scan of incident partner blocks. -/
def partnerInv {w : ℕ} (f : BroadcastFrame) (base : ℕ) (s : Bank w) : Prop :=
  f.Stable (readings s) ∧ (s 19).val = base

/-- First padding position, computed from both oriented loads at the actual table base. -/
def BroadcastFrame.paddingFrom (f : BroadcastFrame) (mem : ℕ → ℕ) (base i : ℕ) : ℕ :=
  f.header + mem (pairIndex base f.teams f.team i) + mem (pairIndex base f.teams i f.team)

/-- All physical words in the suffix of the designated partner block are zero. -/
def BroadcastFrame.ZeroFrom (f : BroadcastFrame) (mem : ℕ → ℕ) (start i : ℕ) : Prop :=
  ∀ j, start ≤ j → j < f.capacity → mem (f.addr i j) = 0

/-- Preserving the header and table-base registers preserves the invariant. -/
theorem partnerInv_of_preserves {w : ℕ} {f : BroadcastFrame} {base : ℕ} {s t : Bank w}
    (h : partnerInv f base s) (pres : ∀ i : Reg, i.val ≤ 9 ∨ i = 14 ∨ i = 19 →
      (t i).val = (s i).val) : partnerInv f base t := by
  rcases h with ⟨⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h14⟩,h19⟩
  exact ⟨⟨(pres 0 (by decide)).trans h0, (pres 1 (by decide)).trans h1,
    (pres 2 (by decide)).trans h2,(pres 3 (by decide)).trans h3,
    (pres 4 (by decide)).trans h4,(pres 5 (by decide)).trans h5,
    (pres 6 (by decide)).trans h6,(pres 7 (by decide)).trans h7,
    (pres 8 (by decide)).trans h8,(pres 9 (by decide)).trans h9,
    (pres 14 (by decide)).trans h14⟩,(pres 19 (by decide)).trans h19⟩

/-- Changing the partner register preserves the loaded header and table data. -/
theorem partnerRegs {w : ℕ} (f : BroadcastFrame) (base : ℕ) :
    PartnerRegs f.teams f.team (partnerInv (w := w) f base) where
  values s h := ⟨h.1.2.1,h.1.2.2.1,h.1.2.2.2.1⟩
  counter s h v := partnerInv_of_preserves h fun i hi => by
    have hn : i ≠ 11 := by rintro rfl; rcases hi with hi | hi | hi <;> norm_num at hi
    rw [Function.update_of_ne hn]

/-- A scan uses the same input addresses as the initialized broadcast frame. -/
theorem scanAddr_eq {f : BroadcastFrame} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (image : f.At pub mem) (i j : ℕ) : zeroScanAddr pub mem i j = f.addr i j := by
  rcases image with ⟨h0,h1,_,h3,h4,_,_⟩
  simp only [zeroScanAddr,BroadcastFrame.addr,h0,h1,h3,h4]

/-- The fitted allocation bounds all scratch operands and physical input addresses
throughout one suffix scan, for every incident partner. -/
theorem scanRoom {w : ℕ} {f : BroadcastFrame} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (image : f.At pub mem) (fit : f.Fits w (pub 0)) {i : ℕ}
    (hi : i < f.teams) (hne : i ≠ f.team) (start : ℕ) :
    ZeroScanRoom w pub mem i start f.capacity := by
  have img := image
  rcases img with ⟨h0,h1,_,h3,h4,_,_⟩
  have hpow : pub 0+4 < 2^w := by have := fit.frame; have := fit.out; omega
  have hstride : f.stride ≤ f.processors*f.stride := Nat.le_mul_of_pos_left _ fit.procs
  constructor
  · exact hpow
  · rw [h1]; have := fit.three; omega
  · rw [h4]; exact fit.width
  · rw [h0]; exact hne
  · rw [h3,h1,h4]
    change f.stride < _
    have := fit.input
    omega
  · intro j _ hj
    rw [scanAddr_eq image]
    exact (f.addr_lt_input fit hi hne hj).trans_le (fit.input.trans (by omega))

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduledLength

/-! # Reading the scheduled partner length with unsigned word instructions

The two conditional decrements count the omitted endpoints below the relay.
The quotient counts the residue positions of that relay among the pair's
transmissions. The division branch runs only when its numerator is nonnegative.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A syntactic check that a named register is not written by a read-only fragment. -/
def Code.leaves (j : Reg) : Code → Bool
  | .constant d _ | .publicWord d _ | .copy d _ | .binary _ d _ _ | .load d _ => decide (j ≠ d)
  | .seq a b | .ifLt _ _ a b | .ifEq _ _ a b => a.leaves j && b.leaves j
  | _ => true

/-- Natural evaluation preserves every syntactically untouched register. -/
theorem Code.evalNat_leaves (c : Code) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (j : Reg) (h : c.leaves j = true) : c.evalNat pub mem s j = s j := by
  induction c generalizing s with
  | seq a b ih₁ ih₂ =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    exact (ih₂ _ hb).trans (ih₁ _ ha)
  | ifLt x y a b ih₁ ih₂ | ifEq x y a b ih₁ ih₂ =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    simp only [Code.evalNat]
    split
    · exact ih₁ _ ha
    · exact ih₂ _ hb
  | constant d _ | publicWord d _ | copy d _ | binary _ d _ _ | load d _ =>
    exact Function.update_of_ne (of_decide_eq_true h) ..
  | _ => rfl

/-- The word-level rank obtained by the two conditional decrements. -/
private def rankWord (a b v : ℕ) : ℕ :=
  let z := if a < v then v-1 else v
  if b < v then z-1 else z

private theorem rankWord_eq {a b v : ℕ} (hab : a < b) :
    rankWord a b v = Routing.unskip a (Routing.unskip b v) := by
  simp only [rankWord, Routing.unskip]
  split_ifs <;> omega

private def quotientWord : Code := .block [
  .binary .sub 28 18 1, .binary .sub 28 28 29, .binary .div 28 28 5, .binary .add 28 28 1]

private def rankTail : Code := .block [
  .copy 29 22, .ifLt 26 22 (.binary .sub 29 29 1) .nop,
  .ifLt 27 22 (.binary .sub 29 29 1) .nop, .ifLt 29 18 quotientWord .nop]

private theorem rankTail_spec {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (a b v W period : ℕ) (hab : a < b) (hper : 0 < period) (hW : W < 2^w)
    (h1 : s 1 = 1) (h5 : s 5 = period) (h18 : s 18 = W) (h22 : s 22 = v)
    (h26 : s 26 = a) (h27 : s 27 = b) (h28 : s 28 = 0) :
    rankTail.safeReadOnly w pub mem s ∧
      rankTail.evalNat pub mem s 28 = Routing.strideCount period (rankWord a b v) W := by
  have bound (k : ℕ) (hk : k < W) : (W-1-k)/period+1 < 2^w := by
    have := Nat.div_le_self (W-1-k) period
    omega
  by_cases h₁ : a < v <;> by_cases h₂ : b < v <;> by_cases h₃ : rankWord a b v < W
  all_goals
    simp only [rankWord,h₁,h₂,↓reduceIte] at h₃
    simp (config := {decide := true}) [rankTail, quotientWord, Code.block, Code.evalNat,
      Code.safeReadOnly, addressOp, addressOpFits, Routing.strideCount, rankWord,
      h1,h5,h18,h22,h26,h27,h28,h₁,h₂,h₃,not_le_of_gt,hper, bound] <;> omega

private def sortedLength : Code := .block [
  orderPair 21 23 26 27, pairAddress 19 26 27 3 8, .load 18 19, rankTail]

private theorem sorted_spec {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (R base u v j W : ℕ) (hR : 2 < R) (hu : u ≠ j)
    (haddr : min u j*R+max u j+base < 2^w) (hW : W < 2^w)
    (hread : mem (min u j*R+max u j+base) = W)
    (h1 : s 1 = 1) (h3 : s 3 = R) (h5 : s 5 = R-2) (h8 : s 8 = base)
    (h21 : s 21 = u) (h22 : s 22 = v) (h23 : s 23 = j) (h28 : s 28 = 0) :
    sortedLength.safeReadOnly w pub mem s ∧ sortedLength.evalNat pub mem s 28 =
      Routing.strideCount (R-2) (rankWord (min u j) (max u j) v) W := by
  let a := min u j
  let b := max u j
  let o := (orderPair 21 23 26 27).evalNat pub mem s
  let p := (pairAddress 19 26 27 3 8).evalNat pub mem o
  let t := Function.update p (18 : Reg) (mem (p 19))
  have ho : o = Function.update (Function.update s 26 a) 27 b := by
    rcases lt_or_gt_of_ne hu with hij | hji
    · simp (config := {decide := true}) [o,a,b,orderPair,Code.evalNat,Code.block,h21,h23,hij,
        min_eq_left hij.le,max_eq_right hij.le]
    · simp (config := {decide := true}) [o,a,b,orderPair,Code.evalNat,Code.block,h21,h23,hji.not_gt,
        min_eq_right hji.le,max_eq_left hji.le]
  have hp : p = Function.update o 19 (a*R+b+base) := by
    simp (config := {decide := true}) [p,pairAddress,Code.block,Code.evalNat,addressOp,ho,h3,h8]
  have ht : t = Function.update p 18 W := by
    simp [t,hp,a,b,hread]
  have hab : a < b := by dsimp [a,b]; omega
  have tail := rankTail_spec pub mem t a b v W (R-2) hab (by omega) hW
    (by simp (config := {decide := true}) [ht,hp,ho,h1])
    (by simp (config := {decide := true}) [ht,hp,ho,h5])
    (by simp [ht])
    (by simp (config := {decide := true}) [ht,hp,ho,h22])
    (by simp (config := {decide := true}) [ht,hp,ho])
    (by simp (config := {decide := true}) [ht,hp,ho])
    (by simp (config := {decide := true}) [ht,hp,ho,h28])
  constructor
  · change (orderPair 21 23 26 27).safeReadOnly w pub mem s ∧
      (pairAddress 19 26 27 3 8).safeReadOnly w pub mem o ∧ True ∧ rankTail.safeReadOnly w pub mem t
    refine ⟨?_,?_, trivial,tail.1⟩
    · simp [orderPair,Code.block,Code.safeReadOnly]
    · simp (config := {decide := true}) [pairAddress, Code.block, Code.safeReadOnly, Code.evalNat,
        addressOpFits,addressOp,ho,h3,h8,a,b]
      omega
  · exact tail.2

/-- The scheduled length fragment is safe and reads exactly the partner's scheduled length. -/
theorem scheduledLengthWord_spec {w : ℕ} {l : TableLayout} (row : ℕ → TableRow)
    (pub : Arg → ℕ) (s : NatState) (al : l.Allocated w) (fit : l.RowsFit w row)
    (hr : l.ready s) {u v j : ℕ} (hu : u < l.teams) (hv : v < l.teams) (hj : j < l.teams)
    (h21 : s.reg 21 = u) (h22 : s.reg 22 = v) (h23 : s.reg 23 = j)
    (hw : ∀ i < l.teams^2, s.mem (l.widths+i) = l.pairWidth row l.count i) :
    scheduledLengthWord.safeReadOnly w pub s.mem s.reg ∧
      scheduledLengthWord.evalNat pub s.mem s.reg 28 = l.partnerLength row u v j := by
  let t := Function.update s.reg (28 : Reg) (s.reg 0)
  have h0 : s.reg 0 = 0 := hr 0 (by decide)
  have regs (i : Reg) (hi : i ≠ 28) : t i = s.reg i := Function.update_of_ne hi ..
  have h21' := (regs 21 (by decide)).trans h21
  have h22' := (regs 22 (by decide)).trans h22
  have h23' := (regs 23 (by decide)).trans h23
  have h28' : t 28 = 0 := (Function.update_self ..).trans h0
  have he : l.partnerLength row u v j =
      if u ≠ j ∧ v ≠ u ∧ v ≠ j then
        Routing.strideCount (l.teams-2) (Routing.unskip (min u j) (Routing.unskip (max u j) v))
          (l.pairWidth row l.count (l.pairKey u j)) else 0 := by
    simp only [TableLayout.partnerLength, hu,hv,hj,true_and,↓reduceDIte,Routing.scheduledLength_formula,
      ne_eq, Fin.mk.injEq, Fin.coe_min, Fin.coe_max]
  let guard := Code.ifEq 21 22 .nop (.ifEq 21 23 .nop (.ifEq 22 23 .nop sortedLength))
  change (True ∧ guard.safeReadOnly w pub s.mem t) ∧ guard.evalNat pub s.mem t 28 = _
  rw [he]
  by_cases h₁ : u = v
  · simp [guard,Code.safeReadOnly,Code.evalNat,h21',h22',h₁,h28']
  by_cases h₂ : u = j
  · simp [guard,Code.safeReadOnly,Code.evalNat,h21',h22',h23',h₂,h28']
  by_cases h₃ : v = j
  · simp [guard,Code.safeReadOnly,Code.evalNat,h21',h22',h23',h₂,h₃,h28']
  have hread := hw _ (l.pairKey_lt hu hj)
  have Wfit := (l.pairWidth_le_sum row (i := l.count) le_rfl (l.pairKey u j)).trans_lt fit.widths
  have addr := al.address (l.contains_offset (a := .widths) (l.pairKey_lt hu hj))
  have hs := sorted_spec pub s.mem t l.teams l.widths u v j _ al.teamCount h₂
    (by simpa [TableLayout.base,TableLayout.pairKey,Nat.add_comm l.widths] using addr) Wfit
    (by simpa [TableLayout.pairKey,Nat.add_comm l.widths] using hread)
    ((regs 1 (by decide)).trans (hr 1 (by decide))) ((regs 3 (by decide)).trans (hr 3 (by decide)))
    ((regs 5 (by decide)).trans (hr 5 (by decide))) ((regs 8 (by decide)).trans (hr 8 (by decide)))
    h21' h22' h23' h28'
  rw [ite_eq_left (show u ≠ j ∧ v ≠ u ∧ v ≠ j from ⟨h₂,Ne.symm h₁,h₃⟩)]
  simpa only [guard,Code.safeReadOnly,Code.evalNat,h21',h22',h23',h₁,h₂,h₃,↓reduceIte,
    true_and, rankWord_eq (show min u j < max u j by omega)] using hs

/-- Actual native scheduled-length execution, preserving the physical memory and every
register outside the instruction fragment's scratch destinations. -/
theorem scheduledLengthWord_run {w : ℕ} (l : TableLayout) (row : ℕ → TableRow)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (al : l.Allocated w) (fit : l.RowsFit w row) (hr : l.ready (.ofWords s m))
    {u v j : ℕ} (hu : u < l.teams) (hv : v < l.teams) (hj : j < l.teams)
    (h21 : readings s 21 = u) (h22 : readings s 22 = v) (h23 : readings s 23 = j)
    (hw : ∀ i < l.teams^2, readings m (l.widths+i) = l.pairWidth row l.count i) :
    ∃ es t, Runs pub macros scheduledLengthWord s m es t m ∧ traceCost es ≤ scheduledLengthWord.slots ∧
      l.ready (.ofWords t m) ∧ readings t 28 = l.partnerLength row u v j ∧
      ∀ i : Reg, scheduledLengthWord.leaves i = true → readings t i = readings s i := by
  obtain ⟨safe, eval⟩ := scheduledLengthWord_spec row (readings pub) (.ofWords s m) al fit hr
    hu hv hj h21 h22 h23 hw
  obtain ⟨es,t,r,cost,he⟩ := scheduledLengthWord.runReadOnly (w := w) pub macros m s safe
  refine ⟨es,t,r,cost,?_,(congrFun he 28).trans eval,fun i hi => (congrFun he i).trans
    (scheduledLengthWord.evalNat_leaves _ _ _ i hi)⟩
  intro i hi
  exact (congrFun he i).trans ((scheduledLengthWord.evalNat_protected _ _ _
    (lo := 13) (by decide) i (by omega)).trans (hr i hi))

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAOffsetMemory

/-! # Partial memory images for the nested offset-table scan

Two row-major cursors count the completed triple offsets and pair totals.
Stores never change addresses outside these two arrays. The width table is
therefore readable throughout the nested pass.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- The computed triple and pair prefixes, together with frame preservation. -/
structure OffsetMemory (l : TableLayout) (row : ℕ → TableRow) (old mem : ℕ → ℕ)
    (off used : ℕ) : Prop where
  /-- All earlier partner offsets have been written. -/
  front : ∀ u < l.teams, ∀ v < l.teams, ∀ j < l.teams, (u*l.teams+v)*l.teams+j < off →
    mem (tripleIndex l.offsets l.teams u v j) = l.legPrefix row u v j
  /-- All earlier oriented leg totals have been written. -/
  total : ∀ u < l.teams, ∀ v < l.teams, u*l.teams+v < used →
    mem (pairIndex l.used l.teams u v) = l.legPrefix row u v l.teams
  /-- Every address outside the two output arrays retains its original word. -/
  other : ∀ i, ¬ l.contains .offsets i → ¬ l.contains .used i → mem i = old i

variable {l : TableLayout} {row : ℕ → TableRow} {old mem : ℕ → ℕ} {off used w : ℕ}

theorem OffsetMemory.empty : OffsetMemory l row old old 0 0 := by
  constructor <;> intros <;> omega

private theorem unpack {R u v i j : ℕ} (hv : v < R) (hj : j < R)
    (h : u*R+v=i*R+j) : u=i ∧ v=j := by
  have hR : 0 < R := by omega
  have hq := congrArg (· / R) h
  have hr := congrArg (· % R) h
  change (u*R+v)/R=(i*R+j)/R at hq
  change (u*R+v)%R=(i*R+j)%R at hr
  simp only [Nat.mul_comm u R, Nat.mul_comm i R, Nat.mul_add_div hR, Nat.div_eq_of_lt hv, Nat.div_eq_of_lt hj, Nat.add_zero] at hq
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hj] at hr
  exact ⟨hq,hr⟩

theorem offset_contains {u v j : ℕ} (hu : u < l.teams) (hv : v < l.teams) (hj : j < l.teams) :
    l.contains .offsets (tripleIndex l.offsets l.teams u v j) := by
  simpa only [TableLayout.base, TableLayout.length, tripleIndex, Nat.add_comm l.offsets] using
    l.contains_offset (a := .offsets) (tripleKey_bound hu hv hj)

theorem used_contains {u v : ℕ} (hu : u < l.teams) (hv : v < l.teams) :
    l.contains .used (pairIndex l.used l.teams u v) := by
  simpa only [TableLayout.base, TableLayout.length, pairIndex, Nat.add_comm l.used] using
    l.contains_offset (a := .used) (pairKey_bound hu hv)

/-- The width array is disjoint from both outputs throughout the pass. -/
theorem OffsetMemory.width {i : ℕ} (h : OffsetMemory l row old mem off used)
    (ha : l.Allocated w) (hi : i < l.teams^2) : mem (l.widths+i) = old (l.widths+i) := by
  have hmem : l.contains .widths (l.widths+i) := l.contains_offset hi
  exact h.other _ (ha.separate _ _ _ (by decide) hmem) (ha.separate _ _ _ (by decide) hmem)

/-- Storing the next partner prefix advances exactly the triple cursor. -/
theorem OffsetMemory.store_front {u v j : ℕ} (hu : u < l.teams) (hv : v < l.teams)
    (hj : j < l.teams) (ha : l.Allocated w)
    (h : OffsetMemory l row old mem ((u*l.teams+v)*l.teams+j) used) :
    OffsetMemory l row old
      (Function.update mem (tripleIndex l.offsets l.teams u v j) (l.legPrefix row u v j))
      ((u*l.teams+v)*l.teams+j+1) used := by
  have here := offset_contains hu hv hj
  constructor
  · intro a ha' b hb c hc hlt
    by_cases he : (a*l.teams+b)*l.teams+c = (u*l.teams+v)*l.teams+j
    · obtain ⟨hp,rfl⟩ := unpack hc hj he
      obtain ⟨rfl,rfl⟩ := unpack hb hv hp
      exact Function.update_self ..
    · rw [Function.update_of_ne (by unfold tripleIndex; omega)]
      exact h.front a ha' b hb c hc (by omega)
  · intro a ha' b hb hp
    have hn := ha.separate _ _ _ (show TableArray.offsets ≠ .used by decide) here
    have hne : pairIndex l.used l.teams a b ≠ tripleIndex l.offsets l.teams u v j :=
      fun he => hn (he ▸ used_contains ha' hb)
    rw [Function.update_of_ne hne]
    exact h.total a ha' b hb hp
  · intro i h₁ h₂
    have hne : i ≠ tripleIndex l.offsets l.teams u v j := fun he => h₁ (he.symm ▸ here)
    rw [Function.update_of_ne hne]
    exact h.other i h₁ h₂

/-- Storing the terminal oriented leg total advances exactly the pair cursor. -/
theorem OffsetMemory.store_total {u v : ℕ} (hu : u < l.teams) (hv : v < l.teams)
    (ha : l.Allocated w) (h : OffsetMemory l row old mem off (u*l.teams+v)) :
    OffsetMemory l row old
      (Function.update mem (pairIndex l.used l.teams u v) (l.legPrefix row u v l.teams))
      off (u*l.teams+v+1) := by
  have here := used_contains hu hv
  constructor
  · intro a ha' b hb c hc hp
    have hn := ha.separate _ _ _ (show TableArray.used ≠ .offsets by decide) here
    have hne : tripleIndex l.offsets l.teams a b c ≠ pairIndex l.used l.teams u v :=
      fun he => hn (he ▸ offset_contains ha' hb hc)
    rw [Function.update_of_ne hne]
    exact h.front a ha' b hb c hc hp
  · intro a ha' b hb hlt
    by_cases he : a*l.teams+b=u*l.teams+v
    · obtain ⟨rfl,rfl⟩ := unpack hb hv he
      exact Function.update_self ..
    · rw [Function.update_of_ne (by unfold pairIndex; omega)]
      exact h.total a ha' b hb (by omega)
  · intro i h₁ h₂
    have hne : i ≠ pairIndex l.used l.teams u v := fun he => h₂ (he.symm ▸ here)
    rw [Function.update_of_ne hne]
    exact h.other i h₁ h₂

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATableSetup

/-! # Loading and validating the fixed scheduling frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Fixed-state evaluation of a public field read through scratch registers 62 and 63. -/
theorem readFrame_fixedEval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (s : NatState) :
    (readFrame d 62 63 f).fixedEval pub s = ⟨Function.update
      (Function.update (Function.update s.reg 63 f.val) 62 (pub 0+f.val)) d
        (s.mem (pub 0+f.val)), s.mem⟩ := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.fixedEval, Code.evalNat, addressOp,
    Function.update_comm (show (62 : Reg) ≠ 63 by decide)]

/-- A public field read fits whenever its frame address fits. -/
theorem readFrame_fixedSafe (d : Reg) (f : Word 8) (pub : Arg → ℕ) (s : NatState)
    (w : ℕ) (hf : pub 0+f.val < 2^w) :
    (readFrame d 62 63 f).fixedSafe w pub s := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.fixedSafe, Code.fixedEval,
    Code.safeReadOnly, Code.evalNat, addressOpFits, hf]
  omega

set_option maxHeartbeats 1000000 in
/-- The setup fragment reads all configuration registers from the actual allocated frame,
rejecting small team counts. Under the layout assumptions it returns with memory intact. -/
theorem run_tableSetup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : TableLayout) (al : l.Allocated w) (hf : (pub 0).val = l.frame)
    (hmem : l.frameFields (readings m)) :
    BoundedRun pub macros tableSetup s m tableSetup.slots
      (fun z => l.ready z ∧ z.mem = readings m) := by
  obtain ⟨ht,hr,hc,hw,ho,hu,hd⟩ := hmem
  have hR := al.teamCount
  have hs : l.teams*l.teams < 2^w := by simpa only [pow_two] using al.square
  have ha : l.frame+21 ≤ 2^w := al.fits .frame
  have wn : w ≠ 0 := by rintro rfl; simp at ha
  have hf' : readings pub 0 = l.frame := hf
  have fs (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 20) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ _ _ (by rw [hf']; omega)
  apply (Code.runFixed tableSetup pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    constructor
    · intro j hj
      rcases j with ⟨j,hj'⟩
      change j ≤ 12 at hj
      interval_cases j <;>
        simp (config := { decide := true }) [tableSetup, Code.block, readFrame_fixedEval, requireLt,
          Code.fixedEval, Code.evalNat, addressOp, NatState.ofWords, hf', ht,hr,hc,hw,ho,hu,hd,
          hR, TableLayout.regValue]
    · simp (config := { decide := true }) [tableSetup, Code.block, readFrame_fixedEval, requireLt,
        Code.fixedEval, Code.evalNat, NatState.ofWords, hf', ht, hR]
  · simp (config := { decide := true }) [tableSetup, Code.block, requireLt, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, readFrame_fixedEval, NatState.ofWords,
      hf', ht,hR,hs, fs _ _ _ (by decide : (1 : Word 8).val ≤ 20),
      fs _ _ _ (by decide : (12 : Word 8).val ≤ 20), fs _ _ _ (by decide : (13 : Word 8).val ≤ 20),
      fs _ _ _ (by decide : (16 : Word 8).val ≤ 20), fs _ _ _ (by decide : (17 : Word 8).val ≤ 20),
      fs _ _ _ (by decide : (18 : Word 8).val ≤ 20), fs _ _ _ (by decide : (20 : Word 8).val ≤ 20)]
    omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end
