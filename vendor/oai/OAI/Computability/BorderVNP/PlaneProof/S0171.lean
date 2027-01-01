module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0163
public import OAI.Computability.BorderVNP.PlaneProof.S0075
public import OAI.Computability.BorderVNP.PlaneProof.S0147
public import OAI.Computability.BorderVNP.PlaneProof.S0133
public import OAI.Computability.BorderVNP.PlaneProof.S0154
public import OAI.Computability.BorderVNP.PlaneProof.S0152

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISACompactDirectory

/-!
# Compact private computations in the signed directory contraction

The finite family of traces below is exactly the family accepted by the emitted
instruction table. On canonically packed cell descriptors the total signed multiplicity
of these traces equals the product of the local cell values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro.Generator VPVNP.BurstRAM TeamPrivateTape CellDispatch

/-- Distinct clocked native outcomes of the full decoder, generator and interpreter. -/
noncomputable def choices {w : ℕ} (gen : Fragment IO) (n : ℕ) (words : List (Word w)) :
    Finset Outcome :=
  TeamPrivateCall.outcomes (trackTable PrivateCell.alphabet (tapeTable gen)) (nativeClock n)
    (entry gen) (inputTracks gen words)

/-- Membership is exact replay of the chosen private path by the installed macro. -/
theorem mem_choices {w : ℕ} (gen : Fragment IO) (n : ℕ) (routines : TeamOpcode.Macros w 8)
    (words : List (Word w)) (o : Outcome) :
    o ∈ choices gen n words ↔ install gen n routines 0 words o.1 = some o.2 := by
  rw [install, Function.update_self]
  exact TeamPrivateCall.mem_outcomes_iff ..

/-- The local signed multiplicity uses only the compact burst and equals its generated
private instruction value. No expanded instruction stream is supplied in the burst. -/
theorem sum_choices_packed {w : ℕ} (gen : Fragment IO) (n : ℕ) (hw : 0 < w)
    (payload : List Bool) (ops : List CellMacro.Op) {cost : ℕ}
    (compiled : gen.Runs cost (io payload [] []) (io [] [] (CellMacro.stream ops).reverse))
    (time : 2*(3*((CompactFrame.pack w payload).length*w)+cost+
      (2*(CellMacro.stream ops).length+1)+CellMacro.budget ops) ≤ n^25) :
    ∑ o ∈ choices gen n (CompactFrame.pack w payload), o.2.value = CellMacro.value ops ⟨true,false⟩ [] :=
  (TeamPrivateCall.sum_outcomes ..).trans (packed_value gen n hw payload ops compiled time).2

/-- Actual private argument layout, signed generator computation and legal machine budgets
for all cells belonging to this team. -/
structure PackedRows {w : ℕ} (f : Frame) (m : Memory w) (gen : Fragment IO) (n : ℕ)
    (payload : ℕ → List Bool) (ops : ℕ → List CellMacro.Op) : Prop where
  /-- The word width is positive. -/
  width : 0 < w
  /-- The burst of each owned row is contained in the RAM address space. -/
  span : ∀ i < f.count, (m (f.address i)).val = f.team →
    (m (f.address i+1)).val + (m (f.address i+2)).val ≤ 2^w
  /-- Each owned cell obeys the square-root cap on argument words. -/
  cap : ∀ i < f.count, (m (f.address i)).val = f.team →
    (m (f.address i+2)).val ≤ TeamScales.width n (1/2)
  /-- The live words fetched by the opcode are the canonical compact encoding. -/
  words : ∀ i < f.count, (m (f.address i)).val = f.team →
    TeamRAM.previous m (f.burst m i) = CompactFrame.pack w (payload i)
  /-- The fixed generator returns the complete instruction stream privately within its allowance. -/
  generate : ∀ i < f.count, (m (f.address i)).val = f.team → ∃ t,
    gen.Runs t (io (payload i) [] []) (io [] [] (CellMacro.stream (ops i)).reverse) ∧
    2*(3*((CompactFrame.pack w (payload i)).length*w)+t+
      (2*(CellMacro.stream (ops i)).length+1)+CellMacro.budget (ops i)) ≤ n^25

/-- The declared finite histories consist exactly of the accepting physical executions
using this compact multitape routine at directory entry zero. -/
theorem mem_native_histories {w : ℕ} (gen : Fragment IO) (n : ℕ) (routines : TeamOpcode.Macros w 8)
    {pub : Arg → Word w} {m : Memory w} {s : Bank w} (frameFit : (pub 0).val+15 < 2^w)
    (room : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (es : List (TeamRAM.Event w)) :
    es ∈ (Frame.ofMemory pub m).histories pub m (choices gen n) ↔
      TeamRAM.execute (callOwnedCells.program.fetch pub (install gen n routines)) ⟨0,s⟩ m
        (es.map TeamRAM.Event.choices) = some es :=
  Frame.mem_histories (mem_choices gen n routines) frameFit room es

/-- Signed sum over all physically distinct directory histories, with every internal
private choice counted once and each unowned cell skipped. -/
theorem sum_directory {w : ℕ} {f : Frame} {m : Memory w} (pub : Arg → Word w)
    (gen : Fragment IO) (n : ℕ) {payload : ℕ → List Bool} {ops : ℕ → List CellMacro.Op}
    (rows : PackedRows f m gen n payload ops) :
    ∑ es ∈ f.histories pub m (choices gen n), (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ((f.ownedRows m 0 f.count).map (fun i => CellMacro.value (ops i) ⟨true,false⟩ [])).prod := by
  let routines : TeamOpcode.Macros w 8 := fun _ _ _ => none
  rw [Frame.sum_histories (mem_choices gen n routines)]
  let value (i : ℕ) := CellMacro.value (ops i) ⟨true,false⟩ []
  have row (i : ℕ) (hi : i < f.count) :
      ∑ x ∈ f.rowOptions m (choices gen n) i, outcomeValue x =
        if (m (f.address i)).val = f.team then value i else 1 := by
    by_cases own : (m (f.address i)).val = f.team
    · obtain ⟨t,compiled,time⟩ := rows.generate i hi own
      simp only [Frame.rowOptions,own,ite_true, rows.span i hi own, Finset.sum_map, rows.words i hi own]
      exact sum_choices_packed gen n rows.width (payload i) (ops i) compiled time
    · simp [Frame.rowOptions,own,outcomeValue]
  have product (l : List ℕ) (h : ∀ i ∈ l, i < f.count) :
      (l.map (fun i => ∑ x ∈ f.rowOptions m (choices gen n) i, outcomeValue x)).prod =
      ((l.filter (fun i => decide ((m (f.address i)).val = f.team))).map value).prod := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, row i (h i List.mem_cons_self), ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
      by_cases own : (m (f.address i)).val = f.team <;> simp [own]
  exact product (List.range' 0 f.count) (by simp)

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankPacketBox

/-! # Serialized repeated paid-site boxes

The site contributes one strided tie per fixed incident physical bundle, one
staging equality per one-copy lane, and one box. The box ID is its actual
slot in the merged cell directory. All addresses include the cell-local
site offset and all numerical fields are emitted by public word expressions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Paid

open BankPacket PaidBox CellSparse Word
open scoped Classical

/-- Site prefix, merged box ID, compiled paid-box operands and canonical cable bases. -/
abbrev Input (n d : ℕ) := Unit ⊕ Unit ⊕ Operand d ⊕ Fin n

variable {n : ℕ} (w : Fin n → ℕ)

private abbrev I := Input n (∑ r, w r)

private def off : WidthExpr (I w) := .field (.inl ())

private def field (k : Operand (∑ r,w r)) : WidthExpr (I w) := .field (.inr (.inr (.inl k)))

private def relative (k : Operand (∑ r,w r)) : WidthExpr (I w) := .binary .add (off w) (field w k)

private def port (base : WidthExpr (I w)) (stride : ℕ) : PortCode (I w) := ⟨base,.const stride,.const 1⟩

private def tie (r : Fin n) : RecordCode (I w) :=
  let base := .binary .add (off w) (PoolCircuit.scaleExpr (.inr (.inr (.inl none))) (start w r))
  .equal (field w none) (.const (w r)) (port w (.field (.inr (.inr (.inr r)))) (w r)) (port w base (w r))

/-- Complete fixed public record shape of one repeated paid-term bank site. -/
def rows : List (RecordCode (I w)) :=
  (List.ofFn (fun k : Fin (∑ r,w r) =>
    let r := (finSigmaFinEquiv (n := w)).symm k
    .equal (field w none) (.const 1) (port w (relative w (some (some (k,false)))) (w r.1))
      (port w (relative w (some (some (k,true)))) (∑ r,w r))) ++
    [.box (.field (.inr (.inl ()))) (relative w (some none)) (field w none) (.const (∑ r,w r))]) ++
    List.ofFn (tie w)

/-- Bind the local repeated table to its slot in the merged one-copy directory. -/
def withBoxID (id : ℕ) : Record → Record
  | .box _ base copies stride => .box id base copies stride
  | r => r

variable (x : I w → ℕ)

/-- Numeric tie between a physical canonical cable and its consecutive site-input slice. -/
def bundleTie (r : Fin n) : Record :=
  let copies := x (.inr (.inr (.inl none)))
  .equal copies (w r) ⟨x (.inr (.inr (.inr r))),w r,1⟩
    ⟨x (.inl ()) + start w r * copies,w r,1⟩

private theorem tie_read (r : Fin n) : (tie w r).read x = bundleTie w x r := by
  simp [tie,bundleTie,RecordCode.read,field,port,PortCode.read,WidthExpr.eval,Op.apply,off,PoolCircuit.scale_eval]

/-- The emitted packet materializes the relocated actual staged records and the fixed
physical bundle ties. The incoming operands may be any values; on a genuine branch
the paid-box operand compiler provides exactly the actual multiplicity-dependent header. -/
theorem read_rows :
    (rows w).map (RecordCode.read x) =
      ((decode w (fun i => x (.inr (.inr (.inl i))))).map (fun r => withBoxID (x (.inr (.inl ()))) (r.shift (x (.inl ()))))) ++
        List.ofFn (bundleTie w x) := by
  simp only [rows,PaidBox.decode,List.map_append,List.map_ofFn,Function.comp_def,List.map_cons,List.map_nil,tie_read]
  rfl

/-- Substituting the genuine count header yields the actual sparse records of the paid
site with its cell-local addresses and merged directory ID. -/
theorem physical_rows {K : Type*} [Field K] {D m : ℕ} (e : Crossing.PaidIdentity K D m)
    (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) (copies : ℕ)
    (x : I (widths (e.net a) v) → ℕ)
    (hx : ∀ i, x (.inr (.inr (.inl i))) = header (widths (e.net a) v) copies i) :
    (rows (widths (e.net a) v)).map (RecordCode.read x) =
      ((siteDirectory e position a v copies).records.map
        (fun r => withBoxID (x (.inr (.inl ()))) (r.shift (x (.inl ()))))) ++
        List.ofFn (bundleTie (widths (e.net a) v) x) := by
  rw [read_rows, funext hx, decode_header e position a v copies]

end Packing.BankPacket.Paid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankPacketProfiles

/-! # Physical origin and terminal packet emitters

The static word tapes cover the relocated profile, padding, and whole-bundle
ties at each fixed site. The terminal's gathered original bundle has an
interval tie for each incoming hook, emitted by the cut-descriptor pass.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open Word BankCircuit CellSparse Crossing.Profile.Cell

/-- The site offset, header operands, and bases of canonical physical bundles. -/
abbrev SiteInput (D A : ℕ) := Option (Header D A ⊕ Slice D A)

variable {D A : ℕ} (b : ℕ)

private def header (h : Header D A) : WidthExpr (SiteInput D A) := .field (some (.inl h))

private def count (i : Option (Fin A)) : WidthExpr (SiteInput D A) := header (.inl i)

private def moved (r : Slice D A) (c : SliceColumn) : WidthExpr (SiteInput D A) :=
  .binary .add (.field none) (header (.inr (r,c)))

private def aux (r : Slice D A) : PortCode (SiteInput D A) := ⟨moved r .base,.const (lanes b r),.const 1⟩

private def phys (r : Slice D A) : PortCode (SiteInput D A) :=
  ⟨.field (some (.inr r)),.const (lanes b r),.const 1⟩

private def zero (r : Slice D A) : RecordCode (SiteInput D A) :=
  .zero (.const 1) (header (.inr (r,.padWidth))) ⟨moved r .padBase,.const 0,.const 1⟩

private def ties (i : Option (Fin A)) (r : Slice D A) : RecordCode (SiteInput D A) :=
  .equal (count i) (.const (lanes b r)) (phys b r) (aux b r)

private noncomputable def ordered {R T : Type*} [Fintype R] (f : R → T) : List T :=
  List.ofFn fun i : Fin (Fintype.card R) => f ((Fintype.equivFin R).symm i)

/-- Executable record templates at the origin, including the ties from the canonical spokes. -/
noncomputable def origin (first : Fin D × Bool) : List (RecordCode (SiteInput D A)) :=
  (.profile (count none) (aux b (.inl first)) (.const (Nat.clog 2 A)) (List.ofFn (fun a => count (some a))) [] ::
      ordered (fun u => .equal (count none) (.const (Nat.clog 2 A)) (aux b (.inl u)) (aux b (.inl first)))) ++
    ordered (fun u => zero (.inl u)) ++ ordered (fun u => ties b none (.inl u))

/-- Executable record templates at the terminal. Only the gathered original is filled
by the variable list of incoming cut-hook intervals. -/
noncomputable def terminal : List (RecordCode (SiteInput D A)) :=
  let original := aux b (.inr (.inr (.inl ())))
  let routes := List.ofFn fun a : Fin A =>
    (⟨.const a.val,.const b,original,aux b (.inr (.inr (.inr a)))⟩ : RouteCode (SiteInput D A))
  let head := RecordCode.profile (count none) (aux b (.inr (.inl ()))) (.const (Nat.clog 2 A))
    (List.ofFn (fun a => count (some a))) routes
  (head :: ordered (fun r => zero (.inr r))) ++
    (ties b none (.inr (.inl ())) :: List.ofFn (fun a => ties b (some a) (.inr (.inr (.inr a)))))

variable (x : SiteInput D A → ℕ)

/-- Header values at the assigned physical site. -/
def localHeader (h : Header D A) := x (some (.inl h))

/-- Canonical cell-bank port for one physical selector or feeder cable. -/
def physicalPort (r : Slice D A) : Port := ⟨x (some (.inr r)),lanes b r,1⟩

/-- A whole-cable tie produced by the site emitter. -/
def bind (i : Option (Fin A)) (r : Slice D A) : Record :=
  .equal (localHeader x (.inl i)) (lanes b r) (physicalPort b x r) ((readPort b (localHeader x) r).shift (x none))

private theorem aux_read (r : Slice D A) :
    (aux b r).read x = (readPort b (localHeader x) r).shift (x none) := rfl

/-- Exact flattened origin record sequence, with all cell-local address shifts already applied. -/
theorem origin_read (first : Fin D × Bool) :
    (origin (A := A) b first).map (RecordCode.read x) =
      (originList b (localHeader x) first).map (fun r => r.shift (x none)) ++
        allRows (fun u => bind b x none (.inl u)) := by
  simp only [origin,originList,originRecords,allRows,ordered,List.map_append,List.map_cons,
    List.map_ofFn,Function.comp_def,RecordCode.read,aux_read,
    count,header,WidthExpr.eval,List.map_nil,Record.shift,localHeader]
  rfl

/-- Exact flattened terminal record sequence, including the canonical selector and feeder ties. -/
theorem terminal_read :
    (terminal (D := D) (A := A) b).map (RecordCode.read x) =
      (terminalList b (localHeader x)).map (fun r => r.shift (x none)) ++
        (bind b x none (.inr (.inl ())) :: List.ofFn fun a => bind b x (some a) (.inr (.inr (.inr a)))) := by
  simp only [terminal,terminalList,terminalRecord,Crossing.Profile.Cell.routes,allRows,ordered,
    List.map_append,List.map_cons,List.map_ofFn,Function.comp_def,RecordCode.read,aux_read,
    count,header,WidthExpr.eval,Record.shift,localHeader,RouteCode.read,Route.shift]
  rfl

end Packing.BankPacket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketEncodeModel

/-! # Native encoding of the natural-word sparse directory

The source is a consecutive interval of machine words. Register 14 addresses the next
source word, 15 is its exclusive end, and 20 addresses the next output digit. The
generator reads a one record marker, zero-tagged little-endian digits, and a one
terminator per word. The optional enclosing word adds a zero tag to every emitted
packet bit. All loops and memory operations are physical team instructions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketEncode

open RationalHitting.StackLanguage

/-- Sparse bitstream consumed by the generator's record scanner. -/
def packet (words : List ℕ) : List Bool := CellMacro.Generator.records (words.map Nat.bits)

/-- An enclosing self-delimiting field inserts a zero before every payload bit. -/
def tags (enclosed : Bool) (bs : List Bool) : List Bool :=
  if enclosed then pairWord bs else bs

@[simp] theorem tags_nil (enclosed : Bool) : tags enclosed [] = [] := by cases enclosed <;> rfl

@[simp] theorem tags_append (enclosed : Bool) (xs ys : List Bool) :
    tags enclosed (xs ++ ys) = tags enclosed xs ++ tags enclosed ys := by cases enclosed <;> simp [tags]

/-- The optional outer framing multiplies the number of scratch cells by at most two. -/
theorem tags_length (enclosed : Bool) (bs : List Bool) :
    (tags enclosed bs).length = (if enclosed then 2 else 1)*bs.length := by
  cases enclosed
  · simp [tags]
  · have h := codeWord_length bs
    rw [codeWord_pair, List.length_append] at h
    simp only [tags, ite_true]
    simpa using (by simp at h; omega : (pairWord bs).length = 2*bs.length)

/-- One complete sparse record consists of its iteration marker and framed scalar. -/
theorem packet_cons (a : ℕ) (rest : List ℕ) :
    packet (a::rest) = [true] ++ pairWord a.bits ++ [true] ++ packet rest := by
  simp [packet, CellMacro.Generator.records, codeWord_pair]

/-- Each scalar in a physical source occupies at most twice the machine width plus two bits. -/
theorem packet_length_le {w : ℕ} (xs : List ℕ) (h : ∀ a ∈ xs, a < 2^w) :
    (packet xs).length ≤ xs.length*(2*w+2) := by
  induction xs with
  | nil => simp [packet, CellMacro.Generator.records]
  | cons a xs ih =>
    have ha := Nat.size_le.mpr (h a List.mem_cons_self)
    rw [← Nat.size_eq_bits_len] at ha
    have ht := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    change (true :: (codeWord a.bits ++ packet xs)).length ≤ _
    simp only [List.length_cons, List.length_append, codeWord_length]
    rw [Nat.add_mul, one_mul]
    omega

/-- Chronological stores of Boolean-valued machine words in shared memory. -/
def putDigits (m : ℕ → ℕ) (dst : ℕ) : List Bool → ℕ → ℕ
  | [] => m
  | b :: bs => putDigits (Function.update m dst b.toNat) (dst+1) bs

/-- Consecutive runs of the writer concatenate their bitstreams. -/
theorem putDigits_append (m : ℕ → ℕ) (dst : ℕ) (xs ys : List Bool) :
    putDigits m dst (xs++ys) = putDigits (putDigits m dst xs) (dst+xs.length) ys := by
  induction xs generalizing m dst with
  | nil => simp [putDigits]
  | cons b xs ih => simp only [List.cons_append, putDigits, List.length_cons, ih]; congr 1; omega

/-- The encoder preserves every address outside its output interval. -/
theorem putDigits_outside (m : ℕ → ℕ) (dst j : ℕ) (bs : List Bool)
    (outside : j < dst ∨ dst+bs.length ≤ j) : putDigits m dst bs j = m j := by
  induction bs generalizing m dst with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at outside
    rw [putDigits, ih _ _ (by omega), Function.update_of_ne (by omega : j ≠ dst)]

/-- The output interval reads back the original Boolean digits in order. -/
theorem putDigits_read (m : ℕ → ℕ) (dst : ℕ) (bs : List Bool) (i : Fin bs.length) :
    putDigits m dst bs (dst+i) = bs[i].toNat := by
  induction bs generalizing m dst with
  | nil => exact i.elim0
  | cons b bs ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.val_zero, Nat.add_zero, putDigits]
      rw [putDigits_outside _ _ _ _ (Or.inl (by omega)), Function.update_self]
      rfl
    · simp only [Fin.val_succ, putDigits]
      simpa [Nat.add_assoc, Nat.add_comm 1] using ih (Function.update m dst b.toNat) (dst+1) k

/-- The source, temporary quotient and remainder, and destination cursors are the only
registers changed after the constants have been initialized. -/
def Fixed (start finish : Reg → ℕ) : Prop :=
  ∀ j, j ≠ 14 → j ≠ 16 → j ≠ 17 → j ≠ 20 → finish j = start j

/-- Values of the three arithmetic constants used in the loop. -/
def Constants (r : Reg → ℕ) : Prop := r 0 = 0 ∧ r 1 = 1 ∧ r 18 = 2

/-- Protected constants survive one or more writer steps. -/
theorem Fixed.constants {r t : Reg → ℕ} (h : Fixed r t) (c : Constants r) : Constants t :=
  ⟨(h 0 (by decide) (by decide) (by decide) (by decide)).trans c.1,
    (h 1 (by decide) (by decide) (by decide) (by decide)).trans c.2.1,
    (h 18 (by decide) (by decide) (by decide) (by decide)).trans c.2.2⟩

/-- Register preservation across successive native code fragments. -/
theorem Fixed.trans {r t u : Reg → ℕ} (h : Fixed r t) (g : Fixed t u) : Fixed r u :=
  fun j a b c d => (g j a b c d).trans (h j a b c d)

/-- Emit one bit into the unpacked scratch interval, optionally prefixing a zero tag. -/
def emit (enclosed : Bool) (r : Reg) : Code :=
  let write (v : Reg) : Code := .seq (.store 20 v) (.binary .add 20 20 1)
  if enclosed then .seq (write 0) (write r) else write r

/-- One native binary division and two writes of a tagged little-endian digit. -/
def digit (enclosed : Bool) : Code := .seq (.block [.binary .mod 17 16 18, .binary .div 16 16 18])
  (.seq (emit enclosed 0) (emit enclosed 17))

/-- Consume one source word and surround its tagged digits with the generator's two markers. -/
def record (enclosed : Bool) : Code :=
  .seq (.block [.load 16 14, .binary .add 14 14 1]) (.seq (emit enclosed 1)
    (.seq (.whileLt 0 16 (digit enclosed)) (emit enclosed 1)))

/-- Stream the entire source interval using a fixed finite instruction sequence. -/
def encoder (enclosed : Bool) : Code := .whileLt 14 15 (record enclosed)

end RoutingISA.CellPacketEncode

end BorderVNP
end Computability
end OAI

end
