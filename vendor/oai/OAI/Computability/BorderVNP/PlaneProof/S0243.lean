module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0235
public import OAI.Computability.BorderVNP.PlaneProof.S0004
public import OAI.Computability.BorderVNP.PlaneProof.S0237
public import OAI.Computability.BorderVNP.PlaneProof.S0172
public import OAI.Computability.BorderVNP.PlaneProof.S0033
public import OAI.Computability.BorderVNP.PlaneProof.S0234
public import OAI.Computability.BorderVNP.PlaneProof.S0232
public import OAI.Computability.BorderVNP.PlaneProof.S0190
public import OAI.Computability.BorderVNP.CrossingNormalization
public import OAI.Computability.BorderVNP.ModelGroundImage
public import OAI.Computability.BorderVNP.PlaneProof.S0104

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.GeometryOutputPrefix

/-! # Contiguous subarrays of the native geometry result

Prefixing a word array keeps its stable numerical order and preserves the other
frame's validity wire. The existing physical interpreter writes both arrays in
one execution.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP VerifierNetwork GeometryFrameEncoding

variable {σ : Type*} [Fintype σ] {a b o : ℕ}

/-- One physical word array followed by an arbitrary further array and a validity flag. -/
noncomputable def prepend (p : Frame σ (Fin a × Fin b)) (f : Frame σ (Outputs o b)) :
    Frame σ (Outputs (a+o) b) :=
  (Crossing.parallelFrame p f).select (Sum.elim
    (fun q => Fin.addCases (fun i => Sum.inl (i,q.2)) (fun i => Sum.inr (.inl (i,q.2))) q.1)
    (fun _ => Sum.inr (.inr ())))

@[simp] theorem prepend_first (p : Frame σ (Fin a × Fin b)) (f : Frame σ (Outputs o b))
    (x : σ → Bool) (i : Fin a) (j : Fin b) :
    (prepend p f).eval x (.inl (i.castAdd o,j)) = p.eval x (i,j) := by simp [prepend]

@[simp] theorem prepend_rest (p : Frame σ (Fin a × Fin b)) (f : Frame σ (Outputs o b))
    (x : σ → Bool) (i : Fin o) (j : Fin b) :
    (prepend p f).eval x (.inl (Fin.natAdd a i,j)) = f.eval x (.inl (i,j)) := by simp [prepend]

@[simp] theorem prepend_valid (p : Frame σ (Fin a × Fin b)) (f : Frame σ (Outputs o b))
    (x : σ → Bool) : (prepend p f).eval x (.inr ()) = f.eval x (.inr ()) := by simp [prepend]

@[simp] theorem prepend_size (p : Frame σ (Fin a × Fin b)) (f : Frame σ (Outputs o b)) :
    (prepend p f).size = p.size+f.size := by simp [prepend]

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA GeometryAdvice DiagonalResidueRAM
variable {u w : ℕ}

/-- A successful native reconstruction produces the two contiguous addressed arrays with
their original Boolean-frame values, and every address below the scratch allocation is preserved. -/
theorem prefix_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : BroadcastFrame) (st : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : Layout) (base start : ℕ) (src : Fin u → ℕ) (p : Frame σ (Fin a × Fin b))
    (rest : Frame σ (Outputs o b)) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (fit : f.Fits w (pub 0).val) (space : st.Fits f w (pub 0).val) :
    let t := compile (prepend p rest) pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    Placement pub l base start st.dense src t → PhysicalInput pub m f st L P l base start src t x →
    rest.eval input (.inr ()) = true →
    ∃ es z mz, Runs pub mac reconstruct s m es z mz ∧ traceCost es ≤ GeometryAdvice.cost w u t.size (a+o) b ∧
      (∀ i : Fin a, mz (l.dest+i.val) = word w (ParseBatchSort.value fun j => p.eval input (i,j))) ∧
      (∀ i : Fin o, mz (l.dest+a+i.val) = word w (ParseBatchSort.value fun j => rest.eval input (.inl (i,j)))) ∧
      ∀ addr, addr < base → addr < start → addr < l.temp → addr < l.dest → addr < st.dense → mz addr = m addr := by
  intro t input place h valid
  have hv : validBit t (Sum.elim x Fin.elim0) = true :=
    (compiled_valid (prepend p rest) pins _).trans ((prepend_valid p rest input).trans valid)
  obtain ⟨es,z,mz,run,ct,_,out⟩ := reconstruct_runs pub mac s m f st L P l base start src t x fit space place h hv
  have raw (i : Fin (a+o)) : mz (l.dest+i.val) = word w (ParseBatchSort.value fun j =>
      (prepend p rest).eval input (.inl (i,j))) :=
    (out.words i).trans (congrArg (word w) (congrArg ParseBatchSort.value (funext fun j => bit_eval ..)))
  refine ⟨es,z,mz,run,ct,fun i => ?_,fun i => ?_,?_⟩
  · simpa using raw (i.castAdd o)
  · simpa [Nat.add_assoc] using raw (Fin.natAdd a i)
  · intro addr hv hp ht hd hs
    exact (out.outside addr (Or.inl hv) (Or.inl hp) (Or.inl ht) (Or.inl hd)).trans
      (st.image_outside m (Or.inl hs))

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteScalarRounds

/-! # One ordinary packed burst for all finite-field subtotals

The private scalar routine receives the same packed Boolean format already
written by the team RAM. Digits occur in bit-major order, so one full round
visits every scalar at a common binary place. The current base for each
position belongs to finite control and is squared when the round finishes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteScalarRounds

open TeamPrivateTape TeamPrivateValue RoutingISA
open scoped Classical BigOperators

/-- Field-position number, current bases at every position, and product so far. -/
structure Registers (k : ℕ) where
  /-- Scalar whose binary digit is being read. -/
  position : Fin k
  /-- Current power of each field element, encoded by its ordinal. -/
  bases : Fin k → Fin k
  /-- Accumulated field product, encoded by its ordinal. -/
  product : Fin k
  deriving DecidableEq, Fintype

/-- The routine expects either the next presence bit or the following data bit. -/
inductive Phase (k : ℕ) where
  | tag (r : Registers k)
  | data (r : Registers k)
  deriving DecidableEq, Fintype

variable (F : Type*) [Field F] [Fintype F]
/-- An ordinal in the fixed enumeration of the coefficient field. -/
abbrev Index (F : Type*) [Fintype F] := Fin (Fintype.card F)
private noncomputable abbrev number (a : F) := Fintype.equivFin F a
private noncomputable abbrev element (a : Index F) := (Fintype.equivFin F).symm a
private def zero : Index F := ⟨0,Fintype.card_pos⟩

/-- Encode mathematical field registers as finite control labels. -/
noncomputable def regs (i : Index F) (bases : Index F → F) (acc : F) : Registers (Fintype.card F) :=
  ⟨i,fun j => number F (bases j),number F acc⟩

/-- Visit the next scalar and square every current base on wraparound. -/
noncomputable def advance (r : Registers (Fintype.card F)) (bit : Bool) : Registers (Fintype.card F) :=
  let acc := element F r.product * (if bit then element F (r.bases r.position) else 1)
  if h : r.position.val+1 < Fintype.card F then ⟨⟨r.position.val+1,h⟩,r.bases,number F acc⟩
  else ⟨zero F,fun j => number F ((element F (r.bases j))^2),number F acc⟩

private def move (next : Phase (Fintype.card F)) (sym : Fin 1 → Option Bool) :
    TapeChoice (Phase (Fintype.card F)) (Option Bool) 1 := .one ⟨next,sym,fun _ => some true⟩

/-- The single fixed native table used at the scalar macro identifier. A terminator
in a partial round rejects, and the final padding of a packed RAM word is ignored. -/
noncomputable def table : TapeTable (Phase (Fintype.card F)) (Option Bool) 1
  | .tag r, sym => match sym 0 with
    | none => .halt false false
    | some false => .halt (decide (r.position.val = 0)) false
    | some true => move F (.data r) sym
  | .data r, sym => match sym 0 with
    | none => .halt false false
    | some b => move F (.tag (advance F r b)) sym

/-- The authentic return value in an accepting final control. -/
noncomputable def result : FieldSelect.Return (Phase (Fintype.card F)) (Option Bool) F 1
  | .tag r, _, _ => element F r.product
  | .data _, _, _ => 0

/-- A single three-symbol, one-tape private opcode computes all scalar classes. -/
noncomputable def routine : TeamSite.Macro (Phase (Fintype.card F)) (Option Bool) 1 (Fintype.card (Option Bool)) :=
  ⟨Alphabet.ofFintype none,some,0,table F,.tag (regs F (zero F) (element F) 1)⟩

/-- Claims on the real external bank in bit-major order. -/
def stream {d : ℕ} (c : Index F → Fin d → Bool) : List Bool :=
  (List.ofFn fun j : Fin d => List.ofFn fun i : Index F => c i j).flatten

omit [Field F] in
/-- The source interval for the ordinary compact writer has exactly one bit per
scalar and binary place. -/
theorem stream_length {d : ℕ} (c : Index F → Fin d → Bool) :
    (stream F c).length = d*Fintype.card F := by
  simp [stream,List.length_flatten,List.map_ofFn,Function.comp_def]

private noncomputable def partialRow (j : ℕ) (hj : j ≤ Fintype.card F) (values : Index F → F)
    (acc : F) (bits : Index F → Bool) : Registers (Fintype.card F) :=
  let total := acc * ∏ i : Fin j, if bits (i.castLE hj) then values (i.castLE hj) else 1
  if h : j < Fintype.card F then regs F ⟨j,h⟩ values total
  else regs F (zero F) (fun i => (values i)^2) total

private theorem fold_prefix (j : ℕ) (hj : j ≤ Fintype.card F) (values : Index F → F) (acc : F)
    (bits : Index F → Bool) :
    (List.ofFn fun i : Fin j => bits (i.castLE hj)).foldl (advance F) (regs F (zero F) values acc) =
      partialRow F j hj values acc bits := by
  induction j with
  | zero => simp [partialRow,zero, Fintype.card_pos]
  | succ j ih =>
    let hle : j ≤ Fintype.card F := by omega
    have hlt : j < Fintype.card F := by omega
    let i : Index F := ⟨j,hlt⟩
    let subtot := ∏ k : Fin j, if bits (k.castLE hle) then values (k.castLE hle) else 1
    rw [List.ofFn_succ',List.concat_eq_append,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change advance F ((List.ofFn fun z : Fin j => bits (z.castLE hle)).foldl (advance F) _) (bits i) = _
    rw [ih hle]
    unfold partialRow
    rw [dite_eq_left hlt,Fin.prod_univ_castSucc]
    change advance F (regs F i values (acc*subtot)) (bits i) =
      if h : j+1 < Fintype.card F then regs F ⟨j+1,h⟩ values (acc*(subtot*(if bits i then values i else 1)))
      else regs F (zero F) (fun z => (values z)^2) (acc*(subtot*(if bits i then values i else 1)))
    simp only [advance,regs,i,number,element,Equiv.symm_apply_apply,mul_assoc]

private theorem fold_line (values : Index F → F) (acc : F) (bs : Index F → Bool) :
    (List.ofFn bs).foldl (advance F) (regs F (zero F) values acc) =
      regs F (zero F) (fun i => values i^2) (acc * ∏ i, if bs i then values i else 1) := by
  simpa only [partialRow,lt_self_iff_false,dite_false,Fin.castLE_refl] using
    fold_prefix F (Fintype.card F) le_rfl values acc bs

/-- Processing a rectangular stream returns to the first scalar position. Every
reported little-endian count has contributed the indicated power, including zero bases. -/
theorem fold_stream {d : ℕ} (c : Index F → Fin d → Bool) (values : Index F → F) (acc : F) :
    (stream F c).foldl (advance F) (regs F (zero F) values acc) =
      regs F (zero F) (fun i => values i^(2^d))
        (acc*∏ i, values i ^ FieldPowers.digits (List.ofFn (c i))) := by
  induction d generalizing values acc with
  | zero => simp [stream,FieldPowers.digits]
  | succ d ih =>
    change (List.ofFn (fun j : Fin (d+1) => List.ofFn (fun i => c i j))).flatten.foldl _ _ = _
    rw [List.ofFn_succ,List.flatten_cons,List.foldl_append,fold_line]
    let tail (i : Index F) (j : Fin d) := c i j.succ
    change (stream F tail).foldl _ _ = _
    rw [ih]
    have ex (i : Index F) : values i ^ FieldPowers.digits (List.ofFn (c i)) =
        (if c i 0 then values i else 1) * (values i^2) ^ FieldPowers.digits (List.ofFn (tail i)) := by
      rw [List.ofFn_succ,FieldPowers.digits,pow_add,pow_mul]
      cases c i 0 <;> simp [tail]
    have sq (i) : (values i^2)^(2^d) = values i^(2^(d+1)) := by
      rw [←pow_mul,pow_succ (2:ℕ) d,Nat.mul_comm 2 (2^d)]
    simp only [ex,Finset.prod_mul_distrib,mul_assoc,sq]

private def view (left : List (Option Bool)) (xs : List Bool) : Fin 1 → SymbolTape (Option Bool) :=
  fun _ => ⟨left,(xs.map some).head?.getD none,(xs.map some).tail⟩

private theorem raw_read (bits pad choices : List Bool) (left : List (Option Bool)) (slack : ℕ)
    (r : Registers (Fintype.card F)) :
    let out := bits.foldl (advance F) r
    FieldSelect.nativeReturn (table F) none (result F) (2*bits.length+1+slack) (.tag r)
      (view left (CompactFrame.frameBits bits ++ pad)) choices =
      if out.position.val=0 ∧ choices.isEmpty then some (element F out.product) else none := by
  intro out
  induction bits generalizing r left with
  | nil =>
    rw [show 2*List.length ([] : List Bool)+1+slack = slack+1 by simp;omega]
    simp [out,FieldSelect.nativeReturn,CompactFrame.frameBits,CellMacro.FieldDecoder.frame,view,table,result]
  | cons b bs ih =>
    rw [show 2*(b::bs).length+1+slack = (2*bs.length+1+slack)+1+1 by simp;omega]
    simp only [FieldSelect.nativeReturn,CompactFrame.frameBits,CellMacro.FieldDecoder.frame,List.cons_append,
      view,List.map_cons,List.head?_cons,Option.getD_some,table,move]
    exact ih (some b::some true::left) (advance F r b)

/-- The native team routine reads the existing ISA writer's exact contiguous
word burst. On its only choice string it returns the field product of the claims. -/
theorem event_value {w d : ℕ} (hw : 0<w) (c : Index F → Fin d → Bool) (e : TeamRAM.Event w) (fuel : ℕ)
    (words : e.old = CompactFrame.pack w (stream F c)) (budget : 2*d*Fintype.card F < fuel) :
    FieldProcessor.returned (routine F) (result F) fuel e =
      if e.choices.isEmpty then some (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (List.ofFn (c i))) else none := by
  let bs := stream F c
  have he : 2*bs.length+1 + (fuel-(2*bs.length+1)) = fuel := by
    dsimp only [bs]; rw [stream_length,←Nat.mul_assoc];omega
  have hx := CompactFrame.inputBits_pack hw bs
  let raw := CompactFrame.frameBits bs ++ List.replicate (CompactFrame.padding w bs) false
  have head : input none some (0 : Fin 1) raw = view [] raw := by funext i; simp [input,view,Subsingleton.elim i 0]
  unfold FieldProcessor.returned
  rw [words,hx,←he]
  change FieldSelect.nativeReturn (table F) none (result F) _ (.tag (regs F (zero F) (element F) 1)) (input none some 0 raw) e.choices = _
  rw [head,raw_read,fold_stream]
  simp [zero,regs,number,element]

private theorem bounded_view (fuel : ℕ) (q : Phase (Fintype.card F))
    (left : List (Option Bool)) (xs : List Bool) (fits : xs.length < fuel) :
    TapeStops (table F) none fuel q (view left xs) := by
  induction fuel generalizing q left xs with
  | zero => omega
  | succ f ih =>
    cases xs with
    | nil => cases q <;> simp [TapeStops,table,view]
    | cons x xs =>
      have bound : xs.length < f := by simpa using fits
      cases q with
      | tag r =>
        cases x with
        | false => simp [TapeStops,table,view]
        | true => exact ih (.data r) (some true::left) xs bound
      | data r => exact ih (.tag (advance F r x)) (some x::left) xs bound

/-- The private boundedness guard holds on every possible word burst as soon as
there is one native tick beyond its bit length. Malformed tables and incomplete
final rounds therefore cannot overrun the clock. -/
theorem bounded {w : ℕ} (vs : List (VPVNP.BurstRAM.Word w)) (fuel : ℕ) (fits : vs.length*w < fuel) :
    (routine F).bounded fuel vs := by
  let xs := TeamPrivateCall.inputBits vs
  have he : input none some (0 : Fin 1) xs = view [] xs := by funext i; simp [input,view,Subsingleton.elim i 0]
  change TapeStops (table F) none fuel (.tag _) (input none some 0 xs)
  rw [he]
  exact bounded_view F fuel _ [] xs (by simpa only [xs,TeamPrivateCall.inputBits_length] using fits)

end FiniteScalarRounds

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorNativeTail

/-! # The terminal zero run and the unquoted private report suffix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM CellPacketEncode RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The raw report tail is read at its actual address, after encoding the
last omitted run in a number of instructions linear in its binary size. -/
theorem finish_run (s : Bank w) (m : Memory w) (width pos tailBase : ℕ) (tail : List Bool)
    (const : Constants (readings s)) (hWidth : readings s 23=width) (hPos : readings s 26=pos)
    (hBase : readings s 24=tailBase) (hLen : readings s 25=tail.length)
    (ordered : pos ≤ width) (tailFit : tailBase+tail.length<2^w)
    (input : CompactWrite.Source m tailBase tail)
    (apart : CompactWrite.Disjoint tailBase tail.length (readings s 20)
      (1+(codeWord (width-pos).bits).length+tail.length))
    (dstFit : readings s 20+1+(codeWord (width-pos).bits).length+tail.length<2^w) :
    BoundedRun pub mac finish s m (11+11*(width-pos).bits.length+7*tail.length)
      (Output (.ofWords s m) (encode width tail pos [])) := by
  have fit : loadTail.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config:={decide:=true}) [loadTail,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,
      hBase,hLen,hWidth,hPos,tailFit,ordered]
  obtain ⟨es,t,q,hq,eq⟩ := loadTail.runReadOnly pub mac m s fit
  have regs : readings t 14=tailBase ∧ readings t 15=tailBase+tail.length ∧ readings t 16=width-pos := by
    simp (config:={decide:=true}) [eq,loadTail,Code.block,Code.evalNat,addressOp,hBase,hLen,hWidth,hPos]
  obtain ⟨src,past,num⟩ := regs
  have constants := keeps_constants q (by decide) (by decide) (by decide) const
  have dst : readings t 20=readings s 20 := congrArg Fin.val (q.keepsReg (by decide))
  have pref := prefix_then (pub:=pub) (mac:=mac) (next:=CellPacketCopy.copy false) (suffix:=tail)
    (f:=7*tail.length+1) t m 0 false (width-pos) constants (by decide) constants.1 num
    (by omega) (fun u mu fs qr eff => by
      have offset : readings u 20=readings t 20+(1+(codeWord (width-pos).bits).length) := by
        simpa [NatState.ofWords,Nat.add_comm 1] using eff.cursor
      have source : readings u 14=tailBase := (congrArg Fin.val (qr.keepsReg (by decide))).trans src
      have last : readings u 15=tailBase+tail.length := (congrArg Fin.val (qr.keepsReg (by decide))).trans past
      have disj := split_apart apart
      have bits := eff.source (by simpa [dst,Nat.add_comm 1] using disj.1) input
      apply (CellPacketCopy.copy_run (pub:=pub) (macros:=mac) false u mu tail
        (keeps_constants qr (by decide) (by decide) (by decide) constants) (by omega)
        (fun i => by rw [source]; exact bits i i.isLt) ?_ ?_).mono le_rfl
        (fun z h => ⟨h.2.2.1,h.2.2.2⟩)
      · change CompactWrite.Disjoint (readings u 14) tail.length (readings u 20) tail.length
        simpa [source,offset,dst] using disj.2
      · change readings u 20+tail.length<2^w
        omega)
  obtain ⟨fs,u,mu,g,hg,effect⟩ := pref
  refine ⟨_,u,mu,q.seq g,?_,?_⟩
  · change traceCost es ≤ 3 at hq
    rw [show traceCost (es++fs)=traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    omega
  · exact ⟨effect.cursor.trans (congrArg (·+_) dst),effect.memory.trans (congrArg (fun d => putDigits _ d _) dst)⟩

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellGuardedObservations

/-! # Ordered signed observation lists after the public wiring checks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open scoped Classical

/-- Complete observed list for a private assignment whose public rows pass.
Subtotal words are checked separately against this list. -/
noncomputable def Directory.guardedObservations (D : Directory) (bank : ℕ → Bool) :
    Option (List (Bool × Option ℕ)) :=
  if ∀ r ∈ D.records, r.Valid D.boxes bank then D.observations bank else none

theorem Directory.guarded_some {D : Directory} {bank : ℕ → Bool} {os : List (Bool × Option ℕ)} :
    D.guardedObservations bank = some os ↔ (∀ r ∈ D.records, r.Valid D.boxes bank) ∧ D.observations bank=some os := by
  classical
  unfold guardedObservations
  split_ifs <;> simp_all

private def combine {α : Type*} (x y : Option (List α)) : Option (List α) := do
  return (← x)++(← y)

/-- Two row groups on a common box table concatenate their checked observations
exactly when both groups succeed. -/
private theorem append_groups (tables : List (List Factor)) (xs ys : List Record) (bank : ℕ → Bool) :
    (⟨tables,xs++ys,[]⟩ : Directory).guardedObservations bank =
      combine ((⟨tables,xs,[]⟩ : Directory).guardedObservations bank)
        ((⟨tables,ys,[]⟩ : Directory).guardedObservations bank) := by
  classical
  have splitRead : (⟨tables,xs++ys,[]⟩ : Directory).observations bank =
      combine ((⟨tables,xs,[]⟩ : Directory).observations bank)
        ((⟨tables,ys,[]⟩ : Directory).observations bank) := by
    simp only [Directory.observations,Directory.occurrences,List.flatMap_append,List.mapM_append,combine]
  have right (v : Option (List (Bool × Option ℕ))) : combine v none = none := by cases v <;> rfl
  have left (v : Option (List (Bool × Option ℕ))) : combine none v = none := rfl
  simp only [Directory.guardedObservations,List.forall_mem_append,splitRead]
  split_ifs <;> first | rfl | exact (right _).symm | exact (left _).symm | tauto

/-- Replacing each row group's bank by one with the same complete checked
observations preserves the exact merged list, in row order. -/
theorem Directory.flatMap_guarded_congr {ι : Type*} (sites : List ι) (tables : List (List Factor))
    (rows : ι → List Record) (a b : ℕ → Bool) (h : ∀ v ∈ sites,
      (⟨tables,rows v,[]⟩ : Directory).guardedObservations a =
        (⟨tables,rows v,[]⟩ : Directory).guardedObservations b) :
    (⟨tables,sites.flatMap rows,[]⟩ : Directory).guardedObservations a =
      (⟨tables,sites.flatMap rows,[]⟩ : Directory).guardedObservations b := by
  induction sites with
  | nil => simp [Directory.guardedObservations,Directory.observations,Directory.occurrences]
  | cons v vs ih =>
    rw [List.flatMap_cons,append_groups,append_groups,h v List.mem_cons_self,ih (fun j hj => h j (.tail _ hj))]

theorem Directory.SignFree.weight_guarded {D : Directory} (h : D.SignFree) (bank : ℕ → Bool) :
    D.weight bank = if ∃ os, D.guardedObservations bank = some os ∧ countsValid bank D.reportedCounts os then 1 else 0 := by
  rw [h.weight_eq]
  congr 1
  apply propext
  simp only [Directory.guarded_some]
  constructor <;> rintro ⟨os,hs⟩
  · exact ⟨os,⟨hs.2.1,hs.1⟩,hs.2.2⟩
  · exact ⟨os,hs.1.2,hs.1.1,hs.2⟩

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPhysicalMeanOwner

/-! # The public cell placement and native owner used for each diagonal path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PacketPlacement

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical
open scoped Classical

variable {D n d b h K : ℕ} {Team C A P : Type} {bits : P → ℕ}
variable [Fintype C] [DecidableEq C] [Fintype A]

/-- The public placement selects its actual padded wire slots and its first-minimum
team for every possible selector tuple. The equivalence numbers physical teams
in exactly the order in which the native assignment scans them. -/
noncomputable def ofNativeMean {r : ℕ} (number : Fin (r+1) ≃ Team) (s : ℕ)
    (N : Network D P bits) (cell : N.Site → C) (recv : A → C) (w : A → ℕ)
    {m : ℕ} (ord : N.CrossingEdge cell ≃ Fin m) (cs : List C) (hn : cs.Nodup)
    (cover : cs.toFinset = Finset.univ) (hd : 0 < d) (hb : 0 < h*b) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv w W M (d^(n+1))) : PacketPlacement Team n d b h K N :=
  ofMean N cell recv w ord cs hn cover hd hb budget
    (fun u g => number (greedyOwner r b s (meanPackedLabel N cell recv w cs n d hd) recv w u g))

omit [Fintype C] [DecidableEq C] in
/-- Reindexing the cells of a packed network to the native directory preserves the
declared symbol weights and therefore every greedy owner. -/
theorem greedyOwner_reindex {r blocks s : ℕ} {C' : Type} (cells : C ≃ C') (label : C → Label (n+1) d)
    (recv : A → C) (w : A → ℕ) (select : Packet n d blocks → Selector n K h) (g : Fin d) :
    greedyOwner r b s (label ∘ cells.symm) (cells ∘ recv) w select g = greedyOwner r b s label recv w select g := by
  let decl : LengthDeclaration n d := (chosen b s select,subtotals itemRow (crossCount b s select) (chosen b s select))
  apply congrArg (fun f : ℕ → ℕ => TeamNative.owner r f g.val) (a₁ := declarationWeight blocks b K h decl _ _ w)
  funext k
  simp [declarationWeight,incomingWidth,decl]

/-- The owner used by the diagonal path sum has exactly the team number read from the
native owner table after the unique passing length declaration is scheduled. -/
theorem ofNativeMean_owner_stored {l : GroupWeights.Layout} {teams : TeamNative.Layout}
    (number : Fin (teams.r+1) ≃ Team) (s : ℕ) (N : Network D P bits)
    (cell : N.Site → C) (recv : A → C) (w : A → ℕ) (cells : C ≃ Fin l.cells) {m : ℕ}
    (ord : N.CrossingEdge cell ≃ Fin m) (cs : List C) (hn : cs.Nodup) (cover : cs.toFinset = Finset.univ)
    (hd : 0 < l.groups) (hb : 0 < h*b) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv w W M (l.groups^(n+1)))
    {orig mem : ℕ → ℕ} (sched : GroupWeights.ScheduleResult l teams orig mem)
    (select : Packet n l.groups (blocksFor W (h*b) (l.groups^(n+1))) → Selector n K h)
    {decl : LengthDeclaration n l.groups} (pass : passesLengths b s select decl)
    (image : GroupWeights.PhysicalImage l orig (blocksFor W (h*b) (l.groups^(n+1))) b K h decl
      (meanPackedLabel N cell recv w cs n l.groups hd ∘ cells.symm) (cells ∘ recv) w)
    (g : Fin l.groups) :
    let placement : PacketPlacement Team n l.groups b h K N := ofNativeMean number s N cell recv w ord cs hn cover hd hb budget
    mem (teams.owners+g.val) = (number.symm (placement.team select g)).val := by
  intro placement
  have eq := greedyOwner_stored sched select pass _ _ _ image g
  rw [greedyOwner_reindex cells] at eq
  simpa only [placement,ofNativeMean,ofMean,Equiv.symm_apply_apply] using eq

end Diagonal.CellEntries.PacketPlacement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPrimeFieldStretch

/-! # The profile-shortening hypothesis and the degree-component size in Theorem 3.2 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Rate

open Crossing Diagonal Filter MvPolynomial

/-- Normalizing a shortening can increase its terminal multiplicity. Quantifying
over multiplicities gives exactly the paper's existential shortening hypothesis.
The closure over the algebraically closed ground field gives the same minimum
gate count as the geometric closure used by the residue construction. -/
theorem primeFieldStretch_iff_profile (K : Type) [Field K] :
    PrimeFieldStretch K ↔
      (HasProfileShortening (AlgebraicClosure K) →
        ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^ε) ≤
          groundBorderSize n (map (Int.castRingHom (AlgebraicClosure K)) (Pstar n))) := by
  simp only [← borderSize_eq_groundBorderSize]
  constructor
  · intro stretch small
    obtain ⟨D,hD,m,hm,identity⟩ := (hasProfileShortening_iff_paid _).mp small
    exact stretch D hD m hm identity
  · intro stretch D hD m hm identity
    exact stretch ((hasProfileShortening_iff_paid _).mpr ⟨D,hD,m,hm,identity⟩)

/-- An installed native column for each paid identity supplies the stretch
lemma with the exponent of the schedule selected for that identity. -/
theorem primeFieldStretch_of_native_columns (K : Type) [Field K] (q : ℕ) [CharP K q]
    (construct : ∀ D ≥ 2, ∀ m > 0, ∀ G : PaidIdentity (AlgebraicClosure K) D m,
      ∃ (ι : Type) (enumeration : Fintype ι) (aux : ι → AlgebraicClosure K) (S : StretchSchedule),
        @NativeColumns (AlgebraicClosure K) _ D m ι enumeration q G aux S) : PrimeFieldStretch K := by
  rintro D hD m hm ⟨G⟩
  obtain ⟨ι,enumeration,aux,S,run⟩ := construct D hD m hm G
  let : Fintype ι := enumeration
  exact ⟨S.σ,S.positive,stretch_of_native_columns q G aux S run (AlgebraicClosure K)⟩

end Rate

end BorderVNP
end Computability
end OAI

end
