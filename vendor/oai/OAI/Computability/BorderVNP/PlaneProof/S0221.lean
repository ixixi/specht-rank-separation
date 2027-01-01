module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0213
public import OAI.Computability.BorderVNP.PlaneProof.S0189
public import OAI.Computability.BorderVNP.PlaneProof.S0155
public import Mathlib.Algebra.BigOperators.Intervals
public import OAI.Computability.QuantumFactoring.BitStackListFlatten
public import OAI.Computability.BorderVNP.PlaneProof.S0198
public import OAI.Computability.BorderVNP.PlaneProof.S0105
public import OAI.Computability.QuantumFactoring.BitStackMultiplier
public import OAI.Computability.QuantumFactoring.Procedure
public import OAI.Computability.BorderVNP.PlaneProof.S0114
public import OAI.Computability.BorderVNP.PlaneProof.S0202
public import OAI.Computability.BorderVNP.PlaneProof.S0214

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorPrivate

/-! # Fixed private stack instructions for restoring omitted external zeros -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Private

open CellSparse.Packet.Native ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0189 (value_bits)

private def emptyCounters : Fin 3 → List Bool := fun _ => []

private abbrev ready (src out : List Bool) := bank src out emptyCounters

private theorem replaceInput (src out xs : List Bool) (ct : Fin 3 → List Bool) :
    Function.update (bank src out ct) .input xs = bank xs out ct := by
  funext r; cases r <;> rfl

private theorem replaceOutput (src out xs : List Bool) (ct : Fin 3 → List Bool) :
    Function.update (bank src out ct) .output xs = bank src xs ct := by
  funext r; cases r <;> rfl

private def readWord (dst : Register) : Program Register :=
  .seq (.push .input true) (readScalarCode dst (fun b => [b]))

private theorem readWord_run (dst : Register) (hi : dst ≠ .input) (hc : dst ≠ .control)
    (word rest acc : List Bool) (ct : Fin 3 → List Bool) :
    ∃ c ≤ 7*(word.length+1)+1, ExactQuantumFactoring.BitStackProgram.Runs (readWord dst) (bank (codeWord word++rest) acc ct)
      (Function.update (bank rest acc ct) dst (word.reverse++bank rest acc ct dst)) c := by
  let start := bank (codeWord word++rest) acc ct
  have first := ExactQuantumFactoring.BitStackProgram.Runs.push start Register.input true
  change ExactQuantumFactoring.BitStackProgram.Runs _ _ (Function.update start .input (true::(codeWord word++rest))) 1 at first
  rw [replaceInput] at first
  obtain ⟨t,ht,run⟩ := readScalarCode_runs (bank (true::(codeWord word++rest)) acc ct) dst hi hc
    (fun b => [b]) word rest rfl rfl
  rw [replaceInput] at run
  have same : bank (true::(codeWord word++rest)) acc ct dst = bank rest acc ct dst := by
    cases dst <;> simp_all [bank]
  have singleton (xs : List Bool) : (xs.flatMap (fun b => [b])) = xs := by
    induction xs with | nil => rfl | cons b xs ih => simp [ih]
  rw [singleton,same] at run
  exact ⟨t+1,by simpa using Nat.add_le_add_right ht 1,ExactQuantumFactoring.BitStackProgram.Runs.seq first run⟩

private def zeros : Program Register := .loop (.counter 0) (.push .output false) (.push .output false)

private theorem zeros_run (n : ℕ) (src acc : List Bool) :
    ExactQuantumFactoring.BitStackProgram.Runs zeros (bank src acc (Function.update emptyCounters 0 (List.replicate n true)))
      (ready src (List.replicate n false++acc)) (2*n+1) := by
  induction n generalizing acc with
  | zero =>
    simpa only [zeros,Nat.mul_zero,Nat.zero_add,List.replicate_zero,List.nil_append,show Function.update emptyCounters 0 []=emptyCounters from
      Function.update_eq_self ..] using (ExactQuantumFactoring.BitStackProgram.Runs.loop_nil (p:=.push Register.output false) (q:=.push Register.output false)
      (show ready src acc (.counter 0)=[] from rfl))
  | succ n ih =>
    let ct := Function.update emptyCounters 0 (List.replicate n true)
    let start := bank src acc (Function.update emptyCounters 0 (List.replicate (n+1) true))
    have hs : start (.counter 0)=true::List.replicate n true := by simp [start,bank,List.replicate_succ]
    have ht : Function.update start (.counter 0) (List.replicate n true) = bank src acc ct := by
      funext r
      cases r <;> simp [start,bank,ct,Function.update]
      split <;> simp_all
    have pushed := ExactQuantumFactoring.BitStackProgram.Runs.push (bank src acc ct) Register.output false
    rw [show false::bank src acc ct .output=false::acc from rfl,replaceOutput] at pushed
    have next := ih (false::acc)
    have loop := ExactQuantumFactoring.BitStackProgram.Runs.loop_true (p:=.push Register.output false) hs (ht.symm ▸ pushed) next
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega]
    simpa only [zeros,start,List.replicate_succ',List.append_assoc,List.singleton_append] using loop

/-- Consume the framed binary gap and append that many zero bits to the private
reversed dense bank. Its work may depend on the restored size. -/
def gap : Program Register := .seq (readWord .digits) (.seq (countCode 0) zeros)

theorem gap_run (n : ℕ) (rest acc : List Bool) :
    ∃ t ≤ 32*(n+1)^2, ExactQuantumFactoring.BitStackProgram.Runs gap (ready (codeWord n.bits++rest) acc)
      (ready rest (List.replicate n false++acc)) t := by
  obtain ⟨c,hc,read⟩ := readWord_run .digits (by decide) (by decide) n.bits rest acc emptyCounters
  simp only [bank,List.append_nil] at read
  obtain ⟨t,ht,ct⟩ := countCode_runs 0 n rest acc emptyCounters rfl
  have run := ExactQuantumFactoring.BitStackProgram.Runs.seq read (ExactQuantumFactoring.BitStackProgram.Runs.seq ct (zeros_run n rest acc))
  have size : n.bits.length ≤ n := (value_bits n).2
  exact ⟨_,by nlinarith only [hc,ht,size,Nat.zero_le (n^2)],run⟩

private def live : Program Register := .seq gap (readWord .output)
private def last : Program Register := .seq gap (reverseMove .input .output)

/-- Consume live fragments until the final trailing-zero marker. The remaining
raw report suffix is moved verbatim, and all temporary counters are cleared. -/
def scan : Program Register := .loop .input last live

/-- Actual private cost allowance, including the final raw-report move. -/
def cost (width : ℕ) (tail : List Bool) : ℕ → List Span → ℕ
  | pos,[] => 32*((width-pos)+1)^2+2*tail.length+3
  | pos,s::ss => 32*((s.start-pos)+1)^2+7*(s.bits.length+1)+2+cost width tail s.stop ss

/-- Exact returned stack for every legitimate sparse input. Each code word is
parsed in sequence. No private data or checked multiplicity is guessed here. -/
theorem scan_run (width : ℕ) (tail : List Bool) (ss : List Span) (pos : ℕ) (acc : List Bool) :
    ∃ t ≤ cost width tail pos ss, ExactQuantumFactoring.BitStackProgram.Runs scan (ready (encode width tail pos ss) acc)
      (ready [] ((expand width tail pos ss).reverse++acc)) t := by
  induction ss generalizing pos acc with
  | nil =>
    obtain ⟨c,hc,r⟩ := gap_run (width-pos) tail acc
    let acc' := List.replicate (width-pos) false++acc
    have rev := reverseMove_runs Register.input Register.output (by decide) (ready tail acc')
    change ExactQuantumFactoring.BitStackProgram.Runs _ _ (Function.update (Function.update (ready tail acc') .input []) .output (tail.reverse++acc'))
      (2*tail.length+1) at rev
    rw [replaceInput,replaceOutput] at rev
    have rlast := ExactQuantumFactoring.BitStackProgram.Runs.seq r rev
    let rest := codeWord (width-pos).bits++tail
    have popped : Function.update (ready (encode width tail pos []) acc) .input rest = ready rest acc := replaceInput ..
    have body : ExactQuantumFactoring.BitStackProgram.Runs last
        (Function.update (ready (encode width tail pos []) acc) .input rest) (ready [] (tail.reverse++acc')) (2*tail.length+1+c) := by
      rw [popped]; exact rlast
    have loop := ExactQuantumFactoring.BitStackProgram.Runs.loop_false (q:=live)
      (show ready (encode width tail pos []) acc .input=false::rest from rfl)
      body (ExactQuantumFactoring.BitStackProgram.Runs.loop_nil (show ready [] (tail.reverse++acc') .input=[] from rfl))
    refine ⟨1+(2*tail.length+1+c)+1,by dsimp only [cost]; omega,?_⟩
    simpa only [scan,last,expand,List.reverse_append,List.reverse_replicate,List.append_assoc,acc'] using loop
  | cons s ss ih =>
    let rem := encode width tail s.stop ss
    let a' := List.replicate (s.start-pos) false++acc
    obtain ⟨c,hc,r⟩ := gap_run (s.start-pos) (codeWord s.bits++rem) acc
    obtain ⟨u,hu,copy⟩ := readWord_run .output (by decide) (by decide) s.bits rem a' emptyCounters
    change ExactQuantumFactoring.BitStackProgram.Runs _ _ (Function.update (ready rem a') .output (s.bits.reverse++a')) u at copy
    rw [replaceOutput] at copy
    obtain ⟨v,hv,again⟩ := ih s.stop (s.bits.reverse++a')
    let rest := codeWord (s.start-pos).bits++(codeWord s.bits++rem)
    have popped : Function.update (ready (encode width tail pos (s::ss)) acc) .input rest = ready rest acc :=
      replaceInput ..
    have begin : ready (encode width tail pos (s::ss)) acc .input = true::rest := by simp [encode,rem,rest,List.append_assoc,ready,bank]
    have loop := ExactQuantumFactoring.BitStackProgram.Runs.loop_true (p:=last) begin (popped.symm ▸ ExactQuantumFactoring.BitStackProgram.Runs.seq r copy) again
    refine ⟨v+(u+c)+1,by dsimp only [cost]; omega,?_⟩
    simpa only [scan,live,expand,List.reverse_append,List.reverse_replicate,List.append_assoc,a'] using loop

end RoutingISA.SparseExterior.Private

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACompactBatchScan

/-! # Native batch scan over all compact cell inputs

The scan executes one physical seed writer and one physical packer per cell. Its tick
allowance sums the actual per-row payload and external lengths, including the loop guard.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactBatch

open VPVNP.BurstRAM Finset

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {table count : ℕ}

private theorem setup_run (s : Bank w) (m : Memory w) (five : 5 < 2^w)
    (width : (s 2).val = w) (base : (s 32).val = table) (len : (s 33).val = count) :
    ∃ es t, Runs pub macros setup s m es t m ∧ traceCost es ≤ setup.slots ∧ Ready table count 0 t := by
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    change 1 < 2^w ∧ 0 < 2^w ∧ 5 < 2^w
    exact ⟨by omega, Nat.two_pow_pos _, five⟩
  obtain ⟨es,t,r,c,he⟩ := setup.runReadOnly pub macros m s safe
  refine ⟨es,t,r,c,?_⟩
  change readings t 39 = 1 ∧ readings t 2 = w ∧ readings t 32 = table ∧
    readings t 33 = count ∧ readings t 34 = 0 ∧ readings t 35 = 5
  rw [he]
  simp (config := {decide := true}) [setup,Code.block,Code.evalNat,readings,width,base,len]

private theorem loop_run (m : Memory w) (tasks : ℕ → Task) (hw : 0 < w)
    (space : table+5*count ≤ 2^w) (rows : ∀ i < count,
      (tasks i).Stored (written m tasks i) table i ∧ (tasks i).Input (written m tasks i) ∧ (tasks i).Fits w)
    (i : ℕ) (le : i ≤ count) (s : Bank w) (h : Ready table count i s) :
    ∃ es t, Runs pub macros (.whileLt 34 33 body) s (written m tasks i) es t (written m tasks count) ∧
      traceCost es ≤ (∑ j ∈ Ico i count, ((tasks j).cost+1))+1 ∧ Ready table count count t := by
  by_cases last : i = count
  · subst i
    have guard : ¬ s 34 < s 33 := show ¬ (s 34).val < (s 33).val by rw [h.2.2.2.1,h.2.2.2.2.1]; omega
    exact ⟨_,s,Runs.whileDone guard,by change 1 ≤ _; omega,h⟩
  · have lt : i < count := by omega
    have guard : s 34 < s 33 := show (s 34).val < (s 33).val by rw [h.2.2.2.1,h.2.2.2.2.1]; exact lt
    obtain ⟨stored,input,fit⟩ := rows i lt
    obtain ⟨xs,u,first,c₁,ready⟩ := body_run (pub := pub) (macros := macros)
      (tasks i) s (written m tasks i) hw h lt space stored input fit
    obtain ⟨ys,t,rest,c₂,done⟩ := loop_run m tasks hw space rows (i+1) lt u ready
    refine ⟨_,t,Runs.whileStep guard first rest,?_,done⟩
    change 1+traceCost (xs++ys) ≤ _
    rw [show traceCost (xs++ys) = traceCost xs + traceCost ys from VPVNP.RAMBuckets.cost_append ..,
      Finset.sum_eq_sum_Ico_succ_bot lt]
    omega
termination_by count-i

/-- Execute all public descriptor rows, producing the exact accumulated word memory and
paying the sum of the actual task lengths. The team index and public frame are not needed
by this preparation phase. -/
theorem scan_run (s : Bank w) (m : Memory w) (tasks : ℕ → Task) (five : 5 < 2^w)
    (width : (s 2).val = w) (base : (s 32).val = table) (len : (s 33).val = count)
    (space : table+5*count ≤ 2^w)
    (rows : ∀ i < count, (tasks i).Stored (written m tasks i) table i ∧
      (tasks i).Input (written m tasks i) ∧ (tasks i).Fits w) :
    ∃ es t, Runs pub macros scan s m es t (written m tasks count) ∧
      traceCost es ≤ setup.slots+(∑ i ∈ range count, ((tasks i).cost+1))+1 ∧ Ready table count count t := by
  have hw : 0 < w := by
    cases w with
    | zero => contradiction
    | succ w => exact Nat.succ_pos _
  obtain ⟨xs,u,first,c₁,ready⟩ := setup_run (pub := pub) (macros := macros) s m five width base len
  obtain ⟨ys,t,rest,c₂,done⟩ := loop_run m tasks hw space rows 0 (Nat.zero_le _) u ready
  refine ⟨_,t,first.seq rest,?_,done⟩
  rw [show traceCost (xs++ys) = traceCost xs + traceCost ys from VPVNP.RAMBuckets.cost_append ..]
  simp only [Nat.Ico_zero_eq_range] at c₂
  omega

end RoutingISA.CompactBatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellTableTermEmit

/-! # Printing Boolean lists and filtered one-copy tables

A table's selected row list carries the original binary row numbers. The
temporary depth in the Boolean disjunction instead counts already retained
operands. This distinction is observable in the exact descriptor bytes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring ExactQuantumFactoring.BitStackProgram
open ExactQuantumFactoring.BitStackProgram.Procedure (boolCode)

variable {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}

/-- Supply a binary ordinal and fetch the named entry from its original typed list. -/
private noncomputable def withEntry (b : β) {items : α → List β}
    (hl : Procedure ea (listCode eb) items) :
    Procedure (prodCode ea Nat.bits) (prodCode ea eb)
      (fun x => (x.1, ((items x.1).drop x.2).headD b)) := by
  let env := Procedure.first ea Nat.bits
  let i := Procedure.second ea Nat.bits
  exact env.pair ((Procedure.listGet eb b).comp (i.pair (hl.comp env)))

/-- Emit a conjunction over the entries of an explicitly supplied typed list. -/
noncomputable def allList (b : β) {items : α → List β} {t : α → β → Term}
    (hl : Procedure ea (listCode eb) items)
    (ht : Boolean (prodCode ea eb) (fun z => t z.1 z.2)) :
    Boolean ea (fun x => Term.all ((items x).map (t x))) := by
  let q := allRange (t := fun x i => t x (((items x).drop i).headD b))
    ((NativeAIG.Emission.listUnaryLength eb b).comp hl) (preBool ht (withEntry b hl))
  exact q.congrFun (fun x => congrArg (fun l => CellMacro.Generator.serialized 8
    ((Term.all) l |>.emit x.2)) (map_range_getD (items x.1) b (t x.1)))

/-- Emit a disjunction over the entries of an explicitly supplied typed list. -/
noncomputable def anyList (b : β) {items : α → List β} {t : α → β → Term}
    (hl : Procedure ea (listCode eb) items)
    (ht : Boolean (prodCode ea eb) (fun z => t z.1 z.2)) :
    Boolean ea (fun x => Term.any ((items x).map (t x))) := by
  let q := anyRange (t := fun x i => t x (((items x).drop i).headD b))
    ((NativeAIG.Emission.listUnaryLength eb b).comp hl) (preBool ht (withEntry b hl))
  exact q.congrFun (fun x => congrArg (fun l => CellMacro.Generator.serialized 8
    ((Term.any) l |>.emit x.2)) (map_range_getD (items x.1) b (t x.1)))

/-- Emit a test of a little-endian word whose addresses are given by explicit
wire entries, in their actual list order. -/
noncomputable def wordIsList (b : β) {items : α → List β} {a : α → β → NatExpr} {j : α → ℕ}
    (hl : Procedure ea (listCode eb) items) (hj : Procedure ea Nat.bits j)
    (ha : Address (prodCode ea eb) (fun z => a z.1 z.2)) :
    Boolean ea (fun x => wordIs ((items x).map (a x)) (j x)) := by
  let q := wordIsRange (a := fun x i => a x (((items x).drop i).headD b))
    ((NativeAIG.Emission.listUnaryLength eb b).comp hl) hj (preAddr ha (withEntry b hl))
  exact q.congrFun (fun x => congrArg (fun l => CellMacro.Generator.serialized 8
    ((fun l => wordIs l (j x.1)) l |>.emit x.2)) (map_range_getD (items x.1) b (a x.1)))

private def selected {γ : Type} (test : γ → Bool) (rows : List γ) : List ℕ :=
  rows.zipIdx.filterMap fun r => if test r.1 then some r.2 else none

private theorem selected_eq (test : γ → Bool) (rows : List γ) :
    (rows.mapIdx (fun i v => if test v then [i] else [])).flatten = selected test rows := by
  rw [List.mapIdx_eq_zipIdx_map,selected,List.filterMap_eq_flatMap_toList,List.flatMap_def]
  congr 1
  apply List.map_congr_left
  rintro ⟨v,i⟩ _
  change (if test v then [i] else []) = (if test v then some i else none).toList
  cases test v <;> rfl

private noncomputable def selectedRows (c : γ) {rows : α → List γ} {test : α → γ → Bool}
    (hr : Procedure ea (listCode ec) rows)
    (ht : Procedure (prodCode ea ec) boolCode (fun z => test z.1 z.2)) :
    Procedure ea (listCode Nat.bits) (fun x => selected (test x) (rows x)) := by
  let context := prodCode ea (prodCode Nat.bits ec)
  let arg := Procedure.first ea (prodCode Nat.bits ec)
  let entry := Procedure.second ea (prodCode Nat.bits ec)
  let i := (Procedure.first Nat.bits ec).comp entry
  let v := (Procedure.second Nat.bits ec).comp entry
  let nil := Procedure.constant context (listCode Nat.bits) []
  let one := (Procedure.listCons Nat.bits).comp (i.pair nil)
  let item := Procedure.conditional (ht.comp (arg.pair v)) one nil
  let chunks := (Procedure.listMapIdxWith (f := fun x i v => if test x v then [i] else [])
    c [] item).comp ((Procedure.identity ea).pair hr)
  exact ((Procedure.listFlatten Nat.bits 0).comp chunks).congrFun
    (fun x => selected_eq (test x) (rows x))

/-- Print the source's complete row test, including its original row numbers,
filter predicate, binary word comparison, and left-to-right retained order. -/
noncomputable def rowTestList (defaultWire : β) (defaultRow : γ)
    {ws : α → List β} {rs : α → List γ} {addr : α → β → NatExpr} {test : α → γ → Bool}
    (hw : Procedure ea (listCode eb) ws) (hr : Procedure ea (listCode ec) rs)
    (ha : Address (prodCode ea eb) (fun z => addr z.1 z.2))
    (ht : Procedure (prodCode ea ec) boolCode (fun z => test z.1 z.2)) :
    Boolean ea (fun x => rowTest ((ws x).map (addr x)) (test x) (rs x)) := by
  let env := Procedure.first ea Nat.bits
  let j := Procedure.second ea Nat.bits
  let data := Procedure.first (prodCode ea Nat.bits) eb
  let wire := Procedure.second (prodCode ea Nat.bits) eb
  let lanes := preAddr ha ((env.comp data).pair wire)
  let testRow := wordIsList (a := fun (x : α × ℕ) b => addr x.1 b) defaultWire (hw.comp env) j lanes
  let code := anyList (t := fun (x : α) j => wordIs ((ws x).map (addr x)) j)
    0 (selectedRows defaultRow hr ht) testRow
  refine code.congrFun ?_
  intro x
  apply congrArg (fun ts => CellMacro.Generator.serialized 8 ((Term.any ts).emit x.2))
  rw [selected, List.map_filterMap]
  apply congrArg (fun f => (rs x.1).zipIdx.filterMap f)
  funext r
  cases test x.1 r.1 <;> rfl

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellProfileEmitRows

/-! # Private serializers for selector, histogram, and route checks

These procedures build the original compact command descriptors, including the
lexical copy/candidate/lane addresses. Binary copy counts and route widths are
stored as loop bounds in the generated program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

variable {α : Type} {ea : α → List Bool}

/-- Compute the size of all profile flag tables from binary copy and term counts. -/
noncomputable def profileAux {c n : α → ℕ} (hc : Procedure ea Nat.bits c) (hn : Procedure ea Nat.bits n) :
    Procedure ea Nat.bits (fun x => Profile.auxSize (c x) (n x)) :=
  Procedure.binaryMul.comp (hn.pair (Procedure.binaryMul.comp ((prefixSucc hc).pair (prefixSucc hc))))

/-- Compute the physical first slot of the table for one selected term. -/
noncomputable def profileTermBase {base c t : α → ℕ}
    (hb : Procedure ea Nat.bits base) (hc : Procedure ea Nat.bits c) (ht : Procedure ea Nat.bits t) :
    Procedure ea Nat.bits (fun x => Profile.termBase (base x) (c x) (t x)) :=
  Procedure.binaryAdd.comp (hb.pair (profileAux hc ht))

/-- Print the comparison between a dynamically supplied term and all selector bits of one copy. -/
noncomputable def profileSelect {off w t : α → ℕ} {p : α → Port} {i : α → NatExpr}
    (ho : Procedure ea Nat.bits off) (hp : Procedure ea Typed.port p) (hw : Procedure ea unaryCode w)
    (ht : Procedure ea Nat.bits t) (hi : Address ea i) :
    Boolean ea (fun x => Profile.selectTerm (off x) (p x) (w x) (t x) (i x)) := by
  let pull := Procedure.first ea Nat.bits
  exact wordIsRange (a := fun x k => Profile.portExpr (off x) (p x) (i x) (.lit k)) hw ht
    (shiftedPortAddr (ho.comp pull) (hp.comp pull) (preAddr hi pull) (litAddr (Procedure.second ea Nat.bits)))

/-- Serialize the single bounded-loop body checking each copy's selector range. -/
noncomputable def profileRange {off c w n : α → ℕ} {p : α → Port}
    (ho : Procedure ea Nat.bits off) (hc : Procedure ea Nat.bits c) (hp : Procedure ea Typed.port p)
    (hw : Procedure ea unaryCode w) (hn : Procedure ea unaryCode n) :
    Statement ea (fun x => Profile.rangeGen (off x) (c x) (p x) (w x) (n x)) := by
  let pull := Procedure.first ea Nat.bits
  let ht := Procedure.second ea Nat.bits
  let body := profileSelect (ho.comp pull) (hp.comp pull) (hw.comp pull) ht (constAddr (prodCode ea Nat.bits) (.index 0))
  exact loopStmt (litAddr hc) (guardBool (anyRange (t := fun x t => Profile.selectTerm (off x) (p x) (w x) t (.index 0)) hn body))

/-- Generate one term's prefix table and its final advertised-count check, including
the failing branch for an advertised count larger than the number of copies. -/
noncomputable def profileTerm {base off c w t adv : α → ℕ} {p : α → Port}
    (hb : Procedure ea Nat.bits base) (ho : Procedure ea Nat.bits off) (hc : Procedure ea Nat.bits c)
    (hp : Procedure ea Typed.port p) (hw : Procedure ea unaryCode w)
    (ht : Procedure ea Nat.bits t) (hadv : Procedure ea Nat.bits adv) :
    Statement ea (fun x => Profile.termGen (base x) (off x) (c x) (p x) (w x) (t x) (adv x)) := by
  let origin := profileTermBase hb hc ht
  let matched := profileSelect ho hp hw ht (constAddr ea (.index 1))
  have hm : Boolean ea (fun x => (Profile.selectTerm (off x) (p x) (w x) (t x) (.index 0)).weaken) :=
    matched.congrFun (fun x => congrArg (fun a : Term => CellMacro.Generator.serialized 8 (a.emit x.2))
      (Profile.weaken_selectTerm (off x.1) (p x.1) (w x.1) (t x.1) (.index 0)).symm)
  let table := prefixGenerator (m := fun x => Profile.selectTerm (off x) (p x) (w x) (t x)) origin hc hc hm
  let test := Procedure.binaryLe.comp (hadv.pair hc)
  let yes := guardBool (prefixFlag origin hc (litAddr hc) (litAddr hadv))
  let no := constStmt ea (Term.lit false).guard
  let finish := Procedure.conditional test yes no
  apply seqStmt table
  apply finish.congrFun
  intro x
  by_cases h : adv x ≤ c x <;> simp [h]

/-- Emit the triple-loop routing check for one supplied destination, preserving
the rank from the strictly earlier prefix and both original port strides. -/
noncomputable def profileRoute {base off c w n : α → ℕ} {p : α → Port} {r : α → Route}
    (hb : Procedure ea Nat.bits base) (ho : Procedure ea Nat.bits off) (hc : Procedure ea Nat.bits c)
    (hp : Procedure ea Typed.port p) (hw : Procedure ea unaryCode w)
    (hn : Procedure ea Nat.bits n) (hr : Procedure ea Typed.route r) :
    Statement ea (fun x => Profile.routeGen (base x) (off x) (c x) (p x) (w x) (n x) (r x)) := by
  let fields := ProfileData.routeFields.comp hr
  let term := (Procedure.first ..).comp fields
  let rest := (Procedure.second ..).comp fields
  let lanes := (Procedure.first ..).comp rest
  let ports := (Procedure.second ..).comp rest
  let original := (Procedure.first ..).comp ports
  let compact := (Procedure.second ..).comp ports
  let i := constAddr ea (.index 2)
  let k := constAddr ea (.index 1)
  let lane := constAddr ea (.index 0)
  let enabled := andBool (profileSelect ho hp hw term i) (prefixFlag (profileTermBase hb hc term) hc i k)
  let same := equalBool (wireBool (shiftedPortAddr ho original i lane)) (wireBool (shiftedPortAddr ho compact k lane))
  let oneLane := guardBool (orBool (notBool enabled) same)
  let range := guardBool (literalBool (Procedure.binaryLt.comp (term.pair hn)))
  exact seqStmt range (loopStmt (litAddr hc) (loopStmt (litAddr (prefixSucc hc)) (loopStmt (litAddr lanes) oneLane)))

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellBoxResolutionMeter

/-! # Physical clock for compact box reference resolution and prefix sums -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0198 (resolve resolveP blocks_eq)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0206 (weights oneWeight sumBinary takeWeights)

set_option maxRecDepth 35000
set_option maxHeartbeats 5000000

/-- The source directory and its resolved one-copy descriptors are the largest words
handled by the compact reference and prefix computations. -/
def blockSpan (D : Directory) := (Typed.directory D).length + (listCode blockCode D.blocks).length

private theorem refs_le (rs : List Record) :
    (listCode refCode (rs.flatMap refOf)).length ≤ (recordsCode rs).length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r <;> simp only [List.flatMap_cons,refOf,List.nil_append,List.singleton_append,
      listCode_length_cons,recordsCode] at ih ⊢
    all_goals try omega
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons]
    change 2*(refCode _).length+2+_ ≤ 2*((refCode _).length+1+1+1)+2+_
    omega

private theorem weight_length (b : BoxBlock) : (b.copies*b.factors.length).bits.length ≤ (blockCode b).length := by
  have h := bits_length_mul b.copies b.factors.length
  have hs : b.factors.length.bits.length ≤ b.factors.length := by
    rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hl := list_length_le_code Typed.factor b.factors
  simp only [blockCode,prodCode,pairBits_length]
  omega

private theorem weights_le (bs : List BoxBlock) :
    (Typed.naturals (bs.map fun b => b.copies*b.factors.length)).length ≤ (listCode blockCode bs).length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have := weight_length b
    simp only [Typed.naturals,List.map_cons,listCode_length_cons] at ih ⊢
    omega

/-- Every actual compact lookup is bounded by degree thirty in the original and resolved
word lengths. This includes repeated references to one private box. -/
theorem measured_getBlocks : Procedure.Measured blockSpan 30 getBlocks id := by
  unfold getBlocks
  rw [Procedure.Measured.congrFun]
  apply Procedure.Measured.comp
  · apply Procedure.Measured.pair
    · exact Procedure.Measured.of_degree _ 30 (by decide) _ _ (by cqf_degree) (H := 1)
        (by simp [blockSpan])
    · exact Procedure.Measured.of_degree _ 30 (by decide) _ _ (by cqf_degree) (H := 1)
        (by simp [blockSpan])
  · apply Procedure.Measured.enlarge (e:=30) (d:=10) _ (by decide)
    apply Procedure.measured_listMapWith (H:=2) (K:=resolveP.bound.eval 1*2^9)
    · intro D
      have h := refs_le D.records
      change (prodCode boxesCode (listCode refCode) (D.boxes,D.records.flatMap refOf)).length+
          (listCode blockCode ((D.records.flatMap refOf).map (resolve D.boxes))).length+1 ≤ _
      rw [blocks_eq]
      simp only [Typed.directory,blockSpan,prodCode,pairBits_length,recordsCode,boxesCode] at h ⊢
      omega
    · intro D b hb
      change b ∈ D.records.flatMap refOf at hb
      have h := code_le_of_mem refCode hb
      have hr := refs_le D.records
      have hlen : (prodCode boxesCode refCode (D.boxes,b)).length+1 ≤ 2*(blockSpan D+1) := by
        simp only [blockSpan,Typed.directory,prodCode,pairBits_length,boxesCode,recordsCode] at hr ⊢
        simp only [refCode,prodCode,pairBits_length] at h hr
        omega
      have hc := resolveP.cost_pow (D.boxes,b) (d:=9) (by cqf_degree)
      exact hc.trans (by simpa only [Nat.mul_pow,Nat.mul_assoc] using
        Nat.mul_le_mul_left (resolveP.bound.eval 1) (Nat.pow_le_pow_left hlen 9))

private theorem measured_oneWeight :
    Procedure.Measured (fun x => (prodCode emptyCode blockCode x).length) 9 oneWeight id := by
  unfold oneWeight
  apply Procedure.Measured.comp
  · exact Procedure.Measured.of_degree _ 9 (by decide) _ _ (by cqf_degree) (H := 1) (by simp)
  · apply Procedure.Measured.reparam measured_blockMultiplicity _ (H:=1)
    intro x
    simp only [prodCode,pairBits_length,id_eq,Nat.one_mul]
    omega

private theorem measured_weights : Procedure.Measured blockSpan 30 weights id := by
  unfold weights
  apply Procedure.Measured.comp
  · apply Procedure.Measured.pair
    · exact Procedure.Measured.of_degree _ 30 (by decide) _ _ (by cqf_degree) (H:=1)
        (by simp [blockSpan])
    · exact measured_getBlocks
  · obtain ⟨K,hK⟩ := measured_oneWeight
    apply Procedure.Measured.enlarge (e:=30) (d:=10) _ (by decide)
    apply Procedure.measured_listMapWith (H:=3) (K:=K*2^9)
    · intro D
      have h := weights_le D.blocks
      change (prodCode emptyCode (listCode blockCode) ((),D.blocks)).length+
          (Typed.naturals (D.blocks.map fun b => b.copies*b.factors.length)).length+1 ≤ _
      simp only [blockSpan,prodCode,pairBits_length,emptyCode,List.length_nil]
      omega
    · intro D b hb
      change b ∈ D.blocks at hb
      have := code_le_of_mem blockCode hb
      have hsize : (prodCode emptyCode blockCode ((),b)).length+1 ≤ 2*(blockSpan D+1) := by
        simp only [blockSpan,prodCode,pairBits_length,emptyCode,List.length_nil]
        omega
      exact ((Procedure.cost_le_meter oneWeight ((),b)).trans (hK ((),b))).trans (by
        simpa only [Nat.mul_pow,Nat.mul_assoc] using Nat.mul_le_mul_left K (Nat.pow_le_pow_left hsize 9))

/-- The actual binary subtotal computation has a uniform operational bound, including
its compact source resolution and the computation of every original multiplicity. -/
theorem measured_getVisitCount : Procedure.Measured blockSpan 30 getVisitCount id := by
  unfold getVisitCount
  apply Procedure.Measured.comp _ _ _ measured_weights
  apply Procedure.Measured.enlarge (d:=9) _ (by decide)
  apply Procedure.Measured.reparam measured_sumBinary _ (H:=1)
  intro D
  have := weights_le D.blocks
  simp only [blockSpan,id_eq,Nat.one_mul]
  omega

/-- Prefix computations are charged on the actual resolved directory and binary index,
even if the requested index is beyond the number of physical descriptors. -/
theorem measured_getBlockStart : Procedure.Measured (fun x => blockSpan x.1 + x.2.bits.length)
    30 getBlockStart id := by
  let s := fun x : Directory × ℕ => blockSpan x.1 + x.2.bits.length
  let d := Procedure.first Typed.directory Nat.bits
  let i := Procedure.second Typed.directory Nat.bits
  let w := weights.comp d
  have hd : Procedure.Measured s 30 d id := Procedure.Measured.of_degree _ _ (by decide)
    _ _ (by cqf_degree) (H:=3) (by intro x; simp only [s,blockSpan,id_eq,prodCode,pairBits_length]; omega)
  have hi : Procedure.Measured s 30 i id := Procedure.Measured.of_degree _ _ (by decide)
    _ _ (by cqf_degree) (H:=3) (by intro x; simp only [s,blockSpan,id_eq,prodCode,pairBits_length]; omega)
  have hw : Procedure.Measured s 30 w id := by
    apply Procedure.Measured.comp _ _ _ hd
    exact Procedure.Measured.reparam measured_weights _ (H:=1) (by simp [s])
  have hk : Procedure.Measured s 30 (takeWeights.comp (w.pair i)) id := by
    apply Procedure.Measured.comp _ _ _ (Procedure.Measured.pair _ _ _ hw hi)
    apply Procedure.Measured.enlarge (d:=9) _ (by decide)
    apply Procedure.Measured.reparam measured_takeWeights _ (H:=3)
    intro x
    have := weights_le x.1.blocks
    simp only [s,blockSpan,prodCode,pairBits_length,id_eq,Function.comp_apply]
    omega
  unfold getBlockStart
  rw [Procedure.Measured.congrFun]
  apply Procedure.Measured.comp _ _ _ hk
  apply Procedure.Measured.enlarge (d:=9) _ (by decide)
  apply Procedure.Measured.reparam measured_sumBinary _ (H:=1)
  intro x
  have h := listCode_length_take_le Nat.bits x.2 (x.1.blocks.map fun b => b.copies*b.factors.length)
  have h' := weights_le x.1.blocks
  simp only [s,blockSpan,id_eq,Function.comp_apply,Nat.one_mul,Typed.naturals] at h' ⊢
  omega

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellEmitSequenceCost

/-! # Indexed command sequences on the actual native compiler -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram ExactQuantumFactoring.BitStackProgram.Procedure

/-- A sequence printer invokes its actual row printer once per stored row. Only the
compact printed word of each row is retained, before their final concatenation. -/
theorem meter_sequenceMapIdx {A B : Type} (ea : A → List Bool) (eb : B → List Bool) (d : B) :
    ∃ K : ℕ, ∀ {rows : A → List B} {f : A → ℕ → B → Stmt}
      (hl : Procedure ea (listCode eb) rows)
      (hf : Statement (prodCode ea (prodCode Nat.bits eb)) (fun z => f z.1 z.2.1 z.2.2))
      (x : A) {L C : ℕ},
      (∀ i : Fin (rows x).length, (CellMacro.Generator.serialized 8 (f x i (rows x)[i])).length ≤ L) →
      (∀ i : Fin (rows x).length, hf.cost (x,i.val,(rows x)[i]) ≤ C) →
      (sequenceMapIdx d hl hf).meter x ≤ K*(hl.meter x+((rows x).length+1)*
        (C+((prodCode ea (listCode eb) (x,rows x)).length+1)^9+
        (tabSpan (prodCode ea (listCode eb)) (rows x).length (x,rows x) L)^2+1)) := by
  obtain ⟨K,hK⟩ := meter_flatMapIdxList ea eb d
  refine ⟨K,?_⟩
  intro rows f hl hf x L C hL hC
  unfold sequenceMapIdx
  rw [meter_congrFun]
  exact hK (f:=fun x i b => CellMacro.Generator.serialized 8 (f x i b)) hl hf x hL hC

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryBroadcastRAM

/-! # Reading the dependent outer pack history from the native header copy

The first copied word is the evaluation mode. The reserved profile word begins
one address later, before the declarations and subtotal claims. The physical
bits include the forced zero suffix of the profile reservation. The public
profile equivalence decodes them to the original dependent history index and
its represented final state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.BurstRAM VPVNP.VerifierNetwork Packing TeamContraction JointHeader
open DiagonalResidueRAM (word word_val)
open RoutingISA (readings)

variable {R d w reserve : ℕ}

/-- Read the first auxiliary field of the evaluation header from the actual RAM. -/
def profileRAM (m : Memory w) (base : ℕ) (i : Fin reserve) : Bool :=
  decide ((m (base+1+i.val)).val = 1)

/-- The profile precedes every declaration and subtotal word. The returned machine word
is exactly the Boolean field bit at the specified offset, also when the machine width is zero. -/
theorem profile_word_at {m : Memory w} {base tallyBits : ℕ} (profile : Fin reserve → Bool)
    (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (evaluation (List.ofFn profile ++ declarations) tallyBits claims))
    (i : Fin reserve) : m (base+1+i.val) = word w (profile i).toNat := by
  have tail := FlatAt.right (xs := [true])
    (ys := (List.ofFn profile ++ declarations) ++ (DiagonalTallyRAM.broadcast tallyBits claims).flatten) copy
  have bank : FlatAt m (base+1) (List.ofFn profile) := tail.left.left
  have hi : i.val < (List.ofFn profile).length := by simp
  have h := bank ⟨i.val,hi⟩
  change m (base+1+i.val) = word w (List.ofFn profile)[i.val].toNat at h
  simpa only [List.getElem_ofFn] using h

/-- Optional zero padding of the common physical header leaves each profile read at
the same absolute address. -/
theorem profile_word_at_padded {m : Memory w} {base tallyBits extra : ℕ} (profile : Fin reserve → Bool)
    (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (padded (evaluation (List.ofFn profile ++ declarations) tallyBits claims) extra))
    (i : Fin reserve) : m (base+1+i.val) = word w (profile i).toNat :=
  profile_word_at profile declarations claims copy.left i

/-- At positive width, the natural readings of every copied profile bit are precisely zero or one. -/
theorem profile_reading_at {m : Memory w} {base tallyBits extra : ℕ} (hw : 0 < w)
    (profile : Fin reserve → Bool) (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (padded (evaluation (List.ofFn profile ++ declarations) tallyBits claims) extra))
    (i : Fin reserve) : readings m (base+1+i.val) = (profile i).toNat := by
  change (m _).val = _
  rw [profile_word_at_padded profile declarations claims copy, word_val _ _
    ((Bool.toNat_lt _).trans_le (Nat.one_lt_two_pow hw.ne'))]

/-- Decode the whole fixed-width bank directly from RAM, before consuming declarations
and tally bits. -/
theorem profileRAM_eq_of_copy {m : Memory w} {base tallyBits extra : ℕ} (hw : 0 < w)
    (profile : Fin reserve → Bool) (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (padded (evaluation (List.ofFn profile ++ declarations) tallyBits claims) extra)) :
    profileRAM m base = profile := by
  funext i
  change decide (readings m (base+1+i.val) = 1) = profile i
  rw [profile_reading_at hw profile declarations claims copy i]
  cases profile i <;> rfl

/-- Reading the unpadded header gives the same entire profile bank. -/
theorem profileRAM_eq {m : Memory w} {base tallyBits : ℕ} (hw : 0 < w)
    (profile : Fin reserve → Bool) (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (evaluation (List.ofFn profile ++ declarations) tallyBits claims)) :
    profileRAM m base = profile :=
  profileRAM_eq_of_copy (extra := 0) hw profile declarations claims (by simpa [padded] using copy)

/-- A valid physical profile copy has the zero machine word at every unused
reserved position, independently of any subsequent declaration or claim. -/
theorem profileRAM_padding {α : Type*} {active : ℕ} (order : α ≃ Fin active) (fit : active ≤ reserve)
    (ok : (α → Bool) → Prop) {m : Memory w} {base tallyBits extra : ℕ}
    (profile : Fin reserve → Bool) (valid : validProfile order fit ok profile)
    (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (padded (evaluation (List.ofFn profile ++ declarations) tallyBits claims) extra))
    (i : Fin reserve) (hi : active ≤ i.val) : m (base+1+i.val) = 0 := by
  rw [profile_word_at_padded profile declarations claims copy i,valid.2 i hi]
  rfl

/-- Removing the reserved zero suffix from a broadcast word restores all the bits
of the checked encoder, including encoders whose states carry capacity proofs. -/
theorem readProfile_of_broadcast {I α : Type*} {active : ℕ} (order : α ≃ Fin active)
    (fit : active ≤ reserve) (ok : (α → Bool) → Prop) (checked : I ≃ {g // ok g}) (q : I) :
    readProfile order fit ((acceptedBroadcastOfEquiv order fit ok checked) q).val = (checked q).val := by
  change readProfile order fit (paddedProfile order (checked q).val) = _
  funext i
  simp [readProfile,paddedProfile]

/-- Exact physical readback for any checked outer profile equivalence. The recovered active
bits are the actual encoder output, and its inverse on the full padded bank recovers the index. -/
theorem decodeBroadcastOfEquiv_of_copy {I α : Type*} {active : ℕ} (order : α ≃ Fin active)
    (fit : active ≤ reserve) (ok : (α → Bool) → Prop) (checked : I ≃ {g // ok g}) (q : I)
    {m : Memory w} {base tallyBits extra : ℕ} (hw : 0 < w)
    (declarations : List Bool) (claims : Fin R → Fin d → ℕ) :
    let E := acceptedBroadcastOfEquiv order fit ok checked
    FlatAt m base (padded (evaluation (List.ofFn (E q).val ++ declarations) tallyBits claims) extra) →
    (∃ passed, E.symm ⟨profileRAM m base,passed⟩ = q) ∧
      readProfile order fit (profileRAM m base) = (checked q).val := by
  intro E copy
  have h := profileRAM_eq_of_copy hw (E q).val declarations claims copy
  refine ⟨⟨h ▸ (E q).property, E.injective ((E.apply_symm_apply _).trans (Subtype.ext h))⟩,?_⟩
  rw [h]
  exact readProfile_of_broadcast order fit ok checked q

variable {K T : ℕ} {A : ℕ → Type*} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
  {σ : Type*} [Fintype σ]
  (bottom : A 0) (epoch : ∀ j, (Fin K → A j) → ProfileSum (A (j+1)))
  (C : Codec (outerSystem T epoch) G) (rep : Represents A W) (step : Steps K T W G)
  (correct : LocalCorrect C rep step) (f : Frame σ (W 0)) (x : σ → Bool) (hx : rep 0 (f.eval x) bottom)
  (width : ℕ → ℕ) (order : ∀ j, G j ≃ Fin (width j)) (fit : broadcastWidth K width T ≤ reserve)

/-- The output state computed from a decoded physical profile represents exactly the
corresponding term of the dependent pack history. This also applies to factory histories,
whose term contains the physical pack and its routes. -/
theorem acceptedOuterBroadcast_state (q : (packHistory bottom epoch T).Index) :
    let bank := acceptedOuterBroadcast bottom epoch C rep step correct f x hx width order fit q
    rep T (output step T le_rfl (repeatLeaf K f T) x (readProfile (broadcastOrder K width order T) fit bank.val))
      ((packHistory bottom epoch T).term q) := by
  intro bank
  let Q := outerEquiv bottom epoch T (le_refl T)
  let idx := Q.symm q
  let code := encode C T (le_refl T) (repeatLeaf K bottom T) idx
  have read : readProfile (broadcastOrder K width order T) fit bank.val = code := by
    change readProfile (broadcastOrder K width order T) fit (paddedProfile (broadcastOrder K width order T) code) = code
    funext i
    simp [readProfile,paddedProfile]
  have hl (n : ℕ) : LeafState rep x n (repeatLeaf K bottom n) (repeatLeaf K f n) := by
    induction n with
    | zero => exact hx
    | succ n ih => exact fun _ => ih
  have hs := (semantics C rep step correct T le_rfl _ _ x (hl T) code).2 idx rfl
  rw [read]
  have finalState := outerEquiv_state bottom epoch T (le_refl T) idx
  change (packHistory bottom epoch T).term (Q idx) = _ at finalState
  rw [show Q idx = q from Q.apply_symm_apply q] at finalState
  exact finalState.symm ▸ hs

/-- Decoding from a valid physical RAM word recovers the unique history and its represented
final state. Distinct histories are distinguished even when their final packs agree. -/
theorem decodeOuterRAM {m : Memory w} {base : ℕ}
    (passed : validProfile (broadcastOrder K width order T) fit
      (fun g => flag step T le_rfl (repeatLeaf K f T) x g = true) (profileRAM m base)) :
    let E := acceptedOuterBroadcast bottom epoch C rep step correct f x hx width order fit
    let q := E.symm ⟨profileRAM m base,passed⟩
    (∃! i, (E i).val = profileRAM m base) ∧
      rep T (output step T le_rfl (repeatLeaf K f T) x
        (readProfile (broadcastOrder K width order T) fit (profileRAM m base)))
        ((packHistory bottom epoch T).term q) := by
  intro E q
  have eqv : E q = ⟨profileRAM m base,passed⟩ := E.apply_symm_apply _
  refine ⟨⟨q,congrArg Subtype.val eqv,fun i hi => E.injective (Subtype.ext (hi.trans (congrArg Subtype.val eqv).symm))⟩,?_⟩
  have state := acceptedOuterBroadcast_state bottom epoch C rep step correct f x hx width order fit q
  change rep T (output step T le_rfl (repeatLeaf K f T) x
    (readProfile (broadcastOrder K width order T) fit (E q).val)) ((packHistory bottom epoch T).term q) at state
  rwa [eqv] at state

/-- A genuine history written into the copied evaluation header decodes back to itself.
The subtotal bank, declaration bits and optional header padding may be arbitrary. -/
theorem decodeOuterRAM_of_copy {m : Memory w} {base tallyBits extra : ℕ} (hw : 0 < w)
    (q : (packHistory bottom epoch T).Index) (declarations : List Bool) (claims : Fin R → Fin d → ℕ) :
    let E := acceptedOuterBroadcast bottom epoch C rep step correct f x hx width order fit
    FlatAt m base (padded (evaluation (List.ofFn (E q).val ++ declarations) tallyBits claims) extra) →
    ∃ passed, E.symm ⟨profileRAM m base,passed⟩ = q := by
  intro E copy
  have h := profileRAM_eq_of_copy hw (E q).val declarations claims copy
  refine ⟨h ▸ (E q).property, ?_⟩
  apply E.injective
  exact (E.apply_symm_apply _).trans (Subtype.ext h)

/-- For the capacity-restricted factory encoder, accepted physical bits still
decode to the original unrestricted history index and its actual final routed pack. -/
theorem boundedOuterRAM_state (good : ∀ j, A j → Prop) (closed : Capacity.Closed (outerSystem T epoch) good)
    (leaf : {a // good 0 a}) (code : Codec (Capacity.restrict (outerSystem T epoch) good closed) G)
    (localOK : LocalCorrect code (fun j z a => rep j z a.val) step) (hLeaf : rep 0 (f.eval x) leaf.val)
    {m : Memory w} {base : ℕ} (passed : validProfile (broadcastOrder K width order T) fit
      (fun g => flag step T le_rfl (repeatLeaf K f T) x g = true) (profileRAM m base)) :
    let checked := acceptedOuterBounded epoch good closed leaf code rep step localOK f x hLeaf
    let E := acceptedBroadcastOfEquiv (broadcastOrder K width order T) fit _ checked
    let q := E.symm ⟨profileRAM m base,passed⟩
    rep T (output step T le_rfl (repeatLeaf K f T) x
      (readProfile (broadcastOrder K width order T) fit (profileRAM m base)))
      ((packHistory leaf.val epoch T).term q) := by
  intro checked E q
  have eqv : E q = ⟨profileRAM m base,passed⟩ := E.apply_symm_apply _
  have h := readProfile_of_broadcast (broadcastOrder K width order T) fit _ checked q
  change readProfile (broadcastOrder K width order T) fit (E q).val = (checked q).val at h
  rw [eqv] at h
  rw [h]
  exact acceptedOuterBounded_state epoch good closed leaf code rep step localOK f x hLeaf q

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicMotionBin

/-!
# Dispatching the selected whole-pack motion for each charged cable

A finite catalog index specifies the factor permutation and the Hecke words.
The common posttranslation remains a dynamic deck word. One Boolean frame
takes these inputs and reports the moved midpoint address and prepared bin.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicMovedBin

open Cover Cover.Frame Cover.AddressCircuit Hecke Epoch Crossing Framed PackMotions
open BorderVNP.StackFrame RationalHitting
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {q D n : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)

/-- Reading a finite motion index in addition to the relative segment type
and deck words still has a polynomial gate bound in the cover depth. -/
theorem motionBin_frames {M : Type*} [Fintype M] [DecidableEq M]
    (perm : M → Equiv.Perm (Cube D)) (word : M → ProductSample (lattice 1) elliptic (Cube D) n) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d →
      ∃ f : Frame (M ⊕ (↥B.types ⊕ (ProductSlots q (d+2*n) ⊕ ProductSlots q (d+2*n+2*n))))
        (ProductSlots q (d+2*n) ⊕ B.Bin), f.size ≤ C*(d+1)^k ∧
        ∀ (a : M) (t : B.types) (b : Cube D → gamma 1) (shift : Cube D → Deck (d+2*n)),
          f.eval (Sum.elim (fun j => decide (j=a)) (rowInput t (shift ∘ enum)
            (fun j => (sourceTile B t b (enum j) : Deck (d+2*n+2*n))))) =
          binWires B enum (sampleBin B t b (perm a) (word a) shift) := by
  choose C k H using fun a => movedBin_frames B enum (perm a) (word a)
  let A := Finset.univ.sup C
  let e := Finset.univ.sup k
  let l : TimeBound := TimeBound.variable + .const (2*n)
  let out : TimeBound := .const (90*q)*l + .const (Fintype.card B.Bin)
  let cost : TimeBound := 1 + .const (Fintype.card M*A)*TimeBound.variable^e +
    out * .const (4*Fintype.card M+1)
  obtain ⟨c,p,_,_,hc⟩ := cost.growth
  refine ⟨c,p,fun d hd => ?_⟩
  choose rows size sem using fun a => H a d hd
  obtain ⟨f,hf,he⟩ := catalogDispatch rows
  refine ⟨f, ?_, fun a t b shift => (he a _).trans (sem a t b shift)⟩
  have hrow (a : M) : (rows a).size ≤ A*(d+1)^e := (size a).trans
    (Nat.mul_le_mul (Finset.le_sup (Finset.mem_univ a)) (Nat.pow_le_pow_right (by omega)
      (Finset.le_sup (Finset.mem_univ a))))
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hrow a)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hout : Fintype.card (ProductSlots q (d+2*n) ⊕ B.Bin) = out.eval (d+1) := by
    simp [ProductSlots, Slots, OAI.Computability.BorderVNP.Cover.AddressCircuit.width, out, l, TimeBound.eval_add, TimeBound.eval_mul]
    ring
  have bound := hc (d+1) (by omega)
  simp only [cost,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,TimeBound.eval_pow,
    TimeBound.eval_numeral,TimeBound.eval_variable] at bound
  rw [hout] at hf
  apply hf.trans
  rw [Nat.mul_assoc] at bound
  exact (Nat.add_le_add_right (Nat.add_le_add_left hsum 1) _).trans bound

/-- A dynamic motion choice computes the exact geometric tag of the charged
edge, reading the source tile from its public endpoint row. -/
theorem activeMotionBin_frames {M : Type*} [Fintype M] [DecidableEq M]
    (perm : M → Equiv.Perm (Cube D)) (word : M → ProductSample (lattice 1) elliptic (Cube D) n) :
    ∃ C k : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d),
      ∃ f : Frame (M ⊕ (↥B.types ⊕ (ProductSlots q (d+2*n) ⊕ ProductSlots q (d+2*n+2*n))))
        (ProductSlots q (d+2*n) ⊕ B.Bin), f.size ≤ C*(d+1)^k ∧
        ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
          (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (w : Active input active)
          (a : M) (shift : Cube D → Deck (d+2*n)),
          ∃ z : (Cube D → Deck (d+2*n)) × B.Bin,
            B.tag (d := d+2*n) input active L.kind L.lift w.1 (perm a,word a,shift) w.2.val = some z ∧
            f.eval (Sum.elim (fun j => decide (j=a)) (rowInput (L.kind w) (shift ∘ enum)
              (fun j => addressAt _ (by omega) ((sites w.1 ((input w.1).layout.src w.2.val)) (enum j))))) =
              binWires B enum z := by
  obtain ⟨C,k,H⟩ := motionBin_frames B enum perm word
  refine ⟨C,k,fun d hd => ?_⟩
  obtain ⟨f,hs,he⟩ := H d hd
  refine ⟨f,hs,fun input active sites L w a shift =>
    ⟨sampleBin B (L.kind w) (L.lift w) (perm a) (word a) shift,
      sampleBin_eq_tag B input active L.kind L.lift w (perm a,word a,shift), ?_⟩⟩
  rw [label_source_address B enum input active sites L w]
  exact he _ _ _ _

end Shortening.PublicMovedBin

end BorderVNP
end Computability
end OAI

end
