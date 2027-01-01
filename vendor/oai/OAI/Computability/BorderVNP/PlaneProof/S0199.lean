module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0189
public import OAI.Computability.BorderVNP.PlaneProof.S0173
public import OAI.Computability.BorderVNP.PlaneProof.S0180
public import OAI.Computability.BorderVNP.PlaneProof.S0150
public import OAI.Computability.BorderVNP.PlaneProof.S0187
public import OAI.Computability.BorderVNP.PlaneProof.S0190
public import OAI.Computability.BorderVNP.PlaneProof.S0168
public import OAI.Computability.BorderVNP.PlaneProof.S0051
public import OAI.Computability.BorderVNP.PlaneProof.S0121
public import OAI.Computability.BorderVNP.PlaneProof.S0188
public import OAI.Computability.BorderVNP.PlaneProof.S0164

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellCQFTabulateCost

/-! # Pointwise cost of the native indexed table generator

The state contains the actual environment, unary loop index and accumulated
output list. We bound the lengths of those reached prefixes and charge the body
at each of the indices actually requested by the caller.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → ℕ → β}

/-- An upper bound on the environment, index and stored-prefix sizes. -/
def tabSpan (ea : α → List Bool) (n : ℕ) (a : α) (L : ℕ) :=
  (ea a).length+n+(n+1)*(L+1)+1

private theorem list_prefix {n L : ℕ} (a : α) (h : ∀ i < n, (eb (f a i)).length ≤ L) {i : ℕ} (hi : i ≤ n) :
    (listCode eb (((List.range i).map (f a)).reverse)).length ≤ 2*tabSpan ea n a L := by
  rw [listCode_length_rev]
  have hh := listCode_length_map_bound eb (f a) (List.range i) L
    (fun k hk => h k ((List.mem_range.mp hk).trans_le hi))
  rw [List.length_range] at hh
  have h' := Nat.mul_le_mul_right (L+1) hi
  dsimp [tabSpan]
  rw [Nat.succ_mul n (L+1)]
  rw [show 2*L+2=2*(L+1) by omega,Nat.mul_left_comm i 2] at hh
  omega

private theorem iterated (i : ℕ) (a : α) :
    (tabStep f)^[i] (0,a,[]) = (i,a,((List.range i).map (f a)).reverse) := by
  simp only [tabStep_iterate,Nat.zero_add,List.append_nil,List.range_eq_range']

private theorem iterate_tab_bound (p : Procedure (prodCode unaryCode ea) eb (fun x => f x.2 x.1))
    (q : Polynomial ℕ) (growth) (n : ℕ) (a : α) {L C : ℕ}
    (hL : ∀ i < n, (eb (f a i)).length ≤ L) (hC : ∀ i < n, p.cost (i,a) ≤ C) :
    ((tabStepP p).iterate q growth).cost (n,0,a,[]) ≤ 10^50*(n+1)*(C+tabSpan ea n a L) := by
  let S := tabSpan ea n a L
  have hs : (ea a).length+n+L+1 ≤ S := by
    dsimp [S,tabSpan]; rw [Nat.succ_mul]; omega
  have span (i : ℕ) (hi : i ≤ n) : (tabCode ea eb ((tabStep f)^[i] (0,a,[]))).length ≤ 5*S := by
    rw [iterated]
    have := list_prefix (ea := ea) a hL hi
    simp only [tabCode,prodCode,pairBits_length,unaryCode,List.length_replicate]
    change _ ≤ 2*S at this
    omega
  have step (i : ℕ) (hi : i < n) : (tabStepP p).cost ((tabStep f)^[i] (0,a,[])) ≤ 10^47*(C+S) := by
    rw [iterated]
    apply ((cost_le_meter ..).trans (meter_tabStepP ..)).trans
    have hlist := list_prefix (ea := ea) a hL hi.le
    change _ ≤ 2*S at hlist
    have hc := hC i hi
    have hl := hL i hi
    simp only [meter,prodCode,pairBits_length,unaryCode,List.length_replicate]
    omega
  have hh := cost_iterate (tabStepP p) q growth n (0,a,[]) span step
  have h₀ := span 0 (Nat.zero_le _)
  rw [Function.iterate_zero_apply] at h₀
  apply hh.trans
  have hs' : n+1 ≤ S := by omega
  have hu : 10^47*(C+S)+8*(5*S)+5 ≤ 10^49*(C+S) := by omega
  have hu' := Nat.mul_le_mul_left n hu
  change _ ≤ 10^50*(n+1)*(C+S)
  rw [Nat.mul_right_comm (10^50) (n+1) (C+S),Nat.mul_succ (10^50*(C+S)) n]
  rw [Nat.mul_comm n (10^49*(C+S)), Nat.mul_assoc (10^49) (C+S) n] at hu'
  rw [Nat.mul_assoc (10^50) (C+S) n]
  omega

private noncomputable def tabOuter {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → ℕ → β}
    (p : Procedure (prodCode unaryCode ea) eb (fun x => f x.2 x.1)) (q : Polynomial ℕ) (growth) (d : β) :=
  let inputN := first unaryCode ea
  let inputA := second unaryCode ea
  let start := (constant (prodCode unaryCode ea) unaryCode 0).pair
    (inputA.pair (constant (prodCode unaryCode ea) (listCode eb) []))
  let rep := (tabStepP p).iterate q growth
  let result := ((second ea (listCode eb)).comp (second unaryCode (prodCode ea (listCode eb)))).comp
    (rep.comp (inputN.pair start))
  (listReverse eb d).comp result

set_option maxHeartbeats 2000000 in
private theorem outer_bound (p : Procedure (prodCode unaryCode ea) eb (fun x => f x.2 x.1))
    (q : Polynomial ℕ) (growth) (d : β) (n : ℕ) (a : α) {L C : ℕ}
    (hL : ∀ i < n, (eb (f a i)).length ≤ L) (hC : ∀ i < n, p.cost (i,a) ≤ C) :
    (tabOuter p q growth d).meter (n,a) ≤
      10^75*((listReverse eb d).bound.eval 1+1)*(n+1)*(C+(tabSpan ea n a L)^2+1) := by
  let S := tabSpan ea n a L
  let R := (listReverse eb d).bound.eval 1
  let V := C+S^2+1
  let lc := listCode eb
  let enc := prodCode unaryCode ea
  let inpN := first unaryCode ea
  let inpA := second unaryCode ea
  let z := constant enc unaryCode 0
  let nil := constant enc lc []
  let pairA := inpA.pair nil
  let start := z.pair pairA
  let init := inpN.pair start
  let rep := (tabStepP p).iterate q growth
  let go := rep.comp init
  let get1 := second unaryCode (prodCode ea lc)
  let get2 := second ea lc
  let get := get2.comp get1
  let result := get.comp go
  let rev := listReverse eb d
  let out := ((List.range n).map (f a)).reverse
  have hspan : (ea a).length+n+1 ≤ S := by dsimp [S,tabSpan]; omega
  have hl := list_prefix (ea := ea) a hL (le_rfl : n ≤ n)
  change (lc out).length ≤ 2*S at hl
  have h₁ := meter_first unaryCode ea (n,a)
  have h₂ := meter_second unaryCode ea (n,a)
  have hz := meter_constant enc unaryCode 0 (n,a)
  have hn := meter_constant enc lc [] (n,a)
  have hp := meter_pair inpA nil (n,a)
  have hst := meter_pair z pairA (n,a)
  have hinit := meter_pair inpN start (n,a)
  have hiter := iterate_tab_bound p q growth n a hL hC
  have hgo := meter_comp rep init (n,a)
  have hfirst := meter_second unaryCode (prodCode ea lc) (n,a,out)
  have hsecond := meter_second ea lc (a,out)
  have hget := meter_comp get2 get1 (n,a,out)
  have hresult := meter_comp get go (n,a)
  have hrev := cost_listReverse eb d out
  have htop := meter_comp rev result (n,a)
  have his : rep.meter (n,0,a,[]) ≤ 10^50*(n+1)*(C+S)+12*S := by
    let e := prodCode unaryCode (tabCode ea eb)
    have he : (e (n,0,a,[])).length ≤ 5*S := by
      simp only [e,tabCode,prodCode,pairBits_length,unaryCode,List.length_replicate]
      change 2*n+(2*0+(2*(ea a).length+1+1)+1)+1 ≤ 5*S
      omega
    have hv : (tabCode ea eb ((tabStep f)^[n] (0,a,[]))).length ≤ 6*S := by
      rw [iterated]
      simp only [tabCode,prodCode,pairBits_length,unaryCode,List.length_replicate]
      change (listCode eb (((List.range n).map (f a)).reverse)).length ≤ 2*S at hl
      omega
    unfold meter
    apply (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hiter he) hv) 1).trans
    change 10^50*(n+1)*(C+S)+5*S+6*S+1 ≤ 10^50*(n+1)*(C+S)+12*S
    omega
  change inpN.meter (n,a) ≤ _ at h₁
  change inpA.meter (n,a) ≤ _ at h₂
  change z.meter (n,a) ≤ _ at hz
  change nil.meter (n,a) ≤ _ at hn
  change pairA.meter (n,a) ≤ _ at hp
  change start.meter (n,a) ≤ _ at hst
  change init.meter (n,a) ≤ _ at hinit
  change go.meter (n,a) ≤ 6*(init.meter (n,a)+rep.meter (n,0,a,[])) at hgo
  change get1.meter (n,a,out) ≤ _ at hfirst
  change get2.meter (a,out) ≤ _ at hsecond
  change get.meter (n,a,out) ≤ 6*(get1.meter (n,a,out)+get2.meter (a,out)) at hget
  have he : (tabStep f)^[n] (0,a,[]) = (n,a,out) := iterated ..
  change result.meter (n,a) ≤ 6*(go.meter (n,a)+get.meter ((tabStep f)^[n] (0,a,[]))) at hresult
  rw [he] at hresult
  change (rev.comp result).meter (n,a) ≤ 6*(result.meter (n,a)+rev.meter (((tabStep f)^[n] (0,a,[])).2.2)) at htop
  rw [he] at htop
  change (rev.comp result).meter (n,a) ≤ 6*(result.meter (n,a)+rev.meter out) at htop
  have hsmall : S ≤ V := by have h : S ≤ S^2 := Nat.le_self_pow (by decide) S; dsimp [V]; omega
  have hV : C+S ≤ V := by have h : S ≤ S^2 := Nat.le_self_pow (by decide) S; dsimp [V]; omega
  have hRV : rev.meter out ≤ 10*(R+1)*V := by
    have hsq : ((lc out).length+1)^2 ≤ (2*S+1)^2 := Nat.pow_le_pow_left (by omega) 2
    have : (2*S+1)^2 ≤ 9*V := by dsimp [V]; nlinarith only [Nat.zero_le C, Nat.zero_le (S^2), (Nat.le_self_pow (by decide : 2 ≠ 0) S)]
    have hh := hrev.trans (Nat.mul_le_mul_left R (hsq.trans this))
    unfold meter
    change rev.cost out + (lc out).length + (listCode eb out.reverse).length + 1 ≤ _
    rw [listCode_length_rev eb out]
    dsimp [lc] at hl
    change rev.cost out ≤ R*(9*V) at hh
    change (listCode eb out).length ≤ 2*S at hl
    change rev.cost out + (listCode eb out).length + (listCode eb out).length + 1 ≤ _
    have hp : 1 ≤ V := by dsimp [V]; omega
    nlinarith only [hh,hl,hsmall,Nat.zero_le (R*V),hp]
  have hgeom : (n+1)*(C+S) ≤ (R+1)*(n+1)*V := by
    calc _ ≤ (n+1)*V := Nat.mul_le_mul_left _ hV
         _ ≤ _ := Nat.mul_le_mul_right V (Nat.le_mul_of_pos_left _ (by omega))
  have hscale : V ≤ (R+1)*(n+1)*V := Nat.le_mul_of_pos_left _ (by positivity)
  have hscaleR : (R+1)*V ≤ (R+1)*(n+1)*V := Nat.mul_le_mul_right V (Nat.le_mul_of_pos_right _ (by omega))
  change (rev.comp result).meter (n,a) ≤ 10^75*(R+1)*(n+1)*V
  rw [Nat.mul_assoc (10^75) (R+1) (n+1), Nat.mul_assoc]
  simp only [enc,lc,prodCode,pairBits_length,unaryCode,List.length_replicate, show (listCode eb []).length = 1 by rfl] at h₁ h₂ hz hn hfirst hsecond
  change (listCode eb out).length ≤ 2*S at hl
  rw [Nat.mul_assoc] at his hRV
  clear hrev hiter
  omega

/-- Actual native tabulation time is polynomial in the table dimensions and
output widths, and linear in the actual bound on a single visited subroutine. -/
theorem cost_tabulate (d : β) (p : Procedure (prodCode unaryCode ea) eb (fun x => f x.2 x.1))
    (n : ℕ) (a : α) {L C : ℕ} (hL : ∀ i < n, (eb (f a i)).length ≤ L)
    (hC : ∀ i < n, p.cost (i,a) ≤ C) :
    (tabulate d p).cost (n,a) ≤ 10^75*((listReverse eb d).bound.eval 1+1)*(n+1)*(C+(tabSpan ea n a L)^2+1) := by
  apply (cost_le_meter ..).trans
  unfold tabulate
  rw [meter_congrFun]
  exact outer_bound p _ _ d n a hL hC

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  tabSpan
  cost_tabulate)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeCellValue

/-! # Native weighted cell calls with a state-dependent continuation

The signed finite enumeration of private cell outcomes factors from the remaining
tally and residue computation. Every accepting private outcome in one directory
leaves the external continuation in the same registers and memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator
open scoped BigOperators Classical

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)

/-- The final bank after scanning the call directory. Choosing the initial bank in
the empty case has no effect on any weighted sum because the directory rejects. -/
noncomputable def cellBank : Bank w :=
  if h : Nonempty (Returns callOwnedCells pub mac s m) then h.some.val.2.1 else s

/-- Enumerated real directory events correspond to full returns with their post-state.
This also proves finiteness on every bounded input for which the private outcomes are finite. -/
noncomputable def cellHistoriesEquiv {choices : List (Word w) → Finset Outcome}
    (spec : ∀ v o, o ∈ choices v ↔ mac 0 v o.1 = some o.2)
    (frameFit : (pub 0).val+15 < 2^w) (room : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w) :
    Returns callOwnedCells pub mac s m ≃ ↑((Frame.ofMemory pub m).histories pub m choices) := by
  let f (z : Returns callOwnedCells pub mac s m) : ↑((Frame.ofMemory pub m).histories pub m choices) :=
    ⟨z.val.1,(Frame.mem_histories spec frameFit room _).2 z.property.execute⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    have e : a.val.1 = b.val.1 := congrArg Subtype.val h
    obtain ⟨r1,r2⟩ := CellDispatch.same_post a.property b.property
    exact Subtype.ext (Prod.ext e (Prod.ext r1 r2))
  · rintro ⟨es,he⟩
    obtain ⟨⟨t,mt,r⟩,_⟩ := (Code.execute_iff_runs (c := callOwnedCells) (by decide)).mp
      ((Frame.mem_histories (s := s) spec frameFit room _).1 he)
    exact ⟨⟨(es,t,mt),r⟩,rfl⟩

/-- All private weights multiply the same continuation value. An empty private
history set contributes zero, irrespective of the continuation. -/
theorem cell_sum_with {choices : List (Word w) → Finset Outcome}
    (spec : ∀ v o, o ∈ choices v ↔ mac 0 v o.1 = some o.2)
    (frameFit : (pub 0).val+15 < 2^w) (room : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (next : Bank w → Memory w → ℤ) [Fintype (Returns callOwnedCells pub mac s m)] :
    (∑ z : Returns callOwnedCells pub mac s m, pathWeight z.val.1 * next z.val.2.1 z.val.2.2) =
      (∑ es ∈ (Frame.ofMemory pub m).histories pub m choices, pathWeight es) * next (cellBank pub mac s m) m := by
  let e := cellHistoriesEquiv pub mac s m spec frameFit room
  rw [Finset.sum_mul,← Finset.sum_coe_sort ((Frame.ofMemory pub m).histories pub m choices)
    (fun es => pathWeight es * next (cellBank pub mac s m) m),← e.sum_comp (fun z => pathWeight z.val * next (cellBank pub mac s m) m)]
  apply Finset.sum_congr rfl
  intro z _
  have nonempty : Nonempty (Returns callOwnedCells pub mac s m) := ⟨z⟩
  have reg := (CellDispatch.same_post z.property nonempty.some.property).1
  obtain ⟨_,_,_,_,_,mem⟩ := CellDispatch.directory_decode frameFit room z.property
  change pathWeight z.val.1 * next z.val.2.1 z.val.2.2 = pathWeight z.val.1 * next (cellBank pub mac s m) m
  rw [mem,cellBank,dite_eq_left nonempty,reg]

/-- For the installed fixed private generator the coefficient of a native continuation
is the product of all owned sparse cell weights. The actual argument words, clock and
burst constraints are the same as those of the native private machine. -/
theorem sparseCell_sum_with (d h n : ℕ) (cells : ℕ → CellInput) (hw : 0 < w)
    (frameFit : (pub 0).val+15 < 2^w) (room : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (span : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val = (Frame.ofMemory pub m).team →
      (m ((Frame.ofMemory pub m).address i+1)).val + (m ((Frame.ofMemory pub m).address i+2)).val ≤ 2^w)
    (cap : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val = (Frame.ofMemory pub m).team →
      (m ((Frame.ofMemory pub m).address i+2)).val ≤ TeamScales.width n (1/2))
    (words : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val = (Frame.ofMemory pub m).team →
      TeamRAM.previous m ((Frame.ofMemory pub m).burst m i) = CompactFrame.pack w (serialized d (cells i).stmt))
    (depth : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val = (Frame.ofMemory pub m).team →
      ((cells i).directory.program (cells i).privateWires).FitsDepth d h)
    (clock : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val = (Frame.ofMemory pub m).team →
      2*(cells i).allowance w d ≤ n^25) (next : Bank w → Memory w → ℤ)
    [Fintype (Returns callOwnedCells pub (install (generate d h) n mac) s m)] :
    let f := Frame.ofMemory pub m
    let compiled := install (generate d h) n mac
    (∑ z : Returns callOwnedCells pub compiled s m, pathWeight z.val.1 * next z.val.2.1 z.val.2.2) =
      ((f.ownedRows m 0 f.count).map (fun i => (cells i).weight)).prod * next (cellBank pub compiled s m) m := by
  let compiled := install (generate d h) n mac
  have matchRows := sparse_directory_sum (d := d) (h := h) (n := n) pub cells hw span cap words depth clock
  exact (cell_sum_with pub compiled s m (mem_choices (generate d h) n mac) frameFit room next).trans
    (congrArg (· * next (cellBank pub compiled s m) m) matchRows)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalAssignedRows

/-! # Numbered rows read from the fully assigned compression terms -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Assigned

open Crossing MvPolynomial ParseTable BorderVNP.Cube
open scoped Classical BigOperators

variable {D n d b h K s exp k size : ℕ}
    {Team Team' Gadget E History Hidden Pin PhysicalPin Wire Proc : Type}
    [Fintype Team] [Fintype Team'] [Fintype Gadget] [Field E]
    [Fintype History] [Fintype Hidden] [Fintype Wire] [Fintype Proc]
    {Port : History → Type} {width : (q : History) → Port q → ℕ}
    (N : (q : History) → Network D (Port q) (width q))
    (packet : ∀ q, PacketPlacement Team n d b h K (N q))
    (tags : ∀ q, Hidden → Tracked Team (PairedParameters k size) Gadget exp (N q))
    (pin : Pin → ∀ q, Ports (width q)) (pos : TableEntry n b h K s → Gadget)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (teams : Team ≃ Team')

/-- The exponent and scalar multiplicity arrays of the numbered arithmetic
branch for this particular passing physical assignment. -/
noncomputable def numbered (i : Pin) (a : Path N packet tags pin pos i) :=
  (term N packet tags pin pos i a).renumber teams (numberedLabelEquiv ord k size)

/-- Substitute the exterior-sewn compression expansion into the numbered
parse row. The summation uses the actual accepting bit assignments, with
independent private bottom choices and all packet coordinates. -/
theorem numbered_row (layout : Proc → Fin (k+1) → InputSlot PhysicalPin Wire)
    (encode : Pin → PhysicalPin → Bool) (values : Gadget → E) (valid : ValidTables (values ∘ pos))
    (i : Pin) (sewn : substituted E k size layout (encode i) =
      ∑ q, ∑ z, ((tags q z).valued values).tensor (pin i q)) :
    numberedSubstituted E k size ord layout (encode i) =
      ∑ a : Path N packet tags pin pos i, monomial
        (numbered N packet tags pin pos ord teams i a).exponents
        ((numbered N packet tags pin pos ord teams i a).coefficient values) :=
  numbered_tally_expansion k size ord teams layout (encode i) values (term N packet tags pin pos i)
    (sewn.trans (sum_terms N packet tags pin pos values valid i))

end Diagonal.CellEntries.Assigned

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSourceTableBounds

/-! # Fixed local table sizes of the actual finite-field and crossing boxes

The high-degree polynomial used to print an individual factor is applied to
its local tuple. The degree-three input sites have at most eight entries, and
the paid crossing bank uses the fixed lane dimension of its chosen template.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory

open Crossing CellSparse
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Fintype F]

/-- The finite-field row reader emitted by a degree-three original site has
at most eight key wires and eight actual stored scalar IDs. -/
theorem factor_tableBound (table : N.Tables F) (s : N.Site) (h : Fintype.card (Lane N s) ≤ 3) :
    (factor N table s).TableBound 8 := by
  obtain ⟨ha,hr⟩ := literal_size N table s h
  exact ⟨ha.trans (by decide),hr⟩

/-- The actual scalar fields of a finite-field leaf lie in the fixed one-copy
wire and field enumerations. -/
theorem factor_fields (table : N.Tables F) (s : N.Site) {U : ℕ}
    (h : Fintype.card (Lane N s) ≤ 3) (h₈ : 8 ≤ U)
    (hw : Fintype.card (Wire N) ≤ U) (hf : Fintype.card F ≤ U) :
    Packet.FactorFields (factor N table s) U := by
  obtain ⟨ha,hr⟩ := literal_size N table s h
  refine ⟨⟨⟨ha.trans (by omega),hr.trans h₈⟩,?_⟩,?_⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    exact ((wireNumber N (wire N s ((Fintype.equivFin (Lane N s)).symm j))).isLt.le).trans hw
  · intro i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    exact ((Fintype.equivFin F (row N table s j.val)).isLt.le).trans hf

namespace Copies

/-- Every stored factor in the actual bottom-bundle packet is a degree-three
input-site table. Multiplicity and stride do not affect this assertion. -/
theorem stored_tableBound (sites : List N.Site) (table : N.Tables F) (copies w : ℕ)
    (h : ∀ s ∈ sites, Fintype.card (Lane N s) ≤ 3) :
    ∀ fs ∈ (directory N sites table copies w).boxes, ∀ f ∈ fs, f.TableBound 8 := by
  intro fs hs f hf
  change fs ∈ [sites.map (factor N table)] at hs
  rw [List.mem_singleton] at hs
  subst fs
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hf
  exact factor_tableBound N table s (h s hs)

/-- A concrete upper bound for every scalar in the encoded finite-field
bottom-bundle packet, including all report-bit addresses. -/
noncomputable def rawLimit (sites : List N.Site) (copies w privateWires : ℕ) (F : Type*) [Fintype F] :=
  privateWires + sites.length + copies + Fintype.card (Wire N) + Fintype.card F + w +
    width N copies + Fintype.card F*w + 8

/-- The actual sparse packet meets the raw field bound, with the complete
original data stored once even for an empty or zero-copy bundle. -/
theorem rawFields (sites : List N.Site) (table : N.Tables F) (copies w privateWires : ℕ)
    (h : ∀ s ∈ sites, Fintype.card (Lane N s) ≤ 3) :
    Packet.RawFields (directory N sites table copies w) privateWires (rawLimit N sites copies w privateWires F) := by
  let U := rawLimit N sites copies w privateWires F
  have h₈ : 8 ≤ U := by dsimp [U,rawLimit]; omega
  have hw : Fintype.card (Wire N) ≤ U := by dsimp [U,rawLimit]; omega
  have hf : Fintype.card F ≤ U := by dsimp [U,rawLimit]; omega
  refine ⟨by dsimp [rawLimit]; omega, ?_, ?_, ?_, ?_⟩
  · simp only [directory,List.length_cons,List.length_nil,List.length_ofFn]
    exact ⟨by omega,by omega,hf⟩
  · intro fs hs
    change fs ∈ [sites.map (factor N table)] at hs
    rw [List.mem_singleton] at hs
    subst fs
    refine ⟨by simp only [List.length_map]; dsimp [rawLimit]; omega,?_⟩
    intro f hmem
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hmem
    exact factor_fields N table s (h s hs) h₈ hw hf
  · intro r hr
    change r ∈ [.box 0 0 copies (Fintype.card (Wire N))] at hr
    rw [List.mem_singleton] at hr
    subst r
    exact ⟨trivial,Nat.zero_le _,Nat.zero_le _,by dsimp [rawLimit]; omega,hw⟩
  · intro bs hb
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hb
    refine ⟨by simp only [List.length_ofFn]; dsimp [rawLimit]; omega,?_⟩
    intro j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    have ht := claimAddress_lt N copies w v i
    dsimp [rawLimit]
    omega

end Copies
end FieldDirectory

namespace Crossing.CellBox

open CellSparse

variable {D d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

omit [Fintype P] in
/-- A fixed paid crossing template uses at most the larger of its lane count
and its complete one-copy table of binary entries. -/
theorem factor_tableBound (N : Network D P bits) (id : N.Tables ℕ) (v : N.Site)
    (order : Lane N v ≃ Fin d) (addr : Fin d → ℕ) :
    (factor N id v order addr).TableBound (max d (2^d)) := by
  simp only [factor,Factor.TableBound,rows,List.length_ofFn]
  exact ⟨le_max_left ..,le_max_right ..⟩

omit [Fintype P] in
/-- The sparse crossing bank stores exactly one fixed-arity private factor. -/
theorem bank_stored_tableBound {A : ℕ} (N : Fin A → Network D P bits) (p : Fin A → ℕ)
    (a : Fin A) (v : (N a).Site) (order : Lane (N a) v ≃ Fin d) (id : ∀ t, (N t).Tables ℕ) :
    ∀ fs ∈ (bankDirectory N p a v order id).boxes, ∀ f ∈ fs, f.TableBound (max d (2^d)) := by
  intro fs hfs f hf
  simp only [bankDirectory,directory,List.mem_singleton] at hfs
  subst fs
  rw [List.mem_singleton] at hf
  subst f
  exact factor_tableBound _ _ _ _ _

end Crossing.CellBox

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankInstall

/-! # Selecting the true physical fields for every seed packet

The cell address pass produces canonical starts for source and destination
cable ends and the site staging areas. Each bank template reads a static
slot of that pass. Empty rectangle pins use one shared zero gate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening.StaticRows VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

/-- Cell address pass output order: cable/argument ends, site prefixes, then
the three ends of the internal, auxiliary, and supplied regions of each cell. -/
abbrev Views := CellAddressViews.View

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) {S : Type*} [Fintype S]
variable {n p C : ℕ} (seed : S ↪ Fin n) (oldSites oldEdges : ℕ)

private abbrev V := Views (siteCapacity e oldSites n) (edgeCapacity e oldEdges n) p C

private noncomputable def endPin (s : S) (u : TemplateEdge e) (source : Bool) :
    V (p := p) (C := C) e oldSites oldEdges (n := n) :=
  let k := edgeSlot e oldEdges (seed s) u
  if source then .inl (.inl (.inl k)) else .inl (.inl (.inr k))

variable {σ : Type*} [Fintype σ] {w : ℕ}
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (view : Frame σ (V (p := p) (C := C) e oldSites oldEdges (n := n) × Fin w))
variable (ids : Frame σ (Fin (siteCapacity e oldSites n) × Fin w))

/-- Numeric inputs of the bank circuit in terms of true site and cable address views. -/
noncomputable def rawWord (x : σ → Bool) (s : S) : Raw e → ℕ
  | .inl i => value (fun j => counts.eval x (s,i,j))
  | .inr ⟨v,none⟩ => value (fun j => view.eval x (.inr (.inl (siteSlot e oldSites (seed s) v)),j))
  | .inr ⟨v,some none⟩ => value (fun j => ids.eval x (siteSlot e oldSites (seed s) v,j))
  | .inr ⟨v,some (some r)⟩ =>
    match reference e v r with
    | none => 0
    | some (u,source) => value (fun j => view.eval x (endPin e seed oldSites oldEdges s u source,j))

private noncomputable def zero : Frame σ Unit :=
  (Frame.initial (Empty.elim : Empty → σ)).step (fun _ => .const false)

private theorem zero_size : (zero (σ := σ)).size ≤ 1 := by
  simpa [zero] using Frame.step_size_le (Frame.initial (Empty.elim : Empty → σ))
    (fun _ : Unit => .const false) 1 (fun _ => le_rfl)

private theorem false_word {w : ℕ} : value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa only [value,Bool.toNat_false,zero_mul,zero_add] using ih

/-- Concrete Boolean pin selection from the public profile, cell-layout, and box-ID frames.
All operands are read from the exact static geometry rows. -/
noncomputable def install : Frame σ (S × Raw e × Fin w) :=
  let all := Crossing.parallelFrame counts (Crossing.parallelFrame view (Crossing.parallelFrame ids zero))
  all.select fun (i : S × Raw e × Fin w) => match i.2.1 with
    | .inl h => .inl (i.1,h,i.2.2)
    | .inr ⟨v,none⟩ => .inr (.inl (.inr (.inl (siteSlot e oldSites (seed i.1) v)),i.2.2))
    | .inr ⟨v,some none⟩ => .inr (.inr (.inl (siteSlot e oldSites (seed i.1) v,i.2.2)))
    | .inr ⟨v,some (some r)⟩ =>
      match reference e v r with
      | none => .inr (.inr (.inr ()))
      | some (u,source) => .inr (.inl (endPin e seed oldSites oldEdges i.1 u source,i.2.2))

/-- The three source programs occur once, and absent rectangular pins share one zero. -/
theorem install_size :
    (install e seed oldSites oldEdges counts view ids).size ≤ counts.size + view.size + ids.size + 1 := by
  simp only [install,Frame.select_size,Crossing.parallelFrame_size]
  have h := zero_size (σ := σ)
  omega

/-- Every actual input word of the complete packet compiler agrees with its assigned
physical source, merged directory ID, or guessed histogram. -/
theorem install_value (x : σ → Bool) (s : S) (r : Raw e) :
    value (fun j => (install e seed oldSites oldEdges counts view ids).eval x (s,r,j)) =
      rawWord e seed oldSites oldEdges counts view ids x s r := by
  rcases r with i | ⟨v,(_ | _ | b)⟩
  · simp [install,rawWord]
  · simp [install,rawWord]
  · simp [install,rawWord]
  · cases hr : reference e v b with
    | none => simp [install,hr,rawWord,zero,false_word,BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]
    | some u => rcases u with ⟨u,side⟩; simp [install,hr,rawWord]

/-- The installed circuit emits all tagged seed packet words from the real profile,
address and box ordinal passes, with their source gates shared across the entire batch. -/
theorem installed_packets (first : Fin D × Bool) :
    ∃ f : Frame σ (S × Output e first × Fin w),
      f.size ≤ counts.size + view.size + ids.size + 4 + Fintype.card S *
        ((BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2)) ∧
      ∀ x s, let raw := rawWord e seed oldSites oldEdges counts view ids x s
        Fits e w raw → ∀ z : Output e first, (expr e first z).Fits w (fun i => word e raw (pin e z.1 i)) →
          value (fun j => f.eval x (s,z,j)) =
            (CellSparse.Packet.fieldList CellSparse.Packet.record (emitted e first raw z.1))[z.2.val]?.getD 0 := by
  obtain ⟨f,hf,he⟩ := exists_packetFrame e first w (install e seed oldSites oldEdges counts view ids)
  refine ⟨f,?_,?_⟩
  · have hs := install_size e seed oldSites oldEdges counts view ids
    omega
  · intro x s
    have h := he x s
    dsimp only at h ⊢
    rw [funext (install_value e seed oldSites oldEdges counts view ids x s)] at h
    exact h

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankEmitBound

/-! # Word-width sufficiency for the complete packet emitter

A fixed static coefficient bounds every intermediate address expression, including
relocation of canonical ports. The physical local-record cap controls the count
headers even for a zero-width selector. Together with the actual cell address
bound this removes individual word-fit premises from the packet theorem.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Word Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals
open ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

private def coefficient {I : Type*} : WidthExpr I → ℕ
  | .const n => n + 1
  | .field _ => 1
  | .binary _ a b => coefficient a + coefficient b

private theorem op_bound (op : Op) (a b : ℕ) : op.apply a b ≤ a+b := by
  cases op <;> simp [Op.apply]
  omega

private theorem eval_bound {I : Type*} (e : WidthExpr I) (x : I → ℕ) (B : ℕ) (h : ∀ i, x i ≤ B) :
    e.eval x ≤ coefficient e * (B+1) := by
  induction e with
  | field i => simpa only [WidthExpr.eval,coefficient,one_mul] using (h i).trans (Nat.le_succ B)
  | const n =>
    exact (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos B))
  | binary op a b ia ib =>
    exact (op_bound _ _ _).trans ((Nat.add_le_add ia ib).trans_eq (Nat.add_mul _ _ _).symm)

private theorem fits_bound {I : Type*} (e : WidthExpr I) (x : I → ℕ) (B w : ℕ) (h : ∀ i, x i ≤ B)
    (room : coefficient e * (B+1) < 2^w) : e.Fits w x := by
  induction e with
  | field i => exact (eval_bound (.field i) x B h).trans_lt room
  | const n => exact (eval_bound (.const n) x B h).trans_lt room
  | binary op a b ia ib =>
    change (coefficient a + coefficient b)*(B+1) < 2^w at room
    rw [Nat.add_mul] at room
    exact ⟨ia (by omega),ib (by omega),(eval_bound (.binary op a b) x B h).trans_lt
      (by simpa only [coefficient,Nat.add_mul] using room)⟩

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- Static coefficient sufficient for all intermediate addresses of every seed site. -/
noncomputable def addressCoefficient : ℕ := 1 + ∑ z : Output e first, coefficient (expr e first z)

/-- Simultaneous output width sufficiency from one bound on the prepared public values. -/
theorem fits_all {w B : ℕ} (raw : Raw e → ℕ) (h : ∀ r, word e raw r ≤ B)
    (room : addressCoefficient e first * (B+1) < 2^w) (z : Output e first) :
    (expr e first z).Fits w (fun i => word e raw (pin e z.1 i)) := by
  have hz : coefficient (expr e first z) ≤ addressCoefficient e first :=
    (Finset.single_le_sum (f := fun t => coefficient (expr e first t)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ z)).trans (Nat.le_add_left _ _)
  exact fits_bound _ _ B w (fun _ => h _) ((Nat.mul_le_mul_right _ hz).trans_lt room)

/-- A genuine physical branch supplies all the arithmetic fit obligations, with
location fields bounded by the cell's actual finite bank and directory sizes. -/
theorem fits_physical [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (q : Counts e p bin perm) {T : Type*} (hm : 0 < m)
    (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : ∀ t, localRecords (output e p bin perm positive first q).layout true
      (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
      (fun v => tile v = t) ≤ M)
    (s : S) {w addressMax : ℕ} (raw : Raw e → ℕ)
    (counts : ∀ i, raw (.inl i) = i.elim (blocks p.layout bin perm m s) (q s).val)
    (loc : ∀ z, raw (.inr z) ≤ addressMax)
    (room : addressCoefficient e first * (max (BankCharges.bound e * M) addressMax + 1) < 2^w) :
    Fits e w raw ∧ ∀ z : Output e first, (expr e first z).Fits w (fun i => word e raw (pin e z.1 i)) := by
  let j := blocks p.layout bin perm m s
  let p' := (q s).val
  let B := max (BankCharges.bound e * M) addressMax
  have hcounts : (fun i => raw (.inl i)) = (fun i => i.elim j p') := funext counts
  obtain ⟨hh,hb⟩ := BankCharges.header_le_of_tile_cap e p bin perm positive first q hm tile prior payload M cap s
  have hhead : ∀ r, word e raw r ≤ B := by
    intro r
    rcases r with h | ⟨a,v,h⟩ | z
    · change BankCircuit.headerWord m (fun i => raw (.inl i)) h ≤ B
      rw [hcounts]
      exact (hh h).trans (le_max_left _ _)
    · change PaidBox.header (PaidBox.widths (e.net a) v) (raw (.inl (some a))) h ≤ B
      rw [counts]; exact (hb a v h).trans (le_max_left _ _)
    · exact (loc z).trans (le_max_right _ _)
  have hpos : 0 < addressCoefficient e first := by unfold addressCoefficient; omega
  have hsmall : B < 2^w := (Nat.le_succ B).trans_lt ((Nat.le_mul_of_pos_left _ hpos).trans_lt room)
  refine ⟨⟨?_, fun u => (hhead (.inr (.inl u))).trans_lt hsmall⟩,fits_all e first raw hhead room⟩
  rw [hcounts]
  have site (v : TemplateSite e) : BankCharges.volume e j p' v ≤ B :=
    (Nat.le_add_left _ _).trans ((BankCharges.site_le e p bin perm positive first q tile prior payload M cap s v).trans
      (le_max_left _ _))
  exact BankCircuit.headerFits_of_capacity m w j p' (profileCounts_total e _ q s)
    ((site (.inl ())).trans_lt hsmall) ((site (.inr (.inl first))).trans_lt hsmall)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalInputCongr

/-! # Changing unused inputs on an assigned physical cube path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries
open scoped Classical

set_option synthInstance.maxSize 900

variable {D B n d b h K s : ℕ} {A Team Param Gadget : Type} {width : A → ℕ}
    [Fintype Team] [Fintype Param] [Fintype Gadget]
    {N : Network D A width} (t : Tracked Team Param Gadget B N)
    (packet : PacketPlacement Team n d b h K N) (pos : TableEntry n b h K s → Gadget)
    (x y : Ports width)
    (tags : ∀ v a, t.tags v a (fun p => x p.val) = t.tags v a (fun p => y p.val))
    (words : ∀ v a, t.words.selected v a (fun p => x p.val) = t.words.selected v a (fun p => y p.val))

omit [Fintype Gadget] in
include tags in
/-- Agreement at each actual local table preserves the complete path check. -/
theorem input_tag_congr (a : Path N packet.cell n d packet.blocks b h K s) :
    pathTag N packet.cell packet.slot t.tags x (fun _ => pos) a =
      pathTag N packet.cell packet.slot t.tags y (fun _ => pos) a := by
  have hh : host N packet.cell packet.slot t.tags x a.1 = host N packet.cell packet.slot t.tags y a.1 := by
    funext single ends
    simp only [host,cellTag,tags]
  simp only [pathTag,hh]

omit [Fintype Gadget] in
include tags words in
/-- Agreement on tagged local reads and their use words preserves the tally. -/
theorem input_tally_congr (a : Path N packet.cell n d packet.blocks b h K s) :
    pathTally packet.slot t.tags x (fun _ => pos) t.words packet.label (packet.team a.2.2.2.1) a =
      pathTally packet.slot t.tags y (fun _ => pos) t.words packet.label (packet.team a.2.2.2.1) a := by
  have hh : t.words.localUse (pathEdges packet.slot a) (fun _ p => x p.val) =
      t.words.localUse (pathEdges packet.slot a) (fun _ p => y p.val) := by
    funext team p j
    simp only [PowerWords.localUse,words]
  simp only [pathTally,PowerWords.localTally,tags,hh]

include tags in
/-- The equivalence on passing paths acts as the identity on their bits. -/
def inputPassingEquiv : packet.Passing t x pos ≃ packet.Passing t y pos :=
  Equiv.subtypeEquivRight fun a => by rw [input_tag_congr t packet pos x y tags a]

omit [Fintype Gadget] in
include words in
/-- Replacing the input leaves all reported counts of the passing path intact. -/
theorem inputPassingEquiv_tally (a : packet.Passing t x pos) :
    packet.tally t y pos (inputPassingEquiv t packet pos x y tags a) = packet.tally t x pos a :=
  (input_tally_congr t packet pos x y tags words a.val).symm

end Cube.Physical

end BorderVNP
end Computability
end OAI

end
