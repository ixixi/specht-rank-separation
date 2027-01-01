module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0144
public import OAI.Computability.BorderVNP.PlaneProof.S0110
public import OAI.Computability.BorderVNP.PlaneProof.S0133
public import OAI.Computability.BorderVNP.PlaneProof.S0137
public import OAI.Computability.BorderVNP.PlaneProof.S0103
public import OAI.Computability.BorderVNP.PlaneProof.S0120
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0143
public import OAI.Computability.BorderVNP.PlaneProof.S0127
public import OAI.Computability.BorderVNP.PlaneProof.S0145
public import OAI.Computability.BorderVNP.PlaneProof.S0037

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellLeafRead

/-! # Emitting fixed instructions and indexed reads on the reversed bytecode stack

The fixed case consumes the instruction bits in their original order. For a
computed read offset, the generator privately decodes its binary magnitude,
then emits the instruction tag, the unary offset, and the terminating zero.
Neither emitter traverses any bytecode accumulated before the call.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage

private def reverseOnto {K : Type} (src dst : K) : Fragment K :=
  Fragment.plain (Structured.lower (reverse src dst))

private theorem reverseOnto_run {K : Type} [DecidableEq K] {src dst : K} (hd : src ≠ dst)
    (s : Stacks K) :
    ∃ t ≤ 4*(s src).length+2, (reverseOnto src dst).Runs t s
      (Function.update (Function.update s src []) dst ((s src).reverse ++ s dst)) := by
  obtain ⟨t, ht, hr⟩ := Structured.run (eval_reverse hd s)
  exact ⟨t, by omega, Fragment.runs_plain hr⟩

/-- Copy an entire literal instruction from the row to the reversed output stream. -/
def fixedLeaf : Fragment IO := reverseOnto .row .out

/-- The time for a literal instruction depends only on the number of bits emitted. -/
theorem fixedLeaf_run (bits env out : List Bool) :
    ∃ t ≤ 4*bits.length+2, fixedLeaf.Runs t (io bits env out) (io [] env (bits.reverse ++ out)) := by
  obtain ⟨t, ht, hr⟩ := reverseOnto_run (src := IO.row) (dst := IO.out) (by decide) (io bits env out)
  refine ⟨t, ht, ?_⟩
  unfold fixedLeaf
  convert hr using 1
  funext j
  cases j <;> simp [io]

private abbrev Ports := IO ⊕ Unit
private abbrev rowPort : Ports := .inl .row
private abbrev outPort : Ports := .inl .out
private abbrev countPort : Ports := .inr ()

private def state (r e o c : List Bool) : Stacks Ports :=
  Sum.elim (io r e o) fun _ => c

private theorem setRow (r e o c x : List Bool) :
    Function.update (state r e o c) rowPort x = state x e o c := by
  funext i
  rcases i with j | ⟨⟩
  · cases j <;> simp [state, io, rowPort]
  · simp [state, rowPort]

private theorem setCount (r e o c x : List Bool) :
    Function.update (state r e o c) countPort x = state r e o x := by
  funext i
  rcases i with j | ⟨⟩ <;> simp [state, countPort]

private theorem setOut (r e o c x : List Bool) :
    Function.update (state r e o c) outPort x = state r e x c := by
  funext i
  rcases i with j | ⟨⟩
  · cases j <;> simp [state, io, outPort]
  · simp [state, outPort]

private def pushOut (b : Bool) : Fragment Ports :=
  Fragment.plain (.ofRoutine (Routine.push outPort b))

private theorem pushOut_run (b : Bool) (r e o c : List Bool) :
    (pushOut b).Runs 1 (state r e o c) (state r e (b::o) c) := by
  have h := Routine.runs_push outPort b (state r e o c)
  rw [setOut] at h
  exact Fragment.runs_plain h

private def readHeader : Fragment Ports :=
  (pushOut true).seq ((pushOut true).seq (pushOut false))

private theorem readHeader_run (r e o c : List Bool) :
    readHeader.Runs 3 (state r e o c) (state r e (false::true::true::o) c) :=
  Fragment.runs_seq _ _ (pushOut_run true ..) (Fragment.runs_seq _ _ (pushOut_run true ..) (pushOut_run false ..))

private def emitRead : Fragment IO :=
  ((loopBound rowPort countPort).seq (readHeader.seq ((reverseOnto countPort outPort).seq (pushOut false)))).hide

private theorem emitRead_run (k : ℕ) (e o : List Bool) :
    ∃ t ≤ (7*k+8)*k.bits.length+4*k+9, emitRead.Runs t (io k.bits e o)
      (io [] e ((Op.read k).bits.reverse ++ o)) := by
  obtain ⟨a, ha, hdecode⟩ := loopBound_run (src := rowPort) (dst := countPort) (by decide)
    (state k.bits e o []) k rfl rfl
  rw [setRow, setCount] at hdecode
  let tag := false :: true :: true :: o
  obtain ⟨b, hb, htransfer⟩ := reverseOnto_run (src := countPort) (dst := outPort) (by decide)
    (state [] e tag (List.replicate k true))
  rw [setCount, setOut] at htransfer
  change b ≤ 4*(List.replicate k true).length+2 at hb
  rw [List.length_replicate] at hb
  change (reverseOnto countPort outPort).Runs b _ (state [] e ((List.replicate k true).reverse ++ tag) []) at htransfer
  rw [List.reverse_replicate] at htransfer
  have hlast := pushOut_run false [] e (List.replicate k true ++ tag) []
  have eqBits : false :: (List.replicate k true ++ tag) = (Op.read k).bits.reverse ++ o := by
    simp [Op.bits, tag, List.append_assoc]
  rw [eqBits] at hlast
  refine ⟨a+(3+(b+1)), by omega, Fragment.runs_hide ?_⟩
  exact Fragment.runs_seq _ _ hdecode (Fragment.runs_seq _ _ (readHeader_run ..)
    (Fragment.runs_seq _ _ htransfer hlast))

/-- Evaluate the address from the row and emit one unary-offset read instruction. -/
def readLeaf (evaluator : Fragment IO) : Fragment IO := evaluator.seq emitRead

/-- An indexed read pays for evaluating the address, decoding it to unary and
emitting that many markers. Its enclosing environment is preserved. -/
theorem readLeaf_run (evaluator : Fragment IO) (payload env out : List Bool) (k : ℕ) {te : ℕ}
    (he : evaluator.Runs te (io payload env out) (io k.bits env out)) :
    ∃ t ≤ te+(7*k+8)*k.bits.length+4*k+9, (readLeaf evaluator).Runs t
      (io payload env out) (io [] env ((Op.read k).bits.reverse ++ out)) := by
  obtain ⟨b, hb, hr⟩ := emitRead_run k env out
  exact ⟨te+b, by omega, Fragment.runs_seq _ _ he hr⟩

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellRecordGuardsSize

/-! # Size of the public generator for all sparse record guards

The generator syntax lists each descriptor once. Scratch flags, copy loops
and lane loops affect the sizes of binary fields without replicating the
descriptor in the public stream.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Static nodes needed to add two scoped scratch-management loops. -/
theorem mass_localFlags (len : ℕ) (s : Stmt) : (localFlags len s).mass = 12 + s.mass := by
  simp [localFlags, Stmt.mass, NatExpr.mass]; omega

/-- A public record's static description bound. The numerical copy and lane
multiplicities affect only the binary fields in the emitted command. -/
def Record.guardMassBound : Record → ℕ
  | .profile _ _ w hist routes => 12 + 10000*(w+1)*(hist.length+routes.length+1)
  | _ => 1024

/-- A record's generator uses only the bounded static template above. -/
theorem recordGuard_mass_le (boxes : List (List Factor)) (r : Record) :
    (recordGuard boxes r).mass ≤ r.guardMassBound := by
  cases r with
  | zero c l p =>
    let t := (Term.wire (p.expr (.index 1) (.index 0))).not
    have h := t.guard_mass_le
    change 2+(2+t.guard.mass) ≤ 1024
    have ht : t.mass = 11 := rfl
    omega
  | equal c l p q =>
    let t := (Term.wire (p.expr (.index 1) (.index 0))).equal (.wire (q.expr (.index 1) (.index 0)))
    have h := t.guard_mass_le
    change 2+(2+t.guard.mass) ≤ 1024
    have ht : t.mass = 45 := rfl
    omega
  | profile c p w hist routes =>
    rw [recordGuard, profileRow, mass_localFlags]
    exact Nat.add_le_add_left (Profile.profileGen_mass_le ..) _
  | box id base copies stride =>
    change 3 ≤ 1024
    decide

/-- The serialized descriptor stream is linear in the total number of static
record nodes times the binary digit length of the largest numeric field. -/
theorem Directory.recordGuards_code_le (D : Directory) :
    D.recordGuards.code.length ≤
      (D.records.length + (D.records.map Record.guardMassBound).sum + 1) *
        (2*D.recordGuards.field.size+10) := by
  apply (Stmt.code_length_le _).trans
  apply Nat.mul_le_mul_right
  rw [Directory.recordGuards, mass_sequence, List.length_map, List.map_map]
  have h (rs : List Record) :
      (rs.map (Stmt.mass ∘ recordGuard D.boxes)).sum ≤ (rs.map Record.guardMassBound).sum := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      exact Nat.add_le_add (recordGuard_mass_le D.boxes r) ih
  exact Nat.add_le_add_right (Nat.add_le_add_left (h D.records) _) _

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellDirectoryDepth

/-! # A single bounded-depth decoder for complete cell programs

Local subtotal flags and copy loops reuse the same control levels. The
outer private-wire guessing loop ends before any checking begins.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Address (depth)

private theorem allFits (l : List Term) (d : ℕ) (h : ∀ t ∈ l, t.FitsAddr d) :
    (Term.all l).FitsAddr d := by
  induction l with
  | nil => trivial
  | cons t ts ih => exact ⟨h t List.mem_cons_self, ih (fun u hu => h u (.tail _ hu))⟩

/-- Comparing the announced binary subtotal to the selected final count
uses a loop followed by one bounded conditional. -/
theorem finishCount_fitsDepth (base off cap : ℕ) (bits : List ℕ) :
    (finishCount base off cap bits).FitsDepth 8 3 := by
  have hflag : (Prefix.flagTerm base cap (.lit cap) (.index 0)).FitsAddr 8 := by
    simp [Prefix.flagTerm, Term.FitsAddr, depth]
  have hbits : (digitChecks off bits (.index 0)).FitsAddr 8 := by
    apply allFits
    intro t ht
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
    simp [Term.equal_fitsAddr, Term.FitsAddr, depth]
  refine ⟨by decide, by simp [depth], by decide, by simp [depth], Term.guard_fitsDepth _ ?_ _,
    Term.guard_fitsDepth (Term.not _) hflag _⟩
  exact ⟨hflag,hbits⟩

/-- Each subtotal row uses the same finite-depth decoder as the original
signed and Boolean factor scans, independently of its copy count. -/
theorem Gadget.row_fitsDepth (D : Directory) (id : ℕ) (bits : List ℕ) :
    (Gadget.row D id bits).FitsDepth 8 3 := by
  apply localFlags_fitsDepth _ _ _ (by decide)
  exact ⟨Prefix.initGen_fitsDepth 0 D.visitCount 8 3 (by decide) (by decide),
    Gadget.steps_fitsDepth D _ _ id, finishCount_fitsDepth 0 _ _ bits⟩

/-- Full program depth bound, covering physical wire guesses, public records,
the signed factor sweep, range tests, and every announced gadget subtotal. -/
theorem Directory.program_fitsDepth (D : Directory) (privateWires : ℕ) :
    (D.program privateWires).FitsDepth 8 3 := by
  refine ⟨⟨by decide, by simp [depth], trivial⟩, D.recordGuards_fitsDepth,
    factorSweep_fitsDepth D 0, D.rangeGuard_fitsDepth, sequence_fitsDepth _ ?_⟩
  intro s hs
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hs
  exact Gadget.row_fitsDepth D z.2 z.1

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankCharges

/-! # Charging the concrete seed-site directories to physical tile records

The spoke at an origin pays for its rectangular staging area. At a terminal the
incoming spoke and the outgoing compact feeders pay for the whole padded
assignment, including the original input area. A paid-term site is charged at
its own multiplicity. All charges stay at the site being tested, even for a
nonlocal cable with its other end in a different tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing Crossing.Profile.Cell Shortening Shortening.CombiningStep Shortening.SeedIntervals
  Shortening.StaticRows Finset
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Local sparse rows, including fixed ties to physical incident words. For a
paid site there is one staging equality per lane and one whole-cable tie per
incident bundle, including a zero-width bundle. Variable terminal hook rows are separate. -/
noncomputable def sparse : TemplateSite e → ℕ
  | .inl _ => 1 + 3*Fintype.card (Fin D × Bool)
  | .inr (.inl _) => (e.count+3) + (e.count+1)
  | .inr (.inr ⟨i,v⟩) =>
    let d := PaidBox.arity e i v
    d + 1 + Fintype.card (PaidBox.Bundle (e.net i) v)

/-- Bits of the actual padded origin/terminal assignment, or all allocated bits
and private factor visits of a repeated paid-term site. -/
noncomputable def volume (j : ℕ) (h : Fin e.count → ℕ) : TemplateSite e → ℕ
  | .inl _ => Fintype.card (Fin D × Bool) * (originLayout (Fin D × Bool) j e.count).stride
  | .inr (.inl _) => Fintype.card (Unit ⊕ Unit ⊕ Fin e.count) * (terminalLayout j m h).stride
  | .inr (.inr ⟨i,v⟩) => h i * (1 + 2*PaidBox.arity e i v)

private noncomputable def multiplier : TemplateSite e → ℕ
  | .inl _ => Fintype.card (Fin D × Bool) * Fintype.card (Fin D × Bool)
  | .inr (.inl _) => 2 * Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)
  | .inr (.inr ⟨i,v⟩) => 1 + 2*PaidBox.arity e i v

/-- A common multiplier fixed by the paid identity, before any public branch
or tested output tile. -/
noncomputable def bound := (∑ v : TemplateSite e, sparse e v) + ∑ v : TemplateSite e, multiplier e v

private theorem sparse_le (v : TemplateSite e) : sparse e v ≤ bound e :=
  (single_le_sum (fun z _ => Nat.zero_le (sparse e z)) (mem_univ v)).trans (Nat.le_add_right _ _)

private theorem multiplier_le (v : TemplateSite e) : multiplier e v ≤ bound e :=
  (single_le_sum (fun z _ => Nat.zero_le (multiplier e z)) (mem_univ v)).trans (Nat.le_add_left _ _)

/-- Physical cost summed at just one end of each incident cable. -/
private noncomputable def endAt {E V : Type*} [Fintype E] (w : E → ℕ) (endSite : E → V) (v : V) :=
  ∑ z, if endSite z = v then w z else 0

private theorem endAt_sum {E V : Type*} [Fintype E] [Fintype V] (w : E → ℕ)
    (endSite : E → V) (test : V → Prop) :
    testedWidth (endAt w endSite) test = testedWidth w (fun z => test (endSite z)) := by
  unfold testedWidth endAt
  calc
    _ = ∑ v, ∑ z, if endSite z = v then (if test v then w z else 0) else 0 := by
      apply sum_congr rfl
      intro v _
      by_cases h : test v <;> simp [h]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      simp

private theorem tested_add {E : Type*} [Fintype E] (f g : E → ℕ) (p : E → Prop) :
    testedWidth (fun x => f x + g x) p = testedWidth f p + testedWidth g p := by
  unfold testedWidth
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : p x <;> simp [h]

private theorem tested_mul {E : Type*} [Fintype E] (c : ℕ) (f : E → ℕ) (p : E → Prop) :
    testedWidth (fun x => c * f x) p = c * testedWidth f p := by
  unfold testedWidth
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases h : p x <;> simp [h]

private theorem sub_sum {I E : Type*} [Fintype I] [Fintype E] (f : I ↪ E) (w : E → ℕ) :
    ∑ i, w (f i) ≤ ∑ z, w z := by
  rw [← sum_map univ f w]
  exact sum_le_sum_of_subset (subset_univ _)

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev L := (output e p bin perm positive first q).layout
private noncomputable abbrev matched := blocks p.layout bin perm m

/-- Physical charge of the newly emitted sites alone. All variable hook ranges
and any retained input directories may be charged separately. -/
noncomputable def charge (ex : Bool) : (L e p bin perm positive first q).Site → ℕ
  | .inl _ => 0
  | .inr ⟨a,v⟩ => sparse e v + if ex then volume e (matched (m := m) p bin perm a) (q a).val v else 0

omit [Fintype P] in
private theorem spoke_le (a : A) (u : Fin D × Bool) :
    let G := L e p bin perm positive first q
    matched (m := m) p bin perm a * Nat.clog 2 e.count ≤ endAt (fun z => recordCost true (G.width z))
      G.src (.inr ⟨a,.inl ()⟩) ∧
    matched (m := m) p bin perm a * Nat.clog 2 e.count ≤ endAt (fun z => recordCost true (G.width z))
      G.dst (.inr ⟨a,.inr (.inl u)⟩) := by
  let G := L e p bin perm positive first q
  let z : G.Edge := .inr (.inr ⟨a,.inl u⟩)
  have atEnd (get : G.Edge → G.Site) : G.width z ≤ endAt (fun z => recordCost true (G.width z)) get (get z) := by
    have h := single_le_sum (fun x _ => Nat.zero_le
      (if get x = get z then recordCost true (G.width x) else 0)) (mem_univ z)
    exact (Nat.le_add_left _ 1).trans (by simpa only [endAt,ite_true,recordCost] using h)
  exact ⟨atEnd G.src,atEnd G.dst⟩

omit [Fintype P] in
private theorem feeders_le (a : A) (u : Fin D × Bool) :
    let G := L e p bin perm positive first q
    matched (m := m) p bin perm a * m ≤ endAt (fun z => recordCost true (G.width z))
      G.src (.inr ⟨a,.inr (.inl u)⟩) := by
  let G := L e p bin perm positive first q
  let v : G.Site := .inr ⟨a,.inr (.inl u)⟩
  let f : Fin e.count ↪ G.Edge := ⟨fun i => .inr (.inr ⟨a,.inr (.inl (i,u))⟩), by
    intro i k h
    have hk := congrArg (fun z : G.Edge => match z with
      | .inr (.inr ⟨_,.inr (.inl (t,_))⟩) => some t | _ => none) h
    exact Option.some.inj hk⟩
  let cost (z : G.Edge) := if G.src z = v then recordCost true (G.width z) else 0
  have hval (i : Fin e.count) : (q a).val i * m ≤ cost (f i) := by
    change _ ≤ if v = v then 1 + (q a).val i * m else 0
    simp
  rw [← profileCounts_total e (matched (m := m) p bin perm) q a, sum_mul]
  exact (sum_le_sum (s := univ) fun i _ => hval i).trans (sub_sum f cost)

omit [Fintype P] in
private theorem volume_le (a : A) (v : TemplateSite e) :
    let G := L e p bin perm positive first q
    let u : G.Site := .inr ⟨a,v⟩
    volume e (matched (m := m) p bin perm a) (q a).val v ≤ bound e *
      (bankUses e (matched (m := m) p bin perm a) (q a).val v +
        endAt (fun z => recordCost true (G.width z)) G.src u +
        endAt (fun z => recordCost true (G.width z)) G.dst u) := by
  dsimp only
  let G := L e p bin perm positive first q
  let j := matched (m := m) p bin perm a
  let C := bound e
  rcases v with o | u | ⟨i,v⟩
  · cases o
    have hs := (spoke_le e p bin perm positive first q a first).1
    have hc := multiplier_le e (.inl ())
    rw [volume, originStride, ← Nat.mul_assoc (Fintype.card (Fin D × Bool)) (Fintype.card (Fin D × Bool))]
    apply Nat.mul_le_mul hc
    apply hs.trans
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  · let R := Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)
    let s := endAt (fun z => recordCost true (G.width z)) G.src (.inr ⟨a,.inr (.inl u)⟩)
    let d := endAt (fun z => recordCost true (G.width z)) G.dst (.inr ⟨a,.inr (.inl u)⟩)
    have hs : j*m ≤ s := feeders_le e p bin perm positive first q a u
    have hd : j*Nat.clog 2 e.count ≤ d := (spoke_le e p bin perm positive first q a u).2
    have hc : 2*R ≤ C := multiplier_le e (.inr (.inl u))
    change R * (terminalLayout j m (q a).val).stride ≤ C*(0+s+d)
    rw [terminalStride _ _ _ (profileCounts_total e _ q a), zero_add]
    have hslots : j*(Nat.clog 2 e.count + 2*m) ≤ 2*(s+d) := by
      rw [Nat.mul_add, Nat.mul_left_comm j 2]
      omega
    exact (Nat.mul_le_mul_left R hslots).trans
      ((by rw [← Nat.mul_assoc, Nat.mul_comm R 2] : R*(2*(s+d)) = (2*R)*(s+d)).le.trans
        (Nat.mul_le_mul_right _ hc))
  · have hc := multiplier_le e (.inr (.inr ⟨i,v⟩))
    rw [volume,Nat.mul_comm ((q a).val i)]
    exact Nat.mul_le_mul hc (by dsimp only [bankUses]; omega)

/-- For any tile test, the actual new record and bit budgets are bounded by a fixed
multiple of the corresponding physical local record count of the sewn output.
The expanded mode charges every box visit and its two allocated bit regions. -/
theorem tile_le (ex : Bool) (prior payload : p.layout.Site → ℕ)
    (test : (L e p bin perm positive first q).Site → Prop) :
    let G := L e p bin perm positive first q
    let hist := Sum.elim prior (fun _ => 0)
    let pay := Sum.elim payload (fun z => bankUses e (matched (m := m) p bin perm z.1) (q z.1).val z.2)
    testedWidth (charge e p bin perm positive first q ex) test ≤ bound e * localRecords G ex hist pay test := by
  let G := L e p bin perm positive first q
  let hist : G.Site → ℕ := Sum.elim prior (fun _ => 0)
  let pay : G.Site → ℕ := Sum.elim payload (fun z => bankUses e (matched (m := m) p bin perm z.1) (q z.1).val z.2)
  let boxes (v : G.Site) := boxCost ex (hist v) (pay v)
  let wc (z : G.Edge) := recordCost ex (G.width z)
  let mass (v : G.Site) := boxes v + endAt wc G.src v + endAt wc G.dst v
  have h (v : SiteShape e p A) : charge e p bin perm positive first q ex v ≤ bound e * mass v := by
    rcases v with old | ⟨a,v⟩
    · exact Nat.zero_le _
    · cases ex with
      | false =>
        simp only [charge, Bool.false_eq_true, ite_false, add_zero]
        apply (sparse_le e v).trans
        change bound e ≤ bound e * (1 + _ + _)
        exact Nat.le_mul_of_pos_right _ (by omega)
      | true =>
        have hvol := volume_le e p bin perm positive first q a v
        have hs := sparse_le e v
        let payloadHere := bankUses e (matched (m := m) p bin perm a) (q a).val v
        let c := fun z : G.Edge => recordCost true (G.width z)
        let s := endAt c G.src (.inr ⟨a,v⟩)
        let d := endAt c G.dst (.inr ⟨a,v⟩)
        refine (Nat.add_le_add hs hvol).trans_eq ?_
        change bound e + bound e*(payloadHere+s+d) = bound e*((0+(1+payloadHere))+s+d)
        ring
  have hm : testedWidth (charge e p bin perm positive first q ex) test ≤
      testedWidth (fun v => bound e * mass v) test := by
    apply sum_le_sum
    intro v _
    by_cases hv : test v <;> simp [hv,h v]
  rw [tested_mul] at hm
  apply hm.trans (Nat.mul_le_mul_left _ ?_)
  change testedWidth (fun v => boxes v + endAt wc G.src v + endAt wc G.dst v) test ≤ localRecords G ex hist pay test
  rw [tested_add,tested_add,endAt_sum,endAt_sum]
  exact Nat.le_add_right _ _

/-- Any metadata fixed by one template site can be charged to that site's compulsory
physical box record. The same bound applies to any set of tiles and either mode. -/
theorem static_tile_le (cost : TemplateSite e → ℕ) (ex : Bool)
    (prior payload : (L e p bin perm positive first q).Site → ℕ)
    (test : (L e p bin perm positive first q).Site → Prop) :
    let G := L e p bin perm positive first q
    testedWidth (Sum.elim (fun _ : p.layout.Site => 0) (fun z : Σ _ : A, TemplateSite e => cost z.2)) test ≤
      (∑ v : TemplateSite e, cost v) * localRecords G ex prior payload test := by
  let G := L e p bin perm positive first q
  let bo (v : G.Site) := boxCost ex (prior v) (payload v)
  let C := ∑ v : TemplateSite e, cost v
  have h (v : SiteShape e p A) : Sum.elim (fun _ => 0) (fun z : Σ _ : A, TemplateSite e => cost z.2) v
      ≤ C * bo v := by
    rcases v with v | ⟨a,v⟩
    · exact Nat.zero_le _
    · have hc : cost v ≤ C := single_le_sum (fun x _ => Nat.zero_le (cost x)) (mem_univ v)
      exact hc.trans (Nat.le_mul_of_pos_right _ (by dsimp [bo,boxCost,recordCost]; omega))
  have htest : testedWidth (Sum.elim (fun _ : p.layout.Site => 0) (fun z : Σ _ : A, TemplateSite e => cost z.2)) test ≤ testedWidth (fun v => C * bo v) test := by
    apply sum_le_sum
    intro v _
    by_cases hv : test v <;> simp [hv,h v]
  rw [tested_mul] at htest
  refine htest.trans (Nat.mul_le_mul_left _ ?_)
  change testedWidth bo test ≤ testedWidth bo test + _ + _ + _
  omega

/-- An individual seed site's complete expanded charge is bounded by the
uniform tile cap at its own location. -/
theorem site_le {T : Type*} (tile : (L e p bin perm positive first q).Site → T)
    (prior payload : p.layout.Site → ℕ) (M : ℕ)
    (cap : ∀ t, localRecords (L e p bin perm positive first q) true
      (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun z => bankUses e (matched (m := m) p bin perm z.1) (q z.1).val z.2))
      (fun v => tile v = t) ≤ M)
    (a : A) (v : TemplateSite e) :
    sparse e v + volume e (matched (m := m) p bin perm a) (q a).val v ≤ bound e * M := by
  let G := L e p bin perm positive first q
  let u : G.Site := .inr ⟨a,v⟩
  let c := charge e p bin perm positive first q true
  have ht := tile_le e p bin perm positive first q true prior payload (fun z => tile z = tile u)
  have hu := single_le_sum (fun z _ => Nat.zero_le (if tile z = tile u then c z else 0)) (mem_univ u)
  exact (by simpa only [testedWidth,ite_true] using hu : c u ≤ testedWidth c (fun z => tile z = tile u)).trans
    (ht.trans (Nat.mul_le_mul_left _ (cap (tile u))))

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankShift

/-! # Relocation and ties to the owning cell's physical assignment bank

A public site prefix locates the complete auxiliary subbank inside its cell.
All descriptor tests are invariant under that change of origin. Additional
strided equalities tie the occupied auxiliary rows to their physical data.
Together with the zero suffixes these equalities determine every guessed bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Relocate both ports of one occurrence-routing rule. -/
def Route.shift (r : Route) (off : ℕ) : Route :=
  { r with original := r.original.shift off, compact := r.compact.shift off }

/-- Move every absolute bit address in the record by the owning site's prefix. -/
def Record.shift (r : Record) (off : ℕ) : Record :=
  match r with
  | .zero n w p => .zero n w (p.shift off)
  | .equal n w s t => .equal n w (s.shift off) (t.shift off)
  | .box id base n d => .box id (off+base) n d
  | .profile n s w p rs => .profile n (s.shift off) w p (rs.map (fun r => r.shift off))

private theorem word_shift (bank : ℕ → Bool) (off : ℕ) (xs : List ℕ) :
    word bank (xs.map (off+·)) = word (fun t => bank (off+t)) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,word,ih]

private theorem label_shift (bank : ℕ → Bool) (off : ℕ) (p : Port) (w i : ℕ) :
    label bank (p.shift off) w i = label (fun t => bank (off+t)) p w i := by
  unfold label
  rw [← word_shift]
  congr 1
  simp [Port.lanes,Function.comp_def]

private theorem earlier_shift (bank : ℕ → Bool) (off : ℕ) (p : Port) (w t i : ℕ) :
    earlier bank (p.shift off) w t i = earlier (fun n => bank (off+n)) p w t i := by
  simp only [earlier,funext (label_shift bank off p w)]

/-- A record at the relocated address reads exactly its original site-local assignment. -/
theorem Record.valid_shift (r : Record) (boxes : List (List Factor)) (bank : ℕ → Bool) (off : ℕ) :
    (r.shift off).Valid boxes bank ↔ r.Valid boxes (fun t => bank (off+t)) := by
  cases r with
  | zero n w p => simp [Record.shift,Record.Valid,zeroValid]
  | equal n w s t => simp [Record.shift,Record.Valid,equalValid]
  | box id base n d => rfl
  | profile n s w p rs =>
    simp only [Record.shift,Record.Valid,profileValid,label_shift,earlier_shift,List.forall_mem_map,
      Route.shift,Port.atBit_shift]

end CellSparse

namespace Packing.BankCircuit

open Crossing.Profile.Cell CellSparse
open scoped Classical

variable {R : Type*} [Fintype R] (L : BankLayout R)

/-- One whole-bundle tie from a canonical physical port to its occupied auxiliary row. -/
noncomputable def tie (off : ℕ) (canonical : R → Port) (r : R) : Record :=
  .equal (L.copies r) (L.lanes r) (canonical r) ((L.port r).shift off)

/-- The endpoint comparisons generated by a strided tie are exactly the physical data
equalities for all occupied bits, including zero-width rows. -/
theorem tie_valid (off : ℕ) (canonical : R → Port) (r : R) (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (tie L off canonical r).Valid boxes bank ↔
      ∀ (i : Fin (L.copies r)) (k : Fin (L.lanes r)),
        bank (off + (L.port r).atBit i k) = bank ((canonical r).atBit i k) := by
  constructor
  · intro h i k
    exact ((Port.atBit_shift _ _ _ _).symm ▸ (h i i.isLt k k.isLt).symm)
  · intro h i hi k hk
    simpa only [Port.atBit_shift] using (h ⟨i,hi⟩ ⟨k,hk⟩).symm

/-- The cell's canonical wires, each stored once, determine every auxiliary slot
after applying the sparse ties and relocated suffix pins. -/
theorem tiedBank_unique (off : ℕ) (canonical : R → Port) (boxes : List (List Factor)) (bank : ℕ → Bool)
    (htie : ∀ r, (tie L off canonical r).Valid boxes bank)
    (hpad : ∀ r, ((padding L r).shift off).Valid boxes bank)
    {i : ℕ} (hi : i < Fintype.card R * L.stride) :
    bank (off+i) = paddedBank L (fun r n k => bank ((canonical r).atBit n k)) i := by
  apply padded_unique L _ boxes (fun t => bank (off+t)) _ _ hi
  · exact fun r => (Record.valid_shift _ _ _ _).mp (hpad r)
  · exact fun r => (tie_valid L off canonical r boxes bank).mp (htie r)

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACompactWriteLoop

/-!
# Reading a payload word and writing its two framed bits

The native iteration checks that the word read from shared memory is a Boolean
digit, emits a tag and that digit, and advances its source index. Disjoint
source and output intervals keep earlier stores from changing the next read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactWrite

open VPVNP.BurstRAM

/-- Natural values of the target packed words, extended by zero. -/
def targetWords (w : ℕ) (xs : List Bool) (k : ℕ) : ℕ := (((CompactFrame.pack w xs)[k]?).getD 0).val

/-- One Boolean-valued source word for each payload digit, in input order. -/
def Source {w : ℕ} (original : Memory w) (src : ℕ) (xs : List Bool) : Prop :=
  ∀ i (hi : i < xs.length), (original (src+i)).val = xs[i].toNat

/-- The half-open source and destination intervals are separated in either order. -/
def Disjoint (src n dst count : ℕ) : Prop := src+n ≤ dst ∨ dst+count ≤ src

private def readDigit : List Code :=
  [.binary .add 12 3 6, .load 11 12, .ifEq 11 0 .nop (requireEq 11 1)]

private def writeDigit : List Code := [emit 1, emit 11, .binary .add 6 6 1]

private theorem read_run {w src dst i : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} (xs : List Bool) (original : Memory w) (hw : 0 < w)
    (hi : i < xs.length) (source : Source original src xs)
    (separate : Disjoint src xs.length dst (CompactFrame.pack w xs).length)
    (srcFit : src+xs.length ≤ 2^w) (h : Ready w src xs.length dst i (.ofWords s m))
    (a : At w dst (targetWords w xs) (readings original) (2*i) (.ofWords s m)) :
    BoundedRun pub macros (.block readDigit) s m (Code.block readDigit).slots (fun z =>
      Ready w src xs.length dst i z ∧ At w dst (targetWords w xs) (readings original) (2*i) z ∧
        z.reg 11 = xs[i].toNat) := by
  let z := NatState.ofWords s m
  let env := readings pub
  have fit : src+i < 2^w := by omega
  have outside : ¬ (dst ≤ src+i ∧ src+i-dst < (2*i)/w) := by
    have bound := CompactFrame.word_in_range hw xs (2*i) (by omega)
    rcases separate with left | right <;> omega
  have bit : z.mem (src+i) = xs[i].toNat := by
    change (NatState.ofWords s m).mem (src+i) = _
    rw [a.memory, image, ite_eq_right outside]
    exact source i hi
  have hz : z.reg 0 = 0 := h.zero
  have ho : z.reg 1 = 1 := h.one
  have hs : z.reg 3 = src := h.source
  have hi' : z.reg 6 = i := h.index
  let result : NatState := ⟨Function.update (Function.update z.reg 12 (src+i)) 11 xs[i].toNat, z.mem⟩
  have spec : (Code.block readDigit).fixedSafe w env z ∧ (Code.block readDigit).fixedEval env z = result := by
    cases hb : xs[i] <;> simp (config := {decide := true}) [readDigit, Code.block, requireEq,
      Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp,
      hz, ho, hs, hi', fit, bit, hb, result]
  apply (Code.runFixed (.block readDigit) pub macros s m spec.1).mono le_rfl
  rintro _ rfl
  change Ready w src xs.length dst i ((Code.block readDigit).fixedEval env z) ∧ _
  rw [spec.2]
  constructor
  · constructor <;> simp (config := {decide := true}) [result, h.zero, h.one, h.width, h.source,
      h.length, h.destination, h.index, z]
  · constructor
    · constructor <;> simp (config := {decide := true}) [result, z, a.address, a.used, a.value, a.place, a.memory]
    · simp [result]

private theorem increment_run {w src n dst i j : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} (words original : ℕ → ℕ) (more : i < n)
    (h : Ready w src n dst i (.ofWords s m)) (a : At w dst words original j (.ofWords s m)) :
    BoundedRun pub macros (.binary .add 6 6 1) s m (Code.binary .add 6 6 1).slots
      (fun z => Ready w src n dst (i+1) z ∧ At w dst words original j z) := by
  have fit := h.length.symm.trans_lt (s 4).isLt
  have safe : (Code.binary .add 6 6 1).fixedSafe w (readings pub) (.ofWords s m) := by
    change (NatState.ofWords s m).reg 6 + (NatState.ofWords s m).reg 1 < 2^w
    rw [h.index, h.one]
    omega
  apply (Code.runFixed _ pub macros s m safe).mono le_rfl
  rintro _ rfl
  constructor
  · constructor <;> simp (config := {decide := true}) [Code.fixedEval, Code.evalNat, addressOp,
      h.zero, h.one, h.width, h.source, h.length, h.destination, h.index]
  · constructor <;> simp (config := {decide := true}) [Code.fixedEval, Code.evalNat,
      a.address, a.used, a.value, a.place, a.memory]

/-- One physical loop iteration reads a genuine source digit and emits its
presence tag followed by its value. The exact packed-word prefix and register
invariants advance by two bits and one input word. -/
theorem step_run {w src dst i : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} (xs : List Bool) (original : Memory w)
    (hw : 0 < w) (hi : i < xs.length) (source : Source original src xs)
    (separate : Disjoint src xs.length dst (CompactFrame.pack w xs).length)
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w xs).length ≤ 2^w)
    (h : Ready w src xs.length dst i (.ofWords s m))
    (a : At w dst (targetWords w xs) (readings original) (2*i) (.ofWords s m)) :
    BoundedRun pub macros step s m step.slots (fun z =>
      Ready w src xs.length dst (i+1) z ∧ At w dst (targetWords w xs) (readings original) (2*(i+1)) z) := by
  let words := targetWords w xs
  have fits (k : ℕ) : words k < 2^w := (((CompactFrame.pack w xs)[k]?).getD 0).isLt
  have room (j : ℕ) (hj : j ≤ 2*xs.length) : dst+j/w < 2^w := by
    have bound := CompactFrame.word_in_range hw xs j hj
    omega
  have bits (j : ℕ) : (words (j/w)).testBit (j%w) = CompactFrame.letter xs j :=
    CompactFrame.atWord_bit hw xs j
  let read := read_run (pub := pub) (macros := macros) xs original hw hi source separate srcFit h a
  have next (u : Bank w) (mu : Memory w) (hu : Ready w src xs.length dst i (.ofWords u mu))
      (au : At w dst words (readings original) (2*i) (.ofWords u mu)) (data : (u 11).val = xs[i].toNat) :
      BoundedRun pub macros (.block writeDigit) u mu (Code.block writeDigit).slots (fun z =>
        Ready w src xs.length dst (i+1) z ∧ At w dst words (readings original) (2*(i+1)) z) := by
    have tag : (u 1).val = ((words ((2*i)/w)).testBit ((2*i)%w)).toNat := by
      rw [bits, CompactFrame.letter_tag xs hi]
      exact hu.one
    apply (emit_run (pub := pub) (macros := macros) 1 words _ hw (fits _) (room _ (by omega)) hu au tag).seq
    rintro v mv ⟨hv, av, saved⟩
    have digit : (v 11).val = ((words ((2*i+1)/w)).testBit ((2*i+1)%w)).toNat := by
      rw [bits, CompactFrame.letter_data xs hi]
      exact saved.trans data
    apply (emit_run (pub := pub) (macros := macros) 11 words _ hw (fits _) (room _ (by omega)) hv av digit).seq
    rintro b mb ⟨hb, ab, _⟩
    rw [show 2*(i+1) = 2*i+1+1 by omega]
    exact increment_run words _ hi hb ab
  obtain ⟨es, t, mt, run, bound, post⟩ := read.seq (fun u mu hr => next u mu hr.1 hr.2.1 hr.2.2)
  exact ⟨es, t, mt, (Runs.block_append_iff (a := readDigit) (b := writeDigit) (by decide) (by decide)).2 run,
    bound, post⟩

end RoutingISA.CompactWrite

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDescriptorPlacementFrame

/-! # Placing dynamically typed segment rows

A finite catalog assigns a displacement table to each relative descriptor.
The row carries its catalog index in one-hot form. All coordinates of the
output consult the same index and the same tuple of deck translations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

private noncomputable def selectBit {T X Y : Type*} [Fintype T] (j : Y) :
    Expr ((T ⊕ X) ⊕ (Σ _ : T, Y)) :=
  Expr.disjoin (Finset.univ.toList.map fun t : T =>
    .and (.input (.inl (.inl t))) (.input (.inr ⟨t,j⟩)))

private theorem selectBit_size {T X Y : Type*} [Fintype T] (j : Y) :
    (selectBit (T := T) (X := X) j).size ≤ 4*Fintype.card T+1 := by
  apply (Expr.size_disjoin_le _ 3 ?_).trans
  · simp [mul_comm]
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    rfl

/-- Dispatch a family of shared circuits on a one-hot type index. -/
theorem catalogDispatch {T X Y : Type*} [Fintype T] [DecidableEq T] [Fintype X] [Fintype Y]
    (rows : T → Frame X Y) :
    ∃ f : Frame (T ⊕ X) Y,
      f.size ≤ 1 + ∑ t, (rows t).size + Fintype.card Y*(4*Fintype.card T+1) ∧
      ∀ t x, f.eval (Sum.elim (fun u => decide (u=t)) x) = (rows t).eval x := by
  let fromRow := Frame.initial (Sum.inr : X → T ⊕ X)
  let bank (t : T) := (rows t).subst fromRow
  obtain ⟨p,hs,he⟩ := Crossing.exists_parallelFrames bank
  refine ⟨p.withInput.step selectBit, ?_, ?_⟩
  · have h := Frame.step_size_le p.withInput (selectBit (Y := Y)) _ selectBit_size
    exact h.trans (Nat.add_le_add_right (by simpa only [Frame.withInput_size,bank,
      Frame.subst_size,fromRow,Frame.initial_size,zero_add] using hs) _)
  · intro t x
    let v := Sum.elim (fun u => decide (u=t)) x
    have hi : fromRow.eval v = x := funext fun j => by simp [fromRow,v]
    have hbank (u : T) (j : Y) : p.withInput.eval v (.inr ⟨u,j⟩) = (rows u).eval x j := by
      rw [Frame.withInput_eval_inr,he,Frame.subst_eval,hi]
    have htype (u : T) : p.withInput.eval v (.inl (.inl u)) = decide (u=t) := by
      rw [Frame.withInput_eval_inl]; rfl
    funext j
    rw [Frame.step_eval]
    apply Bool.eq_iff_iff.mpr
    change (selectBit j).eval (p.withInput.eval v) = true ↔ (rows t).eval x j = true
    simp [selectBit,Expr.eval_disjoin_true,Expr.eval,htype,hbank]

/-- A finite type tag selects the displacement table dynamically in one
product-placement frame. The gate bound is uniform in the tables and the
permutation of the surface factors. -/
theorem descriptorPlacement_frames {T : Type*} [Fintype T] [DecidableEq T] {q a : ℕ}
    {g : Fin q → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) :
    ∃ C e : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (perm : Equiv.Perm (Fin q))
      (offset : T → Fin q → Deck (1+2*a) → Deck (d+2*a)),
      ∃ f : Frame (T ⊕ (ProductSlots q (d+2*a) ⊕ ProductSlots q (d+2*a+2*a)))
        (ProductSlots q (d+2*a)), f.size ≤ C*(d+1)^e ∧ ∀ t shift x,
      f.eval (Sum.elim (fun u => decide (u=t)) (Sum.elim (productWires _ shift) (productWires _ x))) =
        productWires _ (translatedProductPlacement hg hd perm (offset t) shift x) := by
  obtain ⟨M,m,hM⟩ := translatedProductPlacement_frames hg
  let A := Fintype.card T
  let out : TimeBound := TimeBound.variable + .const (2*a)
  let bound : TimeBound := 1 + .const (A*M) * TimeBound.variable^m +
    .const (90*q*(4*A+1)) * out
  obtain ⟨C,e,_,_,hb⟩ := bound.growth
  refine ⟨C,e,?_⟩
  intro d hd perm offset
  let l := d+2*a
  choose row hsize heval using fun t => hM d hd perm (offset t)
  obtain ⟨f,hf,he⟩ := catalogDispatch row
  refine ⟨f, ?_, ?_⟩
  · have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hsize i)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
    have ho : out.eval (d+1) = l+1 := by simp [out,l]; omega
    have hh := hb (d+1) (by omega)
    simp only [bound,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,TimeBound.eval_pow,
      TimeBound.eval_variable,TimeBound.eval_numeral,ho] at hh
    apply hf.trans
    calc
      _ ≤ 1 + (A * (M*(d+1)^m)) + Fintype.card (ProductSlots q l)*(4*A+1) :=
        Nat.add_le_add_right (Nat.add_le_add_left hs _) _
      _ = 1 + (A*M)*(d+1)^m + (90*q*(4*A+1))*(l+1) := by
        simp [ProductSlots,Slots,width]; ring
      _ ≤ _ := hh
  · intro t shift x
    rw [he,heval]

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicEndpointIndex

/-! # Fixed pin order for the three old-band rectangles and the paid seed bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing SeedIntervals StaticRows

/-- All band codes occur in the rectangle, including the tail at code zero. -/
noncomputable def bandEquiv (D : ℕ) : Band D ≃ Fin (2*D+1) :=
  Equiv.ofBijective (bandRow D) <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨(bandRow D).injective, by simp [Band,Nat.mul_comm,Nat.add_comm]⟩

private def oldRect (n D : ℕ) : Serializer.Row n D ≃ (Fin 3 × (Fin n × Band D)) where
  toFun r := (r.2.2,r.1,r.2.1)
  invFun r := (r.2.1,r.2.2,r.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] {nSeeds : ℕ}

/-- The cable pin permutation is fixed by the rectangle capacities and the seed numbering.
It is independent of the old occupancy, the current geometry, and the histogram branch. -/
noncomputable def candidateEquiv (n : ℕ) (seed : A ≃ Fin nSeeds) :
    Serializer.Row n D ⊕ (A × TemplateEdge e) ≃ Fin (edgeCapacity e n nSeeds) :=
  let old := (oldRect n D).trans (((Equiv.refl (Fin 3)).prodCongr
    (((Equiv.refl (Fin n)).prodCongr (bandEquiv D)).trans finProdFinEquiv)).trans finProdFinEquiv)
  let bank := (seed.prodCongr (Fintype.equivFin (TemplateEdge e))).trans finProdFinEquiv
  ((old.sumCongr bank).trans finSumFinEquiv).trans (finCongr (by unfold edgeCapacity; ring))

omit [Fintype A] in
/-- Every old-band input pin is the corresponding static candidate, including its holes. -/
theorem candidateEquiv_old (n : ℕ) (seed : A ≃ Fin nSeeds) (r : Serializer.Row n D) :
    candidateEquiv e n seed (.inl r) = bandCandidate e nSeeds r.2.2 r.1 r.2.1 := by
  apply Fin.ext
  rw [bandCandidate_val]
  change (bandRow D r.2.1).val + (2*D+1)*r.1.val + (n*(2*D+1))*r.2.2.val = _
  ring

variable [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

/-- Every paid-bank input pin occupies the corresponding physical cable row. -/
theorem candidateEquiv_bank {n : ℕ} (old : p.layout.Edge ↪ Fin n) (seed : A ≃ Fin nSeeds)
    (a : A) (u : TemplateEdge e) :
    candidateEquiv e n seed (.inr (a,u)) = edgeRows e p bin perm old seed.toEmbedding (.inr (.inr ⟨a,u⟩)) := by
  apply Fin.ext
  rw [bankRow]
  change 3*(n*(2*D+1)) + ((Fintype.equivFin (TemplateEdge e) u).val + Fintype.card (TemplateEdge e)*(seed a).val) = _
  simp only [Equiv.toEmbedding_apply]
  ring

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicEndpointSemantics

/-!
# Endpoint reads in the public rows of a sewn pack

The query index is the stable public cable number. The padded network stores the
corresponding edge at the inverse of the allocator's naming permutation. Both
endpoints of an unused row therefore read its reserved site, and its width is zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints

open Crossing Packing.Names ParseBatchSort
open scoped Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {S E k w : ℕ} (site : N.Site ↪ Fin S) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)
variable {B : Type*}

/-- Padded layout endpoint addressed by a public row and a source/destination bit. -/
noncomputable def storedSite (i : Fin E) (source : Bool) : Fin S :=
  let L := Packing.Names.layout N rows dummy
  site (if source then L.src (rowSlot i) else L.dst (rowSlot i))

/-- Cable width read at a stable public name, including padding. -/
noncomputable def storedWidth (i : Fin E) : ℕ :=
  (Packing.Names.layout N rows dummy).width (rowSlot i)

/-- The actual live addresses and widths agree with the named padded network. -/
structure Represents (x : Inputs B S E k w → Bool) : Prop where
  /-- Both dynamic address words name the corresponding endpoints. -/
  addresses : ∀ i side, address x i side = (storedSite N site rows dummy i side).val
  /-- Width is read from its independent surviving cable column. -/
  widths : ∀ i, value (fun j => x (.inr (i,.inl j))) = storedWidth N rows dummy i

private theorem storedSite_occupied (e : N.Edge) (side : Bool) :
    storedSite N site rows dummy (rows e) side = site (if side then N.src e else N.dst e) := by
  cases side
  · exact congrArg site (dst_slot N rows dummy e)
  · exact congrArg site (src_slot N rows dummy e)

private theorem storedSite_unused (i : Fin E) (hi : i ∉ Set.range rows) (side : Bool) :
    storedSite N site rows dummy i side = site (dummy (rowSlot i)) := by
  cases side
  · exact congrArg site (unused_row N rows dummy i hi).2.1
  · exact congrArg site (unused_row N rows dummy i hi).1

/-- Row-wise field values suffice to present a complete padded cable table. This criterion
also applies to live circuit outputs that were produced by a previous shortening round. -/
theorem represents_of_rows {x : Inputs B S E k w → Bool}
    (occupied : ∀ e : N.Edge,
      (∀ side : Bool, address x (rows e) side = (site (if side then N.src e else N.dst e)).val) ∧
        value (fun j => x (.inr (rows e,.inl j))) = N.width e)
    (unused : ∀ i : Fin E, i ∉ Set.range rows →
      (∀ side, address x i side = (site (dummy (rowSlot i))).val) ∧
        value (fun j => x (.inr (i,.inl j))) = 0) :
    Represents N site rows dummy x := by
  constructor
  · intro i side
    by_cases hi : i ∈ Set.range rows
    · obtain ⟨e,rfl⟩ := hi
      exact ((occupied e).1 side).trans (congrArg Fin.val (storedSite_occupied N site rows dummy e side)).symm
    · exact ((unused i hi).1 side).trans (congrArg Fin.val (storedSite_unused N site rows dummy i hi side)).symm
  · intro i
    by_cases hi : i ∈ Set.range rows
    · obtain ⟨e,rfl⟩ := hi
      exact (occupied e).2.trans (width_slot N rows dummy e).symm
    · exact (unused i hi).2.trans (unused_row N rows dummy i hi).2.2.symm

/-- Canonical serialization of site data, stable endpoint IDs, and cable widths. -/
noncomputable def layoutInput (k w : ℕ) (data : Fin S → B → Bool) : Inputs B S E k w → Bool
  | .inl (s,b) => data s b
  | .inr (i,.inl j) => (storedWidth N rows dummy i).testBit (w-1-j.val)
  | .inr (i,.inr (side,j)) => (storedSite N site rows dummy i side).val.testBit (k-1-j.val)

/-- It suffices to bound the widths of occupied rows when serializing the padded network. -/
theorem represents_layoutInput (data : Fin S → B → Bool) (fit : S ≤ 2^k)
    (hwidth : ∀ e, N.width e < 2^w) :
    Represents N site rows dummy (layoutInput N site rows dummy k w data) := by
  constructor
  · intro i side
    exact (ParseRecords.bigValue_testBit k _).trans (Nat.mod_eq_of_lt ((storedSite N site rows dummy i side).isLt.trans_le fit))
  · intro i
    refine (ParseRecords.bigValue_testBit w _).trans (Nat.mod_eq_of_lt ?_)
    by_cases hi : i ∈ Set.range rows
    · obtain ⟨e,rfl⟩ := hi
      change (Packing.Names.layout N rows dummy).width (slot N rows e) < 2^w
      rw [width_slot]
      exact hwidth e
    · rw [storedWidth, (unused_row N rows dummy i hi).2.2]
      exact Nat.two_pow_pos _

variable [Fintype B]

/-- Both joined endpoint payloads and the forwarded width of one public cable. -/
def JoinedRow (fit : S ≤ 2^k) (x : Inputs B S E k w → Bool) (i : Fin E)
    (src dst : Fin S) (width : ℕ) : Prop :=
  let y := (join B w fit).eval x
  (∀ b, y (.inr ((i,true),b)) = x (.inl (src,b))) ∧
    (∀ b, y (.inr ((i,false),b)) = x (.inl (dst,b))) ∧
    value (fun j => y (.inl (.inr (i,.inl j)))) = width

variable {x : Inputs B S E k w → Bool}

/-- Bitwise reads in any legal public row, at its two actual padded endpoints. -/
theorem join_row (fit : S ≤ 2^k) (h : Represents N site rows dummy x) (i : Fin E) :
    JoinedRow fit x i (storedSite N site rows dummy i true) (storedSite N site rows dummy i false)
      (storedWidth N rows dummy i) := by
  refine ⟨fun b => join_bits fit x i true _ (h.addresses i true) b,
    fun b => join_bits fit x i false _ (h.addresses i false) b, ?_⟩
  simpa only [join_input] using h.widths i

/-- At the assigned public number both endpoints and the width are those of the original edge. -/
theorem join_occupied (fit : S ≤ 2^k) (h : Represents N site rows dummy x) (e : N.Edge) :
    JoinedRow fit x (rows e) (site (N.src e)) (site (N.dst e)) (N.width e) := by
  have result := join_row N site rows dummy fit h (rows e)
  rw [storedSite_occupied, storedSite_occupied] at result
  exact (width_slot N rows dummy e) ▸ result

/-- Substitute identified source, destination and width columns into the joined row. -/
theorem join_occupied_fields (fit : S ≤ 2^k) (h : Represents N site rows dummy x) (e : N.Edge)
    {src dst : N.Site} {width : ℕ} (hs : N.src e = src) (hd : N.dst e = dst) (hw : N.width e = width) :
    JoinedRow fit x (rows e) (site src) (site dst) width := by
  subst src dst width
  exact join_occupied N site rows dummy fit h e

/-- An unoccupied row reads its own reserved site at both ends and forwards width zero. -/
theorem join_unused (fit : S ≤ 2^k) (h : Represents N site rows dummy x) (i : Fin E)
    (hi : i ∉ Set.range rows) :
    JoinedRow fit x i (site (dummy (rowSlot i))) (site (dummy (rowSlot i))) 0 := by
  have result := join_row N site rows dummy fit h i
  rw [storedSite_unused N site rows dummy i hi, storedSite_unused N site rows dummy i hi] at result
  exact (unused_row N rows dummy i hi).2.2 ▸ result

end Shortening.PublicEndpoints

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep PublicEndpoints
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {nSites nEdges nSeeds k w : ℕ} {B : Type*} [Fintype B]
variable (oldSite : p.layout.Site ↪ Fin nSites) (oldEdge : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)

variable (fit : siteCapacity e nSites nSeeds ≤ 2^k)
variable {x : Inputs B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) k w → Bool}
variable (h : Represents (output e p bin perm positive first q).layout
  (siteRows e p oldSite seed) (edgeRows e p bin perm oldEdge seed) dummy x)

include h

/-- A retained interval joins to the sites of its old cable and forwards the interval's own width. -/
theorem join_retained
    (c : {c : (layout p.layout bin perm m).Edge // c ∉ (partition p.layout bin perm m).selected}) :
    JoinedRow fit x (edgeRows e p bin perm oldEdge seed (.inr (.inl c)))
      (siteRows e p oldSite seed (.inl (p.layout.src c.val.1))) (siteRows e p oldSite seed (.inl (p.layout.dst c.val.1)))
      ((layout p.layout bin perm m).width c.val) :=
  join_occupied (output e p bin perm positive first q).layout _ _ dummy fit h (.inr (.inl c))

/-- A bank cable joins to its template sites within its own seed's site rectangle. -/
theorem join_bank (a : A) (u : TemplateEdge e) :
    JoinedRow fit x (edgeRows e p bin perm oldEdge seed (.inr (.inr ⟨a,u⟩)))
      (siteRows e p oldSite seed (.inr ⟨a,templateSrc e u⟩)) (siteRows e p oldSite seed (.inr ⟨a,templateDst e u⟩))
      (templateWidth e (blocks p.layout bin perm m a) (q a).val u) := by
  have field := bank_fields e p bin perm positive first q a u
  exact join_occupied_fields (output e p bin perm positive first q).layout _ _ dummy fit h (.inr (.inr ⟨a,u⟩))
    field.1 field.2.1 field.2.2

/-- A selected interval hook joins its old endpoint to the seed terminal with the correct direction
and crossing sign, while the forwarded width agrees with the descriptor's span. -/
theorem join_hook (binName : A → ℕ) (a : A) (d : Fin D)
    (c : {c : p.layout.Edge // bin c = some (perm d a)}) (source : Bool) :
    JoinedRow fit x (edgeRows e p bin perm oldEdge seed (seedHook e p bin perm a d c source))
      (siteRows e p oldSite seed (.inl (if source then p.layout.src c.val else p.layout.dst c.val)))
      (siteRows e p oldSite seed (.inr ⟨a,.inr (.inl (d, if source then positive c.val else !(positive c.val)))⟩))
      ((descriptor p.layout bin perm m binName c (some (d,true))).span) := by
  have field := hook_fields e p bin perm positive first q binName a d c source
  exact join_occupied_fields (output e p bin perm positive first q).layout _ _ dummy fit h (seedHook e p bin perm a d c source)
    field.1 field.2.1 field.2.2

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end
