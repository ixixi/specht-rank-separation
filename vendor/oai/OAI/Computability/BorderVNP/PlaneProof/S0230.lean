module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0220
public import OAI.Computability.BorderVNP.PlaneProof.S0169
public import OAI.Computability.BorderVNP.PlaneProof.S0215
public import OAI.Computability.BorderVNP.PlaneProof.S0133
public import OAI.Computability.BorderVNP.PlaneProof.S0147
public import OAI.Computability.BorderVNP.PlaneProof.S0070
public import OAI.Computability.BorderVNP.PlaneProof.S0168
public import OAI.Computability.BorderVNP.PlaneProof.S0159

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorNativeFields

/-! # Genuine gap and live-field emissions of the sparse exterior writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM CellPacketEncode RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Compose two physical writes while retaining their exact memory images
and the instruction trace of the first pass. -/
theorem append_run {a b : Code} {s : Bank w} {m : Memory w} {d f : ℕ} {bs cs : List Bool}
    (first : BoundedRun pub mac a s m d (Output (.ofWords s m) bs))
    (rest : ∀ t mt es, Runs pub mac a s m es t mt → Output (.ofWords s m) bs (.ofWords t mt) →
      BoundedRun pub mac b t mt f (Output (.ofWords t mt) cs)) :
    BoundedRun pub mac (.seq a b) s m (d+f) (Output (.ofWords s m) (bs++cs)) := by
  obtain ⟨es,t,mt,r,hr,eff⟩ := first
  obtain ⟨fs,z,mz,g,hg,out⟩ := rest t mt es r eff
  exact ⟨_,z,mz,r.seq g,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hr hg),eff.append out⟩

/-- Physical preservation of the constants consumed by all field encoders. -/
theorem keeps_constants {c : Code} {s m t mt es} (r : Runs pub mac c s m es t mt)
    (h₀ : c.keeps 0=true) (h₁ : c.keeps 1=true) (h₂ : c.keeps 18=true)
    (h : Constants (readings s)) : Constants (readings t) :=
  ⟨(congrArg Fin.val (r.keepsReg h₀)).trans h.1,(congrArg Fin.val (r.keepsReg h₁)).trans h.2.1,
    (congrArg Fin.val (r.keepsReg h₂)).trans h.2.2⟩

/-- Write one list marker directly to shared memory. -/
theorem marker_run (v : Reg) (b : Bool) (s : Bank w) (m : Memory w) (const : Constants (readings s))
    (sep : v ≠ 20) (val : readings s v = b.toNat) (room : readings s 20+1<2^w) :
    BoundedRun pub mac (emit false v) s m 4 (Output (.ofWords s m) [b]) :=
  (emit_run false s m v sep b val const room).mono le_rfl fun _ h => ⟨h.cursor,h.mem⟩

/-- Encode an arbitrary fitting gap in time linear in its binary width. -/
theorem gap_run (s : Bank w) (m : Memory w) (a : ℕ) (const : Constants (readings s))
    (reg : readings s 16=a) (room : readings s 20+(codeWord a.bits).length<2^w) :
    BoundedRun pub mac gap s m (11*a.bits.length+3) (Output (.ofWords s m) (codeWord a.bits)) := by
  rw [codeWord_pair] at room ⊢
  simp only [List.length_append,List.length_singleton] at room
  have core := inner_run (pub:=pub) (macros:=mac) false a s m const reg
    (by change readings s 20+(pairWord a.bits).length<2^w; omega)
  apply (append_run (first := core.mono le_rfl fun z h => (⟨h.2.1,h.2.2⟩ : Output _ (pairWord a.bits) z))
    (f:=2) ?_).mono (by omega) fun _ h => h
  intro t mt es r eff
  have cursor : readings t 20=readings s 20+(pairWord a.bits).length := eff.cursor
  exact (CellPacketCopy.appendOne_run t mt (keeps_constants r (by decide) (by decide) (by decide) const)
    (by omega)).mono le_rfl fun _ h => ⟨h.cursor,h.mem⟩

/-- Read every true live bit once, quoting its value, then emit the delimiter. -/
theorem value_run (s : Bank w) (m : Memory w) (bs : List Bool) (const : Constants (readings s))
    (stop : readings s 15=readings s 14+bs.length) (input : CompactWrite.Source m (readings s 14) bs)
    (apart : CompactWrite.Disjoint (readings s 14) bs.length (readings s 20) (codeWord bs).length)
    (room : readings s 20+(codeWord bs).length<2^w) :
    BoundedRun pub mac value s m (7*bs.length+3) (Output (.ofWords s m) (codeWord bs)) := by
  rw [codeWord_pair] at apart room ⊢
  simp only [List.length_append,List.length_singleton] at apart room
  have core := CellPacketCopy.copy_run (pub:=pub) (macros:=mac) true s m bs const stop
    (fun i => input i i.isLt) (split_apart apart).1
    (by change readings s 20+(pairWord bs).length<2^w; omega)
  apply (append_run (first := core.mono le_rfl fun z h => (⟨h.2.2.1,h.2.2.2⟩ : Output _ (pairWord bs) z))
    (f:=2) ?_).mono (by omega) fun _ h => h
  intro t mt es r eff
  have cursor : readings t 20=readings s 20+(pairWord bs).length := eff.cursor
  exact (CellPacketCopy.appendOne_run t mt (keeps_constants r (by decide) (by decide) (by decide) const)
    (by omega)).mono le_rfl fun _ h => ⟨h.cursor,h.mem⟩

/-- An arbitrary disjoint raw source retains its bits after an encoded prefix. -/
theorem Output.source {s t : Bank w} {m mt : Memory w} {bs cs : List Bool}
    (effect : Output (.ofWords s m) bs (.ofWords t mt)) {addr : ℕ}
    (apart : CompactWrite.Disjoint addr cs.length (readings s 20) bs.length)
    (input : CompactWrite.Source m addr cs) : CompactWrite.Source mt addr cs := by
  intro i hi
  exact (effect.unchanged apart hi).trans (input i hi)

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalCellTraceBurst

/-! # A one-tape private field multiplier for the bit-major report burst

Each subtotal bit row visits the finite scalar table in order. A set bit multiplies
the current accumulator by the corresponding base. Between bit rows every base
is squared. The complete scan is finite control, including the accumulator ID.
The input is the ordinary terminated, padded compact RAM burst.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.Burst

open VPVNP.RAMTape VPVNP.BurstRAM CellMacro.StackTape TeamPrivateTape RoutingISA

/-- Finite control of a framed, one-input-stack scanner. -/
inductive State (k f : ℕ) where
  | tag (next : Fin (k+1)) (powers : Fin k → Fin f) (acc : Fin f)
  | bit (next : Fin k) (powers : Fin k → Fin f) (acc : Fin f)
  | done (acc : Fin f)
  | reject
  deriving Fintype

variable {F : Type*} [Field F] [Fintype F] {k : ℕ}

/-- The finite field IDs used by the scanner. -/
noncomputable abbrev idOf := Fintype.equivFin F

/-- Code scanning one framed subtotal bit at a time. Arithmetic takes place in the
finite transition table; no field operand is stored in an unbounded register. -/
noncomputable def code (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    StackCode (Fin 1) (State k (Fintype.card F))
  | .tag j powers acc =>
    if h : j.val < k then .pop 0 fun b => match b with
      | some true => .bit ⟨j.val,h⟩ powers acc
      | some false => .done acc
      | none => .reject
    else .goto (.tag 0 (fun i => idOf ((idOf.symm (powers i))^2)) acc)
  | .bit j powers acc => .pop 0 fun b => match b with
    | some set => .tag j.succ powers (if set then idOf (idOf.symm acc * idOf.symm (powers j)) else acc)
    | none => .reject
  | .done _ => .halt true
  | .reject => .halt false

/-- Field output attached to the one real successful terminal. -/
noncomputable def result : State k (Fintype.card F) → F
  | .done acc => idOf.symm acc
  | _ => 0

private abbrev store (xs : List Bool) : Stacks (Fin 1) := fun _ => xs

private theorem updateStore (xs ys : List Bool) : Function.update (store xs) 0 ys = store ys := by
  funext i
  exact Subsingleton.elim i 0 ▸ Function.update_self ..

private def framed (xs : List Bool) := xs.flatMap fun b => [true,b]

private theorem fieldFrame (xs tail : List Bool) :
    CompactFrame.frameBits xs ++ tail = framed xs ++ false :: tail := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simpa only [CompactFrame.frameBits,CellMacro.FieldDecoder.frame,List.cons_append,
      framed,List.flatMap_cons,List.cons_append,List.nil_append] using congrArg (true :: b :: ·) ih

private theorem readOne (j : Fin k) (v : Fin k → F) (acc : F) (b : Bool) (tail : List Bool) :
    StackRuns (code F k) 2 (.tag j.castSucc (fun i => idOf (v i)) (idOf acc)) (store (true :: b :: tail))
      (.tag j.succ (fun i => idOf (v i)) (idOf (acc * (if b then v j else 1)))) (store tail) := by
  refine .cons (.pop (by simp only [code,Fin.val_castSucc,dite_eq_left j.isLt]; rfl)) ?_
  simp only [store,List.head?_cons,List.tail_cons,updateStore]
  refine .cons (.pop rfl) ?_
  cases b <;> simp [List.head?_cons,List.tail_cons,Equiv.symm_apply_apply,updateStore,store]
  all_goals exact .nil ..

private theorem readPrefix (v : Fin k → F) (acc : F) (bits : Fin k → Bool) (j : ℕ) (hj : j ≤ k)
    (tail : List Bool) :
    StackRuns (code F k) (2*j) (.tag 0 (fun i => idOf (v i)) (idOf acc))
      (store (framed (List.ofFn fun i : Fin j => bits (i.castLE hj)) ++ tail))
      (.tag ⟨j,by omega⟩ (fun i => idOf (v i)) (idOf (acc * ∏ i : Fin j, if bits (i.castLE hj) then v (i.castLE hj) else 1)))
      (store tail) := by
  induction j generalizing tail with
  | zero => simp [framed]; exact .nil ..
  | succ j ih =>
    let p : Fin k := ⟨j,by omega⟩
    have h := ih (by omega : j ≤ k) (true :: bits p :: tail)
    have := h.trans (readOne p v _ (bits p) tail)
    have hsmall (i : Fin j) : i.castSucc.castLE hj = i.castLE (by omega : j ≤ k) := rfl
    have hlast : (Fin.last j).castLE hj = p := rfl
    have hs : p.succ = (⟨j+1,by omega⟩ : Fin (k+1)) := rfl
    simpa only [List.ofFn_succ_last,framed,hsmall,hlast,hs,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_assoc,List.cons_append,List.nil_append,Fin.prod_univ_castSucc,Nat.mul_succ,mul_assoc]
      using this

private theorem readRow (v : Fin k → F) (acc : F) (bits : Fin k → Bool) (tail : List Bool) :
    StackRuns (code F k) (2*k+1) (.tag 0 (fun i => idOf (v i)) (idOf acc))
      (store (framed (List.ofFn bits) ++ tail))
      (.tag 0 (fun i => idOf ((v i)^2)) (idOf (acc * ∏ i, if bits i then v i else 1))) (store tail) := by
  let p := acc * ∏ i, if bits i then v i else 1
  have r := readPrefix v acc bits k (le_refl k) tail
  have last : StackRuns (code F k) 1 (.tag (Fin.last k) (fun i => idOf (v i)) (idOf p)) (store tail)
      (.tag 0 (fun i => idOf ((v i)^2)) (idOf p)) (store tail) :=
    .cons (.goto (by simp [code])) (.nil ..)
  exact r.trans last

/-- Bit-major report payload: every bit column visits all scalar IDs before the next column. -/
def payload {width : ℕ} (c : Fin width → Fin k → Bool) : List Bool :=
  (List.ofFn fun a => List.ofFn (c a)).flatten

private theorem readRows (v : Fin k → F) (acc : F) {width : ℕ} (c : Fin width → Fin k → Bool)
    (tail : List Bool) :
    StackRuns (code F k) ((2*k+1)*width) (.tag 0 (fun i => idOf (v i)) (idOf acc))
      (store (framed (payload c) ++ tail))
      (.tag 0 (fun i => idOf ((v i)^(2^width))) (idOf (acc * ∏ i, (v i)^FieldPowers.digits (List.ofFn fun a => c a i))))
      (store tail) := by
  induction width generalizing v acc with
  | zero => simp [payload,framed,FieldPowers.digits]; exact .nil ..
  | succ width ih =>
    let cv := fun i => if c 0 i then v i else 1
    have r := readRow v acc (c 0) (framed (payload (c ∘ Fin.succ)) ++ tail)
    have s := ih (fun i => (v i)^2) (acc * ∏ i, cv i) (c ∘ Fin.succ)
    have exp (i : Fin k) : (v i)^FieldPowers.digits (List.ofFn fun a => c a i) =
        cv i * ((v i)^2)^FieldPowers.digits (List.ofFn fun a : Fin width => c a.succ i) := by
      rw [List.ofFn_succ, FieldPowers.digits, pow_add, pow_mul]
      cases h : c 0 i <;> simp [cv,h]
    simp only [exp,Finset.prod_mul_distrib,← mul_assoc]
    simpa only [payload,List.ofFn_succ,List.flatten_cons,framed,List.flatMap_append,List.append_assoc,
      Function.comp_apply,pow_succ',pow_mul,Nat.mul_succ,Nat.add_comm] using r.trans s

/-- The finite table, input tape, symbol alphabet and initial scalar for the physical macro. -/
noncomputable def macroFor (v : Fin k → F) : TeamSite.Macro (Control (State k (Fintype.card F)) 1)
    (Option Bool) 1 CellDispatch.PrivateCell.symbolWidth where
  alphabet := CellDispatch.PrivateCell.alphabet
  digit := some
  inputTape := 0
  table := table (Equiv.refl (Fin 1)) (code F k) (fun _ => false)
  start := .ready (.tag 0 (fun i => idOf (v i)) (idOf 1))

/-- On a canonically packed count burst, the actual private call returns precisely one
terminal outcome, on the empty private tape. Its value is the product of all reported
powers, including when that scalar is zero. -/
theorem native_burst_return (hk : 0 < k) {w width : ℕ} (hw : 0 < w) (v : Fin k → F)
    (c : Fin width → Fin k → Bool) (extra : ℕ) (choices : List Bool) (z : F) :
    let M := macroFor v
    let burst := CompactFrame.pack w (payload c)
    let ticks := extra + ((2*k+1)*width + 2)
    FieldSelect.nativeReturn M.table M.alphabet.blank (terminalOutput result) (2*ticks) M.start
      (input M.alphabet.blank M.digit M.inputTape (TeamPrivateCall.inputBits burst)) choices = some z ↔
      choices = [] ∧ z = ∏ i, (v i)^FieldPowers.digits (List.ofFn fun a => c a i) := by
  intro M burst ticks
  change FieldSelect.nativeReturn (table (Equiv.refl (Fin 1)) (code F k) _) none
    (terminalOutput result) _ (.ready _) (input none some _ _) _ = _ ↔ _
  rw [nativeReturn_iff]
  have hinput := CellMacro.StackTape.values_input (Equiv.refl (Fin 1)) (0 : Fin 1) (TeamPrivateCall.inputBits burst)
  change values (Equiv.refl (Fin 1)) (input none some M.inputTape (TeamPrivateCall.inputBits burst)) =
    Function.update (store []) 0 (TeamPrivateCall.inputBits burst) at hinput
  rw [hinput,updateStore,show burst = CompactFrame.pack w (payload c) from rfl,CompactFrame.inputBits_pack hw,fieldFrame]
  let prod := ∏ i, (v i)^FieldPowers.digits (List.ofFn fun a => c a i)
  let pad := List.replicate (CompactFrame.padding w (payload c)) false
  have r := readRows v 1 c (false :: pad)
  have hterm : StackRuns (code F k) 1 (.tag 0 (fun i => idOf ((v i)^(2^width))) (idOf prod))
      (store (false :: pad)) (.done (idOf prod)) (store pad) := by
    refine .cons (.pop (by rw [code, dite_eq_left (show (0 : Fin (k+1)).val < k from hk)])) ?_
    simp only [store,List.head?_cons,List.tail_cons,updateStore]
    exact .nil ..
  rw [one_mul] at r
  have finished := r.trans hterm
  rw [show ticks = (extra+1) + ((2*k+1)*width+1) by dsimp [ticks]; omega,
    FieldSelect.leaves_segment finished]
  simp [FieldReplay.leaves,code,result,prod]

end FiniteDiagonal.CellTrace.Burst

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFragmentCandidates

/-! # The exact private and live candidate positions in the sparse fragment stream -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Packing.Directory RoutingISA
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0070 (liveReencode)

/-- Exhaustive decoding of a raw public index in the compacting scan. The
field ranges can be empty, in which case there are no live candidates. -/
theorem candidate_cases (d : Layout) (pp lp : ℕ → ℕ × ℕ) (i : Fin d.candidates) :
    (∃ (j : Fin d.entries) (k : Fin 2), i.val = privateIndex j k ∧ d.row pp lp i = d.privateRow pp j k) ∨
      ∃ (t : Fin d.teams) (p : Fin d.processors) (f : Fin d.fields) (k : Fin (d.literal/d.block+2)),
        i.val = d.liveIndex t p f k ∧ d.row pp lp i = d.liveRow lp t p f k := by
  by_cases priv : i.val < 2*d.entries
  · let j : Fin d.entries := ⟨i.val/2,(Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by omega)⟩
    let k : Fin 2 := ⟨i.val%2,Nat.mod_lt _ (by decide)⟩
    have eq : privateIndex j k = i.val := Nat.div_add_mod i.val 2
    exact Or.inl ⟨j,k,eq.symm,(congrArg (d.row pp lp) eq.symm).trans (d.row_privateIndex pp lp j k).2⟩
  · let q := i.val-2*d.entries
    let count := d.literal/d.block+2
    let u := q/count
    let a := u/d.fields
    have hq : q < d.teams*d.processors*d.fields*count := by
      have hi := i.isLt
      change i.val < 2*d.entries+d.teams*d.processors*d.fields*count at hi
      dsimp [q]; omega
    have hc : 0 < count := Nat.zero_lt_succ _
    have hf : 0 < d.fields := by
      by_contra! h
      rw [Nat.le_zero.mp h,Nat.mul_zero,Nat.zero_mul] at hq
      omega
    have hp : 0 < d.processors := by
      by_contra! h
      rw [Nat.le_zero.mp h,Nat.mul_zero,Nat.zero_mul,Nat.zero_mul] at hq
      omega
    have hu : u < d.teams*d.processors*d.fields := (Nat.div_lt_iff_lt_mul hc).mpr hq
    have ha : a < d.teams*d.processors := (Nat.div_lt_iff_lt_mul hf).mpr hu
    let t : Fin d.teams := ⟨a/d.processors,(Nat.div_lt_iff_lt_mul hp).mpr ha⟩
    let p : Fin d.processors := ⟨a%d.processors,Nat.mod_lt _ hp⟩
    let f : Fin d.fields := ⟨u%d.fields,Nat.mod_lt _ hf⟩
    let k : Fin count := ⟨q%count,Nat.mod_lt _ hc⟩
    have eq : d.liveIndex t p f k = i.val := liveReencode d i.val (by omega)
    exact Or.inr ⟨t,p,f,k,eq.symm,(congrArg (d.row pp lp) eq.symm).trans (d.row_liveIndex pp lp t p f k).2⟩

/-- The native private prefix pass puts every description after the actual
supplied width, before adding the reserved report gap and earlier descriptions. -/
theorem private_after_of_image {w : ℕ} (l : PrivatePlacement.Layout) (before after supplied : ℕ → ℕ)
    (image : l.Image before l.entries after) (fit : l.Fits w before)
    (counts : ∀ j : Fin l.entries, before (l.supplied+l.owner before j.val) = supplied (l.owner before j.val))
    (j : Fin l.entries) :
    supplied (ISA.placement after l.raw j.val).1 ≤ (ISA.placement after l.raw j.val).2 := by
  have owner := image.owner_eq fit j.isLt
  have slot := image.slots j.val j.isLt
  change supplied (after (l.raw+j.val*2)) ≤ after (l.raw+j.val*2+1)
  rw [Nat.mul_comm j.val 2,owner,slot,counts]
  omega

/-- Every private-tail candidate is rejected by the supplied-bank boundary test. -/
theorem live_private_none (d : Layout) (pp : ℕ → ℕ × ℕ) (supplied base : ℕ → ℕ)
    (privateAfter : ∀ j : Fin d.entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (j : Fin d.entries) (k : ℕ) :
    live supplied base (d.privateRow pp j k) = none := by
  unfold live
  rw [ite_eq_right]
  rintro ⟨h,_⟩
  change (pp j.val).2 + _ < supplied (pp j.val).1 at h
  have := privateAfter j
  omega

/-- A retained data candidate has its true live source ordinals and within-field
step; the raw index can therefore be compared in its original traversal order. -/
theorem retained_live_candidate (d : Layout) (pp lp : ℕ → ℕ × ℕ) (supplied base : ℕ → ℕ)
    (privateAfter : ∀ j : Fin d.entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (i : Fin d.candidates) {q : Quad} (hq : live supplied base (d.row pp lp i) = some q) :
    ∃ (t : Fin d.teams) (p : Fin d.processors) (f : Fin d.fields) (k : Fin (d.literal/d.block+2)),
      i.val = d.liveIndex t p f k ∧ d.row pp lp i = d.liveRow lp t p f k := by
  rcases candidate_cases d pp lp i with ⟨j,k,_,hj⟩ | h
  · rw [hj,live_private_none d pp supplied base privateAfter] at hq
    cases hq
  · exact h

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFragmentCableOrder

/-! # Physical ordering of the two crossing-end passes inside each supplied bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0040 (endRow)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0029 (end_le_start)
open scoped Classical

variable {D C m n : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Source in pass zero or destination in pass one of an actual crossing wire. -/
def endpointCell (side : Bool) (e : N.CrossingEdge cell) : Fin C :=
  if side then cell (N.dst e.val) else cell (N.src e.val)

/-- The actual supplied-word index in the indicated receiving cell. -/
def endpointWord (c : Fin C) (side : Bool) (e : N.CrossingEdge cell)
    (here : endpointCell N cell side e = c) : Supplied N cell c :=
  .inl ⟨e,by cases side; exact Or.inl here; exact Or.inr here⟩

/-- Physical start of the word in the compact supplied slab of its endpoint's cell. -/
noncomputable def endpointRow [Fintype P] (side : Bool) (e : N.CrossingEdge cell) : ℕ :=
  let c := endpointCell N cell side e
  CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
    (endpointWord N cell c side e rfl)

/-- The ordinal entering the slab prefix scan is exactly the sparse cable ID,
shifted by the whole source rectangle for a destination. -/
theorem endpointWord_id (c : Fin C) (side : Bool) (e : N.CrossingEdge cell)
    (here : endpointCell N cell side e = c) :
    suppliedRow N cell c edgeID portID (endpointWord N cell c side e here) =
      (if side then m else 0) + (edgeID e.val).val := by
  subst c
  cases side
  · let c := cell (N.src e.val)
    let b : Boundary N cell c := ⟨e,Or.inl rfl⟩
    have select : endRow N cell c edgeID b = .inl (edgeID e.val) := by simp [endRow,b,c]
    change (finSumFinEquiv (endRow N cell c edgeID b)).val = 0+(edgeID e.val).val
    rw [select,finSumFinEquiv_apply_left,Fin.val_castAdd,Nat.zero_add]
  · let c := cell (N.dst e.val)
    let b : Boundary N cell c := ⟨e,Or.inr rfl⟩
    have select : endRow N cell c edgeID b = .inr (edgeID e.val) := by simp [endRow,b,c,e.property]
    change (finSumFinEquiv (endRow N cell c edgeID b)).val = m+(edgeID e.val).val
    rw [select,finSumFinEquiv_apply_right,Fin.val_natAdd]

variable [Fintype P]

/-- Any proved common cell can be used to compare these dependent slab starts. -/
theorem endpointRow_at (c : Fin C) (side : Bool) (e : N.CrossingEdge cell)
    (here : endpointCell N cell side e = c) :
    endpointRow N cell edgeID portID side e =
      CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
        (endpointWord N cell c side e here) := by subst c; rfl

/-- Two ordered physical endpoint row numbers give disjoint supplied intervals. -/
theorem endpointRow_le (a b : Bool) (e f : N.CrossingEdge cell)
    (same : endpointCell N cell a e = endpointCell N cell b f)
    (lt : (if a then m else 0)+(edgeID e.val).val < (if b then m else 0)+(edgeID f.val).val) :
    endpointRow N cell edgeID portID a e + N.width e.val ≤ endpointRow N cell edgeID portID b f := by
  let c := endpointCell N cell b f
  let first := endpointWord N cell c a e same
  let last := endpointWord N cell c b f rfl
  have order : suppliedRow N cell c edgeID portID first < suppliedRow N cell c edgeID portID last := by
    rw [endpointWord_id,endpointWord_id]
    exact lt
  rw [endpointRow_at N cell edgeID portID c a e same]
  exact end_le_start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) order

/-- All source rows in a cell precede all destination rows in that cell. -/
theorem endpoint_source_before_dest (e f : N.CrossingEdge cell)
    (same : endpointCell N cell false e = endpointCell N cell true f) :
    endpointRow N cell edgeID portID false e + N.width e.val ≤ endpointRow N cell edgeID portID true f := by
  apply endpointRow_le N cell edgeID portID false true e f same
  simpa only [Bool.false_eq_true,ite_false,ite_true,Nat.zero_add] using
    (edgeID e.val).isLt.trans_le (Nat.le_add_right m (edgeID f.val).val)

/-- The entire cable word lies inside the actual supplied bank of its receiving cell. -/
theorem endpointRow_fits (side : Bool) (e : N.CrossingEdge cell) :
    endpointRow N cell edgeID portID side e + N.width e.val ≤ suppliedSize N cell (endpointCell N cell side e) := by
  let c := endpointCell N cell side e
  let u := endpointWord N cell c side e rfl
  have h := CellSlabs.end_le_capacity (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) u
  refine h.trans_eq ?_
  unfold suppliedSize
  apply Finset.sum_congr _ (fun _ _ => rfl)
  exact congrArg (@Fintype.elems _) (Subsingleton.elim _ _)

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end
