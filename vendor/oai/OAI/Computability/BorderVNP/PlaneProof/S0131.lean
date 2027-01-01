module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0114
public import OAI.Computability.BorderVNP.PlaneProof.S0122
public import OAI.Computability.BorderVNP.PlaneProof.S0123
public import OAI.Computability.VPVNP.LiveHeaderBits
public import OAI.Computability.BorderVNP.PlaneProof.S0109

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeScatterDispatch

/-! # Finite native dispatch of the owned packet layout

Register 43 names the selector, 44 carries the one-hot coordinate and 45 the
owner bit. Register 59 contains one. The generated code scans consecutive
selector numbers by increment and coordinate masks by doubling. It writes only
register 58 before the selected layout begins. Exhaustion or a nonbinary owner
reaches the rejecting opcode.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

private def scan (key : Reg) (advance : Code) : {k : ℕ} → (Fin k → Code) → Code
  | 0, _ => .reject
  | _+1, branches => .ifEq key 58 (branches 0) (.seq advance (scan key advance (branches ∘ Fin.succ)))

private inductive Indexing where
  | selector | coordinate

private def Indexing.key : Indexing → Reg | .selector => 43 | .coordinate => 44

private def Indexing.value : Indexing → ℕ → ℕ | .selector, i => i | .coordinate, i => 2^i

private def Indexing.advance : Indexing → Code
  | .selector => .binary .add 58 58 59
  | .coordinate => .binary .add 58 58 58

private def Indexing.initial : Indexing → Word 8 | .selector => 0 | .coordinate => 1

private def Indexing.lookup {k : ℕ} (idx : Indexing) (branches : Fin k → Code) : Code :=
  .seq (.constant 58 idx.initial) (scan idx.key idx.advance branches)

private def ownerCode (branches : Bool → Code) : Code :=
  .seq (.constant 58 0) (.ifEq 45 58 (branches false) (.ifEq 45 59 (branches true) .reject))

/-- Finite length-independent layout selection on selector, coordinate, and owner. -/
def dispatch {count a : ℕ} (branch : Fin count → Fin a → Bool → Code) : Code :=
  Indexing.selector.lookup fun k => Indexing.coordinate.lookup fun i => ownerCode (branch k i)

private abbrev mark {w : ℕ} (s : Bank w) (x : Word w) := Function.update s (58 : Reg) x

private abbrev ticks {w : ℕ} (k : ℕ) (fs : List (TeamRAM.Event w)) := List.replicate k (tick w) ++ fs

private theorem ticks_add {w : ℕ} (j k : ℕ) (fs : List (TeamRAM.Event w)) :
    ticks j (ticks k fs) = ticks (j+k) fs := by simp only [ticks, List.replicate_add, List.append_assoc]

private theorem ticks_two {w : ℕ} (i : ℕ) (fs : List (TeamRAM.Event w)) :
    ticks (2*(i+1)+1) fs = tick w :: tick w :: ticks (2*i+1) fs := by
  rw [show 2*(i+1)+1 = (2*i+1)+1+1 by omega]
  simp only [ticks, List.replicate_succ, List.cons_append]

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem reject_false {s m es t mt} (r : Runs pub mac .reject s m es t mt) : False := by
  cases r with | atom h _ _ => cases h

private theorem ifEq_iff {x y : Reg} {a b : Code} {s m es t mt} :
    Runs pub mac (.ifEq x y a b) s m es t mt ↔ ∃ gs, es = tick w :: gs ∧
      Runs pub mac (if s x = s y then a else b) s m gs t mt := by
  constructor
  · intro h
    cases h with
    | atom h _ _ => cases h
    | ifEq h => exact ⟨_, rfl, h⟩
  · rintro ⟨_,rfl,h⟩
    exact .ifEq h

private theorem seq_tick_iff {a b : Code} {s m u es t mt} (det : a.deterministic = true)
    (head : Runs pub mac a s m [tick w] u m) :
    Runs pub mac (.seq a b) s m es t mt ↔ ∃ gs, es = tick w :: gs ∧ Runs pub mac b u m gs t mt := by
  constructor
  · intro h
    obtain ⟨v,mv,fs,gs,he,hf,hg⟩ := Runs.seq_iff.mp h
    obtain ⟨rfl,rfl,rfl⟩ := hf.unique_of_deterministic det head
    exact ⟨gs, he, hg⟩
  · rintro ⟨_,rfl,h⟩
    exact head.seq h

private theorem Indexing.advance_run (idx : Indexing) (s : Bank w) (m : Memory w)
    (one : s 59 = 1) (i : ℕ) :
    Runs pub mac idx.advance (mark s (word w (idx.value i))) m [tick w]
      (mark s (word w (idx.value (i+1)))) m := by
  apply Runs.localStep m (by cases idx <;> rfl)
  cases idx with
  | selector =>
    simp (config := {decide := true}) [Indexing.advance, Indexing.value, Code.atom, BinaryOp.eval,
      mark, Function.update_of_ne, one, Function.update_idem]
  | coordinate =>
    have h : 2^(i+1) = 2^i+2^i := by rw [pow_succ]; omega
    simp [Indexing.advance, Indexing.value, Code.atom, BinaryOp.eval, mark, Function.update_idem, h]

private theorem Indexing.guard_eq (idx : Indexing) (s : Bank w) (i : ℕ) :
    mark s (word w (idx.value i)) idx.key = mark s (word w (idx.value i)) 58 ↔
    s idx.key = word w (idx.value i) := by
  cases idx <;> simp (config := {decide := true}) [mark, Indexing.key, Function.update_of_ne]

private theorem Indexing.value_inj (idx : Indexing) {i j : ℕ}
    (hi : idx.value i < 2^w) (hj : idx.value j < 2^w)
    (h : word w (idx.value i) = word w (idx.value j)) : i = j := by
  have he := congrArg Fin.val h
  rw [word_val _ _ hi, word_val _ _ hj] at he
  cases idx with
  | selector => exact he
  | coordinate => exact (Nat.pow_right_injective (by decide : 2 ≤ 2)) he

private theorem Indexing.scan_iff (idx : Indexing) (s : Bank w) (m : Memory w) (one : s 59 = 1)
    (off k : ℕ) (branch : Fin k → Code) (fit : ∀ j : Fin k, idx.value (off+j.val) < 2^w)
    {es t mt} : Runs pub mac (scan idx.key idx.advance branch) (mark s (word w (idx.value off))) m es t mt ↔
      ∃ j : Fin k, s idx.key = word w (idx.value (off+j.val)) ∧ ∃ fs,
        es = ticks (2*j.val+1) fs ∧ Runs pub mac (branch j) (mark s (word w (idx.value (off+j.val)))) m fs t mt := by
  induction k generalizing off es with
  | zero =>
    exact ⟨fun h => (reject_false h).elim, fun ⟨j,_⟩ => j.elim0⟩
  | succ k ih =>
    have add_succ (j : Fin k) : (off+1)+j.val = off+j.succ.val := by simp only [Fin.val_succ]; omega
    have fit' (j : Fin k) : idx.value ((off+1)+j.val) < 2^w := by
      rw [add_succ]; exact fit j.succ
    have tail (gs : List (TeamRAM.Event w)) := ih (off+1) (branch ∘ Fin.succ) fit' (es := gs)
    have heq := idx.guard_eq s off
    rw [scan, ifEq_iff]
    constructor
    · rintro ⟨gs,rfl,run⟩
      by_cases he : s idx.key = word w (idx.value off)
      · rw [ite_eq_left (heq.mpr he)] at run
        exact ⟨0, by simpa using he, gs, rfl, by simpa using run⟩
      · rw [ite_eq_right (fun h => he (heq.mp h))] at run
        obtain ⟨hs,rfl,hr⟩ := (seq_tick_iff (by cases idx <;> rfl) (idx.advance_run s m one off)).mp run
        obtain ⟨j,hj,fs,hes,hf⟩ := (tail _).mp hr
        refine ⟨j.succ, by simpa only [add_succ] using hj, fs, ?_, ?_⟩
        · rw [Fin.val_succ, ticks_two, hes]
        · simpa only [Function.comp_apply, add_succ] using hf
    · rintro ⟨j,hj,fs,rfl,hf⟩
      cases j using Fin.cases with
      | zero =>
        have he : s idx.key = word w (idx.value off) := by simpa using hj
        refine ⟨fs, rfl, ?_⟩
        rw [ite_eq_left (heq.mpr he)]
        simpa using hf
      | succ j =>
        have he : s idx.key ≠ word w (idx.value off) := by
          intro h0
          have hv := idx.value_inj (i := off+0) (j := off+j.succ.val) (fit 0) (fit j.succ) (h0.symm.trans hj)
          simp at hv
        refine ⟨tick w :: ticks (2*j.val+1) fs, ticks_two j.val fs, ?_⟩
        rw [ite_eq_right (fun h => he (heq.mp h))]
        apply (seq_tick_iff (by cases idx <;> rfl) (idx.advance_run s m one off)).mpr
        refine ⟨_,rfl,(tail _).mpr ⟨j, ?_, fs, rfl, ?_⟩⟩
        · simpa only [add_succ] using hj
        · simpa only [Function.comp_apply, add_succ] using hf

private theorem Indexing.lookup_iff (idx : Indexing) {k : ℕ} (branch : Fin k → Code)
    (s : Bank w) (m : Memory w) (one : s 59 = 1) (fit : ∀ j : Fin k, idx.value j.val < 2^w)
    {es t mt} : Runs pub mac (idx.lookup branch) s m es t mt ↔
      ∃ j : Fin k, s idx.key = word w (idx.value j.val) ∧ ∃ fs,
        es = ticks (2*j.val+2) fs ∧ Runs pub mac (branch j) (mark s (word w (idx.value j.val))) m fs t mt := by
  have init : Runs pub mac (.constant 58 idx.initial) s m [tick w] (mark s (word w (idx.value 0))) m :=
    Runs.localStep m rfl (by cases idx <;> rfl)
  have tail (gs : List (TeamRAM.Event w)) :=
    idx.scan_iff (pub := pub) (mac := mac) s m one 0 k branch (by simpa using fit) (es := gs) (t := t) (mt := mt)
  simp only [Nat.zero_add] at tail
  rw [lookup, seq_tick_iff rfl init]
  constructor
  · rintro ⟨gs,rfl,h⟩
    obtain ⟨j,hj,fs,rfl,hf⟩ := (tail gs).mp h
    exact ⟨j,hj,fs,rfl,hf⟩
  · rintro ⟨j,hj,fs,rfl,hf⟩
    exact ⟨_, rfl, (tail _).mpr ⟨j,hj,fs,rfl,hf⟩⟩

private theorem owner_iff (branch : Bool → Code) (s : Bank w) (m : Memory w)
    (one : s 59 = 1) (hne : (1 : Word w) ≠ 0) {es t mt} :
    Runs pub mac (ownerCode branch) s m es t mt ↔ ∃ b : Bool, s 45 = wordBit w b ∧ ∃ fs,
      es = ticks (2+b.toNat) fs ∧ Runs pub mac (branch b) (mark s 0) m fs t mt := by
  have init : Runs pub mac (.constant 58 0) s m [tick w] (mark s 0) m := Runs.localStep m rfl rfl
  have h0 : mark s 0 45 = mark s 0 58 ↔ s 45 = 0 := by simp (config := {decide := true}) [mark,Function.update]
  have h1 : mark s 0 45 = mark s 0 59 ↔ s 45 = 1 := by simp (config := {decide := true}) [mark,Function.update,one]
  rw [ownerCode, seq_tick_iff rfl init]
  constructor
  · rintro ⟨gs,rfl,r⟩
    obtain ⟨hs,rfl,guard⟩ := ifEq_iff.mp r
    by_cases hz : s 45 = 0
    · rw [ite_eq_left (h0.mpr hz)] at guard
      exact ⟨false,hz,hs,rfl,guard⟩
    · rw [ite_eq_right (fun h => hz (h0.mp h))] at guard
      obtain ⟨fs,rfl,test⟩ := ifEq_iff.mp guard
      by_cases hu : s 45 = 1
      · rw [ite_eq_left (h1.mpr hu)] at test
        exact ⟨true,hu,fs,rfl,test⟩
      · rw [ite_eq_right (fun h => hu (h1.mp h))] at test
        exact (reject_false test).elim
  · rintro ⟨b,hb,fs,rfl,hf⟩
    cases b with
    | false =>
      refine ⟨_, rfl, ifEq_iff.mpr ⟨fs,rfl,?_⟩⟩
      rwa [ite_eq_left (h0.mpr hb)]
    | true =>
      have hu : s 45 = 1 := hb
      have hz : s 45 ≠ 0 := hu.symm ▸ hne
      refine ⟨_,rfl,ifEq_iff.mpr ⟨_,rfl,?_⟩⟩
      rw [ite_eq_right (fun h => hz (h0.mp h))]
      refine ifEq_iff.mpr ⟨fs,rfl,?_⟩
      rwa [ite_eq_left (h1.mpr hu)]

/-- Exact number of ordinary positive ticks before the branch, including all
failed candidates and the valid owner test. -/
def dispatchTicks {count a : ℕ} (k : Fin count) (i : Fin a) (owner : Bool) : ℕ :=
  2*k.val + 2*i.val + 6 + owner.toNat

/-- Linear dispatch cost in the two finite table dimensions. -/
theorem dispatchTicks_le {count a : ℕ} (k : Fin count) (i : Fin a) (owner : Bool) :
    dispatchTicks k i owner ≤ 2*(count+a)+3 := by
  have hk := k.isLt
  have hi := i.isLt
  have hb := owner.toNat_le
  unfold dispatchTicks
  omega

/-- Complete forward and inverse execution of the dispatcher. The prefix is
probe-free and contains no choices. At the branch entry register 58 contains
zero, all other registers retain their values, and the memory is unchanged. -/
theorem dispatch_iff {count a : ℕ} (branch : Fin count → Fin a → Bool → Code) (s : Bank w) (m : Memory w)
    (one : s 59 = 1) (fit : max count (2^a) < 2^w) {es t mt} :
    Runs pub mac (dispatch branch) s m es t mt ↔ ∃ k : Fin count, ∃ i : Fin a, ∃ owner : Bool,
      s 43 = word w k.val ∧ s 44 = word w (2^i.val) ∧ s 45 = wordBit w owner ∧
      ∃ fs, es = List.replicate (dispatchTicks k i owner) (tick w) ++ fs ∧
        Runs pub mac (branch k i owner) (Function.update s (58 : Reg) 0) m fs t mt := by
  let byCoord (k : Fin count) := Indexing.coordinate.lookup fun i => ownerCode (branch k i)
  let bankK (k : Fin count) := mark s (word w k.val)
  let bankI (i : Fin a) := mark s (word w (2^i.val))
  have fitsK (k : Fin count) : Indexing.selector.value k.val < 2^w :=
    k.isLt.trans ((le_max_left ..).trans_lt fit)
  have fitsI (i : Fin a) : Indexing.coordinate.value i.val < 2^w :=
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) i.isLt.le).trans_lt ((le_max_right ..).trans_lt fit)
  have keyLookup := Indexing.selector.lookup_iff (pub := pub) (mac := mac) byCoord s m one fitsK (es := es) (t := t) (mt := mt)
  change Runs pub mac (Indexing.selector.lookup byCoord) s m es t mt ↔ _
  rw [keyLookup]
  have coords (k : Fin count) (gs : List (TeamRAM.Event w)) :
      Runs pub mac (byCoord k) (bankK k) m gs t mt ↔
      ∃ i : Fin a, s 44 = word w (2^i.val) ∧ ∃ hs, gs = ticks (2*i.val+2) hs ∧
        Runs pub mac (ownerCode (branch k i)) (bankI i) m hs t mt := by
    simpa (config := {decide := true}) only [Indexing.key, Indexing.value, byCoord, bankK, bankI,
      mark, Function.update_of_ne (show (44 : Reg) ≠ 58 by decide), Function.update_idem] using
      (Indexing.coordinate.lookup_iff (fun i => ownerCode (branch k i)) (bankK k) m
        (by simpa (config := {decide := true}) [bankK, mark, Function.update] using one) fitsI (es := gs) (t := t) (mt := mt) (pub := pub) (mac := mac))
  have hne : (1 : Word w) ≠ 0 := by
    have hfit : 1 < 2^w := (Nat.one_le_pow a 2 (by decide)).trans_lt ((le_max_right ..).trans_lt fit)
    intro he
    have hz : (word w 1).val = (word w 0).val := congrArg Fin.val he
    rw [word_val _ _ hfit, word_val _ _ (by omega)] at hz
    contradiction
  have owns (k : Fin count) (i : Fin a) (hs : List (TeamRAM.Event w)) :
      Runs pub mac (ownerCode (branch k i)) (bankI i) m hs t mt ↔ ∃ b : Bool, s 45 = wordBit w b ∧
      ∃ fs, hs = ticks (2+b.toNat) fs ∧ Runs pub mac (branch k i b) (mark s 0) m fs t mt := by
    simpa only [bankI, mark, Function.update_of_ne (show (45 : Reg) ≠ 58 by decide), Function.update_idem] using
      (owner_iff (branch k i) (bankI i) m (by simpa (config := {decide := true}) [bankI, mark, Function.update] using one)
        hne (es := hs) (t := t) (mt := mt) (pub := pub) (mac := mac))
  have clock (k : Fin count) (i : Fin a) (b : Bool) (fs : List (TeamRAM.Event w)) :
      ticks (2*k.val+2) (ticks (2*i.val+2) (ticks (2+b.toNat) fs)) = ticks (dispatchTicks k i b) fs := by
    rw [ticks_add, ticks_add, dispatchTicks]
    congr 1
    omega
  constructor
  · rintro ⟨k,hk,gs,rfl,hr⟩
    obtain ⟨i,hi,hs,rfl,hc⟩ := (coords k gs).mp hr
    obtain ⟨b,hb,fs,rfl,hf⟩ := (owns k i hs).mp hc
    exact ⟨k,i,b,hk,hi,hb,fs,clock k i b fs,hf⟩
  · rintro ⟨k,i,b,hk,hi,hb,fs,rfl,hf⟩
    refine ⟨k,hk,_,(clock k i b fs).symm,(coords k _).mpr ⟨i,hi,_,rfl,(owns k i _).mpr ⟨b,hb,fs,rfl,hf⟩⟩⟩

/-- Native layout branches give a fully native dispatch table, even when the number of
selectors and coordinates is a symbolic parameter. -/
theorem dispatch_nativeOnly {count a : ℕ} (branch : Fin count → Fin a → Bool → Code)
    (native : ∀ k i owner, (branch k i owner).nativeOnly = true) : (dispatch branch).nativeOnly = true := by
  have scanNative (key : Reg) (step : Code) (hs : step.nativeOnly = true) (l : ℕ) (f : Fin l → Code)
      (hf : ∀ i, (f i).nativeOnly = true) : (scan key step f).nativeOnly = true := by
    induction l with
    | zero => rfl
    | succ l ih =>
      simp only [scan,Code.nativeOnly,hf,hs,Bool.true_and]
      exact ih _ (fun j => hf j.succ)
  have lookup (idx : Indexing) {l : ℕ} (f : Fin l → Code) (hf : ∀ i, (f i).nativeOnly = true) :
      (idx.lookup f).nativeOnly = true := by
    simp only [Indexing.lookup,Code.nativeOnly,Bool.true_and]
    exact scanNative _ _ (by cases idx <;> rfl) _ f hf
  apply lookup
  intro k
  apply lookup
  intro i
  simp [ownerCode,Code.nativeOnly,native]

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterSingletonLoop

/-! # Native singleton scatter over a runtime-sized interval

The loop issues one shared word copy or one binary local choice per physical
bit. Its output memory agrees with the per-position scatter model even though
the instruction table is independent of the length in the register.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Actual guard and ordinary instruction events of the counted native scatter. -/
def walkTrace : List Digit → Bank w → Memory w → List (TeamRAM.Event w)
  | [],_,_ => [tick w]
  | d::ds,r,m => tick w :: ((d.step r m).trace ++ walkTrace ds (d.step r m).bank (d.step r m).mem)

private theorem step_cursors (d : Digit) (r : Bank w) (m : Memory w) (one : r 59 = 1) :
    let t := (d.step r m).bank
    t 59 = 1 ∧ t 57 = r 57 ∧ t 38 = r 38 + 1 := by
  cases d with
  | privateBit b =>
    cases b <;> simp (config := {decide := true}) [Digit.step,Digit.mode,Mode.code,writeLocal,
      Code.block,effect,BinaryOp.eval,Function.update,one]
  | _ =>
    simp (config := {decide := true}) [Digit.step,Digit.mode,Mode.code,copyDigit,
      Code.block,effect,BinaryOp.eval,Function.update,one]

/-- At the physical cursor and end sentinel, all returning runs are precisely the
listed realizations of the fixed bit source, in the original wire order. -/
theorem walk_iff (mode : Mode) (len start : ℕ) (r : Bank w) (m : Memory w)
    (one : r 59 = 1) (cur : r 38 = word w start) (stop : r 57 = word w (start+len))
    (fits : start+len < 2^w) {es t mt} :
    Runs pub mac (.whileLt 38 57 mode.code) r m es t mt ↔
      ∃ ds, ds.map Digit.mode = List.replicate len mode ∧
        es = walkTrace ds r m ∧ t = (result ds r m).bank ∧ mt = (result ds r m).mem := by
  induction len generalizing start r m es t mt with
  | zero =>
    have ends : r 38 = r 57 := by simp [stop,cur]
    constructor
    · intro h
      cases h with
      | atom ha _ _ => cases ha
      | whileDone => exact ⟨[],rfl,rfl,rfl,rfl⟩
      | whileStep h _ _ => exact False.elim (h.ne ends)
    · rintro ⟨ds,hd,rfl,rfl,rfl⟩
      have eq : ds = [] := by simpa using hd
      subst ds
      exact .whileDone (by rw [ends]; exact lt_irrefl _)
  | succ len ih =>
    have guard : r 38 < r 57 := by
      change (r 38).val < (r 57).val
      rw [cur,stop,word_val _ _ (by omega),word_val _ _ fits]
      omega
    have succInput (d : Digit) :
        let next := (d.step r m).bank
        next 59 = 1 ∧ next 38 = word w (start+1) ∧ next 57 = word w (start+1+len) := by
      obtain ⟨o,e,v⟩ := step_cursors d r m one
      exact ⟨o,by rw [v,cur,word_add,word_one],by rw [e,stop]; congr 1; omega⟩
    constructor
    · intro h
      cases h with
      | atom ha _ _ => cases ha
      | whileDone hg => contradiction
      | whileStep _ first tail =>
        obtain ⟨d,hd,rfl,rfl,rfl⟩ := step_inv first
        obtain ⟨o,c,e⟩ := succInput d
        obtain ⟨ds,hds,rfl,rfl,rfl⟩ := (ih (start+1) _ _ o c e (by omega)).mp tail
        exact ⟨d::ds,by simp [hd,hds,List.replicate_succ],rfl,rfl,rfl⟩
    · rintro ⟨ds,hd,rfl,rfl,rfl⟩
      cases ds with
      | nil => simp [List.replicate_succ] at hd
      | cons d ds =>
        obtain ⟨hm,hds⟩ := List.cons.inj (show d.mode::ds.map Digit.mode = mode::List.replicate len mode by
          simpa [List.replicate_succ] using hd)
        obtain ⟨o,c,e⟩ := succInput d
        exact .whileStep guard (hm ▸ step_run _ _ d r m)
          ((ih (start+1) _ _ o c e (by omega)).mpr ⟨ds,hds,rfl,rfl,rfl⟩)

/-- The only choices are local singleton bits, each made at a positive-sign step. -/
theorem walk_cost (ds : List Digit) (r : Bank w) (m : Memory w) :
    let es := walkTrace ds r m
    TraceOK es (ds.flatMap Digit.choices) es.length ∧ traceCost es ≤ 5*ds.length+1 := by
  induction ds generalizing r m with
  | nil => simp [walkTrace,TraceOK,tick,traceCost,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra]
  | cons d ds ih =>
    obtain ⟨step,hs,hcost⟩ := d.trace_spec r m
    obtain ⟨rest,hr⟩ := ih (d.step r m).bank (d.step r m).mem
    refine ⟨by simpa [walkTrace] using (step.append rest).cons_tick,?_⟩
    change 1+traceCost ((d.step r m).trace++_) ≤ _
    simp only [traceCost,VPVNP.RAMBuckets.cost_append,List.length_cons]
    change 1+(traceCost (d.step r m).trace+traceCost (walkTrace ds _ _)) ≤ _
    omega

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDirectoryScan

/-! # Sparse native traversal of all Section 7.3 delivery records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Consecutive emitted words for a range of candidate indices. -/
def stream (row : ℕ → Row) (w i n : ℕ) : List (Word w) :=
  (List.range' i n).flatMap fun j => output w (row j)

private theorem placement_putWords {w : ℕ} (m : Memory w) (a base : ℕ) (xs : List (Word w))
    (h : a+xs.length ≤ base) :
    placement (readings (putWords m a xs)) base = placement (readings m) base := by
  funext j
  simp only [placement,readings]
  rw [putWords_outside _ _ _ _ (Or.inr (by omega : a+xs.length ≤ base+j*2)),
    putWords_outside _ _ _ _ (Or.inr (by omega : a+xs.length ≤ base+j*2+1))]

/-- Scanning a suffix from a populated prefix emits its live rows exactly in order. Its
cost is linear in the number of public candidates even when the rows carry many bits. -/
theorem scan_runs (d : Layout) (pb lb : ℕ) (pp lp : ℕ → ℕ × ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (i n : ℕ) (hindex : i+n = d.candidates)
    (positive : 0 < d.processors ∧ 0 < d.fields)
    (fits : ∀ j < d.candidates, if j < 2*d.entries then LayoutFitsPrivate d w pb pp j
      else LayoutFitsLive d w lb lp j)
    (s : Bank w) (m : Memory w) (a : ℕ) (h : Prepared d pb lb (readings s))
    (hi : (s 19).val = i) (ha : (s 20).val = a)
    (hp : placement (readings m) pb = pp) (hl : placement (readings m) lb = lp)
    (bounds : a+7*n < 2^w ∧ a+7*n ≤ pb ∧ a+7*n ≤ lb) :
    let words := stream (d.row pp lp) w i n
    ∃ es t, Runs pub macros (.whileLt 19 18 rowStep) s m es t (putWords m a words) ∧
      traceCost es ≤ (candidate.slots+19)*n+1 ∧ (t 20).val = a+words.length ∧ t 21 = s 21 := by
  induction n generalizing i a s m with
  | zero =>
    have endLoop : ¬ s 19 < s 18 := by
      change ¬ (s 19).val < (s 18).val
      have last : (s 18).val = d.candidates := h.derived.2.2.2.2.2
      omega
    exact ⟨_,s,.whileDone endLoop,le_rfl,by simpa [stream] using ha,rfl⟩
  | succ n ih =>
    let row := d.row pp lp i
    let first := output w row
    have size : first.length ≤ 7 := by rw [show first = output w row by rfl,output_length]; split <;> decide
    have lt : i < d.candidates := by omega
    have hn : d.candidates < 2^w := (h.derived.2.2.2.2.2 ▸ (s 18).isLt)
    have go : s 19 < s 18 := by
      change (s 19).val < (s 18).val
      rw [hi,show (s 18).val = d.candidates from h.derived.2.2.2.2.2]
      exact lt
    have valid := candidate_safe (readings pub) (readings m) (readings s) h positive.1 positive.2
      (by simpa only [readings,hi,hp,hl] using fits i lt)
    obtain ⟨es,t,run,ct,stable,next,ptr,h21⟩ :=
      rowStep_runs pub macros s m a h ha (by omega) (by omega) valid
    simp only [hp,hl,hi] at run next ptr
    let m' := putWords m a first
    have hp' : placement (readings m') pb = pp := (placement_putWords m a pb first (by omega)).trans hp
    have hl' : placement (readings m') lb = lp := (placement_putWords m a lb first (by omega)).trans hl
    obtain ⟨fs,z,loop,ft,addr,end21⟩ := ih (i+1) (by omega) t m' (a+first.length) stable
      next ptr hp' hl' (by omega)
    let words := stream (d.row pp lp) w (i+1) n
    have join : stream (d.row pp lp) w i (n+1) = first ++ words := by
      simp only [stream,List.range'_succ,List.flatMap_cons,first,row,words]
    refine ⟨tick w :: (es++fs),z,?_,?_,?_,end21.trans h21⟩
    · rw [join,putWords_append]
      exact .whileStep go run loop
    · change 1+traceCost (es++fs) ≤ (candidate.slots+19)*(n+1)+1
      rw [show traceCost (es++fs) = traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..,
        Nat.mul_succ]
      omega
    · rw [join,List.length_append]
      simpa [words,Nat.add_assoc] using addr

/-- Expanding the completed compact directory gives exactly the native word stream. -/
theorem stream_directory (d : Layout) (pp lp : ℕ → ℕ × ℕ) (w : ℕ) :
    stream (d.row pp lp) w 0 d.candidates =
      (d.directory pp lp).flatMap fun r => r.words.map (DiagonalResidueRAM.word w) := by
  simp only [stream,← List.range_eq_range',Layout.directory]
  generalize List.range d.candidates = xs
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    by_cases h : (d.row pp lp j).width = 0 <;>
      simpa [List.flatMap_cons,List.map_cons,output,h,Nat.pos_iff_ne_zero] using ih

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteCellCounts

/-! # Unique finite-field multiplicity reports in a private cell

The bit bank first lists the network lanes and then one fixed-width subtotal per
field element. For any list of local sites and any fixed cable assignment, exactly
one tuple of subtotal words passes the cell checker. Its field-valued scanner
returns the product of all selected site entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory

open Crossing CellSparse VPVNP.RAMSerialization
open scoped Classical BigOperators

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Fintype F]

/-- Numbering of every bit of a subtotal following the last original wire bit. -/
noncomputable def claimAddress (w : ℕ) (v : Fin (Fintype.card F)) (i : Fin w) : ℕ :=
  Fintype.card (Wire N) + (finProdFinEquiv (i,v)).val

/-- A public box record references one copy of the cell's local input tables. -/
noncomputable def directory (sites : List N.Site) (table : N.Tables F) (w : ℕ) : Directory where
  boxes := [sites.map (factor N table)]
  records := [.box 0 0 1 0]
  reportedCounts := List.ofFn fun v : Fin (Fintype.card F) => List.ofFn (claimAddress N w v)

/-- Convert a guessed tuple of subtotal words to their actual bank positions. -/
noncomputable def tail (w : ℕ) (claims : Fin (Fintype.card F) → Fin w → Bool) (j : ℕ) : Bool :=
  if hj : j - Fintype.card (Wire N) < w * Fintype.card F then
    let pair := finProdFinEquiv.symm (⟨j-Fintype.card (Wire N),hj⟩ : Fin (w*Fintype.card F))
    claims pair.2 pair.1
  else false

private theorem bank_claim (w : ℕ) (a : N.Assignment) (x : Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) (v : Fin (Fintype.card F)) (i : Fin w) :
    bank N a x (tail N w c) (claimAddress N w v i) = c v i := by
  have h := (finProdFinEquiv (i,v)).isLt
  simp only [bank,claimAddress,Nat.not_lt_of_ge (Nat.le_add_right ..),dite_false,tail,Nat.add_sub_cancel_left,
    h,dite_true,Fin.eta,Equiv.symm_apply_apply]

/-- The checked subtotal at a named scalar equals the integer encoded by those
physical claim bits, including at the empty word width. -/
theorem word_claim (w : ℕ) (a : N.Assignment) (x : Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) (v : Fin (Fintype.card F)) :
    word (bank N a x (tail N w c)) (List.ofFn (claimAddress N w v)) = ((wordBits w).symm (c v)).val := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · rw [word_digit _ _ _ (by simpa using hi)]
    simp only [List.getElem_ofFn,bank_claim]
    exact (congrFun ((wordBits w).apply_symm_apply (c v)) ⟨i,hi⟩).symm.trans (VPVNP.LiveHeader.testBit_wordBits _ _).symm
  · have hpow : 2^w ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
    have hleft := word_bound (bank N a x (tail N w c)) (List.ofFn (claimAddress N w v))
    rw [List.length_ofFn] at hleft
    rw [Nat.testBit_lt_two_pow (hleft.trans_le hpow),Nat.testBit_lt_two_pow (((wordBits w).symm (c v)).isLt.trans_le hpow)]

/-- The scalar position selected at each stored site. -/
noncomputable def ids (sites : List N.Site) (table : N.Tables F) (a : N.Assignment) (x : Ports bits) : List ℕ :=
  sites.map fun s => (Fintype.equivFin F (N.read table a x s)).val

private theorem siteObservations (sites : List N.Site) (table : N.Tables F) (a : N.Assignment) (x : Ports bits)
    (extra : ℕ → Bool) (w : ℕ) : (directory N sites table w).observations (bank N a x extra) =
    some ((ids N sites table a x).map fun v => (false,some v)) := by
  have visits : (directory N sites table w).occurrences = sites.map (fun s => (⟨factor N table s,0,0⟩ : Occurrence)) := by
    simp [Directory.occurrences,directory,List.map_map,Function.comp_def,List.range_succ]
  rw [Directory.observations,visits]
  clear visits
  induction sites with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons,List.mapM_cons,observe_factor,Option.bind_some,ih,Option.pure_def,Option.bind_eq_bind,ids] at *

private theorem idFacts (vs : List ℕ) :
    ((vs.map fun v => (false,some v)).filterMap Prod.snd) = vs ∧
    (((vs.map fun v => (false,some v)).map Prod.fst).foldl Bool.xor false) = false := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    constructor
    · change v :: _ = v :: vs
      rw [ih.1]
    · exact ih.2

/-- The literal sparse count checks enforce exactly the true multiplicity in
every numbered field position. -/
theorem countsValid_iff (sites : List N.Site) (table : N.Tables F) (w : ℕ) (a : N.Assignment) (x : Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) :
    countsValid (bank N a x (tail N w c)) (directory N sites table w).reportedCounts
      ((ids N sites table a x).map fun v => (false,some v)) ↔
      ∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val := by
  simp only [countsValid,(idFacts _).1,directory,List.length_ofFn]
  constructor
  · rintro ⟨_, h⟩ j
    have hj := h (Fin.cast (List.length_ofFn ..).symm j)
    simpa only [Fin.getElem_fin,List.getElem_ofFn,Fin.val_cast,word_claim] using hj
  · intro h
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hz
      exact Fin.isLt _
    · rintro ⟨v,hv⟩
      let j : Fin (List.ofFn fun i : Fin (Fintype.card F) => List.ofFn (claimAddress N w i)).length := ⟨v,hv⟩
      have hj := h (Fin.cast (List.length_ofFn ..) j)
      simpa only [j,Fin.cast_mk,Fin.getElem_fin,List.getElem_ofFn,word_claim] using hj

/-- If all observations fit, there is exactly one accepted report tuple. -/
theorem unique_claims (sites : List N.Site) (table : N.Tables F) (w : ℕ) (fits : sites.length < 2^w)
    (a : N.Assignment) (x : Ports bits) :
    ∃! c : Fin (Fintype.card F) → Fin w → Bool,
      countsValid (bank N a x (tail N w c)) (directory N sites table w).reportedCounts
        ((ids N sites table a x).map fun v => (false,some v)) := by
  let idList := ids N sites table a x
  let num (j : Fin (Fintype.card F)) : Fin (2^w) := ⟨idList.count j.val,
    (List.count_le_length ..).trans_lt (by simpa [idList,ids] using fits)⟩
  refine ⟨fun j => wordBits w (num j), (countsValid_iff ..).mpr (fun j => by simp [num,idList]), ?_⟩
  intro c hc
  funext j
  apply (wordBits w).symm.injective
  apply Fin.ext
  simpa [num,idList] using ((countsValid_iff ..).mp hc j).symm

/-- Interpret each literal position as its original scalar. -/
noncomputable def scalar (sites : List N.Site) (table : N.Tables F) (w : ℕ) :
    Fin (directory N sites table w).reportedCounts.length → F :=
  fun j => (Fintype.equivFin F).symm (Fin.cast (by simp [directory]) j)

variable [Field F]

/-- With an arbitrary proposed tuple the field-valued private scanner returns
the original local product on the unique passing tuple and zero on the others. -/
theorem scan_claims (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (a : N.Assignment) (x : Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    let B := directory N sites table w
    let z := bank N a x (tail N w c)
    let counts := fun i : Fin B.reportedCounts.length => B.reportedCounts[i].map z
    (B.weight z : F) * FieldStack.productPaths (FieldPowers.program (scalar N sites table w))
      FieldPowers.factor (fun _ => 1) (1 + ∑ i, (2*(counts i).length+2)) (.visit (Fin.last _)) counts =
      if (∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val) then
        (sites.map (N.read table a x)).prod else 0 := by
  intro B z counts
  rw [FieldPowers.cell_weight,siteObservations]
  have hp : ∀ r ∈ B.records, r.Valid B.boxes z := by simp [B,directory,Record.Valid]
  change (if (∀ r ∈ B.records, r.Valid B.boxes z) ∧ countsValid z B.reportedCounts _ then _ else 0) = _
  by_cases hc : ∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val
  · have hv := (countsValid_iff N sites table w a x c).mpr hc
    rw [ite_eq_left ⟨hp,hv⟩, ite_eq_left hc, (idFacts _).1,(idFacts _).2]
    simp only [Bool.false_eq_true,ite_false,one_mul]
    unfold ids
    rw [List.map_map]
    congr 2
    funext s
    have hh := (Fintype.equivFin F (N.read table a x s)).isLt
    simp only [Function.comp_apply,FieldPowers.entry,scalar,B,directory,List.length_ofFn,hh,dite_true]
    apply (Fintype.equivFin F).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext rfl
  · have hv := (countsValid_iff N sites table w a x c).not.mpr hc
    rw [ite_eq_right (fun h => hv h.2), ite_eq_right hc]


end FieldDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteLocalCell

/-! # A private component at one public cell of the finite-field construction

Its sites and private cables are exactly the fine sites and whole cables inside
the cell. A crossing cable has one local port, at its endpoint in this cell.
All remaining local ports are the original external inputs attached here.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteLocalCell

open Crossing
open scoped BigOperators Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {Cell : Type} [Fintype Cell] [DecidableEq Cell] (cell : N.Site → Cell) (c : Cell)

/-- An endpoint of a crossing cable at this cell. A crossing has only one such endpoint here. -/
abbrev Boundary := {e : N.CrossingEdge cell // cell (N.src e.val) = c ∨ cell (N.dst e.val) = c}

/-- An original externally supplied port attached to a fine site inside this cell. -/
abbrev External := {p : P // cell (N.attach p) = c}

/-- Locally supplied crossing cables and original ports. -/
abbrev Port := Boundary N cell c ⊕ External N cell c

/-- The supplied words retain their original widths. -/
def portWidth : Port N cell c → ℕ :=
  Sum.elim (fun e => N.width e.val.val) (fun p => bits p.val)

/-- The one endpoint of a crossing edge lying inside the cell. -/
def endpoint (e : Boundary N cell c) : {v : N.Site // cell v = c} :=
  if hs : cell (N.src e.val.val) = c then ⟨N.src e.val.val,hs⟩
  else ⟨N.dst e.val.val,e.property.resolve_left hs⟩

/-- A tensor network for just one local box, before summing its fine private
cable words. Its internal assignment type is the cell's exact InsideAssignment. -/
abbrev network : Network D (Port N cell c) (portWidth N cell c) where
  Site := {v : N.Site // cell v = c}
  Edge := N.InsideEdge cell c
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := ⟨N.src e.val,e.property.1⟩
  dst e := ⟨N.dst e.val,e.property.2⟩
  width e := N.width e.val
  attach := Sum.elim (endpoint N cell c) (fun p => ⟨N.attach p.val,p.property⟩)
  position v := N.position v.val
  in_ball v := N.in_ball v.val

/-- The external data at this box is precisely its incident crossing words
and attached original port words. -/
def ports (a : ∀ e : Boundary N cell c, Fin (N.width e.val.val) → Bool)
    (x : ∀ p : External N cell c, Fin (bits p.val) → Bool) : Ports (portWidth N cell c) :=
  fun q => match q with
    | .inl e => a e
    | .inr p => x p

omit [Fintype P] [Fintype Cell] in
/-- The local endpoint of the crossing cable agrees with the fine site that reads it. -/
private theorem endpoint_eq (v : {v : N.Site // cell v = c}) (e : N.Edge)
    (cross : cell (N.src e) ≠ cell (N.dst e)) (hv : N.src e = v.val ∨ N.dst e = v.val) :
    endpoint N cell c ⟨⟨e,cross⟩,hv.imp (fun h => (congrArg cell h).trans v.property)
      (fun h => (congrArg cell h).trans v.property)⟩ = v := by
  apply Subtype.ext
  rcases hv with hs | hd
  · simp only [endpoint,dite_eq_left ((congrArg cell hs).trans v.property)]
    exact hs
  · have hn : cell (N.src e) ≠ c := fun hs => cross (hs.trans ((congrArg cell hd).trans v.property).symm)
    simp only [endpoint,dite_eq_right hn]
    exact hd

/-- Restrict each fine table to the local network. An edge that stays in
the cell reads a private cable. Every other incident fine edge reads the
external word at its unique crossing port. -/
noncomputable def tables {A : Type*} (table : N.Tables A) : (network N cell c).Tables A :=
  fun v a x => table v.val (fun e =>
    if h : cell (N.src e.val) = cell (N.dst e.val) then
      let ends := e.property.imp (fun hs => (congrArg cell hs).trans v.property)
        (fun hd => (congrArg cell hd).trans v.property)
      let hs := ends.elim id (h.trans ·)
      a ⟨⟨e.val,hs,h.symm.trans hs⟩, e.property.imp (fun hh => Subtype.ext hh) (fun hh => Subtype.ext hh)⟩
    else
      x ⟨.inl ⟨⟨e.val,h⟩,e.property.imp (fun hs => (congrArg cell hs).trans v.property)
        (fun hd => (congrArg cell hd).trans v.property)⟩, endpoint_eq N cell c v _ h e.property⟩)
    (fun p => x ⟨.inr ⟨p.val,(congrArg cell p.property).trans v.property⟩,Subtype.ext p.property⟩)

omit [Fintype P] in
/-- The complete local contraction, with exactly its local assignments and
boundary lanes, equals the corresponding polynomial or field entry in the
aggregated physical cell table. -/
theorem value_eq_cellTables {A : Type*} [CommSemiring A]
    (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (table : N.Tables A) (a x) :
    (network N cell c).value (tables N cell c table) (ports N cell c a x) =
      N.cellTables cell position table c a x := by
  unfold Network.value Network.cellTables
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro z _
  apply Finset.prod_congr (Finset.ext fun _ => by simp)
  intro v _
  apply congrArg (fun e => table v.val e (fun p => x ⟨p.val,(congrArg cell p.property).trans v.property⟩))
  funext e
  by_cases h : cell (N.src e.val) = cell (N.dst e.val) <;> simp [h,ports]

end FiniteLocalCell

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReturningRange

/-! # Overflow rejection implies natural bounds on each actually returned operand stream -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyScatter

open VPVNP.BurstRAM RoutingISA
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0108 (recordsAt_congr)

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Every intermediate addition in a returning scatter passed its actual overflow
check. Consequently even a guessed stream that has not been authenticated elsewhere
has a genuinely bounded natural subtotal at every address whenever the loop returns. -/
theorem loop_return_guards (rs : List (ℕ × ℕ)) {s t : Bank w} {m mt : Memory w} {es}
    {base dim p stop : ℕ} (loaded : Loaded s base dim p stop)
    (span : p+2*rs.length=stop) (separate : Separate base dim p stop) (records : RecordsAt m p rs)
    (run : Runs pub mac (.whileLt 50 51 body) s m es t mt) :
    (∀ r ∈ rs, r.1<dim) ∧ ∀ a, (m a).val+incrementAt base a rs < 2^w := by
  induction rs generalizing s m p es with
  | nil => simp [incrementAt]
  | cons r rs ih =>
    rcases r with ⟨i,v⟩
    obtain ⟨coord,inc,tail⟩ := records
    obtain ⟨hb,hd,hp,he,one⟩ := loaded
    have hs : stop < 2^w := he ▸ (s 51).isLt
    have more : s 50 < s 51 := by
      change (s 50).val < (s 51).val
      simp only [List.length_cons] at span
      omega
    cases run with
    | atom bad _ _ => cases bad
    | whileDone done => exact (done more).elim
    | whileStep _ first rest =>
      have guards := body_guards first
      have ptr : (s 50+s 63).val=p+1 := by
        rw [Fin.val_add,hp,one,Nat.mod_eq_of_lt]
        simp only [List.length_cons] at span
        omega
      have bounded : base+i < 2^w := by simpa only [hb,hp,coord] using guards.2.2.1
      have addr : (s 48 + m (s 50).val).val=base+i := by rw [Fin.val_add,hp,hb,coord,Nat.mod_eq_of_lt bounded]
      have noWrap : (m (base+i)).val+v < 2^w := by simpa only [ptr,addr,inc] using guards.2.2.2
      have hi : i<dim := by
        have test : (m (s 50).val).val < (s 49).val := guards.2.1
        rwa [hp,hd,coord] at test
      have len : p+2+2*rs.length=stop := by simp only [List.length_cons] at span; omega
      obtain ⟨_,u,step,next,_,_⟩ := body_runs pub mac s m ⟨hb,hd,hp,he,one⟩ (by omega) hi bounded noWrap coord inc
      obtain ⟨_,eq,bank⟩ := first.unique_of_deterministic (by decide) step
      rw [eq,bank] at rest
      let m' := Function.update m (base+i) (m (base+i)+m (p+1))
      have intact : RecordsAt m' (p+2) rs := recordsAt_congr m m' rs _ tail (fun a lo top => by
        have off := separate i hi
        have other : a≠base+i := by omega
        simp [m',other])
      have continued : Separate base dim (p+2) stop := by
        intro j hj
        have off := separate j hj
        omega
      obtain ⟨remaining,total⟩ := ih next len continued intact rest
      refine ⟨?_,?_⟩
      · intro r mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact hi
        · exact remaining r later
      intro a
      by_cases same : a=base+i
      · subst a
        have add : (m (base+i)+m (p+1)).val=(m (base+i)).val+v := by
          rw [Fin.val_add,inc,Nat.mod_eq_of_lt noWrap]
        simpa [m',incrementAt,add,Nat.add_assoc] using total (base+i)
      · simpa [m',incrementAt,same,Ne.symm same] using total a

/-- Returning through the whole scatter includes a returning guarded loop. -/
theorem scatter_return_guards (rs : List (ℕ × ℕ)) {s t : Bank w} {m mt : Memory w} {es}
    {base dim p stop : ℕ} (loaded : Loaded s base dim p stop)
    (span : p+2*rs.length=stop) (separate : Separate base dim p stop) (records : RecordsAt m p rs)
    (run : Runs pub mac scatter s m es t mt) :
    (∀ r ∈ rs, r.1<dim) ∧ ∀ a, (m a).val+incrementAt base a rs < 2^w := by
  cases run with
  | atom bad _ _ => cases bad
  | seq first _ => exact loop_return_guards rs loaded span separate records first

end DiagonalTallyScatter

end BorderVNP
end Computability
end OAI

end
