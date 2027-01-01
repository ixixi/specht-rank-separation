module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0025
public import Mathlib.Tactic.FinCases
public import OAI.Computability.VPVNP.RAMTapeNamed
public import Mathlib.Tactic.DeriveFintype
public import OAI.Computability.VPVNP.RAMExecution
public import OAI.Computability.VPVNP.RAMTapePublicExprArithmetic

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamProbeStage

/-! # Staging and appending one physical half of a team memory probe -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamProbeEmit

open VPVNP BurstRAM RAMTape RAMSerialization

/-- The four words carried by a logical memory probe. -/
inductive Operand where
  | address | tick | before | after
  deriving DecidableEq

instance : Fintype Operand where
  elems := {.address, .tick, .before, .after}
  complete k := by cases k <;> decide

/-- Original inputs, widened copies, the record buffer and a scratch port. -/
inductive Port where
  | operand (k : Operand)
  | lifted (k : Operand)
  | buffer (p : RecordBuffer.Port)
  | temp
  deriving DecidableEq, Fintype

/-- A single read or write half of the probe in the sorting word format. -/
def half {W : ℕ} (z : Operand → Word W) (phase : Bool) : WordRecord W :=
  ⟨if phase then .write else .read, z .address, if phase then z .after else z .before,
   z .tick, Fin.ofNat (2^W) (2*(z .address).val+phase.toNat)⟩

/-- The staged fields have bounded widths, and the widened operands remain available. -/
structure Ready {W : ℕ} (hw : 2 ≤ W) (H : ℕ) (z : Operand → Word W)
    (rs : List (WordRecord W)) (s : Stacks Port) : Prop where
  lifted : ∀ k, s (.lifted k) = BurstRAM.wordBits (z k)
  buffer : RecordBuffer.Holds hw H rs (s ∘ Port.buffer)
  fields : ∀ j, (s (.buffer (.field j))).length ≤ W

private def source (phase : Bool) : Fin 5 → Operand :=
  ![.address, .address, if phase then .after else .before, .tick, .address]

private def operation (phase : Bool) : Fin 5 → TeamTapeInputEmit.Op :=
  ![.literal (if phase then 3 else 2), .copy, .copy, .copy, .double phase]

private def ports (k : Operand) : TeamTapeInputEmit.Port → Port
  | .bits => .temp
  | .cursor => .lifted k
  | .buffer p => .buffer p

private theorem ports_inj (k : Operand) : Function.Injective (ports k) := by
  intro a b he
  cases a <;> cases b <;> simp_all [ports]

variable {W H : ℕ} {hw : 2 ≤ W} {z : Operand → Word W}
variable {rs : List (WordRecord W)} {s : Stacks Port} {phase : Bool}

private theorem field_value (ha : 2*(z .address).val+phase.toNat < 2^W) (j : Fin 5) :
    Fin.ofNat (2^W) ((operation phase j).eval (z (source phase j)).val) =
      (recordFormat hw).words (some (half z phase)) j := by
  have small : 4 ≤ 2^W := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have hz (k : Operand) : (z k).val < 2^W := (z k).isLt
  have haddr : (z .address).val < 2^W := by omega
  fin_cases j <;> cases phase <;> apply Fin.ext <;>
    first | rfl | (change (_ % (2^W)) = _; simp [operation, source, TeamTapeInputEmit.Op.eval,
      half, recordFormat, Nat.mod_eq_of_lt (show 2 < 2^W by omega),
      Nat.mod_eq_of_lt (show 3 < 2^W by omega)]; first | rfl | exact Nat.mod_eq_of_lt haddr | exact Nat.mod_eq_of_lt (hz _))

private def load (phase : Bool) (j : Fin 5) : FiniteRoutine Port :=
  (TeamTapeInputEmit.load (.stage j) (operation phase j)).onPorts (ports (source phase j))

private theorem load_runs (ready : Ready hw H z rs s) (ha : 2*(z .address).val+phase.toNat < 2^W)
    (j : Fin 5) :
    (load phase j).Runs ((s (.buffer (.field j))).length+7*W+3) s
      (Function.update s (.buffer (.field j)) (BurstRAM.wordBits ((recordFormat hw).words (some (half z phase)) j))) := by
  let p := ports (source phase j)
  have h := TeamTapeInputEmit.load_runs (.stage j) (operation phase j) (s ∘ p)
    (z (source phase j)) (ready.lifted _) ready.buffer.scratch ready.buffer.output
  simp only [TeamTapeInputEmit.Move.dst] at h
  rw [field_value (hw := hw) ha j] at h
  apply FiniteRoutine.runs_onPorts_framed _ (ports_inj _) h (fun _ => rfl)
  · intro k
    cases k with
    | bits | cursor => simp [ports, p]
    | buffer i =>
      by_cases hi : i = .field j <;> simp [ports, p, hi]
  · intro k hk
    exact Function.update_of_ne (Ne.symm (hk (.buffer (.field j)))) ..

private theorem updateField (ready : Ready hw H z rs s) (j : Fin 5) (v : Word W) :
    Ready hw H z rs (Function.update s (.buffer (.field j)) (BurstRAM.wordBits v)) := by
  refine ⟨fun k => by simpa using ready.lifted k, ?_, ?_⟩
  · obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ready.buffer
    exact ⟨h1, by simpa using h2, by simpa using h3, by simpa using h4,
      by simpa using h5, by simpa using h6⟩
  · intro i
    by_cases hij : i = j
    · subst i; simp
    · simpa [hij] using ready.fields i

private def stage (phase : Bool) : List (Fin 5) → FiniteRoutine Port
  | [] => .ret
  | j :: js => (load phase j).followedBy (stage phase js)

private theorem stage_runs (ready : Ready hw H z rs s) (ha : 2*(z .address).val+phase.toNat < 2^W)
    (js : List (Fin 5)) :
    ∃ t out, t ≤ js.length*(8*W+3)+1 ∧ (stage phase js).Runs t s out ∧
      Ready hw H z rs out ∧ (∀ k, out (.operand k) = s (.operand k)) ∧ out .temp = s .temp ∧
      ∀ j, out (.buffer (.field j)) =
        if j ∈ js then BurstRAM.wordBits ((recordFormat hw).words (some (half z phase)) j)
        else s (.buffer (.field j)) := by
  induction js generalizing s with
  | nil => exact ⟨1,s,by simp,Routine.runs_ret s,ready,fun _ => rfl,rfl,by simp⟩
  | cons j js ih =>
    let v := (recordFormat hw).words (some (half z phase)) j
    let mid := Function.update s (.buffer (.field j)) (BurstRAM.wordBits v)
    obtain ⟨t,out,ht,hr,hs,hk,htmp,hf⟩ := ih (s := mid) (updateField ready j v)
    refine ⟨_,out,?_,(load_runs ready ha j).followedBy hr, hs,
      fun k => by simpa [mid] using hk k, by simpa [mid] using htmp, ?_⟩
    · rw [List.length_cons, Nat.succ_mul js.length (8*W+3)]; have := ready.fields j; omega
    · intro i
      rw [hf]
      by_cases hi : i ∈ js <;> by_cases hj : i = j <;> simp_all [mid, v]

/-- Stage the five fields of one probe half and append their serialized slot. -/
def emitHalf (phase : Bool) : FiniteRoutine Port :=
  (stage phase (List.finRange 5)).followedBy (RecordBuffer.appendRecord.onPorts Port.buffer)

/-- Emitting a physical probe half uses one free slot and preserves the input operands
and scratch port. The tick and phase ordinal are the ones used by the physical sorter. -/
theorem emitHalf_runs (ready : Ready hw H z rs s) (ha : 2*(z .address).val+phase.toNat < 2^W)
    (free : rs.length < 4*H) :
    ∃ t out, t ≤ 65*W+28 ∧ (emitHalf phase).Runs t s out ∧
      Ready hw H z (rs ++ [half z phase]) out ∧
      (∀ k, out (.operand k) = s (.operand k)) ∧ out .temp = s .temp := by
  obtain ⟨t,mid,ht,hr,hm,hk,htmp,hfields⟩ := stage_runs ready ha (List.finRange 5)
  let r := half z phase
  have hf (j : Fin 5) : mid (.buffer (.field j)) = BurstRAM.wordBits ((recordFormat hw).words (some r) j) :=
    by simpa only [List.mem_finRange, ite_true] using hfields j
  obtain ⟨em, holds⟩ := hm.buffer.emit free r hf
  let small := RecordBuffer.emitted (mid ∘ Port.buffer) (List.replicate (4*H-(rs.length+1)) true)
    (List.ofFn ((recordFormat hw).encode (some r)))
  let out := installStacks Port.buffer mid small
  have hu (k : RecordBuffer.Port) : out (.buffer k) = small k :=
    installStacks_at (fun _ _ he => Port.buffer.inj he) ..
  have ho {k : Port} (hk' : ∀ p, Port.buffer p ≠ k) : out k = mid k := installStacks_outside _ _ hk'
  have he : (RecordBuffer.appendRecord.onPorts Port.buffer).Runs (25*W+12) mid out :=
    RecordBuffer.appendRecord.runs_onPorts_framed (fun _ _ hh => Port.buffer.inj hh) em
      (fun _ => rfl) hu (fun _ h => ho h)
  refine ⟨_,out,?_,hr.followedBy he,?_,fun k => (ho (by simp)).trans (hk k), (ho (by simp)).trans htmp⟩
  · rw [List.length_finRange] at ht; omega
  · refine ⟨fun k => (ho (by simp)).trans (hm.lifted k), ?_, ?_⟩
    · have eq : out ∘ Port.buffer = small := funext hu
      rw [eq]; exact holds
    · intro j
      rw [hu]
      simpa [small, RecordBuffer.emitted] using hm.fields j

end TeamProbeEmit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamGuard

/-! # A total signed validator with a unary stack clock

A timeout rejects canonically before the next instruction. One stack holds one bit per
remaining instruction. All other stacks and all genuine nondeterministic choices agree with
the original machine. The stopping bound applies on arbitrary stack contents and controls.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamGuard

open VPVNP.RAMTape TeamStack VPVNP.UniversalMachine StackCompiler

variable {K L Q R : Type*} [DecidableEq K] [DecidableEq L]

/-- Signed counts are preserved by relabeling the registers and finite control. -/
theorem paths_lift {src : StackCode K Q} {target : StackCode L R} {neg : Q → Bool} {neg' : R → Bool}
    (ports : K → L) (hp : Function.Injective ports) (labels : Q → R) (base : Stacks L)
    (hc : ∀ q, target (labels q) = (src q).rename ports labels) (hs : ∀ q, neg' (labels q) = neg q)
    (t : ℕ) (q : Q) (s : Stacks K) :
    TeamStack.paths target neg' t (labels q) (installStacks ports base s) = TeamStack.paths src neg t q s := by
  induction t generalizing q s with
  | zero => rfl
  | succ t ih =>
    rw [TeamStack.paths, hc, TeamStack.paths]
    cases src q <;> simp only [StackOp.rename, Function.comp_apply, installStacks_at hp,
      installStacks_update hp, ih, hs]

/-- Deterministic preparatory steps preserve the entire signed count at the remaining clock. -/
theorem runs_paths {src : StackCode K Q} {t q s q' s'} (run : StackRuns src t q s q' s')
    (neg : Q → Bool) (fuel : ℕ) :
    TeamStack.paths src neg (fuel+t) q s = TeamStack.paths src neg fuel q' s' := by
  induction run with
  | nil => rfl
  | cons hs _ ih => cases hs <;> simp_all [TeamStack.paths]

/-- Signed version of the named-port compiler, with the program's literal prefix on input. -/
theorem prefix_named [Fintype K] [Fintype Q] (input : K) (code : StackCode K Q)
    (neg : Q → Bool) (start : Q) (payload : Word) (T : ℕ) :
    let P := machine (labeledCode input code) neg start
    let raw := programPrefix P ++ payload
    StopsWithin code T start (labeledInput input raw) →
    T * (6 * (raw.length + (Fintype.card K+1) + T) + 4) ≤ raw.length^100 →
    signedCount raw.get = TeamStack.paths code neg T start (labeledInput input raw) := by
  intro P raw stops clock
  have h := (stopsWithin_lift (target := labeledCode input code) (labeledPort input)
    (labeledPort_injective input) id (inputStacks raw) (fun _ => rfl) T start _).2 stops
  have hp := paths_lift (target := labeledCode input code) (neg := neg) (neg' := neg) (labeledPort input)
    (labeledPort_injective input) id (inputStacks raw) (fun _ => rfl) (fun _ => rfl) T start (labeledInput input raw)
  rw [installedInput] at h hp
  exact (prefix_value (labeledCode input code) neg start payload T h clock).trans hp

/-- Before each instruction, a fresh state pops a single tick from the budget. -/
inductive Phase (Q : Type*) where
  | check (q : Q)
  | execute (q : Q)
  | timeout
  deriving Fintype

/-- The validator can only access its own ports, independently of the dedicated fuel stack. -/
def code (src : StackCode K Q) : StackCode (K ⊕ Unit) (Phase Q)
  | .check q => .pop (.inr ()) fun b => if b.isSome then .execute q else .timeout
  | .execute q => (src q).rename Sum.inl Phase.check
  | .timeout => .halt false

/-- Timeouts and clock checks have zero sign bit. -/
def negative (neg : Q → Bool) : Phase Q → Bool
  | .execute q => neg q
  | _ => false

/-- The clock stack is disjoint from the original data, including the input. -/
def bank (s : Stacks K) (fuel : ℕ) : Stacks (K ⊕ Unit) :=
  Sum.elim s fun _ => List.replicate fuel true

private theorem consume (s : Stacks K) (t : ℕ) :
    Function.update (bank s (t+1)) (.inr ()) ((bank s (t+1) (.inr ())).tail) = bank s t := by
  funext i
  cases i with
  | inl => simp [bank]
  | inr u => cases u; simp [bank, List.replicate_succ]

omit [DecidableEq K] in
@[simp] private theorem bank_inl (s : Stacks K) (t : ℕ) (k : K) : bank s t (.inl k) = s k := rfl

private theorem modify (s : Stacks K) (t : ℕ) (k : K) (v : List Bool) :
    Function.update (bank s t) (.inl k) v = bank (Function.update s k v) t := by
  funext i
  cases i with
  | inl j => by_cases h : j = k <;> simp [bank, h]
  | inr u => simp [bank]

/-- On every initial bank, malformed or otherwise, the guarded validator stops and returns
precisely the signed path sum of its source at the fuel limit. -/
theorem executes (src : StackCode K Q) (neg : Q → Bool) (q : Q) (s : Stacks K) (fuel : ℕ) :
    StopsWithin (code src) (2*fuel+2) (.check q) (bank s fuel) ∧
    TeamStack.paths (code src) (negative neg) (2*fuel+2) (.check q) (bank s fuel) =
      TeamStack.paths src neg fuel q s := by
  induction fuel generalizing q s with
  | zero => simp [StopsWithin, TeamStack.paths, code, bank, TeamTape.haltWeight]
  | succ t ih =>
    rw [show 2*(t+1)+2 = ((2*t+2)+1)+1 by omega]
    generalize he : 2*t+2 = left at ih ⊢
    have hp : (bank s (t+1) (.inr ())).head?.isSome = true := by simp [bank, List.replicate_succ]
    simp only [StopsWithin, code, hp, ↓reduceIte, consume, TeamStack.paths]
    cases h : src q with
    | push k b r => simpa only [StackOp.rename, bank_inl, modify] using ih r (Function.update s k (b :: s k))
    | pop k f => simpa only [StackOp.rename, Function.comp_apply, bank_inl, modify] using ih (f (s k).head?) (Function.update s k (s k).tail)
    | goto r => exact ih r s
    | choose l r => exact ⟨⟨(ih l s).1, (ih r s).1⟩, congrArg₂ (· + ·) (ih l s).2 (ih r s).2⟩
    | halt b => simp [negative]

end TeamGuard

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamPrivateTape

/-!
# Fixed finite-control simulation of a private multitape computation

A bit track has two stacks and a head bit in the control. A transition fetches
all heads simultaneously, then sweeps the fixed set of tracks to update them.
The sweep takes exactly two stack instructions per track and creates no choices.
Only the original binary branch creates two children.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateTape

open VPVNP.RAMTape

/-- A binary track of a two-sided tape. The nearest neighbor is first in each list.
Unoccupied cells beyond either end are blank (zero). -/
structure Track where
  /-- Cells to the left in nearest-first order. -/
  left : List Bool
  /-- The scanned bit. -/
  head : Bool
  /-- Cells to the right in nearest-first order. -/
  right : List Bool

/-- Write the scanned cell and either stay, move left (`some false`) or move right
(`some true`). -/
def Track.move (t : Track) (write : Bool) : Option Bool → Track
  | none => { t with head := write }
  | some false => ⟨t.left.tail, t.left.head?.getD false, write :: t.right⟩
  | some true => ⟨write :: t.left, t.right.head?.getD false, t.right.tail⟩

/-- Finite table entry, with the head symbols already decoded by the current control. -/
structure Command (Q : Type*) (d : ℕ) where
  /-- Continuing native control state. -/
  next : Q
  /-- Bit written at each scanned position. -/
  write : Fin d → Bool
  /-- Direction of each track, shared by all tracks of a single tape. -/
  direction : Fin d → Option Bool
  deriving Fintype

/-- Signed accepting/rejecting halts, deterministic transitions and binary choices. -/
inductive Choice (Q : Type*) (d : ℕ)
  | halt (accept negative : Bool)
  | one (cmd : Command Q d)
  | two (low high : Command Q d)

/-- A fixed private machine with `d` binary tracks. -/
abbrev Table (Q : Type*) (d : ℕ) := Q → (Fin d → Bool) → Choice Q d

variable {Q : Type*} {d : ℕ}

/-- The complete simultaneous write and motion of one native transition. -/
def Command.apply (cmd : Command Q d) (t : Fin d → Track) : Fin d → Track :=
  fun j => (t j).move (cmd.write j) (cmd.direction j)

/-- Left and right bit-stack indices. -/
abbrev Port (d : ℕ) := Fin d × Bool

/-- The unbounded private tape memory represented by bit stacks. -/
def bank (t : Fin d → Track) : Stacks (Port d)
  | (i, false) => (t i).left
  | (i, true) => (t i).right

/-- The finitely many scanned bits kept in the simulation's control. -/
def heads (t : Fin d → Track) : Fin d → Bool := fun i => (t i).head

/-- Finite simulation phases. A sweep cursor equal to `d` finishes the transition. -/
inductive State (Q : Type*) (d : ℕ) where
  | ready (q : Q) (bits : Fin d → Bool)
  | sweep (cmd : Command Q d) (cursor : Fin (d + 1)) (bits : Fin d → Bool)
  | popSide (cmd : Command Q d) (cursor : Fin d) (side : Bool) (bits : Fin d → Bool)
  | stay (cmd : Command Q d) (cursor : Fin d) (bits : Fin d → Bool)
  deriving Fintype

/-- Elementary bit-stack instructions for one fixed private routine. The state table
and named stacks depend on the machine and alphabet, independently of the time bound. -/
def code (P : Table Q d) : StackCode (Port d) (State Q d)
  | .ready q bs =>
    match P q bs with
    | .halt accept _ => .halt accept
    | .one cmd => .goto (.sweep cmd 0 bs)
    | .two low high => .choose (.sweep low 0 bs) (.sweep high 0 bs)
  | .sweep cmd i bs =>
    if hi : i.val < d then
      let j : Fin d := ⟨i, hi⟩
      match cmd.direction j with
      | none => .goto (.stay cmd j bs)
      | some side => .push (j, !side) (cmd.write j) (.popSide cmd j side bs)
    else .goto (.ready cmd.next bs)
  | .stay cmd j bs => .goto (.sweep cmd j.succ (Function.update bs j (cmd.write j)))
  | .popSide cmd j side bs => .pop (j, side) fun b =>
    .sweep cmd j.succ (Function.update bs j (b.getD false))

/-- The sign of a compiled terminal state. -/
def negative (P : Table Q d) : State Q d → Bool
  | .ready q bs => match P q bs with | .halt _ sign => sign | _ => false
  | _ => false

private def updateLane (cmd : Command Q d) (t : Fin d → Track) (i : Fin d) : Fin d → Track :=
  Function.update t i ((cmd.apply t) i)

private theorem heads_update (cmd : Command Q d) (t : Fin d → Track) (i : Fin d) :
    heads (updateLane cmd t i) = Function.update (heads t) i ((cmd.apply t i).head) := by
  funext j
  by_cases h : j = i <;> simp [h, updateLane, heads]

private theorem bank_stay (cmd : Command Q d) (t : Fin d → Track) (i : Fin d)
    (h : cmd.direction i = none) : bank (updateLane cmd t i) = bank t := by
  funext j
  obtain ⟨j, side⟩ := j
  by_cases hj : j = i <;> cases side <;> simp [bank, updateLane, hj, Command.apply, h, Track.move]

private theorem bank_move (cmd : Command Q d) (t : Fin d → Track) (i : Fin d) (side : Bool)
    (h : cmd.direction i = some side) :
    Function.update (Function.update (bank t) (i, !side) (cmd.write i :: bank t (i, !side)))
      (i, side) ((bank t (i, side)).tail) = bank (updateLane cmd t i) := by
  funext j
  obtain ⟨j, k⟩ := j
  by_cases hj : j = i <;> cases side <;> cases k <;>
    simp [Function.update, bank, updateLane, hj, Command.apply, h, Track.move]

private theorem sweep_lane (P : Table Q d) (cmd : Command Q d) (t : Fin d → Track) (i : Fin d) :
    StackRuns (code P) 2 (.sweep cmd i.castSucc (heads t)) (bank t)
      (.sweep cmd i.succ (heads (updateLane cmd t i))) (bank (updateLane cmd t i)) := by
  cases h : cmd.direction i with
  | none =>
    have step : code P (.sweep cmd i.castSucc (heads t)) = .goto (.stay cmd i (heads t)) := by
      simp [code, i.isLt, h]
    rw [bank_stay cmd t i h, heads_update]
    simp only [Command.apply, h, Track.move]
    exact .cons (.goto step) (.cons (.goto rfl) (.nil ..))
  | some side =>
    have step : code P (.sweep cmd i.castSucc (heads t)) =
        .push (i, !side) (cmd.write i) (.popSide cmd i side (heads t)) := by simp [code, i.isLt, h]
    have hdiff : (i, side) ≠ (i, !side) := by cases side <;> simp
    rw [heads_update, ← bank_move cmd t i side h]
    have hhead : (cmd.apply t i).head = (bank t (i, side)).head?.getD false := by
      cases side <;> simp [Command.apply, h, Track.move, bank]
    rw [hhead]
    refine .cons (.push step) (.cons (.pop rfl) ?_)
    rw [Function.update_of_ne hdiff]
    exact .nil ..

private def partialTape (cmd : Command Q d) (t : Fin d → Track) (p : ℕ) : Fin d → Track :=
  fun j => if j.val < p then cmd.apply t j else t j

private theorem partial_succ (cmd : Command Q d) (t : Fin d → Track) (i : Fin d) :
    partialTape cmd t (i.val + 1) = updateLane cmd (partialTape cmd t i.val) i := by
  funext j
  by_cases he : j = i
  · subst j
    simp [updateLane, partialTape, Command.apply]
  · have hn : j.val ≠ i.val := fun e => he (Fin.ext e)
    have hlt : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [partialTape, updateLane, he, hlt]

private theorem sweep_suffix (P : Table Q d) (cmd : Command Q d) (t : Fin d → Track)
    (remaining : ℕ) (i : Fin (d+1)) (h : i.val + remaining = d) :
    StackRuns (code P) (2 * remaining + 1) (.sweep cmd i (heads (partialTape cmd t i.val)))
      (bank (partialTape cmd t i.val)) (.ready cmd.next (heads (cmd.apply t))) (bank (cmd.apply t)) := by
  induction remaining generalizing i with
  | zero =>
    have hi : i.val = d := by omega
    have he : partialTape cmd t i.val = cmd.apply t := by
      funext j; simp [partialTape, hi, j.isLt]
    rw [he]
    exact .cons (.goto (by simp [code, hi])) (.nil ..)
  | succ n ih =>
    let j : Fin d := ⟨i, by omega⟩
    have he : i = j.castSucc := Fin.ext rfl
    have run := (sweep_lane P cmd (partialTape cmd t i.val) j).trans
      (show StackRuns (code P) (2*n+1)
        (.sweep cmd j.succ (heads (updateLane cmd (partialTape cmd t i.val) j)))
        (bank (updateLane cmd (partialTape cmd t i.val) j))
        (.ready cmd.next (heads (cmd.apply t))) (bank (cmd.apply t)) by
          rw [← partial_succ cmd t j]
          exact ih j.succ (by dsimp [j]; omega))
    rw [show 2 * (n+1) + 1 = 2 + (2*n+1) by omega, he]
    exact run

/-- The entire deterministic sweep between native steps. It includes a final jump to
the ready state and has an exact linear-in-tracks cost. -/
theorem sweep_run (P : Table Q d) (cmd : Command Q d) (t : Fin d → Track) :
    StackRuns (code P) (2 * d + 1) (.sweep cmd 0 (heads t)) (bank t)
      (.ready cmd.next (heads (cmd.apply t))) (bank (cmd.apply t)) := by
  have hz : partialTape cmd t 0 = t := by funext j; simp [partialTape]
  simpa only [Fin.val_zero, hz] using sweep_suffix P cmd t d 0 (by simp)

/-- The signed path sum of the native multitape table at a given transition bound. -/
def paths (P : Table Q d) : ℕ → Q → (Fin d → Track) → ℤ
  | 0, _, _ => 0
  | fuel + 1, q, t => match P q (heads t) with
    | .halt accept sign => TeamTape.haltWeight accept sign
    | .one c => paths P fuel c.next (c.apply t)
    | .two low high => paths P fuel low.next (low.apply t) + paths P fuel high.next (high.apply t)

/-- A deterministic sequence of stack moves preserves all remaining signed paths. -/
theorem signedPaths_runs {K R : Type*} [DecidableEq K] {C : StackCode K R} {neg : R → Bool}
    {n : ℕ} {q s q' s'} (h : StackRuns C n q s q' s') (fuel : ℕ) :
    TeamStack.paths C neg (fuel+n) q s = TeamStack.paths C neg fuel q' s' := by
  induction h with
  | nil => rfl
  | cons hs _ ih => cases hs <;> simp_all [TeamStack.paths]

/-- The compiled machine has the same signed multiplicity for every native bound,
even if a binary choice has two equal transition slots. -/
theorem compiled_paths (P : Table Q d) (fuel : ℕ) (q : Q) (t : Fin d → Track) :
    TeamStack.paths (code P) (negative P) (fuel * (2 * d + 2)) (.ready q (heads t)) (bank t) =
      paths P fuel q t := by
  induction fuel generalizing q t with
  | zero => simp [TeamStack.paths, paths]
  | succ f ih =>
    rw [Nat.succ_mul, show f * (2*d+2) + (2*d+2) = (f * (2*d+2) + (2*d+1)) + 1 by omega]
    cases h : P q (heads t) with
    | halt accept sign => simp [TeamStack.paths, code, h, negative, paths]
    | one c =>
      simp only [TeamStack.paths, code, h, paths]
      exact (signedPaths_runs (sweep_run P c t) _).trans (ih _ _)
    | two low high =>
      simp only [TeamStack.paths, code, h, paths]
      exact congrArg₂ Int.add ((signedPaths_runs (sweep_run P low t) _).trans (ih _ _))
        ((signedPaths_runs (sweep_run P high t) _).trans (ih _ _))

end TeamPrivateTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamRAM

/-!
# Adaptive shared-memory instructions and signed paths

A control state in §7.2 contains the program counter and registers. It determines
the next instruction and its address before a probe. A load can choose its next
state from the retrieved word. A private routine reads a consecutive interval,
uses its own branch choices, and returns only its path contribution. This module
relates native execution to local guessed-word runs on these instructions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamRAM

open VPVNP
open VPVNP.BurstRAM (Word Memory)

variable {w : ℕ} {S : Type*}

/-- The integer contribution returned by a subroutine or ordinary sign instruction. -/
inductive Sign where
  | plus | minus | zero
  deriving DecidableEq

/-- Coefficient weight of a single local choice. -/
def Sign.value : Sign → ℤ
  | .plus => 1
  | .minus => -1
  | .zero => 0

/-- A decoded instruction at the current register state. Arithmetic, comparisons and
shifts give a local transition or rejection. An out-of-range burst rejects. Only the
sign is returned from its private run, indexed by the exact binary choices it consumes. -/
inductive Instr (w : ℕ) (S : Type*) where
  | accept | reject
  | localStep (next : S) (sign : Sign)
  | choose (next : Bool → S)
  | load (address : Word w) (next : Word w → S)
  | store (address value : Word w) (next : S)
  | call (address : Word w) (length : ℕ) (run : List (Word w) → List Bool → Option Sign) (next : S)

/-- Persistent external memory operations visible to the distributed validators. -/
def Instr.action : Instr w S → Option (TeamTranscript.Action (Word w))
  | .accept | .reject => none
  | .localStep .. | .choose .. => some (.ordinary none)
  | .load a _ => some (.ordinary (some (a.val, none)))
  | .store a v _ => some (.ordinary (some (a.val, some v)))
  | .call a q _ _ => if a.val + q ≤ 2 ^ w then some (.burst a.val q) else none

/-- Local state and path weight after the claimed probe values and private choices.
Unused choices at deterministic instructions are rejected. A store's previous
word contributes only to its memory record. -/
def Instr.advance : Instr w S → List Bool → List (Word w) → Option (S × Sign)
  | .localStep next sign, [], [] => some (next, sign)
  | .choose next, [b], [] => some (next b, .plus)
  | .load _ next, [], [v] => some (next v, .plus)
  | .store _ _ next, [], [_] => some (next, .plus)
  | .call _ q run next, bits, vs => if vs.length = q then (run vs bits).map (next, ·) else none
  | _, _, _ => none

/-- Old words at the accessed addresses, before executing the instruction. -/
def previous (m : Memory w) : TeamTranscript.Action (Word w) → List (Word w)
  | .ordinary none => []
  | .ordinary (some (a, _)) => [m a]
  | .burst a q => List.ofFn (fun i : Fin q => m (a + i.val))

/-- Only a store changes persistent memory. Consecutive subroutine reads are private input. -/
def afterAction (m : Memory w) : TeamTranscript.Action (Word w) → Memory w
  | .ordinary (some (a, some v)) => Function.update m a v
  | _ => m

/-- A path step retains its branch identity even if another choice yields the same state. -/
structure Event (w : ℕ) where
  /-- External action fetched before the read. -/
  action : TeamTranscript.Action (Word w)
  /-- Claimed previous words, in address order for a burst. -/
  old : List (Word w)
  /-- Exact binary choices consumed by this instruction or its private routine. -/
  choices : List Bool
  /-- Local signed contribution. -/
  sign : Sign

/-- Native execution on the true external memory. The choice tape has one block per
executed instruction, including empty blocks for deterministic transitions. -/
def execute (P : S → Instr w S) : S → Memory w → List (List Bool) → Option (List (Event w))
  | s, _, [] => match P s with | .accept => some [] | _ => none
  | s, m, bits :: rest =>
    match (P s).action with
    | none => none
    | some act =>
      match (P s).advance bits (previous m act) with
      | none => none
      | some (next, sign) => (execute P next (afterAction m act) rest).map fun tail =>
        ⟨act, previous m act, bits, sign⟩ :: tail

/-- Local instruction execution can use guessed words. The fetched action still depends
on the state reached by every preceding branch, read and register update. -/
def Local (P : S → Instr w S) : S → List (Event w) → Prop
  | s, [] => P s = .accept
  | s, e :: es => (P s).action = some e.action ∧
    ∃ next, (P s).advance e.choices e.old = some (next, e.sign) ∧ Local P next es

/-- The previous-word claims agree with chronological shared-memory execution. -/
def Correct (m : Memory w) : List (Event w) → Prop
  | [] => True
  | e :: es => e.old = previous m e.action ∧ Correct (afterAction m e.action) es

/-- Native accepting paths give locally valid transitions, true old words, and exactly
the original choice tape (including the private choices at each call). -/
theorem execute_spec {P : S → Instr w S} {s : S} {m : Memory w} {bits : List (List Bool)}
    {es : List (Event w)} (h : execute P s m bits = some es) :
    Local P s es ∧ Correct m es ∧ es.map Event.choices = bits := by
  induction bits generalizing s m es with
  | nil =>
    cases hp : P s <;> simp [execute, hp] at h
    subst es
    exact ⟨hp, trivial, rfl⟩
  | cons b bs ih =>
    cases ha : (P s).action with
    | none => simp [execute, ha] at h
    | some act =>
      cases hn : (P s).advance b (previous m act) with
      | none => simp [execute, ha, hn] at h
      | some step =>
        obtain ⟨next, sign⟩ := step
        cases ht : execute P next (afterAction m act) bs with
        | none => simp [execute, ha, hn, ht] at h
        | some tail =>
          simp [execute, ha, hn, ht] at h
          subst es
          obtain ⟨hl, hc, hb⟩ := ih ht
          exact ⟨⟨ha, next, hn, hl⟩, ⟨rfl, hc⟩, congrArg (b :: ·) hb⟩

/-- Once the local words have been checked, instruction replay recovers the native
accepting path with its private choice identities. -/
theorem execute_iff {P : S → Instr w S} {s : S} {m : Memory w} {bits : List (List Bool)}
    {es : List (Event w)} : execute P s m bits = some es ↔
      Local P s es ∧ Correct m es ∧ es.map Event.choices = bits := by
  refine ⟨execute_spec, ?_⟩
  rintro ⟨hl, hc, rfl⟩
  induction es generalizing s m with
  | nil => simp [execute, (show P s = .accept from hl)]
  | cons e es ih =>
    obtain ⟨ha, next, hn, hl'⟩ := hl
    obtain ⟨he, hc'⟩ := hc
    rcases e with ⟨act, vs, bits, sign⟩
    change vs = previous m act at he
    subst vs
    simp [execute, ha, hn, ih hl' hc']

/-- Read the claimed old words out of each instruction's portion of a chronological record
array. No previous-word claim can be dropped even when the instruction writes. -/
def Claims : ℕ → List (Event w) → List (TeamRecords.Record (Word w)) → Prop
  | _, [], rs => rs = []
  | t, e :: es, rs =>
    let k := (e.action.accesses t).length
    (rs.take k).map TeamRecords.Record.before = e.old ∧
      Claims (t + (1 + e.action.extra)) es (rs.drop k)

private theorem transcript_action (m : Memory w) (t : ℕ) (act : TeamTranscript.Action (Word w))
    (tail : List (TeamRecords.Access (Word w))) :
    ∃ rs : List (TeamRecords.Record (Word w)), rs.length = (act.accesses t).length ∧
      rs.map TeamRecords.Record.before = previous m act ∧
      TeamRecords.transcript m (act.accesses t ++ tail) =
        rs ++ TeamRecords.transcript (afterAction m act) tail := by
  cases act with
  | ordinary p =>
    cases p with
    | none => exact ⟨[], rfl, rfl, rfl⟩
    | some p =>
      obtain ⟨a, v⟩ := p
      cases v with
      | none =>
        refine ⟨[⟨a, t, m a, m a⟩], rfl, rfl, ?_⟩
        simp [TeamTranscript.Action.accesses, TeamRecords.transcript, TeamRecords.Access.record,
          afterAction, Function.update_eq_self]
      | some v => exact ⟨[⟨a, t, m a, v⟩], rfl, rfl, rfl⟩
  | burst a q =>
    refine ⟨_, ?_, ?_, TeamRecords.transcript_readBurst m a t q tail⟩
    · simp only [List.length_ofFn, TeamTranscript.Action.accesses]
      induction q generalizing a t with
      | zero => rfl
      | succ q ih => simp [TeamRecords.readBurst, ← ih]
    · rw [List.map_ofFn]; rfl

/-- Testing the fetched old-word lists against the canonical records recovers exactly
the adaptive chronological memory condition. -/
theorem claims_transcript_iff (m : Memory w) (t : ℕ) (es : List (Event w)) :
    Claims t es (TeamRecords.transcript m (TeamTranscript.probes Event.action t es)) ↔ Correct m es := by
  induction es generalizing t m with
  | nil => simp [Claims, Correct, TeamTranscript.probes, TeamRecords.transcript]
  | cons e es ih =>
    obtain ⟨rs, hlen, hwords, heq⟩ := transcript_action m t e.action
      (TeamTranscript.probes Event.action (t + (1 + e.action.extra)) es)
    simp only [TeamTranscript.probes, Claims, Correct, heq, ← hlen,
      List.take_left, List.drop_left, hwords, ih, eq_comm]


/-- The only old-word claims passing the local sorted checks are the actual ones,
including at loads which determine future register states and memory addresses. -/
theorem claims_of_history_iff {r h H I : ℕ} {hr : 0 < r} {header : ℕ → Word w}
    {es : List (Event w)} {t : TeamTranscript.History (Event w) (Word w) r h}
    {place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r)))}
    (hv : t.Valid hr H Event.action I header place es)
    (fit : (TeamTranscript.accesses Event.action I header es).length ≤ 2 ^ (h + Nat.clog 2 r)) :
    Claims 1 es (t.records.drop I) ↔ Correct (RAMMemory.initialMemory I header) es := by
  rw [hv.records_eq fit, TeamTranscript.accesses, TeamRecords.transcript_initialization]
  let init := (List.range I).map (fun a => (⟨a, 0, 0, header a⟩ : TeamRecords.Record (Word w)))
  change Claims 1 es ((init ++ _).drop I) ↔ _
  have hlen : init.length = I := by simp [init]
  rw [← hlen, List.drop_left, hlen]
  exact claims_transcript_iff ..

/-- Native execution and local validation have the same signed paths at the team tick bound.
A valid local history determines every guessed word and every sorting and boundary message.
Conversely each native path extends uniquely, retaining its exact ordinary and private
choice tapes and the product of its signed contributions. -/
theorem eventually_execute_iff {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3 / 2)
    (P : S → Instr w S) (start : S) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ r : ℕ, ∀ hr : 0 < r, ∀ I : ℕ, I ≤ r * (3 * TeamScales.block ξ n) →
      ∀ (header : ℕ → Word w) (es : List (Event w)) (bits : List (List Bool)),
      (∀ e ∈ es, e.action.extra ≤ TeamScales.width n (1 / 2)) →
      RAMBuckets.cost (fun e => e.action.extra) es ≤ TeamScales.ticks ξ r n →
      let h := Nat.clog 2 (4 * TeamScales.block ξ n)
      ∀ place : Equiv.Perm (Fin (2 ^ (h + Nat.clog 2 r))),
        execute P start (RAMMemory.initialMemory I header) bits = some es ↔
          ∃! t : TeamTranscript.History (Event w) (Word w) r h,
            t.Valid hr (TeamScales.block ξ n) Event.action I header place es ∧
            Local P start es ∧ Claims 1 es (t.records.drop I) ∧ es.map Event.choices = bits ∧
            t.weight (Sign.value ∘ Event.sign) = (es.map (Sign.value ∘ Event.sign)).prod := by
  filter_upwards [TeamScales.eventually_ticks_fit hξ hξ'] with n hcap
  intro r hr I hi header es bits bounded ht h place
  have hc := ht.trans (hcap r hr).le
  have fit := TeamTranscript.accesses_length_le Event.action header es hi
    (hc.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..)))
  obtain ⟨t, hv, hu⟩ := TeamTranscript.existsUnique_history hr h _ _ Event.action I header place es
    bounded hc fit
  constructor
  · intro he
    obtain ⟨hl, hm, hb⟩ := execute_spec he
    exact ⟨t, ⟨hv, hl, (claims_of_history_iff hv fit).mpr hm, hb, hv.weight_eq _⟩,
      fun t' ht' => hu t' ht'.1⟩
  · rintro ⟨t', ⟨hv', hl, hc', hb, _⟩, _⟩
    exact execute_iff.mpr ⟨hl, (claims_of_history_iff hv' fit).mp hc', hb⟩

end TeamRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamLocalClockPC

/-!
# Restoring the program counter from a checked successor frame

A live receiver reverses the little-endian PC onto a scratch stack. As it
restores the bits, a finite table accumulates their value in most-significant
order. An out-of-range prefix stays out of range. An accepted halt requires
only the status bit and returns directly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClockPC

open VPVNP RAMTape BurstRAM TeamTapeHandoff

variable {w p k : ℕ}

/-- The machine reads the status, PC and an empty scratch stack. -/
inductive Port where
  | tag | pc | tmp
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- A fixed instruction label, a propagated halt or a rejecting bad PC. -/
inductive Outcome (p : ℕ) where
  | live (pc : Fin p) | accepted | reject
  deriving DecidableEq, Fintype

/-- The PC accumulator is a fixed program label or the out-of-range marker. -/
inductive State (p : ℕ) where
  | status | restoreTag (b : Bool) | reverse | save (b : Bool)
  | read (acc : Option (Fin p)) | put (acc : Option (Fin p)) (b : Bool)
  | done (result : Outcome p)
  deriving DecidableEq, Fintype

private def clip (p n : ℕ) : Option (Fin p) :=
  if h : n < p then some ⟨n, h⟩ else none

private def extend (b : Bool) : Option (Fin p) → Option (Fin p)
  | some i => clip p (2 * i.val + b.toNat)
  | none => none

private theorem extend_clip (p n : ℕ) (b : Bool) :
    extend b (clip p n) = clip p (2 * n + b.toNat) := by
  by_cases h : n < p
  · simp [clip, h, extend]
  · have h' : ¬ 2 * n + b.toNat < p := by omega
    simp [clip, h, h', extend]

private def outcome : Option (Fin p) → Outcome p
  | none => .reject
  | some i => .live i

/-- Exact program-label dispatch on the unsigned value of a word. -/
def lookup (p n : ℕ) : Outcome p := outcome (clip p n)

theorem lookup_reject_iff (p n : ℕ) : lookup p n = .reject ↔ p ≤ n := by
  by_cases h : n < p
  · simp [lookup, clip, outcome, h, Nat.not_le.mpr h]
  · simp [lookup, clip, outcome, h, Nat.not_lt.mp h]

/-- This finite table depends on the instruction count and works for every width. -/
def code (p : ℕ) : StackCode Port (State p)
  | .status => .pop .tag (fun b => b.elim (.done .reject) .restoreTag)
  | .restoreTag b => .push .tag b (if b then .done .accepted else .reverse)
  | .reverse => .pop .pc (fun b => b.elim (.read (clip p 0)) .save)
  | .save b => .push .tmp b .reverse
  | .read a => .pop .tmp (fun b => b.elim (.done (outcome a)) (fun bit => .put (extend bit a) bit))
  | .put a b => .push .pc b (.read a)
  | .done .reject => .halt false
  | .done _ => .halt true

private def pcBank (tag pc tmp : List Bool) : Stacks Port
  | .tag => tag
  | .pc => pc
  | .tmp => tmp

private theorem update_stacks (tag pc tmp bits : List Bool) (port : Port) :
    Function.update (pcBank tag pc tmp) port bits = match port with
      | .tag => pcBank bits pc tmp
      | .pc => pcBank tag bits tmp
      | .tmp => pcBank tag pc bits := by
  funext j
  cases port <;> cases j <;> rfl

local macro "pc_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [pcBank, List.head?_nil, List.head?_cons, List.tail_cons, List.tail_nil,
    update_stacks, Option.elim_none, Option.elim_some])

private theorem reverse_run (p : ℕ) (tag pc tmp : List Bool) :
    StackRuns (code p) (2 * pc.length + 1) .reverse (pcBank tag pc tmp)
      (.read (clip p 0)) (pcBank tag [] (pc.reverse ++ tmp)) := by
  induction pc generalizing tmp with
  | nil =>
    simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.mul_zero, Nat.zero_add]
    pc_step
    exact .nil ..
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc]
    pc_step
    pc_step
    exact ih (b :: tmp)

private def digit (n : ℕ) (b : Bool) := 2 * n + b.toNat

private theorem fold_digits (xs : List Bool) :
    xs.reverse.foldl digit 0 = TapeWord.value xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp [List.reverse_cons, List.foldl_append, ih, digit, TapeWord.value, Nat.add_comm]

private theorem restore_run (p : ℕ) (tag pc tmp : List Bool) (acc : ℕ) :
    StackRuns (code p) (2 * tmp.length + 1) (.read (clip p acc)) (pcBank tag pc tmp)
      (.done (lookup p (tmp.foldl digit acc))) (pcBank tag (tmp.reverse ++ pc) []) := by
  induction tmp generalizing pc acc with
  | nil =>
    simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.mul_zero, Nat.zero_add]
    pc_step
    exact .nil ..
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.foldl_cons]
    pc_step
    pc_step
    rw [extend_clip]
    exact ih (b :: pc) (digit acc b)

private theorem status_run (p : ℕ) (b : Bool) (tag pc tmp : List Bool) :
    StackRuns (code p) 2 .status (pcBank (b :: tag) pc tmp)
      (if b then .done .accepted else .reverse) (pcBank (b :: tag) pc tmp) := by
  pc_step
  pc_step
  exact .nil ..

private theorem stack_eta (s : Stacks Port) : pcBank (s .tag) (s .pc) (s .tmp) = s := by
  funext i
  cases i <;> rfl

/-- On a live tag, decode any PC bit list and restore all three stacks exactly.
The same running time covers out-of-range PC values and an empty program. -/
theorem live_run (p : ℕ) (s : Stacks Port) (tail : List Bool)
    (tag : s .tag = false :: tail) (scratch : s .tmp = []) :
    StackRuns (code p) (4 * (s .pc).length + 4) .status s
      (.done (lookup p (TapeWord.value (s .pc)))) s := by
  have start := status_run p false tail (s .pc) []
  have scan := reverse_run p (false :: tail) (s .pc) []
  have restore := restore_run p (false :: tail) [] (s .pc).reverse 0
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil, fold_digits] at restore
  rw [List.append_nil] at scan
  have he : pcBank (false :: tail) (s .pc) [] = s := by rw [← tag, ← scratch, stack_eta]
  rw [he] at start scan restore
  rw [show 4 * (s .pc).length + 4 =
    (2 + (2 * (s .pc).length + 1)) + (2 * (s .pc).length + 1) by omega]
  exact (start.trans scan).trans restore

/-- Halt propagation preserves the decoded frame without looking up an instruction. -/
theorem halted_run (p : ℕ) (s : Stacks Port) (tail : List Bool) (tag : s .tag = true :: tail) :
    StackRuns (code p) 2 .status s (.done .accepted) s := by
  simpa only [← tag, stack_eta, ite_true] using status_run p true tail (s .pc) (s .tmp)

/-- The names of the three physical stacks in the receiver's decoded bank. -/
def framePorts : Port → Codec.Port k
  | .tag => .tag
  | .pc => .field 0
  | .tmp => .tmp

theorem framePorts_injective : Function.Injective (@framePorts k) := by
  intro x y h
  cases x <;> cases y <;> first | rfl | cases h

/-- The actual live PC occupies field zero of the decoded bank. -/
theorem frame_pc (pc ticks : Word w) (regs : Fin k → Word w) (suffix : List Bool) :
    Codec.bank (.live pc regs ticks) suffix (framePorts .pc) = wordBits pc := rfl

/-- On an incoming live frame, the exact program label is recovered if it fits the program.
The caller can redirect the terminal labels, and its full bank is preserved. -/
theorem frame_live_run {Q : Type} (p : ℕ) (pc ticks : Word w) (regs : Fin k → Word w)
    (suffix : List Bool) (labels : State p → Q) (target : StackCode (Codec.Port k) Q)
    (rows : ∀ q, ((code p) q).returns = false →
      target (labels q) = ((code p) q).rename framePorts labels) :
    let s := Codec.bank (.live pc regs ticks) suffix
    StackRuns target (4 * w + 4) (labels .status) s (labels (.done (lookup p pc.val))) s := by
  let s := Codec.bank (.live pc regs ticks) suffix
  have base := live_run p (s ∘ framePorts) [] rfl rfl
  have h := base.lift framePorts framePorts_injective labels s rows
  have he := installStacks_eq framePorts_injective s (s ∘ framePorts) (fun _ => rfl)
  simpa only [he, Function.comp_apply, s, frame_pc, length_wordBits,
    TapeWord.value_wordBits] using h

/-- A PC packed from any actual label is recovered exactly when the program fits the width. -/
theorem lookup_packed (pc : Fin p) (fits : p ≤ 2 ^ w) :
    lookup p (PublicExprMachine.packed w pc.val).val = .live pc := by
  rw [PublicExprMachine.packed_val (pc.isLt.trans_le fits)]
  simp [lookup, outcome, clip, pc.isLt]

/-- The accepted frame takes the short halt branch on any caller continuation. -/
theorem frame_halted_run {Q : Type} (p : ℕ) (ticks : Word w) (suffix : List Bool)
    (labels : State p → Q) (target : StackCode (Codec.Port k) Q)
    (rows : ∀ q, ((code p) q).returns = false →
      target (labels q) = ((code p) q).rename framePorts labels) :
    let s := Codec.bank (.accepted ticks) suffix
    StackRuns target 2 (labels .status) s (labels (.done .accepted)) s := by
  let s : Stacks (Codec.Port k) := Codec.bank (.accepted ticks) suffix
  have h := (halted_run p (s ∘ framePorts) [] rfl).lift
    framePorts framePorts_injective labels s rows
  simpa only [installStacks_eq framePorts_injective s (s ∘ framePorts) (fun _ => rfl)] using h

end TeamLocalClockPC

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamTapeHandoffStartup

/-!
# Starting a time block from the predecessor's elapsed-tick word

The cumulative clock is checked against the team's public limit before the
global countdown is initialized. The local countdown is the new processor's
full block. A halted predecessor is propagated without executing an instruction,
and the last processor requires the canonical accepting status.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP RAMTape BurstRAM TapeWord RAMTape.PublicExprMachine

/-- Terminal status bit test on the final processor. It reads the first physical
bit of the canonical outgoing register frame. -/
inductive EndState where
  | read | done (accept : Bool)
  deriving Fintype

/-- Inspect the final status tag, rejecting a missing bit or a live register state. -/
def endCode : StackCode Unit EndState
  | .read => .pop () fun b => .done (b.getD false)
  | .done accept => .halt accept

/-- Last-processor acceptance reads the halt bit and leaves the payload unmodified. -/
theorem end_run {w k : ℕ} (f : Frame w k) (suffix : List Bool) :
    StackRuns endCode 1 .read (fun _ => f.bits ++ suffix) (.done f.halted)
      (fun _ => f.words.flatMap wordBits ++ suffix) := by
  refine .cons (.pop (k := ()) (f := fun b => .done (b.getD false)) rfl) ?_
  have he : Function.update (fun _ : Unit => f.bits ++ suffix) () (f.bits ++ suffix).tail =
      fun _ => f.words.flatMap wordBits ++ suffix := by funext u; cases u; rfl
  rw [he]
  exact .nil ..

/-- Startup register bank. The limit in slot one will be replaced by the available
global countdown; slots zero and two already hold the new full block and incoming time. -/
def startupRegisters {w : ℕ} (H limit elapsed q : Word w) : Fin 6 → Word w :=
  chargeRegisters H limit elapsed q

private def startupPorts : ScanPort → ISA.Port 6 0
  | .left => .reg 2
  | .right => .reg 1
  | .tmp => .work 0
  | .out => .work 1

private theorem startupPorts_injective : Function.Injective startupPorts := by
  intro i j h
  cases i <;> cases j <;> first | rfl | contradiction

private abbrev subtractElapsed : FiniteRoutine (ISA.Port 6 0) := Arithmetic.sub.code 1 1 2

/-- Read the clock comparison and prepare the global countdown only on a valid incoming time. -/
inductive StartupState where
  | scan (q : SuccessorCap.State)
  | subtract (q : subtractElapsed.State)
  | done (ok : Bool)
  deriving Fintype

private def startupDispatch : SuccessorCap.State → StartupState
  | .done valid => if valid then .subtract subtractElapsed.body.entry else .done false
  | q => .scan q

/-- Finite startup controller shared by all word widths and all processor numbers. -/
def startupCode : StackCode (ISA.Port 6 0) StartupState
  | .scan q => (SuccessorCap.code q).rename startupPorts startupDispatch
  | .subtract q => (subtractElapsed.body.code q).rename id
      (fun next => next.elim (.done true) StartupState.subtract)
  | .done ok => .halt ok

/-- An over-budget predecessor is rejected with all its register words intact. Otherwise
the genuine word subtractor replaces the cap with `limit-elapsed`, preserving the incoming
clock and the new full local block. -/
theorem startup_run {w : ℕ} (H limit elapsed q persist : Word w) (log : PrivateRAM.WriteLog w) :
    ∃ T ≤ 8*w+2 + 150*(w+1)^2, StackRuns startupCode T (.scan (.left true))
      (ISA.bank Fin.elim0 persist (startupRegisters H limit elapsed q) log)
      (.done (decide (elapsed ≤ limit)))
      (ISA.bank Fin.elim0 persist (if elapsed ≤ limit
        then chargeRegisters H (packed w (limit.val-elapsed.val)) elapsed q
        else startupRegisters H limit elapsed q) log) := by
  let reg := startupRegisters H limit elapsed q
  let s := ISA.bank Fin.elim0 persist reg log
  have scan := SuccessorCap.run_lift startupPorts startupPorts_injective startupDispatch
    (target := startupCode) (by intro u hu; cases u <;> first | rfl | simp [SuccessorCap.code] at hu)
    s (by change (wordBits elapsed).length = (wordBits limit).length; simp) rfl rfl
  change StackRuns startupCode (8 * (wordBits elapsed).length + 2) (.scan (.left true)) s
    (startupDispatch (.done (decide (value (wordBits elapsed) ≤ value (wordBits limit))))) s at scan
  simp only [length_wordBits, value_wordBits] at scan
  by_cases hv : elapsed ≤ limit
  · obtain ⟨t, ht, r⟩ := Arithmetic.runs Arithmetic.sub (1 : Fin 6) 1 2 Fin.elim0 persist reg log
    let label (u : Option subtractElapsed.State) : StartupState := u.elim (.done true) StartupState.subtract
    have hc := r.lift id Function.injective_id label s (target := startupCode) (by
      intro u hu; cases u with | none => contradiction | some _ => rfl)
    have hid (b : Stacks (ISA.Port 6 0)) : installStacks id s b = b :=
      funext fun p => installStacks_at Function.injective_id s b p
    rw [hid, hid] at hc
    have he : Function.update reg 1 (packed w (Arithmetic.sub.eval (reg 1).val (reg 2).val)) =
        chargeRegisters H (packed w (limit.val-elapsed.val)) elapsed q := by
      funext i; fin_cases i <;> rfl
    have hv' : elapsed.val ≤ limit.val := hv
    simp only [hv', decide_true, startupDispatch, ↓reduceIte] at scan
    exact ⟨8*w+2+t, Nat.add_le_add_left ht _, by
      simpa only [he, hv, decide_true, ↓reduceIte, label, Option.elim_none, Option.elim_some,
        s, reg] using scan.trans hc⟩
  · have hv' : ¬elapsed.val ≤ limit.val := hv
    exact ⟨8*w+2, Nat.le_add_right .., by simpa [startupDispatch, hv, hv', s, reg] using scan⟩

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI

end
