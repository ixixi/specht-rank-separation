module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0087
public import OAI.Computability.BorderVNP.PlaneProof.S0080
public import OAI.Computability.BorderVNP.PlaneProof.S0086
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0088
public import OAI.Computability.BorderVNP.PlaneProof.S0065
public import OAI.Computability.BorderVNP.PlaneProof.S0066
public import OAI.Computability.BorderVNP.PlaneProof.S0056
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Analysis.Normed.Module.Connected
public import OAI.Computability.BorderVNP.PlaneProof.S0017
public import OAI.Computability.BorderVNP.PlaneProof.S0081
public import OAI.Computability.BorderVNP.PlaneProof.S0067
public import OAI.Computability.BorderVNP.PlaneProof.S0039

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteTeamSelectionReplay

/-! # Choice-tape accounting for the finite-field return selector

A numbered return class introduces one canonical prefix. The remainder of the
tape is exactly the branch tape of that class's native verifier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldSelect

open VPVNP.RAMTape
variable {K Q : Type} [DecidableEq K] {F : Type*} [Field F] {k : ℕ}

/-- Once a return class is entered, the branch tape and terminal weight are exactly
those of its private verifier, at the same clock. -/
theorem leaves_body (p : Fin k → StackCode K Q) (w : Fin k → Q → F) (start : Q)
    (t : ℕ) (i : Fin k) (q : Q) (s : Stacks K) :
    FieldReplay.leaves (code p start) (output w) t (.body i q) s =
      FieldReplay.leaves (p i) (w i) t q s := by
  induction t generalizing q s with
  | zero => rfl
  | succ t ih =>
    cases op : p i q <;> simp only [FieldReplay.leaves, code, output, op, StackOp.rename,
      Function.id_def, Function.comp_apply, ih]

/-- Skipping classes uses one true bit per skip and the selecting false bit. -/
def choiceTape (skip : ℕ) (rest : List Bool) : List Bool :=
  List.replicate skip true ++ false :: rest

private theorem tape_succ (d : ℕ) (tail : List Bool) :
    choiceTape (d+1) tail = true :: choiceTape d tail := by
  simp [choiceTape,List.replicate_succ]

/-- The exact physical choice strings, including the clock paid for the selector.
An empty field class and the unused final rejection contribute no successful string. -/
theorem mem_selection_iff (p : Fin k → StackCode K Q) (w : Fin k → Q → F) (start : Q)
    (s : Stacks K) (v : F) (j : ℕ) (hj : j ≤ k) (ticks : ℕ) (bs : List Bool) :
    (bs,v) ∈ FieldReplay.leaves (code p start) (output w) ticks (.select ⟨j,by omega⟩) s ↔
      ∃ (i : Fin k) (skip : ℕ), i.val + skip + 1 = j ∧ ∃ rest,
        bs = choiceTape skip rest ∧ (rest,v) ∈ FieldReplay.leaves (p i) (w i) (ticks-(skip+1)) start s := by
  induction j generalizing ticks bs with
  | zero =>
    cases ticks <;> simp [FieldReplay.leaves,code]
  | succ j ih =>
    cases ticks with
    | zero => simp [FieldReplay.leaves]
    | succ ticks =>
      let i : Fin k := ⟨j,by omega⟩
      have op : code p start (.select i.succ) = .choose (.body i start) (.select i.castSucc) := by
        simp [code,i,Fin.succ,Fin.castSucc]
      change (bs,v) ∈ FieldReplay.leaves (code p start) (output w) (ticks+1) (.select i.succ) s ↔ _
      rw [FieldReplay.mem_choose_iff _ _ _ _ _ _ _ op,leaves_body]
      constructor
      · rintro (⟨rest,rfl,hm⟩ | ⟨tail,rfl,hm⟩)
        · exact ⟨i,0,by simp [i],rest,rfl,by simpa using hm⟩
        · obtain ⟨a,d,hd,rest,rfl,hchild⟩ := (ih (by omega : j ≤ k) ticks tail).mp hm
          exact ⟨a,d+1,by omega,rest,(tape_succ ..).symm,by simpa using hchild⟩
      · rintro ⟨a,d,ha,rest,rfl,hm⟩
        cases d with
        | zero =>
          have eq : a = i := Fin.ext (by dsimp [i]; omega)
          subst a
          exact Or.inl ⟨rest,rfl,by simpa using hm⟩
        | succ d =>
          apply Or.inr
          refine ⟨choiceTape d rest,tape_succ ..,(ih (by omega : j ≤ k) ticks _).mpr ?_⟩
          exact ⟨a,d,by omega,rest,rfl,by simpa using hm⟩

/-- The branch tape determines both the selected class's unary prefix and the
consumed native verifier suffix, regardless of any bits following the delimiter. -/
theorem choiceTape_injective {j k : ℕ} {xs ys : List Bool}
    (h : choiceTape j xs = choiceTape k ys) : j = k ∧ xs = ys := by
  induction j generalizing k with
  | zero => cases k with
            | zero => simpa [choiceTape] using h
            | succ k => simp [choiceTape,List.replicate_succ] at h
  | succ j ih =>
    cases k with
    | zero => simp [choiceTape,List.replicate_succ] at h
    | succ k =>
      rw [tape_succ,tape_succ,List.cons.injEq] at h
      obtain ⟨rfl,rfl⟩ := ih h.2
      exact ⟨rfl,rfl⟩

end FieldSelect

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamBurstCallbackReplay

/-! # Chronological path replay through the complete burst callback

The caller selects a fixed pair of live register indices. Along the unique spelling of
a given vector of previous words, the callback takes the range check, emits the prescribed
two sorting records per word, and arrives at the private continuation. The arbitrary
following choice stream is preserved, including when the burst has length zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstCallback

open VPVNP BurstRAM RAMTape RAMSerialization TeamPrivateFragment
open TeamBurstCallbackSetup (Port Ready)

variable {r w H : ℕ} {hw : 2 ≤ w+1} {addr len : Fin r} {a q tick cap : Word w}
variable {rs : List (WordRecord (w+1))} {s : Stacks (Port r)}
variable {K R : Type} [DecidableEq K]

/-- A valid burst replays its chronological vector of guesses, preserves every architectural
register, appends its timed sorter records and fills the private input in low-bit-first order. -/
theorem replay_callback (target : StackCode K R) (ports : Port r → K) (hp : Function.Injective ports)
    (label : State addr len → R) (resume : R)
    (hr : ∀ z, target (label z) = rows addr len ports label resume z) (base : Stacks K)
    (ready : Ready hw H addr len a q tick cap rs s)
    (legal : q.val ≤ cap.val ∧ a.val+q.val ≤ 2^w) (free : rs.length+2*q.val ≤ 4*H)
    (vs : List (Word w)) (length : vs.length = q.val) (suffix : List Bool) :
    ∃ t out, t ≤ entryCost w q.val + TeamBurstProbe.loopTime w q.val 0 ∧
      StackRuns (replay target) t (label (start addr len), TeamBurstProbe.choices vs++suffix)
        (installStacks ports base s) (resume,suffix) (installStacks ports base out) ∧
      TeamBurstProbeStep.Ready hw H (TeamBurstProbe.advance q.val a) (TeamBurstProbe.advance q.val tick)
        (rs++TeamBurstProbe.records a tick vs) [] (out ∘ Port.step) ∧
      out (.step .privateInput) = TeamBurstProbe.bytes vs ∧ out (.step .marks) = [] ∧
      out (.step .width) = List.replicate w true ∧ out (.step .saved) = [] ∧
      (∀ i, out (.reg i) = s (.reg i)) ∧ out .stamp = s .stamp ∧ out .maxBurst = s .maxBurst ∧
      (∀ j, out (.guard j) = initialized addr len s q.val (.guard j)) ∧ out .high = [] := by
  let staged := initialized addr len s q.val
  let bank := installStacks ports base staged
  have inj : Function.Injective (ports ∘ Port.step) := hp.comp fun _ _ h => Port.step.inj h
  have mount : installStacks (ports ∘ Port.step) bank (staged ∘ Port.step) = bank :=
    installStacks_eq inj _ _ fun _ => installStacks_at hp ..
  obtain ⟨n,hn,prep⟩ := start_valid target ports hp label resume hr base ready legal
  have go := replay_segment prep (TeamBurstProbe.choices vs++suffix)
  have hloop : TeamBurstProbe.LoopReady hw H a tick rs [] vs.length (staged ∘ Port.step) := by
    rw [length]; exact ready_loop ready
  obtain ⟨k,u,hk,loop,stepReady,input,marks,width,saved⟩ := TeamBurstProbe.replay_runs
    target (ports ∘ Port.step) inj (label ∘ State.loop) resume (fun z => hr (.loop z)) bank
    vs a tick rs [] suffix (staged ∘ Port.step) hloop (by simpa [length] using free)
  rw [mount, mount_step ports hp base staged] at loop
  simp only [length, List.length_nil, List.reverse_nil, List.nil_append] at hk stepReady input
  exact ⟨_, withStep staged u, Nat.add_le_add hn hk, go.trans loop, stepReady, input, marks,
    width, saved, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl⟩

end TeamBurstCallback

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteNeutralReplay

/-! # Neutral field weights on protected regions of a stack program

A forward-closed region protects a closing or sorting execution. A region with
forward-closed complement protects an execution that ends in its startup phase.
Both proofs lift the original choice string, stacks and exact elapsed time.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldStack

open VPVNP.RAMTape TeamPrivateFragment
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0088 (lift_step)

variable {K Q : Type} [DecidableEq K] {F : Type*} [Field F] [Fintype F]

/-- Every continuing successor of a primitive instruction has the stated property. -/
def AllNext (P : Q → Prop) : StackOp K Q → Prop
  | .goto q | .push _ _ q => P q
  | .pop _ f => ∀ b, P (f b)
  | .choose q r => P q ∧ P r
  | .halt _ => True

omit [DecidableEq K] in
/-- A routine whose labels all lie in a region has no successor outside it. -/
theorem allNext_rename {L R : Type} (P : Q → Prop) (op : StackOp L R) (ports : L → K) (labels : R → Q)
    (h : ∀ z, P (labels z)) : AllNext P (op.rename ports labels) := by
  cases op <;> simp only [AllNext,StackOp.rename,Function.comp_apply] <;> first | exact h _ | exact ⟨h _,h _⟩ | exact fun _ => h _

private theorem next_of_step {C : StackCode K Q} {q s u out} (h : StackStep C q s u out)
    (P : Q → Prop) (hn : AllNext P (C q)) : P u := by
  cases h with
  | push op | goto op => rwa [op] at hn
  | pop op => rw [op] at hn; exact hn _

private theorem next_of_replay {C : StackCode K Q} {q s u out} (h : StackStep (replay C) q s u out)
    (P : Q → Prop) (hn : AllNext P (C q.1)) : P u.1 := by
  apply next_of_step h (fun z => P z.1)
  rcases q with ⟨q,bs⟩
  cases op : C q with
  | choose l r =>
    rw [op] at hn
    cases bs with
    | nil => simp [replay,op,AllNext]
    | cons b bs => cases b <;> simp [replay,op,AllNext,hn.1,hn.2]
  | halt b => simp [replay,op,AllNext]
  | push _ _ _ | pop _ _ | goto _ => simpa [replay,op,AllNext,StackOp.rename,Function.comp_def] using hn

/-- Lift a replay starting in a neutral forward-closed region without changing
the field element. -/
theorem neutral_forward (C : StackCode K Q) (w : Q → F) (P : Q → Prop) (acc : F)
    (neutral : ∀ q, P q → w q = 1) (closed : ∀ q, P q → AllNext P (C q))
    {q s u out t} (h : StackRuns (replay C) t q s u out) (hq : P q.1) :
    StackRuns (replay (productCode C w)) t ((q.1,Fintype.equivFin F acc),q.2) s ((u.1,Fintype.equivFin F acc),u.2) out := by
  induction h with
  | nil => exact .nil ..
  | cons step _ ih =>
    have hs := lift_step C w step acc
    rw [neutral _ hq,mul_one] at hs
    exact .cons hs (ih (next_of_replay step P (closed _ hq)))

/-- Lift a replay ending in a neutral region whose complement is forward-closed.
This applies to startup even when the program subsequently contains weighted calls. -/
theorem neutral_backward (C : StackCode K Q) (w : Q → F) (P : Q → Prop) (acc : F)
    (neutral : ∀ q, P q → w q = 1) (closed : ∀ q, ¬P q → AllNext (fun z => ¬P z) (C q))
    {q s u out t} (h : StackRuns (replay C) t q s u out) (hu : P u.1) :
    StackRuns (replay (productCode C w)) t ((q.1,Fintype.equivFin F acc),q.2) s ((u.1,Fintype.equivFin F acc),u.2) out := by
  have aux {q' s' u' out' t'} (run : StackRuns (replay C) t' q' s' u' out') (endGood : P u'.1) : P q'.1 := by
    induction run with
    | nil => exact endGood
    | cons step _ ih => exact of_not_not (fun hbad => next_of_replay step _ (closed _ hbad) (ih endGood))
  induction h with
  | nil => exact .nil ..
  | cons step tail ih =>
    have hs := lift_step C w step acc
    rw [neutral _ (aux (.cons step tail) hu),mul_one] at hs
    exact .cons hs (ih hu)

end FieldStack

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteTeamReplayValue

/-! # Exact field sums over physical team replay leaves

Each team assignment supplies a different input word to every copy of the fixed
validator. Its value is the sum over actual binary executions of those copies.
The common exterior assignment is chosen once for the entire contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldTeam

open TeamContraction VPVNP.RAMTape VPVNP.UniversalMachine Filter
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F] {K Q : Type} [DecidableEq K] [Fintype K] [Fintype Q]
variable {R r t d link inner n : ℕ} {Edge : Type}

/-- Accepting executions at one literal site. Their keys are the exact consumed
choices and their values come from the actual terminal labels. -/
def physicalLeaves (G : Wiring R r t d link inner n Edge) (input : K) (C : StackCode K Q)
    (w : Q → F) (start : Q) (u : ℕ) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Edge → Bool) (team : Fin (R+1)) (j : Fin r) : Finset (List Bool × F) :=
  FieldReplay.leaves C w (n^u) start (StackCompiler.labeledInput input (G.input pin ext int team j))

/-- Expanding each processor by its exact accepting executions introduces one
independent choice tape per processor and one interior assignment per team. -/
theorem eventually_replay_value (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (w : Q → F) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (FieldStack.clockedMachine input u C w start) →
      ∀ pin ext team, fieldValue G F pin ext team =
        ∑ int : Edge → Bool,
          ∑ leaves : (j : Fin r) → ↥(physicalLeaves G input C w start u pin ext int team j),
            ∏ j, (leaves j).val.2 := by
  filter_upwards [eventually_site_value input u hu clock C w start] with n hsite
  intro R r t d link inner Edge _ G hG pin ext team
  unfold fieldValue
  apply Finset.sum_congr rfl
  intro int _
  refine Eq.trans ?_ (Fintype.prod_sum (fun j (z : ↥(physicalLeaves G input C w start u pin ext int team j)) =>
    z.val.2))
  apply Finset.prod_congr rfl
  intro j _
  rw [hsite _ _ _ _ _ _ _ G hG, FieldReplay.paths_eq_sum]
  exact (Finset.sum_coe_sort (physicalLeaves ..) Prod.snd).symm

/-- The whole wired network sums once over common exterior bits and, at each team,
sums all interior settings and their genuine accepting replay tuples. -/
theorem eventually_replay_contraction (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (w : Q → F) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (FieldStack.clockedMachine input u C w start) →
      ∀ pin, fieldContraction G F pin =
        ∑ ext : Exterior R r link → Bool, ∏ team : Fin (R+1),
          ∑ int : Edge → Bool,
            ∑ leaves : (j : Fin r) → ↥(physicalLeaves G input C w start u pin ext int team j),
              ∏ j, (leaves j).val.2 := by
  filter_upwards [eventually_replay_value input u hu clock C w start] with n teamValue
  intro R r t d link inner Edge _ G hG pin
  rw [fieldContraction_eq]
  exact Finset.sum_congr rfl fun ext _ => Finset.prod_congr rfl fun team _ =>
    teamValue _ _ _ _ _ _ _ G hG pin ext team

end FieldTeam

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamPrivateTimeoutReplay

/-! # Exact branch choices of the native timeout

The timer uses no choice bits. On bounded data it preserves each separate
signed or zero return and the exact spelling of the private path. On other
data its extra terminal represents a zero at the clock boundary.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateTimeout

open TeamPrivateTape TeamPrivateValue TeamPrivateCall
open scoped Classical

variable {Q Γ : Type} {m g : ℕ}

/-- Replay on symbol tapes, retaining the precise sign (including zero) and
rejecting a noncanonical surplus or shortage of private choice bits. -/
def symbolEval (P : TapeTable Q Γ m) (blank : Γ) :
    ℕ → Q → (Fin m → SymbolTape Γ) → List Bool → Option (Option Bool)
  | 0, _, _, _ => none
  | f+1, q, ts, bits =>
    match P q (fun i => (ts i).head) with
    | .halt a s => if bits = [] then some (if a then some s else none) else none
    | .one c => symbolEval P blank f c.next (c.apply blank ts) bits
    | .two l r => match bits with
      | [] => none
      | b :: tail => let c := if b then r else l
                     symbolEval P blank f c.next (c.apply blank ts) tail

/-- The bit-track interpreter and the symbol interpreter recognize exactly
the same path spellings and signed returns. -/
theorem symbolEval_tracks (a : Alphabet Γ g) (P : TapeTable Q Γ m) (f : ℕ)
    (q : Q) (ts : Fin m → SymbolTape Γ) (bits : List Bool) :
    (evaluate (trackTable a P) f q (tracks a ts) bits).map Prod.fst = symbolEval P a.blank f q ts bits := by
  induction f generalizing q ts bits with
  | zero => rfl
  | succ f ih =>
    have he : (fun i : Fin m => a.read (fun j => heads (tracks a ts) (finProdFinEquiv (i,j)))) =
        fun i => (ts i).head := by
      funext i
      simpa only [heads,tracks,Equiv.symm_apply_apply,SymbolTape.track] using a.read_bits (ts i).head
    rw [evaluate,symbolEval]
    unfold trackTable
    rw [he]
    cases h : P q (fun i => (ts i).head) with
    | halt accept sign => by_cases hb : bits = [] <;> simp [hb]
    | one c =>
      change (evaluate (trackTable a P) f c.next ((c.tracks a).apply (tracks a ts)) bits).map Prod.fst = _
      rw [tracks_apply,ih]
    | two l r =>
      cases bits with
      | nil => rfl
      | cons b tail =>
        cases b with
        | false =>
          change (evaluate (trackTable a P) f l.next ((l.tracks a).apply (tracks a ts)) tail).map Prod.fst =
            symbolEval P a.blank f l.next (l.apply a.blank ts) tail
          rw [tracks_apply,ih]
        | true =>
          change (evaluate (trackTable a P) f r.next ((r.tracks a).apply (tracks a ts)) tail).map Prod.fst =
            symbolEval P a.blank f r.next (r.apply a.blank ts) tail
          rw [tracks_apply,ih]

variable (blank mark : Γ) (P : TapeTable Q Γ m)

/-- No timeout occurs along a bounded original call. All zero returns, signed
returns and exact private bit strings coincide path by path. -/
theorem symbolEval_at_stops (n : ℕ) (q : Q) (left : List Γ) (ts : Fin m → SymbolTape Γ)
    (bits : List Bool) (bounded : TapeStops P blank (n+1) q ts) :
    symbolEval (table blank mark P) blank (n+1) q (timedTapes blank mark left n ts) bits =
      symbolEval P blank (n+1) q ts bits := by
  induction n generalizing q left ts bits with
  | zero =>
    rw [TapeStops] at bounded
    cases h : P q (fun i => (ts i).head) with
    | halt a s => simp [symbolEval,table,timedTapes,h]
    | one c => simp [h,TapeStops] at bounded
    | two l r => simp [h,TapeStops] at bounded
  | succ n ih =>
    have head_eq : (fun i => (timedTapes blank mark left (n+1) ts i.succ).head) =
        fun i => (ts i).head := by funext i; simp [timedTapes]
    have hm : (timedTapes blank mark left (n+1) ts 0).head = mark := by simp [timedTapes,meter]
    rw [TapeStops] at bounded
    rw [symbolEval.eq_2,symbolEval.eq_2]
    simp only [table,head_eq,hm]
    cases h : P q (fun i => (ts i).head) with
    | halt a s => rfl
    | one c =>
      simp only [h] at bounded
      simp only [↓reduceIte,command_apply]
      exact ih c.next _ _ bits bounded
    | two l r =>
      simp only [h] at bounded
      cases bits with
      | nil => rfl
      | cons b bs =>
        cases b <;> simp only [Bool.false_eq_true,↓reduceIte,command_apply]
        · exact ih l.next _ _ bs bounded.1
        · exact ih r.next _ _ bs bounded.2

/-- Even on malformed inputs, the finite timer introduces no new positive
or negative returns. A newly reached timeout returns zero. -/
theorem symbolEval_signed (hmark : blank ≠ mark) (n : ℕ) (q : Q) (left : List Γ)
    (ts : Fin m → SymbolTape Γ) (bits : List Bool) :
    (symbolEval (table blank mark P) blank (n+1) q (timedTapes blank mark left n ts) bits).join =
      (symbolEval P blank (n+1) q ts bits).join := by
  induction n generalizing q left ts bits with
  | zero =>
    cases h : P q (fun i => (ts i).head) <;>
      cases bits <;> simp [symbolEval,table,timedTapes,meter,h,hmark]
  | succ n ih =>
    have heads_eq : (fun i => (timedTapes blank mark left (n+1) ts i.succ).head) =
      fun i => (ts i).head := by funext i; simp [timedTapes]
    have hm : (timedTapes blank mark left (n+1) ts 0).head = mark := by simp [timedTapes,meter]
    rw [symbolEval.eq_2,symbolEval.eq_2]
    simp only [table,heads_eq,hm]
    cases h : P q (fun i => (ts i).head) with
    | halt a s => rfl
    | one c =>
      simp only [↓reduceIte,command_apply]
      exact ih c.next _ _ bits
    | two l r =>
      cases bits with
      | nil => rfl
      | cons b bs =>
        cases b <;> simp only [Bool.false_eq_true,↓reduceIte,command_apply]
        · exact ih l.next _ _ bs
        · exact ih r.next _ _ bs

end TeamPrivateTimeout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochLocalRecords

/-!
# Local descriptor and expanded counts

Each local box, cable end, and external interval occupies a public record.
The expanded count adds the widths read there, private payloads and individual
uses of term tables. Additional prior records and their associated payloads
can be charged to their retained sites. Counting the ends separately is
essential: a long uncharged wire need not have its other end nearby.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {T : Type*}

/-- Charge of a descriptor carrying the given number of extra words or bits.
The public mode ignores all payloads. -/
def recordCost (expanded : Bool) (width : ℕ) := 1 + if expanded then width else 0

/-- A box contains any previous local histories and data attributed to this
site, in addition to its own mandatory public descriptor. -/
def boxCost (expanded : Bool) (prior payload : ℕ) := prior + recordCost expanded payload

/-- Total cost of all the physical records whose incident site passes the
tile test. Separate tests on the two ends support nonlocal uncharged wires. -/
noncomputable def localRecords (N : Network D P bits) (expanded : Bool)
    (prior payload : N.Site → ℕ) (test : N.Site → Prop) : ℕ :=
  testedWidth (fun v => boxCost expanded (prior v) (payload v)) test +
  testedWidth (fun e => recordCost expanded (N.width e)) (fun e => test (N.src e)) +
  testedWidth (fun e => recordCost expanded (N.width e)) (fun e => test (N.dst e)) +
  testedWidth (fun i => recordCost expanded (bits i)) (fun i => test (N.attach i))

private theorem aggregate_testedWidth {E : Type*} [Fintype E] (weight : E → ℕ) (addr : E → T) (near : Finset T) :
      testedWidth weight (fun x => addr x ∈ near) = ∑ o ∈ near, testedWidth weight (fun x => addr x = o) := by
  classical
  unfold testedWidth
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp

/-- Cost on any set of input tiles is the sum of the separate tile costs,
including all retained boxes and both physical cable ends. -/
theorem localRecords_near (N : Network D P bits) (expanded : Bool) (prior payload : N.Site → ℕ)
    (tile : N.Site → T) (near : Finset T) :
    localRecords N expanded prior payload (fun v => tile v ∈ near) =
      ∑ o ∈ near, localRecords N expanded prior payload (fun v => tile v = o) := by
  classical
  simp only [localRecords, sum_add_distrib]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (aggregate_testedWidth _ tile near) (aggregate_testedWidth _ (fun e => tile (N.src e)) near))
    (aggregate_testedWidth _ (fun e => tile (N.dst e)) near))
    (aggregate_testedWidth _ (fun i => tile (N.attach i)) near)

/-- Passing from a parent cable to its `J` ordered bands charges its widths
exactly once, even when the table materializes records for empty bands. -/
theorem bands_localRecords {J : Type} [Fintype J] [Nonempty J] (N : Network D P bits)
    (label : ∀ e : N.Edge, Fin (N.width e) → J) (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : N.Site → Prop) :
    localRecords (N.bands label) expanded prior payload test ≤
      Fintype.card J * localRecords N expanded prior payload test := by
  classical
  let C := Fintype.card J
  have hC : 1 ≤ C := Fintype.card_pos
  have he (get : N.Edge → N.Site) :
      (∑ eb : N.Edge × J, if test (get eb.1) then recordCost expanded ((N.bands label).width eb) else 0) ≤
        C * testedWidth (fun e => recordCost expanded (N.width e)) (fun e => test (get e)) := by
    rw [Fintype.sum_prod_type, testedWidth, mul_sum]
    apply sum_le_sum
    intro e _
    by_cases ht : test (get e)
    · simp only [ht,ite_true]
      cases expanded with
      | false => simp [recordCost,C]
      | true =>
        simp only [recordCost, ite_true, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
          mul_one, N.sum_bands_width label e, mul_add]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hC) C
    · simp [ht]
  let boxes := testedWidth (fun v => boxCost expanded (prior v) (payload v)) test
  let ports := testedWidth (fun i => recordCost expanded (bits i)) (fun i => test (N.attach i))
  have hbox := Nat.le_mul_of_pos_left boxes hC
  have hport := Nat.le_mul_of_pos_left ports hC
  have hs := he N.src
  have hd := he N.dst
  change boxes + _ + _ + ports ≤ C * (boxes + _ + _ + ports)
  simp only [mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hbox hs) hd) hport

/-- All public box and cable-end records introduced by one fixed profile. -/
noncomputable def profileDescriptorBound {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m) :=
  Fintype.card ((e.profile 0 (fun _ => 0)).Site) +
    2 * Fintype.card ((e.profile 0 (fun _ => 0)).Edge)

/-- Local factor uses implicit at the banks. The same profile table is used
once per occurrence in its term subsequence. -/
def bankUses {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ) :
    (e.profile j p).Site → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr ⟨i,_⟩) => p i

/-- Uniform bound on expanded individual bank uses at one seed. -/
theorem sum_bankUses_le {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m)
    (j : ℕ) (q : Fin e.count → ℕ) (hq : ∑ i, q i = j) :
    ∑ v, bankUses e j q v ≤ j * ∑ i, Fintype.card (e.net i).Site := by
  change (∑ v : Unit ⊕ ((Fin D × Bool) ⊕ (Σ i, (e.net i).Site)), bankUses e j q v) ≤ _
  rw [Fintype.sum_sum_type (fun v : Unit ⊕ ((Fin D × Bool) ⊕ (Σ i, (e.net i).Site)) => bankUses e j q v),
    Fintype.sum_sum_type (fun v : (Fin D × Bool) ⊕ (Σ i, (e.net i).Site) =>
    bankUses e j q (.inr v)), Fintype.sum_sigma]
  simp only [bankUses, sum_const_zero, zero_add, sum_const, card_univ, nsmul_eq_mul, mul_sum]
  exact sum_le_sum fun i _ => (Nat.mul_le_mul_left _ ((single_le_sum (f := q) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans_eq hq)).trans_eq (Nat.mul_comm _ _)

end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalInitialSiteWords

/-! # Reading a single fine unary site as a one-bit power word -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PowerSites

open Crossing
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {tags : N.Tables (Entry Param Gadget)}
    (sites : PowerSites Team Param Gadget b N tags)

/-- Before any boxes are merged, each named site selects only its unique
occurrence, exactly when its fine parameter tally is nonzero. -/
noncomputable def toWords : PowerWords Team Param Gadget b N tags where
  site := sites.site
  selected v z x w := decide (sites.site w = v ∧ (counters (tags v z x)).1 ≠ 0)
  located v z x w h := (of_decide_eq_true h).1
  exact v z x := by
    by_cases hz : (counters (tags v z x)).1 = 0
    · simp [hz]
    obtain ⟨w,rfl⟩ : v ∈ Set.range sites.site :=
      by_contra fun hv => hz (sites.other v hv z x)
    have hw := (sites.named w z x).resolve_left hz
    conv_lhs => rw [hw]
    symm
    calc
      _ = slotPower w (decide (sites.site w = sites.site w ∧ (counters (tags (sites.site w) z x)).1 ≠ 0)) := by
        apply Finset.sum_eq_single w
        · intro u _ hu
          have hne : sites.site u ≠ sites.site w := sites.site.injective.ne hu
          simp [hne]
        · simp
      _ = Finsupp.single w.2.1 (2 ^ w.2.2.val) := by simp [hz, slotPower]

end Diagonal.CellEntries.PowerSites

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzMotion

/-!
# The induced motion on quotient surfaces

A norm-one rational quaternion whose denominator clears at depth `a` acts by an
isometry upstairs. Its conjugation sends the input level group into the output
level group with depth loss `2a`. The induced surjection is distance-nonincreasing
and maps every sufficiently small ball isometrically onto the corresponding ball.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane BorderVNP.Cover.Frame
open scoped MatrixGroups

/-- The surface map induced by a motion with denominator cleared by `7^a`. -/
noncomputable def surfaceMotion {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    Surface (d+2*a) → Surface d :=
  Quotient.map (g • ·) (by
    intro x y h
    obtain ⟨u,rfl⟩ := h
    obtain ⟨v,hv⟩ := conjugate_lattice hg d (show gammaSL (d+2*a) u ∈ lattice (d+2*a) from ⟨u,rfl⟩)
    exact ⟨v,by rw [hv,mul_smul,mul_smul,inv_smul_smul]⟩)

/-- Motion of a represented point is the projected isometric translate of its lift. -/
theorem surfaceMotion_project {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) (x : ℍ) :
    surfaceMotion hg d (projectPoint (d+2*a) x) = projectPoint d (g • x) := rfl

/-- Every point on the shallower surface has a preimage. -/
theorem surfaceMotion_surjective {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    Function.Surjective (surfaceMotion hg d) := by
  rintro ⟨x⟩
  exact ⟨projectPoint _ (g⁻¹ • x),by rw [surfaceMotion_project,smul_inv_smul]; rfl⟩

/-- Conjugating a closest representative gives a distance bound on the output surface. -/
theorem surfaceMotion_dist_le {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (x y : Surface (d+2*a)) : dist (surfaceMotion hg d x) (surfaceMotion hg d y) ≤ dist x y := by
  induction x,y using Quotient.inductionOn₂ with
  | _ x y =>
    change orbitDistance d (g • x) (g • y) ≤ orbitDistance (d+2*a) x y
    obtain ⟨u,hu⟩ := orbitDistance_attained (d+2*a) x y
    obtain ⟨v,hv⟩ := conjugate_lattice hg d (show gammaSL (d+2*a) u ∈ lattice (d+2*a) from ⟨u,rfl⟩)
    have h := orbitDistance_le d (g • x) (g • y) v
    rwa [hv,mul_smul,mul_smul,inv_smul_smul,dist_smul,← hu] at h

/-- The image of a closed ball is the closed ball of the same radius. -/
theorem surfaceMotion_closedBall {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (x : Surface (d+2*a)) (r : ℝ) :
    surfaceMotion hg d '' Metric.closedBall x r = Metric.closedBall (surfaceMotion hg d x) r := by
  induction x using Quotient.inductionOn with
  | _ x =>
    change surfaceMotion hg d '' Metric.closedBall (projectPoint _ x) r =
      Metric.closedBall (surfaceMotion hg d (projectPoint _ x)) r
    rw [surfaceMotion_project,← project_closedBall,← project_closedBall, image_image]
    ext y
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨g • w,by change dist (g • w) (g • x) ≤ r; rwa [dist_smul],rfl⟩
    · rintro ⟨w,hw,rfl⟩
      refine ⟨g⁻¹ • w,?_,?_⟩
      · change dist (g⁻¹ • w) x ≤ r
        rw [← dist_smul g,smul_inv_smul]
        exact hw
      · change surfaceMotion hg d (projectPoint _ (g⁻¹ • w)) = projectPoint _ w
        rw [surfaceMotion_project,smul_inv_smul]

/-- At every prescribed radius, the quotient motion is isometric on each ball at
all sufficiently deep output levels. The threshold is independent of its denominator. -/
theorem eventually_surfaceMotion_isometry (r : ℝ) : ∃ l, ∀ d ≥ l,
    ∀ {g : SL} {a : ℕ} (hg : Clears g a) (o : Surface (d+2*a)),
      Isometry (fun x : Metric.closedBall o r => surfaceMotion hg d x.val) := by
  obtain ⟨l,hl⟩ := eventually_isometry_closedBall r
  refine ⟨l,?_⟩
  intro d hd g a hg o
  induction o using Quotient.inductionOn with
  | _ o =>
    refine Isometry.of_dist_eq ?_
    intro x y
    have hin := (hl (d+2*a) (by omega) o).1
    have hout := (hl d hd (g • o)).1
    have lift (v : Metric.closedBall (projectPoint (d+2*a) o) r) :
        ∃ w ∈ Metric.closedBall o r, projectPoint (d+2*a) w = v.val :=
      (project_closedBall _ o r).ge v.2
    obtain ⟨p,hp,he⟩ := lift x
    obtain ⟨q,hq,hf⟩ := lift y
    change dist (surfaceMotion hg d x.val) (surfaceMotion hg d y.val) = dist x.val y.val
    rw [← he,← hf,surfaceMotion_project,surfaceMotion_project]
    have hp' : g • p ∈ Metric.closedBall (g • o) r := by
      change dist (g • p) (g • o) ≤ r; rwa [dist_smul]
    have hq' : g • q ∈ Metric.closedBall (g • o) r := by
      change dist (g • q) (g • o) ≤ r; rwa [dist_smul]
    exact (hout.dist_eq ⟨_,hp'⟩ ⟨_,hq'⟩).trans ((dist_smul g p q).trans (hin.dist_eq ⟨p,hp⟩ ⟨q,hq⟩).symm)

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochDirichlet

/-!
# Linear boundary-strip bound on the arithmetic host

The Dirichlet polygon for the arithmetic congruence subgroup has a compact
frontier on finitely many hyperbolic bisectors. The unit-speed side covers
below yield a single constant for all small rounding radii, computed with
the invariant area measure of the actual upper half-plane.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open UpperHalfPlane Real Set Metric MeasureTheory

/-- The radius-`r` strip around the frontier of a set of lifted positions. -/
def tileStrip (tile : Set UpperHalfPlane) (r : ℝ) : Set UpperHalfPlane :=
  {z | ∃ w ∈ frontier tile, dist z w ≤ r}

/-- The radius-`r` boundary strip of the level-`l` closed Dirichlet tile. -/
def dirichletStrip (l : ℕ) := tileStrip (Cover.dirichlet l)

private theorem arithmetic_strip_area (l : ℕ) (tile : Set UpperHalfPlane)
    (ht : tile ⊆ Cover.dirichlet (l+1))
    (hboundary : ∃ s : Finset (Cover.gamma (l+1)), (∀ u ∈ s, u ≠ 1) ∧
      ∀ z ∈ frontier tile, ∃ u ∈ s, dist z I = dist z (Cover.gammaSL (l+1) u • I)) :
    ∃ C ≥ (0 : ℝ), ∀ r > (0 : ℝ), 2*r ≤ 1 → volume (tileStrip tile r) ≤ ENNReal.ofReal (C*r) := by
  classical
  obtain ⟨s,hn,hcover⟩ := hboundary
  let K := Cover.dirichlet (l+1)
  have hK : IsCompact K := Cover.dirichlet_compact _
  have hline (u : s) :
      ∃ L ≥ (0 : ℝ), ∃ γ : ℝ → UpperHalfPlane, Isometry γ ∧
      ∀ z ∈ K, dist z I = dist z (Cover.gammaSL (l+1) u.val • I) →
        ∃ t ∈ Icc (0 : ℝ) L, γ t = z := by
    have hsite : Cover.gammaSL (l+1) u.val • I ≠ I := fun he =>
      hn u.val u.property (Cover.eq_one_of_fix _ _ he)
    rcases Cover.bisector_line_or_circle hsite with ⟨a,ha⟩ | ⟨a,R,hR,ha⟩
    · obtain ⟨L,hL,γ,hi,h⟩ := vertical_bounded_arc hK a
      exact ⟨L,hL,γ,hi,fun z hz he => h z hz (ha z he)⟩
    · obtain ⟨L,hL,γ,hi,h⟩ := semicircle_bounded_arc hK a R hR
      exact ⟨L,hL,γ,hi,fun z hz he => h z hz (ha z he)⟩
  choose L hL γ hγ hline using hline
  refine ⟨∑ u, 4 * (exp 1 * cosh 1)^2 * Real.pi * (L u+1), ?_, ?_⟩
  · apply Finset.sum_nonneg
    intro u _
    have := hL u
    positivity
  · intro r hr hr1
    apply le_trans (measure_mono ?_) (polygonStrip_area_le γ L (fun u => (hγ u).lipschitzWith) hL hr hr1)
    rintro z ⟨w, hw, hzw⟩
    have hwK : w ∈ K := closure_minimal ht hK.isClosed hw.1
    obtain ⟨u,hu,hwu⟩ := hcover w hw
    obtain ⟨t,ht,he⟩ := hline ⟨u,hu⟩ w hwK hwu
    exact mem_iUnion.mpr ⟨⟨u,hu⟩, t,ht,by simpa only [he] using hzw⟩

/-- Uniform linear area bound for the closed tile. -/
theorem dirichletStrip_area_le (l : ℕ) : ∃ C ≥ (0 : ℝ), ∀ r > (0 : ℝ), 2*r ≤ 1 →
    volume (dirichletStrip (l+1) r) ≤ ENNReal.ofReal (C*r) :=
  arithmetic_strip_area l _ Subset.rfl (Cover.dirichlet_frontier_bisectors l)

/-- Uniform linear area bound on the frontier of the actual tie-resolved Borel tile. -/
theorem planeTileStrip_area_le (l : ℕ) : ∃ C ≥ (0 : ℝ), ∀ r > (0 : ℝ), 2*r ≤ 1 →
    volume (tileStrip (Cover.planeTile l) r) ≤ ENNReal.ofReal (C*r) :=
  arithmetic_strip_area l _ (fun _ hz => hz.1) (Cover.planeTile_frontier_bisectors l)

/-- Any endpoint starting in a tile and leaving its interior is within the
length of the segment of the tile frontier. This works for arbitrary seam conventions. -/
theorem mem_tileStrip_of_leaving {K : Set UpperHalfPlane} {z w : UpperHalfPlane} {r : ℝ}
    (hz : z ∈ K) (hw : w ∉ interior K) (hd : dist z w ≤ r) : z ∈ tileStrip K r := by
  let S := closedBall z r
  have hcon : IsPreconnected S := by
    rw [← UpperHalfPlane.isEmbedding_coe.isInducing.isPreconnected_image,
      UpperHalfPlane.image_coe_closedBall]
    exact isPreconnected_closedBall
  have hzS : z ∈ S := mem_closedBall_self (dist_nonneg.trans hd)
  have hwS : w ∈ S := by simpa only [S, mem_closedBall, dist_comm w z] using hd
  by_contra! h
  have hsub : S ⊆ interior K ∪ interior Kᶜ := by
    rw [← compl_frontier_eq_union_interior]
    intro x hx hxf
    exact h ⟨x,hxf,by simpa only [S, mem_closedBall, dist_comm x z] using hx⟩
  have hdis : Disjoint (interior K) (interior Kᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  rcases hcon.subset_or_subset isOpen_interior isOpen_interior hdis hsub with h | h
  · exact hw (h hwS)
  · exact (interior_subset (h hzS)) hz

/-- The area of starting points on the base polygon for a move of length
at most `r` leaving the tile is bounded by a constant times `r`. -/
theorem dirichlet_rounding_area (l : ℕ) : ∃ C ≥ (0 : ℝ), ∀ r > (0 : ℝ), 2*r ≤ 1 →
    ∀ (endpoint : UpperHalfPlane → UpperHalfPlane),
      (∀ z ∈ Cover.dirichlet (l+1), dist z (endpoint z) ≤ r) →
      volume {z | z ∈ Cover.dirichlet (l+1) ∧ endpoint z ∉ interior (Cover.dirichlet (l+1))} ≤
        ENNReal.ofReal (C*r) := by
  obtain ⟨C,hC,h⟩ := dirichletStrip_area_le l
  refine ⟨C,hC,fun r hr hr1 e he => (measure_mono ?_).trans (h r hr hr1)⟩
  intro z hz
  exact mem_tileStrip_of_leaving hz.1 hz.2 (he z hz.1)

open Filter
open scoped Topology

private theorem null_frontier_of_strip {K : Set UpperHalfPlane} {C : ℝ}
    (h : ∀ r > (0 : ℝ), 2*r ≤ 1 → volume (tileStrip K r) ≤ ENNReal.ofReal (C*r)) :
    volume (frontier K) = 0 := by
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (C*r)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds
      (continuousAt_const.mul continuousAt_id : ContinuousAt (fun r : ℝ => C*r) 0))
  apply le_antisymm _ bot_le
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1/2 by norm_num)] with r hr
  apply le_trans (measure_mono ?_) (h r hr.1 (by linarith only [hr.2]))
  exact fun z hz => ⟨z,hz,by simpa using hr.1.le⟩

/-- The seams of the closed Dirichlet tile are null for hyperbolic area. -/
theorem dirichlet_frontier_null (l : ℕ) : volume (frontier (Cover.dirichlet (l+1))) = 0 := by
  obtain ⟨_,_,h⟩ := dirichletStrip_area_le l
  exact null_frontier_of_strip h

/-- The seams of the actual tie-resolved tile are null for hyperbolic area. -/
theorem planeTile_frontier_null (l : ℕ) : volume (frontier (Cover.planeTile l)) = 0 := by
  obtain ⟨_,_,h⟩ := planeTileStrip_area_le l
  exact null_frontier_of_strip h

private theorem rounding_test_of_strip {K : Set UpperHalfPlane} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ r > (0 : ℝ), 2*r ≤ 1 → volume (tileStrip K r) ≤ ENNReal.ofReal (C*r)) :
    ∃ A ≥ (0 : ℝ), ∀ r > (0 : ℝ), 4*r ≤ 1 →
    ∃ S : Set UpperHalfPlane, IsOpen S ∧ volume (frontier S) = 0 ∧ volume S ≤ ENNReal.ofReal (A*r) ∧
      ∀ z ∈ K, ∀ w, w ∉ interior K → dist z w ≤ r → z ∈ S := by
  refine ⟨2*C, by positivity, ?_⟩
  intro r hr hr1
  obtain ⟨ρ,hρ,hn⟩ := exists_null_frontier_thickening volume (frontier K)
    (show r < 2*r by linarith)
  refine ⟨thickening ρ (frontier K), isOpen_thickening, hn, ?_, ?_⟩
  · have hsub : thickening ρ (frontier K) ⊆ tileStrip K (2*r) := by
      intro z hz
      obtain ⟨w,hw,he⟩ := mem_thickening_iff.mp hz
      exact ⟨w,hw,(he.trans hρ.2).le⟩
    convert (measure_mono hsub).trans (h (2*r) (by positivity) (by linarith)) using 1
    congr 1
    ring
  · intro z hz w hw hd
    obtain ⟨a,ha,hza⟩ := mem_tileStrip_of_leaving hz hw hd
    exact mem_thickening_iff.mpr ⟨a,ha,hza.trans_lt hρ.1⟩

/-- Open null-frontier test bounding every failure of rounding on the actual
Borel tile, with linear area and a constant independent of the segment lengths. -/
theorem exists_planeTile_rounding_test (l : ℕ) : ∃ C ≥ (0 : ℝ), ∀ r > (0 : ℝ), 4*r ≤ 1 →
    ∃ S : Set UpperHalfPlane, IsOpen S ∧ volume (frontier S) = 0 ∧ volume S ≤ ENNReal.ofReal (C*r) ∧
      ∀ z ∈ Cover.planeTile l, ∀ w, w ∉ interior (Cover.planeTile l) → dist z w ≤ r → z ∈ S := by
  obtain ⟨C,hC,h⟩ := planeTileStrip_area_le l
  exact rounding_test_of_strip hC h

end Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchVerifierTrees

/-!
# The Boolean verifier for all guessed preorder trees in Lemma 2.3

For arbitrary assignments to the raw ports, the circuit accepts precisely the
tuple of parses of the queried monomials. The preparation and sorting circuits
use no auxiliary private guesses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchTrees

open VPVNP VPVNP.VerifierNetwork BorderVNP.ParseRecords BorderVNP.ParseBatchChildren

variable {m g n r : ℕ}

/-- Concrete one-tree verifier, including all format, interval, root, child and leaf
checks. -/
noncomputable def treeFrame (m : ℕ) (d : Fin n) (h : Fin g) : Frame (TreePins m g n d) Unit :=
  checkTree d (childFrame m d h)

/-- Acceptance of a guessed tree block has exactly the manuscript's intended
parse and leaf multiplicities. -/
theorem treeFrame_eval (d : Fin n) (h : Fin g) (hm : m = d.val+1) (x : Fin m → Bool)
    (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) :
    (treeFrame m d h).eval (Sum.elim x (fun ij => bs ij.1 ij.2)) () = true ↔ CheckedBits d h x bs :=
  checkTree_eval d h hm _ (childFrame_eval d h) x bs

/-- The complete, unconditional batched tree-verification circuit. The external query
ports and raw record guesses are its only inputs. The gate bound is linear in the
number of query bits times a cubic logarithm. -/
theorem exists_acceptFrame (d : Fin n) (h : Fin g) (hm : m = d.val+1) (hr : 0 < r)
    (hw : max m (max g n)+1 ≤ 2*m*r) :
    ∃ f : Frame (BatchPins m g n r d) Unit,
      f.size ≤ 1000607*(m*r)*(Nat.clog 2 (2*m*r)+3)^3 ∧
      ∀ x bs, f.eval (batchInput d x bs) () = true ↔ ParseBatch.Accepted d h x bs := by
  let J := 2*d.val+1
  let a := workingWidth m g n
  let b := TwoReads.sortBits J
  have hc : (childFrame m d h).size ≤ 10000 * childWork J a b :=
    (childFrame_size m d h).trans (child_layout_le J a b)
  have hcap : (childFrame m d h).size ≤ 1000000*m*(Nat.clog 2 (2*m*r)+3)^3 :=
    hc.trans ((Nat.mul_le_mul_left 10000 (childWork_le d hm hr hw)).trans_eq (by ring))
  exact exists_acceptFrame_of_shape d h hm hr hw _ (childFrame_eval d h) 1000000 3 hcap

end ParseBatchTrees

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueNumberedQuery

/-!
# The signed row on the numbered coefficient table

The geometric branch is constructed for a table on `2n` variables, with
every grammar label numbered. Reindexing the paired signed polynomial and
the requested monomials gives the signed live contraction over precisely
that table. The row degree is bounded before evaluation at any branch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Residue ResiduePins Module Matrix MvPolynomial
open scoped BigOperators Matrix Classical

variable {Pin Wire Proc : Type*} [Fintype Wire] [Fintype Proc]

/-- The full degree monomial obtained by numbering the paired input variables. -/
noncomputable def numberedMonomial {n : ℕ} (e : Fin n × Bool ≃ Fin (2*n))
    (d : DegreeMonomial (Fin n × Bool) n) : DegreeMonomial (Fin (2*n)) n :=
  ⟨d.val.mapDomain e, (Finsupp.degree_mapDomain _ _).trans d.property⟩

/-- Numbering both the queried degree monomial and the signed polynomial preserves
the coefficient value at every physical query. -/
theorem numbered_live_eq_eval {n : ℕ} {K : Type*} [CommRing K] (e : Fin n × Bool ≃ Fin (2*n))
    (layout : Proc → Fin n → InputSlot Pin Wire) (pins : Pin → Bool) :
    (signedContraction layout pins : K) =
      eval (coeffVector n (map (Int.castRingHom K) (rename e (Pstar n))))
        (queryPolynomial K (fun l r => numberedMonomial e (pairedQuery layout pins l r))) := by
  rw [live_eq_eval, eval_queryPolynomial, eval_queryPolynomial, map_rename]
  congr 1
  funext l
  apply Finset.prod_congr rfl
  intro r _
  exact (coeff_rename_mapDomain e e.injective _ _).symm

/-- The polynomial in the numbered parameters used by a substituted row. -/
noncomputable def numberedSubstituted (E : Type*) [Field E] (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (layout : Proc → Fin (k+1) → InputSlot Pin Wire)
    (pins : Pin → Bool) : MvPolynomial (Fin (parameterCount (2*(k+1)) k s)) E :=
  ∑ links, ∏ proc, numberedTable E _ k s (numberedMonomial e (pairedQuery layout pins links proc))

/-- The degree budget of the substituted row comes from one bounded-degree table
coordinate per live processor, independently of the number of shared wire assignments. -/
theorem numberedSubstituted_degree (E : Type*) [Field E] (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (layout : Proc → Fin (k+1) → InputSlot Pin Wire)
    (pins : Pin → Bool) : (numberedSubstituted E k s e layout pins).totalDegree ≤
      Fintype.card Proc * (2*k+1) := by
  apply totalDegree_finsetSum_le
  intro links _
  refine (totalDegree_finsetProd _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun proc _ => numberedTable_degree E _ k s (numberedMonomial e (pairedQuery layout pins links proc)))

variable {β ι E κ : Type*} [Field E] [Field κ] [Fintype β] [Fintype ι]

/-- The exact pin row evaluated on the numbered system whose closure is used in §9. -/
theorem numbered_signed_pinRow (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E]
    [Algebra (ZMod p) κ] (k s : ℕ) (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (φ : E →+* LaurentSeries κ) (v : Fin (parameterCount (2*(k+1)) k s) → LaurentSeries κ)
    (B : Basis β (ZMod p) E) (H L q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option (Fin (parameterCount (2*(k+1)) k s))) E)
    (Ω : Index β (Fin (parameterCount (2*(k+1)) k s)) H → ZMod p)
    (hpin : ∀ A : MvPolynomial (Fin (parameterCount (2*(k+1)) k s)) E, A.totalDegree ≤ L →
      ∀ z : ZMod p, 0 ≤ (eval₂ φ v A).order →
      (eval₂ φ v A).coeff 0 = algebraMap (ZMod p) κ z →
      (∑ μ ∈ A.support, weights B H q hq g (.id E) (Residue.mixedIndex (polynomialIndex μ))
        (A.coeff μ)) *ᵥ Ω = z • Ω)
    (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool)
    (hL : Fintype.card Proc * (2*k+1) ≤ L)
    (hy : ∀ a, 0 ≤ (eval₂Hom φ v (numberedTable E _ k s a)).order)
    (hc : ∀ a, (eval₂Hom φ v (numberedTable E _ k s a)).coeff 0 =
      algebraMap (ZMod p) κ (coeffVector (k+1)
        (map (Int.castRingHom (ZMod p)) (rename e (Pstar (k+1)))) a))
    (i : Index β (Fin (parameterCount (2*(k+1)) k s)) H) :
    ∑ h, pinEntry (entryWeight p B H q hq g) i h (numberedSubstituted E k s e layout pins) * Ω h =
      (signedContraction layout pins : ZMod p) * Ω i := by
  let c := coeffVector (k+1) (map (Int.castRingHom (ZMod p)) (rename e (Pstar (k+1))))
  let Q := queryPolynomial (ZMod p) (fun l r => numberedMonomial e (pairedQuery layout pins l r))
  have hA := substituted_output_specializes p (algebraMap (ZMod p) κ) φ (algebraMap (ZMod p) E)
    v (numberedTable E _ k s) c hy hc Q
  have hs : eval₂Hom (C.comp (algebraMap (ZMod p) E)) (numberedTable E _ k s) Q =
      numberedSubstituted E k s e layout pins := substitute_queryPolynomial _ _ _
  dsimp only at hA
  rw [hs, show eval c Q = (signedContraction layout pins : ZMod p) from
    (numbered_live_eq_eval ..).symm] at hA
  exact pinRow_of_action p B H q hq g Ω _ _ i (hpin _
    ((numberedSubstituted_degree E k s e layout pins).trans hL) _ hA.1 hA.2)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueParseReindex

/-!
# Numbering the variables and states of the residue coefficient table

The integral table in the branch argument has numbered input variables. The diagonal
queries use paired variables. Relabeling all terminal and binary productions transports
the entire table, including every nonsquarefree degree-component query.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseTable

open MvPolynomial VPVNP VPVNP.ParseGrammar

variable {V W H J : Type*}

/-- Relabel the variables of a degree-component monomial without changing its degree. -/
noncomputable def degreeEquiv (e : V ≃ W) (d : ℕ) : DegreeMonomial V d ≃ DegreeMonomial W d :=
  (Finsupp.equivCongrLeft e).subtypeEquiv fun a => by
    change a.degree = d ↔ (Finsupp.equivCongrLeft e a).degree = d
    rw [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_mapDomain]

/-- The underlying exponent vector is transported by the same variable map. -/
theorem degreeEquiv_val (e : V ≃ W) {d : ℕ} (μ : DegreeMonomial V d) :
    (degreeEquiv e d μ).val = μ.val.mapDomain e := Finsupp.equivMapDomain_eq_mapDomain e μ.val

/-- Renaming a formal polynomial transports every full degree-component coefficient. -/
theorem coefficient_reindex {K : Type*} [CommSemiring K] (e : V ≃ W) {d : ℕ}
    (P : MvPolynomial V K) (μ : DegreeMonomial V d) :
    (rename e P).coeff (degreeEquiv e d μ).val = P.coeff μ.val := by
  rw [degreeEquiv_val, coeff_rename_mapDomain e e.injective]

/-- Relabel a terminal's variable and state, and the three states of a binary production.
The degree layer and ordered split index are fixed. -/
def labelEquiv (e : V ≃ W) (h : H ≃ J) (n : ℕ) :
    GrammarLabel V H n ≃ GrammarLabel W J n :=
  (h.prodCongr e).sumCongr (Equiv.sigmaCongrRight fun d =>
    h.prodCongr ((Equiv.refl (Fin d.val)).prodCongr (h.prodCongr h)))

variable [Fintype V] [Fintype W] [Fintype H] [Fintype J]

/-- The layer polynomial of the universal grammar is equivariant in the variables and states.
Its coefficient ring is renamed by the induced equivalence of grammar labels. -/
theorem eval_reindex (e : V ≃ W) (h : H ≃ J) {n : ℕ} (d : Fin n) (i : H) :
    (universalGrammar W J n).eval d (h i) = rename e
      (map (rename (R := ℤ) (labelEquiv e h n)).toRingHom ((universalGrammar V H n).eval d i)) := by
  have ht (i : H) (v : V) :
      (rename (R := ℤ) (labelEquiv e h n)).toRingHom ((universalGrammar V H n).terminal i v) =
      (universalGrammar W J n).terminal (h i) (e v) := rename_X _ _
  have hb (d : Fin n) (i : H) (b : Fin d.val) (j k : H) :
      (rename (R := ℤ) (labelEquiv e h n)).toRingHom ((universalGrammar V H n).binary d i b j k) =
      (universalGrammar W J n).binary d (h i) b (h j) (h k) := rename_X _ _
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing i with
  | h d ih =>
    by_cases hd : d.val = 0
    · rw [(universalGrammar W J n).eval_terminal hd, (universalGrammar V H n).eval_terminal hd]
      simp only [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, rename_C, rename_X, ht]
      exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    · rw [(universalGrammar W J n).eval_binary hd, (universalGrammar V H n).eval_binary hd]
      simp only [map_sum, map_mul, MvPolynomial.map_C, rename_C, hb]
      symm
      apply Finset.sum_congr rfl
      intro b _
      apply Fintype.sum_equiv h
      intro j
      apply Fintype.sum_equiv h
      intro k
      rw [← ih (leftDegree d b) (leftDegree_lt d b) j, ← ih (rightDegree d b) (rightDegree_lt d b) k]

/-- The state cast preserves the numerical index of every shared-circuit grammar state. -/
def stateEquiv (e : V ≃ W) (s : ℕ) : State V s ≃ State W s :=
  finCongr (by rw [Fintype.card_congr e])

/-- The state read by the universal coefficient table is preserved. -/
theorem stateEquiv_zero (e : V ≃ W) (s : ℕ) : stateEquiv e s 0 = 0 := rfl

/-- Transport the full degree-component table between any two enumerations of the input
variables, preserving each coefficient as a formal integer polynomial in the production labels. -/
theorem table_reindex (e : V ≃ W) (k s : ℕ) (μ : DegreeMonomial V (k + 1)) :
    table W k s (degreeEquiv e (k + 1) μ) =
      rename (labelEquiv e (stateEquiv e s) (k + 1)) (table V k s μ) := by
  unfold table coordinate
  rw [← stateEquiv_zero e s, eval_reindex e (stateEquiv e s), coefficient_reindex, coeff_map]
  rfl

/-- Row-major numbering of the two variables at each input position. -/
def pairedNumbering (n : ℕ) : (Fin n × Bool) ≃ Fin (2 * n) :=
  ((Equiv.refl (Fin n)).prodCongr finTwoEquiv.symm).trans (finProdFinEquiv.trans
    (finCongr (Nat.mul_comm n 2)))

/-- Carry production labels to the precise numbered chart coordinates used in §9. -/
noncomputable def numberedLabelEquiv {v : ℕ} (e : V ≃ Fin v) (k s : ℕ) :
    GrammarLabel V (State V s) (k + 1) ≃ Fin (Branch.parameterCount v k s) :=
  (labelEquiv e (stateEquiv e s) (k + 1)).trans (Fintype.equivFin _)

/-- The branch's numbered coefficient map is the label renaming of the unnumbered
integral parse table, after extension of its coefficients to the selected field. -/
theorem numberedTable_reindex (K : Type*) [Field K] {v : ℕ} (e : V ≃ Fin v)
    (k s : ℕ) (μ : DegreeMonomial V (k+1)) :
    Branch.numberedTable K v k s (degreeEquiv e (k+1) μ) =
      rename (numberedLabelEquiv e k s) (map (Int.castRingHom K) (table V k s μ)) := by
  rw [Branch.numberedTable, table_reindex e, map_rename, rename_rename]
  rfl

end ParseTable

end BorderVNP
end Computability
end OAI

end
