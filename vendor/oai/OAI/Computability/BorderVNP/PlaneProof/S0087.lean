module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0073
public import OAI.Computability.BorderVNP.PlaneProof.S0072
public import OAI.Computability.BorderVNP.PlaneProof.S0036
public import Mathlib.Data.List.Forall2
public import OAI.Computability.BorderVNP.PlaneProof.S0078
public import OAI.Computability.BorderVNP.PlaneProof.S0080
public import OAI.Computability.BorderVNP.PlaneProof.S0055

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISAInverse

/-!
# Inverting the signed instruction table

Every accepting path from an assembled fragment either reaches an explicit
accept inside that fragment or returns normally and accepts in the continuation.
The decomposition retains the entire chronological trace, including private choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w p : ℕ}

/-- A structured path that stops inside a fragment at an explicit accept instruction. -/
inductive EarlyAccept {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) :
    Code → Bank w → Memory w → List (TeamRAM.Event w) → Prop where
  | accept {s m} : EarlyAccept pub macros .accept s m []
  | seqLeft {a b s m es} (h : EarlyAccept pub macros a s m es) :
      EarlyAccept pub macros (.seq a b) s m es
  | seqRight {a b s m es t mt fs} (r : Runs pub macros a s m es t mt)
      (h : EarlyAccept pub macros b t mt fs) : EarlyAccept pub macros (.seq a b) s m (es ++ fs)
  | ifEq {x y a b s m es} (h : EarlyAccept pub macros (if s x = s y then a else b) s m es) :
      EarlyAccept pub macros (.ifEq x y a b) s m (tick w :: es)
  | ifLt {x y a b s m es} (h : EarlyAccept pub macros (if s x < s y then a else b) s m es) :
      EarlyAccept pub macros (.ifLt x y a b) s m (tick w :: es)
  | choose {a b s m es} (bit : Bool)
      (h : EarlyAccept pub macros (if bit then a else b) s m es) :
      EarlyAccept pub macros (.choose a b) s m (choiceTick w bit :: es)
  | whileBody {x y a s m es} (guard : s x < s y) (h : EarlyAccept pub macros a s m es) :
      EarlyAccept pub macros (.whileLt x y a) s m (tick w :: es)
  | whileNext {x y a s m es t mt fs} (guard : s x < s y)
      (r : Runs pub macros a s m es t mt) (h : EarlyAccept pub macros (.whileLt x y a) t mt fs) :
      EarlyAccept pub macros (.whileLt x y a) s m (tick w :: (es ++ fs))

/-- A fragment whose successful paths can only leave by normal return. -/
def Code.withoutAccept : Code → Bool
  | .accept => false
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b | .choose a b => a.withoutAccept && b.withoutAccept
  | .whileLt _ _ a => a.withoutAccept
  | _ => true

/-- Successful early termination requires an explicit accept somewhere in the fragment. -/
theorem EarlyAccept.containsAccept {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c s m es} (h : EarlyAccept pub macros c s m es) : c.withoutAccept = false := by
  induction h with
  | accept => rfl
  | seqLeft _ ih | seqRight _ _ ih | whileBody _ _ ih =>
    simp [Code.withoutAccept, ih]
  | whileNext _ _ _ ih => exact ih
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    split at ih <;> simp [Code.withoutAccept, ih]

/-- An accepting native trace with every previous word recovered from memory. -/
private abbrev Path {S : Type*} (P : S → TeamRAM.Instr w S) (s : S) (m : Memory w)
    (es : List (TeamRAM.Event w)) := TeamRAM.Local P s es ∧ TeamRAM.Correct m es

private theorem Path.halt {S : Type*} {P : S → TeamRAM.Instr w S} {s m es}
    (h : Path P s m es) (ha : P s = .accept) : es = [] := by
  cases es with
  | nil => rfl
  | cons e es => simpa [TeamRAM.Local, ha, TeamRAM.Instr.action] using h.1

private theorem Path.reject {S : Type*} {P : S → TeamRAM.Instr w S} {s m es}
    (h : Path P s m es) (ha : P s = .reject) : False := by
  cases es <;> simpa [TeamRAM.Local, ha, TeamRAM.Instr.action] using h.1

private theorem Path.uncons {S : Type*} {P : S → TeamRAM.Instr w S} {s m es}
    (h : Path P s m es) (hne : P s ≠ .accept) :
    ∃ a bits next sign fs, (P s).action = some a ∧
      (P s).advance bits (TeamRAM.previous m a) = some (next, sign) ∧
      Path P next (TeamRAM.afterAction m a) fs ∧ es = ⟨a, TeamRAM.previous m a, bits, sign⟩ :: fs := by
  cases es with
  | nil => exact (hne h.1).elim
  | cons e es =>
    obtain ⟨ha, next, hn, hl⟩ := h.1
    obtain ⟨ho, hm⟩ := h.2
    rcases e with ⟨a,vs,bs,sg⟩
    change vs = TeamRAM.previous m a at ho
    subst vs
    exact ⟨a,bs,next,sg,es,ha,hn,⟨hl,hm⟩,rfl⟩

private theorem Path.jump {S : Type*} {P : S → TeamRAM.Instr w S} {s m es next}
    (h : Path P s m es) (hp : P s = .localStep next .plus) :
    ∃ fs, es = tick w :: fs ∧ Path P next m fs := by
  obtain ⟨a,bits,t,sign,fs,ha,hn,ht,rfl⟩ := h.uncons (by simp [hp])
  rw [hp] at ha hn
  have := Option.some.inj ha
  subst a
  cases bits <;> simp [TeamRAM.Instr.advance, TeamRAM.previous] at hn
  obtain ⟨rfl,rfl⟩ := hn
  exact ⟨fs,rfl,ht⟩

private theorem Path.guess {S : Type*} {P : S → TeamRAM.Instr w S} {s m es} {next : Bool → S}
    (h : Path P s m es) (hp : P s = .choose next) :
    ∃ b fs, es = choiceTick w b :: fs ∧ Path P (next b) m fs := by
  obtain ⟨a,bits,t,sign,fs,ha,hn,ht,rfl⟩ := h.uncons (by simp [hp])
  rw [hp] at ha hn
  have := Option.some.inj ha
  subst a
  cases bits with
  | nil => simp [TeamRAM.Instr.advance] at hn
  | cons b bs =>
    cases bs <;> simp [TeamRAM.Instr.advance, TeamRAM.previous] at hn
    obtain ⟨rfl,rfl⟩ := hn
    exact ⟨b,fs,rfl,ht⟩

/-- Either a fragment reaches an explicit accepting instruction or its normal
trace ends at the prescribed continuation, where the remaining native trace accepts. -/
private def Parsed (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (P : TeamOpcode.State w p 64 → TeamRAM.Instr w (TeamOpcode.State w p 64))
    (finish : Fin p) (c : Code) (s : Bank w) (m : Memory w) (es : List (TeamRAM.Event w)) :=
  EarlyAccept pub macros c s m es ∨ ∃ gs t mt fs, es = gs ++ fs ∧
    Runs pub macros c s m gs t mt ∧ Path P ⟨finish,t⟩ mt fs

private theorem Parsed.wrap {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {P : TeamOpcode.State w p 64 → TeamRAM.Instr w (TeamOpcode.State w p 64)}
    {finish c d s m z mz es} (h : Parsed pub macros P finish c s m es)
    (front : List (TeamRAM.Event w))
    (early : ∀ {gs}, EarlyAccept pub macros c s m gs → EarlyAccept pub macros d z mz (front ++ gs))
    (normal : ∀ {gs t mt}, Runs pub macros c s m gs t mt → Runs pub macros d z mz (front ++ gs) t mt) :
    Parsed pub macros P finish d z mz (front ++ es) := by
  rcases h with ha | ⟨gs,t,mt,fs,rfl,hr,hp⟩
  · exact .inl (early ha)
  · exact .inr ⟨front ++ gs,t,mt,fs,List.append_assoc .. |>.symm,normal hr,hp⟩

private theorem atom_ne_accept {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} (s : Bank w) (h : c.isAtom = true) (pc : Fin p) :
    resume pc (c.atom pub macros s) ≠ .accept := by
  cases c <;> try contradiction
  case binary op d x y =>
    by_cases bad : (op = .div ∨ op = .mod) ∧ s y = 0 <;> simp [Code.atom, bad, resume]
  all_goals simp [Code.atom, resume]

private theorem parseAtom {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {rows : Fin p → Line p} {label : ℕ → Fin p} {start finish : ℕ}
    {c : Code} {s m es} (hc : Contains rows label start finish c)
    (ha : c.isAtom = true) (path : Path (fetch rows pub macros) ⟨label start,s⟩ m es) :
    Parsed pub macros (fetch rows pub macros) (label finish) c s m es := by
  have hf := (fetch_entry hc pub macros s).trans
    (fetch_atom label start start finish c ha pub macros s)
  obtain ⟨act,bits,z,sign,fs,hact,hstep,ht,rfl⟩ :=
    path.uncons (hf ▸ atom_ne_accept s ha _)
  rw [hf, resume_action] at hact
  rw [hf, resume_advance, Option.map_eq_some_iff] at hstep
  obtain ⟨⟨t,sg⟩,hadv,he⟩ := hstep
  cases he
  exact .inr ⟨[_],t,_,fs,rfl,.atom ha hact hadv,ht⟩

private theorem parse {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {rows : Fin p → Line p} {label : ℕ → Fin p} (k : ℕ) :
    ∀ {c : Code} {start finish : ℕ} {s : Bank w} {m es},
      es.length + c.slots = k → Contains rows label start finish c →
      Path (fetch rows pub macros) ⟨label start,s⟩ m es →
      Parsed pub macros (fetch rows pub macros) (label finish) c s m es := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro c start finish s m es hk hc hp
    by_cases hatom : c.isAtom = true
    · exact parseAtom hc hatom hp
    cases c <;> try contradiction
    case accept =>
      have hf : fetch rows pub macros ⟨label start,s⟩ = .accept := fetch_entry hc pub macros s
      obtain rfl := hp.halt hf
      exact .inl .accept
    case reject =>
      have hf : fetch rows pub macros ⟨label start,s⟩ = .reject := fetch_entry hc pub macros s
      exact (hp.reject hf).elim
    case seq a b =>
      have hca : Contains rows label start (start+a.slots) a := by
        intro i hi hj
        rw [hc i hi (by simp only [Code.slots]; omega)]
        simp [Code.emit, hj]
      have hcb : Contains rows label (start+a.slots) finish b := by
        intro i hi hj
        rw [hc i (by omega) (by simp only [Code.slots]; omega)]
        simp [Code.emit, not_lt.mpr hi]
      simp only [Code.slots] at hk
      have hleft := ih _ (by have := b.slots_pos; omega) rfl hca hp
      rcases hleft with early | ⟨gs,t,mt,fs,rfl,hr,hp'⟩
      · exact .inl (.seqLeft early)
      · have hright := ih _ (by simp only [List.length_append] at hk; have := a.slots_pos; omega)
          rfl hcb hp'
        exact hright.wrap gs (.seqRight hr ·) (.seq hr ·)
    case ifEq x y a b =>
      have hf := (fetch_entry hc pub macros s).trans (by
        simp only [Code.emit, ite_true]
        exact fetch_jumpEq pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s x y)
      obtain ⟨fs,rfl,ht⟩ := hp.jump hf
      have hca := hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left hi])
      have hcb := hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)])
      simp only [List.length_cons, Code.slots] at hk
      have hchild : Parsed pub macros (fetch rows pub macros) (label finish)
          (if s x = s y then a else b) s m fs := by
        split <;> rename_i hb
        · simp only [hb, ite_true] at ht
          exact ih _ (by omega) rfl hca ht
        · simp only [hb, ite_false] at ht
          exact ih _ (by omega) rfl hcb ht
      exact hchild.wrap [tick w] (.ifEq ·) (.ifEq ·)
    case ifLt x y a b =>
      have hf := (fetch_entry hc pub macros s).trans (by
        simp only [Code.emit, ite_true]
        exact fetch_jumpLt pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s x y)
      obtain ⟨fs,rfl,ht⟩ := hp.jump hf
      have hca := hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left hi])
      have hcb := hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)])
      simp only [List.length_cons, Code.slots] at hk
      have hchild : Parsed pub macros (fetch rows pub macros) (label finish)
          (if s x < s y then a else b) s m fs := by
        split <;> rename_i hb
        · simp only [hb, ite_true] at ht
          exact ih _ (by omega) rfl hca ht
        · simp only [hb, ite_false] at ht
          exact ih _ (by omega) rfl hcb ht
      exact hchild.wrap [tick w] (.ifLt ·) (.ifLt ·)
    case choose a b =>
      have hf := (fetch_entry hc pub macros s).trans (by
        simp only [Code.emit, ite_true]
        exact fetch_choose pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s)
      obtain ⟨bit,fs,rfl,ht⟩ := hp.guess hf
      have hca := hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left hi])
      have hcb := hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)])
      simp only [List.length_cons, Code.slots] at hk
      have hchild : Parsed pub macros (fetch rows pub macros) (label finish)
          (if bit then a else b) s m fs := by
        split <;> rename_i hb
        · simp only [hb, ite_true] at ht
          exact ih _ (by omega) rfl hca ht
        · simp only [hb] at ht
          exact ih _ (by omega) rfl hcb ht
      exact hchild.wrap [choiceTick w bit] (.choose bit ·) (.choose bit ·)
    case whileLt x y body =>
      have hf := (fetch_entry hc pub macros s).trans (by
        simp only [Code.emit, ite_true]
        exact fetch_jumpLt pub macros (label start) (label (start+1)) (label finish) s x y)
      obtain ⟨fs,rfl,ht⟩ := hp.jump hf
      by_cases guard : s x < s y
      · simp only [guard, ite_true] at ht
        have child : Contains rows label (start+1) start body := by
          intro i hlo hhi
          rw [hc i (by omega) (by simp only [Code.slots]; omega)]
          simp only [Code.emit, ite_eq_right (by omega : i ≠ start)]
        have bodyPath := ih _ (by simp only [List.length_cons, Code.slots] at hk; omega) rfl child ht
        rcases bodyPath with early | ⟨gs,t,mt,fs',rfl,hr,hp'⟩
        · exact .inl (.whileBody guard early)
        · have loopPath := ih _ (by simp only [List.length_cons, List.length_append] at hk; omega)
            rfl hc hp'
          exact loopPath.wrap (tick w :: gs) (.whileNext guard hr ·) (.whileStep guard hr ·)
      · simp only [guard, ite_false] at ht
        exact .inr ⟨[tick w],s,m,fs,rfl,.whileDone guard,ht⟩

/-- An accepting native execution is either an early structured accept or a full
structured run to the table's accepting continuation. The event choices are the
exact supplied choice tape. -/
theorem Code.of_execute {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s : Bank w} {m bits es}
    (he : TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m bits = some es) :
    (EarlyAccept pub macros c s m es ∨ ∃ t mt, Runs pub macros c s m es t mt) ∧
      es.map TeamRAM.Event.choices = bits := by
  obtain ⟨hl,hm,hbits⟩ := TeamRAM.execute_spec he
  refine ⟨?_, hbits⟩
  let lab (i : ℕ) : Fin (c.slots+1) := ⟨min i c.slots, by omega⟩
  have hc : Contains c.row lab 0 c.slots c := by
    intro i _ hi
    have hlt : i < c.slots := by omega
    simp [lab, Code.row, min_eq_left hlt.le, hlt]
  have atZero : lab 0 = 0 := Fin.ext (by simp [lab])
  have atLast : lab c.slots = Fin.last c.slots := Fin.ext (by simp [lab])
  have fetchEq : fetch c.row pub macros = c.program.fetch pub macros := by
    funext q
    exact fetch_row c pub macros q
  have hp : Path (fetch c.row pub macros) ⟨lab 0,s⟩ m es := by
    rw [fetchEq, atZero]; exact ⟨hl,hm⟩
  rcases parse _ rfl hc hp with early | ⟨gs,t,mt,fs,rfl,hr,ht⟩
  · exact .inl early
  · obtain rfl := ht.halt (by rw [fetchEq,atLast]; exact c.fetch_finish pub macros t)
    exact .inr ⟨t,mt,by simpa using hr⟩

/-- For a table with only fall-through success, native acceptance coincides with
structured execution at exactly the given sequence of private choices. -/
theorem Code.execute_iff_runs {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} (hc : c.withoutAccept = true) {s : Bank w} {m bits es} :
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros c s m es t mt) ∧ es.map TeamRAM.Event.choices = bits := by
  constructor
  · intro he
    obtain ⟨early | h, hbits⟩ := of_execute he
    · simp [early.containsAccept] at hc
    · exact ⟨h,hbits⟩
  · rintro ⟨⟨t,mt,h⟩, rfl⟩
    exact h.execute


private theorem Path.prepend {S : Type*} {P : S → TeamRAM.Instr w S} {s m gs t mt fs}
    (head : NativePrefix P s m gs t mt) (tail : Path P t mt fs) : Path P s m (gs ++ fs) := by
  induction head with
  | nil => exact tail
  | cons ha hn _ ih => exact ⟨⟨ha,_,hn,(ih tail).1⟩,rfl,(ih tail).2⟩

private theorem Path.consJump {S : Type*} {P : S → TeamRAM.Instr w S} {s m q es}
    (hp : P s = .localStep q .plus) (tail : Path P q m es) : Path P s m (tick w :: es) :=
  ⟨⟨by rw [hp]; rfl, q, by rw [hp]; rfl, tail.1⟩,rfl,tail.2⟩

private theorem Path.consGuess {S : Type*} {P : S → TeamRAM.Instr w S} {s m f es} (b : Bool)
    (hp : P s = .choose f) (tail : Path P (f b) m es) : Path P s m (choiceTick w b :: es) :=
  ⟨⟨by rw [hp]; rfl, f b, by rw [hp]; rfl, tail.1⟩,rfl,tail.2⟩

private theorem EarlyAccept.path {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c s m es} (h : EarlyAccept pub macros c s m es)
    (rows : Fin p → Line p) (label : ℕ → Fin p) {start finish : ℕ}
    (hc : Contains rows label start finish c) : Path (fetch rows pub macros) ⟨label start,s⟩ m es := by
  induction h generalizing start finish with
  | @accept s m => exact ⟨fetch_entry hc pub macros s,trivial⟩
  | @seqLeft a b s m es early ih =>
    apply ih (finish := start+a.slots)
    intro i hi hj
    rw [hc i hi (by simp only [Code.slots]; omega)]
    simp [Code.emit, hj]
  | @seqRight a b s m es t mt fs r early ih =>
    have hca : Contains rows label start (start+a.slots) a := by
      intro i hi hj
      rw [hc i hi (by simp only [Code.slots]; omega)]
      simp [Code.emit, hj]
    apply Path.prepend (r.nativePrefix rows label hca) (ih (finish := finish) _)
    intro i hi hj
    rw [hc i (by omega) (by simp only [Code.slots]; omega)]
    simp [Code.emit, not_lt.mpr hi]
  | @ifEq x y a b s m es early ih =>
    have hf := (fetch_entry hc pub macros s).trans (by
      simp only [Code.emit, ite_true]
      exact fetch_jumpEq pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s x y)
    apply Path.consJump hf
    by_cases hbit : s x = s y
    · simp only [hbit, ite_true] at ih ⊢
      exact ih (hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left hi]))
    · simp only [hbit, ite_false] at ih ⊢
      exact ih (hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)]))
  | @ifLt x y a b s m es early ih =>
    have hf := (fetch_entry hc pub macros s).trans (by
      simp only [Code.emit, ite_true]
      exact fetch_jumpLt pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s x y)
    apply Path.consJump hf
    by_cases hbit : s x < s y
    · simp only [hbit, ite_true] at ih ⊢
      exact ih (hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left hi]))
    · simp only [hbit, ite_false] at ih ⊢
      exact ih (hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)]))
  | @choose a b s m es bit early ih =>
    have hf := (fetch_entry hc pub macros s).trans (by
      simp only [Code.emit, ite_true]
      exact fetch_choose pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s)
    apply Path.consGuess bit hf
    by_cases hbit : bit = true
    · simp only [hbit, ite_true] at ih ⊢
      exact ih (hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left hi]))
    · simp only [hbit] at ih ⊢
      exact ih (hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)]))
  | @whileBody x y a s m es guard early ih =>
    refine Path.consJump (q := ⟨label (start+1),s⟩) ?_ ?_
    · simpa only [Code.emit, ite_true, fetch_jumpLt, ite_eq_left guard] using fetch_entry hc pub macros s
    apply ih (finish := start)
    intro i hlo hhi
    rw [hc i (by omega) (by simp only [Code.slots]; omega)]
    simp only [Code.emit, ite_eq_right (by omega : i ≠ start)]
  | @whileNext x y a s m es t mt fs guard r early ih =>
    have child : Contains rows label (start+1) start a := by
      intro i hlo hhi
      rw [hc i (by omega) (by simp only [Code.slots]; omega)]
      simp only [Code.emit, ite_eq_right (by omega : i ≠ start)]
    apply Path.consJump _ ((ih hc).prepend (r.nativePrefix rows label child))
    simpa only [Code.emit, ite_true, fetch_jumpLt, ite_eq_left guard] using fetch_entry hc pub macros s

/-- An explicit structured accepting halt gives a successful native execution
on the entire tape of recorded ordinary and private choices. -/
theorem EarlyAccept.execute {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s : Bank w} {m es} (h : EarlyAccept pub macros c s m es) :
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es := by
  let lab (i : ℕ) : Fin (c.slots+1) := ⟨min i c.slots, by omega⟩
  have hc : Contains c.row lab 0 c.slots c := by
    intro i _ hi
    have hlt : i < c.slots := by omega
    simp [lab, Code.row, min_eq_left hlt.le, hlt]
  have hp := h.path c.row lab hc
  have fetchEq : fetch c.row pub macros = c.program.fetch pub macros := by
    funext q
    exact fetch_row c pub macros q
  have atZero : lab 0 = 0 := Fin.ext (by simp [lab])
  rw [fetchEq, atZero] at hp
  exact TeamRAM.execute_iff.mpr ⟨hp.1,hp.2,rfl⟩

/-- Complete native accepting trace correspondence, including early accepting
halts and implicit acceptance on returning to the top-level continuation. -/
theorem Code.execute_iff {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s : Bank w} {m bits es} :
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      (EarlyAccept pub macros c s m es ∨ ∃ t mt, Runs pub macros c s m es t mt) ∧
        es.map TeamRAM.Event.choices = bits := by
  refine ⟨of_execute, ?_⟩
  rintro ⟨early | ⟨t,mt,normal⟩,rfl⟩
  · exact early.execute
  · exact normal.execute

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAMSteps

/-!
# Executing one row of the residue interpreter

Symbolic execution of straight-line assembly computes the exact register bank,
memory, and chronological probe trace. It uses the native `Runs` relation,
including the identity of a binary guess and the old word observed by a store.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA

/-- Result of one straight-line assembly fragment on a specified branch. -/
structure Effect (w : ℕ) where
  /-- Register bank at the next program counter. -/
  bank : Bank w
  /-- Shared memory at the next program counter. -/
  mem : Memory w
  /-- Ordinary and choice instructions in chronological order. -/
  trace : List (TeamRAM.Event w)

/-- Instructions used inside the three finite straight-line fragments. -/
def straight : Code → Bool
  | .constant .. | .copy .. | .load .. | .store .. | .nop => true
  | .binary op .. => !(op == .div || op == .mod)
  | .seq a b | .choose a b => straight a && straight b
  | _ => false

/-- Symbolic native execution of straight-line code, at a specified Boolean
branch. For a compound containing multiple guesses it chooses this bit at
each of them. The interpreter uses this only for fragments with at most one. -/
def effect {w : ℕ} (b : Bool) (s : Bank w) (m : Memory w) : Code → Effect w
  | .nop => ⟨s, m, [tick w]⟩
  | .constant d v => ⟨Function.update s d (Fin.ofNat _ v.val), m, [tick w]⟩
  | .copy d x => ⟨Function.update s d (s x), m, [tick w]⟩
  | .binary op d x y => ⟨Function.update s d (op.eval (s x) (s y)), m, [tick w]⟩
  | .load d a => ⟨Function.update s d (m (s a).val), m,
    [⟨.ordinary (some ((s a).val, none)), [m (s a).val], [], .plus⟩]⟩
  | .store a x => ⟨s, Function.update m (s a).val (s x),
    [⟨.ordinary (some ((s a).val, some (s x))), [m (s a).val], [], .plus⟩]⟩
  | .seq a c =>
    let e := effect b s m a
    let f := effect b e.bank e.mem c
    { f with trace := e.trace ++ f.trace }
  | .choose a c =>
    let e := if b then effect b s m a else effect b s m c
    { e with trace := choiceTick w b :: e.trace }
  | _ => ⟨s,m,[]⟩

/-- Every supported symbolic execution is an execution of the actual
structured ISA, with exactly the same events and final registers. -/
theorem effect_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (b : Bool) (s : Bank w) (m : Memory w) (c : Code) (hc : straight c = true) :
    let e := effect b s m c
    Runs pub macros c s m e.trace e.bank e.mem := by
  induction c generalizing s m with
  | nop | constant | copy => exact Runs.localStep _ rfl rfl
  | binary op d x y =>
    exact Runs.localStep _ rfl (by
      cases op <;> simp [straight] at hc <;> rfl)
  | load d a => exact Runs.load _ _ d a _ _
  | store a x => exact Runs.store _ _ a x _ _
  | seq a c iha ihc =>
    have hh : straight a = true ∧ straight c = true := by simpa [straight] using hc
    exact .seq (iha _ _ hh.1) (ihc _ _ hh.2)
  | choose a c iha ihc =>
    have hh : straight a = true ∧ straight c = true := by simpa [straight] using hc
    cases b with
    | false => exact .choose false (ihc _ _ hh.2)
    | true => exact .choose true (iha _ _ hh.1)
  | _ => contradiction

/-- Correctness of straight-line setup for the residue reader. -/
theorem setup_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let e := effect false s m setup
    Runs pub macros setup s m e.trace e.bank e.mem :=
  effect_runs pub macros false s m setup (by decide)

/-- Correctness of the nondeterministic single-bit store. -/
theorem guessBody_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (b : Bool) (s : Bank w) (m : Memory w) :
    let e := effect b s m guessBody
    Runs pub macros guessBody s m e.trace e.bank e.mem :=
  effect_runs pub macros b s m guessBody (by decide)

/-- Correctness of the two indirect loads, two word operations and gate store. -/
theorem gateBody_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let e := effect false s m gateBody
    Runs pub macros gateBody s m e.trace e.bank e.mem :=
  effect_runs pub macros false s m gateBody (by decide)

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamEventRecords

/-! # From physical callback rows to the chronological team transcript

The register interpreter chooses a list of old words for each event. Zipping this list
with its prescribed memory accesses reconstructs the four logical fields tested by the
global sorter. The same reconstruction applies across all instruction and block boundaries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamEventRecords

open VPVNP RAMSerialization TeamRAM
open BurstRAM (Word Memory)
variable {w : ℕ}

/-- Reconstruct the four fields at an instruction from its chosen previous words. -/
def eventFields (t : ℕ) (e : Event w) : List (TeamRecords.Record (Word w)) :=
  List.zipWith TeamRecords.Access.record (e.action.accesses t) e.old

/-- Chronological concatenation of the fields produced at each charged instruction. -/
def historyFields : ℕ → List (Event w) → List (TeamRecords.Record (Word w))
  | _, [] => []
  | t, e :: es => eventFields t e ++ historyFields (t+(1+e.action.extra)) es

private theorem zip_old {α : Type*} (as : List (TeamRecords.Access α)) (vs : List α)
    (h : as.length = vs.length) :
    (as.zipWith TeamRecords.Access.record vs).map TeamRecords.Record.before = vs ∧
      TeamRecords.Matches as (as.zipWith TeamRecords.Access.record vs) := by
  induction as generalizing vs with
  | nil => have he := List.length_eq_zero_iff.mp h.symm; subst vs; exact ⟨rfl,.nil⟩
  | cons a as ih =>
    cases vs with
    | nil => simp at h
    | cons v vs =>
      obtain ⟨ho,hm⟩ := ih vs (Nat.succ.inj h)
      exact ⟨congrArg (v :: ·) ho,.cons rfl hm⟩

/-- The number of probes specified by an action is independent of its starting clock. -/
theorem access_length (act : TeamTranscript.Action (Word w)) (t : ℕ) :
    (act.accesses t).length = match act with
      | .ordinary none => 0
      | .ordinary (some _) => 1
      | .burst _ q => q := by
  cases act with
  | ordinary v => cases v <;> rfl
  | burst a q =>
    change (TeamRecords.readBurst (Word := Word w) a t q).length = q
    induction q generalizing a t with
    | zero => rfl
    | succ q ih => exact congrArg (·+1) (ih (t+1) (a+1))

/-- Each locally executed instruction supplies exactly one previous word per access. -/
theorem arity_of_advance {S : Type*} (i : Instr w S) (e : Event w) (next : S)
    (act : i.action = some e.action) (go : i.advance e.choices e.old = some (next,e.sign))
    (t : ℕ) : (e.action.accesses t).length = e.old.length := by
  rcases e with ⟨ac,vs,bs,sg⟩
  cases i with
  | accept | reject => contradiction
  | call a q run nxt =>
    change (if a.val+q ≤ 2^w then some (.burst a.val q) else none) = some ac at act
    split at act <;> try contradiction
    cases act
    change (if vs.length = q then (run vs bs).map _ else none) = some _ at go
    split at go <;> try contradiction
    rw [access_length]; exact ‹vs.length=q›.symm
  | localStep nxt sign | choose nxt | load a nxt | store a v nxt =>
    cases act
    cases vs with
    | nil => cases bs <;> first | rfl | contradiction
    | cons v vs =>
      cases bs with
      | nil => cases vs <;> first | rfl | contradiction
      | cons b bs => cases bs <;> cases vs <;> first | rfl | contradiction

/-- Local register replay has the exact per-event word counts, including signed calls. -/
theorem arity_of_local {S : Type*} {P : S → Instr w S} {s : S} {es : List (Event w)}
    (h : Local P s es) : ∀ e ∈ es, ∀ t, (e.action.accesses t).length = e.old.length := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih =>
    obtain ⟨act,next,go,rest⟩ := h
    intro f hf t
    rcases List.mem_cons.mp hf with rfl | hf
    · exact arity_of_advance _ _ _ act go t
    · exact ih rest _ hf t

/-- A physically reconstructed history satisfies both local field matching and the exact
segmentation and old-word readout required by the native RAM path predicate. -/
theorem history_spec (t : ℕ) (es : List (Event w))
    (arity : ∀ e ∈ es, ∀ i, (e.action.accesses i).length = e.old.length) :
    TeamRecords.Matches (TeamTranscript.probes Event.action t es) (historyFields t es) ∧
      Claims t es (historyFields t es) := by
  induction es generalizing t with
  | nil => exact ⟨.nil,rfl⟩
  | cons e es ih =>
    have hs := arity e (.head _) t
    obtain ⟨fields,matchHead⟩ := zip_old (e.action.accesses t) e.old hs
    obtain ⟨matchTail,claimsTail⟩ := ih (t+(1+e.action.extra))
      (fun x hx => arity x (List.mem_cons_of_mem _ hx))
    have hlen : (eventFields t e).length = (e.action.accesses t).length := matchHead.length_eq.symm
    refine ⟨List.rel_append matchHead matchTail, ?_⟩
    simpa only [Claims,historyFields,←hlen,List.take_left,List.drop_left] using And.intro (show (eventFields t e).map TeamRecords.Record.before = e.old from fields) claimsTail

private theorem zip_eq_of_matches {α : Type*} {as : List (TeamRecords.Access α)} {rs : List (TeamRecords.Record α)}
    (h : TeamRecords.Matches as rs) :
    as.zipWith TeamRecords.Access.record (rs.map TeamRecords.Record.before) = rs := by
  induction h with
  | nil => rfl
  | cons h _ ih => exact congrArg₂ List.cons h.symm ih

/-- The matched, segmented chronological fields are uniquely reconstructed from the
actual instruction events, with no freedom in any sorting payload. -/
theorem history_eq_of_claims (t : ℕ) (es : List (Event w)) (rs : List (TeamRecords.Record (Word w)))
    (matchRows : TeamRecords.Matches (TeamTranscript.probes Event.action t es) rs)
    (claims : Claims t es rs) : historyFields t es = rs := by
  induction es generalizing t rs with
  | nil => exact claims.symm
  | cons e es ih =>
    let n := (e.action.accesses t).length
    obtain ⟨fields,rest⟩ := claims
    have h := List.forall₂_take n matchRows
    have h' := List.forall₂_drop n matchRows
    simp only [TeamTranscript.probes,n,List.take_left] at h
    simp only [TeamTranscript.probes,n,List.drop_left] at h'
    have one : eventFields t e = rs.take n := by
      unfold eventFields
      rw [← fields]
      exact zip_eq_of_matches h
    rw [historyFields,one,ih _ _ h' rest,List.take_append_drop]

/-- Exact chronological memory correctness of the reconstructed event fields. -/
theorem history_eq_transcript_iff {S : Type*} {P : S → Instr w S} {s : S} {es : List (Event w)}
    (localRun : Local P s es) (m : Memory w) (t : ℕ) :
    historyFields t es = TeamRecords.transcript m (TeamTranscript.probes Event.action t es) ↔ Correct m es := by
  have hc := (history_spec t es (arity_of_local localRun)).2
  rw [← claims_transcript_iff m t es]
  exact ⟨fun h => h ▸ hc, history_eq_of_claims t es _ (TeamRecords.matches_transcript ..)⟩

/-- Consecutive blocks reassemble at their charged global times, even if either block is
empty. The result is independent of where the legal handoffs were placed. -/
theorem history_append (t : ℕ) (xs ys : List (Event w)) :
    historyFields t (xs++ys) = historyFields t xs ++
      historyFields (t + RAMBuckets.cost (fun e => e.action.extra) xs) ys := by
  induction xs generalizing t with
  | nil => simp [historyFields,RAMBuckets.cost]
  | cons e es ih =>
    simp only [List.cons_append,historyFields,ih,RAMBuckets.cost,List.append_assoc]
    simp only [Nat.add_assoc]

/-- The logical burst fields are exactly the ones encoded by the physical iterator. -/
theorem burst_fields (a t : ℕ) (vs : List (Word w)) (bs : List Bool) (sg : Sign) :
    eventFields t ⟨.burst a vs.length,vs,bs,sg⟩ = TeamBurstProbe.claimed a t vs := by
  induction vs generalizing a t with
  | nil => rfl
  | cons v vs ih => exact congrArg (⟨a,t,v,v⟩ :: ·) (ih (a+1) (t+1))

/-- Both real sorting slots produced by the physical ordinary load/store implement its
logical event, including the checked previous word on an overwrite. -/
theorem ordinary_decode {r : ℕ} (op : TeamMemoryCallback.Op r) (reg : Fin r → Word w)
    (t old : Word w) (bs : List Bool) (sg : Sign) :
    let act : TeamTranscript.Action (Word w) := .ordinary (some ((reg op.addr).val,
      match op with | .load .. => none | .store _ src => some (reg src)))
    ((TeamMemoryCallback.pair op reg t old).map WordRecord.record) =
      ((eventFields t.val ⟨act,[old],bs,sg⟩).map TeamProbeEmit.widenRecord).flatMap TeamRecords.pair := by
  cases op <;> rfl

/-- The physical consecutive-read slots and the ordinary slots use precisely the same
reconstruction from event fields, with the common widened sorter representation. -/
theorem burst_decode (a t : Word w) (vs : List (Word w)) (bs : List Bool) (sg : Sign)
    (ha : a.val+vs.length ≤ 2^w) (ht : t.val+vs.length ≤ 2^w) :
    (TeamBurstProbe.records a t vs).map WordRecord.record =
      ((eventFields t.val ⟨.burst a.val vs.length,vs,bs,sg⟩).map TeamProbeEmit.widenRecord).flatMap TeamRecords.pair := by
  rw [burst_fields]
  exact TeamBurstProbe.records_decode _ _ _ ha ht

/-- The physical read/write fields seen after deserializing the sorter's paired slots. -/
def physicalFields (t : ℕ) (e : Event w) : List (RAMMemory.Record (Word (w+1))) :=
  ((eventFields t e).map TeamProbeEmit.widenRecord).flatMap TeamRecords.pair

private def pack (x : RAMMemory.Record (Word w)) : WordRecord w :=
  ⟨x.kind, Fin.ofNat (2^w) x.address, x.value, Fin.ofNat (2^w) x.startCost, Fin.ofNat (2^w) x.ordinal⟩

private theorem pack_record (r : WordRecord w) : pack r.record = r := by
  obtain ⟨k,a,v,t,i⟩ := r
  have bounded (x : Word w) : Fin.ofNat (2^w) x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  simp only [pack,WordRecord.record,bounded]

/-- Typed sorter slots reconstructed from the physical fields. On every admitted memory
callback these are exactly the emitted words. -/
def physicalSlots (t : ℕ) (e : Event w) : List (WordRecord (w+1)) :=
  (physicalFields t e).map pack

/-- All physical slots appended by a local block at its charged starting tick. -/
def historySlots : ℕ → List (Event w) → List (WordRecord (w+1))
  | _, [] => []
  | t, e :: es => physicalSlots t e ++ historySlots (t+(1+e.action.extra)) es

/-- A verified decode determines the complete typed buffer append, without extra framing
or bounds hypotheses. -/
theorem physicalSlots_of_decode (t : ℕ) (e : Event w) (slots : List (WordRecord (w+1)))
    (h : slots.map WordRecord.record = physicalFields t e) : physicalSlots t e = slots := by
  rw [physicalSlots,← h,List.map_map]
  simp only [Function.comp_def,pack_record]
  exact List.map_id slots

/-- The staged ordinary callback appends exactly these typed words. -/
theorem ordinary_slots {r : ℕ} (op : TeamMemoryCallback.Op r) (reg : Fin r → Word w)
    (t old : Word w) (bs : List Bool) (sg : Sign) :
    let act : TeamTranscript.Action (Word w) := .ordinary (some ((reg op.addr).val,
      match op with | .load .. => none | .store _ src => some (reg src)))
    TeamMemoryCallback.pair op reg t old = physicalSlots t.val ⟨act,[old],bs,sg⟩ :=
  (physicalSlots_of_decode _ _ _ (ordinary_decode ..)).symm

/-- The mounted private-input loop appends the corresponding typed consecutive rows. -/
theorem burst_slots (a t : Word w) (vs : List (Word w)) (bs : List Bool) (sg : Sign)
    (ha : a.val+vs.length ≤ 2^w) (ht : t.val+vs.length ≤ 2^w) :
    TeamBurstProbe.records a t vs = physicalSlots t.val ⟨.burst a.val vs.length,vs,bs,sg⟩ :=
  (physicalSlots_of_decode _ _ _ (burst_decode a t vs bs sg ha ht)).symm

end TeamEventRecords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteOutputSelect

/-! # Selecting a field-valued private return in §7.2

Select one numbered field element by binary choices. The ordinary private tape
verifier then checks that the native accepting halt returns that element. Each
accepted path has a unique successful selection. A zero return still has its
successful verifier path and contributes zero to the field sum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldSelect

open VPVNP.RAMTape TeamPrivateTape TeamPrivateValue
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] {Q Γ : Type} {m : ℕ}

/-- Native field return can depend on the final control, scanned symbols, and sign flag. -/
abbrev Return (Q Γ F : Type*) (m : ℕ) := Q → (Fin m → Γ) → Bool → F

/-- Accept a native halt exactly in its selected output class. A source rejection
remains a rejection in every class. -/
noncomputable def selectTable (P : TapeTable Q Γ m) (w : Return Q Γ F m) (v : F) :
    TapeTable Q Γ m := by
  classical
  exact fun q h => match P q h with
    | .halt ok sign => .halt (ok && decide (w q h sign = v)) false
    | .one c => .one c
    | .two l r => .two l r

/-- The field-valued sum over the native multitape paths, with arbitrary finite
field output for each accepting halt. -/
def tapeValue (P : TapeTable Q Γ m) (blank : Γ) (w : Return Q Γ F m) :
    ℕ → Q → (Fin m → SymbolTape Γ) → F
  | 0, _, _ => 0
  | t+1, q, ts => match P q (fun i => (ts i).head) with
    | .halt ok sign => if ok then w q (fun i => (ts i).head) sign else 0
    | .one c => tapeValue P blank w t c.next (c.apply blank ts)
    | .two l r => tapeValue P blank w t l.next (l.apply blank ts) + tapeValue P blank w t r.next (r.apply blank ts)

omit [Field F] [Fintype F] in
/-- Selecting an output class has no effect on the native path clock. -/
theorem stops_iff (P : TapeTable Q Γ m) (blank : Γ) (w : Return Q Γ F m)
    (t : ℕ) (q : Q) (ts : Fin m → SymbolTape Γ) (v : F) :
    TapeStops (selectTable P w v) blank t q ts ↔ TapeStops P blank t q ts := by
  induction t generalizing q ts with
  | zero => rfl
  | succ t ih =>
    rw [TapeStops, TapeStops]
    cases h : P q (fun i => (ts i).head) <;> simp only [selectTable, h, ih]

/-- Partitioning the signed verifier sums by the actual finite field output recovers
the native path sum, including repeated branches arriving at the same halt. -/
theorem tapeValue_eq_select (P : TapeTable Q Γ m) (blank : Γ) (w : Return Q Γ F m)
    (t : ℕ) (q : Q) (ts : Fin m → SymbolTape Γ) :
    tapeValue P blank w t q ts = ∑ v : F, (tapePaths (selectTable P w v) blank t q ts : F) * v := by
  classical
  induction t generalizing q ts with
  | zero => simp [tapeValue,tapePaths]
  | succ t ih =>
    rw [tapeValue]
    cases hp : P q (fun i => (ts i).head) with
    | halt ok sg =>
      cases ok <;> simp [tapePaths, selectTable, hp, TeamTape.haltWeight, ite_mul]
    | one cmd => simpa only [tapePaths, selectTable, hp] using ih _ _
    | two l r => simp only [tapePaths, selectTable, hp, Int.cast_add, add_mul, Finset.sum_add_distrib, ih]

variable {K S : Type} [DecidableEq K] {k : ℕ}

/-- Selector phase or a verifier running in the selected class. -/
inductive State (k : ℕ) (S : Type) where
  | select (remaining : Fin (k+1))
  | body (idx : Fin k) (q : S)
  deriving Fintype

/-- Guess at most one output class and run its ordinary bounded verifier. The
unused final selector branch rejects without producing an additional value. -/
def code (program : Fin k → StackCode K S) (start : S) : StackCode K (State k S)
  | .select j => if h : j.val = 0 then .halt false else
      let i : Fin k := ⟨j.val-1,by have := j.isLt; omega⟩
      .choose (.body i start) (.select i.castSucc)
  | .body i q => (program i q).rename id (.body i)

/-- Only a successful verifier halt supplies a field output. -/
def output (w : Fin k → S → F) : State k S → F
  | .select _ => 0
  | .body i q => w i q

omit [Fintype F] in
private theorem body_value (p : Fin k → StackCode K S) (w : Fin k → S → F) (start : S)
    (t : ℕ) (i : Fin k) (q : S) (s : Stacks K) :
    FieldStack.paths (code p start) (output w) t (.body i q) s = FieldStack.paths (p i) (w i) t q s := by
  induction t generalizing q s with
  | zero => rfl
  | succ t ih => cases h : p i q <;> simp [FieldStack.paths, code, h, StackOp.rename, ih, output]

omit [Fintype F] in
/-- Each numbered class occurs once, and the fixed number of choice steps is
sufficient for every class verifier's unchanged physical budget. -/
theorem selection_value (p : Fin k → StackCode K S) (w : Fin k → S → F) (start : S)
    (s : Stacks K) (target : Fin k → F) (budget : ℕ)
    (each : ∀ i, ∀ ticks ≥ budget, FieldStack.paths (p i) (w i) ticks start s = target i) :
    ∀ j (hj : j ≤ k) ticks, budget+j ≤ ticks →
      FieldStack.paths (code p start) (output w) ticks (.select ⟨j,by omega⟩) s =
        ∑ i : Fin j, target (i.castLE hj) := by
  intro j
  induction j with
  | zero => intro hj ticks _; cases ticks <;> simp [FieldStack.paths, code]
  | succ j ih =>
    intro hj ticks hb
    obtain ⟨ticks,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
    let i : Fin k := ⟨j,by omega⟩
    change FieldStack.paths (code p start) (output w) (ticks+1) (.select i.succ) s = _
    simp only [FieldStack.paths, code, Fin.val_succ, Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel]
    rw [body_value, each _ ticks (by omega), Fin.sum_univ_castSucc]
    have h := ih (by omega : j ≤ k) ticks (by omega)
    exact (congrArg (target i + ·) h).trans (add_comm ..)

omit [Fintype F] in
/-- Multiplying each selected signed path by a fixed field element commutes with
the bounded stack semantics, with no division in characteristic two. -/
theorem signed_scalar (p : StackCode K S) (neg : S → Bool) (v : F) (t : ℕ) (q : S) (s : Stacks K) :
    FieldStack.paths p (fun r => if neg r then -v else v) t q s =
      (TeamStack.paths p neg t q s : F) * v := by
  induction t generalizing q s with
  | zero => simp [FieldStack.paths,TeamStack.paths]
  | succ t ih =>
    cases hp : p q with
    | push | pop | goto => simpa only [FieldStack.paths,TeamStack.paths,hp] using ih _ _
    | choose l r => simp [FieldStack.paths,TeamStack.paths,hp,ih,add_mul]
    | halt ok => cases ok <;> cases hn : neg q <;> simp [FieldStack.paths,TeamStack.paths,hp,hn,TeamTape.haltWeight]

end FieldSelect

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteTeamContraction

/-! # Field-valued processor teams with the physical diagonal wiring

The live contraction uses the manuscript's literal prefix, private and shared
link positions, and its zero-clamped slots. The same physical assignment can
be read as the ports of the repeated batch network. On each accepting native
trace, field weights also survive the unique extension to the checked team
history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldTeam

open TeamContraction VPVNP.RAMTape VPVNP.UniversalMachine Diagonal Crossing Packing Filter
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]
variable {R r t d link inner n : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge)

/-- The value of the physical field processors in one team at fixed exterior data. -/
noncomputable def fieldValue [Fintype Edge] (F : Type*) [Field F] [Fintype F]
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (team : Fin (R+1)) : F :=
  ∑ int : Edge → Bool, ∏ j : Fin r, FPath.U F (G.word pin ext int team j)

/-- The actual physical contraction over all shared and interior bits. -/
noncomputable def fieldContraction [Fintype Edge] (F : Type*) [Field F] [Fintype F] (pin : Fin d → Bool) : F :=
  ∑ links : Layout.Wire R r link Edge → Bool, ∏ proc : Fin (R+1) × Fin r,
    FPath.U F (fun i => (G.slot proc i).read pin links)

/-- Reindex the physical assignments by shared bits and independent teams. -/
theorem fieldContraction_eq [Fintype Edge] (pin : Fin d → Bool) :
    fieldContraction G F pin = ∑ ext, ∏ team, fieldValue G F pin ext team := by
  let E := assignmentEquiv (R := R) (r := r) (link := link) (Edge := Edge)
  let total := fun links : Layout.Wire R r link Edge → Bool =>
    ∏ proc, FPath.U F (fun j => (G.slot proc j).read pin links)
  rw [show fieldContraction G F pin = ∑ p, total (E p) from (E.sum_comp total).symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ext _
  rw [show (∏ u, fieldValue G F pin ext u) = ∑ ints : Fin (R+1) → Edge → Bool,
      ∏ u, ∏ j, FPath.U F (G.word pin ext (ints u) u j) from Fintype.prod_sum _]
  apply Finset.sum_congr rfl
  intro ints _
  dsimp only [total]
  rw [Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun j _ => congrArg (FPath.U F) (G.read_eq pin ext ints u j)

/-- Insert each physical processor word into the corresponding nested pack ports. -/
def packInputs {P : Type} {bits : P → ℕ} (b K : ℕ) : (h : ℕ) →
    (PackPorts Unit b K h → Ports bits) → Ports (packWidth bits b K h)
  | 0, word, p => word (p.1,()) p.2
  | h+1, word, p => packInputs b K h (fun i => word (p.1,i)) p.2

/-- Each original processor reads its own word after the nesting of parallel copies. -/
theorem copyPorts_packInputs {P : Type} {bits : P → ℕ} (b K h : ℕ)
    (words : PackPorts Unit b K h → Ports bits) (i : PackPorts Unit b K h) :
    FiniteDiagonal.copyPorts b K h (packInputs b K h words) i = words i := by
  induction h with
  | zero => rfl
  | succ h ih => exact ih (fun j => words (i.1,j)) i.2

/-- Reindex the actual live wiring into precisely the team copies of the packed
network. Subsequent substitution can now use its original terminal order. -/
theorem fieldContraction_eq_live [Fintype Edge] (b K h : ℕ) (e : PackPorts Unit b K h ≃ Fin (R+1))
    (pin : Fin d → Bool) :
    fieldContraction G F pin = FiniteDiagonal.live (F := F) (n := n) (r := r) (b := b) (K := K) h
      (fun links => packInputs b K h (fun team proc _ => (G.slot (e team,proc.1) proc.2).read pin links)) := by
  unfold fieldContraction FiniteDiagonal.live
  apply Finset.sum_congr (by ext z; simp)
  intro links _
  rw [Fintype.prod_prod_type]
  simp only [copyPorts_packInputs,FiniteDiagonal.tensorPower]
  exact (e.prod_comp (fun team => ∏ j, FPath.U F (fun i => (G.slot (team,j) i).read pin links))).symm

variable {K Q : Type} [Fintype K] [DecidableEq K] [Fintype Q]

/-- A fixed finite-field validator evaluated on each literal processor word. The
common threshold is independent of the team count, shared wires, and all bit values. -/
theorem eventually_site_value (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (weight : Q → F) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type)
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (FieldStack.clockedMachine input u C weight start) →
      ∀ pin ext int team j, FPath.U F (G.word pin ext int team j) =
        FieldStack.paths C weight (n^u) start (StackCompiler.labeledInput input (G.input pin ext int team j)) := by
  filter_upwards [FieldStack.eventually_prefix_value input u hu clock C weight start] with n compiled
  intro R r t d link inner Edge G hg pin ext int team j
  let word := G.word pin ext int team j
  let raw := G.input pin ext int team j
  let payload := raw.drop G.program.length
  have hl : List.ofFn word = raw := G.read_bits pin ext (fun _ => int) team j
  have heq : raw = G.program ++ payload := by simp [payload,raw,Wiring.input,List.append_assoc]
  have hraw := hl.trans heq
  have hlen : (G.program ++ payload).length = n := by rw [← hraw,List.length_ofFn]
  have hc := compiled payload (by simpa only [← hg] using hlen)
  rw [← hg,← hraw] at hc
  change FPath.U F word = FieldStack.paths C weight (n^u) start (StackCompiler.labeledInput input raw)
  rw [← hl]
  simpa only [FPath.U_eq_paths,List.ofFn_get,List.length_ofFn,List.get_ofFn,Fin.cast_cast,Fin.cast_eq_self] using hc

variable {w : ℕ} {S : Type*}

/-- The native field sum records a factor for each chronological processor event. -/
noncomputable def nativeValue (M : MachineInput w S) (b : Bounds r M.inputSize) (weight : TeamRAM.Event w → F) : F :=
  letI := Fintype.ofFinite (NativePath M b.ticks b.burst b.privateClock)
  ∑ p : NativePath M b.ticks b.burst b.privateClock, (p.val.map weight).prod

/-- Field sum over the independently checked histories, with the actual block boundaries. -/
noncomputable def historyValue (M : MachineInput w S) (b : Bounds r M.inputSize) (place : Placement b w)
    (weight : TeamRAM.Event w → F) : F :=
  letI := Fintype.ofFinite (CheckedHistory M b place)
  ∑ t : CheckedHistory M b place, t.val.weight weight

omit [Fintype F] in
/-- Each path has exactly one checked history and preserves its field product. -/
theorem historyValue_eq_native (M : MachineInput w S) (b : Bounds r M.inputSize)
    (place : Placement b w) (weight : TeamRAM.Event w → F) :
    historyValue M b place weight = nativeValue M b weight := by
  unfold historyValue nativeValue
  apply Finset.sum_equiv (pathEquivHistory M b place).symm (by simp)
  intro t _
  exact t.property.1.weight_eq weight

end FieldTeam

end BorderVNP
end Computability
end OAI

end
