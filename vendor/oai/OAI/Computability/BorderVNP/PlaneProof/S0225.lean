module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0215
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0216
public import OAI.Computability.BorderVNP.PlaneProof.S0209
public import Mathlib.SetTheory.Cardinal.Finite
public import OAI.Computability.BorderVNP.PlaneProof.S0117
public import OAI.Computability.BorderVNP.PlaneProof.S0217
public import OAI.Computability.BorderVNP.PlaneProof.S0098

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorTrace

/-! # The field product of the assembled word evaluator

The fetched program counter identifies the actual routine even when two private
opcodes read identical words and have identical signed outcomes. Recording those
identifiers during the native trace makes field-valued sequence composition exact.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamRAM FieldProcessor
open scoped BigOperators

variable {w p a r k : ℕ} {Q Γ : Type} {m g : ℕ} {F : Type*} [Field F]

/-- A marked event retains the resolved private routine identifier; ordinary
word operations and signs have no identifier. -/
abbrev Mark (a w : ℕ) := Option (Fin a) × TeamRAM.Event w

/-- The routine identifier actually selected by the current register bank. -/
def privateID : TeamOpcode.Exit p r a → Option (Fin a)
  | .call j .. => some j
  | _ => none

/-- Read an exact chronological instruction trace with the fetched private ID
attached to each event. The source machine determines each next PC. -/
def trace (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (mac : TeamOpcode.Macros w a) :
    TeamOpcode.State w p r → List (TeamRAM.Event w) → List (Mark a w)
  | _, [] => []
  | s, e :: es => match (P.fetch pub mac s).advance e.choices e.old with
    | none => []
    | some (z,_) => (privateID (TeamOpcode.prepare P pub s).1,e) :: trace P pub mac z es

/-- Field scalar of the actual selected routine on the true read words and
binary choices, or the ordinary signed field factor of a native operation. -/
noncomputable def value (lib : Fin a → TeamSite.Macro Q Γ m g) (ret : Returns Q Γ F m a) (fuel : ℕ) (x : Mark a w) : F :=
  match x.1 with
  | some j => (returned (lib j) (ret j) fuel x.2).getD 0
  | none => (x.2.sign.value : F)

variable {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w} {mac : TeamOpcode.Macros w a}

/-- Trace attachment commutes with concatenation from the native machine's
actual intermediate control and memory. -/
theorem trace_append {s mem es z mz} (walk : NativePrefix (P.fetch pub mac) s mem es z mz) (rest : List (TeamRAM.Event w)) :
    trace P pub mac s (es++rest) = trace P pub mac s es ++ trace P pub mac z rest := by
  induction walk with
  | nil => rfl
  | cons _ step _ ih => simp only [List.cons_append,trace,step,ih]

/-- The field path product in the assembled program equals the chronological
product of its resolved marks on any native prefix, including a zero private return. -/
theorem trace_value (lib : Fin a → TeamSite.Macro Q Γ m g) (ret : Returns Q Γ F m a) (fuel : ℕ) {s mem es z mz}
    (h : NativePrefix (P.fetch pub (TeamSiteEvents.macros lib fuel)) s mem es z mz) :
    pathProduct P pub lib ret fuel s es = ((trace P pub (TeamSiteEvents.macros lib fuel) s es).map (value lib ret fuel)).prod := by
  induction h with
  | nil => rfl
  | @cons s mem action bits next sg rest z mz _ step _ ih =>
    simp only [pathProduct,foldEvents,trace,step,List.map_cons,List.prod_cons] at ih ⊢
    rw [ih]
    cases tag : (TeamOpcode.prepare P pub s).1 <;> rfl

/-- Forgetting the IDs of a real marked trace recovers every original event. -/
theorem trace_events {s mem es z mz} (h : NativePrefix (P.fetch pub mac) s mem es z mz) :
    (trace P pub mac s es).map Prod.snd = es := by
  induction h with
  | nil => rfl
  | cons _ step _ ih => simp only [trace,step,List.map_cons,ih]

private def burstAction : TeamTranscript.Action (Word w) → Bool
  | .burst .. => true
  | .ordinary .. => false

/-- Whether a real physical event reads a private burst, including length zero. -/
def burst (e : TeamRAM.Event w) : Bool := burstAction e.action

private theorem native_ordinary (a : CallAction w (PrivateRAM.LogConfig w p r)) {x : TeamTranscript.Action (Word w)}
    (ok : (TeamOpcode.nativeAction a).action = some x) : burstAction x = false := by
  cases a with
  | finish z => cases z <;> contradiction
  | reject => contradiction
  | _ => obtain rfl := Option.some.inj ok; rfl

/-- Every actual burst mark has exactly its fetched routine ID. This includes
zero-length private reads, which ordinary charge-based filters would omit. -/
theorem trace_bursts {s mem es z mz} (h : NativePrefix (P.fetch pub mac) s mem es z mz) :
    ∀ x ∈ trace P pub mac s es, x.1.isSome = burst x.2 := by
  induction h with
  | nil => simp [trace]
  | @cons s mem act bs next sg rest z mz action step _ ih =>
    rw [trace,step]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · let e : TeamRAM.Event w := ⟨act,previous mem act,bs,sg⟩
      change (privateID (TeamOpcode.prepare P pub s).1).isSome = burst e
      rw [← TeamOpcode.prepare_action] at action
      cases tag : (TeamOpcode.prepare P pub s).1 with
      | native cb =>
        rw [tag] at action
        exact (native_ordinary (cb.action (TeamOpcode.prepare P pub s).2) action).symm
      | sign b pc =>
        rw [tag] at action
        have eq := Option.some.inj action
        change TeamTranscript.Action.ordinary none = act at eq
        simp only [burst,burstAction,e,← eq,privateID,Option.isSome_none]
      | call j addr len pc =>
        rw [tag] at action
        simp only [TeamOpcode.Exit.action,Instr.action] at action
        split at action <;> try contradiction
        have eq := Option.some.inj action
        simp only [burst,burstAction,e,← eq,privateID,Option.isSome_some]
    · exact ih x hx

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionSenderCount

/-! # Counting histories when the physical sender words are read-only -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM
open scoped Classical

variable {w : ℕ}

/-- A protected origin and exterior region make the acceptance of the sender comparisons
independent of the locally guessed slots. Hence either all fixed-width words return,
one history per word, or the physical source/link comparison rejects them all. -/
theorem senderWords_card {f : BroadcastFrame} (rows : ℕ → Range w) (pub : Arg → Word w)
    (m : Memory w) (frame : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (sep : ∀ i < (directoryFrame pub m 13).val, (rows i).scheduleSeparated (directoryFrame pub m 0) pub m f.teams)
    (peer : ∀ i < (directoryFrame pub m 13).val, (rows i).teamB.val < f.teams)
    (protectedReads : ∀ k < (directoryFrame pub m 13).val,
      (rows k).selected (directoryFrame pub m 0) = some (some .sendData) → ∀ j < (rows k).width.val,
        ∀ i < k, (rows i).protectsCell (directoryFrame pub m 0) ((rows k).source.val+j) ∧
          (rows i).protectsCell (directoryFrame pub m 0) ((rows k).senderAddress pub m j)) :
    let team := directoryFrame pub m 0
    let count := (directoryFrame pub m 13).val
    Nat.card (SenderWords rows pub m) =
      if ∀ i < count, (rows i).senderMatches team pub m then 2 ^ choiceOffset rows team count else 0 := by
  let team := directoryFrame pub m 0
  let count := (directoryFrame pub m 13).val
  let WordBits := Fin (choiceOffset rows team count) → Bool
  have ht : team.val = f.team := by simpa [team,directoryFrame,frameField,readings] using frame.1
  have iffCheck (b : WordBits) (i : ℕ) (hi : i < count) :
      (rows i).senderMatches team pub
        (tableMemory rows team pub m (decodeChoices rows team (List.ofFn b)) i) ↔
        (rows i).senderMatches team pub m :=
    table_senderMatches_stable rows team pub m _ i frame fit ht
      (fun j hj => sep j (hj.trans hi)) (peer i hi) (protectedReads i hi)
  dsimp only
  by_cases ok : ∀ i < count, (rows i).senderMatches team pub m
  · rw [ite_eq_left ok]
    let allWords : WordBits ≃ SenderWords rows pub m := {
      toFun := fun b => ⟨b, fun i hi => (iffCheck b i hi).mpr (ok i hi)⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [← Nat.card_congr allWords, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool]
  · rw [ite_eq_right ok]
    exact Nat.card_eq_zero.mpr (.inl ⟨fun b => ok (fun i hi => (iffCheck b.val i hi).mp (b.property i hi))⟩)

/-- The same all-or-none count on native returning traces of the constructed schedule.
In the passing case every history has positive sign and its private slot assignment is
recorded exactly once by `image_sender_equiv`. -/
theorem image_return_card {l : TableLayout} {row : ℕ → TableRow}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m))
    (al : l.Allocated w) (rowsFit : l.RowsFit w row) (initial : l.recordsMatch row before)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (f : BroadcastFrame) (frame : f.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (teams : f.teams = l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (directory : ∀ i < l.count, (tableRange l m i).directorySeparated (directoryFrame pub m 0) l)
    (sep : ∀ i < l.count, (tableRange l m i).scheduleSeparated (directoryFrame pub m 0) pub m f.teams)
    (sourceFit : ∀ i < l.count, (tableRange l m i).selected (directoryFrame pub m 0) = some (some .sendData) →
      (tableRange l m i).source.val+(tableRange l m i).width.val ≤ 2^w)
    (protectedReads : ∀ k < l.count,
      (tableRange l m k).selected (directoryFrame pub m 0) = some (some .sendData) →
      ∀ j < (tableRange l m k).width.val, ∀ i < k,
        (tableRange l m i).protectsCell (directoryFrame pub m 0) ((tableRange l m k).source.val+j) ∧
        (tableRange l m i).protectsCell (directoryFrame pub m 0) ((tableRange l m k).senderAddress pub m j)) :
    let team := directoryFrame pub m 0
    let rows := tableRange l m
    Nat.card (TableReturn pub macros s m) =
      if ∀ i < l.count, (rows i).senderMatches team pub m then 2 ^ choiceOffset rows team l.count else 0 := by
  obtain ⟨E, _⟩ := image_sender_equiv image al rowsFit initial pub macros s hf loaded f frame fit teams capacity
    directory sep sourceFit
  rw [← Nat.card_congr E]
  have count := image_count image al pub hf loaded
  have inside {i : ℕ} (hi : i < (directoryFrame pub m 13).val) : i < l.count := count ▸ hi
  simpa only [count] using senderWords_card (tableRange l m) pub m frame fit
    (fun i hi => sep i (inside hi))
    (fun _ hi => (ScheduledRange.of_table image al rowsFit initial f teams (inside hi)).second)
    (fun i hi => protectedReads i (inside hi))

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamRowInverse

/-! # Inverting the ordered symbol-row dispatch

A returned execution gives one inner history per ordered pair, in increasing
cursor order. An unowned pair has empty inner history. Every entry records the
prepared state, the branch that ran, and the state passed to the next row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.CellDispatch VPVNP.BurstRAM DiagonalResidueRAM TeamRowPrepare

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Inner execution selected by the owner table and the two decoded symbols. -/
inductive Visit (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (strict diagonal : Code) (q : ℕ) (s : Bank w) (m : Memory w) :
    List (TeamRAM.Event w) → Bank w → Memory w → Prop where
  | skip (miss : readings m (l.ownerBase+q/l.d) ≠ l.teamID) : Visit pub mac l strict diagonal q s m [] s m
  | offDiagonal {es t mt} (owned : readings m (l.ownerBase+q/l.d) = l.teamID)
      (different : q/l.d ≠ q%l.d) (run : Runs pub mac strict s m es t mt) :
      Visit pub mac l strict diagonal q s m es t mt
  | onDiagonal {es t mt} (owned : readings m (l.ownerBase+q/l.d) = l.teamID)
      (equal : q/l.d = q%l.d) (run : Runs pub mac diagonal s m es t mt) :
      Visit pub mac l strict diagonal q s m es t mt

/-- Exact sequence of physical rows, indexed by its intermediate states and trace.
The two dispatch ticks are the owner and diagonal tests for an owned row, or
the owner test and fall-through instruction for an unowned row. -/
inductive ReturnedRows (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) (strict diagonal : Code) :
    ℕ → Bank w → Memory w → List (List (TeamRAM.Event w)) → List (TeamRAM.Event w) →
    Bank w → Memory w → Prop where
  | done {s m} (cursor : readings s 22 = l.d*l.d) (bound : readings s 23 = l.d*l.d) :
      ReturnedRows pub mac l strict diagonal (l.d*l.d) s m [] [tick w] s m
  | row {q s m ps ys a bs b mt c rs gs t mz}
      (inRange : q < l.d*l.d) (prep : Runs pub mac TeamRowPrepare.prepare s m ps a m)
      (ready : ReadyRow l (readings m) q (.ofWords a m))
      (visit : Visit pub mac l strict diagonal q a m ys b mt)
      (bump : Runs pub mac advance b mt bs c mt)
      (tail : ReturnedRows pub mac l strict diagonal (q+1) c mt rs gs t mz) :
      ReturnedRows pub mac l strict diagonal q s m (ys::rs)
        (tick w :: ((ps ++ ((tick w :: tick w :: ys) ++ bs)) ++ gs)) t mz

/-- Number of rows remaining in the chronological history. -/
theorem ReturnedRows.length {l : Layout} {strict diagonal : Code} {q s m rows es t mt}
    (h : ReturnedRows pub mac l strict diagonal q s m rows es t mt) :
    q + rows.length = l.d*l.d := by
  induction h with
  | done => simp
  | row _ _ _ _ _ _ ih => simp only [List.length_cons]; omega

private theorem unsignedTrace {c : Code} {s m es t mt}
    (run : Runs pub mac c s m es t mt) (hu : c.unsigned = true) : TraceOK es [] es.length := by
  have p := run.unsigned_events hu
  exact ⟨rfl,List.flatMap_eq_nil_iff.mpr (fun e he => (p e he).1),fun e he => (p e he).2⟩

/-- Administrative instructions consume no private words. Only the recovered
inner executions contribute to the chronological choice tape. -/
theorem ReturnedRows.choices {l : Layout} {strict diagonal : Code} {q s m rows es t mt}
    (h : ReturnedRows pub mac l strict diagonal q s m rows es t mt) :
    es.flatMap TeamRAM.Event.choices = rows.flatMap (List.flatMap TeamRAM.Event.choices) := by
  induction h with
  | done => simp [tick]
  | row _ prep _ _ bump _ ih =>
    simp [tick,(unsignedTrace prep (by decide)).2.1,(unsignedTrace bump (by decide)).2.1,ih]

/-- All signs are positive exactly when they are positive on every recovered
inner execution. -/
theorem ReturnedRows.signs_iff {l : Layout} {strict diagonal : Code} {q s m rows es t mt}
    (h : ReturnedRows pub mac l strict diagonal q s m rows es t mt) :
    (∀ e ∈ es, e.sign = .plus) ↔ ∀ ys ∈ rows, ∀ e ∈ ys, e.sign = .plus := by
  induction h with
  | done => simp [tick]
  | row _ prep _ _ bump _ ih =>
    simp only [List.mem_cons,List.mem_append,or_imp,forall_and,tick] at *
    grind [unsignedTrace prep (by decide),unsignedTrace bump (by decide),TraceOK]

private theorem ofBounded {c : Code} {s m es t mt budget P} (det : c.deterministic = true)
    (good : BoundedRun pub mac c s m budget P) (run : Runs pub mac c s m es t mt) :
    P (.ofWords t mt) := by
  obtain ⟨_,_,_,first,_,post⟩ := good
  obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic det run
  exact post

private theorem prepare_decode {l : Layout} {s m es t mt q}
    (fit : l.Fits w) (frame : readings pub 0 = l.frame) (fields : l.Fields (readings m))
    (more : q < l.d*l.d) (cur : readings s 22 = q) (bound : readings s 23 = l.d*l.d)
    (run : Runs pub mac TeamRowPrepare.prepare s m es t mt) :
    mt = m ∧ ReadyRow l (readings m) q (.ofWords t mt) := by
  have ready := ofBounded (by decide) (run_prepare pub mac l s m q fit frame fields more cur bound) run
  exact ⟨funext fun j => Fin.ext (congrFun ready.mem j),ready⟩

private theorem owner_guard {l : Layout} {s : Bank w} {m : Memory w} {q}
    (ready : ReadyRow l (readings m) q (.ofWords s m)) :
    s 46 = s 47 ↔ readings m (l.ownerBase+q/l.d) = l.teamID := by
  rw [Fin.ext_iff,show (s 46).val = _ from ready.owner,show (s 47).val = _ from ready.team]

private theorem symbols_guard {l : Layout} {s : Bank w} {m : Memory w} {q}
    (ready : ReadyRow l (readings m) q (.ofWords s m)) : s 48 = s 49 ↔ q/l.d = q%l.d := by
  rw [Fin.ext_iff,show (s 48).val = _ from ready.left,show (s 49).val = _ from ready.right]

private theorem select_decode {l : Layout} {strict diagonal : Code} {s m q es t mt}
    (ready : ReadyRow l (readings m) q (.ofWords s m))
    (run : Runs pub mac (select strict diagonal) s m es t mt) :
    ∃ ys, es = tick w :: tick w :: ys ∧ Visit pub mac l strict diagonal q s m ys t mt := by
  obtain ⟨fs,rfl,h⟩ := eq_split run
  have owner := owner_guard ready
  have symbols := symbols_guard ready
  by_cases owned : readings m (l.ownerBase+q/l.d) = l.teamID
  · rw [ite_eq_left (owner.mpr owned)] at h
    obtain ⟨ys,rfl,hr⟩ := eq_split h
    by_cases same : q/l.d = q%l.d
    · rw [ite_eq_left (symbols.mpr same)] at hr
      exact ⟨ys,rfl,.onDiagonal owned same hr⟩
    · rw [ite_eq_right (symbols.not.mpr same)] at hr
      exact ⟨ys,rfl,.offDiagonal owned same hr⟩
  · rw [ite_eq_right (owner.not.mpr owned)] at h
    have nop : Runs pub mac .nop s m [tick w] s m := Runs.localStep m rfl rfl
    obtain ⟨rfl,rfl,rfl⟩ := nop.unique_of_deterministic rfl h
    exact ⟨[],rfl,.skip owned⟩

private theorem advance_decode {q : ℕ} {s m es t mt} (cur : readings s 22 = q)
    (fit : q+1 < 2^w) (run : Runs pub mac advance s m es t mt) :
    readings t 22 = q+1 ∧ t 23 = s 23 ∧ mt = m := by
  let a : Bank w := Function.update s 59 1
  let b : Bank w := Function.update a 22 (a 22 + a 59)
  have r : Runs pub mac advance s m ([tick w] ++ [tick w]) b m :=
    (Runs.localStep (c := .constant 59 1) m rfl rfl).seq (Runs.localStep (c := .binary .add 22 22 59) m rfl rfl)
  obtain ⟨rfl,rfl,rfl⟩ := r.unique_of_deterministic (by decide) run
  have one : (1 : Word w).val = 1 := word_val w 1 (by omega)
  have cap : (s 22).val + (1 : Word w).val < 2^w := by simpa only [← cur,one,readings] using fit
  have hw : 0 < w := by by_contra! he; have hw := Nat.eq_zero_of_le_zero he; subst w; simp at fit
  simp (config := {decide := true}) [b,a,readings,Fin.val_add_eq_of_add_lt cap,hw,←cur]

/-- A reachable input memory supplies the public frame, and a row's actual
branch preserves reachability. The two protected outer registers are checked
directly on each inserted program. -/
structure ScanFrame (l : Layout) (strict diagonal : Code) (reachable : Memory w → Prop)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) : Prop where
  fields : ∀ m, reachable m → l.Fields (readings m)
  strictCursor : strict.keeps 22 = true
  strictBound : strict.keeps 23 = true
  diagonalCursor : diagonal.keeps 22 = true
  diagonalBound : diagonal.keeps 23 = true
  visit : ∀ {q s m es t mt}, q < l.d*l.d → reachable m →
    ReadyRow l (readings m) q (.ofWords s m) → Visit pub mac l strict diagonal q s m es t mt → reachable mt

private theorem visit_regs {l : Layout} {strict diagonal : Code} {reachable : Memory w → Prop}
    (F : ScanFrame l strict diagonal reachable pub mac) {s m q es t mt}
    (ready : ReadyRow l (readings m) q (.ofWords s m)) (visit : Visit pub mac l strict diagonal q s m es t mt) :
    readings t 22 = q ∧ readings t 23 = l.d*l.d := by
  cases visit with
  | skip => exact ⟨ready.cursor,ready.bound⟩
  | offDiagonal _ _ run =>
    exact ⟨(congrArg Fin.val (run.keepsReg F.strictCursor)).trans ready.cursor,
      (congrArg Fin.val (run.keepsReg F.strictBound)).trans ready.bound⟩
  | onDiagonal _ _ run =>
    exact ⟨(congrArg Fin.val (run.keepsReg F.diagonalCursor)).trans ready.cursor,
      (congrArg Fin.val (run.keepsReg F.diagonalBound)).trans ready.bound⟩

private theorem loop_decode_indexed {l : Layout} {strict diagonal : Code}
    (I : ℕ → Word w → Memory w → Prop) (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    (fields : ∀ {q v m}, I q v m → l.Fields (readings m))
    (step : ∀ {q a ma ys b mb}, q < l.d*l.d → I q (a 7) ma →
      ReadyRow l (readings ma) q (.ofWords a ma) → Visit pub mac l strict diagonal q a ma ys b mb → Next l I q b mb)
    {k q : ℕ} {s m es t mt} (hlen : q+k = l.d*l.d) (hm : I q (s 7) m)
    (cur : readings s 22 = q) (bound : readings s 23 = l.d*l.d)
    (run : Runs pub mac (.whileLt 22 23 (body strict diagonal)) s m es t mt) :
    ∃ rows, ReturnedRows pub mac l strict diagonal q s m rows es t mt ∧
      I (l.d*l.d) (t 7) mt ∧ readings t 22 = l.d*l.d ∧ readings t 23 = l.d*l.d := by
  induction k generalizing q s m es with
  | zero =>
    simp only [Nat.add_zero] at hlen
    obtain ⟨rfl,rfl,rfl⟩ := while_last run (by change ¬readings s 22 < readings s 23; omega)
    subst q
    exact ⟨[],.done cur bound,hm,cur,bound⟩
  | succ k ih =>
    have more : q < l.d*l.d := by omega
    obtain ⟨gs,u,mu,fs,rfl,row,tail⟩ := while_next run (by change readings s 22 < readings s 23; omega)
    obtain ⟨ps,a,ma,ys,rfl,prep,finish⟩ := seq_split row
    obtain ⟨rfl,ready⟩ := prepare_decode fit frame (fields hm) more cur bound prep
    obtain ⟨ys,b,mb,bs,rfl,dispatch,bump⟩ := seq_split finish
    obtain ⟨inner,rfl,visit⟩ := select_decode ready dispatch
    obtain ⟨next,cursor,limit⟩ := step more (prep.keepsReg prepare_keeps ▸ hm) ready visit
    obtain ⟨inc,stable,rfl⟩ := advance_decode cursor ((Nat.succ_le_of_lt more).trans_lt fit.square) bump
    obtain ⟨rs,ht,hm',hc,hb⟩ := ih (by omega) (bump.keepsReg (k := 7) (by decide) ▸ next) inc
      ((congrArg Fin.val stable).trans limit) tail
    exact ⟨inner::rs,.row more prep ready visit bump ht,hm',hc,hb⟩

/-- Invert the complete scan while following a prefix invariant on the actual
row ordinal, vertex cursor, and memory. Only the currently visited row needs
to preserve the invariant, and its two outer register values are verified on
that return. -/
theorem scan_decode_indexed {l : Layout} {strict diagonal : Code}
    (I : ℕ → Word w → Memory w → Prop) (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    (fields : ∀ {q v m}, I q v m → l.Fields (readings m))
    (step : ∀ {q a ma ys b mb}, q < l.d*l.d → I q (a 7) ma →
      ReadyRow l (readings ma) q (.ofWords a ma) → Visit pub mac l strict diagonal q a ma ys b mb → Next l I q b mb)
    {s m es t mt} (hm : I 0 (s 7) m) (run : Runs pub mac (scan strict diagonal) s m es t mt) :
    ∃ init a rows rest, es = init ++ rest ∧ Runs pub mac TeamRowPrepare.setup s m init a m ∧
      ReturnedRows pub mac l strict diagonal 0 a m rows rest t mt ∧
      I (l.d*l.d) (t 7) mt ∧ readings t 22 = l.d*l.d ∧ readings t 23 = l.d*l.d := by
  obtain ⟨init,a,ma,rest,rfl,start,loop⟩ := seq_split run
  obtain ⟨cur,bound,mem⟩ := ofBounded (by decide) (run_setup pub mac l s m fit frame (fields hm)) start
  have same : ma = m := funext fun j => Fin.ext (congrFun mem j)
  subst ma
  obtain ⟨rows,hr,hf,hc,hb⟩ := loop_decode_indexed I fit frame fields step (Nat.zero_add _)
    (start.keepsReg setup_keeps ▸ hm) cur bound loop
  exact ⟨init,a,rows,rest,rfl,start,hr,hf,hc,hb⟩

/-- Inversion with a memory-only invariant and protected outer registers. -/
theorem scan_decode {l : Layout} {strict diagonal : Code} {reachable : Memory w → Prop}
    (F : ScanFrame l strict diagonal reachable pub mac) (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    {s m es t mt} (hm : reachable m) (run : Runs pub mac (scan strict diagonal) s m es t mt) :
    ∃ init a rows rest, es = init ++ rest ∧ Runs pub mac TeamRowPrepare.setup s m init a m ∧
      ReturnedRows pub mac l strict diagonal 0 a m rows rest t mt ∧
      reachable mt ∧ readings t 22 = l.d*l.d ∧ readings t 23 = l.d*l.d :=
  scan_decode_indexed (fun _ _ m => reachable m) fit frame (fun h => F.fields _ h)
    (fun hq h ready visit => ⟨F.visit hq h ready visit,visit_regs F ready visit⟩) hm run

private theorem Visit.run {l : Layout} {strict diagonal : Code} {q s m es t mt}
    (h : Visit pub mac l strict diagonal q s m es t mt) (ready : ReadyRow l (readings m) q (.ofWords s m)) :
    Runs pub mac (select strict diagonal) s m (tick w :: tick w :: es) t mt := by
  apply Runs.ifEq
  cases h with
  | skip miss =>
    rw [ite_eq_right ((owner_guard ready).not.mpr miss)]
    exact Runs.localStep _ rfl rfl
  | offDiagonal owned different run =>
    rw [ite_eq_left ((owner_guard ready).mpr owned)]
    apply Runs.ifEq
    simpa only [ite_eq_right ((symbols_guard ready).not.mpr different)] using run
  | onDiagonal owned equal run =>
    rw [ite_eq_left ((owner_guard ready).mpr owned)]
    apply Runs.ifEq
    simpa only [ite_eq_left ((symbols_guard ready).mpr equal)] using run

/-- Replay the recovered history, with its exact native events and return state. -/
theorem ReturnedRows.runs {l : Layout} {strict diagonal : Code} {q s m rows es t mt}
    (h : ReturnedRows pub mac l strict diagonal q s m rows es t mt) :
    Runs pub mac (.whileLt 22 23 (body strict diagonal)) s m es t mt := by
  induction h with
  | done cur bound =>
    apply Runs.whileDone
    change ¬ readings _ 22 < readings _ 23
    rw [cur,bound]
    exact Nat.lt_irrefl _
  | row inRange prep ready visit bump _ ih =>
    have cur := (congrArg Fin.val (prep.keepsReg (k := 22) (by decide))).symm.trans ready.cursor
    have bound := (congrArg Fin.val (prep.keepsReg (k := 23) (by decide))).symm.trans ready.bound
    refine Runs.whileStep ?_ (prep.seq ((visit.run ready).seq bump)) ih
    change readings _ 22 < readings _ 23
    simpa only [readings,cur,bound] using inRange

/-- Exact event histories of the native team scan are exactly the histories
formed by its fixed setup and the ordered, owner-checked row executions. -/
theorem scan_iff_returnedRows {l : Layout} {strict diagonal : Code} {reachable : Memory w → Prop}
    (F : ScanFrame l strict diagonal reachable pub mac) (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    {s m es t mt} (hm : reachable m) :
    Runs pub mac (scan strict diagonal) s m es t mt ↔
      ∃ init a rows rest, es = init ++ rest ∧ Runs pub mac TeamRowPrepare.setup s m init a m ∧
        ReturnedRows pub mac l strict diagonal 0 a m rows rest t mt := by
  constructor
  · intro run
    obtain ⟨init,a,rows,rest,eqn,start,hr,_,_,_⟩ := scan_decode F fit frame hm run
    exact ⟨init,a,rows,rest,eqn,start,hr⟩
  · rintro ⟨_,_,_,_,rfl,start,hr⟩
    exact start.seq hr.runs

/-- A semantic history obtained from the returning roles. Its state boundaries
are the vertex-directory cursor and the entire shared memory, including every
scatter image. -/
inductive DecodedRows (step : ℕ → Word w → Memory w → List Bool → Word w → Memory w → Prop)
    (count : ℕ) : ℕ → Word w → Memory w → List (List Bool) → Word w → Memory w → Prop where
  | done {v m} : DecodedRows step count count v m [] v m
  | row {q v m bs u mu rows z mz} (decoded : step q v m bs u mu)
      (tail : DecodedRows step count (q+1) u mu rows z mz) :
      DecodedRows step count q v m (bs::rows) z mz

private theorem decode_history {l : Layout} {strict diagonal : Code} {q s m rows es t mt}
    (h : ReturnedRows pub mac l strict diagonal q s m rows es t mt)
    (I : ℕ → Word w → Memory w → Prop)
    (step : ℕ → Word w → Memory w → List Bool → Word w → Memory w → Prop)
    (decode : ∀ {k a ma ys b mb}, k < l.d*l.d → I k (a 7) ma →
      ReadyRow l (readings ma) k (.ofWords a ma) →
      Visit pub mac l strict diagonal k a ma ys b mb →
      step k (a 7) ma (ys.flatMap TeamRAM.Event.choices) (b 7) mb ∧ I (k+1) (b 7) mb ∧
        ∀ e ∈ ys, e.sign = .plus)
    (start : I q (s 7) m) :
    DecodedRows step (l.d*l.d) q (s 7) m (rows.map (List.flatMap TeamRAM.Event.choices)) (t 7) mt ∧
      I (l.d*l.d) (t 7) mt ∧ ∀ ys ∈ rows, ∀ e ∈ ys, e.sign = .plus := by
  induction h with
  | done => exact ⟨.done,start,by simp⟩
  | row inRange prep ready visit bump _ ih =>
    have prepared := prep.keepsReg prepare_keeps
    have advanced := bump.keepsReg (k := 7) (by decide)
    obtain ⟨sem,post,sgn⟩ := decode inRange (prepared ▸ start) ready visit
    obtain ⟨rest,done,sgns⟩ := ih (advanced ▸ post)
    refine ⟨.row (prepared ▸ sem) (advanced ▸ rest),done,?_⟩
    simpa only [List.forall_mem_cons] using And.intro sgn sgns

/-- Branch-specific semantic inversions compose along an actual returned scan.
Its recovered private words concatenate in order, all signs are positive, and
the semantic final state retains the returned vertex cursor and complete memory. -/
theorem scan_interpret {l : Layout} {strict diagonal : Code} {reachable : Memory w → Prop}
    (F : ScanFrame l strict diagonal reachable pub mac) (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    (I : ℕ → Word w → Memory w → Prop)
    (step : ℕ → Word w → Memory w → List Bool → Word w → Memory w → Prop)
    (decode : ∀ {q a ma ys b mb}, q < l.d*l.d → I q (a 7) ma →
      ReadyRow l (readings ma) q (.ofWords a ma) →
      Visit pub mac l strict diagonal q a ma ys b mb →
      step q (a 7) ma (ys.flatMap TeamRAM.Event.choices) (b 7) mb ∧ I (q+1) (b 7) mb ∧
        ∀ e ∈ ys, e.sign = .plus)
    {s m es t mt} (hm : reachable m) (hi : I 0 (s 7) m)
    (run : Runs pub mac (scan strict diagonal) s m es t mt) :
    ∃ words : List (List Bool), words.length = l.d*l.d ∧
      DecodedRows step (l.d*l.d) 0 (s 7) m words (t 7) mt ∧
      TraceOK es words.flatten es.length ∧ I (l.d*l.d) (t 7) mt := by
  obtain ⟨init,a,rows,rest,rfl,first,hr,_,_,_⟩ := scan_decode F fit frame hm run
  have keep := first.keepsReg setup_keeps
  obtain ⟨sem,done,sgns⟩ := decode_history hr I step decode (keep ▸ hi)
  have startTrace := unsignedTrace first (by decide)
  have restTrace : TraceOK rest (rows.flatMap (List.flatMap TeamRAM.Event.choices)) rest.length :=
    ⟨rfl,hr.choices,hr.signs_iff.mpr sgns⟩
  refine ⟨_,by simpa using hr.length,keep ▸ sem,?_,done⟩
  simpa only [List.nil_append,List.length_append,← List.flatMap_def] using startTrace.append restTrace

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalNativeBranches

/-! # Counting the complete tuple of native team traces

Each team contributes one accepting RAM trace on its true mutable memory.
The decoder acts on individual tuples of such traces. It preserves the actual
products of field outputs and counts the unit separately from the weighted
expansion terms, without comparing aggregate values as an input hypothesis.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP TeamContraction Routing FieldTeam Diagonal
open scoped BigOperators Classical

variable {F : Type*} [Field F] {R r w : ℕ} {S : Type*}

/-- One accepted chronological native RAM path per physical team. -/
abbrev NativeTuple (M : Fin (R+1) → MachineInput w S) (b : ∀ u, Bounds r (M u).inputSize) :=
  ∀ u, NativePath (M u) (b u).ticks (b u).burst (b u).privateClock

/-- Multiply the field outputs of the actual team traces. A team's output may
depend on its entire chronological run, including the private routine selected at each step. -/
noncomputable def tuplePathWeight {M : Fin (R+1) → MachineInput w S} {b : ∀ u, Bounds r (M u).inputSize}
    (weight : ∀ u, NativePath (M u) (b u).ticks (b u).burst (b u).privateClock → F)
    (p : NativeTuple M b) : F := ∏ u : Fin (R+1), weight u (p u)

/-- Specialization to field outputs obtained by multiplying weights attached to
individual events. -/
noncomputable def tupleWeight {M : Fin (R+1) → MachineInput w S} {b : ∀ u, Bounds r (M u).inputSize}
    (weight : Fin (R+1) → TeamRAM.Event w → F) (p : NativeTuple M b) : F :=
  tuplePathWeight (M := M) (b := b) (fun u trace => (trace.val.map (weight u)).prod) p

/-- The finite native trace enumeration used in the individual team sum. -/
noncomputable scoped instance nativeTraceFintype (M : MachineInput w S) (ticks burst privateClock : ℕ) :
    Fintype (NativePath M ticks burst privateClock) := Fintype.ofFinite _

/-- The independently summed native teams enumerate one tuple of accepting runs. -/
theorem prod_nativeValue (M : Fin (R+1) → MachineInput w S) (b : ∀ u, Bounds r (M u).inputSize)
    (weight : Fin (R+1) → TeamRAM.Event w → F) :
    (∏ u, FieldTeam.nativeValue (M u) (b u) (weight u)) = ∑ p, tupleWeight (M := M) (b := b) weight p := by
  exact Fintype.prod_sum (fun u (p : NativePath (M u) (b u).ticks (b u).burst (b u).privateClock) =>
    (p.val.map (weight u)).prod)

variable [Fintype F] {t d link inner n : ℕ} {Edge : Type} [Fintype Edge]
  (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)

/-- Weight-preserving decoding of individual accepted native tuples evaluates the
whole live contraction. The decoder ignores zero-output runs, can depend on the
exterior assignment, and must distinguish all contributing expansion terms. -/
theorem field_contraction_eq_one_add_paths {ι : Type*} [Fintype ι]
    (M : (Exterior R r link → Bool) → Fin (R+1) → MachineInput w S)
    (bnd : ∀ ext u, Bounds r (M ext u).inputSize)
    (weight : ∀ ext u, NativePath (M ext u) (bnd ext u).ticks (bnd ext u).burst (bnd ext u).privateClock → F)
    (localNative : ∀ ext u, fieldValue G F pin ext u = ∑ trace, weight ext u trace)
    (hw : 0 < w) (layout : ι → WireLayout (R+1) r link)
    (banks : ∀ i ext, WireSnapshots G pin ext (layout i) w)
    (fixed : ι → Block (R+1)) (header : ∀ i, Fin (layout i).header → Bool)
    (high payload : ι → Fin (R+1) → Fin (R+1) → ℕ → Bool) (value : ι → F)
    (decode : ∀ ext, {p : NativeTuple (M ext) (bnd ext) // tuplePathWeight (M := M ext) (b := bnd ext) (weight ext) p ≠ 0} ≃
      {tag : Option ι // branchPasses layout banks fixed header high payload ext tag ∧ branchWeight value tag ≠ 0})
    (output : ∀ ext p, tuplePathWeight (M := M ext) (b := bnd ext) (weight ext) p.val =
      branchWeight value (decode ext p).val) :
    fieldContraction G F pin = 1 + ∑ i, value i := by
  rw [fieldContraction_eq]
  refine (Finset.sum_congr rfl ?_).trans (sum_branches hw layout banks fixed header high payload value)
  intro ext _
  have expanded : (∏ u, fieldValue G F pin ext u) = ∑ p, tuplePathWeight (M := M ext) (b := bnd ext) (weight ext) p :=
    (Finset.prod_congr rfl fun u _ => localNative ext u).trans (Fintype.prod_sum (weight ext))
  exact expanded.trans (sum_of_branch_decode _ _ _ (decode ext) (output ext))

/-- The event-product and checked-history version of the native branch count. -/
theorem field_contraction_eq_one_add {ι : Type*} [Fintype ι]
    (M : (Exterior R r link → Bool) → Fin (R+1) → MachineInput w S)
    (bnd : ∀ ext u, Bounds r (M ext u).inputSize) (place : ∀ ext u, Placement (bnd ext u) w)
    (weight : (Exterior R r link → Bool) → Fin (R+1) → TeamRAM.Event w → F)
    (localHistories : ∀ ext u, fieldValue G F pin ext u =
      FieldTeam.historyValue (M ext u) (bnd ext u) (place ext u) (weight ext u))
    (hw : 0 < w) (layout : ι → WireLayout (R+1) r link)
    (banks : ∀ i ext, WireSnapshots G pin ext (layout i) w)
    (fixed : ι → Block (R+1)) (header : ∀ i, Fin (layout i).header → Bool)
    (high payload : ι → Fin (R+1) → Fin (R+1) → ℕ → Bool) (value : ι → F)
    (decode : ∀ ext, {p : NativeTuple (M ext) (bnd ext) // tupleWeight (M := M ext) (b := bnd ext) (weight ext) p ≠ 0} ≃
      {tag : Option ι // branchPasses layout banks fixed header high payload ext tag ∧ branchWeight value tag ≠ 0})
    (output : ∀ ext p, tupleWeight (M := M ext) (b := bnd ext) (weight ext) p.val =
      branchWeight value (decode ext p).val) :
    fieldContraction G F pin = 1 + ∑ i, value i := by
  apply field_contraction_eq_one_add_paths G pin M bnd
    (fun ext u p => (p.val.map (weight ext u)).prod) _ hw layout banks fixed header high payload value decode output
  intro ext u
  exact (localHistories ext u).trans (FieldTeam.historyValue_eq_native ..)

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelCommonTeams

/-! # The same physical label and demand at all teams

The native chooser and interval pass read each team's own local RAM. Equal original
traffic and public cell numbering give the same chosen label and incoming width in
every returned memory, even with relocated sparse rows and different dummy endpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open VPVNP.BurstRAM RoutingISA RoutingISA.LocalRow Crossing Physical MeanChoice LabelIndex Finset
open scoped BigOperators Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell] {A : Type*} [Fintype A]
variable (N : Network D P bits) (cell : N.Site → Cell) (recv : A → Cell) (width : A → ℕ)

/-- Read back the mathematical label and total incoming original delivery width from
one actual pair of output arrays. Empty inserted rows and zero-width originals contribute zero. -/
theorem DirectoryWords.network {dir : LabelIndex.Layout} {before after : ℕ → ℕ} {ep : Endpoints dir before}
    {z lab : ℕ} (out : DirectoryWords dir before ep z lab after) (cells : Cell ≃ Fin dir.cells)
    {edges : N.CrossingEdge cell ↪ Fin dir.cableCount} {data : A ↪ Fin dir.deliveryCount}
    (place : RowPlacement (networkRows N cell recv width) (fromTables dir before ep) cells (edges.sumMap data))
    (c : Cell) :
    after (lab+(cells c).val) = (meanPackedCodes N cell recv width ((List.finRange dir.cells).map cells.symm) z c).val ∧
    after (dir.data+(cells c).val) = ∑ j, if recv j=c then width j else 0 := by
  refine ⟨?_,?_⟩
  · rw [out.labels,tableCodes_eq_meanPackedCodes N cell recv width dir before ep cells place]
    simp
  · rw [out.demands]
    symm
    apply Fintype.sum_of_injective data data.injective
    · intro j miss
      have unused := place.unused (.inr j) (by
        rintro ⟨e|a,eq⟩
        · contradiction
        · exact miss ⟨a,Sum.inr.inj eq⟩)
      change (deliveryAt dir before j.val).2 = 0 at unused
      simp [unused]
    · intro a
      have row := place.live (.inr a)
      change rowEquivalent (.delivery ⟨(deliveryAt dir before (data a).val).1,_⟩ (deliveryAt dir before (data a).val).2)
        (.delivery (cells (recv a)) (width a)) at row
      rcases row with eq | ⟨left,right⟩
      · obtain ⟨loc,sz⟩ := Traffic.delivery.inj eq
        have key := congrArg Fin.val loc
        change (deliveryAt dir before (data a).val).1 = (cells (recv a)).val at key
        have same : (cells (recv a)).val=(cells c).val ↔ recv a=c := ⟨fun h => cells.injective (Fin.ext h),fun h => h ▸ rfl⟩
        simp only [key,sz,same]
      · change (deliveryAt dir before (data a).val).2 = 0 at left
        change width a = 0 at right
        simp [left,right]

/-- Identical results of the actual two-stage assembly on arbitrary teams that share
one original packed network, delivery placement and ascending public cell order. -/
theorem common_selected_words {T : Type*} {w : ℕ} (pub : T → Arg → Word w) (mac : T → TeamOpcode.Macros w 8)
    (bank : T → Bank w) (mem selected : T → Memory w) (events : T → List (TeamRAM.Event w)) (post : T → Bank w)
    (run : ∀ t, Runs (pub t) (mac t) (.seq LabelIndex.directoryProgram NativeIntervals.prepare)
      (bank t) (mem t) (events t) (post t) (selected t))
    (fit : ∀ t, LabelPrefixFits (pub t 0).val w (readings (mem t))) (z : ℕ) (order : List Cell) :
    let dir := fun t => LabelIndex.layout (pub t 0).val (readings (mem t))
    let lab := fun t => readings (mem t) ((pub t 0).val+48)
    ∀ (cells : ∀ t, Cell ≃ Fin (dir t).cells) (edges : ∀ t, N.CrossingEdge cell ↪ Fin (dir t).cableCount)
      (data : ∀ t, A ↪ Fin (dir t).deliveryCount),
      (∀ t, RowPlacement (networkRows N cell recv width) (fromTables (dir t) (readings (mem t)) (fit t).endpoints)
        (cells t) ((edges t).sumMap (data t))) →
      (∀ t, (List.finRange (dir t).cells).map (cells t).symm = order) →
      (∀ t, (dir t).labels-1 = z) → (∀ t, (dir t).data+(dir t).cells ≤ readings (mem t) ((pub t 0).val+57)) →
      ∀ t u c, readings (selected t) (lab t+(cells t c).val) = readings (selected u) (lab u+(cells u c).val) ∧
        readings (selected t) ((dir t).data+(cells t c).val) = readings (selected u) ((dir u).data+(cells u c).val) := by
  intro dir lab cells edges data placement ascending symbols room t u c
  have one (i : T) := (labelDirectoryWords_of_run (pub i) (mac i) (bank i) (mem i) (run i) (fit i) (room i)).network
    N cell recv width (cells i) (placement i) c
  have get (i : T) : readings (selected i) (lab i+(cells i c).val) = (meanPackedCodes N cell recv width order z c).val ∧
      readings (selected i) ((dir i).data+(cells i c).val) = ∑ j, if recv j=c then width j else 0 := by
    have h := one i
    change readings (selected i) (lab i+(cells i c).val) =
      (meanPackedCodes N cell recv width ((List.finRange (dir i).cells).map (cells i).symm) ((dir i).labels-1) c).val ∧ _ at h
    rwa [ascending,symbols] at h
  exact ⟨(get t).1.trans (get u).1.symm,(get t).2.trans (get u).2.symm⟩

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end
