module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0094
public import OAI.Computability.BorderVNP.PlaneProof.S0087
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0086
public import OAI.Computability.BorderVNP.PlaneProof.S0095

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TransmissionBit

/-! # Actual word reads and writes for each transmission bit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- Addressed update at the current offset within a destination interval. -/
def write (s : Bank w) (m : Memory w) (dest : Reg) (bit : Word w) : Memory w :=
  Function.update m (s dest + s 16).val bit

/-- One returning bit handler preserves all the per-range directory and loop registers. -/
def sameRange (s t : Bank w) : Prop := ∀ i : Reg, i.val ≤ 16 → t i = s i

/-- Chronological trace costs add under sequential composition. -/
theorem cost_append (es fs : List (TeamRAM.Event w)) :
    traceCost (es ++ fs) = traceCost es + traceCost fs := VPVNP.RAMBuckets.cost_append ..

/-- The local shared branch makes exactly one binary choice, and its two stores use the
same chosen word. This also handles coinciding destination addresses. -/
theorem localShared_runs (s : Bank w) (m : Memory w) (b : Bool) :
    let v := if b then s 1 else s 2
    ∃ es t, Runs pub macros localShared s m es t (write s (write s m 13 v) 14 v) ∧
      traceCost es = 6 ∧ es.flatMap TeamRAM.Event.choices = [b] ∧ sameRange s t := by
  let z := effect b s m localShared
  have run := effect_runs pub macros b s m localShared (by decide)
  refine ⟨z.trace, z.bank, ?_, ?_, ?_, ?_⟩
  · cases b <;> simpa [z, localShared, writeBit, write, Code.block, effect, BinaryOp.eval,
      Function.update] using run
  · cases b <;> rfl
  · cases b <;> rfl
  · intro i hi
    have h17 : i ≠ 17 := by intro e; subst i; omega
    have h19 : i ≠ 19 := by intro e; subst i; omega
    cases b <;> simp [z, localShared, writeBit, Code.block, effect, h17, h19]

/-- A local delivery copies the real source bit at the current offset, and consumes no
private choices. -/
theorem localData_runs (s : Bank w) (m : Memory w) :
    ∃ es t, Runs pub macros localData s m es t (write s m 14 (m (s 12 + s 16).val)) ∧
      traceCost es = 4 ∧ es.flatMap TeamRAM.Event.choices = [] ∧ sameRange s t := by
  let z := effect false s m localData
  have run := effect_runs pub macros false s m localData (by decide)
  refine ⟨z.trace, z.bank, ?_, rfl, rfl, ?_⟩
  · simpa [z, localData, sourceBit, writeBit, write, Code.block, effect, BinaryOp.eval,
      Function.update] using run
  · intro i hi
    have h17 : i ≠ 17 := by intro e; subst i; omega
    have h19 : i ≠ 19 := by intro e; subst i; omega
    simp [z, localData, sourceBit, writeBit, effect, h17, h19]

/-- Extract the native address computed by the read-only endpoint code. -/
def endpointNat (peer : Reg) (pub : Arg → Word w) (s : Bank w) (m : Memory w) : ℕ :=
  (endpoint peer).evalNat (readings pub) (readings m) (readings s) 48

/-- The recipient loads the actual physical word at the endpoint address and copies it
to the offset inside its own destination. -/
theorem receive_runs (peer dest : Reg) (hd : dest.val ≤ 16) (s : Bank w) (m : Memory w)
    (safe : (endpoint peer).safeReadOnly w (readings pub) (readings m) (readings s)) :
    ∃ es t, Runs pub macros (receive peer dest) s m es t
        (write s m dest (m (endpointNat peer pub s m))) ∧
      traceCost es ≤ (endpoint peer).slots + 3 ∧ sameRange s t := by
  obtain ⟨es,a,ra,cost,values⟩ := (endpoint peer).runReadOnly pub macros m s safe
  have low : sameRange s a := by
    intro i hi
    apply Fin.ext
    exact (congrFun values i).trans ((endpoint peer).evalNat_protected _ _ _
      (lo := 30) (by rfl) i (by omega))
  have at48 : (a 48).val = endpointNat peer pub s m := congrFun values 48
  let tail : Code := .seq (.load 19 48) (writeBit dest)
  let z := effect false a m tail
  have rr := effect_runs pub macros false a m tail (by
    simp only [tail, writeBit, DiagonalResidueRAM.straight, Bool.true_and]; rfl)
  have hm : z.mem = write s m dest (m (endpointNat peer pub s m)) := by
    have hdest : dest ≠ 19 := by intro he; subst dest; omega
    simp only [z, tail, writeBit, effect, Function.update, BinaryOp.eval, write]
    simp [hdest, at48, low dest hd, low 16 (by decide)]
  refine ⟨es ++ z.trace,z.bank,hm ▸ Runs.seq ra rr,?_,?_⟩
  · rw [cost_append]
    exact Nat.add_le_add_right cost 3
  · intro i hi
    have h17 : i ≠ 17 := by intro e; subst i; omega
    have h19 : i ≠ 19 := by intro e; subst i; omega
    simpa [z, tail, writeBit, effect, h17, h19] using low i hi

/-- A remote data origin can return exactly when the link bit equals the word at the
actual source address. No write is made by the sender. -/
theorem send_runs_iff (s : Bank w) (m : Memory w)
    (safe : (endpoint 10).safeReadOnly w (readings pub) (readings m) (readings s)) :
    (∃ es t, Runs pub macros send s m es t m) ↔
      m (s 12 + s 16).val = m (endpointNat 10 pub s m) := by
  obtain ⟨es,a,ra,_,values⟩ := (endpoint 10).runReadOnly pub macros m s safe
  have low : sameRange s a := by
    intro i hi
    apply Fin.ext
    exact (congrFun values i).trans ((endpoint 10).evalNat_protected _ _ _
      (lo := 30) (by decide) i (by omega))
  have at48 : (a 48).val = endpointNat 10 pub s m := congrFun values 48
  let l := Function.update a 20 (m (a 48).val)
  let f := effect false l m sourceBit
  have r₁ := Runs.load pub macros 20 48 a m
  have r₂ := effect_runs pub macros false l m sourceBit (by decide)
  have v₁ : f.bank 19 = m (s 12 + s 16).val := by
    simp [f,l,sourceBit,effect,BinaryOp.eval, low 12 (by decide),low 16 (by decide)]
  have v₂ : f.bank 20 = m (endpointNat 10 pub s m) := by simp [f,l,sourceBit,effect,at48]
  constructor
  · rintro ⟨_,_,h⟩
    suffices weak : ∀ {es t mt}, Runs pub macros send s m es t mt →
        m (s 12+s 16).val = m (endpointNat 10 pub s m) from weak h
    intro es t mt h
    change Runs _ _ (.seq (endpoint 10) (.seq (.load 20 48)
      (.seq sourceBit (.ifEq 19 20 .nop .reject)))) _ _ _ _ _ at h
    cases h with
    | atom hc => cases hc
    | seq raddr tail =>
      obtain ⟨_, rfl, rfl⟩ := ra.unique_of_deterministic (by decide) raddr
      cases tail with
      | atom hc => cases hc
      | seq rload tail =>
        obtain ⟨_, he, hm⟩ := r₁.unique_of_deterministic (by decide) rload
        rw [← he, ← hm] at tail
        change Runs _ _ (.seq sourceBit (.ifEq 19 20 .nop .reject)) l m _ _ _ at tail
        cases tail with
        | atom hc => cases hc
        | seq rsrc chk =>
          obtain ⟨_, hbank, hmem⟩ := r₂.unique_of_deterministic (by decide) rsrc
          rw [← hbank, ← hmem] at chk
          by_contra hd
          have hn : f.bank 19 ≠ f.bank 20 := by simpa only [v₁,v₂] using hd
          cases chk with
          | atom hc => cases hc
          | ifEq hr =>
            change Runs _ _ (if f.bank 19 = f.bank 20 then .nop else .reject) _ _ _ _ _ at hr
            rw [ite_eq_right hn] at hr
            cases hr with | atom hc => cases hc
  · intro h
    have same : f.bank 19 = f.bank 20 := v₁.trans (h.trans v₂.symm)
    have chk : Runs pub macros (.ifEq 19 20 .nop .reject) f.bank f.mem
        [tick w,tick w] f.bank f.mem :=
      .ifEq (by rw [ite_eq_left same]; exact Runs.localStep _ rfl rfl)
    exact ⟨_,_,Runs.seq ra (.seq r₁ (.seq r₂ chk))⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyScatter

/-!
# Native accumulation of the team's private monomial exponents

The input stream alternates a coordinate with its nonnegative increment. Registers
48, 49, 50, 51, and 63 hold the tally base, dimension, current record pointer,
end pointer, and one. The fragment uses registers 52 through 56 for scratch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyScatter

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val word_add TraceOK effect effect_runs)

/-- The pair of instructions reading a word at the record cursor and advancing it. -/
def readNext (dst : Reg) : Code := .seq (.load dst 50) (.binary .add 50 50 63)

/-- Compute the prospective new value before the unsigned overflow test. -/
def sumStep : Code := .seq (.load 55 54) (.binary .add 56 55 53)

/-- Read a complete record, check its coordinate and both additions, then store
the new tally. Each check occupies an actual instruction in the fixed ISA. -/
def body : Code := .seq (readNext 52) (.ifLt 50 51
  (.seq (readNext 53) (.ifLt 52 49
    (.seq (.binary .add 54 48 52) (.ifLt 54 48 .reject
      (.seq sumStep (.ifLt 56 55 .reject (.store 54 56)))))
    .reject))
  .reject)

/-- Fall through only after the record cursor reaches the precise end pointer. -/
def scatter : Code := .seq (.whileLt 50 51 body) (.ifEq 50 51 .nop .reject)

/-- All registers outside the designated writable scratch/cursor range are preserved. -/
def Preserved {w : ℕ} (s t : Bank w) : Prop :=
  ∀ j, j ≠ 50 → j ≠ 52 → j ≠ 53 → j ≠ 54 → j ≠ 55 → j ≠ 56 → t j = s j

/-- The input and preserved registers identify a valid scatter call. -/
def Loaded {w : ℕ} (s : Bank w) (base dim cursor stop : ℕ) : Prop :=
  (s 48).val = base ∧ (s 49).val = dim ∧ (s 50).val = cursor ∧
    (s 51).val = stop ∧ (s 63).val = 1

/-- Coordinate and increment words at the successive record addresses. -/
def RecordsAt {w : ℕ} (m : Memory w) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | p, r :: rs => (m p).val = r.1 ∧ (m (p+1)).val = r.2 ∧ RecordsAt m (p+2) rs

/-- Total natural increment delivered to one physical tally address. -/
def incrementAt (base a : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | r :: rs => (if base+r.1 = a then r.2 else 0) + incrementAt base a rs

/-- Initial tally values plus the specified increments, as a word-addressed memory.
An address outside the record coordinates receives zero total increment. -/
def after {w : ℕ} (base : ℕ) (rs : List (ℕ × ℕ)) (m : Memory w) : Memory w :=
  fun a => m a + word w (incrementAt base a rs)

/-- Every tally address is disjoint from the contiguous advice records. -/
def Separate (base dim cursor stop : ℕ) : Prop :=
  ∀ i < dim, base+i < cursor ∨ stop ≤ base+i

private theorem add_val {w : ℕ} (x y : Word w) (h : x.val + y.val < 2^w) :
    (x+y).val = x.val+y.val := Nat.mod_eq_of_lt h

/-- Register preservation composes across successive records. -/
theorem Preserved.trans {w : ℕ} {s t u : Bank w} (h : Preserved s t)
    (h' : Preserved t u) : Preserved s u :=
  fun i a b c d e f => (h' i a b c d e f).trans (h i a b c d e f)

/-- One complete in-range record consumes twelve ticks, including all three
arithmetic/coordinate guards and the check that the second record word exists. -/
theorem body_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {base dim p stop i v : ℕ} (hs : Loaded s base dim p stop)
    (hend : p+2 ≤ stop) (hi : i < dim) (haddr : base+i < 2^w)
    (hv : (m (base+i)).val + v < 2^w) (hrec : (m p).val = i) (hinc : (m (p+1)).val = v) :
    ∃ es t, Runs pub mac body s m es t (Function.update m (base+i) (m (base+i) + m (p+1))) ∧
      Loaded t base dim (p+2) stop ∧ Preserved s t ∧ TraceOK es [] 12 := by
  rcases hs with ⟨hb,hd,hp,he,hone⟩
  have hstop : stop < 2^w := he ▸ (s 51).isLt
  let u := Function.update (Function.update s (52 : Reg) (m p)) (50 : Reg) (s 50+s 63)
  let t := Function.update (Function.update u (53 : Reg) (m (p+1))) (50 : Reg) (u 50+u 63)
  let y := Function.update t (54 : Reg) (t 48+t 52)
  let z := Function.update (Function.update y (55 : Reg) (m (base+i))) (56 : Reg) (m (base+i)+m (p+1))
  let e₁ := (effect false s m (readNext 52)).trace
  let e₂ := (effect false u m (readNext 53)).trace
  let e₃ := (effect false y m sumStep).trace
  have up : (u 50).val = p+1 := by
    simp only [u, Function.update_self]
    rw [add_val _ _ (by omega),hp,hone]
  have tp : (t 50).val = p+2 := by
    have ho : (u 63).val = 1 := by simpa [u,Function.update] using hone
    simp only [t, Function.update_self]
    rw [add_val _ _ (by omega), up, ho]
  have ya : (y 54).val = base+i := by
    simp only [y, Function.update_self]
    have a : (t 48).val = base := by simpa [t,u,Function.update] using hb
    have c : (t 52).val = i := by simpa [t,u,Function.update] using hrec
    rw [add_val _ _ (by omega),a,c]
  have run₁ : Runs pub mac (readNext 52) s m e₁ u m := by
    simpa [readNext, effect, u, e₁, hp, BinaryOp.eval, Function.update] using
      effect_runs pub mac false s m (readNext 52) (by decide)
  have run₂ : Runs pub mac (readNext 53) u m e₂ t m := by
    simpa [readNext, effect, t, e₂, up, BinaryOp.eval, Function.update] using
      effect_runs pub mac false u m (readNext 53) (by decide)
  have run₃ : Runs pub mac (.binary .add 54 48 52) t m [tick w] y m :=
    Runs.localStep m rfl rfl
  have run₄ : Runs pub mac sumStep y m e₃ z m := by
    have yi : y 53 = m (p+1) := by simp [y,t,Function.update]
    simpa [sumStep, effect, z, e₃, ya, yi, Function.update, BinaryOp.eval] using
      effect_runs pub mac false y m sumStep (by decide)
  have guard₁ : u 50 < u 51 := by
    change (u 50).val < (u 51).val
    have h : (u 51).val = stop := by simpa [u, Function.update] using he
    omega
  have guard₂ : t 52 < t 49 := by
    change (t 52).val < (t 49).val
    simp [t,u,Function.update,hrec,hd,hi]
  have guard₃ : ¬ y 54 < y 48 := by
    change ¬ (y 54).val < (y 48).val
    have h : (y 48).val = base := by simpa [y,t,u,Function.update] using hb
    omega
  have guard₄ : ¬ z 56 < z 55 := by
    change ¬ (z 56).val < (z 55).val
    simp only [z, Function.update_self]
    have hsum := add_val (m (base+i)) (m (p+1)) (by omega)
    simp [Function.update, hsum]
  let e₄ : TeamRAM.Event w := ⟨.ordinary (some (base+i, some (m (base+i)+m (p+1)))), [m (base+i)], [], .plus⟩
  have store : Runs pub mac (.store 54 56) z m [e₄] z (Function.update m (base+i) (m (base+i)+m (p+1))) := by
    have za : (z 54).val = base+i := by simpa [z,Function.update] using ya
    have zv : z 56 = m (base+i)+m (p+1) := by simp [z]
    simpa only [za, zv, e₄] using Runs.store pub mac 54 56 z m
  have branch₄ := Runs.ifLt (pub := pub) (macros := mac) (s := z) (m := m) (x := 56) (y := 55) (a := .reject) (b := .store 54 56)
    (by simpa only [ite_eq_right guard₄] using store)
  have branch₃ := Runs.ifLt (pub := pub) (macros := mac) (s := y) (m := m) (x := 54) (y := 48) (a := .reject) (b := .seq sumStep _)
    (by simpa only [ite_eq_right guard₃] using Runs.seq run₄ branch₄)
  have branch₂ := Runs.ifLt (pub := pub) (macros := mac) (s := t) (m := m) (x := 52) (y := 49) (a := .seq (.binary .add 54 48 52) _) (b := .reject)
    (by simpa only [ite_eq_left guard₂] using Runs.seq run₃ branch₃)
  have branch₁ := Runs.ifLt (pub := pub) (macros := mac) (s := u) (m := m) (x := 50) (y := 51) (a := .seq (readNext 53) _) (b := .reject)
    (by simpa only [ite_eq_left guard₁] using Runs.seq run₂ branch₂)
  refine ⟨_, z, Runs.seq run₁ branch₁, ?_, ?_, ?_⟩
  · simp [Loaded,z,y,t,u,Function.update,hb,hd,he,hone] at tp ⊢
    exact tp
  · intro j h₀ h₂ h₃ h₄ h₅ h₆
    simp [z,y,t,u,Function.update,h₀,h₂,h₃,h₄,h₅,h₆]
  · simp [TraceOK, e₁,e₂,e₃,e₄, effect, readNext, sumStep, tick]

end DiagonalTallyScatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAOrdinaryCost

/-! # Tick counts of deterministic ordinary assembly -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- A deterministic fragment has no private burst charge, so its logical
tick cost is exactly its event count. -/
theorem Runs.deterministic_cost {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (r : Runs pub macros c s m es t mt) (hc : c.deterministic = true) :
    traceCost es = es.length := by
  induction r with
  | @atom c s m a t z bits atomic action _ =>
    suffices h : a.extra = 0 by simp [traceCost,VPVNP.RAMBuckets.cost,h]
    cases c <;> try {simp [Code.isAtom,Code.deterministic] at atomic hc}
    all_goals try {simp [Code.atom,TeamRAM.Instr.action] at action; subst a; rfl}
    case binary op d x y =>
      simp only [Code.atom] at action
      split at action
      · contradiction
      · cases action; rfl
  | seq _ _ ih ih' =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    simp only [traceCost,VPVNP.RAMBuckets.cost_append,List.length_append]
    exact congrArg₂ (·+·) (ih hl) (ih' hr)
  | ifEq _ ih | ifLt _ ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    have h := ih (by split <;> assumption)
    change 1+traceCost _ = _+1
    omega
  | choose => contradiction
  | whileDone => rfl
  | whileStep _ _ _ ih ih' =>
    have a := ih hc
    have b := ih' hc
    simp only [traceCost,VPVNP.RAMBuckets.cost,VPVNP.RAMBuckets.cost_append,tick,
      TeamTranscript.Action.extra,List.length_cons,List.length_append] at a b ⊢
    omega

/-- An ordinary deterministic native fragment incurs no burst charge at any event. -/
theorem Runs.deterministic_extra {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (r : Runs pub macros c s m es t mt) (hc : c.deterministic = true)
    (e : TeamRAM.Event w) (he : e ∈ es) : e.action.extra = 0 := by
  have eq := r.deterministic_cost hc
  rw [traceCost,VPVNP.RAMBuckets.cost_eq_length_add_probes] at eq
  suffices bound : e.action.extra ≤ VPVNP.RAMBuckets.probeCount (fun z => z.action.extra) es by omega
  clear r eq
  induction es with
  | nil => simp at he
  | cons a es ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact Nat.le_add_right ..
    · exact (ih he).trans (Nat.le_add_left ..)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteConsistencyBounds

/-! # Word bounds and slot capacity of the interleaved processor rows

The interval check permits a burst ending exactly at the word modulus. Each accessed
address still lies strictly below that endpoint. A chronological instruction consumes
one tick plus its burst length. Every input bit and every actual probe emits two slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP TeamRAM TeamEventRecords
open BurstRAM (Word)
variable {w r : ℕ} {S : Type*}

private theorem burstBounds (a t q : ℕ) (vs : List (Word w))
    (ha : a+q ≤ 2^w) (ht : t+q ≤ 2^w) :
    ∀ z ∈ (TeamRecords.readBurst a t q).zipWith TeamRecords.Access.record vs,
      z.address < 2^w ∧ z.tick < 2^w := by
  induction q generalizing a t vs with
  | zero => simp [TeamRecords.readBurst]
  | succ q ih =>
    cases vs with
    | nil => simp
    | cons v vs =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · exact ⟨by change a < _; omega, by change t < _; omega⟩
      · exact ih (a+1) (t+1) vs (by omega) (by omega) _ h

private theorem fetchedBounds (i : Instr w S) (e : Event w) (t : ℕ)
    (fetch : i.action = some e.action) (time : t+(1+e.action.extra) ≤ 2^w) :
    ∀ z ∈ eventFields t e, z.address < 2^w ∧ z.tick < 2^w := by
  obtain ⟨act,vs,bs,sg⟩ := e
  cases i with
  | accept | reject => contradiction
  | localStep n v | choose n =>
    cases fetch
    simp [eventFields,TeamTranscript.Action.accesses]
  | load a n | store a v n =>
    cases fetch
    have htime : t < 2^w := by change t+(1+0) ≤ 2^w at time; omega
    cases vs <;> simp [eventFields,TeamTranscript.Action.accesses,TeamRecords.Access.record,a.isLt,htime]
  | call a q fn n =>
    change (if a.val+q ≤ 2^w then some (.burst a.val q) else none) = some act at fetch
    split at fetch <;> try contradiction
    cases fetch
    change t+(1+q) ≤ 2^w at time
    exact burstBounds a.val t q vs ‹a.val+q ≤ 2^w› (by omega)

/-- Addresses and ticks of every locally admitted execution are represented without
wraparound, including the last word of a burst reaching the top of address space. -/
theorem historyFields_bounds {P : S → Instr w S} {start : S} {t : ℕ} {es : List (Event w)}
    (localRun : Local P start es) (budget : t+RAMBuckets.cost (fun e => e.action.extra) es ≤ 2^w) :
    ∀ z ∈ historyFields t es, z.address < 2^w ∧ z.tick < 2^w := by
  induction es generalizing start t with
  | nil => simp [historyFields]
  | cons e es ih =>
    obtain ⟨fetch,next,_,rest⟩ := localRun
    change t+((1+e.action.extra)+RAMBuckets.cost _ es) ≤ 2^w at budget
    intro z hz
    rcases List.mem_append.mp hz with head | tail
    · exact fetchedBounds (P start) e t fetch (by omega) _ head
    · exact ih rest (t := t+(1+e.action.extra)) (by omega) _ tail

private theorem inputFits (a : ℕ) (bs : List Bool) (bound : a+bs.length ≤ 2^w) :
    ∀ z ∈ TeamTapeInputEmit.probes (w+1) a bs, TeamTapeSorting.ProbeFits z := by
  induction bs generalizing a with
  | nil => simp [TeamTapeInputEmit.probes]
  | cons b bs ih =>
    simp only [List.length_cons] at bound
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨TeamTapeSorting.doubledAddress_fits (by omega : a < 2^w), Nat.two_pow_pos _⟩
    · exact ih (a+1) (by omega) _ hz

/-- In any real row, the phase ordinal, address and time all fit the widened word.
The hypothesis on the RAM path applies to the joined blocks at their global tick. -/
theorem rowFields_fit {P : S → Instr w S} {start : S} (input : Fin r → List Bool)
    (blocks : Fin r → List (Event w)) (localRun : Local P start (List.ofFn blocks).flatten)
    (time : 1+RAMBuckets.cost (fun e => e.action.extra) (List.ofFn blocks).flatten ≤ 2^w)
    (header : (List.ofFn input).flatten.length ≤ 2^w) (j : Fin r) :
    ∀ z ∈ rowFields input blocks j, TeamTapeSorting.ProbeFits z := by
  intro z hz
  have hz' := (chronology_perm input blocks).mem_iff.mpr
    (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,hz⟩)
  rcases List.mem_append.mp hz' with hi | he
  · exact inputFits 0 _ (by simpa using header) _ hi
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    obtain ⟨ha,ht⟩ := historyFields_bounds localRun time v hv
    exact TeamProbeEmit.probeFits_widenRecord v ha ht

/-- The last bit of each physical input segment stays inside the global header. -/
theorem row_input_size (input : Fin r → List Bool) (header : (List.ofFn input).flatten.length ≤ 2^w)
    (j : Fin r) : 2*(TeamTapeInputEmit.rowStart input j + (input j).length) ≤ 2^(w+1) := by
  let xs := List.ofFn input
  have cut := congrArg (fun ys : List (List Bool) => ys.flatten.length)
    (List.take_append_drop (j.val+1) xs)
  rw [List.flatten_append, List.length_append,
    List.take_succ_eq_append_getElem (by simp [xs]),
    List.flatten_append,List.length_append] at cut
  simp only [xs, List.flatten_cons, List.flatten_nil,List.append_nil,List.getElem_ofFn] at cut
  change (TeamTapeInputEmit.rowStart input j + (input j).length) +
    (xs.drop (j.val+1)).flatten.length = xs.flatten.length at cut
  change xs.flatten.length ≤ 2^w at header
  rw [pow_succ]
  omega

private theorem historyFields_length (t : ℕ) (es : List (Event w)) :
    (historyFields t es).length ≤ (TeamTranscript.probes Event.action t es).length := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    simp only [historyFields,TeamTranscript.probes,List.length_append,eventFields,List.length_zipWith]
    exact Nat.add_le_add (Nat.min_le_left ..) (ih _)

/-- One locally charged tick accounts for at most one four-field logical probe. -/
theorem historyFields_length_le (t : ℕ) (es : List (Event w)) :
    (historyFields t es).length ≤ RAMBuckets.cost (fun e => e.action.extra) es :=
  (historyFields_length t es).trans (TeamTranscript.probes_spec Event.action t es).1

private theorem pairs_length (xs : List (TeamRecords.Record (Word w))) :
    (xs.flatMap TeamRecords.pair).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,ih]
    change 2+2*xs.length = 2*(xs.length+1); omega

/-- The concrete sorter occupies exactly two slots for each emitted event record. -/
theorem historySlots_length (t : ℕ) (es : List (Event w)) :
    (historySlots t es).length = 2*(historyFields t es).length := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    simp only [historySlots,TeamEventRecords.historySlots,historyFields,physicalSlots,physicalFields,List.length_append,
      List.length_map,pairs_length,ih,Nat.mul_add]

/-- Input and instruction slots together fit a physical block of eight slots per
logical block tick when the input segment has at most three bits per tick. -/
theorem realRows_length_le (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (j : Fin r) (H : ℕ) (header : (input j).length ≤ 3*H)
    (cost : RAMBuckets.cost (fun e => e.action.extra) (blocks j) ≤ H) :
    (realRows input blocks j).length ≤ 8*H := by
  simp only [realRows,List.length_append,TeamTapeInputEmit.length_records,historySlots_length]
  have := (historyFields_length_le (1+blockOffset blocks j) (blocks j)).trans cost
  omega

private theorem input_length (k a : ℕ) (bs : List Bool) :
    (TeamTapeInputEmit.probes k a bs).length = bs.length := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => exact congrArg (·+1) (ih _)

/-- The same physical capacity in the logical-row interface of the sorter. -/
theorem rowFields_length_le (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (j : Fin r) (H : ℕ) (header : (input j).length ≤ 3*H)
    (cost : RAMBuckets.cost (fun e => e.action.extra) (blocks j) ≤ H) :
    (rowFields input blocks j).length ≤ 4*H := by
  simp only [rowFields,List.length_append,input_length,List.length_map]
  exact Nat.add_le_add header ((historyFields_length_le _ _).trans cost) |>.trans (by omega)

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamLocalClockStartupExact

/-!
# Exact physical startup on a verified shared message

The accepting sender fixes the raw bits even if an arbitrary witness supplies
its execution time and final bank. The receiving program then has a unique
terminal outcome, bank and instruction count. This covers bad PC values, clock
overruns, accepting halts and live continuations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Startup

open VPVNP RAMTape BurstRAM TeamTapeHandoff RAMTape.PublicExprMachine
open TeamLocalClockPC (Outcome)

variable {p r k w : ℕ}

/-- Terminal dispatch outcome for the local predecessor's actual frame. -/
def result (p : ℕ) (f : Frame w r) (limit : Word w) : Outcome p :=
  if f.elapsed ≤ limit then
    match f with
    | .live pc _ _ => TeamLocalClockPC.lookup p pc.val
    | .accepted _ => .accepted
  else .reject

/-- Only a valid, continuing instruction table entry consumes the startup subtraction. -/
def remaining (p : ℕ) (f : Frame w r) (limit : Word w) : Word w :=
  match f with
  | .live pc _ t => if pc.val < p ∧ t ≤ limit then packed w (limit.val - t.val) else limit
  | .accepted _ => limit

/-- One width-quadratic clock for all startup branches of a fixed register count. -/
def budget (r w : ℕ) : ℕ := (8 * r + 200) * (w + 1) ^ 2

private theorem budget_bound (r w : ℕ) :
    (r + 2) * (6 * w + 2) + 3 + (4 * w + 4) + (8 * w + 2 + 150 * (w + 1) ^ 2) ≤
      budget r w := by
  unfold budget
  nlinarith [Nat.zero_le (r * w), Nat.zero_le (r * w ^ 2), Nat.zero_le (w ^ 2)]

/-- Every canonical candidate has a concrete terminal run at the asserted bank.
The shared bound covers all live and propagated-halt cases. -/
theorem run (p : ℕ) (fits : p ≤ 2 ^ w) (pub : Fin k → Word w) (f : Frame w r)
    (H limit max : Word w) (suffix : List Bool) :
    ∃ t ≤ budget r w, StackRuns (code p r k) t (entry p r)
      (input pub H limit max (f.bits ++ suffix))
      (.done (result p f limit)) (decoded pub f H (remaining p f limit) max suffix) := by
  have cap := budget_bound r w
  cases f with
  | accepted t =>
    exact ⟨_, by omega, halted_run p pub H limit t max suffix⟩
  | live z regs t =>
    by_cases valid : z.val < p
    · let pc : Fin p := ⟨z.val, valid⟩
      have hz : packed w pc.val = z := Fin.ext (packed_val z.isLt)
      have lookup := TeamLocalClockPC.lookup_packed pc fits
      rw [hz] at lookup
      obtain ⟨time, htime, hr⟩ := live_run pub pc fits regs H limit t max suffix
      rw [hz] at hr
      refine ⟨time, htime.trans cap, ?_⟩
      simpa only [result, remaining, Frame.elapsed, valid, true_and, lookup] using hr
    · have bad := Nat.not_lt.mp valid
      have hr := invalidPC_run pub z t regs H limit max suffix bad
      refine ⟨(r + 2) * (6 * w + 2) + 3 + (4 * w + 4), by omega, ?_⟩
      simpa only [result, remaining, valid, false_and, ite_false, Frame.elapsed,
        (TeamLocalClockPC.lookup_reject_iff ..).mpr bad, ite_self] using hr

private theorem step_continues {K Q : Type*} [DecidableEq K] {c : StackCode K Q}
    {q q' : Q} {s s' : Stacks K} (h : StackStep c q s q' s') : (c q).returns = false := by
  cases h <;> simp_all

private theorem step_unique {K Q : Type*} [DecidableEq K] {c : StackCode K Q}
    {q a b : Q} {s x y : Stacks K} (left : StackStep c q s a x) (right : StackStep c q s b y) :
    a = b ∧ x = y := by
  cases left <;> cases right <;> simp_all

private theorem terminal_unique {K Q : Type*} [DecidableEq K] {c : StackCode K Q}
    {q a b : Q} {s x y : Stacks K} {m n : ℕ}
    (first : StackRuns c m q s a x) (hf : (c a).returns = true)
    (second : StackRuns c n q s b y) (hs : (c b).returns = true) : m = n ∧ a = b ∧ x = y := by
  induction first generalizing n b y with
  | nil =>
    cases second with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons h _ => exact Bool.noConfusion (hf.symm.trans (step_continues h))
  | cons l _ ih =>
    cases second with
    | nil => exact Bool.noConfusion (hs.symm.trans (step_continues l))
    | cons r rest =>
      obtain ⟨rfl, rfl⟩ := step_unique l r
      obtain ⟨rfl, rfl, rfl⟩ := ih hf rest hs
      exact ⟨rfl, rfl, rfl⟩

/-- The physical candidate admits one typed interpretation and one timed startup result.
The full output bank includes all word fields and the untouched incident suffix. -/
def ExactReception (p : ℕ) (pub : Fin k → Word w) (f : Frame w r)
    (H limit max : Word w) (raw suffix : List Bool) : Prop :=
    (∀ g : Frame w r, g.bits = raw ↔ g = f) ∧
      ∃ t ≤ budget r w, StackRuns (code p r k) t (entry p r) (input pub H limit max (raw ++ suffix))
          (.done (result p f limit)) (decoded pub f H (remaining p f limit) max suffix) ∧
        ∀ (t' : ℕ) (o : Outcome p) (s' : Stacks (Port r k)),
          StackRuns (code p r k) t' (entry p r) (input pub H limit max (raw ++ suffix))
            (.done o) s' →
          t' = t ∧ o = result p f limit ∧
            s' = decoded pub f H (remaining p f limit) max suffix

private theorem exact_of_bits (p : ℕ) (fits : p ≤ 2 ^ w) (pub : Fin k → Word w)
    (f : Frame w r) (H limit max : Word w) (raw suffix : List Bool) (bits : f.bits = raw) :
    ExactReception p pub f H limit max raw suffix := by
  subst raw
  refine ⟨fun g => Frame.bits_injective.eq_iff, ?_⟩
  obtain ⟨t, ht, hr⟩ := run p fits pub f H limit max suffix
  refine ⟨t, ht, hr, ?_⟩
  intro t' o s' other
  have done (v : Outcome p) : (code p r k (.done v)).returns = true := by cases v <;> rfl
  obtain ⟨ht', hv, hs⟩ := terminal_unique other (done _) hr (done _)
  exact ⟨ht', State.done.inj hv, hs⟩

/-- For any accepting sender witness and any receiver witness starting on the same raw
link, all terminal fields, dispatch outcome and elapsed physical runtime agree. -/
theorem verified_receiver_exact (p : ℕ) (fits : p ≤ 2 ^ w) (pub : Fin k → Word w)
    (f : Frame w r) (H limit max : Word w) (raw suffix : List Bool) {tSend : ℕ}
    {sSend : Stacks (Link.Port r)} (sender : StackRuns (Link.sender r) tSend (Link.entry r)
      (Link.senderBank f raw) (.inr (.done true)) sSend) :
    ExactReception p pub f H limit max raw suffix :=
  exact_of_bits p fits pub f H limit max raw suffix
    ((Link.sender_accept_iff f raw).mp ⟨tSend, sSend, sender⟩)

/-- An accepting execution of the actual clocked finisher fixes the next processor's startup.
The outgoing register bank supplies its PC and elapsed tick. An over-limit halt consequently
has the unique rejecting receiver result even when its outgoing bits are canonical. -/
theorem verified_finish_receiver_exact (mode : Finish.Mode p) (fits : p ≤ 2 ^ w)
    (senderPub pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (left global elapsed max H limit : Word w) (stamp raw suffix : List Bool) {tSend : ℕ}
    {sSend : Stacks (Finish.Port r k)}
    (sender : StackRuns Finish.rows tSend (.enter mode false)
      (Finish.bank (banks senderPub s (chargeRegisters left global elapsed 0) max stamp) [] raw)
      (.done true) sSend) :
    ExactReception p pub (Finish.frame mode s.reg elapsed) H limit max raw suffix :=
  exact_of_bits p fits pub _ H limit max raw suffix
    ((Finish.successor_accept_iff mode senderPub s left global elapsed max stamp raw).mp
      ⟨tSend, sSend, sender⟩)

/-- Processor zero has the same uniform clock bound and only its canonical time-zero exit. -/
theorem first_exact (pub : Fin k → Word w) (pc : Fin p) (regs : Fin r → Word w)
    (H limit max : Word w) (suffix : List Bool) :
    let f := initial (packed w pc.val) regs
    let s := decoded pub f H limit max suffix
    1 ≤ budget r w ∧ StackRuns (code p r k) 1 (.first pc) s (.done (.live pc)) s ∧
      ∀ t o s', StackRuns (code p r k) t (.first pc) s (.done o) s' →
        t = 1 ∧ o = .live pc ∧ s' = s := by
  intro f s
  have h := first_run pub pc regs H limit max suffix
  refine ⟨by have := budget_bound r w; omega, h, ?_⟩
  intro t o s' other
  have hd : (code p r k (.done o)).returns = true := by cases o <;> rfl
  obtain ⟨ht, ho, hs⟩ := terminal_unique other hd h rfl
  exact ⟨ht, State.done.inj ho, hs⟩

end TeamLocalClock.Startup

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FinitePrivateReplay

/-! # Exact branch tapes of the physical private compiler

At the same bounded native and physical clocks used for the private value, an
accepting physical tape decodes to the actual bounded track-table execution.
The loader, synchronized track sweeps and cleanup consume no choice bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldSelect

open VPVNP.RAMTape TeamPrivateTape TeamPrivateValue
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0078 (ambient sweep cleanup)

variable {Q Γ : Type} {m g d : ℕ} {F : Type*}

/-- A deterministic segment preserves the entire leaf dictionary when its exact
elementary time is accounted for. -/
theorem leaves_segment {K S : Type} [DecidableEq K] {C : StackCode K S}
    {n q s u out} (r : StackRuns C n q s u out) (w : S → F) (ticks : ℕ) :
    FieldReplay.leaves C w (ticks+n) q s = FieldReplay.leaves C w ticks u out := by
  induction r with
  | nil => rfl
  | cons step _ ih => cases step <;> simp_all [FieldReplay.leaves]

/-- Read a native signed halt on an exact supplied choice string. Rejects and
unread or missing choice bits all have empty observation. -/
def observe (P : Table Q d) (f : ℕ) (q : Q) (t : Fin d → Track) (bs : List Bool) : Option Bool :=
  (TeamPrivateCall.evaluate P f q t bs).bind Prod.fst

private theorem ready_leaf (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (start : Q) (w : TeamPrivateCompiler.Control Q m g → F) (f : ℕ) (q : Q) (t : Fin (m*g) → Track)
    (hs : Stops (trackTable a P) f q t) (ticks : ℕ) (ht : budget f t ≤ ticks)
    (bs : List Bool) (v : F) :
    (bs,v) ∈ FieldReplay.leaves (TeamPrivateCompiler.code a digit i P start) w ticks
      (.run (.inl (.ready q (heads t)))) (ambient t) ↔
    ∃ sg, observe (trackTable a P) f q t bs = some sg ∧ w (.result (some sg)) = v := by
  induction f generalizing q t ticks bs with
  | zero => exact hs.elim
  | succ f ih =>
    let M := TeamPrivateCompiler.code a digit i P start
    have hh : 0 < ticks := by unfold budget at ht; omega
    obtain ⟨ticks,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    have cont (c : Command Q (m*g)) (hs' : Stops (trackTable a P) f c.next (c.apply t)) (bits : List Bool) :
        (bits,v) ∈ FieldReplay.leaves M w ticks (.run (.inl (.sweep c 0 (heads t)))) (ambient t) ↔
        ∃ sg, observe (trackTable a P) f c.next (c.apply t) bits = some sg ∧ w (.result (some sg)) = v := by
      have hb := cells_apply_le c t
      have hfit : budget f (c.apply t) + (2*(m*g)+1) ≤ ticks := by unfold budget at ht ⊢; rw [Nat.succ_mul] at ht; omega
      let d := 2*(m*g)+1
      have he : ticks = (ticks-d)+d := by dsimp [d]; omega
      rw [he, leaves_segment (sweep a digit i P start c t)]
      exact ih _ _ hs' _ (by dsimp [d]; omega) bits
    change (bs,v) ∈ FieldReplay.leaves M w (ticks+1) (.run (.inl (.ready q (heads t)))) (ambient t) ↔ _
    cases op : (trackTable a P) q (heads t) with
    | halt accept sign =>
      let out := if accept then some sign else none
      have row : M (.run (.inl (.ready q (heads t)))) =
          .goto (.run (.inr (out, (TeamPrivateCleanup.all (Port (m*g))).body.entry))) := by
        simp [M, TeamPrivateCompiler.code, TeamPrivateFragment.rows, TeamPrivateTape.code,
          TeamPrivateTape.negative, op, out]
      have hfit : TeamPrivateCleanup.steps (bank t) < ticks := by
        unfold budget at ht
        rw [TeamPrivateCleanup.steps,bank_cells,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
        omega
      let cost := TeamPrivateCleanup.steps (bank t)
      have he : ticks = (ticks-cost)+cost := by dsimp [cost]; omega
      rw [FieldReplay.leaves,row]
      change (bs,v) ∈ FieldReplay.leaves M w ticks (.run (.inr (out,_))) (ambient t) ↔ _
      rw [he,leaves_segment (cleanup a digit i P start out t)]
      obtain ⟨fuel,hf⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hfit).ne'
      rw [show ticks-cost = fuel+1 from hf]
      cases accept <;> cases bs <;>
        simp [FieldReplay.leaves,TeamPrivateCompiler.code,out,observe,TeamPrivateCall.evaluate,op,eq_comm]
    | one c =>
      have row : M (.run (.inl (.ready q (heads t)))) = .goto (.run (.inl (.sweep c 0 (heads t)))) := by
        simp [M, TeamPrivateCompiler.code, TeamPrivateFragment.rows, TeamPrivateTape.code, op]
      simp only [Stops,op] at hs
      simpa only [FieldReplay.leaves,row,observe,TeamPrivateCall.evaluate,op] using cont c hs bs
    | two l r =>
      have row : M (.run (.inl (.ready q (heads t)))) =
          .choose (.run (.inl (.sweep l 0 (heads t)))) (.run (.inl (.sweep r 0 (heads t)))) := by
        simp [M, TeamPrivateCompiler.code, TeamPrivateFragment.rows, TeamPrivateTape.code, op]
      simp only [Stops,op] at hs
      rw [FieldReplay.mem_choose_iff _ _ _ _ _ _ _ row]
      cases bs with
      | nil => simp [observe,TeamPrivateCall.evaluate,op]
      | cons b bits => cases b <;> simp [cont l hs.1, cont r hs.2, observe,TeamPrivateCall.evaluate,op]

/-- The compiled private verifier consumes exactly the native choices that lead
to the observed accepting halt, and the physical scalar is its terminal weight. -/
theorem private_leaf_iff (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (start : Q) (w : TeamPrivateCompiler.Control Q m g → F) (raw : List Bool) (f ticks : ℕ)
    (hs : TapeStops P a.blank f start (input a.blank digit i raw))
    (ht : TeamPrivateInput.steps g raw + budget f (tracks a (input a.blank digit i raw)) ≤ ticks)
    (bits : List Bool) (v : F) :
    (bits,v) ∈ FieldReplay.leaves (TeamPrivateCompiler.code a digit i P start) w ticks
      (.load .start) (TeamPrivateInput.initial raw) ↔
      ∃ sg, observe (trackTable a P) f start (tracks a (input a.blank digit i raw)) bits = some sg ∧
        w (.result (some sg)) = v := by
  let entry (hs : Fin (m*g) → Bool) : TeamPrivateCompiler.Control Q m g := .run (.inl (.ready start hs))
  have load := TeamPrivateInput.native_runs a digit i raw (TeamPrivateCompiler.code a digit i P start) .load entry (by
    intro q h; cases q <;> first | rfl | simp [TeamPrivateInput.code] at h)
  let time := TeamPrivateInput.steps g raw
  have he : ticks = (ticks-time)+time := by dsimp [time]; omega
  rw [he, leaves_segment load]
  exact ready_leaf a digit i P start w _ _ _ ((track_stops_iff ..).mpr hs) _ (by dsimp [time]; omega) bits v

end FieldSelect

end BorderVNP
end Computability
end OAI

end
