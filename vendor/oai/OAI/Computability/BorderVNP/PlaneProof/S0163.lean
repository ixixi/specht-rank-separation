module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0153
public import OAI.Computability.BorderVNP.PlaneProof.S0116
public import OAI.Computability.BorderVNP.PlaneProof.S0154
public import OAI.Computability.BorderVNP.PlaneProof.S0128
public import OAI.Computability.BorderVNP.PlaneProof.S0133
public import OAI.Computability.BorderVNP.PlaneProof.S0125
public import OAI.Computability.BorderVNP.PlaneProof.S0147
public import OAI.Computability.BorderVNP.PlaneProof.S0152
public import OAI.Computability.BorderVNP.PlaneProof.S0050
public import OAI.Computability.BorderVNP.PlaneProof.S0111
public import OAI.Computability.BorderVNP.PlaneProof.S0134
public import OAI.Computability.BorderVNP.PlaneProof.S0145
public import OAI.Computability.BorderVNP.PlaneProof.S0155
public import OAI.Computability.QuantumFactoring.BitStackConstants

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellLoopDispatch

/-! # The physical sparse repeat instruction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Loop

open VPVNP.RAMTape RationalHitting.StackLanguage

private def limitPorts : IO → Ports
  | .row => .inr .limit
  | .env => .inl .env
  | .out => .inl .out

private theorem limitPorts_inj : Function.Injective limitPorts := by
  intro i j h; cases i <;> cases j <;> simp_all [limitPorts]

/-- Loop payload stores one expression and just one body, irrespective of the bound. -/
def payload (expr body : List Bool) := codeWord expr ++ body

/-- Actual private repeat dispatcher, including expression evaluation, index update and
release of every retained input and work word. -/
def dispatch (evaluator child : Fragment IO) : Fragment IO := Fragment.hide <|
  (Fragment.split (.inl .row) (.inr .limit)).seq <|
  (evaluator.mount limitPorts).seq <|
  (loopBound (.inr .limit) (.inr .remaining)).seq <|
  (Fragment.each (.inr .remaining) (iteration child)).seq <|
  (Fragment.erase (.inr .index)).seq (Fragment.erase (.inl .row))

private def baseFrame (body env out : List Bool) (i n : ℕ) : Frame :=
  {row := body,env := env,out := out,index := i.bits,remaining := List.replicate n true}

/-- Dynamic time of the repeat sweep with actual child costs; empty loops still check the
end marker. -/
def sweepCost (body env : List Bool) (cost : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => 1 + (overhead body env i + cost i) + sweepCost body env cost (i+1) n

/-- Chronological concatenation over consecutive ordinal numbers. -/
def emittedRange (emit : ℕ → List Bool) (i : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => emit i ++ emittedRange emit (i+1) n

/-- Starting at zero, the native ascending loop visits exactly the pure generator's
ordinal list. -/
theorem emittedRange_zero (emit : ℕ → List Bool) (n : ℕ) :
    emittedRange emit 0 n = (List.range n).flatMap emit := by
  have h (i n : ℕ) : emittedRange emit i n = (List.range' i n).flatMap emit := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp only [emittedRange, List.range'_succ, List.flatMap_cons, ih]
  rw [List.range_eq_range']; exact h 0 n

private theorem sweep_run (child : Fragment IO) (body env out : List Bool) (emit : ℕ → List Bool)
    (cost : ℕ → ℕ) (i n : ℕ)
    (h : ∀ j, i ≤ j → j < i+n → ∀ acc, ∃ t ≤ cost j, child.Runs t
      (io body (codeWord j.bits ++ env) acc) (io [] (codeWord j.bits ++ env) ((emit j).reverse ++ acc))) :
    ∃ t ≤ sweepCost body env cost i n,
      (Fragment.each (.inr .remaining) (iteration child)).Runs t (baseFrame body env out i n).store
        (baseFrame body env ((emittedRange emit i n).reverse ++ out) (i+n) 0).store := by
  induction n generalizing i out with
  | zero =>
    exact ⟨1, le_rfl, Fragment.each_empty _ _ _ rfl⟩
  | succ n ih =>
    obtain ⟨d,hd,hc⟩ := h i le_rfl (by omega) out
    obtain ⟨u,hu,hr⟩ := iteration_run child body env out ((emit i).reverse ++ out) (List.replicate n true) i hc
    obtain ⟨v,hv,ht⟩ := ih ((emit i).reverse ++ out) (i+1) (fun j hj hj' => h j (by omega) (by omega))
    refine ⟨1+u+v, ?_, ?_⟩
    · rw [sweepCost]; omega
    · simp only [emittedRange, List.reverse_append, List.append_assoc, show i+(n+1) = i+1+n by omega]
      apply Fragment.each_cons (u := (baseFrame body env ((emit i).reverse ++ out) (i+1) n).store)
        (rest := List.replicate n true) (by simp [baseFrame,Frame.store,List.replicate_succ]) _ ht
      rw [Frame.update_store]
      exact hr

/-- Decoding and releasing the preserved body and bounds. -/
def overheadDispatch (expr body : List Bool) (n : ℕ) : ℕ :=
  2*(7*expr.length+10) + (7*n+8)*n.bits.length+3 + 2*(2*n.bits.length+1) + 2*(2*body.length+1)

/-- The actual repeat instruction emits the concatenated private bytecode for all copies.
Expression time and child time refer to checked executions of the installed fragments. -/
theorem dispatch_run (evaluator child : Fragment IO) (expr body env out : List Bool)
    (n : ℕ) (emit : ℕ → List Bool) (cost : ℕ → ℕ) {e : ℕ}
    (he : evaluator.Runs e (io expr env out) (io n.bits env out))
    (hc : ∀ j < n, ∀ acc, ∃ t ≤ cost j, child.Runs t
      (io body (codeWord j.bits ++ env) acc) (io [] (codeWord j.bits ++ env) ((emit j).reverse ++ acc))) :
    ∃ t ≤ overheadDispatch expr body n + e + sweepCost body env cost 0 n,
      (dispatch evaluator child).Runs t (io (payload expr body) env out)
        (io [] env (((List.range n).flatMap emit).reverse ++ out)) := by
  let f : Frame := {row := payload expr body,env := env,out := out}
  let f₁ : Frame := {f with row := body, limit := expr}
  let f₂ : Frame := {f₁ with limit := n.bits}
  let newOut := ((List.range n).flatMap emit).reverse ++ out
  let f₃ := baseFrame body env newOut n 0
  obtain ⟨a,ha,ra⟩ := Fragment.split_run (src := (Sum.inl IO.row : Ports)) (dst := .inr .limit)
    (by simp) f.store expr body rfl rfl
  rw [Frame.update_store,Frame.update_store] at ra
  have rb : (evaluator.mount limitPorts).Runs e f₁.store f₂.store := by
    apply evaluator.runs_mount limitPorts_inj he
    · intro j; cases j <;> rfl
    · intro j; cases j <;> rfl
    · rintro (j|j) hj <;> cases j <;> first | rfl | exact (hj .row rfl).elim
  obtain ⟨b,hb,rc⟩ := loopBound_run (src := (Sum.inr Aux.limit : Ports)) (dst := .inr .remaining)
    (by simp) f₂.store n rfl rfl
  rw [Frame.update_store,Frame.update_store] at rc
  obtain ⟨d,hd,rd⟩ := sweep_run child body env out emit cost 0 n (fun j _ hj => hc j (by omega))
  rw [emittedRange_zero, Nat.zero_add] at rd
  obtain ⟨g,hg,rg⟩ := Fragment.erase_run (.inr .index) f₃.store
  rw [Frame.update_store] at rg
  obtain ⟨k,hk,rk⟩ := Fragment.erase_run (.inl .row) (baseFrame body env newOut 0 0).store
  rw [Frame.update_store] at rk
  refine ⟨a+(e+(b+(d+(g+k)))), ?_, ?_⟩
  · change g ≤ 2*(2*n.bits.length+1) at hg
    change k ≤ 2*(2*body.length+1) at hk
    unfold overheadDispatch; omega
  · have hi : f.store = Sum.elim (io (payload expr body) env out) (fun _ => []) := by
      funext k; rcases k with k|k <;> cases k <;> rfl
    have ho : ((baseFrame body env newOut 0 0).set (.inl .row) []).store =
        Sum.elim (io [] env newOut) (fun _ => []) := by
      funext k; rcases k with k|k <;> cases k <;> rfl
    rw [hi] at ra
    rw [ho] at rk
    apply Fragment.runs_hide
    exact Fragment.runs_seq _ _ ra (Fragment.runs_seq _ _ rb (Fragment.runs_seq _ _ rc
      (Fragment.runs_seq _ _ rd (Fragment.runs_seq _ _ rg rk))))

end CellMacro.Generator.Loop

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellLeafBit

/-! # Evaluating a parameter bit during private bytecode generation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open RationalHitting RationalHitting.StackLanguage CellSparse

private abbrev BitInput (d : ℕ) := (Address.Layout d × Address.Layout d) × List ℕ

private def literalWord (d : ℕ) (s : BitInput d) : BitWord :=
  ⟨(Op.literal ((Address.eval d (s.1.1,s.2)).testBit (Address.eval d (s.1.2,s.2)))).bits⟩

private theorem literalWord_poly (d : ℕ) : Poly (literalWord d) := by
  have hv : Poly (fun s : BitInput d => Address.eval d (s.1.1,s.2)) :=
    (Address.feasible d).comp (show Poly (fun s : BitInput d => (s.1.1,s.2)) by fun_prop)
  have hi : Poly (fun s : BitInput d => Address.eval d (s.1.2,s.2)) :=
    (Address.feasible d).comp (show Poly (fun s : BitInput d => (s.1.2,s.2)) by fun_prop)
  apply (Poly.cond (testBit_poly.comp (hv.pair hi))
    (StackLanguage.Poly.const (BitWord.mk (Op.literal true).bits)) (StackLanguage.Poly.const (BitWord.mk (Op.literal false).bits))).of_eq
  intro s
  dsimp [literalWord]
  cases (Address.eval d (s.1.1,s.2)).testBit (Address.eval d (s.1.2,s.2)) <;> rfl

private noncomputable def bitProcedure (d : ℕ) :
    Procedure (pairCode Coding.code Coding.code) BitWord.val (literalWord d) :=
  (literalWord_poly d).some

/-- Evaluate both expressions, select the requested binary digit, and emit its literal instruction. -/
noncomputable def bitLeaf (d : ℕ) : Fragment IO :=
  (pairCall (bitProcedure d)).seq fixedLeaf

/-- A polynomial in the combined binary syntax and lexical environment bounds the entire
instruction emission, regardless of the magnitude of its evaluated bit index. -/
noncomputable def bitClock (d : ℕ) : TimeBound := pairClock (bitProcedure d) + 10

/-- The selected bit is written to the output as reversed bytecode. Both expressions see
the same lexical indices and the caller's earlier output is preserved as a suffix. -/
theorem bitLeaf_run (d : ℕ) (v i : NatExpr) (env : List ℕ) (out : List Bool)
    (hv : Address.depth v ≤ d) (hi : Address.depth i ≤ d) :
    ∃ t ≤ (bitClock d).eval ((Coding.code ((Address.pack d v,Address.pack d i),env)).length+1),
      (bitLeaf d).Runs t (io (Coding.code (Address.pack d v,Address.pack d i)) (Coding.code env) out)
        (io [] (Coding.code env) ((Op.literal ((v.eval env).testBit (i.eval env))).bits.reverse ++ out)) := by
  obtain ⟨t,ht,hr⟩ := pairCall_run (bitProcedure d) (Address.pack d v,Address.pack d i) env out
  dsimp only [literalWord] at hr
  rw [Address.eval_pack v env hv, Address.eval_pack i env hi] at hr
  obtain ⟨u,hu,hs⟩ := fixedLeaf_run (Op.literal ((v.eval env).testBit (i.eval env))).bits (Coding.code env) out
  refine ⟨t+u, ?_, Fragment.runs_seq _ _ hr hs⟩
  simp only [bitClock, TimeBound.eval_add, TimeBound.eval_numeral]
  change u ≤ 4*2+2 at hu
  exact Nat.add_le_add ht hu

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellDirectoryRecords

/-! # Static syntax of the public wiring records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Nodes for the public wiring and profile rows, counting each static row once. -/
def Directory.recordMass (D : Directory) : ℕ :=
  D.records.length + (D.records.map Record.guardMassBound).sum + 1

/-- The numeric iteration counts do not multiply the syntax of a wiring row. -/
theorem Directory.recordGuards_mass_le (D : Directory) : D.recordGuards.mass ≤ D.recordMass := by
  rw [recordGuards, mass_sequence, List.length_map, List.map_map]
  have h (rs : List Record) :
      (rs.map (Stmt.mass ∘ recordGuard D.boxes)).sum ≤ (rs.map Record.guardMassBound).sum := by
    induction rs with
    | nil => rfl
    | cons r rs ih => exact Nat.add_le_add (recordGuard_mass_le D.boxes r) ih
  exact Nat.add_le_add_right (Nat.add_le_add_left (h _) _) _

/-- Scoping temporary guesses adds only the count of allocated flags to the numeric fields. -/
theorem field_localFlags (len : ℕ) (s : Stmt) :
    (localFlags len s).field = max len s.field := by
  simp [localFlags, Stmt.field, NatExpr.field, max_comm]

private theorem portFields {M B : ℕ} {p : Port} (hp : Profile.PortBound M p)
    (hM : M ≤ B) (hB : 1 ≤ B) : (p.expr (.index 1) (.index 0)).field ≤ B := by
  rcases hp with ⟨hb,hc,hl⟩
  simp only [Port.expr, NatExpr.field, max_le_iff]
  omega

/-- The largest wiring literal comes either from a bounded public port or from the
locally allocated prefix rectangle for a histogram. -/
theorem recordGuard_field_le (boxes : List (List Factor)) (r : Record) {M : ℕ}
    (hr : r.GuardBound M) : (recordGuard boxes r).field ≤ 100*(M+2)^3+1 := by
  let B := 100*(M+2)^3+1
  have hB : M+10 ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (M^2), Nat.zero_le (M^3)]
  change _ ≤ B
  cases r with
  | zero c l p =>
    obtain ⟨hc,hl,hp⟩ := hr
    apply max_le (hc.trans (by omega)) (max_le (hl.trans (by omega)) (Term.guard_field_le _ ?_ ?_))
    · exact portFields hp (by omega) (by omega)
    · change 2 ≤ B; omega
  | equal c l p q =>
    obtain ⟨hc,hl,hp,hq⟩ := hr
    apply max_le (hc.trans (by omega)) (max_le (hl.trans (by omega)) (Term.guard_field_le _ ?_ ?_))
    · rw [Term.fields_equal]
      exact ⟨portFields hp (by omega) (by omega), portFields hq (by omega) (by omega)⟩
    · change 9 ≤ B; omega
  | box id base c stride => exact Nat.zero_le _
  | profile c p w hist routes =>
    obtain ⟨hc,hw,hh,_,hs,hr⟩ := hr
    have hn : Profile.auxSize c hist.length ≤ (M+1)^3 := by
      change hist.length*((c+1)*(c+1)) ≤ _
      calc
        _ ≤ (M+1)*((M+1)*(M+1)) := by gcongr; omega
        _ = _ := by ring
    rw [recordGuard,profileRow,field_localFlags]
    apply max_le (hn.trans ?_) (Profile.profileGen_field_le (Nat.zero_le _) hn hc hw hh hs hr)
    nlinarith [Nat.zero_le (M^2), Nat.zero_le (M^3)]

/-- All wiring rows obey a common cubic literal bound. -/
theorem Directory.recordGuards_field_le (D : Directory) {M : ℕ} (h : ∀ r ∈ D.records, r.GuardBound M) :
    D.recordGuards.field ≤ 100*(M+2)^3+1 := by
  apply field_sequence_le
  intro s hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  exact recordGuard_field_le _ _ (h _ hr)

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACompactNative

/-!
# The private multitape call on compact cell arguments

An installed routine receives precisely the fixed-width bits read by the burst.
Its finite table decodes their framing, runs the sparse generator, reverses its
output and executes the signed cell checks. The length parameter supplies the
published private clock. A malformed or overlong call contributes no extra path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro.Generator VPVNP.BurstRAM TeamPrivateTape

/-- The real preparation machine uses the framed-input decoder before the fixed generator. -/
def frontend (generate : Fragment IO) : Fragment IO :=
  prepare (CompactFrame.decode IO.env IO.row) generate

/-- Total stack-clock allowance before simulating with two native transitions per step. -/
def stackClock (n : ℕ) := n^25 / 2

/-- Inclusive private transition limit, with a final fuel tick for observing halt. -/
def nativeClock (n : ℕ) := n^25+1

/-- Successful replay performs at most the paper's stated number of transitions. -/
theorem time_le_of_lt_nativeClock {n t : ℕ} (h : t < nativeClock n) : t ≤ n^25 := Nat.le_of_lt_succ h

/-- The fixed set of tape heads, including generator work stacks. -/
abbrev tapeCount (generate : Fragment IO) := Fintype.card (IO ⊕ (frontend generate).Scratch)

/-- Physical tape numbering of the finite private implementation. -/
noncomputable def tapePorts (generate : Fragment IO) := Fintype.equivFin (IO ⊕ (frontend generate).Scratch)

/-- Finite symbol-level tape table for the complete compact-input machine. -/
noncomputable def tapeTable (generate : Fragment IO) :=
  CellMacro.StackTape.table (tapePorts generate) (program (frontend generate)) (negative (frontend generate))

/-- Initial control of the compiled private routine. -/
def entry (generate : Fragment IO) : CellMacro.StackTape.Control (Label (frontend generate)) (tapeCount generate) :=
  .ready (.inl (frontend generate).body.body.entry)

/-- The runtime bit planes receive the actual concatenation of the burst's little-endian words. -/
noncomputable def inputTracks {w : ℕ} (generate : Fragment IO) (words : List (Word w)) :=
  tracks CellDispatch.PrivateCell.alphabet (input none some (tapePorts generate (.inl .env))
    (TeamPrivateCall.inputBits words))

/-- Clocked replay on the actual private guesses, on the selected signed tape table. -/
noncomputable def execute {w : ℕ} (generate : Fragment IO) (n : ℕ) (words : List (Word w))
    (bits : List Bool) : Option TeamRAM.Sign :=
  (TeamPrivateCall.evaluate (trackTable CellDispatch.PrivateCell.alphabet (tapeTable generate))
    (nativeClock n) (entry generate) (inputTracks generate words) bits).map
    (fun p => TeamPrivateCall.sign p.1)

/-- Install the compact, clocked private cell machine at the directory dispatch entry point. -/
noncomputable def install {w : ℕ} (generate : Fragment IO) (n : ℕ)
    (routines : TeamOpcode.Macros w 8) : TeamOpcode.Macros w 8 :=
  Function.update routines 0 (execute generate n)

private theorem extend_stops {Q : Type} {k : ℕ} (P : Table Q k)
    {fuel more : ℕ} {q : Q} {t : Fin k → Track} (h : TeamPrivateValue.Stops P fuel q t)
    (le : fuel ≤ more) : TeamPrivateValue.Stops P more q t ∧ paths P more q t = paths P fuel q t := by
  induction fuel generalizing more q t with
  | zero => exact h.elim
  | succ f ih =>
    cases more with
    | zero => omega
    | succ g =>
      have fg : f ≤ g := Nat.le_of_succ_le_succ le
      cases op : P q (heads t) with
      | halt a b => simp [TeamPrivateValue.Stops,paths,op]
      | one c =>
        have h' := ih (q := c.next) (t := c.apply t) (by simpa only [TeamPrivateValue.Stops,op] using h) fg
        simpa only [TeamPrivateValue.Stops,paths,op] using h'
      | two l r =>
        obtain ⟨hl,hr⟩ : TeamPrivateValue.Stops P f l.next (l.apply t) ∧ TeamPrivateValue.Stops P f r.next (r.apply t) :=
          by simpa only [TeamPrivateValue.Stops,op] using h
        obtain ⟨sl,vl⟩ := ih hl fg
        obtain ⟨sr,vr⟩ := ih hr fg
        simp only [TeamPrivateValue.Stops,paths,op,sl,sr,vl,vr,and_self]

/-- Native signed evaluation of a packed sparse descriptor. The decoder's budget
depends only on the words read from the burst. Generator work, the private reverse
sweep and the signed instruction stream are charged against the native clock. -/
theorem packed_value {w : ℕ} (generate : Fragment IO) (n : ℕ) (hw : 0 < w)
    (payload : List Bool) (ops : List CellMacro.Op) {genCost : ℕ}
    (expand : generate.Runs genCost (io payload [] []) (io [] [] (CellMacro.stream ops).reverse))
    (time : 2 * (3*((CompactFrame.pack w payload).length*w) + genCost +
      (2*(CellMacro.stream ops).length+1) + CellMacro.budget ops) ≤ n^25) :
    let table := trackTable CellDispatch.PrivateCell.alphabet (tapeTable generate)
    let startTracks := inputTracks generate (CompactFrame.pack w payload)
    TeamPrivateValue.Stops table (nativeClock n) (entry generate) startTracks ∧
      paths table (nativeClock n) (entry generate) startTracks = CellMacro.value ops ⟨true,false⟩ [] := by
  let words := CompactFrame.pack w payload
  let wire := TeamPrivateCall.inputBits words
  let prep := frontend generate
  obtain ⟨a,ha,parsed⟩ := CompactFrame.decode_packed (src := IO.env) (dst := IO.row) (by decide) hw payload
    (io [] wire []) rfl rfl
  have image : Function.update (Function.update (io [] wire []) IO.env []) IO.row payload = io payload [] [] := by
    funext i; cases i <;> simp [io]
  rw [image] at parsed
  have r := prefix_run (CompactFrame.decode IO.env IO.row) generate parsed expand
  have lim : a + (genCost + (2*(CellMacro.stream ops).length+1)) + CellMacro.budget ops ≤ stackClock n := by
    unfold stackClock
    omega
  have stack := stack_value prep wire ops r lim
  let nativeInput := input (none : Option Bool) some (tapePorts generate (.inl .env)) wire
  have bank : CellMacro.StackTape.values (tapePorts generate) nativeInput = prep.bank (io [] wire []) := by
    rw [CellMacro.StackTape.values_input]
    funext p
    cases p with
    | inl i => cases i <;> simp [Fragment.bank,io]
    | inr j => simp [Fragment.bank]
  have sim := CellMacro.StackTape.simulation (tapePorts generate) (program prep) (negative prep)
    (stackClock n) (.inl prep.body.body.entry) nativeInput
  rw [bank] at sim
  have small := (TeamPrivateValue.track_stops_iff CellDispatch.PrivateCell.alphabet (tapeTable generate) _ (entry generate) nativeInput).2 (sim.1.2 stack.1)
  have extend := extend_stops _ small (show 2*stackClock n ≤ nativeClock n from (Nat.mul_div_le ..).trans (Nat.le_succ _))
  exact ⟨extend.1, extend.2.trans ((track_paths CellDispatch.PrivateCell.alphabet (tapeTable generate) _ (entry generate) nativeInput).trans
      (sim.2.trans stack.2))⟩

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankPacket

/-! # Public word programs for sparse record packets

The static shape includes the tags, list lengths, and fixed port strides.
Variable fields are binary word expressions. Compiling the shape produces
the actual flat word sequence read by the packet parser.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open Word CellSparse ParseBatchSort VPVNP.VerifierNetwork

/-- Three computed operands of a sparse port. -/
structure PortCode (I : Type*) where
  /-- First bit of the port in the cell-local bank. -/
  base : WidthExpr I
  /-- Increment between the starts of consecutive copies. -/
  copyStride : WidthExpr I
  /-- Increment between adjacent lanes of a copy. -/
  laneStride : WidthExpr I

/-- The packet's two scalar operands and two ports of a compact feeder route. -/
structure RouteCode (I : Type*) where
  /-- Histogram letter served by this route. -/
  term : WidthExpr I
  /-- Number of one-copy lanes on this feeder. -/
  lanes : WidthExpr I
  /-- Port of the gathered exterior bundle. -/
  original : PortCode I
  /-- Port indexed by occurrence in the chosen subsequence. -/
  compact : PortCode I

/-- The four sparse record shapes with public arithmetic operands. -/
inductive RecordCode (I : Type*) where
  | zero (copies width : WidthExpr I) (p : PortCode I)
  | equal (copies width : WidthExpr I) (src dst : PortCode I)
  | box (id base copies stride : WidthExpr I)
  | profile (copies : WidthExpr I) (selector : PortCode I) (width : WidthExpr I)
      (hist : List (WidthExpr I)) (routes : List (RouteCode I))

variable {I : Type*} (x : I → ℕ)

/-- Read three computed words as a port in the owning cell's bank. -/
def PortCode.read (p : PortCode I) : Port := ⟨p.base.eval x,p.copyStride.eval x,p.laneStride.eval x⟩

/-- Read the compact routing rule assembled from its public words. -/
def RouteCode.read (r : RouteCode I) : Route :=
  ⟨r.term.eval x,r.lanes.eval x,r.original.read x,r.compact.read x⟩

/-- Actual record produced by a static row shape at these operand values. -/
def RecordCode.read : RecordCode I → Record
  | .zero n w p => .zero (n.eval x) (w.eval x) (p.read x)
  | .equal n w s t => .equal (n.eval x) (w.eval x) (s.read x) (t.read x)
  | .box i b n d => .box (i.eval x) (b.eval x) (n.eval x) (d.eval x)
  | .profile n s w h rs => .profile (n.eval x) (s.read x) (w.eval x) (h.map (WidthExpr.eval x)) (rs.map (RouteCode.read x))

private def portWords (p : PortCode I) := [p.base,p.copyStride,p.laneStride]

private def routeWords (r : RouteCode I) := [r.term,r.lanes] ++ portWords r.original ++ portWords r.compact

/-- The exact tagged wire representation before evaluation of the public operands. -/
def RecordCode.words : RecordCode I → List (WidthExpr I)
  | .zero n w p => [.const 0,n,w] ++ portWords p
  | .equal n w s t => [.const 1,n,w] ++ portWords s ++ portWords t
  | .box i b n d => [.const 2,i,b,n,d]
  | .profile n s w h rs =>
      [.const 3,n] ++ portWords s ++ [w] ++ (.const h.length :: h) ++
        (.const rs.length :: rs.flatMap routeWords)

private theorem routeWords_eval (r : RouteCode I) :
    (routeWords r).map (WidthExpr.eval x) = Packet.route (r.read x) := rfl

/-- The arithmetic word list serializes exactly one real typed packet record. -/
theorem RecordCode.words_eval (r : RecordCode I) :
    r.words.map (WidthExpr.eval x) = Packet.record (r.read x) := by
  cases r with
  | zero | equal | box => rfl
  | profile n s w h rs =>
    simp only [words,read,Packet.record,Packet.vector,Packet.fieldList,List.map_append,
      List.map_cons,List.map_nil,WidthExpr.eval,List.length_map,List.map_flatMap,List.flatMap_map]
    congr 2

/-- The static, flattened expressions for a length-prefixed record list. -/
def tape (rows : List (RecordCode I)) : List (WidthExpr I) :=
  .const rows.length :: rows.flatMap RecordCode.words

/-- Executing the flat tape gives the exact record-count word and payload of the typed packet. -/
theorem tape_eval (rows : List (RecordCode I)) :
    (tape rows).map (WidthExpr.eval x) = Packet.fieldList Packet.record (rows.map (RecordCode.read x)) := by
  simp only [tape,Packet.fieldList,List.map_cons,List.length_map,List.map_flatMap,List.flatMap_map,
    WidthExpr.eval]
  congr 1
  apply List.flatMap_congr
  intro r _
  exact r.words_eval x

variable [Fintype I]

/-- A gate list emits every word of every typed site packet. The input frame,
which can compute addresses shared by many records, is charged only once. -/
theorem exists_tapeFrame {S σ : Type*} [Fintype S] [Fintype σ] (rows : S → List (RecordCode I)) (w : ℕ)
    (source : Frame σ (S × I × Fin w)) :
    let O := Σ s : S, Fin (tape (rows s)).length
    ∃ f : Frame σ (O × Fin w),
      f.size ≤ source.size + 1 + (∑ z : O, (tape (rows z.1))[z.2].nodes) * (100*(w+1)^2) ∧
      ∀ x (z : O),
        let fields := fun i => value (fun j => source.eval x (z.1,i,j))
        (tape (rows z.1))[z.2].Fits w fields →
        value (fun j => f.eval x (z,j)) = (Packet.fieldList Packet.record
          ((rows z.1).map (RecordCode.read fields)))[z.2.val]?.getD 0 := by
  classical
  intro O
  let leaf (z : O) := ((tape (rows z.1))[z.2].frame w).subst
    (Frame.initial (fun i : I × Fin w => (z.1,i)))
  obtain ⟨joint,hs,he⟩ := Crossing.exists_parallelFrames leaf
  let pins (i : O × Fin w) : Σ _ : O, Fin w := ⟨i.1,i.2⟩
  refine ⟨(joint.select pins).subst source, ?_, ?_⟩
  · have hl (z : O) : (leaf z).size ≤ (tape (rows z.1))[z.2].nodes * (100*(w+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (tape (rows z.1))[z.2].frame_size w
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hl t)
    rw [← Finset.sum_mul] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    exact (Nat.add_le_add_left (hs.trans (Nat.add_le_add_left hsum 1)) _).trans_eq (by omega)
  · intro x z fields hfit
    let input := fun p : I × Fin w => source.eval x (z.1,p)
    have hv : (fun j => ((joint.select pins).subst source).eval x (z,j)) =
        ((tape (rows z.1))[z.2].frame w).eval input := by
      funext j
      simp [pins,he,leaf,input]
      congr 1
      funext k
      simp
    rw [hv,(tape (rows z.1))[z.2].frame_value w input hfit, ← tape_eval fields (rows z.1)]
    simp [fields,input]

end Packing.BankPacket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACompactWrite

/-!
# Native compact descriptor writer

The counted loop packs the payload into consecutive little-endian words. One
final store supplies the zero terminator and padding, including the case where
the payload ends exactly on a word boundary.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactWrite

open VPVNP.BurstRAM Packing.Directory.ISA

variable {w src dst : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem setup_run (s : Bank w) (m : Memory w) (N : ℕ) (words : ℕ → ℕ)
    (hw : 0 < w) (width : readings s 2 = w) (source : readings s 3 = src)
    (length : readings s 4 = N) (destination : readings s 5 = dst) :
    BoundedRun pub macros setup s m setup.slots (fun z =>
      Ready w src N dst 0 z ∧ At w dst words (readings m) 0 z) := by
  have one : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup, Code.block, Code.fixedSafe, Code.safeReadOnly, one]
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  constructor <;> constructor <;>
    simp (config := {decide := true}) [setup, Code.block, Code.fixedEval, Code.evalNat,
      NatState.ofWords, width, source, length, destination]
  · omega
  · funext a
    simp [image]

private theorem image_eq_putWords (m : Memory w) (xs : List (Word w)) (dst : ℕ) :
    image (fun i => (xs[i]?.getD 0).val) (readings m) dst xs.length =
      readings (putWords m dst xs) := by
  funext a
  by_cases ha : dst ≤ a ∧ a-dst < xs.length
  · let i : Fin xs.length := ⟨a-dst, ha.2⟩
    have eq : dst + i.val = a := Nat.add_sub_of_le ha.1
    have hv := putWords_read m dst xs i
    rw [eq] at hv
    simp [image, readings, ha, hv, i]
  · simp [image, ha, readings, putWords_outside m dst a xs (by omega)]

private theorem finish_run (xs : List Bool) (original : Memory w) (hw : 0 < w)
    (s : Bank w) (m : Memory w)
    (h : At w dst (targetWords w xs) (readings original) (2*xs.length) (.ofWords s m)) :
    BoundedRun pub macros (.store 7 9) s m 1
      (fun z => z.mem = readings (putWords original dst (CompactFrame.pack w xs)) ∧
        z.reg 7 = dst + (2*xs.length)/w) := by
  let j := 2*xs.length
  have full : targetWords w xs (j/w) % 2^(j%w) = targetWords w xs (j/w) :=
    CompactFrame.last_partial hw xs
  have len : j/w+1 = (CompactFrame.pack w xs).length := by
    rw [CompactFrame.length_pack, ← CompactFrame.wordCount, CompactFrame.wordCount_terminator hw]
  apply ((Code.store 7 9).runFixed pub macros s m trivial).mono le_rfl
  rintro _ rfl
  refine ⟨?_,h.address⟩
  change Function.update (NatState.ofWords s m).mem ((NatState.ofWords s m).reg 7)
    ((NatState.ofWords s m).reg 9) = _
  rw [h.memory, h.address, h.value, full, image_succ, len]
  exact image_eq_putWords ..

/-- Starting from the four caller registers, the complete physical program writes
the exact packed descriptor and preserves every other address. -/
theorem writer_run_cursor (s : Bank w) (m : Memory w) (xs : List Bool) (hw : 0 < w)
    (width : readings s 2 = w) (base : readings s 3 = src) (length : readings s 4 = xs.length)
    (destination : readings s 5 = dst) (source : Source m src xs)
    (separate : Disjoint src xs.length dst (CompactFrame.pack w xs).length)
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w xs).length ≤ 2^w) :
    BoundedRun pub macros writer s m (setup.slots + (step.slots+1)*xs.length + 2)
      (fun z => z.mem = readings (putWords m dst (CompactFrame.pack w xs)) ∧
        z.reg 7 = dst + (2*xs.length)/w) := by
  let I (i : ℕ) (z : NatState) :=
    Ready w src xs.length dst i z ∧ At w dst (targetWords w xs) (readings m) (2*i) z
  have start : BoundedRun pub macros setup s m setup.slots (I 0) := by
    simpa only [I, Nat.mul_zero] using
      setup_run (pub := pub) (macros := macros) s m xs.length (targetWords w xs) hw width base length destination
  have each (i : ℕ) (hi : i < xs.length) (u : Bank w) (mu : Memory w) (h : I i (.ofWords u mu)) :=
    step_run (pub := pub) (macros := macros) xs m hw hi source separate srcFit dstFit h.1 h.2
  have loop (u : Bank w) (mu : Memory w) (h : I 0 (.ofWords u mu)) :=
    run_counted_loop pub macros 6 4 step xs.length step.slots I
      (fun _ _ h => ⟨h.1.index,h.1.length⟩) each 0 (Nat.zero_le _) u mu h
  have run := start.seq fun u mu h => (loop u mu h).seq fun t mt ht =>
    finish_run xs m hw t mt ht.2
  exact run.mono (by rw [Nat.sub_zero, Nat.mul_comm xs.length]; omega) (fun _ h => h)

/-- The packed-word memory after running the complete physical writer. -/
theorem writer_run (s : Bank w) (m : Memory w) (xs : List Bool) (hw : 0 < w)
    (width : readings s 2 = w) (base : readings s 3 = src) (length : readings s 4 = xs.length)
    (destination : readings s 5 = dst) (source : Source m src xs)
    (separate : Disjoint src xs.length dst (CompactFrame.pack w xs).length)
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w xs).length ≤ 2^w) :
    BoundedRun pub macros writer s m (setup.slots + (step.slots+1)*xs.length + 2)
      (fun z => z.mem = readings (putWords m dst (CompactFrame.pack w xs))) := by
  exact (writer_run_cursor s m xs hw width base length destination source separate srcFit dstFit).mono le_rfl
    (fun _ h => h.1)

/-- The actual returned word memory is the chronological store of the packed array. -/
theorem writer_runs (s : Bank w) (m : Memory w) (xs : List Bool) (hw : 0 < w)
    (width : readings s 2 = w) (base : readings s 3 = src) (length : readings s 4 = xs.length)
    (destination : readings s 5 = dst) (source : Source m src xs)
    (separate : Disjoint src xs.length dst (CompactFrame.pack w xs).length)
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w xs).length ≤ 2^w) :
    ∃ es t, Runs pub macros writer s m es t (putWords m dst (CompactFrame.pack w xs)) ∧
      traceCost es ≤ setup.slots + (step.slots+1)*xs.length + 2 := by
  obtain ⟨es,t,mt,run,cost,mem⟩ :=
    writer_run (pub := pub) (macros := macros) s m xs hw width base length destination source separate srcFit dstFit
  have exactMemory : mt = putWords m dst (CompactFrame.pack w xs) :=
    funext fun i => Fin.ext (congrFun mem i)
  exact ⟨es,t,exactMemory ▸ run,cost⟩

end RoutingISA.CompactWrite

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverPackRowFrame

/-! # Exact tile and relative metadata of a moved pack row

The circuit reads a relative catalog index, a tuple of shared posttranslations
and a deep tile address. It emits both the moved tile and all finite metadata
bits in one shared frame. Instantiating the finite tables by geometric carries
and relative-frame predicates computes the actual results on representatives,
including tie-resolved tile boundaries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

/-- Input wires of a single typed pack row, with its common deck translation. -/
def rowInput {T : Type*} [DecidableEq T] {q l z : ℕ} (t : T)
    (shift : Fin q → Deck l) (x : Fin q → Deck z) : T ⊕ (ProductSlots q l ⊕ ProductSlots q z) → Bool :=
  Sum.elim (fun u => decide (u=t)) (Sum.elim (productWires l shift) (productWires z x))

/-- One polynomial bound covers all finite displacement and metadata tables.
The output is the moved tile together with every low-residue metadata bit. -/
theorem packRow_frames {T I : Type*} [Fintype T] [DecidableEq T] [Fintype I] {q a : ℕ}
    {g : Fin q → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) :
    ∃ C e : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (perm : Equiv.Perm (Fin q))
      (offset : T → Fin q → Deck (1+2*a) → Deck (d+2*a))
      (table : T → (Fin q → Deck (1+2*a)) → I → Bool),
      ∃ f : Frame (T ⊕ (ProductSlots q (d+2*a) ⊕ ProductSlots q (d+2*a+2*a)))
        (ProductSlots q (d+2*a) ⊕ I), f.size ≤ C*(d+1)^e ∧ ∀ t shift x,
      f.eval (rowInput t shift x) =
        Sum.elim (productWires _ (translatedProductPlacement hg hd perm (offset t) shift x))
          (table t (fun i => deckReduction (show 1+2*a ≤ d+2*a+2*a by omega) (x i))) := by
  obtain ⟨P,p,hP⟩ := descriptorPlacement_frames (T := T) hg
  obtain ⟨M,m,hM⟩ := productMetadataFrames (T := T) (I := I) q (1+2*a)
  let zt : TimeBound := TimeBound.variable + .const (2*a+2*a)
  let cost : TimeBound := .const P * TimeBound.variable^p + .const M * zt^m
  obtain ⟨C,e,_,_,hc⟩ := cost.growth
  refine ⟨C,e,?_⟩
  intro d hd perm offset table
  let z := d+2*a+2*a
  have hk : 1+2*a ≤ z := by dsimp [z]; omega
  obtain ⟨place,hp,hep⟩ := hP d hd perm offset
  obtain ⟨lookup,hm,hem⟩ := hM z hk table
  let pick (i : T ⊕ ProductSlots q z) : T ⊕ (ProductSlots q (d+2*a) ⊕ ProductSlots q z) :=
    i.elim Sum.inl (Sum.inr ∘ Sum.inr)
  let get := Frame.initial pick
  refine ⟨Crossing.parallelFrame place (lookup.subst get), ?_, ?_⟩
  · have hz : zt.eval (d+1) = z+1 := by simp [zt,z]; omega
    have h := hc (d+1) (by omega)
    simp only [cost,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,
      TimeBound.eval_variable,TimeBound.eval_const,hz] at h
    simpa only [Crossing.parallelFrame_size,Frame.subst_size,get,Frame.initial_size,zero_add] using
      (Nat.add_le_add hp hm).trans h
  · intro t shift x
    have hget : get.eval (rowInput t shift x) = metadataInput z t x := by
      funext i
      cases i <;> simp [get,pick,rowInput,metadataInput,productWires]
    funext i
    cases i with
    | inl i => exact (Crossing.parallelFrame_eval_inl ..).trans (congrFun (hep t shift x) i)
    | inr i =>
      rw [Crossing.parallelFrame_eval_inr,Frame.subst_eval,hget,hem]
      rfl

set_option maxHeartbeats 1200000 in
/-- The complete per-row geometric computation. The relative type supplies
the frame in each source factor, and any finite classification of the moved
relative frames (for example the segment or bin) is emitted alongside the
true translated tile. The polynomial bound is uniform in all these tables. -/
theorem geometricPackRow_frames {T I : Type*} [Fintype T] [DecidableEq T] [Fintype I] {q a : ℕ}
    {g : Fin q → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) :
    ∃ C e : ℕ, ∀ (d : ℕ) (_ : 1 ≤ d) (perm : Equiv.Perm (Fin q))
      (relative : T → Fin q → Cover.Frame.SL) (classify : T → (Fin q → Cover.Frame.SL) → I → Bool),
      ∃ f : Frame (T ⊕ (ProductSlots q (d+2*a) ⊕ ProductSlots q (d+2*a+2*a)))
        (ProductSlots q (d+2*a) ⊕ I), f.size ≤ C*(d+1)^e ∧ ∀ t (shift x : Fin q → gamma 1),
        let moved (i : Fin q) := gammaSL 1 (shift i) *
          (g i * (gammaSL 1 (x (perm i)) * relative t (perm i)))
        f.eval (rowInput t (fun i => (shift i : Deck (d+2*a))) (fun i => (x i : Deck (d+2*a+2*a)))) =
          Sum.elim (productWires _ fun i => (Cover.Frame.frameCarry (moved i) : Deck (d+2*a)))
            (classify t fun i => Cover.Frame.relativeFrame (moved i)) := by
  obtain ⟨C,e,hr⟩ := packRow_frames (T := T) (I := I) hg
  refine ⟨C,e,?_⟩
  intro d hd perm relative classify
  let offset (t : T) (i : Fin q) (low : Deck (1+2*a)) : Deck (d+2*a) :=
    (Cover.Frame.frameCarry (Cover.Frame.movedLowFrame (g i) low (relative t (perm i))) : Deck (d+2*a))
  let table (t : T) (low : Fin q → Deck (1+2*a)) := classify t (fun i =>
    Cover.Frame.relativeFrame (Cover.Frame.movedLowFrame (g i) (low (perm i)) (relative t (perm i))))
  obtain ⟨f,hs,he⟩ := hr d hd perm offset table
  refine ⟨f,hs,?_⟩
  intro t shift x
  dsimp only
  rw [he,translatedProductPlacement_geometric hg hd perm (relative t) shift x]
  congr 1
  apply congrArg (classify t)
  funext i
  rw [Cover.Frame.relativeFrame_translate,Cover.Frame.moved_relative_eq (hg i)]
  rfl

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicEndpointMerge

/-! # Merging the old-band and seed-bank cable circuits in stable row order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing StaticRows VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] {B σ : Type*} [Fintype B] [Fintype σ]
variable {n nSeeds s w : ℕ} (seed : A ≃ Fin nSeeds)

/-- A next-stage input table together with the occupancy bit of every cable candidate. -/
abbrev Next (B : Type*) (s n w : ℕ) := Inputs B s n w w ⊕ Fin n

private abbrev Wires (B A : Type*) (s n w : ℕ) :=
  (Fin s × B) ⊕ (Serializer.Row n D × Serializer.Output w) ⊕
    (A × TemplateEdge e × Packing.BankCircuit.Column × Fin w) ⊕ Unit

/-- Bank serializer column read by the corresponding field of the complete cable table. -/
def bankColumn : Serializer.Column → Packing.BankCircuit.Column
  | .src => .source | .dst => .destination | .width => .width

private def columnPin (r : Serializer.Row n D ⊕ (A × TemplateEdge e)) (col : Serializer.Column) (j : Fin w) :
    Wires e B A s n w :=
  r.elim (fun t => .inr (.inl (t,.inr (col,j)))) (fun t => .inr (.inr (.inl (t.1,t.2,bankColumn col,j))))

private noncomputable def pin : Next B s (edgeCapacity e n nSeeds) w → Wires e B A s n w
  | .inl (.inl t) => .inl t
  | .inl (.inr (i,.inl j)) => columnPin e ((candidateEquiv e n seed).symm i) .width j
  | .inl (.inr (i,.inr (true,j))) => columnPin e ((candidateEquiv e n seed).symm i) .src j
  | .inl (.inr (i,.inr (false,j))) => columnPin e ((candidateEquiv e n seed).symm i) .dst j
  | .inr i => ((candidateEquiv e n seed).symm i).elim (fun r => .inr (.inl (r,.inl ()))) (fun _ => .inr (.inr (.inr ())))

variable (sites : Frame σ (Fin s × B))
variable (old : Frame σ (Serializer.Row n D × Serializer.Output w))
variable (bank : Frame σ (A × TemplateEdge e × Packing.BankCircuit.Column × Fin w))

private noncomputable def present (σ : Type*) [Fintype σ] : Frame σ Unit :=
  (Frame.initial (Empty.elim : Empty → σ)).step fun _ => .const true

/-- Emit the site table, padded source and target IDs, widths, and occupancy as one Boolean frame.
All fully populated seed rectangles share a single constant occupancy gate. -/
noncomputable def merge : Frame σ (Next B s (edgeCapacity e n nSeeds) w) :=
  (parallelFrame sites (parallelFrame old (parallelFrame bank (present σ)))).select (pin e seed)

/-- Fixed permutation and field wiring charge at most one gate beyond the producing frames. -/
theorem merge_size : (merge e seed sites old bank).size ≤ sites.size + old.size + bank.size + 1 := by
  have hp : (present σ).size ≤ 1 := by
    simpa [present] using Frame.step_size_le (Frame.initial (Empty.elim : Empty → σ))
      (fun _ : Unit => .const true) 1 (fun _ => le_rfl)
  simp only [merge,Frame.select_size,parallelFrame_size]
  omega

variable (x : σ → Bool)

/-- Site payloads are forwarded without changes to their public names or bits. -/
theorem merge_site (i : Fin s) (j : B) :
    (merge e seed sites old bank).eval x (.inl (.inl (i,j))) = sites.eval x (i,j) := by
  simp [merge,pin]

/-- An old band's occupancy remains the computed enable bit, even for a zero-width live hook. -/
theorem merge_present_old (r : Serializer.Row n D) :
    (merge e seed sites old bank).eval x (.inr (candidateEquiv e n seed (.inl r))) = old.eval x (r,.inl ()) := by
  simp [merge,pin]

/-- Every cable in the fixed seed template is present on every accepted histogram branch. -/
theorem merge_present_bank (a : A) (u : TemplateEdge e) :
    (merge e seed sites old bank).eval x (.inr (candidateEquiv e n seed (.inr (a,u)))) = true := by
  simp [merge,pin,present,StatementCircuit.Expr.eval]

/-- Pin of a width or endpoint ID in a complete public table. -/
def fieldPin {B : Type*} {s n w : ℕ} (i : Fin n) (col : Serializer.Column) (j : Fin w) : Inputs B s n w w :=
  match col with
  | .width => .inr (i,.inl j)
  | .src => .inr (i,.inr (true,j))
  | .dst => .inr (i,.inr (false,j))

/-- The three numeric fields in an old-band row are the outputs of that band serializer. -/
theorem merge_field_old (r : Serializer.Row n D) (col : Serializer.Column) :
    value (fun j => (merge e seed sites old bank).eval x (.inl (fieldPin (candidateEquiv e n seed (.inl r)) col j))) =
      value (fun j => old.eval x (r,.inr (col,j))) := by
  apply congrArg value
  funext j
  cases col <;> simp [merge,pin,fieldPin,columnPin]

/-- The source, target and width words in a seed row are the actual compiled bank fields. -/
theorem merge_field_bank (a : A) (u : TemplateEdge e) (col : Serializer.Column) :
    value (fun j => (merge e seed sites old bank).eval x (.inl (fieldPin (candidateEquiv e n seed (.inr (a,u))) col j))) =
      value (fun j => bank.eval x (a,u,bankColumn col,j)) := by
  apply congrArg value
  funext j
  cases col <;> simp [merge,pin,fieldPin,columnPin]

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueEntryScalarReader

/-! # A single polynomial-size entry reader for all field coefficients

The word-bank interpretation here is the additive prime-field basis encoding, with one
word per coefficient. The sum ranges over actual binary guesses. It therefore supplies
the arbitrary-scalar computation in Lemma 10.1 independently of the multiplicative
gadget encoding needed later for §11.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifier

open VPVNP ExactQuantumFactoring Module ResidueEntryBudget ResidueEntryInput
open ResidueFourier ResiduePins ResidueBox ResidueIndex ResidueEntryOutput
open ResidueEntryVerifierCore ResidueEntryField
open scoped BigOperators Classical

/-- A single shared bounded Boolean circuit for all arbitrary scalar queries at the
given scale, with canonical additive basis coordinates and an exact prime-field count. -/
def ScalarEntryReader {σ ι E : Type*} [Fintype σ] [Fintype ι] [Field E] [Fintype E]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] {D : ℕ} (BE : Basis (Fin D) (ZMod p) E)
    (q : ℕ) (hq : 0 < q) (H s : ℕ) (g : ι → MvPolynomial (Option σ) E) : Prop :=
    let width := (q-1) * ∑ t, (g t).totalDegree
    let idx := workWidth q H width
    let h := Fintype.card (Option σ)
    let b := Nat.clog 2 p
    let w := b+1
    ∃ N ≤ Fintype.card E * (width+1), width < N-1 ∧
      ∃ d, D ≤ Nat.clog 2 N ∧ d ≤ Nat.clog 2 N ∧ p ≤ N ∧
      ∃ circuit : BooleanNetwork (Fintype.card (Input σ idx D (Fin D) b d w b)) 1,
        circuit.net.count ≤ jointBudget h idx D d w D b
          (entryGateBudget (Fintype.card ι) h s (q-1).size (N-1-1).size idx + D*(2*b+2)+1) ∧
        ∀ (a : E) (μ : Exponent σ), Fits H μ → ∀ i j : Index (Fin D) σ H,
          (∑ guess : Guess σ d w b → Bool, if circuit.eval (number (Sum.elim
            (encodeQuery idx H b i.2.val μ j.2.val i.1 j.1 (fun l => (BE.coord l a).val)) guess)) 0
            then (1 : ZMod p) else 0) = weights BE H q hq g (.id E) μ a i j

/-- The concrete arbitrary-scalar reader on the bounded interpolation extension.
Both the field and the Boolean network are fixed before the coefficient, monomial
and two pin indices are supplied. -/
theorem exists_scalar_reader {σ ι E : Type*} [Fintype σ] [Fintype ι] [Field E] [Fintype E]
    (p : ℕ) [Fact p.Prime] [CharP E p] [Algebra (ZMod p) E] {D : ℕ}
    (BE : Basis (Fin D) (ZMod p) E) (q H s : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (hg : ∀ t, circuitSize (g t) ≤ s) :
    ScalarEntryReader BE q hq H s g := by
  unfold ScalarEntryReader
  intro width idx h b w
  obtain ⟨K, hK, hfin, hAlgebra, φ, d, BK, hfield, hcard, hD, hd, hpN⟩ :=
    exists_bounded_grid_basis p BE width
  let N := Fintype.card K
  have hsize : Fintype.card Kˣ = N-1 := Fintype.card_units K
  have hp : p < 2^w := (dimensions_le BK (Nat.le_pow_clog Nat.one_lt_two N)).2.2
  choose π hπ using fun j => exists_coordinate_extension p φ (BE.coord j)
  obtain ⟨k, hk, C, hc⟩ := exists_scalar_dag BE φ.toRingHom q H width idx s b hq
    (Nat.le_pow_clog Nat.one_lt_two p) (workWidth_fit q H width) g rfl hg
  let F := verifier BK hp C (fieldNet (b := b) q H width BK (φ ∘ BE)) (valid p) yNet (project w BK π)
  have budget := joint_count (b := b) q H width BK hp C (φ ∘ BE) π
  rw [Fintype.card_fin] at budget
  rw [hsize] at hk
  refine ⟨N, hcard, hsize ▸ hfield, d, hD, hd, hpN, F, budget.trans (jointBudget_mono_dag h idx D d w D b hk), ?_⟩
  intro a μ hm i j
  have h := counted_scalar BE BK φ π hπ hp q H width hq g hfield a C i j μ
    (fun l => (BE.coord l a).val) (fun x => hc a (BE i.1) i.2.val μ j.2.val
      (fits_of_inBox i.2.property) hm (fits_of_inBox j.2.property) x)
  simpa only [build, Transcript.circuit_eval] using h

end ResidueEntryVerifier

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketReader

/-! # Finite-stack readers of literal cell-packet prefixes

Each reader consumes its own prefix and appends its canonical output in reverse order on an
independent stack. Three counter stacks suffice for the nested length-prefixed lists in the
packet. The running-time bound charges only the consumed prefix. An enclosing reader can keep
its loop count live across every child call.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord)

/-- Public input, reverse output, three word-processing registers, and bounded nesting slots. -/
inductive Register where
  | input | output | control | digits | scratch | counter (k : Fin 3)
  deriving DecidableEq, Fintype

/-- Canonical state at a reader boundary. The caller owns the unused counter stacks. -/
def bank (src out : List Bool) (ct : Fin 3 → List Bool) : Store Register
  | .input => src
  | .output => out
  | .counter k => ct k
  | _ => []

/-- Actual per-field bit serialization, preserving the marker and binary terminator. -/
def wire (ns : List ℕ) := CellMacro.Generator.records (ns.map Nat.bits)

@[simp] theorem wire_nil : wire [] = [] := rfl

@[simp] theorem wire_cons (n : ℕ) (ns : List ℕ) :
    wire (n::ns) = true :: (codeWord n.bits ++ wire ns) := rfl

@[simp] theorem wire_append (ns ms : List ℕ) : wire (ns++ms) = wire ns ++ wire ms := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [ih, List.append_assoc]

/-- A program on fixed finite stacks; the declared counter slots are its only additional
clean-register requirements. The output accumulator and unread suffix may have any length. -/
structure Reader {α : Type} (src dst : α → List Bool) (clean : Finset (Fin 3)) where
  /-- Static finite program. -/
  program : Program Register
  /-- Absolute factor in its quadratic prefix-length clock. -/
  scale : ℕ
  /-- Exact operational behavior on any correctly serialized prefix. -/
  runs (a : α) (rest out : List Bool) (ct : Fin 3 → List Bool) (h : ∀ k ∈ clean, ct k = []) :
    ∃ c ≤ scale * ((src a).length+1)^2,
      Runs program (bank (src a ++ rest) out ct) (bank rest ((dst a).reverse ++ out) ct) c

namespace Reader

variable {α β : Type} {src dst src' dst' : α → List Bool} {K L : Finset (Fin 3)}

/-- Transport both physical encodings by pointwise equality. -/
def castCode (p : Reader src dst K) (hs : ∀ a, src a = src' a) (hd : ∀ a, dst a = dst' a) :
    Reader src' dst' K :=
  ⟨p.program,p.scale,fun a rest out ct h => by simpa only [← hs a, ← hd a] using p.runs a rest out ct h⟩

/-- Use a verified physical routine on a component of a structured payload. -/
def on (p : Reader src dst K) (f : β → α) : Reader (src ∘ f) (dst ∘ f) K :=
  ⟨p.program,p.scale,fun b => p.runs (f b)⟩

/-- Two consecutive prefix readers emit their outputs in chronological order. -/
def followed (p : Reader src dst K) (q : Reader src' dst' L) :
    Reader (fun a => src a ++ src' a) (fun a => dst a ++ dst' a) (K ∪ L) where
  program := .seq p.program q.program
  scale := p.scale+q.scale
  runs a rest out ct h := by
    obtain ⟨u,hu,ru⟩ := p.runs a (src' a ++ rest) out ct (fun k hk => h k (Finset.mem_union_left _ hk))
    obtain ⟨v,hv,rv⟩ := q.runs a rest ((dst a).reverse ++ out) ct (fun k hk => h k (Finset.mem_union_right _ hk))
    refine ⟨v+u,?_,?_⟩
    · simp only [List.length_append, Nat.add_mul]
      have hp := Nat.mul_le_mul_left p.scale (Nat.pow_le_pow_left (show (src a).length+1 ≤ (src a).length+(src' a).length+1 by omega) 2)
      have hq := Nat.mul_le_mul_left q.scale (Nat.pow_le_pow_left (show (src' a).length+1 ≤ (src a).length+(src' a).length+1 by omega) 2)
      omega
    · simpa only [List.append_assoc, List.reverse_append] using Runs.seq ru rv

/-- Emit a finite constant while leaving the input untouched. -/
def literal (w : List Bool) : Reader (fun _ : α => []) (fun _ => w) ∅ where
  program := pushWord .output w.reverse
  scale := w.length+1
  runs a rest out ct _ := by
    refine ⟨w.length+1,by simp,?_⟩
    have hr := pushWord_runs Register.output w.reverse (bank rest out ct)
    have he : Function.update (bank rest out ct) Register.output (w.reverse ++ out) = bank rest (w.reverse ++ out) ct := by
      funext k; cases k <;> rfl
    simpa only [List.nil_append, List.length_reverse, he, bank] using hr

/-- Strengthening the clean-counter precondition reuses the identical program and clock. -/
def reserve (p : Reader src dst K) (h : K ⊆ L) : Reader src dst L :=
  ⟨p.program,p.scale,fun a rest out ct hc => p.runs a rest out ct (fun k hk => hc k (h hk))⟩

end Reader

/-- A static expansion of each output symbol; a product or list frame adds one quote layer. -/
abbrev Emit := Bool → List Bool

/-- Push one CQF quote layer inside the current output-bit expansion. -/
def underQuote (emit : Emit) (b : Bool) : List Bool := emit true ++ emit b

/-- Translate the first component of a CQF pair and its delimiter at the parent quote depth. -/
theorem flatMap_quote (emit : Emit) (w : List Bool) :
    (quoteBits w).flatMap emit = w.flatMap (underQuote emit) ++ emit false := by
  induction w with
  | nil => simp
  | cons b bs ih => simp [ih, underQuote, List.append_assoc]

/-- Complete records as a list of nonempty prefixes have at least one bit per element. -/
theorem length_le_flat {α : Type} (src : α → List Bool) (xs : List α)
    (hp : ∀ x, 0 < (src x).length) : xs.length ≤ (xs.flatMap src).length := by
  induction xs with
  | nil => rfl
  | cons a «as» ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have := hp a
    omega

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI

end
