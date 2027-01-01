module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0163
public import OAI.Computability.BorderVNP.PlaneProof.S0164
public import OAI.Computability.BorderVNP.PlaneProof.S0011
public import OAI.Computability.QuantumFactoring.BitStackBoundedUnary
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Lean.Meta.Tactic.Apply
public import OAI.Computability.QuantumFactoring.BitStackWords
public import OAI.Computability.QuantumFactoring.BitStackBasicProcedures
public import OAI.Computability.QuantumFactoring.BitStackChoice
public import OAI.Computability.QuantumFactoring.BitStackNaturals
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellPacketReadScalar

/-! # Reading the actual binary word framing of a sparse packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord)


private def view (s : Store Register) (dst : Register) (src acc token : List Bool) :=
  Function.update (Function.update (Function.update s Register.input src) dst acc) Register.control token

private theorem write_source (s : Store Register) (dst : Register) (hd : dst ≠ Register.input)
    (src acc token xs : List Bool) : Function.update (view s dst src acc token) Register.input xs = view s dst xs acc token := by
  funext k; by_cases hi : k = Register.input <;> by_cases h : k = dst <;> simp_all [view, Function.update]

private theorem write_target (s : Store Register) (dst : Register) (hd : dst ≠ Register.control)
    (src acc token xs : List Bool) : Function.update (view s dst src acc token) dst xs = view s dst src xs token := by
  funext k; by_cases h : k = dst <;> simp_all [view, Function.update]

private theorem write_token (s : Store Register) (dst : Register) (src acc token xs : List Bool) :
    Function.update (view s dst src acc token) Register.control xs = view s dst src acc xs := Function.update_idem ..

private def part (dst : Register) (emit : Emit) (b : Bool) : Program Register :=
  .seq (pushWord dst (emit b).reverse) (.push Register.control true)

private def tick (dst : Register) (emit : Emit) : Program Register :=
  .cases Register.input .skip (.cases Register.input .skip (part dst emit false) (part dst emit true)) .skip

private def wordLoop (dst : Register) (emit : Emit) : Program Register :=
  .loop Register.control (tick dst emit) (tick dst emit)

private def cost (emit : Emit) : List Bool → ℕ
  | [] => 4
  | b :: bs => cost emit bs + (emit b).length + 5

private theorem part_run (s : Store Register) (dst : Register) (hd : dst ≠ Register.control)
    (emit : Emit) (b : Bool) (src acc : List Bool) :
    Runs (part dst emit b) (view s dst src acc []) (view s dst src ((emit b).reverse ++ acc) [true])
      ((emit b).length+2) := by
  have hr := pushWord_runs dst (emit b).reverse (view s dst src acc [])
  simp only [view, Function.update_of_ne hd, Function.update_self, List.length_reverse] at hr
  change Runs _ _ (Function.update (view s dst src acc []) dst _) _ at hr
  rw [write_target s dst hd] at hr
  have ht := Runs.push (view s dst src ((emit b).reverse ++ acc) []) Register.control true
  rw [write_token] at ht
  change Runs _ _ (view s dst src ((emit b).reverse ++ acc) [true]) _ at ht
  have h := Runs.seq hr ht
  rw [show 1 + ((emit b).length+1) = (emit b).length+2 by omega] at h
  exact h

private theorem loop_run (s : Store Register) (dst : Register) (hi : dst ≠ Register.input) (hc : dst ≠ Register.control)
    (emit : Emit) (bs rest acc : List Bool) :
    Runs (wordLoop dst emit) (view s dst (codeWord bs ++ rest) acc [true])
      (view s dst rest ((bs.flatMap emit).reverse ++ acc) []) (cost emit bs) := by
  induction bs generalizing acc with
  | nil =>
    let u := view s dst (true :: rest) acc []
    have hr : Runs (tick dst emit) u (view s dst rest acc []) 2 := by
      apply Runs.cases_true (xs := rest)
      · simp [u,view,hi.symm]
      · simpa only [u,write_source s dst hi] using Runs.skip (view s dst rest acc [])
    apply Runs.loop_true (xs := []) (a := 2) (b := 1)
    · rfl
    · simpa only [u, codeWord, List.singleton_append, write_token] using hr
    · exact Runs.loop_nil rfl
  | cons b bs ih =>
    let src := codeWord bs ++ rest
    have hr : Runs (tick dst emit) (view s dst (false::b::src) acc [])
        (view s dst src ((emit b).reverse ++ acc) [true]) ((emit b).length+4) := by
      apply Runs.cases_false (xs := b::src)
      · simp [view,hi.symm]
      · rw [write_source s dst hi]
        cases b with
        | false => apply Runs.cases_false (xs := src) (by simp [view,hi.symm]); rw [write_source s dst hi]; exact part_run s dst hc emit false src acc
        | true => apply Runs.cases_true (xs := src) (by simp [view,hi.symm]); rw [write_source s dst hi]; exact part_run s dst hc emit true src acc
    have ht := ih ((emit b).reverse ++ acc)
    have hh := Runs.loop_true (p := tick dst emit) (xs := []) (s := view s dst (false::b::src) acc [true])
      (by rfl : view s dst (false::b::src) acc [true] Register.control = true :: []) (by simpa only [write_token] using hr) ht
    simpa only [src, cost, wordLoop, codeWord, List.cons_append, List.flatMap_cons,
      List.reverse_append, List.append_assoc, Nat.add_assoc] using hh

private theorem cost_bound (emit : Emit) (w : List Bool) :
    cost emit w+2 ≤ (max (emit false).length (emit true).length+6)*(w.length+1) := by
  induction w with
  | nil => simp [cost]
  | cons b bs ih =>
    have hb : (emit b).length ≤ max (emit false).length (emit true).length := by cases b <;> simp
    simp only [cost, List.length_cons]
    rw [Nat.mul_succ]
    omega

/-- Parse one row marker, its quoted binary payload and its terminator. The supplied static
map expands each payload bit directly to the appropriate output framing. -/
def readScalarCode (dst : Register) (emit : Emit) : Program Register :=
  .cases Register.input .skip .skip (.seq (.push Register.control true) (wordLoop dst emit))

/-- The scalar reader preserves the suffix, emits exactly the payload bits and returns its
control stack to empty. It can instead load the reversed payload onto the digit scratch stack. -/
theorem readScalarCode_runs (s : Store Register) (dst : Register) (hi : dst ≠ Register.input) (hc : dst ≠ Register.control)
    (emit : Emit) (w rest : List Bool) (hsrc : s Register.input = true :: (codeWord w ++ rest)) (hctrl : s Register.control = []) :
    ∃ c ≤ (max (emit false).length (emit true).length + 6)*(w.length+1),
    Runs (readScalarCode dst emit) s
      (Function.update (Function.update s Register.input rest) dst ((w.flatMap emit).reverse ++ s dst)) c := by
  have hv (src out : List Bool) : view s dst src out [] = Function.update (Function.update s Register.input src) dst out := by
    funext k; by_cases hk : k = Register.control <;> simp_all [view,Function.update, hc.symm]
  have hu : Function.update s Register.input (codeWord w ++ rest) = view s dst (codeWord w ++ rest) (s dst) [] := by
    rw [hv]
    have he : Function.update s Register.input (codeWord w ++ rest) dst = s dst := Function.update_of_ne hi ..
    rw [← he, Function.update_eq_self]
  have hr := loop_run s dst hi hc emit w rest (s dst)
  rw [hv] at hr
  have ht := Runs.push (view s dst (codeWord w ++ rest) (s dst) []) Register.control true
  rw [write_token] at ht
  change Runs _ _ (view s dst (codeWord w ++ rest) (s dst) [true]) _ at ht
  refine ⟨cost emit w+2,?_,?_⟩
  · exact cost_bound emit w
  · apply Runs.cases_true hsrc
    rw [hu]
    exact Runs.seq ht hr

/-- Uniform streaming reader for a scalar in the outer packet. -/
def scalarReader (emit : Emit) :
    Reader (fun n : ℕ => wire [n]) (fun n => n.bits.flatMap emit) ∅ where
  program := readScalarCode Register.output emit
  scale := max (emit false).length (emit true).length + 6
  runs n rest out ct _ := by
    let s := bank (wire [n] ++ rest) out ct
    obtain ⟨c,hc,hr⟩ := readScalarCode_runs s Register.output (by decide) (by decide) emit n.bits rest
      (by simp [s,bank]) rfl
    refine ⟨c,hc.trans (Nat.mul_le_mul_left _ ?_),?_⟩
    · simp [wire, CellMacro.Generator.records]
      nlinarith [Nat.zero_le (n.bits.length^2)]
    · convert hr using 1
      funext k; cases k <;> rfl

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACompactPath

/-!
# Replayable paths of the compact directory machine

An owner supplies the actual words of its directory burst. A result for those
words and a fixed choice string identifies one concrete path of the private
two-tape compiler, including its native time and final tapes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro.Generator CellDispatch TeamPrivateTape VPVNP.BurstRAM

variable {w : ℕ}

/-- A path of the private compiler on the tape dimensions of the installed generator. -/
abbrev CompilerPath (generate : Fragment IO) (w : ℕ) :=
  TeamPrivateClock.Path (CellMacro.StackTape.Control (Label (frontend generate)) (tapeCount generate))
    (Option Bool) (tapeCount generate) PrivateCell.symbolWidth w

/-- Exact machine, input and output fields required of a clocked path on a compact burst. -/
structure PathSpec (generate : Fragment IO) (n : ℕ) (words : List (Word w))
    (bits : List Bool) (s : TeamRAM.Sign) (p : CompilerPath generate w) : Prop where
  /-- The private tape symbols have the fixed blank/bit representation. -/
  alphabet : p.alphabet = PrivateCell.alphabet
  /-- Input words are loaded as binary digits. -/
  digit : p.digit = some
  /-- The decoder starts with the burst in the environment stack. -/
  inputTape : p.inputTape = tapePorts generate (.inl .env)
  /-- The fixed program contains the decoder, generator and signed evaluator. -/
  table : p.table = tapeTable generate
  /-- The first instruction enters the decoder. -/
  start : p.start = entry generate
  /-- The path is loaded from the live burst. -/
  inputWords : p.words = words
  /-- The run consumes the complete private choice string. -/
  choices : p.choices = bits
  /-- Rejecting halts have sign zero. -/
  sign : TeamPrivateCall.sign p.sign = s
  /-- One native clock tick remains for the final halt check. -/
  within : p.time < nativeClock n

private theorem spec_unique {generate : Fragment IO} {n words bits s}
    {a b : CompilerPath generate w} (ha : PathSpec generate n words bits s a)
    (hb : PathSpec generate n words bits s b) : a = b := by
  cases a with
  | mk aa ad ai atb ast aw an ab az au ar =>
    cases b with
    | mk ba bd bi btb bst bw bn bb bz bu br =>
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,_,_⟩ := ha
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,_,_⟩ := hb
      obtain ⟨rfl,rfl,rfl⟩ := CellDispatch.unique_run ar br
      rfl

/-- The machine returns a sign exactly when there is a unique replayable physical
path on the supplied burst, within the installed native clock. -/
theorem execute_iff_unique_path (generate : Fragment IO) (n : ℕ) (words : List (Word w))
    (bits : List Bool) (s : TeamRAM.Sign) :
    execute generate n words bits = some s ↔
      ∃! p : CompilerPath generate w, PathSpec generate n words bits s p := by
  constructor
  · intro result
    unfold execute at result
    cases ev : TeamPrivateCall.evaluate (trackTable PrivateCell.alphabet (tapeTable generate))
        (nativeClock n) (entry generate) (inputTracks generate words) bits with
    | none => simp [ev] at result
    | some o =>
      obtain ⟨z, u⟩ := o
      have hs : TeamPrivateCall.sign z = s := by simpa only [ev, Option.map_some, Option.some.injEq] using result
      obtain ⟨t, ht, r⟩ := TeamPrivateCall.evaluate_spec ev
      let p : CompilerPath generate w :=
        ⟨PrivateCell.alphabet, some, tapePorts generate (.inl .env), tapeTable generate, entry generate,
          words, t, bits, z, u, r⟩
      have h : PathSpec generate n words bits s p := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hs,ht⟩
      exact ⟨p,h,fun q hq => spec_unique hq h⟩
  · rintro ⟨p,h,_⟩
    have run := p.run
    rw [h.alphabet, h.digit, h.inputTape, h.table, h.start, h.inputWords, h.choices] at run
    have ev := TeamPrivateCall.evaluate_of_run run h.within
    change TeamPrivateCall.evaluate _ _ _ (inputTracks generate words) bits = some _ at ev
    simp only [execute, ev, Option.map_some, h.sign]

/-- Admission of an owned directory result requires its address interval to fit and
determines a unique clocked path on the actual words at that address. -/
theorem valid_owner_iff_unique_path (generate : Fragment IO) (n : ℕ) (f : Frame)
    (m : Memory w) (routines : TeamOpcode.Macros w 8) (i : ℕ)
    (owner : (m (f.address i)).val = f.team) (o : Outcome) :
    f.Valid m (install generate n routines) i (some o) ↔
      (m (f.address i + 1)).val + (m (f.address i + 2)).val ≤ 2^w ∧
        ∃! p : CompilerPath generate w,
          PathSpec generate n (TeamRAM.previous m (f.burst m i)) o.1 o.2 p := by
  simp [Frame.Valid, owner, install, execute_iff_unique_path]

/-- Compiling a fitting burst uses at most a machine-dependent multiple of the
published twenty-fifth-power bound in elementary stack instructions. -/
theorem PathSpec.cost_le {generate : Fragment IO} {n words bits s}
    {p : CompilerPath generate w} (h : PathSpec generate n words bits s p)
    (hn : 1 ≤ n) (hw : w ≤ n) (hwords : words.length ≤ TeamScales.width n (1/2)) :
    p.cost ≤ TeamPrivateClock.coefficient (tapeCount generate) PrivateCell.symbolWidth * n^25 :=
  p.cost_le hn hw (h.inputWords ▸ hwords) (time_le_of_lt_nativeClock h.within)

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellProfileEmitFields

/-! # Decoding the typed payload of a profile record

The transport contains a binary selector width. Every crossing profile's selector
has width at most the length of its histogram. A finite procedure can therefore
recover a unary iteration bound from the histogram and clip the binary field to it.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.ProfileData

open ExactQuantumFactoring ExactQuantumFactoring.BitStackProgram

/-- Typed payload of the fourth public record constructor. -/
abbrev Data := ℕ × Port × ℕ × List ℕ × List Route

/-- Native product/list encoding after the profile tags have been consumed. -/
def code : Data → List Bool :=
  prodCode Nat.bits (prodCode Typed.port (prodCode Nat.bits (prodCode Typed.naturals (listCode Typed.route))))

/-- Physical wire-port triple, read from its existing encoding. -/
noncomputable def portFields : Procedure Typed.port (prodCode Nat.bits (prodCode Nat.bits Nat.bits)) Typed.portFields :=
  (Procedure.identity _).precompose Typed.portFields

/-- Route identifier, width, and the two physical ports. -/
noncomputable def routeFields : Procedure Typed.route (prodCode Nat.bits (prodCode Nat.bits (prodCode Typed.port Typed.port)))
    Typed.routeFields := (Procedure.identity _).precompose Typed.routeFields

variable {α : Type} {ea : α → List Bool} {d : α → Data}

/-- Number of original copies in the reported profile. -/
noncomputable def copies (p : Procedure ea code d) : Procedure ea Nat.bits (fun x => (d x).1) :=
  (Procedure.first ..).comp p

/-- Selector port. -/
noncomputable def selector (p : Procedure ea code d) : Procedure ea Typed.port (fun x => (d x).2.1) :=
  (Procedure.first ..).comp ((Procedure.second ..).comp p)

/-- Number of selector lanes, represented in binary. -/
noncomputable def width (p : Procedure ea code d) : Procedure ea Nat.bits (fun x => (d x).2.2.1) :=
  (Procedure.first ..).comp ((Procedure.second ..).comp ((Procedure.second ..).comp p))

/-- List of announced multiplicities in term order. -/
noncomputable def histogram (p : Procedure ea code d) : Procedure ea Typed.naturals (fun x => (d x).2.2.2.1) :=
  (Procedure.first ..).comp ((Procedure.second ..).comp ((Procedure.second ..).comp ((Procedure.second ..).comp p)))

/-- Ordered physical route records. -/
noncomputable def routes (p : Procedure ea code d) : Procedure ea (listCode Typed.route) (fun x => (d x).2.2.2.2) :=
  (Procedure.second ..).comp ((Procedure.second ..).comp ((Procedure.second ..).comp ((Procedure.second ..).comp p)))

/-- Recover a unary term count from the explicit histogram. -/
noncomputable def terms (p : Procedure ea code d) : Procedure ea unaryCode (fun x => (d x).2.2.2.1.length) :=
  (NativeAIG.Emission.listUnaryLength Nat.bits 0).comp (histogram p)

/-- Obtain the unary selector width bounded by the number of terms. -/
noncomputable def clippedWidth (p : Procedure ea code d) :
    Procedure ea unaryCode (fun x => min (d x).2.2.2.1.length (d x).2.2.1) :=
  Procedure.clippedUnary.comp ((terms p).pair (width p))

/-- For the binary width of the actual crossing profiles, clipping gives the original width. -/
theorem crossing_width (A : ℕ) : min A (Nat.clog 2 A) = Nat.clog 2 A :=
  min_eq_right (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le : A ≤ 2^A))

end CellSparse.Packet.Emit.ProfileData

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellCQFPolynomialDegree

/-! # Polynomial clocks of the concrete stack library

A procedure's certified clock can be used at the exact input length when the primitive already
has sufficiently small degree. The tactic below unfolds the actual clock, and constructs an
ordinary kernel proof using Mathlib's degree inequalities. Memoization avoids re-proving the
same polynomial estimate for repeated subroutines.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

/-- Evaluate a fixed nonnegative clock with its own coefficient sum and degree. -/
theorem clock_eval_pow (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ p.eval 1*(n+1)^p.natDegree := by
  simp only [Polynomial.eval_eq_sum,Polynomial.sum,one_pow,Nat.mul_one,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
    (Nat.pow_le_pow_right (by omega) (p.le_natDegree_of_mem_supp i hi))

/-- An actual run bound at an explicit certified clock degree. -/
theorem cost_pow {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (p : Procedure ea eb f) (a : α) {d : ℕ} (h : p.bound.natDegree ≤ d) :
    p.cost a ≤ p.bound.eval 1*((ea a).length+1)^d :=
  (p.cost_le_bound a).trans ((clock_eval_pow ..).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) h)))

namespace DegreeCertificate

private theorem add (p q : Polynomial ℕ) (i j : ℕ) (h : p.natDegree ≤ i) (k : q.natDegree ≤ j) :
    (p+q).natDegree ≤ max i j := (Polynomial.natDegree_add_le p q).trans (max_le_max h k)

private theorem mul (p q : Polynomial ℕ) (i j : ℕ) (h : p.natDegree ≤ i) (k : q.natDegree ≤ j) :
    (p*q).natDegree ≤ i+j := Polynomial.natDegree_mul_le.trans (Nat.add_le_add h k)

private theorem comp (p q : Polynomial ℕ) (i j : ℕ) (h : p.natDegree ≤ i) (k : q.natDegree ≤ j) :
    (p.comp q).natDegree ≤ i*j := Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul h k)

private theorem power (p : Polynomial ℕ) (i j : ℕ) (h : p.natDegree ≤ i) :
    (p^j).natDegree ≤ j*i := Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left j h)

private theorem c (k : ℕ) : (Polynomial.C k).natDegree ≤ 0 := (Polynomial.natDegree_C _).le

private theorem x : (Polynomial.X : Polynomial ℕ).natDegree ≤ 1 := Polynomial.natDegree_X.le

private theorem numeral (k : ℕ) : (k : Polynomial ℕ).natDegree ≤ 0 := by simp

open Lean Meta Elab Tactic

private def isC (e : Expr) : Bool := e.getAppArgs.any fun a => a.isAppOf ``Polynomial.C

private partial def headClock (e : Expr) : MetaM Expr := do
  let t := e.consumeMData.headBeta
  if isC t || [``Polynomial.X,``HAdd.hAdd,``HMul.hMul,``Polynomial.comp,``HPow.hPow,``OfNat.ofNat].any
      (fun n => t.isAppOf n) then return t
  if let .proj .. := t then
    if let some u ← reduceProj? t then return ← headClock u
  if let .letE _ _ v b _ := t then return ← headClock (b.instantiate1 v)
  if let some u ← unfoldDefinition? t (ignoreTransparency := true) then return ← headClock u
  throwError "expected a certified clock formed from natural polynomials, encountered {t.getAppFn}"

private partial def derive (e : Expr) (cache : IO.Ref (Std.HashMap Expr (Nat × Expr))) :
    MetaM (Nat × Expr) := do
  if let some h := (← cache.get)[e]? then return h
  let t ← headClock e
  let «as» := t.getAppArgs
  let h ← if isC t then pure (0, mkApp (mkConst ``c) «as».back!)
    else if t.isAppOf ``Polynomial.X then pure (1, mkConst ``x)
    else if t.isAppOf ``OfNat.ofNat then pure (0, mkApp (mkConst ``numeral) «as»[1]!)
    else do
      let a := «as»[«as».size-2]!
      let b := «as».back!
      let (i, hi) ← derive a cache
      if t.isAppOf ``HPow.hPow then
        let some j ← getNatValue? b | throwError "expected a constant polynomial exponent"
        pure (j*i,mkAppN (mkConst ``power) #[a,mkNatLit i,b,hi])
      else
        let (j,hj) ← derive b cache
        let (v,decl) := if t.isAppOf ``HAdd.hAdd then (max i j,``add)
          else if t.isAppOf ``HMul.hMul then (i+j,``mul) else (i*j,``comp)
        pure (v,mkAppN (mkConst decl) #[a,b,mkNatLit i,mkNatLit j,hi,hj])
  cache.modify fun m => m.insert e h
  return h

/-- Prove a numeric upper bound on the degree of a concrete stack-program clock. -/
elab (name := cqfDegree) "cqf_degree" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← g.getType
  let some (_,lhs,rhs) := t.le? | throwError "expected a degree inequality"
  unless lhs.isAppOf ``Polynomial.natDegree do throwError "expected a polynomial degree on the left"
  let e := lhs.getAppArgs.back!
  let cache ← IO.mkRef {}
  let (d,proof) ← derive e cache
  let some target ← getNatValue? rhs | throwError "expected a numerical upper bound"
  if d > target then throwError "certified structural degree is {d}; requested {target}"
  let result ← if d == target then pure proof else do
    let small := mkAppN t.getAppFn (t.getAppArgs.set! (t.getAppArgs.size-2) (mkNatLit d))
    let h ← mkDecideProof small
    pure (mkAppN (mkConst ``Nat.le_trans) #[lhs,mkNatLit d,rhs,proof,h])
  g.assign result
  replaceMainGoal []

end DegreeCertificate
end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  clock_eval_pow
  cost_pow)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellCQFMeter

/-! # Actual input, output, and running costs of a cell compiler subroutine

A composition only moves the intermediate word produced on this input. Charging
its length beside the operational time lets fixed command constructors add these
quantities without evaluating a worst-case clock at another worst-case clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B C : Type} {ea : A → List Bool} {eb : B → List Bool} {ec : C → List Bool}
variable {f f' : A → B} {g : B → C}

/-- Input-specific operational cost together with the lengths of the two words
physically handled by the caller. -/
noncomputable def meter (p : Procedure ea eb f) (a : A) :=
  p.cost a + (ea a).length + (eb (f a)).length + 1

/-- The measured clean run fits in the charge for the procedure on that input. -/
theorem cost_le_meter (p : Procedure ea eb f) (a : A) : p.cost a ≤ meter p a := by
  unfold meter; omega

/-- The input and output words, with one separator, fit in the charge. -/
theorem words_le_meter (p : Procedure ea eb f) (a : A) :
    (ea a).length + (eb (f a)).length + 1 ≤ meter p a := by unfold meter; omega

/-- Changing the mathematical presentation of the same output changes no cost. -/
@[simp] theorem meter_congrFun (p : Procedure ea eb f) (h : ∀ a, f a = f' a) (a : A) :
    meter (p.congrFun h) a = meter p a := by
  simp only [meter,cost_congrFun,h]

/-- A sequential call pays the two actual child charges and a linear copy of the
particular intermediate word. -/
theorem meter_comp (q : Procedure eb ec g) (p : Procedure ea eb f) (a : A) :
    meter (q.comp p) a ≤ 6*(meter p a + meter q (f a)) := by
  have h := cost_comp q p a
  simp only [meter,Function.comp_apply]
  omega

/-- The identity program already has a single native step. -/
theorem meter_identity (ea : A → List Bool) (a : A) :
    meter (identity ea) a ≤ 2*((ea a).length+1) := by
  have h := (identity ea).cost_le_bound a
  change _ ≤ (1 : Polynomial ℕ).eval _ at h
  simp only [Polynomial.eval_one] at h
  simp only [meter,id_eq]
  omega

/-- Printing a constant clears the actual input and writes its fixed output. -/
theorem meter_constant (ea : A → List Bool) (eb : B → List Bool) (b : B) (a : A) :
    meter (constant ea eb b) a ≤ 3*((ea a).length+(eb b).length+1) := by
  have h := (constant ea eb b).cost_le_bound a
  change _ ≤ (Polynomial.C 2*Polynomial.X+Polynomial.C ((eb b).length+2)).eval _ at h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] at h
  simp only [meter]; omega

/-- Projection parses the first quoted field and clears the trailing field. -/
theorem meter_first (ea : A → List Bool) (eb : B → List Bool) (x : A × B) :
    meter (first ea eb) x ≤ 10*((prodCode ea eb x).length+1) := by
  have h := (first ea eb).cost_le_bound x
  change _ ≤ (Polynomial.C 7*Polynomial.X+Polynomial.C 7).eval _ at h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    prodCode,pairBits_length] at h
  simp only [meter,prodCode,pairBits_length]
  omega

/-- Swapping a pair only parses and requotes its component words. -/
theorem meter_swap (ea : A → List Bool) (eb : B → List Bool) (x : A × B) :
    meter (swap ea eb) x ≤ 20*((prodCode ea eb x).length+1) := by
  have h := (swap ea eb).cost_le_bound x
  change _ ≤ (Polynomial.C 7*Polynomial.X+Polynomial.C 11).eval _ at h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    prodCode,pairBits_length] at h
  simp only [meter,prodCode,pairBits_length,Prod.fst_swap,Prod.snd_swap]
  omega

/-- The second projection is the installed swap followed by the first projection. -/
theorem meter_second (ea : A → List Bool) (eb : B → List Bool) (x : A × B) :
    meter (second ea eb) x ≤ 300*((prodCode ea eb x).length+1) := by
  unfold second
  rw [meter_congrFun]
  apply (meter_comp _ _ x).trans
  have h := meter_first eb ea x.swap
  have s := meter_swap ea eb x
  simp only [prodCode,pairBits_length,Prod.fst_swap,Prod.snd_swap] at h s ⊢
  omega

/-- Concatenating two raw words has linear operational and framing cost. -/
theorem meter_append (x : List Bool × List Bool) :
    meter append x ≤ 16*((prodCode id id x).length+1) := by
  have h := append.cost_le_bound x
  change _ ≤ (Polynomial.C 11*Polynomial.X+Polynomial.C 8).eval _ at h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    prodCode,pairBits_length,id_eq] at h
  simp only [meter,prodCode,pairBits_length,id_eq,List.length_append]
  omega

/-- Viewing the source through a fixed function preserves the original bit-level program. -/
@[simp] theorem meter_precompose {D : Type} (p : Procedure ea eb f) (q : D → A) (a : D) :
    meter (p.precompose q) a = meter p (q a) := by
  have h : (p.precompose q).cost a = p.cost (q a) := by
    exact le_antisymm ((p.precompose q).cost_le_of_ticks (p.ticks_cost (q a)))
      (p.cost_le_of_ticks ((p.precompose q).ticks_cost a))
  simp only [meter,h]

/-- Changing the mathematical result while retaining the exact same encoded word
preserves the actual charge. -/
@[simp] theorem meter_result {u : A → C} (p : Procedure ea eb f)
    (h : ∀ a, eb (f a) = ec (u a)) (a : A) :
    meter (p.result h) a = meter p a := by
  have hk : (p.result h).cost a = p.cost a := by
    apply le_antisymm
    · apply cost_le_of_ticks
      change Runs p.program _ (singletonStore p.output (ec (u a))) _
      rw [← h a]
      exact p.ticks_cost a
    · apply cost_le_of_ticks
      have hp := (p.result h).ticks_cost a
      change Runs p.program _ (singletonStore p.output (ec (u a))) _ at hp
      rwa [← h a] at hp
  simp only [meter,hk,h]

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  meter
  cost_le_meter
  words_le_meter
  meter_congrFun
  meter_comp
  meter_identity
  meter_constant
  meter_first
  meter_swap
  meter_second
  meter_append
  meter_precompose
  meter_result)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellCQFPairCost

/-! # Actual costs of fixed Boolean-stack pairing and projections

Repricing a subprocedure on one input leaves its finite program identical. The installed
pair compiler consequently has an affine bound in the input length and the two real
subroutine times. Composition copies only the actual intermediate word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B C : Type} {ea : A → List Bool} {eb : B → List Bool} {ec : C → List Bool}
  {f : A → B} {g : A → C}

/-- An actual clean execution bounds the number of bits appearing on its output port. -/
theorem output_length_le_cost (p : Procedure ea eb f) (a : A) :
    (eb (f a)).length ≤ (ea a).length + p.cost a := by
  have h := (p.ticks_cost a).length_le p.output
  simp only [singletonStore,Function.update_self] at h
  by_cases same : p.output = p.input
  · simpa only [same,Function.update_self] using h
  · simp only [Function.update_of_ne same,List.length_nil,Nat.zero_add] at h
    omega

/-- Calling the first component of a pair while the second word is retained in place
charges the original runtime, the decoded input and the returned word. -/
theorem cost_left (p : Procedure ea eb f) (ec : C → List Bool) (x : A × C) :
    (p.left ec).cost x ≤ 14*(prodCode ea ec x).length+8*p.cost x.1+11 := by
  obtain ⟨t,ht,run⟩ := ((p.atInput x.1).left (fun _ : Unit => ec x.2)).runs ((),())
  apply ((p.left ec).cost_le_of_ticks run).trans
  change t ≤ (Polynomial.C 14*Polynomial.X + Polynomial.C 8*Polynomial.C (p.cost x.1)+Polynomial.C 11).eval
    (prodCode ea ec x).length at ht
  simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using ht

private theorem cost_swap (ea : A → List Bool) (eb : B → List Bool) (x : A × B) :
    (swap ea eb).cost x ≤ 7*(prodCode ea eb x).length+11 := by
  apply ((swap ea eb).cost_le_bound x).trans
  change (Polynomial.C 7*Polynomial.X+Polynomial.C 11).eval _ ≤ _
  simp

/-- Acting separately on two words by the native split, swap, and join routines pays an
affine amount in the original word lengths and the two particular executions. -/
theorem cost_parallel {D : Type} {ed : D → List Bool} {h : C → D}
    (p : Procedure ea eb f) (q : Procedure ec ed h) (a : A) (c : C) :
    (p.parallel q).cost (a,c) ≤ 1000*((ea a).length+(ec c).length+p.cost a+q.cost c+1) := by
  unfold parallel
  rw [cost_congrFun]
  have hl := cost_left p ec (a,c)
  have hm := cost_comp (swap eb ec) (p.left ec) (a,c)
  have hr := cost_comp (q.left eb) ((swap eb ec).comp (p.left ec)) (a,c)
  have hs := cost_comp (swap ed eb) ((q.left eb).comp ((swap eb ec).comp (p.left ec))) (a,c)
  have hsl := cost_swap eb ec (f a,c)
  have hsr := cost_swap ed eb (h c,f a)
  have hrl := cost_left q eb (c,f a)
  have ha := output_length_le_cost p a
  have hc := output_length_le_cost q c
  simp only [prodCode,pairBits_length,Function.comp_apply,Prod.swap_prod_mk] at *
  omega

/-- The two real invocations plus the finite pairing wrapper have linear total cost. -/
theorem cost_pair (p : Procedure ea eb f) (q : Procedure ea ec g) (a : A) :
    (p.pair q).cost a ≤ 10^9*(p.cost a+q.cost a+(ea a).length+1) := by
  unfold pair
  apply (cost_comp _ _ a).trans
  have hp := cost_parallel p q a a
  have hd := (duplicate ea).cost_le_bound a
  change _ ≤ (Polynomial.C 14*Polynomial.X+Polynomial.C 8).eval _ at hd
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] at hd
  simp only [prodCode,pairBits_length]
  omega

/-- Identity returns its input immediately. -/
theorem cost_identity (ea : A → List Bool) (a : A) : (identity ea).cost a ≤ 1 := by
  simpa [identity] using (identity ea).cost_le_bound a

/-- Copying out the first component and clearing the second costs linearly many transitions. -/
theorem cost_first (ea : A → List Bool) (eb : B → List Bool) (x : A × B) :
    (first ea eb).cost x ≤ 16*((prodCode ea eb x).length+1) := by
  apply ( (first ea eb).cost_le_bound x).trans
  simp only [first,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- A second-component projection swaps the actual pair and copies its actual swapped encoding. -/
theorem cost_second (ea : A → List Bool) (eb : B → List Bool) (x : A × B) :
    (second ea eb).cost x ≤ 64*((prodCode ea eb x).length+1) := by
  unfold second
  rw [cost_congrFun]
  apply (cost_comp _ _ x).trans
  have hf := cost_first eb ea x.swap
  have hs := (swap ea eb).cost_le_bound x
  simp only [swap,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    prodCode,pairBits_length,Prod.fst_swap,Prod.snd_swap] at *
  omega

/-- A constant word is printed after clearing the actual argument word. -/
theorem cost_constant (ea : A → List Bool) (eb : B → List Bool) (b : B) (a : A) :
    (constant ea eb b).cost a ≤ 16*((ea a).length+(eb b).length+1) := by
  apply ( (constant ea eb b).cost_le_bound a).trans
  simp only [constant,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- Concatenating the two encoded words costs linearly many transitions. -/
theorem cost_append (x : List Bool × List Bool) :
    append.cost x ≤ 16*((prodCode id id x).length+1) := by
  apply ( append.cost_le_bound x).trans
  simp only [append,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- Reinterpreting the domain of a procedure preserves each individual running time. -/
@[simp] theorem cost_precompose (p : Procedure ea eb f) (h : C → A) (c : C) :
    (p.precompose h).cost c = p.cost (h c) := by
  apply le_antisymm
  · exact cost_le_of_ticks _ (p.ticks_cost (h c))
  · exact cost_le_of_ticks _ ((p.precompose h).ticks_cost c)

/-- Changing only the proof of the input and output encodings has no operational charge. -/
@[simp] theorem cost_congrEncoding (p : Procedure ea eb f) {ea' : A → List Bool} {eb' : B → List Bool}
    (ha : ∀ a, ea a = ea' a) (hb : ∀ b, eb b = eb' b) (a : A) :
    (p.congrEncoding ha hb).cost a = p.cost a := by
  have iff (t : ℕ) : (p.congrEncoding ha hb).Ticks a t ↔ p.Ticks a t := by
    change Runs p.program (singletonStore p.input (ea' a)) (singletonStore p.output (eb' (f a))) t ↔ _
    rw [← ha a,← hb (f a)]
  exact le_antisymm (cost_le_of_ticks _ ((iff _).mpr (p.ticks_cost a)))
    (cost_le_of_ticks _ ((iff _).mp ((p.congrEncoding ha hb).ticks_cost a)))

/-- Reinterpreting a mathematical result with the same exact output word costs nothing. -/
@[simp] theorem cost_result (p : Procedure ea eb f) (h : ∀ a, eb (f a) = ec (g a)) (a : A) :
    (p.result h).cost a = p.cost a := by
  have iff (t : ℕ) : (p.result h).Ticks a t ↔ p.Ticks a t := by
    change Runs p.program _ (singletonStore p.output (ec (g a))) t ↔ _
    rw [← h a]
    rfl
  exact le_antisymm (cost_le_of_ticks _ ((iff _).mpr (p.ticks_cost a)))
    (cost_le_of_ticks _ ((iff _).mp ((p.result h).ticks_cost a)))

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  output_length_le_cost
  cost_left
  cost_parallel
  cost_pair
  cost_identity
  cost_first
  cost_second
  cost_constant
  cost_append
  cost_precompose
  cost_congrEncoding
  cost_result)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellCQFIterationCost

/-! # Actual cost of bounded iteration in the private packet compiler

One unary loop token pays one dispatch and one invocation of the body. The
two moves into and out of the fixed in-place register are charged at the
lengths of the *actual* intermediate values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {α : Type} {ea : α → List Bool} {f : α → α}

/-- Reusing a designated argument register incurs two linear word moves in addition to the native call. -/
theorem cost_inplace (p : Procedure ea ea f) (a : α) :
    p.inplace.cost a ≤ p.cost a + 4*(ea a).length + 4*(ea (f a)).length + 4 := by
  have h₁ := moveWord_runs (Sum.inr 0 : p.K ⊕ Fin 2) (Sum.inl p.input) (Sum.inr 1) (by simp) (by simp) (by simp) (ea a)
  have h₂ := (p.ticks_cost a).relabel (leftEmbed p.K (Fin 2)) (fun _ => [])
  simp only [overlay_singleton] at h₂
  have h₃ := moveWord_runs (Sum.inl p.output : p.K ⊕ Fin 2) (Sum.inr 0) (Sum.inr 1) (by simp) (by simp) (by simp) (ea (f a))
  exact (p.inplace.cost_le_of_ticks (Runs.seq h₁ (Runs.seq h₂ h₃))).trans (by omega)

private theorem loop_clock {L : Type} [DecidableEq L] (p : Procedure ea ea f)
    (he : p.output=p.input) (k : L) (n : ℕ) (a : α) (C : ℕ)
    (hC : ∀ i<n, p.cost ((f^[i]) a) ≤ C) (s : Store L) (hs : s k=List.replicate n true) :
    ∃ c ≤ n*(C+1)+1, Runs (.loop (Sum.inr k) (p.program.relabel Sum.inl) (p.program.relabel Sum.inl))
        (sumStore (singletonStore p.input (ea a)) s)
        (sumStore (singletonStore p.input (ea ((f^[n]) a))) (Function.update s k [])) c := by
  induction n generalizing a s with
  | zero =>
    have hu : Function.update s k [] = s := by
      change s k = [] at hs
      rw [← hs,Function.update_eq_self]
    rw [Function.iterate_zero_apply,hu]
    exact ⟨1,by simp,Runs.loop_nil hs⟩
  | succ n ih =>
    let t := Function.update s k (List.replicate n true)
    obtain ⟨ct,hct,rest⟩ := ih (f a) (fun i hi => by simpa only [Function.iterate_succ_apply] using hC (i+1) (by omega))
      t (Function.update_self ..)
    have one := p.ticks_cost a
    change Runs p.program _ (singletonStore p.output _) _ at one
    rw [he] at one
    have body := one.left t
    have head : sumStore (singletonStore p.input (ea a)) s (Sum.inr k)=true::List.replicate n true := by
      simpa only [sumStore_right,List.replicate_succ] using hs
    have run := Runs.loop_true head (by simpa only [sumStore_update_right] using body) rest
    refine ⟨ct+p.cost a+1,?_,?_⟩
    · have h := hC 0 (by omega)
      rw [Function.iterate_zero_apply] at h
      rw [Nat.succ_mul]
      omega
    · simpa only [t,Function.update_idem,Function.iterate_succ_apply] using run

private theorem move_on_bank {K : Type} [DecidableEq K] (a b z : K) (hab : a≠b) (haz : a≠z) (hbz : b≠z)
    (s : Store K) (hz : s z = []) (hb : s b = []) :
    Runs (moveWord a b z) s (Function.update (Function.update s a []) b (s a)) (4*(s a).length+2) := by
  let t := Function.update (Function.update s a []) z (s a).reverse
  have h₁ : Runs (reverseMove a z) s t (2*(s a).length+1) := by simpa [t,hz] using reverseMove_runs a z haz s
  have h₂ := reverseMove_runs z b hbz.symm t
  have htz : t z = (s a).reverse := Function.update_self ..
  have htb : t b = [] := by simp [t,hbz,Ne.symm hab,hb]
  rw [htz,htb,List.reverse_reverse,List.append_nil,List.length_reverse] at h₂
  have he : Function.update t z [] = Function.update s a [] := by
    dsimp [t]
    rw [Function.update_idem]
    apply Function.update_eq_self_iff.mpr
    rw [Function.update_of_ne haz.symm,hz]
  rw [he] at h₂
  have hh := Runs.seq h₁ h₂
  unfold moveWord
  rw [← show 2*(s a).length+1+(2*(s a).length+1) = 4*(s a).length+2 by omega]
  exact hh

/-- Charge the actual body on the orbit visited by the installed iterator. The
size invariant in its type can use any growth polynomial. Only visited lengths
and costs enter the displayed estimate. -/
theorem cost_iterate (p : Procedure ea ea f) (q : Polynomial ℕ)
    (growth : ∀ n a i, i ≤ n → (ea ((f^[i]) a)).length ≤ q.eval (n+(ea a).length))
    (n : ℕ) (a : α) {L C : ℕ} (hL : ∀ i ≤ n, (ea ((f^[i]) a)).length ≤ L)
    (hC : ∀ i < n, p.cost ((f^[i]) a) ≤ C) :
    (p.iterate q growth).cost (n,a) ≤ n*(C+8*L+5)+7*n+4*(ea a).length+9 := by
  let r := p.inplace
  let s : Store (r.K ⊕ Fin 4) := singletonStore (.inr 0) (prodCode unaryCode ea (n,a))
  let u : Store (r.K ⊕ Fin 4) := Function.update (singletonStore (.inr 0) (ea a)) (.inr 1) (List.replicate n true)
  let v := sumStore (singletonStore r.input (ea a)) (singletonStore (1 : Fin 4) (List.replicate n true))
  have parse : Runs (unquoteMove (.inr 0) (.inr 1) (.inr 2) (.inr 3)) s u (7*n+6) := by
    have run := unquoteMove_runs (Sum.inr 0 : r.K ⊕ Fin 4) (.inr 1) (.inr 2) (.inr 3)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (List.replicate n true) (ea a) s
      (by simp [s,singletonStore,prodCode,pairBits,unaryCode]) (by simp [s,singletonStore]) (by simp [s,singletonStore])
    have h₁ : s (.inr 1) = [] := by simp [s,singletonStore]
    rw [h₁,List.append_nil,List.length_replicate] at run
    simpa only [s,u,singletonStore,Function.update_idem] using run
  have move : Runs (moveWord (.inr 0) (.inl r.input) (.inr 2)) u v (4*(ea a).length+2) := by
    have h := move_on_bank (Sum.inr 0 : r.K ⊕ Fin 4) (.inl r.input) (.inr 2) (by simp) (by simp) (by simp)
      u (by simp [u,singletonStore]) (by simp [u,singletonStore])
    have h₀ : u (.inr 0) = ea a := by simp [u,singletonStore]
    rw [h₀] at h
    convert h using 1
    funext j
    cases j with
    | inl k => by_cases hk : k=r.input <;> simp [v,u,singletonStore,Function.update,hk]
    | inr i => fin_cases i <;> simp [v,u,singletonStore,Function.update]
  have hb (i : ℕ) (hi : i < n) : r.cost ((f^[i]) a) ≤ C+8*L+4 := by
    apply (cost_inplace p _).trans
    have h₀ := hL i hi.le
    have h₁ := hL (i+1) hi
    rw [Function.iterate_succ_apply'] at h₁
    have := hC i hi
    omega
  obtain ⟨cl,hcl,loop⟩ := loop_clock r rfl (1 : Fin 4) n a _ hb (singletonStore 1 (List.replicate n true)) (by simp [singletonStore])
  have final : sumStore (singletonStore r.input (ea ((f^[n]) a)))
      (Function.update (singletonStore (1 : Fin 4) (List.replicate n true)) 1 []) =
      singletonStore (Sum.inl r.input) (ea ((f^[n]) a)) := by
    rw [sumStore_singleton_left]
    congr 1
    funext k
    fin_cases k <;> simp [singletonStore,Function.update]
  rw [final] at loop
  apply ((p.iterate q growth).cost_le_of_ticks (a := (n,a)) (Runs.seq parse (Runs.seq move loop))).trans
  rw [show C+8*L+4+1 = C+8*L+5 by omega] at hcl
  omega

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  cost_inplace
  cost_iterate)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicPopulationBatch

/-! # Stable-name batch of the actual moved segment classifiers

Each occupied cable's motion and tag computation is run once. Rows can
share the pack's translation or any earlier public computations. The following
stage reads all tiles and tags simultaneously while retaining the original
charge and width wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit ParseBatchSort ParseBatchCounts
open VPVNP.VerifierNetwork (Frame)
open scoped BigOperators

variable {U σ : Type*} {B : Type} [Fintype U] [Fintype B] [Fintype σ] {q l r w D : ℕ}
    (row : U → Frame σ (ProductSlots q l ⊕ B))

private noncomputable def classifiers : Frame σ (U × (ProductSlots q l ⊕ B)) :=
  (Crossing.exists_parallelFrames (out := fun _ : U => ProductSlots q l ⊕ B) row).choose.select
    (fun uj => ⟨uj.1,uj.2⟩)

private theorem classifiers_size : (classifiers row).size ≤ 1 + ∑ u, (row u).size := by
  simpa only [classifiers,Frame.select_size] using
    (Crossing.exists_parallelFrames (out := fun _ : U => ProductSlots q l ⊕ B) row).choose_spec.1

private theorem classifiers_eval (x : σ → Bool) (u : U) (j : ProductSlots q l ⊕ B) :
    (classifiers row).eval x (u,j) = (row u).eval x j := by
  simpa only [classifiers, Frame.select_eval] using
    (Crossing.exists_parallelFrames (out := fun _ : U => ProductSlots q l ⊕ B) row).choose_spec.2 x u j

variable (code : B ↪ Fin (2^r)) (active : U → σ) (width : U → Fin w → σ)

/-- Run each row frame and form all true bin counts with a single shared sparse scan. -/
noncomputable def movedRows : Frame σ (((Fin q → Deck l) × B) × Fin w) :=
  (fromRows (fun u b => .inr (u,.inr b)) code (Sum.inl ∘ active) (fun u j => .inr (u,.inl j))
    (fun u => Sum.inl ∘ width u)).subst (classifiers row).withInput

/-- Each row program's gate charge is counted once. There is no product
of row count with the number of absolute tiles. -/
theorem movedRows_size :
    let n := Fintype.card U + Fintype.card (Fin q → Deck l)*Fintype.card B
    (movedRows row code active width).size ≤ 1 + (∑ u, (row u).size) +
      (Fintype.card U*r*(2*Fintype.card B+1) + 2*(n+1)*laneCost (Nat.clog 2 n) (r+keyWidth q l) w) := by
  intro n
  rw [movedRows,Frame.subst_size,Frame.withInput_size]
  exact Nat.add_le_add (classifiers_size row) (fromRows_size _ _ _ _ _)

variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    (bin : N.Edge → Option ((Fin q → Deck l) × B)) (slot : N.Edge ↪ U)

/-- The wired batch returns the exact population of the network's moved
bin, using the one-row classifier equality only at live cable names. -/
theorem movedRows_count (x : σ → Bool)
    (enabled : ∀ e, x (active (slot e)) = (bin e).isSome)
    (empty : ∀ u, u ∉ Set.range slot → x (active u) = false)
    (tileWord : ∀ e a, bin e = some a → ∀ j, (row (slot e)).eval x (.inl j) = productWires l a.1 j)
    (tag : ∀ e a, bin e = some a → ∀ c, (row (slot e)).eval x (.inr c) = true ↔ c = a.2)
    (widthWord : ∀ e a, bin e = some a → value (x ∘ width (slot e)) = N.width e)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : (Fin q → Deck l) × B) :
    value (fun j => (movedRows row code active width).eval x (a,j)) = SeedIntervals.count N bin a := by
  simp only [movedRows, Frame.subst_eval]
  refine fromRows_count (fun u b => Sum.inr (u,Sum.inr b)) code (Sum.inl ∘ active)
    (fun u j => Sum.inr (u,Sum.inl j)) (fun u => Sum.inl ∘ width u) N bin slot
    ((classifiers row).withInput.eval x) ?_ ?_ ?_ ?_ ?_ fits a
  · simpa only [Function.comp_apply,Frame.withInput_eval_inl] using enabled
  · simpa only [Function.comp_apply,Frame.withInput_eval_inl] using empty
  · intro e b hb
    funext j
    rw [Function.comp_apply,Frame.withInput_eval_inr,classifiers_eval,tileWord e b hb]
  · intro e b hb c
    rw [Frame.withInput_eval_inr,classifiers_eval,tag e b hb]
  · simpa only [Function.comp_def,Frame.withInput_eval_inl] using widthWord

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end
