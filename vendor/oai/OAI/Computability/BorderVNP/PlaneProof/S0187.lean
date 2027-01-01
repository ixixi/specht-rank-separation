module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0178
public import OAI.Computability.BorderVNP.PlaneProof.S0162
public import OAI.Computability.BorderVNP.PlaneProof.S0170
public import OAI.Computability.BorderVNP.PlaneProof.S0179
public import OAI.Computability.BorderVNP.PlaneProof.S0119
public import OAI.Computability.BorderVNP.PlaneProof.S0097
public import OAI.Computability.BorderVNP.PlaneProof.S0171
public import OAI.Computability.BorderVNP.PlaneProof.S0138
public import OAI.Computability.BorderVNP.PlaneProof.S0128
public import OAI.Computability.BorderVNP.PlaneProof.S0152

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSew

/-! # Closing paired external bits at the actual stored host sites

The two occurrences of an exterior bit share one position in a cable.
Consecutive bit positions may occupy a single cable when both attachment
sites agree throughout the interval. A cable may also be a loop. The old
vertex boxes remain in place and each occurrence of a free bit continues
to read the slot at its own vertex.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening CellEntries
open scoped Classical BigOperators

variable {D : ℕ} {P Free Cable : Type} [Fintype Cable]

/-- The public partition of stored input slots into free bits and the two
ordered ends of each interval of exterior wires. -/
structure Bundle (N : Network D P (fun _ => 1)) (Free Cable : Type) (width : Cable → ℕ) where
  /-- The physical port for each remaining input and each linked endpoint bit. -/
  ports : Free ⊕ (Bool × (Σ c, Fin (width c))) ≃ P
  /-- Actual stored host of the low-team or high-team end of a cable. -/
  endpoint : Cable → Bool → N.Site
  atEnd : ∀ c side j, N.attach (ports (.inr (side,⟨c,j⟩))) = endpoint c side

namespace Bundle

variable {width : Cable → ℕ} {N : Network D P (fun _ => 1)} (B : Bundle N Free Cable width)

/-- The exterior cable goes directly between its two stored attachments.
Coincident attachments retain the same cable assignment at both occurrences. -/
def layout : Network D Free (fun _ => 1) where
  Site := N.Site
  Edge := N.Edge ⊕ Cable
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim N.src (fun c => B.endpoint c false)
  dst := Sum.elim N.dst (fun c => B.endpoint c true)
  width := Sum.elim N.width width
  attach f := N.attach (B.ports (.inl f))
  position := N.position
  in_ball := N.in_ball

/-- Read a free input or the indexed bit of a shared exterior cable. -/
def slotValue (x : Ports (fun _ : Free => 1)) (y : Ports width) :
    Free ⊕ (Bool × (Σ c, Fin (width c))) → Fin 1 → Bool
  | .inl f => x f
  | .inr (_,⟨c,j⟩) => fun _ => y c j

/-- Assignment to the ports of the original compressed pack. -/
def joined (x : Ports (fun _ : Free => 1)) (y : Ports width) : Ports (fun _ : P => 1) :=
  fun p => slotValue x y (B.ports.symm p)

private def localSlot (v : N.Site)
    (z : ∀ e : {e : B.layout.Edge // B.layout.src e = v ∨ B.layout.dst e = v},
      Fin (B.layout.width e.val) → Bool)
    (x : {f : Free // B.layout.attach f = v} → Fin 1 → Bool) :
    (s : Free ⊕ (Bool × (Σ c, Fin (width c)))) → N.attach (B.ports s) = v → Fin 1 → Bool
  | .inl f, h => x ⟨f,h⟩
  | .inr (false,⟨c,j⟩), h => fun _ => z ⟨.inr c,Or.inl ((B.atEnd c false j).symm.trans h)⟩ j
  | .inr (true,⟨c,j⟩), h => fun _ => z ⟨.inr c,Or.inr ((B.atEnd c true j).symm.trans h)⟩ j

/-- Each unchanged local table reads its original incident cables and the
appropriate stored positions in its external interval cables. -/
def tables {R : Type*} (T : N.Tables R) : B.layout.Tables R := fun v z x =>
  T v (fun e => z ⟨.inl e.val,e.property⟩) (fun p =>
    B.localSlot v z x (B.ports.symm p.val) ((congrArg N.attach (B.ports.apply_symm_apply _)).trans p.property))

private theorem localSlot_shared (a : B.layout.Assignment) (x : Ports (fun _ : Free => 1))
    (v : N.Site) (s : Free ⊕ (Bool × (Σ c, Fin (width c)))) (h : N.attach (B.ports s) = v) :
    B.localSlot v (fun e => a e.val) (fun p => x p.val) s h =
      slotValue x (fun c => a (.inr c)) s := by
  rcases s with f | ⟨side,c,j⟩
  · rfl
  · cases side <;> rfl

/-- For a complete cable assignment the local table reads both exterior
occurrences from exactly the bit shared by their two stored sites. -/
theorem read {R : Type*} (T : N.Tables R) (a : B.layout.Assignment) (x : Ports (fun _ : Free => 1))
    (v : N.Site) : B.layout.read (B.tables T) a x v =
      N.read T (fun e => a (.inl e)) (B.joined x (fun c => a (.inr c))) v := by
  apply congrArg (T v (fun e => a (.inl e.val)))
  funext p
  exact B.localSlot_shared a x v (B.ports.symm p.val) _

/-- Sewing the compressed pack sums once over each external bit, for
every fixed setting of the literal and index slots. -/
theorem value {R : Type*} [CommSemiring R] (T : N.Tables R) (x : Ports (fun _ : Free => 1)) :
    B.layout.value (B.tables T) x = ∑ y : Ports width, N.value T (B.joined x y) := by
  let eqv : B.layout.Assignment ≃ Ports width × N.Assignment :=
    (Equiv.sumPiEquivProdPi (fun e : N.Edge ⊕ Cable => Fin (Sum.elim N.width width e) → Bool)).trans
      (Equiv.prodComm _ _)
  let term := fun y : Ports width × N.Assignment => ∏ v, N.read T y.2 (B.joined x y.1) v
  have hs : B.layout.value (B.tables T) x = ∑ y, term y := by
    unfold Network.value
    apply Fintype.sum_equiv eqv _ _
    intro a
    apply Finset.prod_congr rfl
    intro v _
    exact B.read T a x v
  exact hs.trans (Fintype.sum_prod_type term)

/-- The unary use bits continue to be owned by their original boxes. Each
owner's read uses the same free and paired cable positions as its tag. -/
def words {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}
    {tags : N.Tables (Entry Param Gadget)} (w : PowerWords Team Param Gadget b N tags) :
    PowerWords Team Param Gadget b B.layout (B.tables tags) where
  site := w.site
  selected := B.tables w.selected
  located v _ _ i h := w.located v _ _ i h
  exact v _ _ := w.exact v _ _

/-- The actual sewn layout with all conditioned factors and unary readers. -/
def tracked {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}
    (t : Tracked Team Param Gadget b N) : Tracked Team Param Gadget b B.layout :=
  ⟨B.tables t.tags,B.words t.words⟩

/-- Sewing preserves the full formal parameter-polynomial expansion under
every assignment to the gadget values. -/
theorem tracked_tensor {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param] [CommSemiring E]
    {b : ℕ} (t : Tracked Team Param Gadget b N) (values : Gadget → E) (x : Ports (fun _ : Free => 1)) :
    ((B.tracked t).valued values).tensor x =
      ∑ y : Ports width, (t.valued values).tensor (B.joined x y) :=
  B.value (t.valued values).table x

end Bundle
end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSpecializedStep

/-! # Tagged tables after specialization on fixed reference-field geometry

The selected bin, seed orientations, interval order and profile indices are
those already chosen by the geometric step over the reference field. The
finite-field entries are then read at their true positions in the joint
gadget table. This lets the geometric constants precede the prime used by
the diagonal argument in characteristic zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Tracked

open Crossing Shortening Packing PlacedStep
open scoped BigOperators Classical

set_option maxHeartbeats 2000000

variable {D m k l next exp : ℕ} [NeZero D] {P I B : Type} [Fintype I] [Fintype B]
    {bits : P → ℕ} {Team Param Gadget K E : Type*} [Fintype Team] [Fintype Param]
    [Field K] [Field E] (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) {child : Fin k → PlacedPack D P bits K I l}
    (step : PlacedStep m B next child) (input : ∀ i, Tracked Team Param Gadget exp (child i).pack.layout)

/-- Apply the specialized profile identity at exactly the chosen public move.
The temporary scalar tables only fix the type of the geometry. The actual
private tags and original power words are supplied by `input`. -/
noncomputable def specializedOutput (q : step.Index e) :
    Tracked (Fin k × Team) Param Gadget exp (step.result e q).pack.layout :=
  output (e.specialize y hy) pos (step.retable fun _ _ _ _ => (0:E)) input q

/-- Over the selected scalar field, the reference-field histograms expand
the product exactly, including all choices whose weight specializes to zero. -/
theorem sum_specializedOutput (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports fun z : Fin k × P => bits z.2) :
    (∏ i, ((input i).valued values).tensor (fun p => x (i,p))) =
      ∑ q : step.Index e, ((specializedOutput e y hy pos step input q).valued values).tensor x :=
  sum_output (e.specialize y hy) pos (step.retable fun _ _ _ _ => (0:E)) input values lookup x

end Diagonal.CellEntries.Tracked

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckPackState

/-!
# Updating both public banks after a deterministic pack motion

The finite candidate and its deck translation are chosen once. A sparse
batched read computes the translated counts and adds them to the prior
bank. The updated mean numerators use the same candidate distribution at
every level. Both banks can feed the following pack directly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate
open VPVNP.VerifierNetwork (Frame)

/-- Stored physical counts and mean numerators between successive packs. -/
abbrev PriorPins (B : Type*) (q l w : ℕ) := (B × (Fin q → Deck l) × Fin w) ⊕ (B × Fin w)

/-- The motion-selection ports and the newly accumulated physical counts. -/
abbrev BankStatePins (B : Type*) (q l m w : ℕ) :=
  SelectionPins B q l m w ⊕ (B × (Fin q → Deck l) × Fin w)

/-- Direct wire to the new state bank for the next pack. -/
def nextPriorPin {B : Type*} {q l m w : ℕ} : PriorPins B q l w → BankStatePins B q l m w :=
  Sum.elim Sum.inr (fun p => .inl (.inl (.inl (.inl (.inr p)))))

/-- The selected physical motion and its exact accumulated histogram. -/
structure BankState {B : Type*} [Fintype B] {q l m w : ℕ} (P : ℕ) (prob : Fin m → ℚ)
    (x : Input B (Fin q → Deck l) m w → Bool) (base : B → ℚ)
    (y : BankStatePins B q l m w → Bool) (j : Fin m) (h : Fin q → Deck l) : Prop where
  /-- All candidate flags, mean numerators, and the selected pullback address. -/
  selected : PackSelected P prob x base (y ∘ Sum.inl) j h
  /-- The histogram after physically moving rows by the inverse translation. -/
  accumulated : ∀ b g, ParseBatchSort.value (fun i => y (.inr (b,g,i))) =
    inputCounts x none b g + inputCounts x (some j) b (h*g)

/-- A sum of two output-linear gate bounds has the same single volume factor. -/
theorem addVolumeCost (v a b r s n : ℕ) (hn : 0 < n) :
    v*a*n^r + v*b*n^s ≤ v*(a+b)*n^(r+s) := by
  have hr := Nat.pow_le_pow_right hn (Nat.le_add_right r s)
  have hs := Nat.pow_le_pow_right hn (Nat.le_add_left s r)
  exact (Nat.add_le_add (Nat.mul_le_mul_left (v*a) hr) (Nat.mul_le_mul_left (v*b) hs)).trans_eq (by ring)

private theorem sum_fits {B : Type*} {q l m w P K A : ℕ}
    {x : Input B (Fin q → Deck l) m w → Bool} {base : B → ℚ} (hP : 0 < P)
    (hx : PackInputFits q l m w P K A x base) : K+K < 2^w := by
  let n := Fintype.card (Fin q → Deck l)
  let D := P*n
  let L := A+P*(n*K)
  have hn : 1 ≤ n := Fintype.card_pos
  have hmass : K ≤ L := calc
    K = 1*K := (one_mul K).symm
    _ ≤ n*K := Nat.mul_le_mul_right K hn
    _ = 1*(n*K) := (one_mul _).symm
    _ ≤ P*(n*K) := Nat.mul_le_mul_right _ hP
    _ ≤ L := Nat.le_add_left _ _
  have hbig : K+L+3*D*n^2*K^2+2*n^2*L*K < 2^choiceBits n D K L := Nat.lt_log2_self
  exact (lt_of_le_of_lt (by omega : K+K ≤ K+L+3*D*n^2*K^2+2*n^2*L*K) hbig).trans_le
    (Nat.pow_le_pow_right (by decide) hx.width)

/-- Complete physical bank update after selection, with one full-cover
volume factor in its gate count. The probability denominator is independent
of the depth and count width. -/
theorem bankState_frames (B : Type) [Fintype B] (q m : ℕ) (prob : Fin m → ℚ)
    (hn : ∀ i, 0 ≤ prob i) (hsum : ∑ i, prob i = 1) :
    ∃ P D p : ℕ, 0 < P ∧ ∀ l w : ℕ, 1 ≤ l → P < 2^w →
      ∃ f : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w),
        f.size ≤ Fintype.card (Fin q → Deck l)*D*(l+w+1)^p ∧
        ∀ x base K A, PackInputFits q l m w P K A x base →
          ∃ j h, BankState P prob x base (f.eval x) j h := by
  obtain ⟨P,U,t,C,e,M,z,D₁,p₁,hP,makeSelect⟩ := packSelection_frames B q m prob hn hsum
  obtain ⟨D₂,p₂,compact⟩ := packCost_uniform B q m U t C e M z
  obtain ⟨D₃,p₃,makeUpdate⟩ := shiftBank_frames B q
  refine ⟨P,D₂+D₁+D₃,p₂+p₁+p₃,hP,?_⟩
  intro l w hl hw
  let v := Fintype.card (Fin q → Deck l)
  let n := l+w+1
  have hn' : 0 < n := by dsimp [n]; omega
  obtain ⟨sel,hs,hsel⟩ := makeSelect l w hl hw
  obtain ⟨upd,hu,hupd⟩ := makeUpdate l w
  let get : Frame (SelectionPins B q l m w) (CountBits B q l w ⊕ Fin (keyWidth q l)) :=
    Frame.initial (Sum.elim (fun a => .inl (.inr a)) Sum.inr)
  let f := (upd.subst get).withInput.subst sel
  refine ⟨f,?_,?_⟩
  · have h₁ := hs.trans ((Nat.add_le_add_right (compact l w) _).trans (addVolumeCost v D₂ D₁ p₂ p₁ n hn'))
    simpa [f,get,v,n] using (Nat.add_le_add h₁ hu).trans (addVolumeCost v (D₂+D₁) D₃ (p₂+p₁) p₃ n hn')
  · intro x base K A hx
    obtain ⟨j,h,chosen⟩ := hsel x base K A hx
    have first : f.eval x ∘ Sum.inl = sel.eval x := by funext a; simp [f]
    have raw : get.eval (sel.eval x) = Sum.elim (bankWord x j) (keyWord q l h) := by
      funext a
      cases a <;> simp [get,chosen.banks,chosen.key]
    refine ⟨j,h,⟨first.symm ▸ chosen,?_⟩⟩
    intro b g
    have row : (fun i => f.eval x (.inr (b,g,i))) =
        fun i => upd.eval (Sum.elim (bankWord x j) (keyWord q l h)) (b,g,i) := by
      funext i; simp [f,raw]
    rw [row,hupd]
    have cap := (Nat.add_le_add (hx.counts none b g) (hx.counts (some j) b (h*g))).trans_lt (sum_fits hP hx)
    exact Nat.mod_eq_of_lt cap

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellVisitClock

/-! # Uniform binary cost of arithmetic during private command expansion

All occurrences use the same expression and bit procedures at fixed arithmetic depth.
A bounded lexical environment contributes only its framed binary digits to their input.
A single polynomial clock bounds both procedures, their argument lengths, and the digits
of every intermediate address returned to the branch or loop dispatcher.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open CellSparse RationalHitting RationalHitting.StackLanguage

/-- Binary width available to one visit. Lexical variable indices use unary fields. -/
def visitWidth (M U J : ℕ) := 1+M.size+U.size+J

/-- Size multiplier for a two-expression record and its lexical environment. -/
def visitScale (d h : ℕ) := 6*64^(d+1)+3*h+4

/-- A common time polynomial in the binary width, fixed before any actual command is read. -/
noncomputable def visitClock (d h : ℕ) : TimeBound :=
  (.variable + evalClock d + bitClock d).comp (.const (visitScale d h) * .variable)

/-- Every lexical word is framed separately, including a zero loop counter. -/
theorem env_length (env : List ℕ) (h U : ℕ) (he : env.length ≤ h) (hu : ∀ i ∈ env, i ≤ U) :
    (Coding.code env).length ≤ h*(2*U.size+1) := by
  apply (listCode_length_le Nat.bits env U.size ?_).trans (Nat.mul_le_mul_right _ he)
  intro i hi
  simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (hu i hi)

private theorem argument_bounds {d h M U J : ℕ} {env : List ℕ} (he : env.length ≤ h)
    (hu : ∀ i ∈ env, i ≤ U) (a b : NatExpr) (ha : a.field ≤ M) (hb : b.field ≤ M)
    (ja : a.lexical ≤ J) (jb : b.lexical ≤ J) :
    (Coding.code (Address.pack d a,env)).length+1 ≤ visitScale d h * visitWidth M U J ∧
      (Coding.code ((Address.pack d a,Address.pack d b),env)).length+1 ≤ visitScale d h * visitWidth M U J := by
  let W := visitWidth M U J
  have aB (e : NatExpr) (hf : e.field ≤ M) (hj : e.lexical ≤ J) :
      (Coding.code (Address.pack d e)).length ≤ 64^(d+1)*W :=
    (Address.pack_length d e).trans (Nat.mul_le_mul_left _ (by
      have := Nat.size_le_size hf; dsimp [W,visitWidth]; omega))
  have h₁ := aB a ha ja
  have h₂ := aB b hb jb
  have hs := (env_length env h U he hu).trans (Nat.mul_le_mul_left h (show 2*U.size+1 ≤ 3*W by
    dsimp [W,visitWidth]; omega))
  have Wpos : 1 ≤ W := by dsimp [W,visitWidth]; omega
  rw [← Nat.mul_assoc, Nat.mul_comm h 3, Nat.mul_assoc] at hs
  change _ ≤ (6*64^(d+1)+3*h+4)*W ∧ _ ≤ (6*64^(d+1)+3*h+4)*W
  simp only [prod_code_length,Nat.add_mul,Nat.mul_assoc]
  omega

private theorem expr_value_le (d : ℕ) (e : NatExpr) (env : List ℕ) (hd : Address.depth e ≤ d) :
    (e.eval env).bits.length ≤ (clocks d).expr e env := by
  let p := (Address.machine d).choose
  have bound := p.size (Address.pack d e,env)
  rw [Address.eval_pack e env hd] at bound
  apply bound.trans
  change p.bound.eval _ ≤ (pairClock p).eval _
  simp only [pairClock,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_variable,TimeBound.eval_numeral]
  omega

/-- One visited expression has bounded input length, bounded clock, and a bounded binary result. -/
theorem expression_visit {d h M U J : ℕ} {env : List ℕ} (he : env.length ≤ h)
    (hu : ∀ i ∈ env, i ≤ U) (e : NatExpr) (hd : Address.depth e ≤ d) (hf : e.field ≤ M)
    (hj : e.lexical ≤ J) :
    (Coding.code (Address.pack d e,env)).length+1 ≤ (visitClock d h).eval (visitWidth M U J) ∧
    (clocks d).expr e env ≤ (visitClock d h).eval (visitWidth M U J) ∧
    (e.eval env).bits.length ≤ (visitClock d h).eval (visitWidth M U J) := by
  have input := (argument_bounds (d := d) he hu e e hf hf hj hj).1
  have cost := (evalClock d).monotone input
  have value := expr_value_le d e env hd
  change _ ≤ (evalClock d).eval _ at value
  simp only [visitClock,TimeBound.eval_comp,TimeBound.eval_add,TimeBound.eval_variable,
    TimeBound.eval_mul,TimeBound.eval_const,clocks]
  omega

/-- Extracting a bit pays for the packed pair of addresses and the shared lexical environment. -/
theorem bit_visit {d h M U J : ℕ} {env : List ℕ} (he : env.length ≤ h)
    (hu : ∀ i ∈ env, i ≤ U) (v i : NatExpr) (hv : v.field ≤ M) (hi : i.field ≤ M)
    (jv : v.lexical ≤ J) (ji : i.lexical ≤ J) :
    (Coding.code ((Address.pack d v,Address.pack d i),env)).length+1 ≤ (visitClock d h).eval (visitWidth M U J) ∧
    (clocks d).bit v i env ≤ (visitClock d h).eval (visitWidth M U J) := by
  have input := (argument_bounds (d := d) he hu v i hv hi jv ji).2
  have cost := (bitClock d).monotone input
  simp only [visitClock,TimeBound.eval_comp,TimeBound.eval_add,TimeBound.eval_variable,
    TimeBound.eval_mul,TimeBound.eval_const,clocks]
  omega

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellBoxLexical

/-! # Lexical index bounds for repeated one-copy factors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

private theorem row_lexical {α : Type} (off : NatExpr) (ws : List ℕ) (p : α → Bool)
    (rs : List α) : (rowTest (tableWires off ws) p rs).lexical ≤ off.lexical := by
  apply Term.any_lexical_le
  intro t ht
  obtain ⟨z,_,hz⟩ := List.mem_filterMap.mp ht
  split at hz <;> simp_all only [Option.some.injEq, reduceCtorEq]
  subst t
  apply wordIs_lexical_le
  intro a ha
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
  simp [NatExpr.lexical]

/-- A gadget selector references only counters in its supplied offset. -/
theorem factorSelect_lexical_le (off : NatExpr) (id : ℕ) (f : Factor) :
    (factorSelect off id f).lexical ≤ off.lexical := by
  cases f with
  | gadget ws rs => exact row_lexical off ws (fun x => decide (x = id)) rs
  | _ => exact Nat.zero_le _

private theorem pass_lexical (off copy : NatExpr) (f : Factor) :
    (factorPass off copy f).lexical ≤ max off.lexical copy.lexical := by
  cases f with
  | truth w r => exact (row_lexical off w id r).trans (le_max_left ..)
  | sign w r | gadget w r => exact (row_lexical off w (fun _ => true) r).trans (le_max_left ..)
  | unary w p => simp [factorPass, Term.lexical, NatExpr.lexical]

private theorem sign_lexical (off : NatExpr) (f : Factor) : (factorSign off f).lexical ≤ off.lexical := by
  cases f with
  | sign w r => exact row_lexical off w id r
  | _ => exact Nat.zero_le _

private theorem range_lexical (off : NatExpr) (limit : ℕ) (f : Factor) : (rangeTerm limit off f).lexical ≤ off.lexical := by
  cases f with
  | gadget w r => exact row_lexical off w (fun x => decide (limit ≤ x)) r
  | _ => exact Nat.zero_le _

private theorem fragment_lexical (b : BoxBlock) (start : ℕ) (body : FactorBody) {K : ℕ}
    (h : ∀ f j off i, j.lexical = 0 → off.lexical = 0 → i.lexical = 0 → (body f j off i).lexical ≤ K) :
    (b.fragment start body).lexical ≤ K := by
  refine max_le (Nat.zero_le _) (sequence_lexical_le _ ?_)
  intro s hs
  obtain ⟨fj,_,rfl⟩ := List.mem_map.mp hs
  exact h _ _ _ _ rfl rfl rfl

/-- Each sparse box introduces only the innermost copy counter. All three
arguments passed to the body have lexical index zero, irrespective of its copy stride. -/
theorem sweep_lexical_le (body : FactorBody) (bs : List BoxBlock) (start : ℕ) {K : ℕ}
    (h : ∀ f j off i, j.lexical = 0 → off.lexical = 0 → i.lexical = 0 → (body f j off i).lexical ≤ K) :
    (sweep body bs start).lexical ≤ K := by
  induction bs generalizing start with
  | nil => exact Nat.zero_le _
  | cons b bs ih => exact max_le (fragment_lexical b start body h) (ih _)

/-- The complete factor scan fits the directory interpreter's lexical-index bound. -/
theorem factorSweep_lexical_le (D : Directory) (aux : ℕ) :
    (sweep (factorBody aux) D.blocks 0).lexical ≤ 2 := by
  apply sweep_lexical_le
  intro f _ off i _ hoff hi
  let a := NatExpr.add (.lit aux) off
  have ha : a.lexical = 0 := by simp [a,NatExpr.lexical,hoff]
  have hp := pass_lexical a i (f.shift aux)
  have hs := sign_lexical a (f.shift aux)
  change max (factorPass a i (f.shift aux)).guard.lexical (factorSign a (f.shift aux)).sign.lexical ≤ 2
  simp only [Term.guard_lexical, Term.sign_lexical, max_le_iff]
  omega

/-- All range checks fit the same lexical-index bound. -/
theorem Directory.rangeGuard_lexical_le (D : Directory) : D.rangeGuard.lexical ≤ 2 := by
  apply sweep_lexical_le
  intro f j off i _ hoff _
  rw [Term.guard_lexical]
  exact (range_lexical off _ f).trans (by omega)

/-- The prefix count steps add only the candidate counter under the box-copy counter. -/
theorem Gadget.steps_lexical_le (D : Directory) (cap aux id : ℕ) :
    (sweep (stepBody cap aux id) D.blocks 0).lexical ≤ 2 := by
  apply sweep_lexical_le
  intro f j off _ hj hoff _
  let a := NatExpr.add (.lit aux) off
  have ha : a.lexical = 0 := by simp [a, NatExpr.lexical, hoff]
  have hs := factorSelect_lexical_le a id (f.shift aux)
  exact (Prefix.stepGen_lexical_le 0 cap j (factorSelect a id (f.shift aux))).trans (by omega)

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellProfileLexical

/-! # Lexical indices in the complete compact profile checker -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix

/-- A static term match reads lanes of the given symbolic copy only. -/
theorem selectTerm_lexical_le (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) :
    (selectTerm off p w t i).lexical ≤ i.lexical := by
  apply wordIs_lexical_le
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  simp [portExpr,NatExpr.lexical]

private theorem rangeGen_lexical_le (off copies : ℕ) (s : Port) (w terms : ℕ) :
    (rangeGen off copies s w terms).lexical ≤ 0 := by
  simp only [rangeGen,Stmt.lexical,NatExpr.lexical,zero_max,Term.guard_lexical]
  apply Term.any_lexical_le
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact selectTerm_lexical_le ..

private theorem termGen_lexical_le (base off copies : ℕ) (s : Port) (w t adv : ℕ) :
    (termGen base off copies s w t adv).lexical ≤ 1 := by
  apply max_le
  · have h := generator_lexical_le (termBase base copies t) copies copies (selectTerm off s w t)
    have h₁ := selectTerm_lexical_le off s w t (.index 0)
    change _ ≤ 0 at h₁
    omega
  · rw [Term.guard_lexical]
    split <;> simp [Term.lexical,NatExpr.lexical]

private theorem routeGen_lexical_le (base off copies : ℕ) (s : Port) (w terms : ℕ) (r : Route) :
    (routeGen base off copies s w terms r).lexical ≤ 2 := by
  simp only [routeGen,Stmt.lexical,Term.guard_lexical,Term.lexical,NatExpr.lexical,zero_max,
    laneTest,Term.implies_lexical,Term.equal_lexical,flagTerm_lexical,portExpr,Port.expr_lexical,max_le_iff]
  have h := selectTerm_lexical_le off s w r.term (.index 2)
  change _ ≤ 2 at h
  omega

/-- The deepest three-loop route reads copy index 2, candidate index 1, and lane
index 0. All other profile checks stay within this same absolute index bound. -/
theorem profileGen_lexical_le (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ) (routes : List Route) :
    (profileGen base off copies s w hist routes).lexical ≤ 2 := by
  apply max_le ((rangeGen_lexical_le ..).trans (by decide))
  apply max_le <;> apply sequence_lexical_le <;> intro a ha <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  · exact (termGen_lexical_le ..).trans (by decide)
  · exact routeGen_lexical_le ..

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASparseCells

/-!
# Exact private contractions from compact cell descriptions

The installed generator is fixed at its syntactic depth. The descriptor stores
the sparse cell program and the true boundary data. The sums over finite native
RAM histories and over internal cell assignments agree over the integers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro CellMacro.Generator CellSparse CellDispatch VPVNP.BurstRAM

/-- Information specific to one call of the fixed sparse generator. -/
structure CellInput where
  /-- Sparse wiring, local table and subtotal declarations. -/
  directory : Directory
  /-- Number of freely chosen internal wire bits. -/
  privateWires : ℕ
  /-- Actual supplied bits in the order of their external wire addresses. -/
  external : List Bool

/-- Fixed literal pushes followed by one guess per private wire and all sparse checks. -/
def CellInput.stmt (c : CellInput) : Stmt := withExternal c.external (c.directory.program c.privateWires)

/-- Complete signed weight of this cell on the supplied external assignment. -/
noncomputable def CellInput.weight (c : CellInput) : ℤ :=
  ∑ x : Fin c.privateWires → Bool, c.directory.weight (lookup (List.ofFn x ++ c.external))

/-- The elementary clock before the private stack-to-multitape simulation. -/
noncomputable def CellInput.allowance (w d : ℕ) (c : CellInput) : ℕ :=
  3*((CompactFrame.pack w (serialized d c.stmt)).length*w) + scanCost (jobs (clocks d) d c.stmt []) +
    (2*(stream (c.stmt.expand [])).length+1) + budget (c.stmt.expand [])

/-- Each supplied bit adds at most 183 elementary ticks to the whole allowance, including
word loading, literal generation, reverse copying and interpretation. The extra word in
this estimate covers the final partial word of the packed input. -/
theorem CellInput.allowance_le (w d : ℕ) (c : CellInput) :
    let s := c.directory.program c.privateWires
    c.allowance w d ≤ 3*(2*(serialized d s).length+1+w) + scanCost (jobs (clocks d) d s []) +
      (2*(stream (s.expand [])).length+1) + budget (s.expand []) + 183*c.external.length := by
  let s := c.directory.program c.privateWires
  have size : (CompactFrame.pack w (serialized d c.stmt)).length*w ≤
      2*(12*c.external.length+(serialized d s).length)+1+w := by
    rw [CompactFrame.length_pack, CellInput.stmt, serialized_withExternal,
      List.length_append, length_externalRecords]
    apply (Nat.div_mul_le_self ..).trans
    dsimp [s]
    omega
  obtain ⟨streamLen,byteBudget⟩ := byteCosts_withExternal c.external s []
  have cost := scanCost_withExternal c.external s (clocks d) d []
  change (stream (c.stmt.expand [])).length = _ at streamLen
  change budget (c.stmt.expand []) = _ at byteBudget
  change scanCost (jobs (clocks d) d c.stmt []) = _ at cost
  dsimp only [allowance]
  change 3*_ + _ + _ + _ ≤ 3*(2*(serialized d s).length+1+w)+scanCost (jobs (clocks d) d s [])+
    (2*(stream (s.expand [])).length+1) + budget (s.expand []) + 183*c.external.length
  omega

/-- At the checked syntax depth the compact frontend generates the required private
stream from the real initially empty bank; this statement includes the external bits. -/
theorem CellInput.compiles (c : CellInput) {d h : ℕ} (hs : (c.directory.program c.privateWires).FitsDepth d h) :
    ∃ t ≤ scanCost (jobs (clocks d) d c.stmt []), (generate d h).Runs t (io (serialized d c.stmt) [] [])
      (io [] [] (stream (c.stmt.expand [])).reverse) := by
  have fits : c.stmt.FitsDepth d h := (fits_withExternal ..).2 hs
  simpa only [List.append_nil, show RationalHitting.StackLanguage.Coding.code ([] : List ℕ) = [] from rfl] using generate_run d h c.stmt [] [] fits

/-- The signed sum over the actual private tape paths on the canonical burst is precisely
the sum over all internal assignments to this sparse cell. -/
theorem CellInput.native_sum (c : CellInput) {w d h n : ℕ} (hw : 0 < w)
    (hs : (c.directory.program c.privateWires).FitsDepth d h) (room : 2*c.allowance w d ≤ n^25) :
    ∑ o ∈ choices (generate d h) n (CompactFrame.pack w (serialized d c.stmt)), o.2.value = c.weight := by
  obtain ⟨t, ht, run⟩ := c.compiles hs
  have bound : 2*(3*((CompactFrame.pack w (serialized d c.stmt)).length*w) + t +
      (2*(stream (c.stmt.expand [])).length+1) + budget (c.stmt.expand [])) ≤ n^25 := by
    unfold allowance at room
    omega
  exact (sum_choices_packed _ n hw _ _ run bound).trans (value_external_directory ..)

/-- The exact signed product of all cells assigned to this team, using the finite
native histories of the sparse compiler and the actual directory arguments. -/
theorem sparse_directory_sum {w d h n : ℕ} {f : Frame} {m : Memory w} (pub : Arg → Word w)
    (cells : ℕ → CellInput) (hw : 0 < w)
    (span : ∀ i < f.count, (m (f.address i)).val = f.team →
      (m (f.address i+1)).val + (m (f.address i+2)).val ≤ 2^w)
    (cap : ∀ i < f.count, (m (f.address i)).val = f.team →
      (m (f.address i+2)).val ≤ TeamScales.width n (1/2))
    (words : ∀ i < f.count, (m (f.address i)).val = f.team →
      TeamRAM.previous m (f.burst m i) = CompactFrame.pack w (serialized d (cells i).stmt))
    (depth : ∀ i < f.count, (m (f.address i)).val = f.team →
      ((cells i).directory.program (cells i).privateWires).FitsDepth d h)
    (clock : ∀ i < f.count, (m (f.address i)).val = f.team → 2*(cells i).allowance w d ≤ n^25) :
    ∑ es ∈ f.histories pub m (choices (generate d h) n), (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ((f.ownedRows m 0 f.count).map (fun i => (cells i).weight)).prod := by
  let payload (i : ℕ) := serialized d (cells i).stmt
  let ops (i : ℕ) := (cells i).stmt.expand []
  have ok : PackedRows f m (generate d h) n payload ops := by
    refine ⟨hw,span,cap,words,?_⟩
    intro i hi own
    obtain ⟨t, ht, run⟩ := (cells i).compiles (depth i hi own)
    have tm := clock i hi own
    unfold CellInput.allowance at tm
    refine ⟨t,run,?_⟩
    dsimp [payload,ops]
    omega
  rw [sum_directory pub _ n ok]
  congr 1
  apply List.map_congr_left
  intro i _
  exact value_external_directory ..

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellDirectoryBudget

/-! # Execution budget of the complete signed cell validator

Source-level bounds on the actual directory fields imply bounds on all addresses
reached by private copies. The resulting degree-ten clock accounts for wire
guesses, every local scratch rectangle, all checks and the signed factor sweep.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Compact directory fields bound all addresses of all expanded factor occurrences,
including copies of a repeated box and outer reported-use wires. -/
theorem Directory.CompactFields.boxBounds {D : Directory} {p M : ℕ} (h : D.CompactFields p M) :
    D.BoxBounds M (4*(M+1)^3) := by
  intro o ho
  rw [← D.blocks_visits] at ho
  obtain ⟨b,hb,ho⟩ := List.mem_flatMap.mp ho
  obtain ⟨i,hi,ho'⟩ := List.mem_flatMap.mp ho
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ho'
  obtain ⟨hbase,hstride,hcopies,_⟩ := (h.boxes b hb).1
  have hiM := (List.mem_range.mp hi).le.trans hcopies
  obtain ⟨ht,hf'⟩ := (h.boxes b hb).2 f hf
  refine ⟨ht,?_⟩
  have addr (x : ℕ) (hx : x ≤ M) : b.base + i*b.stride + x ≤ 4*(M+1)^3 := by
    calc
      _ ≤ M + M*M + M := by gcongr
      _ ≤ _ := by nlinarith only [Nat.zero_le M,Nat.zero_le (M^2),Nat.zero_le (M^3)]
  cases f with
  | truth ws rs | sign ws rs | gadget ws rs => exact fun w hw => addr w (hf' w hw)
  | unary w port =>
    obtain ⟨hw,hpb,hpc,_⟩ := hf'
    refine ⟨addr w hw,?_⟩
    calc
      _ = port.base + i*port.copyStride := by simp [Port.atBit]
      _ ≤ M + M*M := by gcongr
      _ ≤ _ := by nlinarith only [Nat.zero_le M,Nat.zero_le (M^2),Nat.zero_le (M^3)]

/-- Complete private binary instruction-stream length for the actual generated
program, in terms of the compact field, descriptor-count and subtotal-count bounds. -/
theorem Directory.program_work_polynomial (D : Directory) (p : ℕ) (env : List ℕ) (M : ℕ)
    (h : D.CompactFields p M) (hr : D.records.length ≤ M) (hg : D.reportedCounts.length ≤ M) :
    work (D.program p) env ≤ 30000*(M+2)^10 := by
  let A := 4*(M+1)^3
  have hM : M ≤ A := by dsimp [A]; nlinarith only [Nat.zero_le M,Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have hguess : work (.loop (.lit p) (.fixed .guess)) env = 2*p := by
    simp [work_loop,NatExpr.eval,Op.bits,List.map_const',Nat.mul_comm]
  have hw := D.recordGuards_work_le env M h.records
  have hb := h.boxBounds
  have hf := factorSweep_work_le D 0 env hb
  have hrg := D.rangeGuard_work_le env hb
  have hs := D.subtotalGuards_work_polynomial env hb h.visits hg le_rfl (fun bits hbits =>
    ⟨(h.reports bits hbits).1, fun b hbit => ((h.reports bits hbits).2 b hbit).trans hM⟩)
  simp only [Directory.program,Directory.checkAssignment,Directory.countGuards,work_seq,hguess]
  calc
    _ ≤ 2*M + (M*(16000*(M+2)^9) +
          (M*(2*guardCost A (factorNodeBound M)) + (M*guardCost A (factorNodeBound M) + 5000*(M+2)^8))) := by
      apply Nat.add_le_add (Nat.mul_le_mul_left _ h.privateWires)
      apply Nat.add_le_add (hw.trans (Nat.mul_le_mul_right _ hr))
      apply Nat.add_le_add (by simpa [A] using hf.trans (Nat.mul_le_mul_right _ h.visits))
      exact Nat.add_le_add (hrg.trans (Nat.mul_le_mul_right _ h.visits)) hs
    _ ≤ _ := by
      dsimp [guardCost,factorNodeBound,A]
      nlinarith only [Nat.zero_le M,Nat.zero_le (M^2),Nat.zero_le (M^3),Nat.zero_le (M^4),Nat.zero_le (M^5),
        Nat.zero_le (M^6),Nat.zero_le (M^7),Nat.zero_le (M^8),Nat.zero_le (M^9),Nat.zero_le (M^10)]

/-- Every execution branch of the decoded private cell program has this polynomial
clock, including the unary read offsets and terminal fetch. -/
theorem Directory.program_budget_polynomial (D : Directory) (p : ℕ) (env : List ℕ) (M : ℕ)
    (h : D.CompactFields p M) (hr : D.records.length ≤ M) (hg : D.reportedCounts.length ≤ M) :
    budget ((D.program p).expand env) ≤ 150000*(M+2)^10 + 2 := by
  apply (budget_le _).trans
  change 5 * work (D.program p) env + 2 ≤ _
  rw [show 150000 = 5*30000 by decide, Nat.mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (D.program_work_polynomial p env M h hr hg)) _

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketFields

/-! # Numerical fields actually sent in a sparse private cell packet

The typed input stores full source data, including histogram values and gadget identifiers
that can disappear when their Boolean tests are compiled.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

/-- Raw factor data include every gadget ID in the stored local table. -/
def FactorFields (f : Factor) (U : ℕ) : Prop :=
  f.FieldBound U ∧ match f with
    | .gadget _ ids => ∀ id ∈ ids, id ≤ U
    | _ => True

/-- Raw records retain all advertised histogram integers and all four fields of every
box reference, even if the corresponding guard performs only a presence test. -/
def RecordFields (r : Record) (U : ℕ) : Prop :=
  r.GuardBound U ∧ match r with
    | .profile _ _ _ hist _ => ∀ count ∈ hist, count ≤ U
    | .box id base copies stride => id ≤ U ∧ base ≤ U ∧ copies ≤ U ∧ stride ≤ U
    | _ => True

/-- Bounds on scalar values and list prefixes of the *stored* directory. The box
conditions quantify over the entire private directory, including unreferenced tables. -/
structure RawFields (D : Directory) (p U : ℕ) : Prop where
  /-- Initial number of internal wire guesses. -/
  privateWires : p ≤ U
  /-- Length prefixes on the three top-level lists. -/
  lengths : D.boxes.length ≤ U ∧ D.records.length ≤ U ∧ D.reportedCounts.length ≤ U
  /-- Per-box factor count, key addresses, row IDs and original port fields. -/
  boxes : ∀ fs ∈ D.boxes, fs.length ≤ U ∧ ∀ f ∈ fs, FactorFields f U
  /-- Every original public record, including its count and range literals. -/
  records : ∀ r ∈ D.records, RecordFields r U
  /-- Width prefix and addresses of each reported binary word. -/
  reports : ∀ bs ∈ D.reportedCounts, bs.length ≤ U ∧ ∀ b ∈ bs, b ≤ U

private abbrev Small (U : ℕ) (xs : List ℕ) : Prop := ∀ x ∈ xs, x ≤ max 3 U

private theorem small_cons {x U : ℕ} {xs : List ℕ} (hx : x ≤ max 3 U) (h : Small U xs) :
    Small U (x::xs) := by
  intro y hy; rcases List.mem_cons.mp hy with rfl | hy
  · exact hx
  · exact h y hy

private theorem small_append {U : ℕ} {xs ys : List ℕ} (h : Small U xs) (g : Small U ys) :
    Small U (xs++ys) := by
  intro x hx; rcases List.mem_append.mp hx with hx|hx
  · exact h x hx
  · exact g x hx

private theorem small_list {α : Type} {U : ℕ} (f : α → List ℕ) (xs : List α)
    (hlen : xs.length ≤ U) (h : ∀ x ∈ xs, Small U (f x)) : Small U (fieldList f xs) := by
  apply small_cons (hlen.trans (le_max_right ..))
  intro i hi
  obtain ⟨x,hx,hi⟩ := List.mem_flatMap.mp hi
  exact h x hx i hi

private theorem small_vector {xs : List ℕ} {U : ℕ}
    (hl : xs.length ≤ U) (hs : Small U xs) : Small U (vector xs) :=
  small_cons (hl.trans (le_max_right ..)) hs

private theorem port_fields {p : Port} {U : ℕ} (hp : Profile.PortBound U p) : Small U (port p) := by
  rcases hp with ⟨hb,hc,hl⟩
  intro x hx
  simp only [port,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> omega

private theorem factor_fields (f : Factor) {U : ℕ} (h : FactorFields f U) : Small U (factor f) := by
  cases f with
  | truth ws rs | sign ws rs =>
    obtain ⟨⟨⟨hw,hr⟩,hws⟩,_⟩ := h
    apply small_append (small_append (by intro x hx; simp at hx; omega)
      (small_vector hw (fun i hi => (hws i hi).trans (le_max_right ..))))
    apply small_vector (by simpa using hr)
    intro i hi
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hi
    cases b with
    | false => exact (show 0 ≤ max 3 U from Nat.zero_le _)
    | true => exact (show 1 ≤ max 3 U by omega)
  | gadget ws ids =>
    obtain ⟨⟨⟨hw,hr⟩,hws⟩,hids⟩ := h
    exact small_append (small_append (by intro x hx; simp at hx; omega)
      (small_vector hw (fun i hi => (hws i hi).trans (le_max_right ..))))
      (small_vector hr (fun i hi => (hids i hi).trans (le_max_right ..)))
  | unary w p =>
    obtain ⟨⟨_,hw,hp⟩,_⟩ := h
    apply small_append _ (port_fields hp)
    intro x hx; simp at hx; omega

private theorem record_fields (r : Record) {U : ℕ} (h : RecordFields r U) : Small U (record r) := by
  cases r with
  | zero c l p =>
    obtain ⟨⟨hc,hl,hp⟩,_⟩ := h
    exact small_append (by intro x hx; simp at hx; omega) (port_fields hp)
  | equal c l p q =>
    obtain ⟨⟨hc,hl,hp,hq⟩,_⟩ := h
    exact small_append (small_append (by intro x hx; simp at hx; omega) (port_fields hp)) (port_fields hq)
  | box id base c stride =>
    obtain ⟨_,hi,hb,hc,hs⟩ := h
    intro x hx; simp [record] at hx; omega
  | profile c p w hist rs =>
    obtain ⟨⟨hc,hw,hh,hr,hp,hrs⟩,hvalues⟩ := h
    apply small_append (small_append (small_append (small_append ?_ (port_fields hp)) ?_) ?_) ?_
    · intro x hx; simp at hx; omega
    · intro x hx; simp at hx; omega
    · exact small_vector hh (fun i hi => (hvalues i hi).trans (le_max_right ..))
    · apply small_list _ _ hr
      intro rt ht
      obtain ⟨ht,hl,ho,hc⟩ := hrs rt ht
      apply small_append (small_append ?_ (port_fields ho)) (port_fields hc)
      intro x hx; simp at hx; omega

/-- Every transported scalar is bounded by the numeric data scale or the fixed tag 3. -/
theorem words_bounded (D : Directory) (p : ℕ) {U : ℕ} (h : RawFields D p U) :
    ∀ x ∈ words D p, x ≤ max 3 U := by
  apply small_append (small_append (small_append ?_ ?_) ?_) ?_
  · intro x hx; simp at hx; have := h.privateWires; omega
  · apply small_list _ _ h.lengths.1
    intro fs hs
    obtain ⟨hl,hf⟩ := h.boxes fs hs
    exact small_list _ _ hl (fun f hmem => factor_fields f (hf f hmem))
  · exact small_list _ _ h.lengths.2.1 (fun r hr => record_fields r (h.records r hr))
  · apply small_list _ _ h.lengths.2.2
    intro bs hb
    obtain ⟨hl,ha⟩ := h.reports bs hb
    exact small_vector hl (fun x hx => (ha x hx).trans (le_max_right ..))

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankBoxMerged

/-! # Paid-site observations from a merged private box directory

The emitted row points at a specified slot in the owning cell's directory.
Resolving that slot in the actual occurrence traversal produces one genuine
paid-entry address per copy, even when distinct entries have equal scalars.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBinding

open BankPacket BankPacket.Paid PaidBox Crossing Crossing.CellBox CellSparse
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0179 (rows_shape stage_lt)

variable {n : ℕ} (w : Fin n → ℕ) (copies off id : ℕ) (physical : Fin n → ℕ)

/-- A site's record segment resolved against the full cell's private box list. -/
def fragment (boxes : List (List Factor)) : Directory :=
  ⟨boxes,(rows w).map (RecordCode.read (fields w copies off id physical)),[]⟩

private theorem fragment_occurrences (boxes : List (List Factor)) (f : Factor) (hbox : boxes.getD id [] = [f]) :
    (fragment w copies off id physical boxes).occurrences = List.ofFn fun i : Fin copies =>
      (⟨f,(off+copies*(∑ r,w r))+i.val*(∑ r,w r),i.val⟩ : Occurrence) := by
  simp only [fragment,Directory.occurrences,rows_shape,List.flatMap_append]
  rw [show ((stageRecords copies (copies*∑ r,w r) (src w copies)).map (fun r => r.shift off)).flatMap _ =
      ([] : List Occurrence) from List.flatMap_eq_nil_iff.mpr (fun r hr => by
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
        obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hq
        rfl)]
  rw [show (List.ofFn (bundleTie w (fields w copies off id physical))).flatMap _ =
      ([] : List Occurrence) from List.flatMap_eq_nil_iff.mpr (fun r hr => by
        obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hr
        rfl)]
  simp only [List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,hbox,List.map_cons,List.map_nil]
  rw [← List.map_eq_flatMap]
  apply List.ext_getElem <;> simp

/-- The copy-major region of the canonical slab reads precisely the physical source lane. -/
theorem canonical_read (bank : ℕ → Bool) (i : Fin copies) (k : Fin (∑ r,w r)) :
    canonical w copies physical bank (copies*(∑ r,w r)+(i.val*(∑ r,w r)+k.val)) =
      data w copies physical bank i k := by
  simp [canonical,stageBank,packedBank_read,inputBank_read]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
  (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)

/-- Genuine local table address recovered from a copy of the wired physical incident lanes. -/
noncomputable def entryAt (physical : Fin (Fintype.card (Bundle (e.net a) v)) → ℕ)
    (bank : ℕ → Bool) (i : Fin copies) : e.Entry :=
  let bit (l : Lane (e.net a) v) := data (widths (e.net a) v) copies physical bank i ((laneOrder (e.net a) v) l)
  ⟨a,v,(fun u k => bit (.inl ⟨u,k⟩)),(fun u k => bit (.inr ⟨u,k⟩))⟩

/-- On a valid physical bank, the merged site's actual occurrence traversal selects
exactly the table positions of its incident wires, with its supplied box ID and cell offset. -/
theorem observations (physical : Fin (Fintype.card (Bundle (e.net a) v)) → ℕ)
    (boxes : List (List Factor)) (bank : ℕ → Bool)
    (hbox : boxes.getD id [] = [tableFactor e position a v])
    (hvalid : ∀ r ∈ (fragment (widths (e.net a) v) copies off id physical boxes).records, r.Valid boxes bank) :
    (fragment (widths (e.net a) v) copies off id physical boxes).observations bank =
      some (List.ofFn (fun i => (false,some (position (entryAt copies e a v physical bank i))))) := by
  let w := widths (e.net a) v
  let d := arity e a v
  have he := ((valid_iff w copies off id physical boxes bank).mp hvalid).2
  let result (i : Fin copies) := (false,some (position (entryAt copies e a v physical bank i)))
  have h (i : Fin copies) : (tableFactor e position a v).observe bank (off+copies*d+i.val*d) i.val = some (result i) := by
    rw [tableFactor,observe_factor]
    let z₁ := fun l => bank (off+copies*d+i.val*d+((laneOrder (e.net a) v) l).val)
    let z₂ := fun l => data w copies physical bank i ((laneOrder (e.net a) v) l)
    change some (false,some (localRow (e.net a) (ids e position a) v z₁)) =
      some (false,some (localRow (e.net a) (ids e position a) v z₂))
    apply congrArg (fun z => some (false,some (localRow (e.net a) (ids e position a) v z)))
    funext l
    let k := laneOrder (e.net a) v l
    change bank (off+copies*d+i.val*d+k.val) = data w copies physical bank i k
    have hlt := stage_lt i k
    rw [show off+copies*d+i.val*d+k.val = off+(copies*d+(i.val*d+k.val)) by omega,
      he _ (Nat.add_lt_add_left hlt _)]
    exact canonical_read w copies physical bank i k
  rw [Directory.observations,fragment_occurrences _ _ _ _ _ boxes _ hbox,List.ofFn_eq_map,List.mapM_map,List.ofFn_eq_map]
  change (List.finRange copies).mapM (fun i => (tableFactor e position a v).observe bank
    (off+copies*d+i.val*d) i.val) = some _
  rw [funext h]
  exact List.mapM_pure (m := Option) (f := result)

end Packing.PaidBinding

end BorderVNP
end Computability
end OAI

end
