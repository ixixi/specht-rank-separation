module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0045
public import OAI.Computability.BorderVNP.PlaneProof.S0026
public import OAI.Computability.BorderVNP.PlaneProof.S0046
public import OAI.Computability.VPVNP.JointScalarCore
public import OAI.Computability.VPVNP.LogBounds
public import OAI.Computability.BorderVNP.PlaneProof.S0015
public import OAI.Computability.BorderVNP.PlaneProof.S0047
public import OAI.Computability.BorderVNP.PlaneProof.S0027

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamTapeSortingLanes

/-! # Checking two virtual sorting blocks on one processor

The primary block always runs. On processors assigned a second, initially empty block,
an accepting halt of the first checker transfers to the second. A rejection terminates
immediately. The two sets of stacks are disjoint, so both terminal decisions are checked
on the same raw physical assignment, and the two clocks add.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting.Lanes

open VPVNP RAMTape

private def onAccept {K Q : Type} (r : Routine K Q) : Routine K Q where
  entry := r.entry
  code q := match r.code q with
    | .halt true => .goto none
    | op => op

private theorem return_count {K Q : Type} [DecidableEq K] (r : Routine K Q)
    (n m weight : ℕ) (q : Option Q) (s : Stacks K) (hc : r.AllStopsFrom (fun _ _ => False) n q s)
    (c : ℕ → Stacks K → ℕ) (hnext : ∀ t ≥ m, ∀ z, c t z = weight) :
    (onAccept r).countFrom c (n+m) q s = r.countFrom (fun _ _ => 0) n q s * weight := by
  induction n generalizing q s with
  | zero => cases q <;> exact hc.elim
  | succ n ih =>
    cases q with
    | none => exact hc.elim
    | some q =>
      rw [Nat.succ_add, Routine.countFrom, Routine.countFrom]
      simp only [Routine.AllStopsFrom] at hc
      cases op : r.code q with
      | halt b => cases b <;> simp [onAccept, op, hnext _ (Nat.le_add_left ..)]
      | choose l u =>
        simp only [onAccept, op] at hc ⊢
        exact (congrArg₂ (·+·) (ih _ _ hc.1) (ih _ _ hc.2)).trans (Nat.add_mul ..).symm
      | _ => simp only [onAccept, op] at hc ⊢; exact ih _ _ hc

private theorem return_stops {K Q : Type} [DecidableEq K] (r : Routine K Q)
    (n m : ℕ) (q : Option Q) (s : Stacks K) (hc : r.AllStopsFrom (fun _ _ => False) n q s)
    (c : ℕ → Stacks K → Prop) (hnext : ∀ t ≥ m, ∀ z, c t z) :
    (onAccept r).AllStopsFrom c (n+m) q s := by
  induction n generalizing q s with
  | zero => cases q <;> exact hc.elim
  | succ n ih =>
    cases q with
    | none => exact hc.elim
    | some q =>
      rw [Nat.succ_add, Routine.AllStopsFrom]
      simp only [Routine.AllStopsFrom] at hc
      cases op : r.code q with
      | halt b => cases b <;> simp [onAccept, op, hnext _ (Nat.le_add_left ..)]
      | choose l u => simp only [onAccept, op] at hc ⊢; exact ⟨ih _ _ hc.1, ih _ _ hc.2⟩
      | _ => simp only [onAccept, op] at hc ⊢; exact ih _ _ hc

variable {K : Type} [DecidableEq K]

/-- Sequential conjunction of two closed finite checkers on distinct banks, with the
accepting first checker handing off normally to the second. -/
def both (r : FiniteRoutine K) : FiniteRoutine (Bool × K) :=
  ((FiniteRoutine.ofRoutine (onAccept r.body)).onPorts (Prod.mk false)).followedBy
    (r.onPorts (Prod.mk true))

/-- On an owner of two virtual blocks the two observed path counts multiply, and all
branches finish within the sum of the clocks. Counts are uniform over caller continuations. -/
theorem both_spec (r : FiniteRoutine K) (s : Stacks (Bool × K)) (n m a b : ℕ)
    (hfirst : (∀ c, r.body.count c n (s ∘ Prod.mk false) = a) ∧
      (∀ c, r.body.AllStops c n (s ∘ Prod.mk false)))
    (hsecond : ∀ t ≥ m, (∀ c, r.body.count c t (s ∘ Prod.mk true) = b) ∧
      (∀ c, r.body.AllStops c t (s ∘ Prod.mk true))) :
    (∀ c, (both r).body.count c (n+m) s = a*b) ∧ (∀ c, (both r).body.AllStops c (n+m) s) := by
  have inj (flag : Bool) : Function.Injective (Prod.mk flag : K → Bool × K) := fun _ _ h => (Prod.mk.inj h).2
  have rest (z : Stacks K) : installStacks (Prod.mk false) s z ∘ Prod.mk true = s ∘ Prod.mk true := by
    funext k
    exact installStacks_outside _ _ (by simp)
  constructor
  · intro c
    change (((FiniteRoutine.ofRoutine (onAccept r.body)).onPorts (Prod.mk false)).body.followedBy
      (r.onPorts (Prod.mk true)).body).count c (n+m) s = _
    rw [Routine.count_followedBy, FiniteRoutine.count_onPorts _ _ (inj false)]
    exact (return_count r.body n m b _ _ (hfirst.2 _) _ (fun t ht z => by
      rw [FiniteRoutine.count_onPorts _ _ (inj true), rest]
      exact (hsecond t ht).1 _)).trans (congrArg (· * b) (hfirst.1 _))
  · intro c
    change (((FiniteRoutine.ofRoutine (onAccept r.body)).onPorts (Prod.mk false)).body.followedBy
      (r.onPorts (Prod.mk true)).body).AllStops c (n+m) s
    rw [Routine.allStops_followedBy, FiniteRoutine.allStops_onPorts _ _ (inj false)]
    apply return_stops r.body n m _ _ (hfirst.2 _)
    intro t ht z
    rw [FiniteRoutine.allStops_onPorts _ _ (inj true), rest]
    exact (hsecond t ht).2 _

attribute [local instance] TeamTapeSorting.portDecidableEq

/-- In particular the paired read/write checker validates both sorted blocks, including
the extra block at a non-power-of-two team size, in twice the single-block time. -/
theorem pairedSites {d e w : ℕ} (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w)
    (fields : TeamTapeSorting.Fields d e w) (v₀ v₁ : BurstRAM.Word d)
    (x : ℕ → Option (RAMSerialization.WordRecord w)) (t : ℕ) (ht : siteBudget d e w ≤ t) :
    let s : Stacks (Bool × TeamTapeSorting.Port) := fun p => siteInput hw fields (if p.1 then v₁ else v₀) x p.2
    let ok (v : BurstRAM.Word d) := FormatAt hw hc fields v ∧
      BurstRAM.MemoryAt (memory hw hc fields) v (RAMSort.block (2+e) v.val (wire x))
    (∀ c, (both TeamTapeSorting.program).body.count c (t+t) s =
        @ite ℕ (ok v₀ ∧ ok v₁) (Classical.propDecidable _) 1 0) ∧
      (∀ c, (both TeamTapeSorting.program).body.AllStops c (t+t) s) := by
  classical
  intro s ok
  have h₀ := program_spec hw hc fields v₀ x t ht
  have h₁ (u) (hu : t ≤ u) := program_spec hw hc fields v₁ x u (ht.trans hu)
  obtain ⟨h, stops⟩ := both_spec TeamTapeSorting.program s t t _ _ h₀ h₁
  refine ⟨fun c => (h c).trans ?_, stops⟩
  change (@ite ℕ (ok v₀) (Classical.propDecidable _) 1 0) *
    (@ite ℕ (ok v₁) (Classical.propDecidable _) 1 0) = _
  by_cases h₀ : ok v₀ <;> by_cases h₁ : ok v₁ <;> simp [h₀, h₁]

end TeamTapeSorting.Lanes

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNative

/-!
# The physical program in the signed contraction

Fix one validator before choosing the processor length. Its prefix occupies
actual literal slots. The remaining slots may encode site descriptions,
residue advice, pin indices, links, or unused zero fields. The same eventual
length threshold covers every choice of these bits and every processor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP.RAMTape VPVNP.UniversalMachine Filter
open scoped BigOperators Classical

variable {Port State : Type} [DecidableEq Port] [Fintype Port] [Fintype State]

/-- Every site in the physical contraction uses the same literal code.
The processor threshold is chosen before the number of sites, link layout,
program data and live pin. The decoded runs include their own prefixes. -/
theorem eventually_native_contraction (input : Port) (u : ℕ) (hu : 1 ≤ u)
    (hclock : 2 * (u + 2) + 1 ≤ 100) (code : StackCode Port State)
    (negative : State → Bool) (start : State) :
    let program := TeamClocked.machine input u code negative start
    ∀ᶠ n : ℕ in atTop, ∀ (Pin Wire Proc : Type) [Fintype Wire] [Fintype Proc]
      (layout : Proc → Fin n → InputSlot Pin Wire)
      (tails : Proc → List (InputSlot Pin Wire)),
      (∀ s, List.ofFn (layout s) =
        (programPrefix program).map InputSlot.literal ++ tails s) →
      ∀ pins, signedContraction layout pins =
        ∑ links, ∏ s, TeamStack.paths code negative (n ^ u) start
          (StackCompiler.labeledInput input
            (programPrefix program ++ (tails s).map (InputSlot.read pins links))) := by
  intro program
  filter_upwards [TeamClocked.eventually_prefix_value input u hu hclock code negative start]
    with n compiled
  intro Pin Wire Proc _ _ layout tails hprefix pins
  refine Finset.sum_congr rfl fun links _ => Finset.prod_congr rfl fun s _ => ?_
  let word := fun j => (layout s j).read pins links
  have hraw : List.ofFn word = programPrefix program ++ (tails s).map (InputSlot.read pins links) := by
    change List.ofFn (InputSlot.read pins links ∘ layout s) = _
    rw [← List.map_ofFn, hprefix s, List.map_append, List.map_map]
    simp [InputSlot.read, Function.comp_def]
  have len := congrArg List.length hraw.symm
  rw [List.length_ofFn] at len
  have h := compiled ((tails s).map (InputSlot.read pins links)) len
  change signedCount word = _
  rw [← hraw] at h ⊢
  change signedCount (List.ofFn word).get = _ at h
  simpa only [signedCount, List.ofFn_get, List.length_ofFn, List.get_ofFn, Fin.cast_cast,
    Fin.cast_eq_self] using h

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamTapeInputEmitChunks

/-! # Reassembling time-zero records across processor input segments

The start address of a processor is the sum of preceding header lengths. Empty
headers contribute no records. Joining the separate read/write buffers in address order
therefore gives exactly the initialization prefix of the global chronological transcript.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit

open VPVNP BurstRAM RAMSerialization

/-- A split in the bit stream gives a split between whole read/write pairs. -/
theorem records_append (w a : ℕ) (first second : List Bool) :
    records w a (first ++ second) =
      records w a first ++ records w (a+first.length) second := by
  induction first generalizing a with
  | nil => simp [records]
  | cons b bs ih =>
    simp only [List.cons_append, records, List.length_cons, ih]
    rw [show a+1+bs.length = a+(bs.length+1) by omega]

/-- Successive physical record segments, concatenated in processor order. -/
def chunkRecords (w : ℕ) : ℕ → List (List Bool) → List (WordRecord w)
  | _, [] => []
  | a, chunk :: rest => records w a chunk ++ chunkRecords w (a+chunk.length) rest

/-- The local buffers use the same absolute addresses as the unsplit global input. -/
theorem chunkRecords_eq (w a : ℕ) (chunks : List (List Bool)) :
    chunkRecords w a chunks = records w a chunks.flatten := by
  induction chunks generalizing a with
  | nil => rfl
  | cons _ _ ih => simp only [chunkRecords, List.flatten_cons, records_append, ih]

private theorem probes_ofFn (w a n : ℕ) (f : Fin n → Bool) :
    probes w a (List.ofFn f) = List.ofFn (fun i : Fin n => probe w (a+i.val) (f i)) := by
  induction n generalizing a with
  | zero => simp [probes]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [probes, Fin.val_zero, Nat.add_zero, Fin.val_succ, ih]
    apply congrArg (_ :: ·)
    apply congrArg List.ofFn
    funext i
    rw [show a+1+i.val = a+(i.val+1) by omega]

/-- Absolute start of row `i`, after all physically preceding header bits. -/
def rowStart {n : ℕ} (chunks : Fin n → List Bool) (i : Fin n) : ℕ :=
  ((List.ofFn chunks).take i.val).flatten.length

/-- Reassemble the fixed finite site banks using each row's explicit public start address. -/
theorem chunkRecords_ofFn (w a n : ℕ) (chunks : Fin n → List Bool) :
    chunkRecords w a (List.ofFn chunks) =
      (List.ofFn fun i => records w (a+rowStart chunks i) (chunks i)).flatten := by
  induction n generalizing a with
  | zero => simp [chunkRecords]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, chunkRecords, List.flatten_cons, ih]
    simp [rowStart, List.ofFn_succ, Nat.add_assoc]

/-- Memory on time-zero input words, extended by zero past the prescribed header. -/
def headerWord (w : ℕ) (bs : List Bool) (i : ℕ) : Word w :=
  word w (bs[i]?.getD false).toNat

/-- The four-word probes reconstructed from the local header bits are precisely the
records of the paper's time-zero initialization accesses from zero memory. -/
theorem probes_initialization (w : ℕ) (bs : List Bool) :
    probes w 0 bs = TeamRecords.transcript (fun _ => 0)
      (TeamRecords.initialization bs.length (headerWord w bs)) := by
  have h := TeamRecords.transcript_initialization bs.length (headerWord w bs) []
  simp only [List.append_nil, TeamRecords.transcript] at h
  have enumerated := probes_ofFn w 0 bs.length (fun i => bs[i.val])
  rw [List.ofFn_getElem] at enumerated
  rw [h, enumerated]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < bs.length := by simpa using hi
    simp [probe, headerWord, List.getElem?_eq_getElem hi']

/-- Joining independently emitted buffers gives the exact read/write expansion of the
global time-zero initialization. All later instructions may start from this same memory. -/
theorem chunkRecords_decode {w : ℕ} (chunks : List (List Bool))
    (fit : 2*chunks.flatten.length ≤ 2^w) :
    (chunkRecords w 0 chunks).map WordRecord.record =
      (TeamRecords.transcript (fun _ => 0) (TeamRecords.initialization chunks.flatten.length
        (headerWord w chunks.flatten))).flatMap TeamRecords.pair := by
  rw [chunkRecords_eq, records_decode _ (by simpa using fit), probes_initialization]

/-- Reading all processor rows in order yields the exact paired initialization records
from the single flattened input header. -/
theorem rows_decode {w n : ℕ} (chunks : Fin n → List Bool)
    (fit : 2*(List.ofFn chunks).flatten.length ≤ 2^w) :
    ((List.ofFn fun i => records w (rowStart chunks i) (chunks i)).flatten).map WordRecord.record =
      (TeamRecords.transcript (fun _ => 0) (TeamRecords.initialization (List.ofFn chunks).flatten.length
        (headerWord w (List.ofFn chunks).flatten))).flatMap TeamRecords.pair := by
  have eq := chunkRecords_ofFn w 0 n chunks
  simp only [Nat.zero_add] at eq
  rw [← eq]
  exact chunkRecords_decode _ fit

end TeamTapeInputEmit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueEntryCircuitIndex

/-! # Preprocessing the variable Laurent monomial indices in §10.2

Encode each signed coordinate by adding `H`. For shifted words `E,M,K` for
`e,μ,k`, the signed Fourier index difference `sourceIndex q (k-μ) - e` is
the difference of two unsigned words `A = qK + q-1 + H` and `B = qM + E`.
The box test uses `B ≤ A ≤ B + width`, so its verdict is correct even when
the requested difference would underflow unsigned subtraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueIndex

open VPVNP.VerifierNetwork ParseBatchSort ParseRecords ResidueBox ResidueFourier
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

/-- Three signed Laurent exponent vectors, stored with a common offset, MSB first. -/
abbrev Raw (σ : Type*) (w : ℕ) := Fin 3 × Option σ × Fin w

/-- A validity flag and one little-endian exponent word per grid coordinate. -/
abbrev Out (σ : Type*) (w : ℕ) := Unit ⊕ Option σ × Fin w

/-- Range condition on a signed index before adding the encoding offset. -/
def Fits {σ : Type*} (H : ℕ) (e : Exponent σ) : Prop :=
  ∀ i, -(H : ℤ) ≤ e i ∧ e i ≤ H

/-- Every paper box index can be encoded by offsetting all coordinates by `H`. -/
theorem fits_of_inBox {σ : Type*} {e : Exponent σ} {H : ℕ} (h : InBox H e) : Fits H e
  | none => h.1
  | some i => ⟨(by omega : -(H : ℤ) ≤ 0).trans (h.2 i).1,(h.2 i).2⟩

/-- Canonical binary query input for the row, multiplier and column exponent. -/
def encode {σ : Type*} (w H : ℕ) (e μ k : Exponent σ) : Raw σ w → Bool := fun (s,i,b) =>
  let a := if s = 0 then e i else if s = 1 then μ i else k i
  (a+H).toNat.testBit (w-1-b.val)

variable {σ : Type*} [Fintype σ] {w : ℕ}

private abbrev Words (σ : Type*) (w : ℕ) := (Fin 3 × Option σ) × Fin w

private noncomputable def scaled (q w : ℕ) : Frame (Raw σ w) (Words σ w) :=
  (scale (Fin 3 × Option σ) w w q).subst (Frame.initial fun ((s,i),b) => (s,i,b))

private def arithmetic (q H width : ℕ) (i : Option σ) (s : Fin 3) :
    Fin w → Expr (Raw σ w ⊕ Words σ w) :=
  let qa : Fin w → Expr _ := fun b => .input (.inr ((2,i),b))
  let qm : Fin w → Expr _ := fun b => .input (.inr ((1,i),b))
  let e : Fin w → Expr _ := fun b => .input (.inl (0,i,b))
  let bword := addWord qm e
  if s = 0 then addWord qa (constWord w (q-1+H))
    else if s = 1 then bword else addWord bword (constWord w width)

private noncomputable def limits (q H width w : ℕ) : Frame (Raw σ w) (Words σ w) :=
  (scaled q w).withInput.step fun ((s,i),b) => arithmetic q H width i s b

private abbrev Local (σ : Type*) (w : ℕ) := Option σ ⊕ Option σ × Fin w

private def pin (s : Fin 3) (i : Option σ) (b : Fin w) : Words σ w := ((s,i),b)

private def localBits : Local σ w → Expr (Words σ w)
  | .inl i => .not (.and (leExpr (pin 1 i) (pin 0 i)) (leExpr (pin 0 i) (pin 2 i)))
  | .inr (i,b) => subWord (fun l => .input (pin 0 i l)) (fun l => .input (pin 1 i l)) b.rev

private noncomputable def gather : Out σ w → Expr (Local σ w)
  | .inl _ => VPVNP.JointScalar.allZero (Sum.inl ∘ (Fintype.equivFin (Option σ)).symm)
  | .inr j => .input (.inr j)

/-- Joint Boolean circuit producing the shifted-box flag and all bits of the nonnegative
difference required to raise the inverse grid point to the correct Laurent power. -/
noncomputable def frame (σ : Type*) [Fintype σ] (q H width w : ℕ) : Frame (Raw σ w) (Out σ w) :=
  ((limits q H width w).step localBits).step gather

private def offset (H : ℕ) (a : ℤ) : ℕ := (a+H).toNat

private theorem offset_spec (H : ℕ) (a : ℤ) (h : -(H:ℤ) ≤ a ∧ a ≤ H) :
    (offset H a : ℤ) = a+H ∧ offset H a ≤ 2*H := by
  unfold offset
  omega

private def left (q H : ℕ) (k : ℤ) := q * offset H k + (q-1+H)
private def right (q H : ℕ) (μ e : ℤ) := q * offset H μ + offset H e

omit [Fintype σ] in
private theorem difference (q H : ℕ) (hq : 0 < q) (e μ k : Exponent σ) (i : Option σ)
    (he : Fits H e) (hm : Fits H μ) (hk : Fits H k) :
    (left q H (k i) : ℤ) - right q H (μ i) (e i) = sourceIndex q (k-μ) i - e i := by
  simp only [left,right,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ q),
    Nat.cast_one, (offset_spec _ _ (he i)).1, (offset_spec _ _ (hm i)).1,
    (offset_spec _ _ (hk i)).1, sourceIndex, Pi.sub_apply]
  ring

private theorem limits_value (q H width w : ℕ) (hq : 0 < q)
    (hw : 2*H*q+3*H+q+width+1 < 2^w) (e μ k : Exponent σ)
    (he : Fits H e) (hm : Fits H μ) (hk : Fits H k) (i : Option σ) (s : Fin 3) :
    value ((limits q H width w).eval (encode w H e μ k) ∘ pin s i) =
      if s = 0 then left q H (k i) else if s = 1 then right q H (μ i) (e i)
      else right q H (μ i) (e i) + width := by
  let x := encode w H e μ k
  let z := (scaled q w).withInput.eval x
  let sq (s : Fin 3) : Fin w → Expr (Raw σ w ⊕ Words σ w) := fun j => .input (.inr ((s,i),j))
  let er : Fin w → Expr (Raw σ w ⊕ Words σ w) := fun j => .input (.inl (0,i,j))
  have ek := (offset_spec H _ (hk i)).2
  have em := (offset_spec H _ (hm i)).2
  have ee := (offset_spec H _ (he i)).2
  have kq : q * offset H (k i) ≤ 2*H*q := by simpa [mul_comm q] using Nat.mul_le_mul_left q ek
  have mq : q * offset H (μ i) ≤ 2*H*q := by simpa [mul_comm q] using Nat.mul_le_mul_left q em
  have bitval (s : Fin 3) (a : ℤ)
      (hs : (fun j : Fin w => x (s,i,j)) = fun j => (offset H a).testBit (w-1-j.val))
      (ha : offset H a ≤ 2*H) : value (fun j : Fin w => x (s,i,j)) = offset H a := by
    rw [hs,bigValue_testBit,Nat.mod_eq_of_lt (by omega)]
  have xv0 : value (fun j : Fin w => x (0,i,j)) = offset H (e i) := bitval 0 _ (by rfl) ee
  have xv1 : value (fun j : Fin w => x (1,i,j)) = offset H (μ i) := bitval 1 _ (by rfl) em
  have xv2 : value (fun j : Fin w => x (2,i,j)) = offset H (k i) := bitval 2 _ (by rfl) ek
  have sv (s : Fin 3) (v : ℕ) (hs : value (fun j : Fin w => x (s,i,j)) = v)
      (hv : q*v < 2^w) : wordValue z (sq s) = q*v := by
    simp only [ParseBatchSort.wordValue,z,sq,StatementCircuit.Expr.eval,Frame.withInput_eval_inr,scaled,Frame.subst_eval]
    let xx := (Frame.initial (fun ((t,k),b) => (t,k,b) : Words σ w → Raw σ w)).eval x
    have hx : value (fun j => xx ((s,i),j)) = v := by simpa [xx] using hs
    rw [scale_value w q xx (s,i) (by omega) (hx ▸ hv),hx]
  have sk := sv 2 _ xv2 (by omega)
  have sm := sv 1 _ xv1 (by omega)
  have se : wordValue z er = offset H (e i) := by
    simpa [ParseBatchSort.wordValue,z,er,StatementCircuit.Expr.eval] using xv0
  have sb : wordValue z (addWord (sq 1) er) = right q H (μ i) (e i) := by
    rw [addWord_value z _ _ (by rw [sm,se]; omega),sm,se,right]
  have hl := constWord_value z w (q-1+H) (by omega)
  have hd := constWord_value z w width (by omega)
  simp only [limits,Function.comp_def,pin,Frame.step_eval,arithmetic]
  split_ifs with h0 h1
  · change wordValue z (addWord (sq 2) _) = left q H (k i)
    rw [addWord_value z _ _ (by rw [sk,hl]; omega),sk,hl,left]
  · exact sb
  · change wordValue z (addWord (addWord (sq 1) er) _) = _
    rw [addWord_value z _ _ (by rw [sb,hd,right]; omega),sb,hd]

/-- Exact membership test for the shifted Laurent box, including failure below the
lower face. -/
theorem frame_valid (q H width w : ℕ) (hq : 0 < q)
    (hw : 2*H*q+3*H+q+width+1 < 2^w) (e μ k : Exponent σ)
    (he : Fits H e) (hm : Fits H μ) (hk : Fits H k) :
    (frame σ q H width w).eval (encode w H e μ k) (.inl ()) = true ↔
      inShiftedBox e (sourceIndex q (k-μ)) width := by
  let z := (limits q H width w).eval (encode w H e μ k)
  have val := limits_value q H width w hq hw e μ k he hm hk
  have localOK (i : Option σ) : (localBits (Sum.inl i : Local σ w)).eval z = false ↔
      e i ≤ sourceIndex q (k-μ) i ∧ sourceIndex q (k-μ) i ≤ e i + width := by
    have h := difference q H hq e μ k i he hm hk
    simp only [localBits,StatementCircuit.Expr.eval,Bool.not_eq_false',Bool.and_eq_true,
      leExpr_eval, decide_eq_true_eq, z, val]
    norm_num
    omega
  simp only [frame, Frame.step_eval, gather, VPVNP.JointScalar.allZero_eval, decide_eq_true_eq,
    Function.comp_apply]
  constructor
  · intro h i
    exact (localOK i).mp (by simpa using h (Fintype.equivFin _ i))
  · intro h i
    exact (localOK _).mpr (h _)

/-- On a valid row, the preprocessor emits the requested inverse-monomial exponent
in little-endian order. -/
theorem frame_delta (q H width w : ℕ) (hq : 0 < q)
    (hw : 2*H*q+3*H+q+width+1 < 2^w) (e μ k : Exponent σ)
    (he : Fits H e) (hm : Fits H μ) (hk : Fits H k)
    (hv : inShiftedBox e (sourceIndex q (k-μ)) width) (i : Option σ) (b : Fin w) :
    (frame σ q H width w).eval (encode w H e μ k) (.inr (i,b)) =
      ((sourceIndex q (k-μ) i - e i).toNat).testBit b.val := by
  let z := (limits q H width w).eval (encode w H e μ k)
  let aw : Fin w → Expr (Words σ w) := fun j => .input (pin 0 i j)
  let bw : Fin w → Expr (Words σ w) := fun j => .input (pin 1 i j)
  let d := (sourceIndex q (k-μ) i - e i).toNat
  have ha : wordValue z aw = left q H (k i) := by
    simpa [ParseBatchSort.wordValue,z,aw,Function.comp_def,StatementCircuit.Expr.eval] using
      limits_value q H width w hq hw e μ k he hm hk i 0
  have hb : wordValue z bw = right q H (μ i) (e i) := by
    simpa [ParseBatchSort.wordValue,z,bw,Function.comp_def,StatementCircuit.Expr.eval] using
      limits_value q H width w hq hw e μ k he hm hk i 1
  have h := difference q H hq e μ k i he hm hk
  have hi := hv i
  have heq : wordValue z (subWord aw bw) = d := by
    rw [subWord_value z _ _ (by rw [ha,hb]; omega),ha,hb]
    dsimp [d]; omega
  have hd : d < 2^w := heq ▸ value_lt _
  have hx := value_injective w (heq.trans ((bigValue_testBit w d).trans (Nat.mod_eq_of_lt hd)).symm)
  simp only [frame,Frame.step_eval,gather,StatementCircuit.Expr.eval,localBits]
  change (subWord aw bw b.rev).eval z = d.testBit b.val
  simpa [Fin.val_rev,show w-1-(w-(b+1:ℕ)) = b.val by have := b.isLt; omega] using congrFun hx b.rev

/-- A sufficient word width, logarithmic even when the extraction power and chart
degree are singly exponential. -/
def workWidth (q H width : ℕ) : ℕ := Nat.clog 2 (2*H*q+3*H+q+width+2)

/-- The chosen word width avoids overflow in both endpoints of every comparison. -/
theorem workWidth_fit (q H width : ℕ) : 2*H*q+3*H+q+width+1 < 2^workWidth q H width :=
  Nat.lt_of_succ_le (Nat.le_pow_clog Nat.one_lt_two _)

/-- Polynomial bit lengths of the radius, power and interval imply polynomial working width. -/
theorem polynomiallyBounded_workWidth {q H width : ℕ → ℕ}
    (hq : VPVNP.PolynomiallyBounded fun n => Nat.clog 2 (q n))
    (hH : VPVNP.PolynomiallyBounded fun n => Nat.clog 2 (H n))
    (hw : VPVNP.PolynomiallyBounded fun n => Nat.clog 2 (width n)) :
    VPVNP.PolynomiallyBounded fun n => workWidth (q n) (H n) (width n) :=
  let c (n : ℕ) := (VPVNP.PolynomiallyBounded.const n).clog
  VPVNP.PolynomiallyBounded.clog_add (VPVNP.PolynomiallyBounded.clog_add
    (VPVNP.PolynomiallyBounded.clog_add (VPVNP.PolynomiallyBounded.clog_add
      (VPVNP.PolynomiallyBounded.clog_mul (VPVNP.PolynomiallyBounded.clog_mul (c 2) hH) hq)
      (VPVNP.PolynomiallyBounded.clog_mul (c 3) hH)) hq) hw) (c 2)

omit [Fintype σ] in
private theorem arithmetic_size (q H width : ℕ) (i : Option σ) (s : Fin 3) (b : Fin w) :
    (arithmetic q H width i s b).size ≤ 512*(w+1)^2 := by
  unfold arithmetic
  split_ifs
  · exact (sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) b).trans (by nlinarith)
  · exact (sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) b).trans (by nlinarith)
  · have sub (j : Fin w) : (addWord (fun b => (.input (.inr ((1,i),b)) : Expr (Raw σ w ⊕ Words σ w)))
        (fun b => .input (.inl (0,i,b))) j).size ≤ 16*w+22 :=
      sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) j
    exact (sumWord_size_le false _ _ (16*w+22) sub (fun _ => (by
      change 1 ≤ 16*w+22; omega)) b).trans (by nlinarith)

omit [Fintype σ] in
private theorem local_size (j : Local σ w) : (localBits j).size ≤ 64*(w+1) := by
  rcases j with i | ⟨i,b⟩
  · simp only [localBits,StatementCircuit.Expr.size,leExpr_size]
    omega
  · exact (subWord_size_le _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) b.rev).trans (by omega)

private theorem gather_size (j : Out σ w) : (gather j).size ≤ 2*Fintype.card (Option σ)+2 := by
  rcases j with j | j
  · exact VPVNP.JointScalar.allZero_size _
  · change 1 ≤ 2*Fintype.card (Option σ)+2; omega

/-- Explicit bound for the shared binary preprocessor, with `h` including the parameter
coordinate and `w` the working width. -/
def budget (h w : ℕ) : ℕ :=
  (w+1)*(3*h*w*(64*(w+1))) + 3*h*w*(512*(w+1)^2) +
    (h+h*w)*(64*(w+1)) + (1+h*w)*(2*h+2)

/-- The entire shared multi-output frame has polynomial size. -/
theorem frame_size (σ : Type*) [Fintype σ] (q H width w : ℕ) :
    (frame σ q H width w).size ≤ budget (Fintype.card (Option σ)) w := by
  let h := Fintype.card (Option σ)
  have hs : (scaled (σ := σ) q w).size ≤ (w+1)*(3*h*w*(64*(w+1))) := by
    simpa only [scaled,Frame.subst_size,Frame.initial_size,zero_add,Fintype.card_prod,Fintype.card_fin,h]
      using scale_size (I := Fin 3 × Option σ) (w := w) w q
  have hl := (scaled (σ := σ) q w).withInput.step_size_le
    (fun ((s,i),b) => arithmetic q H width i s b) (512*(w+1)^2)
    (fun ((s,i),b) => arithmetic_size q H width i s b)
  change (limits (σ := σ) q H width w).size ≤ _ at hl
  simp only [Frame.withInput_size,Fintype.card_prod,Fintype.card_fin] at hl
  have hb := (limits (σ := σ) q H width w).step_size_le localBits (64*(w+1)) local_size
  have hf := ((limits (σ := σ) q H width w).step localBits).step_size_le gather (2*h+2) gather_size
  change (frame σ q H width w).size ≤ _ at hf
  simp only [Local,Out,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit] at hb hf
  exact hf.trans (Nat.add_le_add_right (hb.trans (Nat.add_le_add_right
    (hl.trans (Nat.add_le_add_right hs _)) _)) _)

/-- A polynomially bounded coordinate count and word width give polynomial gate cost. -/
theorem polynomiallyBounded_budget {h w : ℕ → ℕ}
    (hh : VPVNP.PolynomiallyBounded h) (hw : VPVNP.PolynomiallyBounded w) :
    VPVNP.PolynomiallyBounded fun n => budget (h n) (w n) :=
  let c := VPVNP.PolynomiallyBounded.const
  let sw := hw.add (c 1)
  let n := ((c 3).mul hh).mul hw
  let bit := (c 64).mul sw
  (((sw.mul (n.mul bit)).add (n.mul ((c 512).mul (sw.pow 2)))).add
    ((hh.add (hh.mul hw)).mul bit)).add (((c 1).add (hh.mul hw)).mul (((c 2).mul hh).add (c 2)))

end ResidueIndex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteOutputStack

/-! # Field weights of elementary stack executions

A finite stack program may select its accepting weight from the final control
label. Counts of individual field values are recovered over the integers,
before reduction to the coefficient field. This transports the clock and
named-register proofs also in characteristic two.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldStack

open VPVNP.RAMTape VPVNP.UniversalMachine
open scoped BigOperators

variable {K Q F : Type*} [DecidableEq K] [Field F]

/-- Field-valued accepting leaves of the bounded stack computation. -/
def paths (c : StackCode K Q) (weight : Q → F) : ℕ → Q → Stacks K → F
  | 0, _, _ => 0
  | t+1, q, s => match c q with
    | .push k b r => paths c weight t r (Function.update s k (b :: s k))
    | .pop k f => paths c weight t (f (s k).head?) (Function.update s k (s k).tail)
    | .goto r => paths c weight t r s
    | .choose l r => paths c weight t l s + paths c weight t r s
    | .halt b => if b then weight q else 0

private def count (c : StackCode K Q) (test : Q → Bool) : ℕ → Q → Stacks K → ℕ
  | 0, _, _ => 0
  | t+1, q, s => match c q with
    | .push k b r => count c test t r (Function.update s k (b :: s k))
    | .pop k f => count c test t (f (s k).head?) (Function.update s k (s k).tail)
    | .goto r => count c test t r s
    | .choose l r => count c test t l s + count c test t r s
    | .halt b => (b && test q).toNat

private theorem sign_difference (c : StackCode K Q) (test : Q → Bool) (t : ℕ)
    (q : Q) (s : Stacks K) :
    TeamStack.paths c (fun _ => false) t q s - TeamStack.paths c test t q s =
      2 * (count c test t q s : ℤ) := by
  induction t generalizing q s with
  | zero => simp [TeamStack.paths, count]
  | succ t ih =>
    cases hc : c q with
    | push | pop | goto => simpa only [TeamStack.paths, count, hc] using ih _ _
    | choose l r =>
      simp only [TeamStack.paths, count, hc, Nat.cast_add]
      linarith only [ih l s, ih r s]
    | halt b => cases b <;> cases h : test q <;> simp [TeamStack.paths, count, hc, h, TeamTape.haltWeight]

private theorem paths_eq_count_sum [Fintype F] [DecidableEq F] (c : StackCode K Q) (w : Q → F)
    (t : ℕ) (q : Q) (s : Stacks K) :
    paths c w t q s = ∑ v : F, (count c (fun r => decide (w r = v)) t q s : F) * v := by
  induction t generalizing q s with
  | zero => simp [paths, count]
  | succ t ih =>
    cases hc : c q with
    | push | pop | goto => simpa only [paths, count, hc] using ih _ _
    | choose l r =>
      simp only [paths, count, hc, Nat.cast_add, add_mul, Finset.sum_add_distrib, ih]
    | halt b =>
      cases b <;> simp [paths, count, hc, Bool.toNat, ite_mul]

/-- Relabeling a stack bank and its finite control preserves the field value with
arbitrary accepting weights. -/
theorem paths_lift {L R : Type*} [DecidableEq L] {src : StackCode K Q} {target : StackCode L R}
    {w : Q → F} {w' : R → F} (ports : K → L) (hp : Function.Injective ports)
    (labels : Q → R) (base : Stacks L)
    (hc : ∀ q, target (labels q) = (src q).rename ports labels) (hv : ∀ q, w' (labels q) = w q)
    (t : ℕ) (q : Q) (s : Stacks K) :
    paths target w' t (labels q) (installStacks ports base s) = paths src w t q s := by
  induction t generalizing q s with
  | zero => rfl
  | succ t ih =>
    rw [paths, hc, paths]
    cases src q <;> simp only [StackOp.rename, Function.comp_apply, installStacks_at hp,
      installStacks_update hp, ih, hv]

variable {Port State : Type} [DecidableEq Port]

/-- Clock machinery returns zero at all its own states. The accepting source label
carries the original field weight. -/
def clockWeight (input : Port) (u : ℕ) (w : State → F) :
    (TeamClocked.startup input u).State ⊕ TeamGuard.Phase State → F
  | .inr (.execute q) => w q
  | _ => 0

/-- The named clock wrapper produces the genuine field-valued sum at the chosen
source fuel limit, even for malformed physical inputs. -/
theorem clock_value [Fintype F] (input : Port) (u : ℕ) (src : StackCode Port State)
    (w : State → F) (start : State) (raw : Word) :
    let T := 2 * raw.length^u + 2 + TeamClocked.prepSteps u raw.length
    let P := TeamClocked.code input u src start
    let q := Sum.inl (TeamClocked.startup input u).body.entry
    let s := StackCompiler.labeledInput (TeamClocked.Port.user input) raw
    paths P (clockWeight input u w) T q s =
      paths src w (raw.length^u) start (StackCompiler.labeledInput input raw) := by
  classical
  intro T P q s
  have test (neg : State → Bool) : TeamStack.paths P (TeamClocked.negative input u neg) T q s =
      TeamStack.paths src neg (raw.length^u) start (StackCompiler.labeledInput input raw) :=
    (TeamClocked.stack_run input u src neg start raw).2
  have hzero : TeamClocked.negative input u (fun _ : State => false) = fun _ => false := by
    funext z
    rcases z with _ | (_ | _ | _) <;> rfl
  rw [paths_eq_count_sum, paths_eq_count_sum]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v = 0
  · simp [hv]
  have hv' : 0 ≠ v := Ne.symm hv
  let neg := fun z => decide (w z = v)
  have hneg : TeamClocked.negative input u neg = fun z => decide (clockWeight input u w z = v) := by
    funext z
    rcases z with _ | (_ | _ | _) <;> simp [TeamClocked.negative, TeamGuard.negative, clockWeight, neg, hv']
    exact decide_eq_decide.mpr Iff.rfl
  have htotal := test (fun _ => false)
  rw [hzero] at htotal
  have htest := test neg
  rw [hneg] at htest
  have h₁ := sign_difference P (fun z => decide (clockWeight input u w z = v)) T q s
  have h₂ := sign_difference src neg (raw.length^u) start (StackCompiler.labeledInput input raw)
  have hcount : count P (fun z => decide (clockWeight input u w z = v)) T q s =
      count src neg (raw.length^u) start (StackCompiler.labeledInput input raw) := by omega
  rw [hcount]

end FieldStack

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamContractionHistory

/-! # Weight-preserving reindexing of the capped RAM paths by team histories

The register replays may use claimed old words, while the physical checks recover the true
memory trace. Below the charged scheduling bound, each chronological accepting path extends
uniquely to all blocks, sorting exchanges, and predecessor fields. The placement of records
can be selected from the path, as it is for physically interleaved processor rows. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP TeamRAM
open BurstRAM (Word)
open scoped BigOperators Classical

/-- Geometry and clock bounds of one team. The block capacity leaves enough idle ticks at
each handoff for the largest admissible burst. -/
structure Bounds (r I : ℕ) where
  /-- Tick block per processor. -/
  block : ℕ
  /-- Maximum burst length. -/
  burst : ℕ
  /-- Logical charged clock for the native path. -/
  ticks : ℕ
  /-- Maximum binary choices in any individual private instruction. -/
  privateClock : ℕ
  /-- There is at least one real processor. -/
  positive : 0 < r
  /-- All allowed ticks can be placed despite the worst-case idle suffixes. -/
  capacity : ticks ≤ r*(block-burst)
  /-- The literal, exterior and pin fields fit in the time-zero sorting array. -/
  headerSize : I ≤ r*(3*block)

variable {r I w : ℕ} {S : Type*}

/-- Height of one local power-of-two sorting block. -/
abbrev Bounds.height (b : Bounds r I) := Nat.clog 2 (4*b.block)

/-- The path can determine the physical interleaving, for example by the computed start
position and occupied length of each real processor's local record row. -/
abbrev Placement (b : Bounds r I) (w : ℕ) :=
  List (Event w) → Equiv.Perm (Fin (2^(b.height+Nat.clog 2 r)))

private theorem fits (M : MachineInput w S) (b : Bounds r M.inputSize) (es : List (Event w))
    (h : Within b.ticks b.burst b.privateClock es) :
    (TeamTranscript.accesses Event.action M.inputSize M.header es).length ≤ 2^(b.height+Nat.clog 2 r) := by
  have ht := (h.cost.trans b.capacity).trans (Nat.mul_le_mul_left r (Nat.sub_le ..))
  have hp := (TeamTranscript.probes_spec Event.action 1 es).1
  rw [TeamTranscript.accesses,List.length_append,TeamRecords.initialization,List.length_map,List.length_range]
  calc
    _ ≤ r*(3*b.block) + r*b.block := Nat.add_le_add b.headerSize (hp.trans ht)
    _ = 4*b.block*r := by ring
    _ ≤ 2^b.height * 2^Nat.clog 2 r := Nat.mul_le_mul
      (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)
    _ = _ := (Nat.pow_add ..).symm

/-- Successful team histories are defined by the local instruction, block, sorting and
memory predicates. Native execution is reconstructed by the proof. -/
abbrev CheckedHistory (M : MachineInput w S) (b : Bounds r M.inputSize) (place : Placement b w) :=
  {t : TeamTranscript.History (Event w) (Word w) r b.height //
    let es := t.chunks.flatten
    t.Valid b.positive b.block Event.action M.inputSize M.header (place es) es ∧
    Local M.program M.start es ∧ Claims 1 es (t.records.drop M.inputSize) ∧
    Within b.ticks b.burst b.privateClock es }

private theorem unique_history (M : MachineInput w S) (b : Bounds r M.inputSize)
    (place : Placement b w) (p : NativePath M b.ticks b.burst b.privateClock) :
    ∃! t : TeamTranscript.History (Event w) (Word w) r b.height,
      t.Valid b.positive b.block Event.action M.inputSize M.header (place p.val) p.val :=
  TeamTranscript.existsUnique_history b.positive b.height b.block b.burst Event.action M.inputSize M.header
    (place p.val) p.val p.property.2.length (p.property.2.cost.trans b.capacity) (fits M b _ p.property.2)

private noncomputable def extend (M : MachineInput w S) (b : Bounds r M.inputSize) (place : Placement b w)
    (p : NativePath M b.ticks b.burst b.privateClock) : CheckedHistory M b place := by
  let h := unique_history M b place p
  let t := h.exists.choose
  have hv := h.exists.choose_spec
  have hpath := hv.2.1
  refine ⟨t,?_⟩
  change t.Valid _ _ _ _ _ (place t.chunks.flatten) t.chunks.flatten ∧ _
  rw [hpath]
  obtain ⟨hl,hc,_⟩ := execute_spec p.property.1
  exact ⟨hv,hl,(claims_of_history_iff hv (fits M b p.val p.property.2)).mpr hc,p.property.2⟩

private def recover (M : MachineInput w S) (b : Bounds r M.inputSize) (place : Placement b w)
    (t : CheckedHistory M b place) : NativePath M b.ticks b.burst b.privateClock :=
  ⟨t.val.chunks.flatten, by
    obtain ⟨hv,hl,hc,hw⟩ := t.property
    exact ⟨execute_iff.mpr ⟨hl,(claims_of_history_iff hv (fits M b _ hw)).mp hc,rfl⟩,hw⟩⟩

/-- The two maps reconstruct exactly the original choice-labeled accepting trace and its
unique validating history. Identical control destinations reached by different choices are
still separate paths. -/
noncomputable def pathEquivHistory (M : MachineInput w S) (b : Bounds r M.inputSize) (place : Placement b w) :
    NativePath M b.ticks b.burst b.privateClock ≃ CheckedHistory M b place where
  toFun := extend M b place
  invFun := recover M b place
  left_inv p := Subtype.ext (unique_history M b place p).exists.choose_spec.2.1
  right_inv t := by
    apply Subtype.ext
    let p := recover M b place t
    exact (unique_history M b place p).unique (unique_history M b place p).exists.choose_spec t.property.1

instance finiteCheckedHistory (M : MachineInput w S) (b : Bounds r M.inputSize) (place : Placement b w) :
    Finite (CheckedHistory M b place) := Finite.of_equiv _ (pathEquivHistory M b place)

/-- Weighted sum over all successful local typed histories. -/
noncomputable def historyValue (M : MachineInput w S) (b : Bounds r M.inputSize) (place : Placement b w) : ℤ :=
  letI := Fintype.ofFinite (CheckedHistory M b place)
  ∑ t : CheckedHistory M b place, t.val.weight (Sign.value ∘ Event.sign)

/-- Summing local signs over the entire typed histories gives exactly the paper's
signed computation value up to its charged cutoff, with no path multiplicity factor. -/
theorem historyValue_eq_native (M : MachineInput w S) (b : Bounds r M.inputSize) (place : Placement b w) :
    historyValue M b place = nativeValue M b.ticks b.burst b.privateClock := by
  unfold historyValue nativeValue
  apply Finset.sum_equiv (pathEquivHistory M b place).symm (by simp)
  intro t _
  exact t.property.1.weight_eq (Sign.value ∘ Event.sign)

/-- The paper's actual exponents meet the numerical assumptions on the path bijection
and weighted finite sum, uniformly in positive team size. -/
theorem eventually_bounds {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3/2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ r I, 0 < r → I ≤ r*(3*TeamScales.block ξ n) →
      ∃ b : Bounds r I, b.block = TeamScales.block ξ n ∧ b.burst = TeamScales.width n (1/2) ∧
        b.ticks = TeamScales.ticks ξ r n ∧ b.privateClock = n^25 := by
  filter_upwards [TeamScales.eventually_ticks_fit hξ hξ'] with n hn
  intro r I hr hi
  exact ⟨⟨_,_,_,_,hr,(hn r hr).le,hi⟩,rfl,rfl,rfl,rfl⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCellLeaves

/-! # Reading the expanded factors in one private cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing

/-- The three events recorded by the bit checker after it reads the private
assignment and routes any selector subsequence. -/
inductive Leaf (Param Gadget : Type*)
  | check (accepted : Bool)
  | scalar (position : Gadget)
  | power (parameter : Param) (place : ℕ) (selected : Bool)
  deriving DecidableEq

variable {Param Gadget E : Type*}

/-- A scalar entry is counted independently of its value. Only a failed
Boolean gate, equality, histogram or pin test rejects the assignment. -/
def Leaf.accepted : Leaf Param Gadget → Bool
  | .check ok => ok
  | .scalar .. | .power .. => true

/-- A surviving unary factor supplies its parameter and the binary power
that it contributed. -/
def Leaf.powerEvent : Leaf Param Gadget → Option (Param × ℕ)
  | .power p j true => some (p, 2 ^ j)
  | _ => none

/-- A lookup of a fixed table records its exact position. -/
def Leaf.scalarEvent : Leaf Param Gadget → Option Gadget
  | .scalar g => some g
  | _ => none

/-- Mathematical tagged value of one expanded local observation. -/
noncomputable def Leaf.entry : Leaf Param Gadget → Entry Param Gadget
  | .check b => if b then 1 else 0
  | .scalar g => gadget g
  | .power p j b => unary p j b

/-- Accumulate the actual selected powers in a polynomial exponent. -/
noncomputable def powerCounts (ls : List (Leaf Param Gadget)) : Param →₀ ℕ :=
  ((ls.filterMap Leaf.powerEvent).map (fun z => Finsupp.single z.1 z.2)).sum

/-- Accumulate each occurrence of a gadget position, including repetitions. -/
noncomputable def scalarCounts (ls : List (Leaf Param Gadget)) : Gadget →₀ ℕ :=
  ((ls.filterMap Leaf.scalarEvent).map (fun g => Finsupp.single g 1)).sum

private theorem passed_mul (x y : Param →₀ ℕ) (a b : Gadget →₀ ℕ) :
    passed x a * passed y b = passed (x+y) (a+b) := rfl

/-- A private scan's Boolean flag and counter arrays recover the same
tagged product as multiplying every expanded local factor separately. -/
theorem list_entries (ls : List (Leaf Param Gadget)) :
    (ls.map Leaf.entry).prod =
      if ls.all Leaf.accepted then passed (powerCounts ls) (scalarCounts ls) else 0 := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    cases h : ls.all Leaf.accepted <;> cases l with
    | check b =>
      cases b <;> simp [ih, h, Leaf.entry, Leaf.accepted, powerCounts, scalarCounts,
        List.filterMap_cons, Leaf.powerEvent, Leaf.scalarEvent]
    | scalar g =>
      simp [ih, h, Leaf.entry, Leaf.accepted, gadget, passed_mul, powerCounts, scalarCounts,
        List.filterMap_cons, Leaf.powerEvent, Leaf.scalarEvent]
    | power p j b =>
      cases b <;> simp [ih, h, Leaf.entry, Leaf.accepted, unary, passed_mul, powerCounts,
        scalarCounts, List.filterMap_cons, Leaf.powerEvent, Leaf.scalarEvent]

/-- The local check on a passing assignment forces *both* tallies to their
unique values. Passing a zero gadget scalar cannot change these tallies. -/
theorem claimed_iff (ls : List (Leaf Param Gadget)) (μ : Param →₀ ℕ) (δ : Gadget →₀ ℕ) :
    (ls.map Leaf.entry).prod = passed μ δ ↔
      ls.all Leaf.accepted = true ∧ powerCounts ls = μ ∧ scalarCounts ls = δ := by
  rw [list_entries]
  cases h : ls.all Leaf.accepted <;> simp [passed]

variable {A D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} [CommSemiring E]

/-- The existing physical profile tables can be run directly on counter
records. At their origin and terminals the tests are Boolean, and inside
the term bank they multiply the records of the chosen one-copy table. -/
theorem interpret_profile (N : Fin A → Network D P bits)
    (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)
    (j : ℕ) (p : Fin A → ℕ) (first : P) (tags : ∀ a, (N a).Tables (Entry Param Gadget))
    (values : Gadget → E) (site : (Profile.network N place hball j p).Site) (y x) :
    interpret values (Profile.tables N place hball j p first tags site y x) =
      Profile.tables N place hball j p first (fun a v z e => interpret values (tags a v z e))
        site y x :=
  Profile.map_tables N place hball j p first tags (interpret values) site y x

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end
