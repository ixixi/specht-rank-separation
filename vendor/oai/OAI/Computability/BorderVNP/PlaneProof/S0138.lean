module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0128
public import OAI.Computability.BorderVNP.PlaneProof.S0119
public import OAI.Computability.BorderVNP.PlaneProof.S0129
public import OAI.Computability.BorderVNP.PlaneProof.S0126

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellBoxFactorCompact

/-! # Size and numeric fields of one stored factor fragment

The generator stores each one-copy factor fragment once. Truth, sign and gadget tables have
one word comparison per row; the emitted constants encode row decisions as literal bits.
The number of repeated copies and the numerical row index do not enlarge this syntax.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0128 (rowTest_member)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0110 (mass_wordIs)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0128 (wordIs_fields)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0119 (flag_fields)

/-- One-copy size of the stored comparison matrix, including its empty boundaries. -/
def Factor.staticMass : Factor → ℕ
  | .truth ws rs | .sign ws rs => (ws.length+1)*(rs.length+1)
  | .gadget ws rs => (ws.length+1)*(rs.length+1)
  | .unary .. => 1

/-- Every one-copy factor consumes at least one syntax node. -/
theorem Factor.one_le_staticMass (f : Factor) : 1 ≤ f.staticMass := by
  cases f <;> simp [staticMass] <;> nlinarith

@[simp] theorem Factor.staticMass_shift (f : Factor) (aux : ℕ) :
    (f.shift aux).staticMass = f.staticMass := by cases f <;> rfl

/-- Bound private metadata dimensions and the named wire, base and stride fields. -/
def Factor.FieldBound (f : Factor) (M : ℕ) : Prop :=
  f.TableBound M ∧ match f with
    | .truth ws _ | .sign ws _ | .gadget ws _ => ∀ w ∈ ws, w ≤ M
    | .unary w p => w ≤ M ∧ p.base ≤ M ∧ p.copyStride ≤ M ∧ p.laneStride ≤ M

private theorem row_mass {α : Type} (off : NatExpr) (ws : List ℕ) (p : α → Bool) (rs : List α)
    (ho : off.mass ≤ 7) : (rowTest (tableWires off ws) p rs).mass ≤ 30*((ws.length+1)*(rs.length+1)) := by
  let «as» := tableWires off ws
  let ts := rs.zipIdx.filterMap fun z => if p z.1 then some (wordIs «as» z.2) else none
  have hl : ts.length ≤ rs.length := (List.length_filterMap_le ..).trans_eq (List.length_zipIdx ..)
  have hsum := sum_map_le ts Term.mass (28*ws.length+1) (fun t ht => by
    obtain ⟨j,rfl⟩ := rowTest_member _ _ _ _ ht
    apply (mass_wordIs _ j 9 ?_).trans_eq
    · simp [«as»,tableWires]
    · intro a ha
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
      change 1+off.mass+1 ≤ 9
      omega)
  have hm := Nat.mul_le_mul_right (28*ws.length+1) hl
  change (Term.any ts).mass ≤ _
  rw [Term.mass_any]
  nlinarith

private theorem pass_mass (f : Factor) (off copy : NatExpr) (ho : off.mass ≤ 7) (hc : copy.mass ≤ 1) :
    (factorPass off copy f).mass ≤ 50*f.staticMass := by
  cases f with
  | truth w r => exact (row_mass off w id r ho).trans (by simp only [Factor.staticMass]; omega)
  | sign w r | gadget w r => exact (row_mass off w (fun _ => true) r ho).trans (by simp only [Factor.staticMass]; omega)
  | unary w p => simp [factorPass, Term.mass, Port.expr, NatExpr.mass, Factor.staticMass]; omega

private theorem sign_mass (f : Factor) (off : NatExpr) (ho : off.mass ≤ 7) :
    (factorSign off f).mass ≤ 50*f.staticMass := by
  have hf := f.one_le_staticMass
  cases f with
  | sign w r => exact (row_mass off w id r ho).trans (by simp only [Factor.staticMass]; omega)
  | _ => change 1 ≤ _; omega

/-- Syntax mass of a gadget selector with the shifted copy-offset expression. -/
theorem factorSelect_mass_le (off : NatExpr) (id : ℕ) (f : Factor) (ho : off.mass ≤ 7) :
    (factorSelect off id f).mass ≤ 50*f.staticMass := by
  have hf := f.one_le_staticMass
  cases f with
  | gadget w r => exact (row_mass off w (fun x => decide (x = id)) r ho).trans (by simp only [Factor.staticMass]; omega)
  | _ => change 1 ≤ _; omega

private theorem range_mass (limit : ℕ) (f : Factor) (off : NatExpr) (ho : off.mass ≤ 7) :
    (rangeTerm limit off f).mass ≤ 50*f.staticMass := by
  have hf := f.one_le_staticMass
  cases f with
  | gadget w r =>
    have ht := row_mass off w (fun x => decide (limit ≤ x)) r ho
    have hp := Factor.one_le_staticMass (.gadget w r)
    change 1 + (rowTest ..).mass ≤ _
    change 1 ≤ (w.length+1)*(r.length+1) at hp
    simp only [Factor.staticMass]
    omega
  | _ => change 1 ≤ _; omega

/-- Public syntax of a presence/sign update, independent of all numerical offsets. -/
theorem factorBody_mass_le (aux : ℕ) (f : Factor) (idx off copy : NatExpr)
    (hOff : off.mass ≤ 5) (hCopy : copy.mass ≤ 1) :
    (factorBody aux f idx off copy).mass ≤ 10000*f.staticMass := by
  let a := NatExpr.add (.lit aux) off
  have ha : a.mass ≤ 7 := by change 1+1+off.mass ≤ 7; omega
  let g := f.shift aux
  let pass := factorPass a copy g
  let sign := factorSign a g
  have hp : pass.mass ≤ 50*f.staticMass := by simpa [pass,g] using pass_mass g a copy ha hCopy
  have hs : sign.mass ≤ 50*f.staticMass := by simpa [sign,g] using sign_mass g a ha
  have hg := pass.guard_mass_le
  have ht := sign.emit_mass_le 0
  have hf := f.one_le_staticMass
  change 1 + pass.guard.mass + (1 + (sign.emit 0).mass + 1) ≤ _
  omega

/-- Public syntax of an out-of-range guard. -/
theorem rangeBody_mass_le (limit : ℕ) (f : Factor) (off : NatExpr) (hOff : off.mass ≤ 5) :
    (rangeTerm limit off f).guard.mass ≤ 10000*f.staticMass := by
  have h := range_mass limit f off (by omega)
  have hg := (rangeTerm limit off f).guard_mass_le
  have hf := f.one_le_staticMass
  omega

/-- The candidate loop stores a fixed template and two copies of the same gadget test. -/
theorem Gadget.stepBody_mass_le (cap aux id : ℕ) (f : Factor) (idx off copy : NatExpr)
    (hIdx : idx.mass ≤ 7) (hOff : off.mass ≤ 5) :
    (stepBody cap aux id f idx off copy).mass ≤ 10000*f.staticMass := by
  let a := NatExpr.add (.lit aux) off
  have ha : a.mass ≤ 7 := by change 1+1+off.mass ≤ 7; omega
  have hm := factorSelect_mass_le a id (f.shift aux) ha
  rw [Factor.staticMass_shift] at hm
  have h := Prefix.stepGen_mass_le 0 cap idx (factorSelect a id (f.shift aux))
  have hf := f.one_le_staticMass
  change (Prefix.stepGen 0 cap idx (factorSelect a id (f.shift aux))).mass ≤ _
  omega

private theorem row_fields {α : Type} (off : NatExpr) (ws : List ℕ) (p : α → Bool) (rs : List α)
    {B : ℕ} (ho : off.field ≤ B) (hw : ∀ w ∈ ws, w ≤ B) :
    (rowTest (tableWires off ws) p rs).Fields B := by
  apply Term.fields_any
  intro t ht
  obtain ⟨j,rfl⟩ := rowTest_member _ _ _ _ ht
  apply wordIs_fields
  intro a ha
  obtain ⟨w,h,rfl⟩ := List.mem_map.mp ha
  exact max_le ho (hw _ h)

/-- Field bounds for a gadget-ID selector depend only on the actual wire literals. -/
theorem factorSelect_fields (off : NatExpr) (id : ℕ) (f : Factor) {M B : ℕ}
    (hf : f.FieldBound M) (hM : M ≤ B) (ho : off.field ≤ B) : (factorSelect off id f).Fields B := by
  cases f with
  | gadget w r => exact row_fields off w (fun x => decide (x=id)) r ho (fun x hx => (hf.2 x hx).trans hM)
  | _ => trivial

private theorem shifted_fields (aux : ℕ) (f : Factor) {M B : ℕ} (hf : f.FieldBound M)
    (h : aux+M ≤ B) : (f.shift aux).FieldBound B := by
  have hM : M ≤ B := by omega
  constructor
  · rw [Factor.tableBound_shift]
    have ht := hf.1
    cases f <;> simp_all [Factor.TableBound] <;> omega
  · have hg := hf.2
    cases f <;> simp only [Factor.shift, Port.shift] at hg ⊢
    all_goals first | exact fun w hw => (hg w hw).trans hM | exact ⟨hg.1.trans hM,by omega,hg.2.2.1.trans hM,hg.2.2.2.trans hM⟩

private theorem pass_fields (off copy : NatExpr) (f : Factor) {B : ℕ} (hf : f.FieldBound B)
    (ho : off.field ≤ B) (hc : copy.field ≤ B) : (factorPass off copy f).Fields B := by
  cases f with
  | truth w r => exact row_fields off w id r ho hf.2
  | sign w r | gadget w r => exact row_fields off w (fun _ => true) r ho hf.2
  | unary w p =>
    have ⟨hw,hb,hcs,hls⟩ := hf.2
    simp [factorPass,Term.Fields,Port.expr,NatExpr.field,ho,hc,hw,hb,hcs,hls]

private theorem sign_fields (off : NatExpr) (f : Factor) {B : ℕ} (hf : f.FieldBound B)
    (ho : off.field ≤ B) : (factorSign off f).Fields B := by
  cases f with
  | sign w r => exact row_fields off w id r ho hf.2
  | _ => trivial

private theorem range_fields (limit : ℕ) (off : NatExpr) (f : Factor) {M B : ℕ} (hf : f.FieldBound M)
    (hM : M ≤ B) (ho : off.field ≤ B) : (rangeTerm limit off f).Fields B := by
  cases f with
  | gadget w r => exact row_fields off w (fun x => decide (limit ≤ x)) r ho (fun x hx => (hf.2 x hx).trans hM)
  | _ => trivial

private def capacity (M : ℕ) := 100*(M+2)^2

private theorem capacity_bounds (M : ℕ) : M ≤ capacity M ∧ (M+1)^2 + M ≤ capacity M ∧
    4*factorNodeBound M+19 ≤ capacity M ∧ capacity M+1 ≤ 10000*(M+2)^3 := by
  simp only [capacity, factorNodeBound]
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [Nat.zero_le M, Nat.zero_le (M^2), Nat.zero_le (M^3)]

/-- Numeric fields in the ordinary sign/presence template, including temporary stack addresses. -/
theorem factorBody_field_le (aux : ℕ) (f : Factor) (idx off copy : NatExpr) {M : ℕ} (hf : f.FieldBound M)
    (hAux : aux ≤ (M+1)^2) (hOff : off.field ≤ M) (hCopy : copy.field ≤ M) :
    (factorBody aux f idx off copy).field ≤ 10000*(M+2)^3 := by
  obtain ⟨hM,ha,hn,hB⟩ := capacity_bounds M
  let a := NatExpr.add (.lit aux) off
  let g := f.shift aux
  have hfield : a.field ≤ capacity M := max_le (show aux ≤ capacity M by omega) (hOff.trans hM)
  have hg := shifted_fields aux f hf (show aux + M ≤ capacity M by omega)
  have ht := (f.tableBound_shift aux M).mpr hf.1
  have hp := factorPass_nodes_le a copy g ht
  have hs := factorSign_nodes_le a g ht
  apply (le_trans · (show capacity M ≤ 10000*(M+2)^3 by omega))
  change max (factorPass a copy g).guard.field (factorSign a g).sign.field ≤ _
  exact max_le (Term.guard_field_le _ (pass_fields a copy g hg hfield (hCopy.trans hM)) (by omega))
    (max_le (Term.emit_field_le _ (sign_fields a g hg hfield) (by omega)) (Nat.zero_le _))

/-- Numeric fields in the range guard contain no gadget-value numeral. -/
theorem rangeBody_field_le (limit : ℕ) (f : Factor) (off : NatExpr) {M : ℕ}
    (hf : f.FieldBound M) (hOff : off.field ≤ M) :
    (rangeTerm limit off f).guard.field ≤ 10000*(M+2)^3 := by
  obtain ⟨hM,_,hn,hB⟩ := capacity_bounds M
  have h := rangeTerm_nodes_le limit off f hf.1
  exact (Term.guard_field_le _ (range_fields limit off f hf hM (hOff.trans hM)) (by omega)).trans (by omega)

private theorem step_fields (cap : ℕ) (i : NatExpr) (m : Term) {B : ℕ}
    (hc : cap ≤ B) (hi : i.field ≤ B) (hm : m.Fields B) (hn : 4*m.nodes+19 ≤ B) :
    (Prefix.stepGen 0 cap i m).field ≤ B+1 := by
  let k := NatExpr.index 0
  let j := i.weaken
  let t := m.weaken
  have hj : j.field ≤ B+1 := i.field_weaken_le.trans (by omega)
  have ht : t.Fields (B+1) := m.fields_weaken hm
  have htn : t.nodes = m.nodes := m.nodes_weaken
  have hf (x y : NatExpr) (hx : x.field ≤ B+1) (hy : y.field ≤ B+1) :
      (Prefix.flagTerm 0 cap x y).Fields (B+1) := flag_fields _ _ _ _ (Nat.zero_le _) (by omega) hx hy
  have hk : k.field ≤ B+1 := Nat.zero_le _
  have hnext : (.add j (.lit 1) : NatExpr).field ≤ B+1 := max_le hj (by change 1 ≤ B+1; omega)
  have hrow (prior : Term) (hp : prior.Fields (B+1)) (hpn : prior.nodes = 1) :
      (Prefix.rowTest 0 cap j k t prior).guard.field ≤ B+1 := by
    apply Term.guard_field_le
    · apply (Term.fields_equal ..).mpr
      exact ⟨hf _ _ hnext hk,⟨ht,hf _ _ hj hk⟩,ht,hp⟩
    · simp [Prefix.rowTest,Term.nodes,hpn,htn]; omega
  have h₁ := hrow (.lit false) trivial rfl
  have h₂ := hrow (Prefix.flagTerm 0 cap j (.sub k (.lit 1))) (hf _ _ hj (max_le hk (by change 1 ≤ B+1; omega))) rfl
  exact max_le (show cap+1 ≤ B+1 by omega) (max_le (Nat.zero_le _) (max_le h₁ h₂))

/-- Numeric fields in the gadget count-step template, including a fresh lexical scope. -/
theorem Gadget.stepBody_field_le (cap aux id : ℕ) (f : Factor) (idx off copy : NatExpr) {M : ℕ}
    (hf : f.FieldBound M) (hCap : cap ≤ M) (hAux : aux ≤ (M+1)^2)
    (hIdx : idx.field ≤ M) (hOff : off.field ≤ M) :
    (stepBody cap aux id f idx off copy).field ≤ 10000*(M+2)^3 := by
  obtain ⟨hM,ha,hn,hB⟩ := capacity_bounds M
  let a := NatExpr.add (.lit aux) off
  let g := f.shift aux
  have hfield : a.field ≤ capacity M := max_le (show aux ≤ capacity M by omega) (hOff.trans hM)
  have hg := shifted_fields aux f hf (show aux + M ≤ capacity M by omega)
  have ht := factorSelect_nodes_le a id g ((f.tableBound_shift aux M).mpr hf.1)
  exact (step_fields cap idx (factorSelect a id g) (hCap.trans hM) (hIdx.trans hM)
    (factorSelect_fields a id g hg le_rfl hfield) (by omega)).trans hB

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACallProof

/-!
# Complete native execution of the owned-cell directory

The fixed assembly loop realizes each accepted private path at each owned cell once.
Its directory and argument words are fetched from live shared memory. Conversely,
a returned loop determines one array of admitted private outcomes and leaves memory
unchanged. Burst interval overflow and private routine rejection are both enforced
by the physical call instruction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem fitRow {f : Frame} (space : f.base + 3*f.count ≤ 2^w) {i : ℕ} (hi : i < f.count) :
    f.address i + 2 < 2^w := by unfold Frame.address; omega

private theorem guard_iff {f : Frame} {i : ℕ} {s : Bank w} (ready : f.Ready i s) :
    s 6 < s 5 ↔ i < f.count := by
  change (s 6).val < (s 5).val ↔ _
  rw [ready.2.2.2.2.2.2, ready.2.2.2.2.2.1]

private theorem loop_run {f : Frame} {i : ℕ} {s : Bank w} {m : Memory w}
    (space : f.base + 3*f.count ≤ 2^w) (ready : f.Ready i s) {xs : List (Option Outcome)}
    (len : i + xs.length = f.count) (valid : f.Admitted m macros i xs) :
    ∃ t, Runs pub macros (.whileLt 6 5 body) s m (f.scanTrace m i xs) t m ∧
      f.Ready f.count t := by
  induction xs generalizing i s with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at len
    exact ⟨s,.whileDone (fun h => (guard_iff ready).1 h |>.ne len),len ▸ ready⟩
  | cons x xs ih =>
    simp only [List.length_cons] at len
    have more : i < f.count := by omega
    obtain ⟨rowValid,tailValid⟩ := valid
    obtain ⟨gs,u,r,hu,he⟩ := row_run (pub := pub) ready (fitRow space more) more rowValid
    obtain ⟨t,tail,ht⟩ := ih hu (by omega) tailValid
    refine ⟨t,?_,ht⟩
    rw [Frame.scanTrace, ← he, List.cons_append]
    exact .whileStep ((guard_iff ready).2 more) r tail

private theorem loop_decode {f : Frame} {i n : ℕ} {s : Bank w} {m : Memory w}
    (space : f.base + 3*f.count ≤ 2^w) (ready : f.Ready i s) (len : i+n=f.count)
    {es t mt} (run : Runs pub macros (.whileLt 6 5 body) s m es t mt) :
    ∃ xs : List (Option Outcome), xs.length = n ∧ f.Admitted m macros i xs ∧
      es = f.scanTrace m i xs ∧ f.Ready f.count t ∧ mt = m := by
  induction n generalizing i s es with
  | zero =>
    simp only [Nat.add_zero] at len
    obtain ⟨he,ht,hm⟩ := while_last run (fun h => (guard_iff ready).1 h |>.ne len)
    exact ⟨[],rfl,trivial,he,ht ▸ len ▸ ready,hm⟩
  | succ n ih =>
    have more : i < f.count := by omega
    obtain ⟨gs,u,mu,hs,rfl,r,tail⟩ := while_next run ((guard_iff ready).2 more)
    obtain ⟨x,hx,hu,hmu,he⟩ := row_decode ready (fitRow space more) more r
    subst mu
    obtain ⟨xs,hlen,hvalid,htail,ht,hm⟩ := ih hu (by omega) tail
    refine ⟨x::xs,by simp [hlen],⟨hx,hvalid⟩,?_,ht,hm⟩
    rw [Frame.scanTrace, ← he, ← htail, List.cons_append]

/-- The physical loop executes any admissible choice of cell macro paths, preserving
memory, and stops with its cursor at the true row count. -/
theorem directory_run {s : Bank w} {m : Memory w}
    (frameFit : (pub 0).val + 15 < 2^w)
    (space : (Frame.ofMemory pub m).base + 3*(Frame.ofMemory pub m).count ≤ 2^w)
    {xs : List (Option Outcome)} (len : xs.length = (Frame.ofMemory pub m).count)
    (valid : (Frame.ofMemory pub m).Admitted m macros 0 xs) :
    ∃ t, Runs pub macros callOwnedCells s m
        (setupTrace pub m ++ (Frame.ofMemory pub m).scanTrace m 0 xs) t m ∧
      (Frame.ofMemory pub m).Ready (Frame.ofMemory pub m).count t := by
  obtain ⟨u,start,hu⟩ := setup_run (s := s) (macros := macros) (m := m) frameFit
  obtain ⟨t,tail,ht⟩ := loop_run (pub := pub) space hu (by simpa only [Nat.zero_add] using len) valid
  exact ⟨t,start.seq tail,ht⟩

/-- Every successful native directory history decodes into one outcome per row.
A different team cannot call an unowned cell or supply guesses on its behalf. -/
theorem directory_decode {s : Bank w} {m : Memory w}
    (frameFit : (pub 0).val + 15 < 2^w)
    (space : (Frame.ofMemory pub m).base + 3*(Frame.ofMemory pub m).count ≤ 2^w)
    {es t mt} (run : Runs pub macros callOwnedCells s m es t mt) :
    ∃ xs : List (Option Outcome), xs.length = (Frame.ofMemory pub m).count ∧
      (Frame.ofMemory pub m).Admitted m macros 0 xs ∧
      es = setupTrace pub m ++ (Frame.ofMemory pub m).scanTrace m 0 xs ∧
      (Frame.ofMemory pub m).Ready (Frame.ofMemory pub m).count t ∧ mt = m := by
  obtain ⟨_,_,_,_,rfl,first,next⟩ := seq_split run
  obtain ⟨u,start,hu⟩ := setup_run (s := s) (macros := macros) (m := m) frameFit
  obtain ⟨rfl,rfl,rfl⟩ := start.unique_of_deterministic (by decide) first
  obtain ⟨xs,len,valid,rfl,ht,hm⟩ := loop_decode space hu (Nat.zero_add _) next
  exact ⟨xs,len,valid,rfl,ht,hm⟩

/-- Native accepting traces of the compiled table correspond one-to-one to the exact
private path outcomes at its owned cells. The input choice tape, fetched addresses,
old words, signs, and chronological order are all retained by the correspondence. -/
theorem execute_directory_iff {s : Bank w} {m : Memory w}
    (frameFit : (pub 0).val + 15 < 2^w)
    (space : (Frame.ofMemory pub m).base + 3*(Frame.ofMemory pub m).count ≤ 2^w)
    {bits es} :
    TeamRAM.execute (callOwnedCells.program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      es.map TeamRAM.Event.choices = bits ∧ ∃! xs : List (Option Outcome),
        xs.length = (Frame.ofMemory pub m).count ∧
        (Frame.ofMemory pub m).Admitted m macros 0 xs ∧
        es = setupTrace pub m ++ (Frame.ofMemory pub m).scanTrace m 0 xs := by
  rw [Code.execute_iff_runs (by decide : callOwnedCells.withoutAccept = true)]
  constructor
  · rintro ⟨⟨t,mt,run⟩,hb⟩
    obtain ⟨xs,len,valid,he,_,_⟩ := directory_decode frameFit space run
    refine ⟨hb,xs,⟨len,valid,he⟩,?_⟩
    rintro ys ⟨ly,vy,hy⟩
    exact Frame.scanTrace_inj _ _ _ vy valid (ly.trans len.symm)
      (List.append_cancel_left (hy.symm.trans he))
  · rintro ⟨hb,xs,⟨len,valid,rfl⟩,_⟩
    obtain ⟨t,run,_⟩ := directory_run (s := s) frameFit space len valid
    exact ⟨⟨t,m,run⟩,hb⟩

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellGadgetBudget

/-! # Native bytecode clocks for announced gadget subtotals

A separate local flag square checks each announced count against the full
occurrence scan. These bounds charge its allocation and disposal, every prefix
candidate, all digit checks, and the unary offsets of reads into the physical bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

private theorem all_nodes (ts : List Term) : (Term.all ts).nodes = (ts.map Term.nodes).sum + ts.length + 1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Term.all,Term.nodes] at ih ⊢; omega

private theorem all_bounded (ts : List Term) (e : List ℕ) (A : ℕ) (h : ∀ t ∈ ts, t.Bounded e A) :
    (Term.all ts).Bounded e A := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact ⟨h _ List.mem_cons_self, ih (fun t ht => h _ (.tail _ ht))⟩

/-- Each binary digit requires nine nodes in an equality and one conjunction. -/
theorem digitChecks_nodes (off : ℕ) (bits : List ℕ) (k : NatExpr) :
    (digitChecks off bits k).nodes = 10*bits.length+1 := by
  simp [digitChecks,all_nodes,List.map_map,Function.comp_def,Term.nodes,List.map_const']
  omega

/-- The digit comparisons read exactly the reported bit addresses behind the scratch bank. -/
theorem digitChecks_bounded (off : ℕ) (bits : List ℕ) (k : NatExpr) (e : List ℕ) {A : ℕ}
    (hb : ∀ b ∈ bits, off+b ≤ A) : (digitChecks off bits k).Bounded e A := by
  apply all_bounded
  intro t ht
  obtain ⟨bi,hbi,rfl⟩ := List.mem_map.mp ht
  exact (Term.bounded_equal ..).mpr ⟨hb _ (List.fst_mem_of_mem_zipIdx hbi),trivial⟩

/-- Charge the final announced-word comparison once per possible subtotal. -/
theorem finishCount_work_le (base off cap : ℕ) (bits : List ℕ) (e : List ℕ) {A N : ℕ}
    (hN : 10*bits.length+4 ≤ N) (hb : ∀ b ∈ bits, off+b ≤ A)
    (hf : ∀ k ≤ cap, Prefix.address base cap cap k ≤ A) :
    work (finishCount base off cap bits) e ≤ (cap+1)*guardCost A N := by
  apply work_loop_le
  intro k hk
  change k < cap+1 at hk
  change (stream (if _ = _ then _ else _)).length ≤ _
  have hflag := hf k (by omega)
  split <;> apply Term.work_guard_le
  · exact ⟨hflag,digitChecks_bounded off bits _ (k::e) hb⟩
  · simp only [Term.implies,Term.nodes,Prefix.nodes_flagTerm,digitChecks_nodes]; omega
  · exact hflag
  · simp [Term.nodes]; omega

private theorem cost_mono {A N N' : ℕ} (h : N ≤ N') : guardCost A N ≤ guardCost A N' := by
  unfold guardCost; gcongr

namespace Gadget

/-- A node cap covering both the occurrence transition test and final reported digits. -/
def nodeCap (M B : ℕ) := 4*factorNodeBound M+19 + (10*B+4)

/-- The scratch square contains every row/candidate address from zero to the final prefix. -/
theorem address_le_square {cap i k : ℕ} (hi : i ≤ cap) (hk : k ≤ cap) :
    Prefix.address 0 cap i k ≤ (cap+1)*(cap+1) := by
  calc
    _ ≤ cap*(cap+1)+cap := by unfold Prefix.address; rw [Nat.zero_add]; gcongr
    _ ≤ _ := by rw [Nat.succ_mul]; omega

/-- All initialization, occurrence transition and final-report guards for one ID. -/
theorem checker_work_le (D : Directory) (id : ℕ) (bits : List ℕ) (e : List ℕ) {M A B : ℕ}
    (h : D.BoxBounds M A) (hlen : bits.length ≤ B) (hbits : ∀ b ∈ bits, b ≤ A) :
    let c := D.visitCount
    let s := (c+1)*(c+1)
    work (checker D id bits) e ≤ (c+2)*((c+1)*guardCost (s+A) (nodeCap M B)) := by
  let c := D.visitCount
  let s := (c+1)*(c+1)
  let n := nodeCap M B
  have hf (i k : ℕ) (hi : i ≤ c) (hk : k ≤ c) : Prefix.address 0 c i k ≤ s+A :=
    (address_le_square hi hk).trans (Nat.le_add_right _ _)
  have h₀ := Prefix.initGen_work_le 0 c (s+A) n e (by dsimp [n,nodeCap]; omega) (fun k hk => hf 0 k (by omega) hk)
  have hs := steps_work_le D c s id e h (fun i hi k hk => hf i k hi hk)
  have hn : 4*factorNodeBound M+19 ≤ n := Nat.le_add_right _ _
  have h₁ := hs.trans (Nat.mul_le_mul_left c (Nat.mul_le_mul_left (c+1) (cost_mono hn)))
  have h₂ := finishCount_work_le 0 s c bits e (N := n) (A := s+A)
    (by dsimp [n,nodeCap]; omega) (fun b hb => Nat.add_le_add_left (hbits _ hb) _) (fun k hk => hf c k le_rfl hk)
  simp only [checker,work_seq]
  apply (Nat.add_le_add h₀ (Nat.add_le_add h₁ h₂)).trans
  change _ ≤ (c+2)*((c+1)*guardCost (s+A) n)
  rw [Nat.add_mul c 2, Nat.two_mul]
  omega

/-- Cost per ID, including both loops that allocate and discard the scratch flags. -/
def rowWork (cap M A B : ℕ) :=
  let s := (cap+1)*(cap+1)
  (cap+2)*((cap+1)*guardCost (s+A) (nodeCap M B))+13*s

theorem row_work_le (D : Directory) (id : ℕ) (bits : List ℕ) (e : List ℕ) {M A B : ℕ}
    (h : D.BoxBounds M A) (hlen : bits.length ≤ B) (hbits : ∀ b ∈ bits, b ≤ A) :
    work (row D id bits) e ≤ rowWork D.visitCount M A B := by
  rw [row,work_localFlags]
  exact Nat.add_le_add_right (checker_work_le D id bits e h hlen hbits) _

end Gadget

/-- Sum every reported gadget ID, charging the actual static list and the maximal digit width. -/
theorem Directory.subtotalGuards_work_le (D : Directory) (e : List ℕ) {M A B : ℕ} (h : D.BoxBounds M A)
    (hbits : ∀ bits ∈ D.reportedCounts, bits.length ≤ B ∧ ∀ b ∈ bits, b ≤ A) :
    work D.subtotalGuards e ≤ D.reportedCounts.length*Gadget.rowWork D.visitCount M A B := by
  rw [subtotalGuards,work_sequence,List.map_map]
  apply (sum_map_le D.reportedCounts.zipIdx _ _ ?_).trans_eq (by rw [List.length_zipIdx])
  intro z hz
  obtain ⟨hl,ha⟩ := hbits z.1 (List.fst_mem_of_mem_zipIdx hz)
  exact Gadget.row_work_le D z.2 z.1 e h hl ha

/-- A fixed degree-eight work bound allowing cubic physical bank addresses. -/
theorem Directory.subtotalGuards_work_polynomial (D : Directory) (e : List ℕ) {M A : ℕ}
    (h : D.BoxBounds M A) (hc : D.visitCount ≤ M) (hr : D.reportedCounts.length ≤ M) (ha : A ≤ 4*(M+1)^3)
    (hbits : ∀ bits ∈ D.reportedCounts, bits.length ≤ M ∧ ∀ b ∈ bits, b ≤ A) :
    work D.subtotalGuards e ≤ 5000*(M+2)^8 := by
  apply (D.subtotalGuards_work_le e h hbits).trans
  calc
    _ ≤ M*Gadget.rowWork M M (4*(M+1)^3) M := by dsimp [Gadget.rowWork,guardCost]; gcongr
    _ ≤ _ := by
      unfold Gadget.rowWork Gadget.nodeCap guardCost factorNodeBound
      nlinarith only [Nat.zero_le M, Nat.zero_le (M^2), Nat.zero_le (M^3), Nat.zero_le (M^4),
        Nat.zero_le (M^5), Nat.zero_le (M^6), Nat.zero_le (M^7), Nat.zero_le (M^8)]

/-- Private bytecode interpreter clock for every announced gadget subtotal combined. -/
theorem Directory.subtotalGuards_budget_polynomial (D : Directory) (e : List ℕ) {M A : ℕ}
    (h : D.BoxBounds M A) (hc : D.visitCount ≤ M) (hr : D.reportedCounts.length ≤ M) (ha : A ≤ 4*(M+1)^3)
    (hbits : ∀ bits ∈ D.reportedCounts, bits.length ≤ M ∧ ∀ b ∈ bits, b ≤ A) :
    budget (D.subtotalGuards.expand e) ≤ 25000*(M+2)^8+2 := by
  apply (budget_le _).trans
  change 5*work D.subtotalGuards e+2 ≤ _
  rw [show 25000 = 5*5000 by decide, Nat.mul_assoc]
  gcongr
  exact D.subtotalGuards_work_polynomial e h hc hr ha hbits

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCommonBranch

/-! # The arithmetic branch of the signed family in the common coefficient field -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial Crossing Branch
open scoped Classical

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}

/-- The entire signed target vector, using the variable numbering of the actual branch. -/
noncomputable abbrev signedTarget (E : Type*) [Field E] (k : ℕ)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) :=
  Int.castRingHom E ∘ coeffVector (k+1) (rename ord (Pstar (k+1)))

/-- The advised chart equations on the full signed universal table. -/
noncomputable def signedEquations (E : Type*) [Field E] (k s : ℕ)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (advice : CurveAdvice E (pairedTableParameters (k+1) s)) :=
  let n := k+1
  letI := Fintype.ofFinite (DegreeMonomial (Fin (2*n)) n)
  advice.equations (numberedTable E (2*n) k s) (signedTarget E k ord)
    (pairedDegreeExponent n) ((n+1)^(2*n))

/-- The finite extension, scalar advice and actual nonsingular geometric branch
used for every query at this length. -/
structure AdvisedBranch (R : CommonField G aux q k s ord) where
  /-- Finite extension in which all the advised rows are defined. -/
  E : IntermediateField R.E₀ (AlgebraicClosure R.E₀)
  [finite : Finite E]
  /-- Chosen chart, slicing scalars, coordinate pins and displacement. -/
  advice : CurveAdvice E (pairedTableParameters (k+1) s)
  degree : ∀ i, (signedEquations E k s ord advice i).totalDegree ≤ 2*k+3
  /-- The nonsingular function-field branch through the prescribed coefficients. -/
  branch : GeometricBranch (numberedTable E (2*(k+1)) k s) (signedTarget E k ord)
    (fun i => genericRow (signedEquations E k s ord advice i))
  [finiteResidue : Finite (IsLocalRing.ResidueField branch.place)]

attribute [instance] AdvisedBranch.finite AdvisedBranch.finiteResidue

private theorem log_product_bound {a b c n : ℕ} (h : n ≤ a * max b 1 * max c 1) :
    Nat.clog 2 n ≤ Nat.clog 2 a + Nat.clog 2 b + Nat.clog 2 c := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add, pow_add]
  refine h.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) ?_) ?_)
  · exact max_le (Nat.le_pow_clog (by decide) _) Nat.one_le_two_pow
  · exact max_le (Nat.le_pow_clog (by decide) _) Nat.one_le_two_pow

/-- The table closure from the common specialization supplies one finite branch.
Its field bit length costs only the initial constants and the two bounded
geometric choices. -/
theorem CommonField.exists_advisedBranch (R : CommonField G aux q k s ord) :
    ∃ chart : AdvisedBranch R, Nat.clog 2 (Nat.card chart.E) ≤
      Nat.clog 2 (Nat.card R.E₀) + pairedChoiceBitBudget (k+1) s := by
  let := Fintype.ofFinite R.E₀
  have hc := numbered_branch_of_tableClosure R.E₀ (AlgebraicClosure R.E₀)
    k s (rename ord (Pstar (k+1))) R.closure
  obtain ⟨E,hE,hcard,a,deg,b,hb⟩ := hc
  let chart : AdvisedBranch R := ⟨E,a,deg,b⟩
  refine ⟨chart,?_⟩
  have ht := log_product_bound hcard
  change Nat.clog 2 (Nat.card E) ≤ _
  rw [Nat.card_eq_fintype_card (α := R.E₀)]
  dsimp only [pairedChoiceBitBudget]
  rw [show 2*(k+1)-1 = 2*k+1 by omega, show 2*k+1+1 = 2*k+2 by omega, ← Nat.add_assoc]
  exact ht

/-- The same chosen entries, cast into the finite chart field, satisfy every
joint relation from the original shortening and cube. -/
theorem AdvisedBranch.preserves_tables {R : CommonField G aux q k s ord}
    (chart : AdvisedBranch R) :
    PreservesTables G aux (algebraMap R.E₀ chart.E ∘ R.entry) := by
  intro f hf
  have h := congrArg (algebraMap R.E₀ chart.E) (R.preserves f hf)
  rw [map_zero] at h
  have hc : (algebraMap R.E₀ chart.E).comp (Int.castRingHom R.E₀) =
      Int.castRingHom chart.E := Subsingleton.elim _ _
  simpa only [map_eval₂Hom, hc, Function.comp_def] using h

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyRAMFrame

/-! # The ten public frame words of the tally stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- The fixed directory positions supplying the tally kernels. -/
structure Frame extends TotalsFrame where
  /-- Base of this team's local count array. -/
  localBase : ℕ
  /-- Start of the sparse coordinate/increment record stream. -/
  records : ℕ
  /-- Number of sparse records. -/
  count : ℕ
  /-- First input bit of the subtotal part of the common prefix. -/
  rawBits : ℕ
  /-- Number of this team in the common team order. -/
  team : ℕ
  /-- Number of binary places in each broadcast subtotal. -/
  width : ℕ

/-- Public argument zero identifies the directory. Its ten physical words encode
the addresses and dimensions used by all four fixed fragments. -/
def Frame.resident (f : Frame) {w : ℕ} (pub : Arg → Word w) (m : Memory w) : Prop :=
  let a := (pub 0).val
  (m (a+32)).val = f.localBase ∧ (m (a+33)).val = f.dim ∧ (m (a+34)).val = f.records ∧
  (m (a+35)).val = f.count ∧ (m (a+36)).val = f.rawBits ∧ (m (a+37)).val = f.claims ∧
  (m (a+38)).val = f.teams ∧ (m (a+39)).val = f.team ∧ (m (a+40)).val = f.width ∧
  (m (a+41)).val = f.totals

/-- Sufficient word-address space for the finite directory and every array cursor,
including the one-past-the-end cursor used in a terminating test. -/
def Frame.addressesFit (f : Frame) (w base : ℕ) : Prop :=
  base+41 < 2^w ∧ f.localBase+f.dim < 2^w ∧ f.records+2*f.count < 2^w ∧
    f.rawBits+(f.teams*f.dim)*f.width < 2^w ∧
    f.claims+f.teams*f.dim+f.dim < 2^w ∧ f.totals+f.dim < 2^w ∧
    f.team < f.teams ∧ f.teams < 2^w ∧ f.width ≤ w

private theorem fit_index (f : Frame) {w a : ℕ} (hf : f.addressesFit w a) :
    f.team*f.dim < 2^w ∧ f.claims+f.team*f.dim < 2^w ∧
      f.claims+f.team*f.dim+f.dim < 2^w := by
  obtain ⟨_,_,_,_,hc,_,ht,_,_⟩ := hf
  have hh := Nat.mul_le_mul_right f.dim ht.le
  omega

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (m : Memory w)
  (s : Bank w) (f : Frame)

private abbrev safe (c : Code) (w : ℕ) (pub : Arg → Word w) (m : Memory w) (s : Bank w) :=
  c.safeReadOnly w (readings pub) (readings m) (readings s)

private abbrev result (c : Code) {w : ℕ} (pub : Arg → Word w) (m : Memory w) (s : Bank w) :=
  c.evalNat (readings pub) (readings m) (readings s)

set_option maxRecDepth 3000 in
private theorem scatterSetup_spec (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    safe scatterSetup w pub m s ∧
    let t := result scatterSetup pub m s
    t 48 = f.localBase ∧ t 49 = f.dim ∧ t 50 = f.records ∧ t 51 = f.records+2*f.count ∧ t 63 = 1 := by
  obtain ⟨h32,h33,h34,h35,_,_,_,_,_,_⟩ := hr
  obtain ⟨hdir,_,hstop,_,_,_,_,_,_⟩ := hf
  have hw : w ≠ 0 := by intro hw; subst w; simp at hdir
  simp [safe,result,scatterSetup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
    addressOpFits,addressOp,readings,Function.update,h32,h33,h34,h35]; omega

/-- Read the directory, calculate the record end pointer, and load the scatter ABI. -/
theorem scatterSetup_runs (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    ∃ es t, Runs pub mac scatterSetup s m es t m ∧ traceCost es ≤ scatterSetup.slots ∧
      DiagonalTallyScatter.Loaded t f.localBase f.dim f.records (f.records+2*f.count) := by
  obtain ⟨safe, he⟩ := scatterSetup_spec pub m s f hr hf
  obtain ⟨es,t,r,c,ht⟩ := Code.runReadOnly scatterSetup pub mac m s safe
  refine ⟨es,t,r,c,?_⟩
  change readings t 48 = _ ∧ readings t 49 = _ ∧ readings t 50 = _ ∧ readings t 51 = _ ∧
    readings t 63 = _
  rw [ht]
  exact he

set_option maxRecDepth 3000 in
private theorem packSetup_spec (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    safe packSetup w pub m s ∧
    let t := result packSetup pub m s
    t 50 = f.rawBits ∧ t 51 = f.teams*f.dim ∧ t 52 = f.width ∧ t 53 = f.claims ∧ t 63 = 1 := by
  obtain ⟨_,h33,_,_,h36,h37,h38,_,h40,_⟩ := hr
  obtain ⟨hdir,_,_,_,hclaim,_,_,_,_⟩ := hf
  have hw : w ≠ 0 := by intro hw; subst w; simp at hdir
  simp [safe,result,packSetup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
    addressOpFits,addressOp,readings,Function.update,h33,h36,h37,h38,h40]; omega

/-- Read the input and output cursors and the fixed-length broadcast encoding. -/
theorem packSetup_runs (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    ∃ es t, Runs pub mac packSetup s m es t m ∧ traceCost es ≤ packSetup.slots ∧
      (t 50).val = f.rawBits ∧ (t 51).val = f.teams*f.dim ∧ (t 52).val = f.width ∧
      (t 53).val = f.claims ∧ (t 63).val = 1 := by
  obtain ⟨safe, he⟩ := packSetup_spec pub m s f hr hf
  obtain ⟨es,t,r,c,ht⟩ := Code.runReadOnly packSetup pub mac m s safe
  dsimp only [result] at he
  rw [← ht] at he
  exact ⟨es,t,r,c,he⟩

set_option maxRecDepth 3000 in
private theorem verifySetup_spec (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    safe verifySetup w pub m s ∧
    let t := result verifySetup pub m s
    t 48 = f.localBase ∧ t 49 = f.localBase+f.dim ∧ t 50 = f.claims+f.team*f.dim ∧ t 63 = 1 := by
  obtain ⟨h32,h33,_,_,_,h37,_,h39,_,_⟩ := hr
  have h := fit_index f hf
  obtain ⟨hdir,hlocal,_,_,_,_,_,_,_⟩ := hf
  have hw : w ≠ 0 := by intro hw; subst w; simp at hdir
  simp [safe,result,verifySetup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
    addressOpFits,addressOp,readings,Function.update,h32,h33,h37,h39]; omega

private theorem eq_word_of_val {n : ℕ} {v : Word w} (h : v.val = n) : v = word w n := by
  subst n
  exact Fin.ext (word_val _ _ v.isLt).symm

/-- The local verifier is positioned on the exact row selected by its public team number. -/
theorem verifySetup_runs (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    ∃ es t, Runs pub mac verifySetup s m es t m ∧ traceCost es ≤ verifySetup.slots ∧
      t 48 = word w f.localBase ∧ t 49 = word w (f.localBase+f.dim) ∧
      t 50 = word w (f.claims+f.team*f.dim) ∧ t 63 = 1 := by
  obtain ⟨safe, he⟩ := verifySetup_spec pub m s f hr hf
  obtain ⟨es,t,r,c,ht⟩ := Code.runReadOnly verifySetup pub mac m s safe
  dsimp only [result] at he
  rw [← ht] at he
  exact ⟨es,t,r,c, eq_word_of_val he.1, eq_word_of_val he.2.1,
    eq_word_of_val he.2.2.1, eq_word_of_val he.2.2.2⟩

set_option maxRecDepth 3000 in
private theorem aggregateSetup_spec (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    safe aggregateSetup w pub m s ∧
    let t := result aggregateSetup pub m s
    t 49 = f.dim ∧ t 50 = f.teams ∧ t 58 = f.totals ∧ t 59 = f.claims ∧ t 63 = 1 ∧ t 56 = 0 := by
  obtain ⟨_,h33,_,_,_,h37,h38,_,_,h41⟩ := hr
  obtain ⟨hdir,_,_,_,_,_,_,_,_⟩ := hf
  have hw : w ≠ 0 := by intro hw; subst w; simp at hdir
  simp [safe,result,aggregateSetup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
    addressOpFits,addressOp,readings,Function.update,h33,h37,h38,h41]; omega

/-- The aggregation reads every team in the same order and stores into the public output bank. -/
theorem aggregateSetup_runs (hr : f.resident pub m) (hf : f.addressesFit w (pub 0).val) :
    ∃ es t, Runs pub mac aggregateSetup s m es t m ∧ traceCost es ≤ aggregateSetup.slots ∧
      f.toTotalsFrame.loaded t ∧ t 56 = 0 := by
  obtain ⟨safe, he⟩ := aggregateSetup_spec pub m s f hr hf
  obtain ⟨es,t,r,c,ht⟩ := Code.runReadOnly aggregateSetup pub mac m s safe
  dsimp only [result] at he
  rw [← ht] at he
  exact ⟨es,t,r,c, ⟨eq_word_of_val he.1, eq_word_of_val he.2.1, eq_word_of_val he.2.2.1,
    eq_word_of_val he.2.2.2.1, eq_word_of_val he.2.2.2.2.1⟩, eq_word_of_val he.2.2.2.2.2⟩

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyRAMTrace

/-! # Ordinary ticks in the tally stage

Tally assembly uses neither signed returns, private calls nor branch guesses.
Consequently every genuine tick contributes one positive factor and costs exactly
one tick, including each individual shared word probe.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA

/-- Only ordinary deterministic operations occur on either side of every control branch. -/
def ordinary : Code → Bool
  | .sign _ | .call .. | .choose .. => false
  | .seq a b | .ifLt _ _ a b | .ifEq _ _ a b => ordinary a && ordinary b
  | .whileLt _ _ body => ordinary body
  | _ => true

private def ordinaryInstruction {w : ℕ} {S : Type*} : TeamRAM.Instr w S → Prop
  | .accept | .reject | .localStep _ .plus | .load .. | .store .. => True
  | _ => False

private theorem ordinary_atom {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {act bs words sign} (h : ordinary c = true)
    (ha : (c.atom pub mac s).action = some act)
    (hb : (c.atom pub mac s).advance bs words = some (t,sign)) :
    bs = [] ∧ sign = .plus ∧ act.extra = 0 := by
  have ok : ordinaryInstruction (c.atom pub mac s) := by
    cases c <;> try contradiction
    all_goals dsimp only [Code.atom]
    all_goals first | trivial | (split <;> trivial)
  generalize hh : c.atom pub mac s = i at ok ha hb
  cases i with
  | accept | reject => cases ha
  | call | choose => contradiction
  | localStep next z =>
    cases z <;> try contradiction
    cases ha
    cases bs <;> cases words <;> simp [TeamRAM.Instr.advance] at hb
    rcases hb with ⟨rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩
  | load | store =>
    cases ha
    cases bs <;> cases words <;> simp [TeamRAM.Instr.advance] at hb
    all_goals rename_i tail; cases tail <;> simp at hb
    all_goals rcases hb with ⟨rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩

/-- On any ordinary assembly run, every event costs one native tick and has sign +1. -/
theorem ordinary_run {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {m mt : Memory w} {es} (hc : ordinary c = true)
    (r : Runs pub mac c s m es t mt) :
    ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0 := by
  induction r with
  | atom _ ha hb =>
    obtain ⟨rfl,rfl,hex⟩ := ordinary_atom hc ha hb
    simp [hex]
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hc
    exact fun e he => (List.mem_append.mp he).elim (ih₁ h₁ e) (ih₂ h₂ e)
  | ifEq _ ih | ifLt _ ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hc
    have hh := ih (by split <;> assumption)
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact ⟨rfl,rfl,rfl⟩
    · exact hh e h
  | choose => contradiction
  | whileDone => simp [tick,TeamTranscript.Action.extra]
  | whileStep _ _ _ ih₁ ih₂ =>
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact ⟨rfl,rfl,rfl⟩
    · exact (List.mem_append.mp h).elim (ih₁ hc e) (ih₂ hc e)

/-- The chronological trace length equals the full burst-accounting cost on such a run. -/
theorem ordinary_cost {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {m mt : Memory w} {es} (hc : ordinary c = true)
    (r : Runs pub mac c s m es t mt) : traceCost es = es.length := by
  have h := ordinary_run hc r
  clear hc r
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := (h e List.mem_cons_self).2.2
    simp only [traceCost, VPVNP.RAMBuckets.cost, he, Nat.add_zero, List.length_cons]
    change 1+traceCost es = _
    rw [ih (fun x hx => h _ (.tail _ hx))]
    omega

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPhysicalHookBank

/-!
# The two local staging checks on every sewn seed hook

The old end and inserted terminal are addressed separately in their own
cells. The layout supplies the physical hook and the proven split width,
so the local sparse record needs only the site's staging-word base.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep Packing CellSparse

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (first : Fin D × Bool) (q : Counts e p bin perm) (binName : A → ℕ)

/-- Site receiving one of the two local checks on an incident wire. -/
def incidentSite {H : Type} {b : H → ℕ} (N : Network D H b) (z : N.Edge) (oldEnd : Bool) : N.Site :=
  if oldEnd then N.src z else N.dst z

/-- The named physical wire at its chosen incident site. -/
def incidentWire {H : Type} {b : H → ℕ} (N : Network D H b) (z : N.Edge) (oldEnd : Bool) :
    {u : N.Edge // N.src u = incidentSite N z oldEnd ∨ N.dst u = incidentSite N z oldEnd} :=
  ⟨z,by cases oldEnd <;> simp [incidentSite]⟩

/-- Reading either endpoint's record in the compact cell stack is exactly its site staging
read equated to the guessed or supplied physical hook word. Width comes from the actual
sorted allocator; each endpoint uses its own cell and its own stage base. -/
theorem physicalHookRecord_valid (a : A) (d : Fin D)
    (u : {u : p.layout.Edge // bin u = some (perm d a)}) (source oldEnd : Bool)
    {C : Type} (cell : SiteShape e p A → C) {ns ne np : ℕ}
    (siteID : SiteShape e p A ↪ Fin ns) (edgeID : EdgeShape e p bin perm ↪ Fin ne) (portID : P ↪ Fin np)
    (aux : SiteShape e p A → ℕ) (base : ℕ) :
    let L := (output e p bin perm positive first q).layout
    let z := seedHook e p bin perm a d u source
    let v := incidentSite L z oldEnd
    let c := cell v
    let desc := descriptor p.layout bin perm m binName u (some (d,true))
    let hwidth := (hook_fields e p bin perm positive first q binName a d u source).2.2
    ∀ (room : base + desc.stageOffset oldEnd + desc.span ≤ aux v) (boxes : List (List Factor))
      (g : Fin (CellAddresses.guessedSize L cell c) → Bool) (s : Fin (CellAddresses.siteSize L cell c aux) → Bool)
      (x : Fin (CellAddresses.suppliedSize L cell c) → Bool),
      (stagedHookRecord L cell c edgeID portID siteID aux ⟨v,rfl⟩ (incidentWire L z oldEnd) desc oldEnd base).Valid
        boxes (lookup (CellAddresses.bank L cell c aux g s x)) ↔
      ∀ i : Fin desc.span, CellAddresses.siteWords L cell c siteID aux s ⟨v,rfl⟩
        ⟨base + desc.stageOffset oldEnd + i.val,(Nat.add_lt_add_left i.isLt _).trans_le room⟩ =
        (CellAddresses.wire L cell c edgeID portID ⟨v,rfl⟩ (incidentWire L z oldEnd)
          (Fin.cast hwidth.symm i)).elim g x := by
  intro L z v c desc hw room boxes g s x
  exact stagedHookRecord_valid L cell c edgeID portID siteID aux ⟨v,rfl⟩ (incidentWire L z oldEnd)
    desc oldEnd base hw room boxes g s x

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISABroadcastCompare

/-! # Native comparisons of the entire incident broadcast prefix

The inner scan reads every bit of a partner and tests it against the saved reference.
The outer scan skips precisely the caller's own team. Both scans preserve memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}

private theorem mem_eq_of_readings {m' : Memory w} (h : readings m' = readings m) : m' = m :=
  funext fun j => Fin.ext (congrFun h j)

private theorem comparePartner (f : BroadcastFrame)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val) :
    PartnerCheck pub macros m f.teams f.team (2 + f.header*(compareHeaderBit.slots+1))
      (.seq (.copy 10 0) (.whileLt 10 6 compareHeaderBit)) (fun s => f.Stable (readings s))
      (fun i => ∀ j < f.header, m (f.addr i j) = m (f.dst+j)) := by
  suffices all : ∀ i < f.teams, i ≠ f.team → ∀ s : Bank w, f.Stable (readings s) →
      (s 11).val = i →
      TestRun pub macros (.seq (.copy 10 0) (.whileLt 10 6 compareHeaderBit)) s m
        (2 + f.header*(compareHeaderBit.slots+1))
        (∀ j < f.header, m (f.addr i j) = m (f.dst+j))
        (fun z => f.Stable z.reg ∧ z.reg 11 = i ∧ z.mem = readings m) by
    constructor
    · intro i hi other s hs pos good
      obtain ⟨es,t,mt,r,c,st,ti,tm⟩ := (all i hi other s hs pos).complete good
      obtain rfl := mem_eq_of_readings tm
      exact ⟨es,t,r,c,st,Fin.ext (ti.trans pos.symm)⟩
    · intro i hi other s hs pos es t mt run
      obtain ⟨good,st,ti,tm⟩ := (all i hi other s hs pos).sound run
      exact ⟨mem_eq_of_readings tm,st,Fin.ext (ti.trans pos.symm),good⟩
  intro i hi other s hs pos
  let ok (j : ℕ) := m (f.addr i j) = m (f.dst+j)
  let Inv (j : ℕ) (z : NatState) := f.Stable z.reg ∧ z.reg 11 = i ∧ z.reg 10 = j ∧ z.mem = readings m
  have step : ∀ j < f.header, ∀ t mt, Inv j (.ofWords t mt) →
      TestRun pub macros compareHeaderBit t mt compareHeaderBit.slots (ok j) (Inv (j+1)) := by
    rintro j hj t mt ⟨st,hp,hj',hm⟩
    have eqm : mt = m := mem_eq_of_readings hm
    subst mt
    change (t 11).val = i at hp
    change (t 10).val = j at hj'
    obtain ⟨u,stable,part,next,forward,sound⟩ := compareHeaderBit_paths (macros := macros)
      f image fit st (hp ▸ hi) (hp ▸ other) (hj' ▸ hj)
    have post : Inv (j+1) (.ofWords u m) :=
      ⟨stable,(congrArg Fin.val part).trans hp,next.trans (congrArg (· + 1) hj'),rfl⟩
    constructor
    · intro check
      obtain ⟨es,r,c⟩ := forward (by simpa only [hp,hj'] using check)
      exact ⟨es,u,m,r,c,post⟩
    · intro es v mv run
      obtain ⟨rfl,rfl,eq⟩ := sound run
      exact ⟨by simpa only [hp,hj'] using eq,post⟩
  let u := Function.update s 10 (s 0)
  have start : Runs pub macros (.copy 10 0) s m [tick w] u m := .localStep m rfl rfl
  have inv : Inv 0 (.ofWords u m) := by
    refine ⟨?_,?_,?_,rfl⟩
    · simpa (config := {decide := true}) [BroadcastFrame.Stable,NatState.ofWords,readings,u] using hs
    · simpa (config := {decide := true}) [NatState.ofWords,readings,u] using pos
    · simpa [NatState.ofWords,readings,u] using hs.1
  have chk := test_counted_loop 10 6 compareHeaderBit f.header (fun _ => compareHeaderBit.slots)
    ok Inv (fun _ _ h => ⟨h.2.2.1,h.1.2.2.2.2.2.2.1⟩) step 0 (Nat.zero_le _) u m inv
  constructor
  · intro good
    obtain ⟨es,t,mt,r,c,st,hp,_,hm⟩ := chk.complete (fun j _ hj => good j hj)
    refine ⟨_,t,mt,start.seq r,?_,st,hp,hm⟩
    change 1 + traceCost es ≤ _
    have bound : traceCost es ≤ f.header*(compareHeaderBit.slots+1)+1 := by
      simpa [Finset.sum_const] using c
    omega
  · intro es t mt run
    obtain ⟨u',mu,_,_,_,first,loop⟩ := Runs.seq_iff.mp run
    obtain ⟨_,rfl,rfl⟩ := first.unique_of_deterministic rfl start
    obtain ⟨pass,st,hp,_,hm⟩ := chk.sound loop
    exact ⟨fun j hj => pass j (Nat.zero_le _) hj,st,hp,hm⟩

private theorem stablePartner (f : BroadcastFrame) :
    PartnerRegs f.teams f.team (fun s : Bank w => f.Stable (readings s)) where
  values _ h := ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩
  counter s hs v := by
    simpa (config := {decide := true}) [BroadcastFrame.Stable, readings] using hs

private theorem partnerStart {s : Bank w} (f : BroadcastFrame) (hs : f.Stable (readings s)) :
    ∃ u, Runs pub macros (.copy 11 0) s m [tick w] u m ∧ f.Stable (readings u) ∧ (u 11).val = 0 :=
  ⟨_,Runs.localStep m rfl rfl,(stablePartner f).counter s hs _,by rw [Function.update_self]; exact hs.1⟩

/-- Equal incident prefixes give an actual returning scan bounded linearly in the teams and bits. -/
theorem compareHeaders_run {s : Bank w} (f : BroadcastFrame)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (stable : f.Stable (readings s))
    (good : ∀ i < f.teams, i ≠ f.team → ∀ j < f.header, m (f.addr i j) = m (f.dst+j)) :
    ∃ es t, Runs pub macros compareHeaders s m es t m ∧
      traceCost es ≤ 2+f.teams*(6+f.header*(compareHeaderBit.slots+1)) ∧
      f.Stable (readings t) ∧ (t 11).val = f.teams := by
  obtain ⟨u,init,stable',zero⟩ := partnerStart (pub := pub) (macros := macros) (m := m) f stable
  obtain ⟨es,t,r,c,st,fin⟩ := partnerLoop_complete (stablePartner f) (comparePartner f image fit)
    good u stable' (zero ▸ Nat.zero_le _)
  refine ⟨_,t,init.seq r,?_,st,fin⟩
  change 1 + traceCost es ≤ _
  rw [zero,Nat.sub_zero,show 2+f.header*(compareHeaderBit.slots+1)+4 =
    6+f.header*(compareHeaderBit.slots+1) by omega] at c
  omega

/-- A returning scan validates every word in every incident prefix against the saved copy. -/
theorem compareHeaders_sound {s : Bank w} (f : BroadcastFrame)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (stable : f.Stable (readings s)) {es t mt} (run : Runs pub macros compareHeaders s m es t mt) :
    mt = m ∧ f.Stable (readings t) ∧ (t 11).val = f.teams ∧
      ∀ i < f.teams, i ≠ f.team → ∀ j < f.header, m (f.addr i j) = m (f.dst+j) := by
  obtain ⟨u,init,stable',zero⟩ := partnerStart (pub := pub) (macros := macros) (m := m) f stable
  obtain ⟨u',mu,_,_,_,first,loop⟩ := Runs.seq_iff.mp run
  obtain ⟨_,rfl,rfl⟩ := first.unique_of_deterministic rfl init
  exact partnerLoop_sound (stablePartner f) (comparePartner f image fit) stable' zero loop

end RoutingISA

end BorderVNP
end Computability
end OAI

end
