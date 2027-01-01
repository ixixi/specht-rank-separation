module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0113
public import OAI.Computability.BorderVNP.PlaneProof.S0114
public import Mathlib.Data.List.GetD
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0115

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubePairDirectoryKernel

/-! # Native digit scan for an ordered label pair

Each iteration reads the next two symbols by division and remainder, sorts
them, and updates the cube rank, vertex number, kind and orientation. The
loop advances both positional powers by one multiplication.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Running register interpretation after `i` low coordinates have been scanned. -/
structure Prefix (l : Layout) (q i : ℕ) (orig : ℕ → ℕ) (z : NatState) : Prop where
  ready : l.Ready z
  key : z.reg 9 = q
  axis : z.reg 20 = i
  place : z.reg 21 = l.d^i
  pairPlace : z.reg 22 = (l.d*l.d)^i
  vertexPlace : z.reg 23 = 2^(i-1)
  flag : z.reg 24 = kind l.d (q/l.Z) (q%l.Z) i
  rank : z.reg 25 = cubeRank l.d (q/l.Z) (q%l.Z) i
  orient : z.reg 26 = orientation l.d (q/l.Z) (q%l.Z) i
  vertex : z.reg 27 = vertexNo l.d (q/l.Z) (q%l.Z) i
  left : z.reg 28 = q/l.Z
  right : z.reg 29 = q%l.Z
  memory : z.mem = orig

/-- Initialize the local counters and decode source and destination from the row-major key. -/
def start : Code := .block [.copy 20 0,.copy 21 1,.copy 22 1,.copy 23 1,.copy 24 1,
  .copy 25 0,.copy 26 0,.copy 27 0,.binary .div 28 9 5,.binary .mod 29 9 5]

private def sortDigits : Code := .ifLt 31 30 (.block [.copy 32 31,.copy 33 30,.copy 34 1])
  (.block [.copy 32 30,.copy 33 31,.copy 34 0])

private def updateFlag : Code := .ifEq 30 31 (.copy 24 0) .nop

private def updateVertex : Code := .ifEq 20 0 (.copy 26 34)
  (.block [.binary .mul 35 34 23,.binary .add 27 27 35,.binary .add 23 23 23])

private def prepare : Code := .block [.binary .div 30 28 21,.binary .mod 30 30 3,
  .binary .div 31 29 21,.binary .mod 31 31 3,sortDigits,
  .binary .mul 32 32 3,.binary .add 32 32 33]

private def accumulate : Code := .block [updateFlag,.binary .mul 35 32 22,.binary .add 25 25 35,
  updateVertex,.binary .mul 22 22 10,.binary .mul 21 21 3,.binary .add 20 20 1]

/-- One complete native digit iteration. Registers 30 through 35 are temporary. -/
def body : Code := .seq prepare accumulate

/-- The complete digit scan, before writing the result to the output directory. -/
def kernel : Code := .seq start (.whileLt 20 4 body)

private theorem sort_eval (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) :
    sortDigits.evalNat p m r = Function.update (Function.update (Function.update r 32 (min (r 30) (r 31)))
      33 (max (r 30) (r 31))) 34 (if r 31 < r 30 then r 1 else r 0) := by
  by_cases h : r 31 < r 30
  · simp (disch := decide) [sortDigits,Code.block,Code.evalNat,h,min_eq_right h.le,max_eq_left h.le]
  · simp (disch := decide) [sortDigits,Code.block,Code.evalNat,h,min_eq_left (le_of_not_gt h),max_eq_right (le_of_not_gt h)]

private theorem flag_eval (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) :
    updateFlag.evalNat p m r = Function.update r 24 (if r 30 = r 31 then r 0 else r 24) := by
  by_cases h : r 30 = r 31 <;> simp [updateFlag,Code.evalNat,h]

private theorem vertex_eval (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) :
    updateVertex.evalNat p m r =
      Function.update (Function.update (Function.update (Function.update r
        26 (if r 20 = r 0 then r 34 else r 26))
        35 (if r 20 = r 0 then r 35 else r 34*r 23))
        27 (if r 20 = r 0 then r 27 else r 27+r 34*r 23))
        23 (if r 20 = r 0 then r 23 else r 23+r 23) := by
  funext j
  by_cases h : r 20 = r 0 <;> by_cases h26 : j=26 <;> by_cases h35 : j=35 <;>
    by_cases h27 : j=27 <;> by_cases h23 : j=23 <;>
    simp_all (config := {decide := true}) [updateVertex,Code.block,Code.evalNat,addressOp,Function.update]

private theorem accumulate_fields (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    let out := accumulate.evalNat p m s
    out 20 = s 20+s 1 ∧ out 21 = s 21*s 3 ∧ out 22 = s 22*s 10 ∧
    out 23 = (if s 20=s 0 then s 23 else s 23+s 23) ∧
    out 24 = (if s 30=s 31 then s 0 else s 24) ∧ out 25 = s 25+s 32*s 22 ∧
    out 26 = (if s 20=s 0 then s 34 else s 26) ∧
    out 27 = (if s 20=s 0 then s 27 else s 27+s 34*s 23) ∧ out 28 = s 28 ∧ out 29 = s 29 := by
  dsimp only
  simp only [accumulate,Code.block,Code.evalNat,flag_eval,vertex_eval,addressOp]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem sort_safe (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) (w : ℕ) :
    sortDigits.safeReadOnly w p m r := by
  simp [sortDigits,Code.block,Code.safeReadOnly]

private theorem flag_safe (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) (w : ℕ) :
    updateFlag.safeReadOnly w p m r := by simp [updateFlag,Code.safeReadOnly]

private theorem vertex_safe (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) (w : ℕ) :
    updateVertex.safeReadOnly w p m r ↔ r 20 ≠ r 0 →
      r 34*r 23 < 2^w ∧ r 27+r 34*r 23 < 2^w ∧ r 23+r 23 < 2^w := by
  by_cases h : r 20 = r 0 <;> simp (config := {decide := true}) [updateVertex,Code.block,
    Code.evalNat,addressOp,addressOpFits,Code.safeReadOnly,h,Function.update]

private theorem sumVertex_succ (d u v i : ℕ) (hi : i ≠ 0) :
    vertexNo d u v (i+1) = vertexNo d u v i + flip d u v i * 2^(i-1) := by
  simp [vertexNo,Finset.sum_range_succ,hi]

private theorem sumRank_succ (d u v i : ℕ) :
    cubeRank d u v (i+1) = cubeRank d u v i + pairDigit d u v i * (d*d)^i := by
  simp [cubeRank,Finset.sum_range_succ]

private theorem flip_eq (d u v i : ℕ) : flip d u v i = if digit d v i < digit d u i then 1 else 0 := by
  by_cases h : digit d v i < digit d u i <;> simp [flip,h]

private theorem vertexPlace_succ {i : ℕ} (h : i ≠ 0) : 2^(i-1)+2^(i-1) = 2^i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [pow_succ]
  simp; omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem body_spec (p : Arg → ℕ) (l : Layout) (q i : ℕ) (orig : ℕ → ℕ) (z : NatState)
    (st : Prefix l q i orig z) {w : ℕ} (fit : l.Fits w) (hi : i < l.axes) :
    body.safeReadOnly w p z.mem z.reg ∧ Prefix l q (i+1) orig ⟨body.evalNat p z.mem z.reg,z.mem⟩ := by
  let u := q/l.Z
  let v := q%l.Z
  have r0 : z.reg 0 = 0 := st.ready 0 (by decide) (by decide)
  have r1 : z.reg 1 = 1 := st.ready 1 (by decide) (by decide)
  have r3 : z.reg 3 = l.d := st.ready 3 (by decide) (by decide)
  have r10 : z.reg 10 = l.d*l.d := st.ready 10 (by decide) (by decide)
  have hp : 0 < l.d^i := pow_pos fit.positive _
  have hsq : (l.d*l.d)^(i+1) < 2^w := by
    apply (Nat.pow_le_pow_right (Nat.mul_pos fit.positive fit.positive) hi).trans_lt
    rw [l.radixPower]
    have := fit.directory
    omega
  have hplace : l.d^(i+1) < 2^w := by
    apply (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ fit.positive) (i+1)).trans_lt hsq
  have hrank := (cubeRank_lt l.d u v (i+1) fit.positive).trans hsq
  have hv' := (vertexNo_lt l.d u v (i+1)).trans ((Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans_lt fit.vertices)
  have hpair := (pairDigit_lt l.d u v i fit.positive).trans fit.radix
  have hsucc := fit.axes
  have hsum : cubeRank l.d u v i + pairDigit l.d u v i * (l.d*l.d)^i < 2^w := sumRank_succ .. ▸ hrank
  have hterm : pairDigit l.d u v i * (l.d*l.d)^i < 2^w := (Nat.le_add_left ..).trans_lt hsum
  have hmin : min (digit l.d u i) (digit l.d v i)*l.d < 2^w := (Nat.le_add_right ..).trans_lt hpair
  have hplace' : l.d^i*l.d < 2^w := by simpa only [pow_succ] using hplace
  have hsq' : (l.d*l.d)^i*(l.d*l.d) < 2^w := by simpa only [pow_succ] using hsq
  have hincr : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt fit.axes
  have bits (h : i ≠ 0) : flip l.d u v i * 2^(i-1) < 2^w ∧
      vertexNo l.d u v i + flip l.d u v i * 2^(i-1) < 2^w ∧ 2^(i-1)+2^(i-1) < 2^w := by
    rw [sumVertex_succ _ _ _ _ h] at hv'
    exact ⟨(Nat.le_add_left ..).trans_lt hv', hv', (vertexPlace_succ h) ▸
      (Nat.pow_le_pow_right (by decide : 0 < 2) hi.le).trans_lt fit.vertices⟩
  have deq (x : ℕ) : x / l.d^i % l.d = digit l.d x i := rfl
  have peq : min (digit l.d u i) (digit l.d v i) * l.d + max (digit l.d u i) (digit l.d v i) = pairDigit l.d u v i := rfl
  have keep := body.evalNat_protected p z.mem z.reg (lo := 20) (by decide)
  have or0 : orientation l.d u v (i+1) = if i=0 then flip l.d u v i else orientation l.d u v i := by
    by_cases h : i=0 <;> simp [orientation,h]
  have vnext : vertexNo l.d u v (i+1) = if i=0 then vertexNo l.d u v i else
      vertexNo l.d u v i + flip l.d u v i * 2^(i-1) := by
    by_cases h : i=0 <;> simp [vertexNo,Finset.sum_range_succ,h]
  let r := prepare.evalNat p z.mem z.reg
  have kept (j : Reg) (hj : j.val < 30) : r j = z.reg j := prepare.evalNat_protected _ _ _ (by decide) j hj
  have hl : z.reg 28 = u := st.left
  have hr : z.reg 29 = v := st.right
  have prepOK : prepare.safeReadOnly w p z.mem z.reg := by
    simp (disch := decide) only [prepare,Code.block,Code.safeReadOnly,Code.evalNat,sort_safe,sort_eval,
      Function.update_self,Function.update_of_ne,addressOpFits,addressOp,st.place,hl,hr,r3,deq,
      hp,fit.positive,hmin,peq,hpair,and_true]
  have r30 : r 30 = digit l.d u i := by
    simp (disch := decide) only [r,prepare,Code.block,Code.evalNat,sort_eval,Function.update_self,
      Function.update_of_ne,addressOp,st.place,hl,r3,deq]
  have r31 : r 31 = digit l.d v i := by
    simp (disch := decide) only [r,prepare,Code.block,Code.evalNat,sort_eval,Function.update_self,
      Function.update_of_ne,addressOp,st.place,hr,r3,deq]
  have r32 : r 32 = pairDigit l.d u v i := by
    simp (disch := decide) only [r,prepare,Code.block,Code.evalNat,sort_eval,Function.update_self,
      Function.update_of_ne,addressOp,st.place,hl,hr,r3,deq,peq]
  have r34 : r 34 = flip l.d u v i := by
    simp (disch := decide) only [r,prepare,Code.block,Code.evalNat,sort_eval,Function.update_self,
      Function.update_of_ne,addressOp,st.place,hl,hr,r0,r1,r3,deq,flip_eq]
  change (prepare.safeReadOnly w p z.mem z.reg ∧ accumulate.safeReadOnly w p z.mem r) ∧
    Prefix l q (i+1) orig ⟨accumulate.evalNat p z.mem r,z.mem⟩
  have rf : r 24 = kind l.d u v i := (kept _ (by decide)).trans st.flag
  have rr : r 25 = cubeRank l.d u v i := (kept _ (by decide)).trans st.rank
  have ro : r 26 = orientation l.d u v i := (kept _ (by decide)).trans st.orient
  have rv : r 27 = vertexNo l.d u v i := (kept _ (by decide)).trans st.vertex
  have r20 := (kept 20 (by decide)).trans st.axis
  have r21 := (kept 21 (by decide)).trans st.place
  have r22 := (kept 22 (by decide)).trans st.pairPlace
  have r23 := (kept 23 (by decide)).trans st.vertexPlace
  have rr0 := (kept 0 (by decide)).trans r0
  have rr1 := (kept 1 (by decide)).trans r1
  have rr3 := (kept 3 (by decide)).trans r3
  have rr10 := (kept 10 (by decide)).trans r10
  constructor
  · refine ⟨prepOK,?_⟩
    simp (disch := decide) only [accumulate,Code.block,Code.evalNat,Code.safeReadOnly,flag_eval,vertex_eval,
      flag_safe,vertex_safe,addressOp,addressOpFits,Function.update_self,Function.update_of_ne,
      r20,r21,r22,r23,r32,r34,rr,rv,rr0,rr1,rr3,rr10,hterm,hsum,hsq',hplace',hincr,true_and,and_true]
    exact bits
  · obtain ⟨f20,f21,f22,f23,f24,f25,f26,f27,f28,f29⟩ := accumulate_fields p z.mem r
    refine ⟨fun j hj hj' => (keep j (by omega)).trans (st.ready j hj hj'),(keep 9 (by decide)).trans st.key,
      ?_,?_,?_,?_,?_,?_,?_,?_,f28.trans ((kept _ (by decide)).trans st.left),
      f29.trans ((kept _ (by decide)).trans st.right),st.memory⟩
    · simpa only [r20,rr1] using f20
    · simpa only [r21,rr3,pow_succ] using f21
    · simpa only [r22,rr10,pow_succ] using f22
    · rw [r20,rr0,r23] at f23
      by_cases e : i=0
      · simpa [e] using f23
      · simpa only [ite_eq_right e,vertexPlace_succ e,Nat.add_sub_cancel] using f23
    · simpa only [r30,r31,rr0,rf,kind] using f24
    · simpa only [rr,r32,r22,sumRank_succ] using f25
    · rw [r20,rr0,r34,ro] at f26
      exact f26.trans or0.symm
    · rw [r20,rr0,rv,r34,r23] at f27
      exact f27.trans vnext.symm

private theorem start_spec (p : Arg → ℕ) (l : Layout) (q : ℕ) (z : NatState)
    (ready : l.Ready z) (key : z.reg 9 = q) {w : ℕ} (fit : l.Fits w) :
    start.safeReadOnly w p z.mem z.reg ∧ Prefix l q 0 z.mem ⟨start.evalNat p z.mem z.reg,z.mem⟩ := by
  have r0 : z.reg 0 = 0 := ready 0 (by decide) (by decide)
  have r1 : z.reg 1 = 1 := ready 1 (by decide) (by decide)
  have r5 : z.reg 5 = l.Z := ready 5 (by decide) (by decide)
  have hp : 0 < l.Z := pow_pos fit.positive _
  have keep := start.evalNat_protected p z.mem z.reg (lo := 20) (by decide)
  constructor
  · simp (disch := decide) [start,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,r5,hp]
  · refine ⟨fun j hj hj' => (keep j (by omega)).trans (ready j hj hj'), (keep 9 (by decide)).trans key, ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
    all_goals simp (disch := decide) [start,Code.block,Code.evalNat,addressOp,cubeRank,vertexNo,kind,orientation,r0,r1,r5,key]

/-- The completed native scan returns the kind, cube rank, orientation and
vertex number, leaving every shared-memory word intact. -/
theorem run_kernel {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (s : Bank w) (m : Memory w) (q : ℕ) (fit : l.Fits w) (ready : l.Ready (.ofWords s m))
    (key : readings s 9 = q) :
    BoundedRun pub mac kernel s m (start.slots+l.axes*(body.slots+1)+1)
      (Prefix l q l.axes (readings m)) := by
  obtain ⟨safe,out⟩ := start_spec (readings pub) l q (.ofWords s m) ready key fit
  obtain ⟨es,t,hr,hc,hread⟩ := start.runReadOnly pub mac m s safe
  have init : BoundedRun pub mac start s m start.slots (Prefix l q 0 (readings m)) :=
    ⟨es,t,m,hr,hc,by change Prefix l q 0 _ ⟨readings t,readings m⟩; rw [hread]; exact out⟩
  have step (i : ℕ) (hi : i < l.axes) (u : Bank w) (mu : Memory w) (st : Prefix l q i (readings m) (.ofWords u mu)) :
      BoundedRun pub mac body u mu body.slots (Prefix l q (i+1) (readings m)) := by
    obtain ⟨fits,hout⟩ := body_spec (readings pub) l q i (readings m) (.ofWords u mu) st fit hi
    obtain ⟨fs,y,run,hcap,hy⟩ := body.runReadOnly pub mac mu u fits
    exact ⟨fs,y,mu,run,hcap,by change Prefix l q (i+1) _ ⟨readings y,readings mu⟩; rw [hy]; exact hout⟩
  have loop (u : Bank w) (mu : Memory w) (st : Prefix l q 0 (readings m) (.ofWords u mu)) :=
    run_counted_loop pub mac 20 4 body l.axes body.slots (fun i => Prefix l q i (readings m))
      (fun _ _ h => ⟨h.axis,h.ready 4 (by decide) (by decide)⟩) step 0 (Nat.zero_le _) u mu st
  simpa only [kernel, Nat.sub_zero, Nat.add_assoc] using init.seq loop

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryGuardedFrame

/-! # Wiring the physical profile reservation into the public history frame

The active profile fields use their child-major ordinals. The trailing reservation is checked
for zero in the same shared gate program as the original validity flag. Every selected output
bit refers directly to its original gate result.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork ParseBatchVerifier
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve : ℕ}

private def inputPin (order : S ≃ Fin active) (fit : active ≤ reserve) : σ ⊕ S → σ ⊕ Fin reserve :=
  Sum.elim Sum.inl (fun j => .inr ((order j).castLE fit))

private def padPos (fit : active ≤ reserve) (j : Fin (reserve-active)) : Fin reserve := ⟨active+j.val,by omega⟩

private def padCheck (fit : active ≤ reserve) : Expr ((σ ⊕ Fin reserve) ⊕ (V ⊕ Unit)) :=
  .and (.input (.inr (.inr ()))) (every fun j : Fin (reserve-active) => .not (.input (.inl (.inr (padPos fit j)))))

private noncomputable def padPost (fit : active ≤ reserve) : Frame ((σ ⊕ Fin reserve) ⊕ (V ⊕ Unit)) (V ⊕ Unit) :=
  (((Frame.initial id).step (fun _ : Unit => padCheck fit)).withInput).select
    (Sum.elim (fun i => .inl (.inr (.inl i))) Sum.inr)

/-- A gate list taking the copied physical bits, retaining all live outputs and testing the
unused tail of the public profile array exactly once. -/
noncomputable def paddedFrame (f : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fit : active ≤ reserve) : Frame (σ ⊕ Fin reserve) (V ⊕ Unit) :=
  (padPost fit).subst (f.subst (Frame.initial (inputPin order fit))).withInput

private theorem wired (order : S ≃ Fin active) (fit : active ≤ reserve)
    (x : σ → Bool) (word : Fin reserve → Bool) :
    (Frame.initial (inputPin order fit)).eval (Sum.elim x word) = Sum.elim x (readProfile order fit word) := by
  funext j; cases j <;> simp [inputPin,readProfile]

/-- Original output bits are read at the exact physical profile assignment. -/
theorem paddedFrame_state (f : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fit : active ≤ reserve) (x : σ → Bool) (word : Fin reserve → Bool) (i : V) :
    (paddedFrame f order fit).eval (Sum.elim x word) (.inl i) =
      f.eval (Sum.elim x (readProfile order fit word)) (.inl i) := by
  simp [paddedFrame,padPost,wired]

/-- The gate guard rejects each malformed active assignment and every nonzero tail bit. -/
theorem paddedFrame_valid (f : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fit : active ≤ reserve) (x : σ → Bool) (word : Fin reserve → Bool) :
    (paddedFrame f order fit).eval (Sum.elim x word) (.inr ()) = true ↔
      validProfile order fit (fun g => f.eval (Sum.elim x g) (.inr ()) = true) word := by
  let u := (f.subst (Frame.initial (inputPin order fit))).withInput.eval (Sum.elim x word)
  have hi : (Frame.initial (id : ((σ ⊕ Fin reserve) ⊕ (V ⊕ Unit)) → _)).eval u = u := funext (Frame.initial_eval id u)
  rw [paddedFrame,Frame.subst_eval]
  change (padPost fit).eval u (.inr ()) = true ↔ _
  simp only [padPost,Frame.select_eval,Sum.elim_inr,Frame.withInput_eval_inr,Frame.step_eval,hi,padCheck,
    StatementCircuit.Expr.eval,Bool.and_eq_true,every_eval,Bool.not_eq_true',validProfile]
  have original : u (.inr (.inr ())) = f.eval (Sum.elim x (readProfile order fit word)) (.inr ()) := by simp [u,wired]
  rw [original]
  apply and_congr_right; intro _
  have bit (j : Fin (reserve-active)) : u (.inl (.inr (padPos fit j))) = word (padPos fit j) := by simp [u]
  simp only [bit]
  refine ⟨fun h i hi => ?_,fun h j => h _ (by dsimp [padPos]; omega)⟩
  have eq : padPos fit (⟨i.val-active,by have := i.isLt; omega⟩ : Fin (reserve-active)) = i := Fin.ext (by dsimp [padPos]; omega)
  simpa only [eq] using h (⟨i.val-active,by have := i.isLt; omega⟩ : Fin (reserve-active))

/-- Only the padding checks and one final conjunction are added to the shared frame. -/
theorem paddedFrame_size (f : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve) :
    (paddedFrame f order fit).size ≤ f.size + 3*(reserve-active)+3 := by
  have hv := every_size (fun j : Fin (reserve-active) =>
    (StatementCircuit.Expr.not (.input (.inl (.inr (padPos fit j)))) : Expr ((σ ⊕ Fin reserve) ⊕ (V ⊕ Unit)))) 2 (fun _ => le_rfl)
  have check : (padCheck (σ := σ) (V := V) fit).size ≤ 3*(reserve-active)+3 := by
    simp only [padCheck,StatementCircuit.Expr.size]; omega
  have h := Frame.step_size_le (Frame.initial (id : ((σ ⊕ Fin reserve) ⊕ (V ⊕ Unit)) → _))
    (fun _ : Unit => padCheck fit) _ (fun _ => check)
  simp only [Frame.initial_size,zero_add,Fintype.card_unit,one_mul] at h
  simpa only [paddedFrame,padPost,Frame.subst_size,Frame.withInput_size,Frame.select_size,Frame.initial_size,
    Nat.zero_add,Nat.add_assoc] using Nat.add_le_add_left h f.size

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedPrepare

/-! # Preparing and classifying a physical row candidate

These fixed native fragments return stable packet or endpoint addresses together
with the mathematical validity bit for the local counter. The row loop can
branch directly on register 40 and hand the prepared addresses to its callback.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube Cube.Physical.Owned

/-- Decode the row counter, compute its global packet address, and test its
other-coordinate symbol digits. -/
def packetCandidate (n : ℕ) : Code := .seq preparePacket (packetFilter n)

/-- Prepare both endpoint addresses and test whether the pair is a singleton. -/
def singleCandidate (n : ℕ) : Code := .seq prepareSingle (singleFilter n)

/-- Exact opcode count for a complete packet candidate. -/
theorem packetCandidate_slots (n : ℕ) : (packetCandidate n).slots = 6*n+19 := by
  change 18+(packetFilter n).slots = _
  rw [packetFilter_slots]
  omega

/-- Exact opcode count for a complete singleton candidate. -/
theorem singleCandidate_slots (n : ℕ) : (singleCandidate n).slots = 6*n+17 := by
  change 14+(singleFilter n).slots = _
  rw [singleFilter_slots]
  omega

/-- Packet preparation and classification have a unique native execution. -/
theorem packetCandidate_deterministic (n : ℕ) : (packetCandidate n).deterministic = true := by
  change (true && (packetFilter n).deterministic) = true
  simp [packetFilter_deterministic]

/-- Singleton preparation and classification have a unique native execution. -/
theorem singleCandidate_deterministic (n : ℕ) : (singleCandidate n).deterministic = true := by
  change (true && (singleFilter n).deterministic) = true
  simp [singleFilter_deterministic]

/-- Both halves of the packet fragment reserve the low registers for the row loop. -/
theorem packetCandidate_protects (n : ℕ) : (packetCandidate n).protects 24 = true := by
  change (true && (packetFilter n).protects 24) = true
  simp [packetFilter_protects n (by decide : 24 ≤ 29)]

/-- Both halves of the singleton fragment reserve the low registers for the row loop. -/
theorem singleCandidate_protects (n : ℕ) : (singleCandidate n).protects 24 = true := by
  change (true && (singleFilter n).protects 24) = true
  simp [singleFilter_protects n (by decide : 24 ≤ 29)]

/-- The native packet fragment returns the actual validity bit, packet-bank
address, orientation, and stable numeric index. On a passing candidate,
`trialPacketIndex_eq` identifies this index with that of the physical packet. -/
theorem packetCandidate_run {n d blocks w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (pair : Symbols d)
    (t : Fin (packetTrials n d blocks)) {stride base : ℕ}
    (r0 : readings r 0 = 0) (r1 : readings r 1 = 1) (r2 : readings r 2 = 2)
    (r10 : readings r 10 = d) (r11 : readings r 11 = d*d)
    (r12 : readings r 12 = (d*d)^i.val) (r13 : readings r 13 = blocks)
    (r14 : readings r 14 = pair.val.1.val) (r15 : readings r 15 = pair.val.2.val)
    (r16 : readings r 16 = stride) (r17 : readings r 17 = base) (r18 : readings r 18 = t.val)
    (hs : 0 < stride)
    (bound : base + trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val t.val * stride < 2^w) :
    BoundedRun pub macros (packetCandidate n) r m (6*n+19) (fun z =>
      let k := trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val t.val
      z.reg 24 = base + k*stride ∧ z.reg 25 = t.val/blocks%2 ∧ z.reg 26 = k ∧
      z.reg 40 = (if packetTrialValid t then 1 else 0) ∧
      (∀ j : Reg, j.val < 24 → z.reg j = readings r j) ∧ z.mem = readings m) := by
  have hd : 0 < d := Nat.zero_lt_of_lt pair.val.1.isLt
  have hb : 0 < blocks := by
    by_contra! h
    have hz : blocks = 0 := by omega
    have ht := t.isLt
    simp [packetTrials,hz] at ht
  have prep := preparePacket_run pub macros r m r2 r10 r11 r12 r13 r14 r15 r16 r17 r18
    (pow_pos (Nat.mul_pos hd hd) _) hb hs bound
  unfold packetCandidate
  rw [show 6*n+19 = 18+(6*n+1) by omega]
  apply prep.seq
  rintro u mu ⟨h24,h25,h26,h29,keep,hm⟩
  have run := packetFilter_run pub macros u mu n ((keep 0 (by decide)).trans r0)
    ((keep 1 (by decide)).trans r1) ((keep 10 (by decide)).trans r10)
    ((keep 11 (by decide)).trans r11) h29 hd
  apply run.mono le_rfl
  rintro z ⟨h40,stable,mem⟩
  refine ⟨(stable 24 (by decide)).trans h24, (stable 25 (by decide)).trans h25,
    (stable 26 (by decide)).trans h26, ?_,fun j hj => (stable j (by omega)).trans (keep j hj),mem.trans hm⟩
  simpa only [strictDigits_iff_trial t] using h40

/-- The singleton fragment returns the true whole endpoint label codes and
the exact validity bit for the ordered row. It preserves the low loop registers
and all shared memory, on accepted and rejected candidates alike. -/
theorem singleCandidate_run {n d w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (a b : Fin d)
    (t : Fin (singlePairTrials n d))
    (r0 : readings r 0 = 0) (r1 : readings r 1 = 1) (r10 : readings r 10 = d)
    (r11 : readings r 11 = d^n) (r12 : readings r 12 = d^i.val)
    (r14 : readings r 14 = a.val) (r15 : readings r 15 = b.val) (r18 : readings r 18 = t.val)
    (srcFit : (finFunctionFinEquiv (singleOrderedPairs i a b t).val.1).val < 2^w)
    (dstFit : (finFunctionFinEquiv (singleOrderedPairs i a b t).val.2).val < 2^w) :
    BoundedRun pub macros (singleCandidate n) r m (6*n+17) (fun z =>
      let p := (singleOrderedPairs i a b t).val
      z.reg 24 = (finFunctionFinEquiv p.1).val ∧ z.reg 25 = (finFunctionFinEquiv p.2).val ∧
      z.reg 40 = (if singleTrialValid i a b t then 1 else 0) ∧
      (∀ j : Reg, j.val < 24 → z.reg j = readings r j) ∧ z.mem = readings m) := by
  have hd : 0 < d := Nat.zero_lt_of_lt a.isLt
  obtain ⟨src,dst⟩ := singleEndpointCodes i a b t
  have prep := prepareSingle_run pub macros r m r10 r11 r12 r14 r15 r18 (pow_pos hd _) (pow_pos hd _)
    (src ▸ srcFit) (dst ▸ dstFit)
  unfold singleCandidate
  rw [show 6*n+17 = 14+(6*n+3) by omega]
  apply prep.seq
  rintro u mu ⟨h24,h25,h29,h30,keep,hm⟩
  have run := singleFilter_run pub macros u mu n ((keep 0 (by decide)).trans r0)
    ((keep 1 (by decide)).trans r1) ((keep 10 (by decide)).trans r10)
    ((keep 14 (by decide)).trans r14) ((keep 15 (by decide)).trans r15) h29 h30 hd
  apply run.mono le_rfl
  rintro z ⟨h40,stable,mem⟩
  refine ⟨(stable 24 (by decide)).trans (h24.trans src.symm),
    (stable 25 (by decide)).trans (h25.trans dst.symm), ?_,
    fun j hj => (stable j (by omega)).trans (keep j hj),mem.trans hm⟩
  simpa only [commonDigits_iff_trial i a b t] using h40

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterImage

/-! # Exact image of a packet scatter with its two routed input streams -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

/-- The actual expected bit and the way it reaches its packet slot. -/
inductive Position
  | selector (bit : Bool) | crossing (bit : Bool) | localBit (bit : Bool) | unused

/-- Routed bits carry no local choice. -/
def Position.digit : Position → Digit
  | .selector _ => .selector | .crossing _ => .crossing | .localBit b => .privateBit b | .unused => .unused

/-- Unused reservations have no specified value and retain their incoming word. -/
def Position.value : Position → Option Bool
  | .selector b | .crossing b | .localBit b => some b | .unused => none

/-- The two routed read cursors and the consecutive destination cursor. -/
structure Cursor where
  /-- Address of the next common selector bit. -/
  selector : ℕ
  /-- Address of the next crossing bit after the selector prefix. -/
  crossing : ℕ
  /-- Address of the next reserved word in this packet or singleton block. -/
  dest : ℕ

/-- Each source advances exactly on positions supplied by its corresponding stream. -/
def Cursor.next (c : Cursor) (p : Position) : Cursor :=
  ⟨match p with | .selector _ => c.selector+1 | _ => c.selector,
   match p with | .crossing _ => c.crossing+1 | _ => c.crossing, c.dest+1⟩

/-- The entry ABI of the per-digit scatter. -/
def Cursor.loaded {w : ℕ} (c : Cursor) (s : Bank w) : Prop :=
  s 36 = word w c.selector ∧ s 37 = word w c.crossing ∧ s 38 = word w c.dest ∧ s 59 = 1

/-- Resident, addressable source and a separated packet-bank destination. -/
def Position.ready {w : ℕ} (p : Position) (src : Set ℕ) (c : Cursor) (m : Memory w) : Prop :=
  c.dest ∉ src ∧ c.dest < 2^w ∧ match p with
    | .selector b => c.selector ∈ src ∧ c.selector < 2^w ∧ m c.selector = wordBit w b
    | .crossing b => c.crossing ∈ src ∧ c.crossing < 2^w ∧ m c.crossing = wordBit w b
    | _ => True

/-- The write at a single reserved packet position. -/
def Position.write {w : ℕ} (p : Position) (dst : ℕ) (m : Memory w) : Memory w :=
  match p.value with | some b => Function.update m dst (wordBit w b) | none => m

private theorem ready_congr {w : ℕ} {src : Set ℕ} {c : Cursor} {p : Position} {m m' : Memory w}
    (h : ∀ x ∈ src, m' x = m x) (hp : p.ready src c m) : p.ready src c m' := by
  cases p with
  | selector b | crossing b =>
    obtain ⟨d,e,f,g,i⟩ := hp
    exact ⟨d,e,f,g,(h _ f).trans i⟩
  | localBit _ | unused => exact hp

private theorem writes_outside {w : ℕ} (p : Position) (m : Memory w) {dst x : ℕ} (h : x ≠ dst) :
    p.write dst m x = m x := by
  cases p <;> simp [Position.write,Position.value,Function.update_of_ne h]

/-- Exact word, cursor and register effects of one instruction group. -/
theorem digit_image {w : ℕ} (p : Position) (src : Set ℕ) (c : Cursor) (s : Bank w) (m : Memory w)
    (hc : c.loaded s) (hp : p.ready src c m) :
    let e := p.digit.step s m
    (c.next p).loaded e.bank ∧ e.mem = p.write c.dest m ∧
      ∀ j : Reg, j ∉ ([36,37,38,60] : List Reg) → e.bank j = s j := by
  obtain ⟨h36,h37,h38,h59⟩ := hc
  obtain ⟨_,hd,hr⟩ := hp
  have succWord (a : ℕ) : word w a + 1 = word w (a+1) := (word_add w a 1).symm
  cases p with
  | selector b | crossing b =>
    obtain ⟨_,ha,hb⟩ := hr
    simp (config := {decide := true}) [Position.digit,Digit.step,Digit.mode,Mode.code,copyDigit,
      Code.block,effect,Cursor.next,Cursor.loaded,Position.write,Position.value,
      BinaryOp.eval,Function.update,h36,h37,h38,h59,succWord,-word_add,word_val _ _ hd,
      word_val _ _ ha,hb]
    intro j h36' h37' h38' h60'
    simp [h36',h37',h38',h60']
  | localBit b =>
    cases b <;>
      simp (config := {decide := true}) [Position.digit,Digit.step,Digit.mode,Mode.code,writeLocal,
        Code.block,effect,Cursor.next,Cursor.loaded,Position.write,Position.value,wordBit,
        BinaryOp.eval,Function.update,h36,h37,h38,h59,succWord,-word_add,word_val _ _ hd] <;>
      intro j h36' h37' h38' h60' <;> simp [h38',h60']
  | unused =>
    simp (config := {decide := true}) [Position.digit,Digit.step,Digit.mode,Mode.code,effect,
      Cursor.next,Cursor.loaded,Position.write,Position.value,BinaryOp.eval,Function.update,
      h36,h37,h38,h59,succWord,-word_add]
    intro j h36' h37' h38' h60'
    simp [h38']

/-- Prescribed routed words and separation for every position in chronological order. -/
def Prepared {w : ℕ} (src : Set ℕ) : List Position → Cursor → Memory w → Prop
  | [],_,_ => True
  | p::ps,c,m => p.ready src c m ∧ Prepared src ps (c.next p) m

/-- A prepared scatter depends only on the contents of its routed source addresses. -/
theorem prepared_congr {w : ℕ} {src : Set ℕ} (ps : List Position) (c : Cursor)
    (m m' : Memory w) (h : ∀ x ∈ src, m' x = m x) (hp : Prepared src ps c m) : Prepared src ps c m' := by
  induction ps generalizing c with
  | nil => trivial
  | cons p ps ih => exact ⟨ready_congr h hp.1, ih _ hp.2⟩

/-- Mathematical writes to the destination bank in native order. -/
def image {w : ℕ} : List Position → ℕ → Memory w → Memory w
  | [],_,m => m
  | p::ps,dst,m => image ps (dst+1) (p.write dst m)

/-- Final routed cursor values after the listed positions. -/
def advance : List Position → Cursor → Cursor
  | [],c => c
  | p::ps,c => advance ps (c.next p)

/-- The entire returned packet bank is the mathematical image; all scratch-free registers
retain their values for the surrounding owned-row scan. -/
theorem result_image {w : ℕ} (src : Set ℕ) (ps : List Position) (c : Cursor) (s : Bank w)
    (m : Memory w) (hc : c.loaded s) (hp : Prepared src ps c m) :
    let e := result (ps.map Position.digit) s m
    (advance ps c).loaded e.bank ∧ e.mem = image ps c.dest m ∧
      ∀ j : Reg, j ∉ ([36,37,38,60] : List Reg) → e.bank j = s j := by
  induction ps generalizing c s m with
  | nil => exact ⟨hc,rfl,fun _ _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨hc',hm,hr⟩ := digit_image p src c s m hc hp.1
    have same (x : ℕ) (hx : x ∈ src) : (p.digit.step s m).mem x = m x := by
      rw [hm]
      exact writes_outside p m (by intro h; exact hp.1.1 (h ▸ hx))
    obtain ⟨endc,endm,endr⟩ := ih _ _ _ hc' (prepared_congr ps _ _ _ same hp.2)
    exact ⟨endc,by simpa only [List.map_cons,result,image,Cursor.next,hm] using endm,
      fun j hj => (endr j hj).trans (hr j hj)⟩

/-- An address outside the packet reservation retains its original contents. -/
theorem image_outside {w : ℕ} (ps : List Position) (dst : ℕ) (m : Memory w) {a : ℕ}
    (ha : a < dst ∨ dst+ps.length ≤ a) : image ps dst m a = m a := by
  induction ps generalizing dst m with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.length_cons] at ha
    exact (ih (dst+1) _ (by omega)).trans (writes_outside p m (by omega))

/-- The image of a prepared scatter leaves every word of the routed source region in place. -/
theorem Prepared.image_source {w : ℕ} {src : Set ℕ} {ps : List Position} {c : Cursor} {m : Memory w}
    (hp : Prepared src ps c m) {a : ℕ} (ha : a ∈ src) : image ps c.dest m a = m a := by
  induction ps generalizing c m with
  | nil => rfl
  | cons p ps ih =>
    have kept (j : ℕ) (hj : j ∈ src) : p.write c.dest m j = m j :=
      writes_outside p m (by intro eqn; exact hp.1.1 (eqn ▸ hj))
    have ready := prepared_congr ps (c.next p) m (p.write c.dest m) kept hp.2
    exact (ih (c := c.next p) ready).trans (kept a ha)

/-- Split a single prepared sequence at its prefix, taking the actual prefix writes and cursor
advances into account in the preparation of the remaining positions. -/
theorem Prepared.split {w : ℕ} {src : Set ℕ} {ps qs : List Position} {c : Cursor} {m : Memory w}
    (hp : Prepared src (ps ++ qs) c m) :
    Prepared src ps c m ∧ Prepared src qs (advance ps c) (image ps c.dest m) := by
  have orig : Prepared src ps c m ∧ Prepared src qs (advance ps c) m := by
    induction ps generalizing c with
    | nil => exact ⟨trivial,hp⟩
    | cons p ps ih =>
      obtain ⟨pre,tail⟩ := ih (c := c.next p) hp.2
      exact ⟨⟨hp.1,pre⟩,tail⟩
  exact ⟨orig.1,prepared_congr qs _ _ _ (fun _ ha => orig.1.image_source ha) orig.2⟩

/-- Every used slot contains its prescribed bit at its native word address. -/
theorem image_at {w : ℕ} (ps : List Position) (dst : ℕ) (m : Memory w) (k : Fin ps.length)
    {b : Bool} (hb : ps[k].value = some b) : image ps dst m (dst+k.val) = wordBit w b := by
  induction ps generalizing dst m with
  | nil => exact Fin.elim0 k
  | cons p ps ih =>
    refine Fin.cases ?_ (fun j => ?_) k hb
    · intro h
      have e : p.value = some b := h
      rw [image,image_outside _ _ _ (Or.inl (by simp)),Position.write,e]
      simp
    · intro h
      have e := ih (dst+1) (p.write dst m) j h
      simpa [image,Nat.add_assoc,Nat.add_comm 1] using e

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISANativeTags

/-! # Recognizing native opcode tables of parametrized assembly fragments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Syntactic test for a program containing only native tags, allowing both alternatives of
a binary guess and excluding the separate sign and private-call tags. -/
def Code.nativeOnly : Code → Bool
  | .call .. | .sign .. => false
  | .seq a b | .choose a b | .ifLt _ _ a b | .ifEq _ _ a b => a.nativeOnly && b.nativeOnly
  | .whileLt _ _ a => a.nativeOnly
  | _ => true

/-- Every unsigned choice-free program consists of native tags. -/
theorem Code.nativeOnly_of_unsigned (c : Code) (h : c.unsigned = true) : c.nativeOnly = true := by
  induction c <;> simp_all [Code.unsigned,Code.nativeOnly,Bool.and_eq_true]

private theorem emit_tag (c : Code) (ok : c.nativeOnly = true) {p : ℕ} (lab : ℕ → Fin p) (pc a b : ℕ) :
    (c.emit lab pc a b).2 = .native := by
  induction c generalizing a b with
  | seq l r ih ih' | ifEq _ _ l r ih ih' | ifLt _ _ l r ih ih' | choose l r ih ih' =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
    simp only [Code.emit]
    repeat' split
    all_goals first | rfl | exact ih hl .. | exact ih' hr ..
  | whileLt _ _ body ih =>
    simp only [Code.emit]
    split
    · rfl
    · exact ih ok ..
  | _ => first | rfl | contradiction

/-- Every emitted PC, including the fall-through halt, has the ordinary native tag. -/
theorem Code.program_tag_native (c : Code) (ok : c.nativeOnly = true) (pc : Fin (c.slots+1)) :
    c.program.tag pc = .native := by
  change (c.row pc).2 = _
  rw [Code.row]
  split
  · exact emit_tag c ok ..
  · rfl

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISARowAccumSingleton

/-! # Counting singleton cut bits from the two packed endpoint labels

Repeated quotient and remainder by the alphabet size give the endpoint
symbols in coordinate order. A singleton contributes one bit in precisely
those directions in which the two symbols differ.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RowAccum

open RoutingISA VPVNP.BurstRAM Physical

/-- Crossing bit determined by the two radix digits at a candidate cut. -/
def unequalDigit (d x y i : ℕ) : ℕ :=
  if x / d^i % d = y / d^i % d then 0 else 1

/-- The native digit comparison gives the physical crossing bit for the actual endpoint labels. -/
theorem unequalDigit_crossCount {n d blocks h K : ℕ} (b s : ℕ)
    (select : Packet n d blocks → Selector n K h) (z : SingleSlot n d blocks (h*b)) (j : Fin (n+1)) :
    unequalDigit d (finFunctionFinEquiv z.1.val.1).val (finFunctionFinEquiv z.1.val.2).val j =
      crossCount b s select (.inr z) j := by
  have digit (u : Label (n+1) d) : (finFunctionFinEquiv u).val / d^j.val % d = (u j).val :=
    congrArg (fun v : Label (n+1) d => (v j).val) (finFunctionFinEquiv.symm_apply_apply u)
  rw [unequalDigit,digit z.1.val.1,digit z.1.val.2]
  by_cases eq : z.1.val.1 j = z.1.val.2 j <;> simp [crossCount,eq,Fin.val_inj]

/-- Image after the singleton has updated the first `i` candidate cuts. -/
def singleImage (original : ℕ → ℕ) (base d x y i a : ℕ) : ℕ :=
  original a + if base ≤ a ∧ a < base+i then unequalDigit d x y (a-base) else 0

private theorem singleImage_succ (old : ℕ → ℕ) (base d x y i : ℕ) :
    Function.update (singleImage old base d x y i) (base+i)
      (singleImage old base d x y i (base+i) + unequalDigit d x y i) =
    singleImage old base d x y (i+1) := by
  funext a
  by_cases eq : a = base+i
  · subst a
    simp [singleImage]
  · rw [Function.update_of_ne eq]
    have same : (base ≤ a ∧ a < base+i) ↔ (base ≤ a ∧ a < base+(i+1)) := by omega
    simp only [singleImage,same]

/-- The final memory word for cut `j` contains exactly the physical singleton contribution. -/
theorem singleImage_crossCount {n d blocks h K : ℕ} (old : ℕ → ℕ) (base b s : ℕ)
    (select : Packet n d blocks → Selector n K h) (z : SingleSlot n d blocks (h*b)) (j : Fin (n+1)) :
    singleImage old base d (finFunctionFinEquiv z.1.val.1) (finFunctionFinEquiv z.1.val.2)
        (n+1) (base+j) = old (base+j) + crossCount b s select (.inr z) j := by
  rw [singleImage, ite_eq_left (by have := j.isLt; omega), Nat.add_sub_cancel_left,
    unequalDigit_crossCount b s select z j]

/-- Registers 45–47 hold the row base, dimension and radix. Registers 51,52 are
successive quotients of the input labels. -/
def singleStep : RoutingISA.Code := .block [
  .binary .mod 53 51 47, .binary .mod 54 52 47,
  .ifEq 53 54 (.constant 54 0) (.copy 54 55),
  .binary .add 53 45 50, .load 56 53, .binary .add 56 56 54, .store 53 56,
  .binary .div 51 51 47, .binary .div 52 52 47, .binary .add 50 50 55]

/-- Tally all singleton cuts, taking the ordered packed labels from registers 24 and 25. -/
def singleLoop : RoutingISA.Code := .seq (.block [.constant 50 0,.constant 55 1,.copy 51 24,.copy 52 25])
  (.whileLt 50 46 singleStep)

private def singleReady (base dim d : ℕ) (z : NatState) : Prop :=
  z.reg 45 = base ∧ z.reg 46 = dim ∧ z.reg 47 = d

private theorem singleReady_keep {base dim d : ℕ} {z : NatState} {c : RoutingISA.Code}
    (hz : singleReady base dim d z) (hc : c.protects 50 = true) (env : Arg → ℕ) :
    singleReady base dim d (c.fixedEval env z) :=
  ⟨(c.fixedEval_protected env z hc 45 (by decide)).trans hz.1,
    (c.fixedEval_protected env z hc 46 (by decide)).trans hz.2.1,
    (c.fixedEval_protected env z hc 47 (by decide)).trans hz.2.2⟩

/-- Each scanned coordinate takes boundedly many physical instructions. The final
image adds one bit exactly on the differing coordinates and preserves every other word. -/
theorem singleLoop_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (base dim d x y : ℕ)
    (rb : (r 45).val = base) (rdim : (r 46).val = dim) (rd : (r 47).val = d)
    (rx : (r 24).val = x) (ry : (r 25).val = y)
    (hd : 0 < d) (room : base+dim ≤ 2^w)
    (fit : ∀ j < dim, readings m (base+j) + unequalDigit d x y j < 2^w) :
    BoundedRun pub macros singleLoop r m (13*dim+5) (fun z =>
      z.mem = singleImage (readings m) base d x y dim) := by
  let image := singleImage (readings m) base d x y
  let P i z := singleReady base dim d z ∧ z.reg 50 = i ∧ z.reg 55 = 1 ∧
    z.reg 51 = x / d^i ∧ z.reg 52 = y / d^i ∧ z.mem = image i
  have oneFit : 1 < 2^w := (Nat.succ_le_of_lt hd).trans_lt (rd ▸ (r 47).isLt)
  have regs i z (hz : P i z) : z.reg 50 = i ∧ z.reg 46 = dim := ⟨hz.2.1,hz.1.2.1⟩
  have step (i : ℕ) (hi : i < dim) (t : Bank w) (mt : Memory w) (hp : P i (.ofWords t mt)) :
      BoundedRun pub macros singleStep t mt 12 (P (i+1)) := by
    let z := NatState.ofWords t mt
    have hz : singleReady base dim d z := hp.1
    obtain ⟨b,_,rad⟩ := hz
    have idx : z.reg 50 = i := hp.2.1
    have one : z.reg 55 = 1 := hp.2.2.1
    have xq : z.reg 51 = x / d^i := hp.2.2.2.1
    have yq : z.reg 52 = y / d^i := hp.2.2.2.2.1
    have mem : z.mem = image i := hp.2.2.2.2.2
    have old : z.mem (base+i) = readings m (base+i) := by simp [mem,image,singleImage]
    have room' : base+i < 2^w := by omega
    have inc : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt (rdim ▸ (r 46).isLt)
    have safe : singleStep.fixedSafe w (readings pub) z := by
      have cap := fit i hi
      by_cases eq : x / d^i % d = y / d^i % d <;>
        simp [unequalDigit,eq] at cap <;>
        simp (config := {decide := true}) [singleStep,RoutingISA.Code.block,RoutingISA.Code.fixedSafe,
          RoutingISA.Code.fixedEval,RoutingISA.Code.safeReadOnly,RoutingISA.Code.evalNat,addressOpFits,
          addressOp,b,rad,idx,one,xq,yq,eq,old,cap,room',inc,hd]
    apply (singleStep.runFixed pub macros t mt safe).mono (by decide)
    rintro u rfl
    change P (i+1) (singleStep.fixedEval (readings pub) z)
    refine ⟨singleReady_keep hp.1 (by decide) _,?_⟩
    have endmem := singleImage_succ (readings m) base d x y i
    change Function.update (image i) (base+i) (image i (base+i) + unequalDigit d x y i) = image (i+1) at endmem
    rw [← mem] at endmem
    by_cases eq : x / d^i % d = y / d^i % d <;>
      simp (config := {decide := true}) [singleStep, RoutingISA.Code.block, RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,addressOp,rad,b,one,idx,xq,yq,eq,Nat.div_div_eq_div_mul,pow_succ] <;>
      simpa [unequalDigit,eq] using endmem
  let init := RoutingISA.Code.block [.constant 50 0,.constant 55 1,.copy 51 24,.copy 52 25]
  have ready : singleReady base dim d (.ofWords r m) := ⟨rb,rdim,rd⟩
  have run := (init.runFixed pub macros r m (by
    simp [init,RoutingISA.Code.block,RoutingISA.Code.fixedSafe,RoutingISA.Code.safeReadOnly,oneFit])).seq
    (b := .whileLt 50 46 singleStep) (t := (dim-0)*(12+1)+1) (Q := P dim)
    (fun t mt eq => run_counted_loop pub macros 50 46 singleStep dim 12 P regs step 0 (by omega) t mt (by
      rw [eq]
      refine ⟨singleReady_keep ready (by decide) _,?_⟩
      simp (config := {decide := true}) [init,RoutingISA.Code.block,RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,NatState.ofWords,readings,rx,ry]
      funext a
      simp [image,singleImage]))
  exact run.mono (by change 4+(dim-0)*(12+1)+1 ≤ _; omega) fun _ hz => hz.2.2.2.2.2

end Cube.RowAccum

end BorderVNP
end Computability
end OAI

end
