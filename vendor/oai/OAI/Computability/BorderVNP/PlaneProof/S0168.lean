module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0122
public import OAI.Computability.BorderVNP.PlaneProof.S0159
public import OAI.Computability.BorderVNP.PlaneProof.S0084
public import OAI.Computability.BorderVNP.PlaneProof.S0158
public import OAI.Computability.BorderVNP.PlaneProof.S0098
public import Mathlib.Data.Finset.Sort
public import OAI.Computability.BorderVNP.PlaneProof.S0102
public import OAI.Computability.BorderVNP.PlaneProof.S0156
public import OAI.Computability.BorderVNP.PlaneProof.S0114
public import OAI.Computability.BorderVNP.PlaneProof.S0053
public import OAI.Computability.BorderVNP.PlaneProof.S0076
public import OAI.Computability.BorderVNP.PlaneProof.S0148
public import OAI.Computability.BorderVNP.PlaneProof.S0130
public import OAI.Computability.BorderVNP.PlaneProof.S0108

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedPacketFrame

/-! # Routed cursors survive local packet address preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM DiagonalResidueRAM

/-- The native filter is unsigned and never assigns either routed source cursor. -/
theorem packetFilter_frame (n : ℕ) :
    (packetFilter n).unsigned = true ∧ (packetFilter n).keeps 36 = true ∧ (packetFilter n).keeps 37 = true := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (true && ((packetFilter n).unsigned && true)) = true ∧
      (true && ((packetFilter n).keeps 36 && true)) = true ∧ (true && ((packetFilter n).keeps 37 && true)) = true
    simpa only [Bool.true_and,Bool.and_true] using ih

/-- A complete packet candidate contributes no private bits or signs and
retains the two shared stream cursors. -/
theorem packetCandidate_frame (n : ℕ) :
    (packetCandidate n).unsigned = true ∧ (packetCandidate n).keeps 36 = true ∧
      (packetCandidate n).keeps 37 = true := by
  change (true && (packetFilter n).unsigned) = true ∧
    (true && (packetFilter n).keeps 36) = true ∧ (true && (packetFilter n).keeps 37) = true
  simpa only [Bool.true_and] using packetFilter_frame n

/-- Refine the bounded physical candidate with its exact trace bits and the
two routed cursors, including on invalid digit trials. -/
theorem packetCandidate_traced {w n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r : Bank w} {m : Memory w} {cost : ℕ} {post : NatState → Prop}
    (run : BoundedRun pub mac (packetCandidate n) r m cost post) :
    TraceRun pub mac (packetCandidate n) r m [] cost
      (fun t mt => post (.ofWords t mt) ∧ t 36 = r 36 ∧ t 37 = r 37) := by
  obtain ⟨unsigned,k36,k37⟩ := packetCandidate_frame n
  obtain ⟨es,t,mt,path,tr,cap,hp⟩ := traceRun_unsigned run unsigned
  exact ⟨es,t,mt,path,tr,cap,hp,path.keepsReg k36,path.keepsReg k37⟩

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedSingleFrame

/-! # Routed cursors through the singleton address and validity test -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

/-- Even an unsuccessful label trial consumes no private choices and preserves both routed
stream cursors. The validity scan only examines the other-coordinate digits. -/
theorem singleCandidate_frame (n : ℕ) :
    (singleCandidate n).unsigned = true ∧ (singleCandidate n).keeps 36 = true ∧
      (singleCandidate n).keeps 37 = true := by
  induction n with
  | zero => decide
  | succ n ih => exact ih

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISASingleTallyFamily

/-! # Native local tallies for a whole accepted singleton interval

One classified ordered label pair supplies its two packed endpoint words.
Only that pair's occupied interval is traversed. Each offset executes the
physical cut scan, adding one precisely on directions where the two radix
digits differ.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SingleTally

open Cube.RowAccum VPVNP.BurstRAM

/-- Initialize the actual row base, dimension, and radix for the accepted pair. -/
def setup : Code := .block [.copy 45 9, .binary .add 46 5 1, .copy 47 10]

/-- Run one actual coordinate-tally scan per scalar singleton offset. -/
def family : Code := .seq setup (Owned.bitLoop singleLoop)

/-- Memory after `k` bits of one singleton family have been added. -/
def familyImage (mem : ℕ → ℕ) (base dim d x y k addr : ℕ) :=
  mem addr + k*(if base ≤ addr ∧ addr < base+dim then unequalDigit d x y (addr-base) else 0)

private theorem image_step (mem : ℕ → ℕ) (base dim d x y k : ℕ) :
    singleImage (familyImage mem base dim d x y k) base d x y dim =
      familyImage mem base dim d x y (k+1) := by
  funext a
  by_cases h : base ≤ a ∧ a < base+dim <;> simp [singleImage, familyImage, h, Nat.succ_mul, Nat.add_assoc]

/-- The singleton callback computes its exact aggregate row image and
preserves the outer candidate registers. It accepts every legal layout. -/
theorem family_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (base n d x y bits : ℕ)
    (r0 : (r 0).val = 0) (r1 : (r 1).val = 1) (rb : (r 9).val = base)
    (rn : (r 5).val = n) (rd : (r 10).val = d) (rx : (r 24).val = x) (ry : (r 25).val = y)
    (r21 : (r 21).val = bits) (hd : 0 < d) (dim : n+1 < 2^w) (room : base+(n+1) ≤ 2^w)
    (fit : ∀ j < n+1, readings m (base+j) + bits*unequalDigit d x y j < 2^w) :
    TestRun pub macros family r m (5 + bits*(13*(n+1)+7)) True (fun z =>
      z.mem = familyImage (readings m) base (n+1) d x y bits ∧
      ∀ j : Reg, j.val < 24 → j ≠ 20 → z.reg j = (r j).val) := by
  let I (k : ℕ) (z : NatState) : Prop := z.reg 20 = k ∧ z.reg 21 = bits ∧ z.reg 1 = 1 ∧
    z.reg 45 = base ∧ z.reg 46 = n+1 ∧ z.reg 47 = d ∧ z.reg 24 = x ∧ z.reg 25 = y ∧
    z.mem = familyImage (readings m) base (n+1) d x y k ∧
    ∀ j : Reg, j.val < 24 → j ≠ 20 → z.reg j = (r j).val
  have regs (j : ℕ) (z : NatState) (hj : I j z) := And.intro hj.1 hj.2.1
  have visit (k : ℕ) (hk : k < bits) (u : Bank w) (mm : Memory w) (hh : I k (.ofWords u mm)) :
      TestRun pub macros singleLoop u mm (13*(n+1)+5) True (Owned.nextAt I 20 k) := by
    obtain ⟨h20,h21,h1,h45,h46,h47,h24,h25,hm,hr⟩ := hh
    have cap (j : ℕ) (hj : j < n+1) : readings mm (base+j) + unequalDigit d x y j < 2^w := by
      change (NatState.ofWords u mm).mem _ + _ < _
      rw [hm]
      simp only [familyImage, Nat.le_add_right, Nat.add_lt_add_iff_left, hj, and_self, ite_true,
        Nat.add_sub_cancel_left]
      have h := Nat.mul_le_mul_right (unequalDigit d x y j) hk
      rw [Nat.succ_mul] at h
      exact (by omega : readings m (base+j) + k*unequalDigit d x y j + unequalDigit d x y j ≤
        readings m (base+j)+bits*unequalDigit d x y j).trans_lt (fit j hj)
    have run := singleLoop_run pub macros u mm base (n+1) d x y h45 h46 h47 h24 h25 hd room cap
    obtain ⟨es,t,mt,rt,cost,mem⟩ := run
    have keep (j : Reg) (hj : j.val < 50) : (t j).val = (u j).val :=
      congrArg Fin.val (rt.keepsReg ((by decide : ∀ j : Reg, j.val < 50 → singleLoop.keeps j = true) j hj))
    have br : BoundedRun pub macros singleLoop u mm (13*(n+1)+5) (Owned.nextAt I 20 k) := by
      refine ⟨es,t,mt,rt,cost,(keep 1 (by decide)).trans h1,(keep 20 (by decide)).trans h20,?_⟩
      have hm' : readings mt = familyImage (readings m) base (n+1) d x y (k+1) := by
        change (NatState.ofWords t mt).mem = _
        rw [mem, show readings mm = _ from hm, image_step]
      have eq (j : Reg) (hj : j.val < 50) (hne : j ≠ 20) :
          (Owned.increment 20 (.ofWords t mt)).reg j = (u j).val :=
        (Function.update_of_ne hne ..).trans (keep j hj)
      refine ⟨?_, (eq 21 (by decide) (by decide)).trans h21, (eq 1 (by decide) (by decide)).trans h1,
        (eq 45 (by decide) (by decide)).trans h45, (eq 46 (by decide) (by decide)).trans h46,
        (eq 47 (by decide) (by decide)).trans h47, (eq 24 (by decide) (by decide)).trans h24,
        (eq 25 (by decide) (by decide)).trans h25, hm', fun j hj hne => (eq j (by omega) hne).trans (hr j hj hne)⟩
      simp [Owned.increment, NatState.ofWords, readings, keep 20 (by decide), show (u 20).val = k from h20]
    exact br.asTest (by decide)
  have safe : setup.fixedSafe w (readings pub) (.ofWords r m) := by
    simpa (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.safeReadOnly,
      Code.fixedEval,Code.evalNat,addressOpFits,NatState.ofWords,readings,rn,r1] using dim
  have init := (setup.runFixed pub macros r m safe).asTest (by decide)
  have run := init.seq (b := Owned.bitLoop singleLoop) (cb := 2 + bits*(13*(n+1)+7))
    (ob := True) (Q := I bits) (fun u mm hu => by
      have hz : readings u 0 = 0 := by
        have e := congrArg (fun z : NatState => z.reg 0) hu
        exact (e.trans (setup.fixedEval_protected _ _ (by decide : setup.protects 45 = true) 0 (by decide))).trans r0
      apply (Owned.bitLoop_run singleLoop bits (fun _ => 13*(n+1)+5) (fun _ => True) I
        (r21 ▸ (r 21).isLt) regs visit u mm hz ?_).mono (by simp) (by simp) (fun _ h => h)
      change I 0 ⟨Function.update (NatState.ofWords u mm).reg 20 0,(NatState.ofWords u mm).mem⟩
      rw [hu]
      refine ⟨by simp,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using r21
      · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using r1
      · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using rb
      · simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,readings,rn,r1]
      · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using rd
      · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using rx
      · simpa (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using ry
      · funext a
        simp [setup,Code.block,Code.fixedEval,Code.evalNat,familyImage,NatState.ofWords]
      · intro j hj hne
        change Function.update _ _ _ _ = _
        rw [Function.update_of_ne hne]
        exact setup.fixedEval_protected _ _ (by decide : setup.protects 45 = true) j (by omega))
  exact run.mono (by change 3+(2+_) ≤ _; omega) (by simp) (fun _ hz => hz.2.2.2.2.2.2.2.2)

end RoutingISA.SingleTally

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeDirectedIntervalPhysical

/-! # Physical addresses recovered by the directed interval pass

The physical enumeration skips the internal cables and padding of the processed
directory. Their contribution to every prefix is zero. The native ordinal of
each crossing is therefore its start in the physical slot embedding, even when
distinct endpoint cells have the same product label.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open Physical Crossing

/-- Enumerate the occupied rows of a padded directory in increasing address order. -/
theorem exists_ordered_rows {E : Type*} [Fintype E] {c : ℕ} (addr : E ↪ Fin c) :
    ∃ (ord : E ≃ Fin (Fintype.card E)) (row : Fin (Fintype.card E) ↪o Fin c),
      ∀ e, row (ord e) = addr e := by
  classical
  let s := Finset.univ.map addr
  have hcard : s.card = Fintype.card E := by simp [s]
  let loc (e : E) : s := ⟨addr e, Finset.mem_map.mpr ⟨e, Finset.mem_univ e, rfl⟩⟩
  have hloc : Function.Bijective loc := by
    constructor
    · intro e f h
      exact addr.injective (congrArg Subtype.val h)
    · rintro ⟨r, hr⟩
      obtain ⟨e, _, he⟩ := Finset.mem_map.mp hr
      exact ⟨e, Subtype.ext he⟩
  refine ⟨(Equiv.ofBijective loc hloc).trans (s.orderIsoOfFin hcard).symm.toEquiv,
    s.orderEmbOfFin hcard, fun e => ?_⟩
  change ((s.orderIsoOfFin hcard) ((s.orderIsoOfFin hcard).symm (loc e))).val = addr e
  rw [OrderIso.apply_symm_apply]

/-- Row-major address of a pair in the RAM square. -/
def pairCode {L : Type*} {z : ℕ} (enc : L ↪ Fin z) (u : L × L) : ℕ :=
  (enc u.1).val*z + (enc u.2).val

private theorem pairCode_eq {L : Type*} {z : ℕ} (enc : L ↪ Fin z) (u : L × L) :
    pairCode enc u = (finProdFinEquiv (enc u.1,enc u.2)).val := by
  dsimp [pairCode,finProdFinEquiv]
  ac_rfl

/-- Different ordered label pairs have different addresses. -/
theorem pairCode_injective {L : Type*} {z : ℕ} (enc : L ↪ Fin z) :
    Function.Injective (pairCode enc) := by
  intro u v h
  simp only [pairCode_eq] at h
  have hv := finProdFinEquiv.injective (Fin.ext h)
  exact Prod.ext (enc.injective (congrArg Prod.fst hv)) (enc.injective (congrArg Prod.snd hv))

/-- A pair address lies within the native square width table. -/
theorem pairCode_lt {L : Type*} {z : ℕ} (enc : L ↪ Fin z) (u : L × L) :
    pairCode enc u < z^2 := by
  rw [pairCode_eq, pow_two]
  exact (finProdFinEquiv (enc u.1,enc u.2)).isLt

variable {D m n d : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
variable {N : Network D P bits} {cell : N.Site → Cell}
variable {l : Layout} {before mem : ℕ → ℕ}
variable {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin l.count}
variable {code : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {enc : Label (n+1) d ↪ Fin l.alphabet}

/-- Physical interpretation of the input columns. Rows outside the crossings may
be internal to a cell or zero-width padding. -/
structure PhysicalRows (N : Network D P bits) (cell : N.Site → Cell) (l : Layout)
    (before : ℕ → ℕ) (ord : N.CrossingEdge cell ≃ Fin m) (row : Fin m ↪o Fin l.count)
    (code : Cell ↪ ℕ) (label : Cell → Label (n+1) d) (enc : Label (n+1) d ↪ Fin l.alphabet) : Prop where
  /-- The live row retains both cell names and its width. A zero-width cable
  may instead occupy an internal or empty dummy row. -/
  cable : ∀ i,
    (l.src before (row i) = code (crossSrc N cell (ord.symm i)) ∧
      l.dst before (row i) = code (crossDst N cell (ord.symm i)) ∧
      l.width before (row i) = crossWidth N cell (ord.symm i)) ∨
    ((l.src before (row i) = l.dst before (row i) ∨ l.width before (row i) = 0) ∧
      crossWidth N cell (ord.symm i) = 0)
  /-- The cell table contains the chosen product-label code. -/
  labels : ∀ c, before (l.labels + code c) = (enc (label c)).val
  /-- All positive-width cables between distinct cells occur in the enumeration. -/
  holes : ∀ r : Fin l.count, r ∉ Set.range row →
    l.src before r = l.dst before r ∨ l.width before r = 0

private abbrev pairs (N : Network D P bits) (cell : N.Site → Cell) (ord : N.CrossingEdge cell ≃ Fin m)
    (label : Cell → Label (n+1) d) := cablePair ord (crossSrc N cell) (crossDst N cell) label

private abbrev widths (N : Network D P bits) (cell : N.Site → Cell) (ord : N.CrossingEdge cell ≃ Fin m) :=
  crossWidth N cell ∘ ord.symm

private def weight (l : Layout) (before : ℕ → ℕ) (key i : ℕ) :=
  if l.src before i ≠ l.dst before i ∧ l.key before i = key then l.width before i else 0

variable (h : PhysicalRows N cell l before ord row code label enc)

include h in
private theorem PhysicalRows.columns (i : Fin m) (hw : 0 < crossWidth N cell (ord.symm i)) :
    l.src before (row i) = code (crossSrc N cell (ord.symm i)) ∧
    l.dst before (row i) = code (crossDst N cell (ord.symm i)) ∧
    l.width before (row i) = crossWidth N cell (ord.symm i) :=
  (h.cable i).resolve_right fun z => hw.ne' z.2

include h in
private theorem PhysicalRows.live (i : Fin m) (hw : 0 < crossWidth N cell (ord.symm i)) :
    l.src before (row i) ≠ l.dst before (row i) := by
  rw [(h.columns i hw).1, (h.columns i hw).2.1]
  exact fun e => (ord.symm i).property (code.injective e)

include h in
/-- A live row uses the physical endpoint labels in their original order. -/
theorem PhysicalRows.key (i : Fin m) (hw : 0 < crossWidth N cell (ord.symm i)) :
    l.key before (row i) = pairCode enc (cablePair ord (crossSrc N cell) (crossDst N cell) label i) := by
  simp only [Layout.key, (h.columns i hw).1, (h.columns i hw).2.1, h.labels, pairCode, cablePair]

include h in
private theorem PhysicalRows.weight_eq (u : Label (n+1) d × Label (n+1) d) (i : Fin m) :
    weight l before (pairCode enc u) (row i) = binWidth (pairs N cell ord label) (widths N cell ord) u i := by
  by_cases hw : 0 < crossWidth N cell (ord.symm i)
  · simp [weight, h.live i hw, h.key i hw, (pairCode_injective enc).eq_iff, binWidth, (h.columns i hw).2.2]
  · have hz := Nat.eq_zero_of_not_pos hw
    have empty : l.src before (row i) = l.dst before (row i) ∨ l.width before (row i) = 0 :=
      (h.cable i).elim (fun col => Or.inr (col.2.2.trans hz)) And.left
    rcases empty with hs | hs <;> simp [weight,binWidth,widths,hs,hz]

include h in
private theorem PhysicalRows.emptyWeight (k : ℕ) (r : Fin l.count) (hr : r ∉ Set.range row) :
    weight l before k r = 0 := by
  rcases h.holes r hr with eq | zero <;> simp [weight, *]

include h in
/-- The final square table stores the exact physical bit count in each directed label bin. -/
theorem PhysicalRows.image_load (image : l.Image before l.count mem) (u : Label (n+1) d × Label (n+1) d) :
    mem (l.widths + pairCode enc u) =
      load (cablePair ord (crossSrc N cell) (crossDst N cell) label) (crossWidth N cell ∘ ord.symm) u := by
  rw [image.widths _ (pairCode_lt enc u)]
  change (∑ r ∈ Finset.range l.count, weight l before (pairCode enc u) r) = _
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Fintype.sum_of_injective row row.injective _ _
    (h.emptyWeight (pairCode enc u)) (fun i => (h.weight_eq u i).symm)).symm

include h in
/-- The start stored at a crossing row equals the physical prefix in the compact cable order. -/
theorem PhysicalRows.image_intervalStart (image : l.Image before l.count mem) (e : Fin m)
    (hw : 0 < crossWidth N cell (ord.symm e)) :
    mem (l.ordinals + (row e).val) =
      intervalStart (cablePair ord (crossSrc N cell) (crossDst N cell) label) (crossWidth N cell ∘ ord.symm) e := by
  let u := pairs N cell ord label e
  rw [image.ordinals _ (row e).isLt, Layout.ordinal, ite_eq_right (h.live e hw), h.key e hw]
  change (∑ r ∈ Finset.range (row e).val, weight l before (pairCode enc u) r) = _
  rw [← Fin.sum_univ_eq_sum_range]
  let earlier (i : Fin e.val) : Fin (row e).val :=
    ⟨(row (Fin.castLE e.isLt.le i)).val, row.strictMono (show Fin.castLE e.isLt.le i < e from i.isLt)⟩
  have inj : Function.Injective earlier := by
    intro i j he
    have hv := congrArg (fun k : Fin (row e).val => k.val) he
    have hr := row.injective (Fin.ext hv : row (Fin.castLE e.isLt.le i) = row (Fin.castLE e.isLt.le j))
    exact Fin.ext (congrArg (fun k : Fin m => k.val) hr)
  apply (Fintype.sum_of_injective earlier inj _ _ ?_ ?_).symm
  · intro r hr
    let x : Fin l.count := ⟨r.val,r.isLt.trans (row e).isLt⟩
    apply h.emptyWeight (pairCode enc u) x
    rintro ⟨j, hj⟩
    have he : row j < row e := hj ▸ r.isLt
    have lt : j < e := row.lt_iff_lt.mp he
    apply hr
    exact ⟨⟨j.val,lt⟩, Fin.ext (congrArg (fun k : Fin l.count => k.val) hj)⟩
  · intro i
    exact (h.weight_eq u (Fin.castLE e.isLt.le i)).symm

include h in
/-- The native RAM values determine the full bin and offset of every real crossing bit. -/
theorem PhysicalRows.packedSlot (image : l.Image before l.count mem) (blocks bc : ℕ) (cap)
    (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let s := packedSlotEmbedding N cell ord label blocks bc cap ⟨e,j⟩
    l.key before (row (ord e)) = pairCode enc s.1 ∧
      s.2.val = mem (l.ordinals + (row (ord e)).val) + j.val := by
  obtain ⟨hp, hs⟩ := packedSlot_address N cell ord label blocks bc cap e j
  have hw : 0 < crossWidth N cell (ord.symm (ord e)) := by
    rw [ord.symm_apply_apply]; exact Nat.zero_lt_of_lt j.isLt
  constructor
  · rw [hp, h.key _ hw, cablePair, ord.symm_apply_apply]
  · exact (h.image_intervalStart image (ord e) hw) ▸ hs

/-- The native directory recovers the incident-row chooser's actual balanced embedding. -/
theorem PhysicalRows.meanPackedSlot [Fintype Cell] [DecidableEq Cell] {A : Type*} [Fintype A]
    (recv : A → Cell) (dataWidth : A → ℕ) (cs : List Cell) (nodup : cs.Nodup)
    (cover : cs.toFinset = Finset.univ) (hd : 0 < d) {bc : ℕ} (hb : 0 < bc) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv dataWidth W M (d^(n+1)))
    (rows : PhysicalRows N cell l before ord row code (meanPackedLabel N cell recv dataWidth cs n d hd) enc)
    (image : l.Image before l.count mem) (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let s := meanPackedEmbedding N cell recv dataWidth ord cs nodup cover n d hd hb budget ⟨e,j⟩
    l.key before (row (ord e)) = pairCode enc s.1 ∧
      s.2.val = mem (l.ordinals + (row (ord e)).val) + j.val :=
  rows.packedSlot image _ _ _ e j

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedSupply

/-! # Chronological branch supplies for a trusted-clock native site

For a fixed budget the native remaining marks can be recorded in a finite control.
This description is used for the RAM transcript alone. The physical program has
a fixed control and represents those marks on its initialized clock tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedSupply

open VPVNP VPVNP.RAMTape VPVNP.BurstRAM TeamPrivateTape TeamPrivateFragment
open TeamPrivateValue TeamPrivateTimeout TeamPrivateCall TeamSiteChoices

variable {Q Γ : Type} {m g w : ℕ}

/-- Store the decremented finite counter in the successor control while keeping
every write and tape motion of the native command. -/
def step {N : ℕ} (left : Fin (N+1)) (c : TapeCommand Q Γ m) : TapeCommand (Fin (N+1) × Q) Γ m :=
  ⟨(⟨left.val-1,(Nat.sub_le ..).trans_lt left.isLt⟩,c.next),c.write,c.direction⟩

/-- The auxiliary finite-control table inspects the original halt before it tests
for an exhausted clock. -/
def table (N : ℕ) (P : TapeTable Q Γ m) : TapeTable (Fin (N+1) × Q) Γ m := fun st heads =>
  match P st.2 heads with
  | .halt a s => .halt a s
  | .one c => if st.1.val = 0 then .halt false false else .one (step st.1 c)
  | .two l r => if st.1.val = 0 then .halt false false else .two (step st.1 l) (step st.1 r)

/-- Reindex a natural counter bounded by the initial budget. -/
private abbrev count {N : ℕ} (n : ℕ) (h : n ≤ N) : Fin (N+1) := ⟨n,Nat.lt_succ_of_le h⟩

private theorem step_apply {N : ℕ} (left : Fin (N+1)) (c : TapeCommand Q Γ m) (blank : Γ)
    (ts : Fin m → SymbolTape Γ) : (step left c).apply blank ts = c.apply blank ts := rfl

private theorem stop_at (N : ℕ) (P : TapeTable Q Γ m) (blank : Γ) (n : ℕ) (h : n ≤ N)
    (q : Q) (ts : Fin m → SymbolTape Γ) : TapeStops (table N P) blank (n+1) (count n h,q) ts := by
  induction n generalizing q ts with
  | zero => cases e : P q (fun i => (ts i).head) <;> simp [TapeStops,table,e]
  | succ n ih =>
    rw [TapeStops]
    cases e : P q (fun i => (ts i).head) with
    | halt a s => simp [table,e]
    | one c =>
      simp only [table,e,count, Nat.succ_ne_zero,↓reduceIte,step_apply]
      exact ih (by omega) c.next (c.apply blank ts)
    | two l r =>
      simp only [table,e,count, Nat.succ_ne_zero,↓reduceIte,step_apply]
      exact ⟨ih (by omega) l.next (l.apply blank ts),ih (by omega) r.next (r.apply blank ts)⟩

/-- The auxiliary table and the physical timed table return exactly the same
three-valued result on every bit spelling, also at malformed bursts and timeout. -/
theorem symbol_eval (N : ℕ) (P : TapeTable Q Γ m) (blank mark : Γ) (hm : blank ≠ mark)
    (n : ℕ) (h : n ≤ N) (q : Q) (left : List Γ) (ts : Fin m → SymbolTape Γ) (bits : List Bool) :
    symbolEval (table N P) blank (n+1) (count n h,q) ts bits =
      symbolEval (TeamPrivateTimeout.table blank mark P) blank (n+1) q
        (timedTapes blank mark left n ts) bits := by
  have heads (u : ℕ) (left' : List Γ) (zs : Fin m → SymbolTape Γ) :
      (fun i : Fin m => (timedTapes blank mark left' u zs i.succ).head) = fun i => (zs i).head :=
    funext fun i => by simp [timedTapes]
  induction n generalizing q left ts bits with
  | zero =>
    cases e : P q (fun i => (ts i).head) <;>
      simp only [symbolEval,table,TeamPrivateTimeout.table,e,↓reduceIte,
        timedTapes,Fin.cons_zero,Fin.cons_succ,meter,hm]
  | succ n ih =>
    have head : (timedTapes blank mark left (n+1) ts 0).head = mark := by simp [timedTapes,meter]
    rw [symbolEval.eq_2,symbolEval.eq_2]
    simp only [table,TeamPrivateTimeout.table,heads,head,↓reduceIte]
    cases e : P q (fun i => (ts i).head) with
    | halt a s => rfl
    | one c =>
      simp only [count,Nat.succ_ne_zero,↓reduceIte,step_apply,TeamPrivateTimeout.command_apply]
      exact ih (by omega) c.next (blank::left) (c.apply blank ts) bits
    | two l r =>
      cases bits with
      | nil => simp [count]
      | cons b tail =>
        cases b <;> simp only [count,Nat.succ_ne_zero,↓reduceIte,step_apply,
          Bool.false_eq_true,TeamPrivateTimeout.command_apply]
        · exact ih (by omega) l.next (blank::left) (l.apply blank ts) tail
        · exact ih (by omega) r.next (blank::left) (r.apply blank ts) tail

/-- Finite-control description used to obtain chronological event lists at a fixed
length. Its code is independent of the choices and RAM contents. -/
def shadow (N : ℕ) (M : TeamSite.Macro Q Γ m g) : TeamSite.Macro (Fin (N+1) × Q) Γ m g where
  alphabet := M.alphabet
  digit := M.digit
  inputTape := M.inputTape
  table := table N M.table
  start := (count N le_rfl,M.start)

/-- Every possible private input and branch obeys the charged clock of the
auxiliary native description, including all malformed strings. -/
theorem shadow_bounded (N : ℕ) (M : TeamSite.Macro Q Γ m g) (vs : List (Word w)) :
    (shadow N M).bounded (N+1) vs :=
  stop_at N M.table M.alphabet.blank N le_rfl M.start _

/-- Replace the finite-control branch evaluator by the genuine independently
initialized timed macro on exactly the same consecutive words and choice bits. -/
theorem shadow_eval (N : ℕ) (M : TeamSite.Macro Q Γ m g) (mark : Γ)
    (hm : M.alphabet.blank ≠ mark) (vs : List (Word w)) (bits : List Bool) :
    (shadow N M).eval (N+1) vs bits = M.timedEval mark N vs bits := by
  let ts := input M.alphabet.blank M.digit M.inputTape (inputBits vs)
  have raw := symbolEval_tracks M.alphabet (table N M.table) (N+1) (count N le_rfl,M.start) ts bits
  have timed := symbolEval_tracks M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table)
    (N+1) M.start (M.timedSymbols mark N vs) bits
  have eq := raw.trans ((symbol_eval N M.table M.alphabet.blank mark hm N le_rfl M.start [] ts bits).trans timed.symm)
  simpa only [Macro.eval,Macro.timedEval,Macro.timedInitial,Macro.timedTable,Macro.initial,
    shadow,ts,Option.map_map,Function.comp_def] using congrArg (Option.map sign) eq

/-- The RAM instruction semantics agree at every control state and every path
spelling. This transfers native supply witnesses without changing the events. -/
theorem macros_eq {a : ℕ} (lib : Fin a → TeamSite.Macro Q Γ m g) (mark : Fin a → Γ)
    (hm : ∀ j, (lib j).alphabet.blank ≠ mark j) (N : ℕ) :
    TeamSiteEvents.macros (w:=w) (fun j => shadow N (lib j)) (N+1) =
      fun j => (lib j).timedEval (mark j) N := by
  funext j vs bs
  exact shadow_eval N (lib j) (mark j) (hm j) vs bs

/-- Every infinite supply produces a genuine bounded chronological history for
the actual timed RAM. It returns its exact finite choice prefix and final guard
witness, including the reason for a failed range check. -/
theorem exists_history {p r k a : ℕ} (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → TeamSite.Macro Q Γ m g) (mark : Fin a → Γ)
    (hm : ∀ j, (lib j).alphabet.blank ≠ mark j) (N : ℕ)
    (s : TeamOpcode.State w p r) (c : Window w) (u : Supply) (safe : c.Safe) :
    ∃ es z fin v, Chunk (P.fetch pub (fun j => (lib j).timedEval (mark j) N)) s c es z fin ∧
      TeamSiteEvents.Prefix u (chunkBits es) ∧
      SupplyRun.Run P pub (fun j => shadow N (lib j)) (N+1) z fin
        (drop u (chunkBits es).length) [] z fin v := by
  obtain ⟨es,z,fin,v,h⟩ := SupplyRun.exists_run P pub (fun j => shadow N (lib j)) (N+1)
    s c u safe (fun j vs _ => shadow_bounded N (lib j) vs)
  exact ⟨es,z,fin,v,macros_eq lib mark hm N ▸ h.chunk,h.prefix,h.stopped⟩

end TeamSite.TimedSupply

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterChoiceTape

/-! # Slicing one chronological guess tape into the private fields of an owned row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.ChoiceTape

open RoutingISA RoutingISA.Owned VPVNP.BurstRAM

/-- Consecutive bits of a tape, in execution order. -/
def segment (tape : ℕ → Bool) (start len : ℕ) := (List.range' start len).map tape

/-- Two consecutive slices of the same tape concatenate to the combined slice. -/
theorem segment_append (tape : ℕ → Bool) (start l k : ℕ) :
    segment tape start l ++ segment tape (start+l) k = segment tape start (l+k) := by
  simp only [segment,← List.map_append,List.range'_append_1]

/-- Zero-extended bits of an actual finite choice word. -/
def extend (xs : List Bool) (i : ℕ) := xs[i]?.getD false

/-- The extended tape and any finite slice starting at zero have a common continuation. -/
theorem compatible (xs : List Bool) (len : ℕ) :
    ∃ a b : List Bool, segment (extend xs) 0 len ++ a = xs ++ b := by
  have same : segment (extend xs) 0 xs.length = xs := by
    apply List.ext_getElem (by simp [segment])
    intro j _ hj
    simp [segment,extend,List.getElem?_eq_getElem hj]
  let last := max len xs.length
  refine ⟨segment (extend xs) (0+len) (last-len),segment (extend xs) (0+xs.length) (last-xs.length),?_⟩
  apply Eq.trans _ (congrArg (· ++ segment (extend xs) (0+xs.length) (last-xs.length)) same)
  rw [segment_append,segment_append]
  have h1 : len + (last-len) = last := Nat.add_sub_of_le (le_max_left ..)
  have h2 : xs.length + (last-xs.length) = last := Nat.add_sub_of_le (le_max_right ..)
  rw [h1,h2]

/-- Number of private choices consumed by a fixed digit table. -/
def privateCount : List Mode → ℕ
  | [] => 0
  | m::ms => (if m = .privateBit then 1 else 0) + privateCount ms

/-- Realize a digit table using successive tape bits only at its private positions. -/
def fill (tape : ℕ → Bool) : ℕ → List Mode → List Digit
  | _,[] => []
  | k,.selector::ms => .selector :: fill tape k ms
  | k,.crossing::ms => .crossing :: fill tape k ms
  | k,.unused::ms => .unused :: fill tape k ms
  | k,.privateBit::ms => .privateBit (tape k) :: fill tape (k+1) ms

/-- Filling a tape preserves every opcode and consumes exactly its predicted segment. -/
theorem fill_spec (tape : ℕ → Bool) (k : ℕ) (ms : List Mode) :
    (fill tape k ms).map Digit.mode = ms ∧ (fill tape k ms).flatMap Digit.choices = segment tape k (privateCount ms) := by
  induction ms generalizing k with
  | nil => simp [fill,privateCount,segment]
  | cons m ms ih =>
    cases m <;> simp [fill,privateCount,Digit.choices,Digit.mode,ih,segment,Nat.add_comm 1]
    rfl

/-- The starting tape offset for a trial. Unused finite indices contribute zero. -/
def offset {N : ℕ} (width : Fin N → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => offset width k + (if hk : k < N then width ⟨k,hk⟩ else 0)

/-- Concatenating all accepted trial slices produces precisely the initial tape word of their
total length. This includes all rejected trials as empty slices. -/
theorem row_segment {N : ℕ} (select : Fin N → Prop) [DecidablePred select] (bits : Fin N → List Bool)
    (width : Fin N → ℕ) (tape : ℕ → Bool)
    (h : ∀ t : Fin N, (if select t then bits t else []) = segment tape (offset width t.val) (width t)) :
    rowChoices select bits = segment tape 0 (offset width N) := by
  let chunk (j : ℕ) := if hj : j < N then (if select ⟨j,hj⟩ then bits ⟨j,hj⟩ else []) else []
  have loop (k : ℕ) (hk : k ≤ N) : (List.range k).flatMap chunk = segment tape 0 (offset width k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hl : k < N := hk
      rw [List.range_succ,List.flatMap_append,ih hl.le]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,chunk,hl,dite_true,h,offset]
      simpa only [Nat.zero_add] using segment_append tape 0 (offset width k) (width ⟨k,hl⟩)
  rw [← loop N le_rfl]
  unfold rowChoices
  rw [List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro j hj _
  have hl : j < N := by simpa using hj
  simp [chunk,hl]

end Cube.Scatter.ChoiceTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteCellCopiesContraction

/-! # Cellwise tensor contraction with shared site directories

At an original cell, every bottom copy uses the same literal site table.
Reindexing the independent internal wires and the actual assigned site lists
expresses the complete tensor power by one joint checked report per cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory.Copies

open Crossing
open scoped BigOperators Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0141 (siteList_prod)

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Field F] [Fintype F] {copies : ℕ}

omit [Field F] in
/-- A degree-three site contributes its table once, even when the copy count is zero.
The expanded visit count determines only the width of the scalar reports. -/
theorem directory_layout (sites : List N.Site) (table : N.Tables F) (copies w : ℕ) :
    (directory N sites table copies w).boxes = [sites.map (factor N table)] ∧
    (directory N sites table copies w).records = [.box 0 0 copies (Fintype.card (Wire N))] ∧
    ((directory N sites table copies w).reportedCounts.map List.length).sum = Fintype.card F * w := by
  simp [directory,List.map_ofFn,Function.comp_def]

omit [Field F] in
/-- Every reported bit lies below the total linear lane bank plus the joint report
width, independent of the number of times any literal table is visited. -/
theorem claimAddress_lt (copies w : ℕ) (v : Fin (Fintype.card F)) (i : Fin w) :
    claimAddress N copies w v i < width N copies + Fintype.card F*w :=
  by simpa only [claimAddress,Nat.mul_comm w (Fintype.card F)] using Nat.add_lt_add_left (finProdFinEquiv (i,v)).isLt (width N copies)

variable {Cell : Type} [Fintype Cell] (cell : N.Site → Cell)

omit [Fintype Cell] in
/-- One joint report at a cell recovers the entries on exactly that cell's actual sites. -/
theorem sum_scan_cell (table : N.Tables F) (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (v : Cell) :
    let sites := siteList N cell v
    (∑ c, scan N sites table (Nat.clog 2 (copies*sites.length+1)) a x c) =
      ∏ i : Fin copies, ∏ s : {s : N.Site // cell s = v}, N.read table (a i) (x i) s.val := by
  intro sites
  rw [sum_scan]
  exact Finset.prod_congr rfl fun i _ => siteList_prod N cell table (a i) (x i) v

/-- The complete tensor power on independent external ports, summed over the actual
internal cable assignments with exactly one physically checked count tuple per cell. -/
theorem value_by_cells (table : N.Tables F) (x : Fin copies → Ports bits) :
    (∏ i : Fin copies, N.value table (x i)) =
      ∑ a : Fin copies → N.Assignment, ∏ v : Cell,
        let sites := siteList N cell v
        ∑ c, scan N sites table (Nat.clog 2 (copies*sites.length+1)) a x c := by
  unfold Network.value
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  calc
    _ = ∏ i : Fin copies, ∏ v : Cell, ∏ s : {s : N.Site // cell s = v}, N.read table (a i) (x i) s.val :=
      Finset.prod_congr rfl fun i _ => (Fintype.prod_fiberwise cell (N.read table (a i) (x i))).symm
    _ = ∏ v : Cell, ∏ i : Fin copies, ∏ s : {s : N.Site // cell s = v}, N.read table (a i) (x i) s.val :=
      Finset.prod_comm
    _ = _ := Finset.prod_congr rfl fun v _ => (sum_scan_cell N cell table a x v).symm

end FieldDirectory.Copies

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PrivatePlacementNetwork

/-! # Native placement for the packed network with private report-tail capacity -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.PrivateBank

open Crossing CellAddresses RoutingISA Function
open scoped Classical

/-- Extend bounded supplied IDs by one reserved report region per cell. -/
def reserveID {A : Type*} {M C : ℕ} (id : A ↪ Fin M) : (A ⊕ Fin C) ↪ Fin (M+C) where
  toFun a := ⟨numbered id a, by
    cases a with
    | inl a => change (id a).val < M+C; have := (id a).isLt; omega
    | inr c => change M+c.val < M+C; exact Nat.add_lt_add_left c.isLt _⟩
  inj' := fun _ _ e => (numbered id).injective (congrArg Fin.val e)

private theorem reserve_val {A : Type*} {M C : ℕ} (id : A ↪ Fin M) :
    ((reserveID (C := C) id).trans Fin.valEmbedding) = numbered id := by ext x; rfl

/-- One fixed reserved interval follows the true supplied words of each cell. It is
used only for address capacity; the machine never guesses or scans its unused suffix. -/
theorem reservedSize {A : Type*} [Fintype A] {C : ℕ} (sc : A → Fin C) (sw : A → ℕ) (gap : ℕ) (c : Fin C) :
    DataSlabs.size (Sum.elim sc id) (Sum.elim sw (fun _ : Fin C => gap)) c = DataSlabs.size sc sw c + gap := by
  simp only [DataSlabs.size, Fintype.sum_sum_type, Sum.elim_inl,Sum.elim_inr,id_eq]
  congr 1
  rw [Finset.sum_eq_single c]
  · exact ite_eq_left rfl
  · intro a _ h; exact ite_eq_right h
  · simp

variable {D C m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- The actual frame64 image from the native prefix pass, together with frame65's true
network-port offsets, gives separated absolute addresses for every private or live
data lane. This includes the complete crossing-incidence prefix and the fixed report
capacity before any private description. -/
noncomputable def networkPlacement (d : Layout) {w : ℕ} (l : PrivatePlacement.Layout)
    (before after : ℕ → ℕ) (image : l.Image before l.entries after) (fit : l.Fits w before)
    (entries : l.entries = d.entries) (desc : l.desc = d.description)
    (oldCell : Fin d.entries → Fin C) (owners : ∀ j : Fin d.entries, l.owner before j.val = (oldCell j).val)
    (live : (Fin d.teams × Fin d.sites) ↪ P) (liveWidth : ∀ k, bits (live k) = d.block)
    (counts : ∀ c : Fin C, before (l.supplied+c.val) = suppliedSize N cell c)
    (liveBase : ℕ) (separateRaw : l.raw+2*l.entries ≤ liveBase) (separateCounters : l.scratch+l.cells ≤ liveBase)
    (liveRows : ∀ k : Fin d.teams × Fin d.sites,
      let p := live k
      let c := cell (N.attach p)
      ISA.placement before liveBase (k.1.val*d.sites+k.2.val) =
        (c.val,CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (.inr ⟨p,rfl⟩))) :
    let genuine := SuppliedWord N cell
    let sc := Sum.elim (fun x : genuine => x.1) (id : Fin C → Fin C)
    let sw := Sum.elim (supplyWidth N cell) (fun _ : Fin C => l.gap)
    let si := reserveID (C := C) (suppliedID N cell edgeID portID)
    BankPlacement d (ISA.placement after l.raw) (ISA.placement after liveBase) ((genuine ⊕ Fin C) ⊕ Fin d.entries)
      (Sum.elim sc oldCell) (numbered si) (Sum.elim sw fun _ => d.description) := by
  intro genuine sc sw si
  let keys : (Fin d.teams × Fin d.sites) ↪ genuine ⊕ Fin C :=
    (live.trans (suppliedPort N cell)).trans Embedding.inl
  apply ofNativeImage sc si sw oldCell keys liveWidth l before after image fit entries desc owners _ liveBase
    separateRaw separateCounters
  · intro k
    rw [liveRows k]
    congr 1
    change _ = DataSlabs.base (Sum.elim (fun x : genuine => x.1) id)
      ((reserveID (C := C) (suppliedID N cell edgeID portID)).trans Fin.valEmbedding)
      (Sum.elim (supplyWidth N cell) (fun _ => l.gap)) (.inl (suppliedPort N cell (live k)))
    rw [reserve_val,base_supplied]
    exact (dataSlabs_base N cell edgeID portID _ (.inr ⟨live k,rfl⟩)).symm
  · intro c
    rw [counts, reservedSize, dataSlabs_size]

end Packing.Directory.PrivateBank

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDirectoryOccupiedRoom

/-! # Native directory safety on its real private and live entries

A terminal candidate may fetch two words beyond a team's site interval. Its start is then
at the candidate block boundary, its destination displacement is zero, and its width is
zero. The machine consequently handles arbitrary words at unused addresses. Only the
actual private and live placement offsets require a polynomial size bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM
open scoped Classical

/-- A common bound formed from public scalar dimensions, the true placement bases, and the
maximum occupied receiving offset. -/
def placementBound (d : Layout) (pb lb extent : ℕ) :=
  d.candidates+d.literal+d.description+d.block+d.sites+d.stride+
    (d.literal+(d.teams-1)*d.link)+pb+lb+extent

private def limited (p : ℕ → ℕ × ℕ) (count i : ℕ) := if i < count then p i else (0,0)

private theorem limitedSizes (d : Layout) (pb lb extent : ℕ) (pp lp : ℕ → ℕ × ℕ)
    (privateRoom : ∀ j < d.entries, (pp j).2 ≤ extent)
    (liveRoom : ∀ a < d.teams*d.sites, (lp a).2 ≤ extent) :
    Sizes d pb lb (limited pp d.entries) (limited lp (d.teams*d.sites)) (placementBound d pb lb extent) := by
  unfold placementBound
  constructor
  case offsets =>
    constructor
    · intro j _
      by_cases h : j<d.entries
      · simp only [limited,h,ite_true]
        have := privateRoom j h
        omega
      · simp [limited,h]
    · intro a _
      by_cases h : a<d.teams*d.sites
      · simp only [limited,h,ite_true]
        have := liveRoom a h
        omega
      · simp [limited,h]
  all_goals omega

private theorem fieldStart_le (d : Layout) (bounds : d.DestinationBounds) (p f : ℕ)
    (hp : p < d.processors) (hf : f < d.fields) :
    p*d.stride + f*(d.literal+(d.teams-1)*d.link) ≤ d.sites*d.block := by
  have last : f*(d.literal+(d.teams-1)*d.link) ≤ d.stride := by
    have cases : f=0 ∨ (f=1 ∧ d.fields=2) := by have := bounds.fields; omega
    rcases cases with h|⟨h,hf⟩
    · simp [h]
    · simp [h,hf,Layout.stride,Nat.two_mul]
  have limit := Nat.mul_le_mul_right d.stride hp
  rw [Nat.succ_mul] at limit
  exact ((Nat.add_le_add_left last _).trans limit).trans bounds.room

private theorem fieldTeam_lt (d : Layout) {i : ℕ} (hi : i < d.candidates) (live : 2*d.entries ≤ i)
    (hp : 0 < d.processors) (hf : 0 < d.fields) :
    ((i-2*d.entries)/(d.literal/d.block+2)/d.fields)/d.processors < d.teams := by
  have step : 0 < d.literal/d.block+2 := Nat.zero_lt_succ _
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  apply (Nat.div_lt_iff_lt_mul hf).mpr
  apply (Nat.div_lt_iff_lt_mul step).mpr
  change i < 2*d.entries + d.teams*d.processors*d.fields*(d.literal/d.block+2) at hi
  omega

/-- The complete candidate loop is safe in actual word memory. The hypotheses on fetched
offsets apply to just the occupied placement table entries, even for the final empty slices. -/
theorem occupied_candidates_fit {d : Layout} {w pb lb extent : ℕ} (pp lp : ℕ → ℕ × ℕ)
    (bounds : d.DestinationBounds) (fields : 0 < d.fields)
    (privateRoom : ∀ j < d.entries, (pp j).2 ≤ extent)
    (liveRoom : ∀ a < d.teams*d.sites, (lp a).2 ≤ extent)
    (word : ∀ a, (lp a).2 < 2^w) (room : wordBound (placementBound d pb lb extent) < 2^w)
    (i : ℕ) (hi : i < d.candidates) :
    if i < 2*d.entries then LayoutFitsPrivate d w pb pp i else LayoutFitsLive d w lb lp i := by
  have clipped := candidates_fit (limitedSizes d pb lb extent pp lp privateRoom liveRoom)
    bounds.tail bounds.block room i hi
  by_cases priv : i < 2*d.entries
  · have hj : i/2 < d.entries := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (by omega)
    simpa only [priv,ite_true,LayoutFitsPrivate,limited,hj] using clipped
  · simp only [priv,ite_false,LayoutFitsLive] at clipped ⊢
    let j := i-2*d.entries
    let pieces := d.literal/d.block+2
    let u := j/pieces
    let a := u/d.fields
    let team := a/d.processors
    let start := (a%d.processors)*d.stride+(u%d.fields)*(d.literal+(d.teams-1)*d.link)
    let site := start/d.block+j%pieces
    let entry := team*d.sites+site
    change EndpointsFit w start d.literal d.block (j%pieces) ∧ lb+entry*2+1 < 2^w ∧
      (limited lp (d.teams*d.sites) entry).2+(max start (site*d.block)-site*d.block) < 2^w at clipped
    refine ⟨clipped.1,clipped.2.1,?_⟩
    change (lp entry).2+(max start (site*d.block)-site*d.block) < 2^w
    by_cases inside : entry < d.teams*d.sites
    · simpa only [limited,inside,ite_true] using clipped.2.2
    · have ht : team < d.teams := fieldTeam_lt d hi (by omega) bounds.processors fields
      have hs : d.sites ≤ site := by
        have h := Nat.mul_le_mul_right d.sites ht
        rw [Nat.succ_mul] at h
        dsimp only [entry] at inside
        omega
      have startRoom : start ≤ site*d.block :=
        (fieldStart_le d bounds _ _ (Nat.mod_lt _ bounds.processors) (Nat.mod_lt _ fields)).trans
          (Nat.mul_le_mul_right _ hs)
      simpa only [max_eq_right startRoom,Nat.sub_self,Nat.add_zero] using word entry

/-- Four operand-width multiples and ten extra bits suffice for the quartic intermediate
bound, including the entire private and live address space. -/
theorem placement_word_room {B b W : ℕ} (bound : B < 2^b) (wide : 4*b+6 ≤ W) :
    wordBound B < 2^W := by
  have h := Nat.pow_le_pow_left (show B+1 ≤ 2^b by omega) 4
  have eq : (2^b)^4 = 2^(4*b) := by rw [←pow_mul,Nat.mul_comm]
  have half : 32*(2^(4*b)) < 2^(4*b+6) := by rw [pow_add]; have := Nat.two_pow_pos (4*b); norm_num; omega
  exact ((Nat.mul_le_mul_left 32 (h.trans_eq eq)).trans_lt half).trans_le (Nat.pow_le_pow_right (by decide) wide)

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATableProof

/-! # Execution and total cost of the fixed public routing schedule

The word program constructs its entire schedule from descriptor lengths. Every
intermediate addition, multiplication, and division is justified from the input
layout. No step iterates over the represented wire bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The physical straight-line and loop code computes the exact four table images.
Its tick cost is linear in the number of descriptors plus cubic in the number of teams. -/
theorem scheduleTable_image {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : TableLayout) (row : ℕ → TableRow)
    (al : l.Allocated w) (fit : l.RowsFit w row) (frame : (pub 0).val = l.frame)
    (loaded : l.frameFields (readings m)) (records : l.recordsMatch row (readings m)) :
    BoundedRun pub macros scheduleTable s m (256*((l.teams+1)^3+l.count+1))
      (fun z => l.ready z ∧ l.Image row (readings m) z.mem) := by
  let N := l.teams
  let M := readings m
  let P (z : NatState) := l.ready z ∧ l.Image row M z.mem
  let ic := l.count*(tabulateInterval.slots+1)+2
  let oc := 128*(N+1)^3
  have post (u : Bank w) (mu : Memory w) (h : l.ready (.ofWords u mu) ∧ l.IntervalImage row M l.count (readings mu)) :
      BoundedRun pub macros offsetPass u mu oc P := by
    have rr := offsetPass_image pub macros l row u mu al fit h.1 h.2.widths
    apply rr.mono le_rfl
    rintro z ⟨ready,off,used,out⟩
    refine ⟨ready, ⟨?_, ?_, off, used, ?_⟩⟩
    · intro k hk
      have inside := l.contains_offset (a := .widths) hk
      exact (out _ (al.separate .widths .offsets _ (by decide) inside)
        (al.separate .widths .used _ (by decide) inside)).trans (h.2.widths k hk)
    · intro j hj
      have inside := l.contains_offset (a := .ordinals) hj
      exact (out _ (al.separate .ordinals .offsets _ (by decide) inside)
        (al.separate .ordinals .used _ (by decide) inside)).trans (h.2.ordinals j hj)
    · intro x hw ho hf hu
      exact (out x hf hu).trans (h.2.outside x hw ho)
  have middle (u : Bank w) (mu : Memory w)
      (h : l.ready (.ofWords u mu) ∧ readings mu = zeroPrefix l.widths (N^2) M) :
      BoundedRun pub macros (.seq intervalPass offsetPass) u mu (ic+oc) P :=
    (run_intervalPass pub macros l row al fit M records u mu h.1
      (h.2 ▸ intervalImage_cleared l row M)).seq post
  have init := (run_tableSetup pub macros s m l al frame loaded).seq
    (b := .seq clearPairWidths (.seq intervalPass offsetPass)) (Q := P)
    (t := (4*N^2+2)+(ic+oc)) (fun u mu h =>
      (run_clearPairWidths pub macros l al u mu h.1).seq (fun t mt h' =>
        middle t mt ⟨h'.1,h'.2.trans (congrArg (zeroPrefix l.widths (N^2)) h.2)⟩))
  apply init.mono _ (fun _ h => h)
  have hsetup : tableSetup.slots ≤ 128 := by decide
  have hinterval : tabulateInterval.slots+1 ≤ 128 := by decide
  dsimp only [ic,oc,N]
  nlinarith only [hsetup, Nat.mul_le_mul_left l.count hinterval, Nat.zero_le (l.teams^3),
    Nat.zero_le (l.teams^2), Nat.zero_le l.teams, Nat.zero_le l.count]

/-- Running the emitted finite team opcode table from PC zero accepts on its genuine
chronological memory trace. Each step consumes no guess and contributes sign plus.
Every read and overwritten old word is consistent with the original memory. -/
theorem scheduleTable_execute {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : TableLayout) (row : ℕ → TableRow)
    (al : l.Allocated w) (fit : l.RowsFit w row) (frame : (pub 0).val = l.frame)
    (loaded : l.frameFields (readings m)) (records : l.recordsMatch row (readings m)) :
    ∃ es t mt, Runs pub macros scheduleTable s m es t mt ∧
      TeamRAM.execute (scheduleTable.program.fetch pub macros) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es ∧
      TeamRAM.Correct m es ∧ (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus) ∧
      traceCost es ≤ 256*((l.teams+1)^3+l.count+1) ∧ l.Image row (readings m) (readings mt) ∧
      AddressTables al.teamCount (l.widthMatrix row) (readings pub) (readings mt) := by
  obtain ⟨es,t,mt,run,cost,_,image⟩ := scheduleTable_image pub macros s m l row al fit frame loaded records
  have exec := run.execute
  exact ⟨es,t,mt,run,exec,(TeamRAM.execute_spec exec).2.1,run.unsigned_events scheduleTable_unsigned,
    cost,image,image.addressTables al _ frame loaded⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end
