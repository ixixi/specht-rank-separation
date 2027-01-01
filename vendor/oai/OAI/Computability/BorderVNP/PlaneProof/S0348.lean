module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0337
public import OAI.Computability.BorderVNP.PlaneProof.S0318
public import OAI.Computability.BorderVNP.PlaneProof.S0338
public import OAI.Computability.BorderVNP.PlaneProof.S0216
public import OAI.Computability.BorderVNP.PlaneProof.S0104
public import OAI.Computability.BorderVNP.PlaneProof.S0117

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowPrime

/-! # Installing both scalar and packet trial parameters for a local declaration row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Physical.Owned
open OwnedRowSetup

/-- Native setup keeps both radix systems, their common endpoints, the
caller vertex cursor and the selector metadata used in the eight-word header. -/
structure Primed (l : Layout) (n b h K s i lo hi vertex : ℕ) (r : Reg → ℕ) : Prop where
  zero : r 0 = 0
  one : r 1 = 1
  two : r 2 = 2
  dim : r 5 = n
  tail : r 6 = l.d^n
  place : r 7 = l.d^i
  width : r 8 = selectorWidth n K h
  count : r 9 = Fintype.card (Selector n K h)
  radix : r 10 = l.d
  square : r 11 = l.d*l.d
  squarePlace : r 12 = (l.d*l.d)^i
  blocks : r 13 = l.blocks
  left : r 14 = lo
  right : r 15 = hi
  stride : r 16 = bankWidth n b h K s
  bank : r 17 = l.bank
  cursor : r 18 = 0
  trials : r 19 = packetTrials n l.d l.blocks
  bits : r 21 = l.blocks*l.bc
  literalOne : r 57 = 1
  saved : r 61 = vertex

private theorem parametersOne {w n b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {v y : Bank w} {mv my : Memory w} {es : List (TeamRAM.Event w)}
    (run : Runs pub mac (parameters n b h K s) v mv es y my) (hw : 1 < 2^w) : readings y 57 = 1 := by
  let tail := Code.block [Constants.literal (Constants.digits (selectorWidth n K h)),.copy 8 58,
    Constants.literal (Constants.digits (Fintype.card (Selector n K h))),.copy 9 58,
    Constants.literal (Constants.digits (bankWidth n b h K s)),.copy 16 58]
  have keep (ds : List Bool) : (Constants.literal ds).keeps 57 = true := by
    induction ds with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [Constants.literal,Code.keeps,ih]
  have kt : tail.keeps 57 = true := by simp (config := {decide := true}) [tail,Code.block,Code.keeps,keep]
  change Runs pub mac (.seq (.constant 57 1) tail) _ _ _ _ _ at run
  cases run with
  | atom ha _ _ => cases ha
  | seq f t =>
    have fixed := ((Code.constant 57 1).runFixed pub mac v mv hw).asTest (by decide)
    have e := (fixed.sound f).2
    exact (congrArg Fin.val (t.keepsReg kt)).trans (by simpa [Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using
      (congrArg (fun z : NatState => z.reg 57) e))

/-- Native execution of the common prefix for strict and diagonal rows. -/
theorem prime_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (i : Fin (n+1)) (lo hi : Fin l.d) (b h K s : ℕ)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : l.Fits w n (readings pub 0))
    (trials : packetTrials n l.d l.blocks < 2^w) (widthFit : selectorWidth n K h < 2^w)
    (countFit : Fintype.card (Selector n K h) < 2^w) (strideFit : bankWidth n b h K s < 2^w)
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (axis : readings r 4 = i.val)
    (left : readings r 14 = lo.val) (right : readings r 15 = hi.val) :
    BoundedRun pub mac (prime n b h K s) r m (prime n b h K s).slots
      (fun z => Primed l n b h K s i.val lo.val hi.val (readings r 7) z.reg ∧ z.mem = readings m) := by
  apply (prepare_run pub mac r m l i loaded fit h0 h1 axis).seq
  rintro t mt ⟨hp,hold,hm⟩
  apply (snapshot.runFixed pub mac t mt (by simp [snapshot,Code.block,Code.fixedSafe,Code.safeReadOnly])).seq
  rintro u mu hu
  have moved : readings u = (snapshot.fixedEval (readings pub) (.ofWords t mt)).reg := congrArg NatState.reg hu
  have mm : readings mu = readings mt := congrArg NatState.mem hu
  have keep (j : Reg) (h61 : j ≠ 61) (h6 : j ≠ 6) (h7 : j ≠ 7) : readings u j = readings t j := by
    simp [moved,snapshot,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,h61,h6,h7]
  have u6 : readings u 6 = l.d^n := by simpa (config := {decide := true})
    [moved,snapshot,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords] using hp.labels
  have u7 : readings u 7 = l.d^i.val := by simpa (config := {decide := true})
    [moved,snapshot,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords] using hp.place
  have u61 : readings u 61 = readings r 7 := by simpa (config := {decide := true})
    [moved,snapshot,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords] using hold 7 (by decide)
  have hiPow := Nat.pow_le_pow_right (Nat.zero_lt_of_lt lo.isLt) (by omega : i.val ≤ n)
  have place : l.d^i.val*l.d^i.val < 2^w := (Nat.mul_le_mul hiPow hiPow).trans_lt fit.endpoints
  have bound : singlePairTrials n l.d*l.blocks*2 = packetTrials n l.d l.blocks := by
    simp only [singlePairTrials,packetTrials,mul_pow]; ac_rfl
  have cnt : singlePairTrials n l.d*l.blocks*2 < 2^w := bound ▸ trials
  have h10 := (keep 10 (by decide) (by decide) (by decide)).trans hp.radix
  have h12 := (keep 12 (by decide) (by decide) (by decide)).trans hp.place
  have h13 := (keep 13 (by decide) (by decide) (by decide)).trans hp.blocks
  have h19 := (keep 19 (by decide) (by decide) (by decide)).trans hp.trials
  have h2 := (keep 2 (by decide) (by decide) (by decide)).trans hp.two
  have safe : packetRadices.fixedSafe w (readings pub) (.ofWords u mu) := by
    simp (config := {decide := true}) [packetRadices,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,
      Code.safeReadOnly,addressOp,addressOpFits,NatState.ofWords,h10,h12,h13,h19,h2,place,fit.square,cnt]
    omega
  apply (packetRadices.runFixed pub mac u mu safe).seq
  rintro v mv hv
  have regs : readings v = (packetRadices.fixedEval (readings pub) (.ofWords u mu)).reg :=
    congrArg NatState.reg hv
  have vm : readings mv = readings mu := congrArg NatState.mem hv
  have kv (j : Reg) (j11 : j ≠ 11) (j12 : j ≠ 12) (j19 : j ≠ 19) : readings v j = readings u j := by
    simp [regs,packetRadices,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,j11,j12,j19]
  have v11 : readings v 11 = l.d*l.d := by
    simp (config := {decide := true}) [regs,packetRadices,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,h10]
  have v12 : readings v 12 = (l.d*l.d)^i.val := by
    simp (config := {decide := true}) [regs,packetRadices,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,h12,mul_pow]
  have v19 : readings v 19 = packetTrials n l.d l.blocks := by
    simp (config := {decide := true}) [regs,packetRadices,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,h19,h13,h2,bound]
  have hw : 1 < 2^w := by have := fit.primary; omega
  obtain ⟨es,y,my,run,cap,res⟩ := parameters_run pub mac v mv n b h K s widthFit countFit strideFit hw
  obtain ⟨width,count,stride,ky,ym⟩ := res
  have litOne : readings y 57 = 1 := by
    exact parametersOne run hw
  refine ⟨es,y,my,run,cap,?_,ym.trans (vm.trans (mm.trans hm))⟩
  constructor
  all_goals first | exact width | exact count | exact stride | exact litOne | skip
  all_goals rw [ky _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  all_goals first | exact v11 | exact v12 | exact v19 | skip
  all_goals rw [kv _ (by decide) (by decide) (by decide)]
  all_goals first | exact u6 | exact u7 | exact u61 | skip
  all_goals rw [keep _ (by decide) (by decide) (by decide)]
  all_goals first
    | exact hp.two | exact hp.dim | exact hp.radix | exact hp.blocks | exact hp.bank
    | exact hp.cursor | exact hp.bits | exact (hold _ (by decide)).trans h0 | exact (hold _ (by decide)).trans h1
    | exact (hold _ (by decide)).trans left | exact (hold _ (by decide)).trans right

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowFinish

/-! # Returning from the native local row tally

The post-tally fragment restores the vertex cursor before scanning the actual
and declared rows. The strict-row return also undoes the orientation swap
used to tally the second set of singletons.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM CubeLengths

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- The five fixed instructions restore the cursor and prepare the two-array comparison. -/
theorem finish_run (r : Bank w) (m : Memory w) (n actual claimed saved : ℕ)
    (zero : readings r 0 = 0) (one : readings r 1 = 1) (dim : readings r 5 = n)
    (left : readings r 9 = actual) (right : readings r 59 = claimed) (cursor : readings r 61 = saved)
    (fit : n+1 < 2^w) :
    BoundedRun pub mac finish r m 5 (fun z =>
      z.reg 7 = saved ∧ z.reg 56 = 0 ∧ z.reg 57 = n+1 ∧ z.reg 58 = actual ∧
        z.reg 59 = claimed ∧ z.reg 60 = 1 ∧ z.mem = readings m) := by
  apply (finish.runFixed pub mac r m (by
    simp (config := {decide := true}) [finish,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,NatState.ofWords,dim,one,fit])).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [finish,Code.block,Code.fixedEval,Code.evalNat,addressOp,
    NatState.ofWords,zero,one,dim,left,right,cursor]

/-- Return and compare every computed count. Successful runs restore the original vertex
cursor, preserve memory and characterize exactly equality with the advertised row. -/
theorem finishCompare_run (r : Bank w) (m : Memory w) (n actual claimed saved : ℕ)
    (zero : readings r 0 = 0) (one : readings r 1 = 1) (dim : readings r 5 = n)
    (left : readings r 9 = actual) (right : readings r 59 = claimed) (cursor : readings r 61 = saved)
    (fit : n+1 < 2^w) (roomA : actual+(n+1) ≤ 2^w) (roomB : claimed+(n+1) ≤ 2^w) :
    TestRun pub mac (.seq finish compare) r m (5+((n+1)*(rowBody.slots+1)+1))
      (∀ j : Fin (n+1), readings m (actual+j.val) = readings m (claimed+j.val))
      (fun z => z.mem = readings m ∧ z.reg 7 = saved) := by
  let first := (finish_run pub mac r m n actual claimed saved zero one dim left right cursor fit).asTest
    (by decide)
  apply (first.seq (b := compare) (cb := (n+1)*(rowBody.slots+1)+1) (ob := ∀ j : Fin (n+1),
    readings m (actual+j.val) = readings m (claimed+j.val))
    (Q := fun z => z.mem = readings m ∧ z.reg 7 = saved) ?_).mono le_rfl (by simp) (fun _ h => h)
  intro t mt h
  obtain ⟨h7,h56,h57,h58,h59,h60,hmem⟩ := h
  change readings mt = readings m at hmem
  apply (compare_run pub mac t mt actual claimed (n+1) h56 h57 h58 h59 h60 roomA roomB).mono le_rfl
  · rw [hmem]
  · intro z kept
    exact ⟨kept.1.trans hmem,(kept.2 7 (by decide)).trans h7⟩

/-- Restoring the strict row's ordered endpoint registers costs three copies before
the same exact comparison. The scan returns the caller's cursor and preserves memory. -/
theorem swapFinishCompare_run (r : Bank w) (m : Memory w) (n actual claimed saved : ℕ)
    (zero : readings r 0 = 0) (one : readings r 1 = 1) (dim : readings r 5 = n)
    (left : readings r 9 = actual) (right : readings r 59 = claimed) (cursor : readings r 61 = saved)
    (fit : n+1 < 2^w) (roomA : actual+(n+1) ≤ 2^w) (roomB : claimed+(n+1) ≤ 2^w) :
    TestRun pub mac (.seq SingleTally.swap (.seq finish compare)) r m (3+(5+((n+1)*(rowBody.slots+1)+1)))
      (∀ j : Fin (n+1), readings m (actual+j.val) = readings m (claimed+j.val))
      (fun z => z.mem = readings m ∧ z.reg 7 = saved) := by
  have prep : BoundedRun pub mac SingleTally.swap r m 3 (fun z => z.reg 0 = 0 ∧ z.reg 1 = 1 ∧
      z.reg 5 = n ∧ z.reg 9 = actual ∧ z.reg 59 = claimed ∧ z.reg 61 = saved ∧ z.mem = readings m) := by
    apply (SingleTally.swap.runFixed pub mac r m (by
      simp [SingleTally.swap,Code.block,Code.fixedSafe,Code.safeReadOnly])).mono le_rfl
    rintro _ rfl
    simp (config := {decide := true}) [SingleTally.swap,Code.block,Code.fixedEval,Code.evalNat,
      NatState.ofWords,zero,one,dim,left,right,cursor]
  apply ((prep.asTest (by decide)).seq (b := .seq finish compare) (cb := 5+((n+1)*(rowBody.slots+1)+1))
    (ob := ∀ j : Fin (n+1), readings m (actual+j.val) = readings m (claimed+j.val))
    (Q := fun z => z.mem = readings m ∧ z.reg 7 = saved) ?_).mono le_rfl (by simp) (fun _ h => h)
  intro t mt h
  obtain ⟨hz,ho,hd,ha,hb,hc,hmem⟩ := h
  change readings mt = readings m at hmem
  simpa only [hmem] using finishCompare_run pub mac t mt n actual claimed saved hz ho hd ha hb hc
    fit roomA roomB

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamPrivateKeys

/-! # Bijection from physical private bits to the actual ordered team words

The team visits each directed symbol pair in ascending square-array order
and enters the local row program exactly when it owns the first symbol.
Two groups on the same team contribute their separate endpoint views.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical

variable {n d blocks h K : ℕ} {Team : Type*} [DecidableEq Team]
variable (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1))
variable (owner : Fin d → Team) (team : Team)

/-- Actual finite row block read by the selected team at the given square ordinal. -/
def teamBlock (q : Fin (d*d)) : List (Assignment.BitIndex b s select) :=
  let v := finProdFinEquiv.symm q
  if owner v.1 = team then rowPrivateKeys select i b s v else []

/-- Chronological private-key list of one team's outer symbol scan. -/
def teamPrivateKeys : List (Assignment.BitIndex b s select) :=
  (List.finRange (d*d)).flatMap (teamBlock b s select i owner team)

private theorem teamBlock_mem (q : Fin (d*d)) (k : Assignment.BitIndex b s select) :
    k ∈ teamBlock b s select i owner team q ↔
      privateView i k = some (finProdFinEquiv.symm q) ∧ owner (finProdFinEquiv.symm q).1 = team := by
  simp [teamBlock,rowPrivateKeys_mem,and_comm]

/-- The team's list is exhaustive exactly on its physical private routing fiber. -/
theorem teamPrivateKeys_mem (k : Assignment.BitIndex b s select) :
    k ∈ teamPrivateKeys b s select i owner team ↔ Assignment.route i owner k = .inr team := by
  simp only [teamPrivateKeys,List.mem_flatMap,List.mem_finRange,true_and,teamBlock_mem,route_private_iff_view]
  constructor
  · rintro ⟨q,hq⟩; exact ⟨_,hq⟩
  · rintro ⟨v,hv⟩; exact ⟨finProdFinEquiv v,by simpa only [Equiv.symm_apply_apply] using hv⟩

/-- Distinct directed endpoint views have disjoint private keys, including
when the same physical team enters both endpoint programs. -/
theorem teamPrivateKeys_nodup : (teamPrivateKeys b s select i owner team).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun q _ => ?_,(List.nodup_finRange (d*d)).imp ?_⟩
  · dsimp only [teamBlock]
    split <;> first | exact rowPrivateKeys_nodup .. | exact List.nodup_nil
  · intro q r ne
    exact List.disjoint_left.mpr fun k hq hr => ne (finProdFinEquiv.symm.injective (Option.some.inj
      (((teamBlock_mem ..).mp hq).1.symm.trans ((teamBlock_mem ..).mp hr).1)))

/-- Fixed-length arbitrary private tapes at every physical team. Lengths are
those of the actual local loops after the packet selectors are fixed. -/
abbrev TeamPrivateWords :=
  (t : Team) → {xs : List Bool // xs.length = (teamPrivateKeys b s select i owner t).length}

private def fiberKeys := (teamPrivateKeys b s select i owner team).attachWith
  (fun k => Assignment.route i owner k = .inr team) (fun _ hk => (teamPrivateKeys_mem ..).mp hk)

/-- A fixed private team word has exactly one labeling of its entire routed
fiber. The inverse reads the chronological index of each physical bit. -/
noncomputable def teamPrivateEquiv :
    ({k : Assignment.BitIndex b s select // Assignment.route i owner k = .inr team} → Bool) ≃
      {xs : List Bool // xs.length = (teamPrivateKeys b s select i owner team).length} := by
  classical
  let ks := fiberKeys b s select i owner team
  have cover (x : {k : Assignment.BitIndex b s select // Assignment.route i owner k = .inr team}) : x ∈ ks :=
    (List.mem_attachWith _ x).mpr ((teamPrivateKeys_mem ..).mpr x.property)
  have nd : ks.Nodup := List.Nodup.of_map Subtype.val
    (by simpa only [ks,fiberKeys,List.attachWith_map_subtype_val] using teamPrivateKeys_nodup b s select i owner team)
  let ord := List.Nodup.getEquivOfForallMemList ks nd cover
  have len : ks.length = (teamPrivateKeys b s select i owner team).length := List.length_attachWith ..
  refine ⟨fun f => ⟨ks.map f,by simp only [List.length_map,len]⟩,
    fun xs k => xs.val[(ord.symm k).val]'(by rw [xs.property,← len]; exact (ord.symm k).isLt),?_,?_⟩
  · intro f
    funext k
    simp only [List.getElem_map]
    exact congrArg f (ord.apply_symm_apply k)
  · intro xs
    apply Subtype.ext
    apply List.ext_getElem (by simpa only [List.length_map] using len.trans xs.property.symm)
    intro j hj _
    have hj' : j < ks.length := by simpa using hj
    have eq : ord.symm (ks[j]) = ⟨j,hj'⟩ := ord.symm_apply_apply ⟨j,hj'⟩
    simp [eq]

/-- One independent native team tape per private physical routing fiber. -/
noncomputable def privateWordsEquiv :
    PrivateBitChoices b s select i owner ≃ TeamPrivateWords b s select i owner :=
  Equiv.piCongrRight (fun t => teamPrivateEquiv b s select i owner t)

/-- Shared suffixes and actual private team words together represent every
physical choice, with a unique inverse even when strict rows are co-owned. -/
noncomputable def nativeWordsEquiv :
    Assignment.Choices b s select i owner ≃ StrictCrossWords b s select i × TeamPrivateWords b s select i owner :=
  (choiceWordsEquiv b s select i owner).trans ((Equiv.refl _).prodCongr (privateWordsEquiv b s select i owner))

/-- Reading the encoded team's private word amounts to looking up its ordered
list in the original distributed assignment. -/
theorem nativeWordsEquiv_private (f : Assignment.Choices b s select i owner) :
    (((nativeWordsEquiv b s select i owner) f).2 team).val =
      (teamPrivateKeys b s select i owner team).map (Assignment.lookup f) := by
  change (fiberKeys b s select i owner team).map (f (.inr team)) = _
  rw [← List.attachWith_map_subtype_val (fun k hk => (teamPrivateKeys_mem b s select i owner team k).mp hk),
    List.map_map]
  apply List.map_congr_left
  rintro ⟨k,hk⟩ _
  change f (.inr team) ⟨k,hk⟩ = Assignment.lookup f k
  have read (r : Assignment.Region d Team) (h : Assignment.route i owner k = r) :
      f r ⟨k,h⟩ = Assignment.lookup f k := by subst r; rfl
  exact read _ hk

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedRawPacketLoop

/-! # Recovering every copied selector chunk from a returning native packet scan

The induction follows the actual cursor and all its valid and skipped trials.
The shared selector prefix and all previously decoded physical packet cells
survive later writes to disjoint packet rectangles. No crossing input appears
in this induction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Physical Physical.Owned Cube.Tally VPVNP.BurstRAM DiagonalResidueRAM Owned OwnedVertex
open CellDispatch Physical.VertexIndex

variable {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem foreign_slot (p q : Packet n d blocks) (ne : p ≠ q) (base : ℕ)
    (j : Fin (selectorWidth n K h)) :
    let stride := bankWidth n b h K s
    let x := bankAt base stride p+j.val
    x < bankAt base stride q ∨ bankAt base stride q+stride ≤ x := by
  intro stride x
  have width : selectorWidth n K h ≤ stride := by dsimp [stride,bankWidth,supplyBase]; omega
  have diff := (fun he => ne (packetIndex_injective he) : packetIndex p ≠ packetIndex q)
  rcases lt_or_gt_of_ne diff with lo | hi
  · have step := Nat.mul_le_mul_right stride lo
    rw [Nat.succ_mul] at step
    exact .inl (by dsimp only [x,bankAt]; have := j.isLt; omega)
  · have step := Nat.mul_le_mul_right stride hi
    rw [Nat.succ_mul] at step
    exact .inr (by dsimp only [x,bankAt]; omega)

private def Seen (i : Fin (n+1)) (p : Symbols d) (base : ℕ) (chunks : Fin (packetTrials n d blocks) → List Bool)
    (k : ℕ) (m : Memory w) : Prop :=
  ∀ t : Fin (packetTrials n d blocks), ∀ ht : packetTrialValid t, t.val < k →
    ∃ u : Selector n K h, chunks t = selectorStream u ∧
      SelectorRead.Stored (readings m) (bankAt base (bankWidth n b h K s) (packetRowEquiv i p ⟨t,ht⟩).val) u

/-- A real returning local packet loop validates every selected raw prefix chunk,
places the same selector in its packet rectangle, and consumes the whole selector
prefix. All exterior source cells and outer low registers survive. -/
theorem rawPacketLoop_return (src : Set ℕ) (i : Fin (n+1)) (pair : Symbols d) (high : Bool)
    (base sel : ℕ) (chunks : Fin (packetTrials n d blocks) → List Bool) (orig : Bank w) (old : Memory w)
    (ready : packetReady (blocks := blocks) i pair (bankWidth n b h K s) base 0 (.ofWords orig old))
    (group : readings orig 3 = (if high then pair.val.2 else pair.val.1).val)
    (axis : readings orig 4 = i.val) (dim : readings orig 5 = n)
    (width : readings orig 8 = selectorWidth n K h) (count : readings orig 9 = Fintype.card (Selector n K h))
    (start : orig 36 = word w sel)
    (positive : 0 < bankWidth n b h K s) (keys : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (room : base+(d*d)^(n+1)*2*blocks*bankWidth n b h K s ≤ 2^w)
    (source : ∀ p : Packet n d blocks, p.1.1 i = pair → ∀ x ∈ src,
      x < bankAt base (bankWidth n b h K s) p ∨ bankAt base (bankWidth n b h K s) p+bankWidth n b h K s ≤ x)
    (length : ∀ t, packetTrialValid t → (chunks t).length = selectorWidth n K h)
    (bits : ∀ t, packetTrialValid t → Resident src old
      (sel+selectedPrefix (blocks := blocks) i pair t.val*selectorWidth n K h) (chunks t))
    {es t mt} (path : Runs pub mac (rowLoop (packetCandidate n) (ownedPacket n b h K s)) orig old es t mt) :
    (∀ j : Reg, j.val < 24 → j ≠ 18 → t j = orig j) ∧
      t 36 = word w (sel+(2*blocks*(d.choose 2)^n)*selectorWidth n K h) ∧ (∀ x ∈ src, mt x = old x) ∧
      ∀ k : Fin (packetTrials n d blocks), ∀ hk : packetTrialValid k,
        ∃ u : Selector n K h, chunks k = selectorStream u ∧ SelectorRead.Stored (readings mt)
          (bankAt base (bankWidth n b h K s) (packetRowEquiv i pair ⟨k,hk⟩).val) u := by
  let N := packetTrials n d blocks
  let stride := bankWidth n b h K s
  let offset (k : ℕ) := sel+selectedPrefix (blocks := blocks) i pair k*selectorWidth n K h
  let I (r : Bank w) (m : Memory w) := readings r 18 ≤ N ∧
    (∀ j : Reg, j.val < 24 → j ≠ 18 → r j = orig j) ∧ r 36 = word w (offset (readings r 18)) ∧
    (∀ x ∈ src, m x = old x) ∧ Seen (b := b) (h := h) (K := K) (s := s) i pair base chunks (readings r 18) m
  let body := Code.seq (packetCandidate n) (.seq (.ifEq 40 1 (ownedPacket n b h K s) .nop) (.binary .add 18 18 1))
  obtain ⟨r0,r1,r2,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19⟩ := ready
  have cap : N < 2^w := r19.symm.le.trans_lt (orig 19).isLt
  have step {r : Bank w} {m : Memory w} {gs z mz} (inv : I r m) (lt : r 18 < r 19)
      (run : Runs pub mac body r m gs z mz) : I z mz := by
    obtain ⟨_,persistent,selector,oldWords,seen⟩ := inv
    have low (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := congrArg Fin.val (persistent j hj hn)
    have bound : readings r 19 = N := (low _ (by decide) (by decide)).trans r19
    let k : Fin N := ⟨readings r 18,bound ▸ lt⟩
    let dest := base+trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val k.val*stride
    have space : dest+stride ≤ 2^w := by
      have hb := Nat.mul_le_mul_right stride (trialPacketIndex_lt i pair k)
      rw [Nat.succ_mul] at hb
      dsimp only [dest]
      change base+(d*d)^(n+1)*2*blocks*stride ≤ 2^w at room
      omega
    obtain ⟨_,v,mv,_,_,candidate,tail⟩ := seq_split run
    obtain ⟨_,y,my,_,_,branch,inc⟩ := seq_split tail
    have tested := (packetCandidate_run pub mac r m i pair k
      ((low _ (by decide) (by decide)).trans r0) ((low _ (by decide) (by decide)).trans r1)
      ((low _ (by decide) (by decide)).trans r2) ((low _ (by decide) (by decide)).trans r10)
      ((low _ (by decide) (by decide)).trans r11) ((low _ (by decide) (by decide)).trans r12)
      ((low _ (by decide) (by decide)).trans r13) ((low _ (by decide) (by decide)).trans r14)
      ((low _ (by decide) (by decide)).trans r15) ((low _ (by decide) (by decide)).trans r16)
      ((low _ (by decide) (by decide)).trans r17) rfl positive ((Nat.lt_add_of_pos_right positive).trans_le space)).asTest
        (packetCandidate_deterministic n)
    obtain ⟨addr,ori,_,flag,hold,same⟩ := (tested.sound candidate).2
    have keepV (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := (Fin.ext (hold j hj)).trans (persistent j hj hn)
    have srcV x hx := (Fin.ext (congrFun same x)).trans (oldWords x hx)
    have vsel := (candidate.keepsReg (packetCandidate_frame n).2.1).trans selector
    have unit : readings v 1 = 1 := (congrArg Fin.val (keepV _ (by decide) (by decide))).trans r1
    have eqFlag : v 40 = v 1 ↔ packetTrialValid k := by
      rw [Fin.ext_iff]
      change readings v 40 = readings v 1 ↔ _
      have fl : readings v 40 = if packetTrialValid k then 1 else 0 := flag
      by_cases ok : packetTrialValid k <;> simp [fl,unit,ok]
    have bump : Runs pub mac (.binary .add 18 18 1) y my [tick w] (bumpBank y 18) my := Runs.localStep _ rfl rfl
    obtain ⟨_,hz,hmz⟩ := inc.unique_of_deterministic (by decide) bump
    subst z
    subst mz
    obtain ⟨_,_,chosen⟩ := eq_split branch
    have advance (keep : ∀ j : Reg, j.val < 24 → y j = v j) :
        readings (bumpBank y 18) 18 = k.val+1 ∧
        ∀ j : Reg, j.val < 24 → j ≠ 18 → bumpBank y 18 j = orig j := by
      have h18 : readings y 18 = k.val := (congrArg Fin.val (keep 18 (by decide))).trans (hold 18 (by decide))
      have h1 : readings y 1 = 1 := (congrArg Fin.val (keep 1 (by decide))).trans unit
      refine ⟨?_,fun j hj hn => (Function.update_of_ne hn ..).trans ((keep j hj).trans (keepV j hj hn))⟩
      change ((bumpBank y 18) 18).val = k.val+1
      simp only [bumpBank,Function.update_self,Fin.val_add]
      change (y 18).val = k.val at h18
      change (y 1).val = 1 at h1
      rw [h18,h1,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt k.isLt cap)]
    by_cases ok : packetTrialValid k
    · rw [ite_eq_left (eqFlag.mpr ok)] at chosen
      let p := (packetRowEquiv i pair ⟨k,ok⟩).val
      have pr : p.1.1 i = pair := (packetRowEquiv i pair ⟨k,ok⟩).property
      have position : dest = bankAt base stride p := by dsimp only [dest,bankAt,p]; rw [trialPacketIndex_eq i pair ⟨k,ok⟩]
      have owner : OwnerInput (K := K) (h := h) p i high v := by
        refine ⟨pr ▸ (congrArg Fin.val (keepV 15 (by decide) (by decide))).trans r15,?_,?_,
          (congrArg Fin.val (keepV 4 (by decide) (by decide))).trans axis,
          (congrArg Fin.val (keepV 5 (by decide) (by decide))).trans dim,
          (congrArg Fin.val (keepV 8 (by decide) (by decide))).trans width,
          (congrArg Fin.val (keepV 9 (by decide) (by decide))).trans count⟩
        · exact ori.trans (selected_fields i pair k ok).2.2.1.symm
        · rw [groupSymbol,pr]
          exact (congrArg Fin.val (keepV 3 (by decide) (by decide))).trans group
      have wfit : selectorWidth n K h ≤ stride := by dsimp [stride,bankWidth,supplyBase]; omega
      obtain ⟨u,spelling,stored,next,keep,away⟩ := rawPacket_return src p i high (chunks k) (length k ok)
        (offset k.val) (bankAt base stride p) v mv owner vsel (position ▸ addr) keys (position ▸ space)
        ((bits k ok).congr srcV) (fun j hj he => by
          have side := source p pr _ he
          rw [length k ok] at hj
          change _ < bankAt base stride p ∨ bankAt base stride p+stride ≤ _ at side
          omega) chosen
      obtain ⟨adv,persist⟩ := advance (fun j hj => keep j (by omega))
      refine ⟨adv ▸ k.isLt,persist,?_,fun x hx => (away x (source p pr x hx)).trans (srcV x hx),?_⟩
      · change y 36 = word w (offset (readings (bumpBank y 18) 18))
        rw [adv]
        simpa only [offset,selectedPrefix_next,ite_eq_left ok,Nat.succ_mul,Nat.add_assoc] using next
      · intro a ha prev
        change a.val < readings (bumpBank y 18) 18 at prev
        rw [adv] at prev
        by_cases eqn : a=k
        · subst a; exact ⟨u,spelling,stored⟩
        have lt : a.val < k.val := by have := (Fin.val_ne_of_ne eqn); omega
        obtain ⟨prior,word,held⟩ := seen a ha lt
        refine ⟨prior,word,fun j => ?_⟩
        let a' := (packetRowEquiv i pair ⟨a,ha⟩).val
        have diff : a' ≠ p := fun eqn' => eqn (congrArg Subtype.val ((packetRowEquiv i pair).injective (Subtype.ext eqn')))
        exact (congrArg Fin.val (away _ (foreign_slot a' p diff base j))).trans ((congrFun same _).trans (held j))
    · rw [ite_eq_right (eqFlag.not.mpr ok)] at chosen
      have nop : Runs pub mac .nop v mv [tick w] v mv := Runs.localStep _ rfl rfl
      obtain ⟨_,eqR,eqM⟩ := chosen.unique_of_deterministic (by decide) nop
      subst y
      subst my
      obtain ⟨adv,persist⟩ := advance (fun _ _ => rfl)
      refine ⟨adv ▸ k.isLt,persist,?_,srcV,?_⟩
      · change v 36 = word w (offset (readings (bumpBank v 18) 18))
        rw [adv]
        simpa only [offset,selectedPrefix_next,ite_eq_right ok,Nat.add_zero] using vsel
      · intro a ha prev
        change a.val < readings (bumpBank v 18) 18 at prev
        rw [adv] at prev
        have ne : a ≠ k := fun eqn => ok (eqn ▸ ha)
        have lt : a.val < k.val := by have := Fin.val_ne_of_ne ne; omega
        obtain ⟨prior,word,held⟩ := seen a ha lt
        exact ⟨prior,word,fun j => (congrFun same _).trans (held j)⟩
  have initial : I orig old := by
    refine ⟨by rw [show readings orig 18 = 0 from r18]; exact Nat.zero_le _,
      fun _ _ _ => rfl,?_,fun _ _ => rfl,?_⟩
    · simpa [offset,show readings orig 18 = 0 from r18,selectedPrefix] using start
    · intro k _ hk
      change k.val < readings orig 18 at hk
      rw [show readings orig 18 = 0 from r18] at hk
      exact (Nat.not_lt_zero _ hk).elim
  obtain ⟨result,done⟩ := path.while_invariant 18 19 body I step rfl initial
  obtain ⟨bound,keep,cursor,words,seen⟩ := result
  have end19 : (t 19).val = N := (congrArg Fin.val (keep 19 (by decide) (by decide))).trans r19
  have final : readings t 18 = N := bound.antisymm (end19.symm.le.trans (le_of_not_gt done))
  exact ⟨keep,by simpa only [offset,final,N,selectedPrefix_end] using cursor,words,fun k hk => seen k hk (final ▸ k.isLt)⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end
