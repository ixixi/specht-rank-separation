module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0041
public import OAI.Computability.BorderVNP.PlaneProof.S0100
public import OAI.Computability.BorderVNP.PlaneProof.S0103
public import OAI.Computability.BorderVNP.PlaneProof.S0098
public import OAI.Computability.BorderVNP.PlaneProof.S0009
public import OAI.Computability.BorderVNP.PlaneProof.S0091
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0094

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingWireMessages

/-! # A bijection on the actual exterior wire assignment

For an unordered pair the RAM layout concatenates the common prefix, the leg
with the lower-numbered endpoint, the opposite leg, and the zero-padding
suffix. The two-leg order and the quotients agree with the computed addresses.
This identifies the physical processor-by-partner bit variables with precisely
the message variables used in the multiplicity proof.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

/-- A leg starts at an endpoint distinct from its relay. -/
theorem hop_ne_relay {R : ℕ} {hR : 2 < R} {width : Fin R → Fin R → ℕ}
    {u v : Fin R} (p : Hop hR width u v) : u ≠ v := by
  obtain ⟨j,i,hi⟩ := p
  by_cases h : u = j
  · simp only [pairBits,dite_eq_right (not_ne_iff.mpr h),Finset.notMem_empty] at hi
  · rw [pairBits,dite_eq_left h] at hi
    exact (Finset.mem_filter.mp hi).2 ▸ (relay_ne_endpoints hR h i).1.symm

/-- Geometry of the four consecutive regions in every unordered physical block. -/
structure WireLayout (R r link : ℕ) where
  /-- Enough teams for a nonempty relay pool. -/
  three : 2 < R
  /-- All teams use the same public unordered demand lists. -/
  width : Fin R → Fin R → ℕ
  /-- Length of the common broadcast in each block. -/
  header : ℕ
  /-- Both directed uses and the header fit in the real physical block. -/
  fits (b : Block R) : header + legLoad three width b.val.1 b.val.2 +
    legLoad three width b.val.2 b.val.1 ≤ r*link

namespace WireLayout

variable {R r link : ℕ} (L : WireLayout R r link)

/-- The number of unused physical bits on one block. -/
def slack (b : Block R) : ℕ :=
  r*link-(L.header+legLoad L.three L.width b.val.1 b.val.2+legLoad L.three L.width b.val.2 b.val.1)

/-- Every unused physical bit carries its unordered block and its suffix index. -/
abbrev Padding := (b : Block R) × Fin (L.slack b)

/-- The logical variable occupying a word of the physical unordered block. -/
abbrev Slot (b : Block R) :=
  Fin L.header ⊕ Hop L.three L.width b.val.1 b.val.2 ⊕
  Hop L.three L.width b.val.2 b.val.1 ⊕ Fin (L.slack b)

/-- The four regions, in the exact order tested by the word RAM. -/
def position (b : Block R) : L.Slot b ≃ Fin (r*link) :=
  let hi := (Equiv.sumCongr (legEquiv L.three L.width b.val.2 b.val.1) (Equiv.refl _)).trans finSumFinEquiv
  let lo := (Equiv.sumCongr (legEquiv L.three L.width b.val.1 b.val.2) hi).trans finSumFinEquiv
  ((Equiv.sumCongr (Equiv.refl _) lo).trans finSumFinEquiv).trans (finCongr (by
    dsimp [slack]
    have := L.fits b
    omega))

/-- Header bits occupy the unshifted prefix. -/
theorem position_header (b : Block R) (i : Fin L.header) :
    (L.position b (.inl i)).val = i.val := rfl

/-- Ordinal of a used leg with the lower team as its endpoint. -/
theorem position_low (b : Block R) (p : Hop L.three L.width b.val.1 b.val.2) :
    (L.position b (.inr (.inl p))).val = L.header + (legEquiv L.three L.width _ _ p).val := rfl

/-- Ordinal of a used leg with the higher team as its endpoint. -/
theorem position_high (b : Block R) (p : Hop L.three L.width b.val.2 b.val.1) :
    (L.position b (.inr (.inr (.inl p)))).val =
      L.header + (legLoad L.three L.width b.val.1 b.val.2 + (legEquiv L.three L.width _ _ p).val) := rfl

/-- Unused bits start immediately after both complete legs. -/
theorem position_padding (b : Block R) (i : Fin (L.slack b)) :
    (L.position b (.inr (.inr (.inr i)))).val =
      L.header + (legLoad L.three L.width b.val.1 b.val.2 +
        (legLoad L.three L.width b.val.2 b.val.1 + i.val)) := rfl

/-- The actual bit-coordinate space, per block, is processor number times
local link position in row-major order. -/
def coordinates (b : Block R) : L.Slot b ≃ Fin r × Fin link :=
  (L.position b).trans finProdFinEquiv.symm

/-- The typed message value in each of the four regions. -/
def regionValues (m : Messages L.three L.width (Fin L.header → Bool) L.Padding)
    (b : Block R) : L.Slot b → Bool :=
  Sum.elim (m.broadcast b) (Sum.elim (m.hop b.val.1 b.val.2)
    (Sum.elim (m.hop b.val.2 b.val.1) (fun i ↦ m.padding ⟨b,i⟩)))

/-- Recover a typed message from the bit values on the four regions. -/
def fromRegions (value : (b : Block R) → L.Slot b → Bool) :
    Messages L.three L.width (Fin L.header → Bool) L.Padding where
  broadcast b i := value b (.inl i)
  hop u v p := if h : u < v then value ⟨(u,v),h⟩ (.inr (.inl p))
    else if h' : v < u then value ⟨(v,u),h'⟩ (.inr (.inr (.inl p)))
    else false
  padding i := value i.1 (.inr (.inr (.inr i.2)))

private theorem values_fromRegions (value : (b : Block R) → L.Slot b → Bool) :
    L.regionValues (L.fromRegions value) = value := by
  funext b s
  rcases s with a | a | a | a
  · rfl
  · simp [regionValues,fromRegions,b.property]
  · simp [regionValues,fromRegions,b.property,not_lt.mpr b.property.le]
  · rfl

private theorem from_regionValues (m : Messages L.three L.width (Fin L.header → Bool) L.Padding) :
    L.fromRegions (L.regionValues m) = m := by
  cases m with
  | mk broadcast hop pad =>
    unfold fromRegions
    congr 1
    funext u v p
    rcases lt_or_gt_of_ne (hop_ne_relay p) with h | h
    · simp [regionValues,h]
    · simp [regionValues,h,not_lt.mpr h.le]

/-- No physical wire bits or message variables are gained or lost when
partitioning the actual exterior array into common headers, both legs, and padding. -/
def exteriorEquiv : (Block R × Fin r × Fin link → Bool) ≃
    Messages L.three L.width (Fin L.header → Bool) L.Padding where
  toFun ext := L.fromRegions (fun b s ↦ ext (b,L.coordinates b s))
  invFun m := fun x ↦ L.regionValues m x.1 ((L.coordinates x.1).symm x.2)
  left_inv ext := by
    funext x
    dsimp only
    rw [L.values_fromRegions]
    simp
  right_inv m := by
    have h : (fun b s ↦ L.regionValues m b ((L.coordinates b).symm (L.coordinates b s))) =
        L.regionValues m := by funext b s; simp
    dsimp only
    rw [h,L.from_regionValues]

/-- Every logical term has exactly one actual exterior bit assignment, with
all unused wire bits forced to zero by the checked message conditions. -/
theorem existsUnique_exterior (fixedBlock : Block R) (header : Fin L.header → Bool)
    (sourceHigh : Fin R → Fin R → ℕ → Bool) (payload : Fin R → Fin R → ℕ → Bool) :
    ∃! ext : Block R × Fin r × Fin link → Bool,
      Checks L.three L.width fixedBlock header sourceHigh payload (L.exteriorEquiv ext) := by
  obtain ⟨m,valid,unique⟩ := existsUnique_messages (Pad := L.Padding) L.three L.width fixedBlock
    header sourceHigh payload
  exact ⟨L.exteriorEquiv.symm m,by simpa using valid, fun ext h ↦
    L.exteriorEquiv.injective (by simpa using unique (L.exteriorEquiv ext) h)⟩

end WireLayout
end Routing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryBroadcast

/-! # Actual reserved broadcast positions for the adaptive profile history

Child transcripts are consecutive, in child order, followed by the local
profile pins in the supplied directory order. The unused tail of the reserved
bank is forced to zero. The exact outer history index is therefore equivalent
to a passing physical word in the auxiliary field of the evaluation header.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Packing VPVNP.VerifierNetwork

/-- Length of the concatenation of the child transcripts and local pin words. -/
def broadcastWidth (k : ℕ) (width : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => k*broadcastWidth k width n + width n

/-- Child-major recursive numbering of physical profile slots. The ordering of
each node's own fixed pins is supplied by its actual site descriptor. -/
def broadcastOrder {G : ℕ → Type} (k : ℕ) (width : ℕ → ℕ) (order : ∀ j, G j ≃ Fin (width j)) :
    (n : ℕ) → Slot k G n ≃ Fin (broadcastWidth k width n)
  | 0 => ⟨Empty.elim,Fin.elim0,(fun j => nomatch j),(fun j => Fin.elim0 j)⟩
  | n+1 =>
    let children := ((Equiv.refl (Fin k)).prodCongr (broadcastOrder k width order n)).trans finProdFinEquiv
    (children.sumCongr (order n)).trans finSumFinEquiv

/-- Exact active width used by the packed-history circuit's accounting theorem. -/
theorem broadcastWidth_eq_card {G : ℕ → Type} [∀ j, Fintype (G j)] (k : ℕ) (width : ℕ → ℕ)
    (order : ∀ j, G j ≃ Fin (width j)) (n : ℕ) :
    broadcastWidth k width n = Fintype.card (Slot k G n) := by
  simpa only [Fintype.card_fin] using (Fintype.card_congr (broadcastOrder k width order n)).symm

variable {α : Type*} {active reserve : ℕ}

/-- Place the actual bit at its directory position and force every unused slot to zero. -/
def paddedProfile (order : α ≃ Fin active) (bits : α → Bool) (i : Fin reserve) : Bool :=
  if h : i.val < active then bits (order.symm ⟨i.val,h⟩) else false

/-- Recover active bits from their assigned physical positions. -/
def readProfile (order : α ≃ Fin active) (fit : active ≤ reserve) (word : Fin reserve → Bool) : α → Bool :=
  fun i => word ((order i).castLE fit)

/-- Accept exactly the flag-tested active profile with a canonically zero padding tail. -/
def validProfile (order : α ≃ Fin active) (fit : active ≤ reserve) (ok : (α → Bool) → Prop)
    (word : Fin reserve → Bool) : Prop :=
  ok (readProfile order fit word) ∧ ∀ i, active ≤ i.val → word i = false

/-- Padded physical bank words satisfying the flag and padding test have exactly
the same valid choices as the original active slot bank. -/
def acceptedPadded (order : α ≃ Fin active) (fit : active ≤ reserve) (ok : (α → Bool) → Prop) :
    {bits : α → Bool // ok bits} ≃ {word : Fin reserve → Bool // validProfile order fit ok word} := by
  have rd (bits : α → Bool) : readProfile order fit (paddedProfile order bits) = bits := by
    funext i
    simp only [readProfile,paddedProfile,Fin.val_castLE,dite_eq_left (order i).isLt,Fin.eta,Equiv.symm_apply_apply]
  refine ⟨fun b => ⟨paddedProfile order b.val,(rd b.val).symm ▸ b.property,fun i hi => dite_eq_right (not_lt.mpr hi)⟩,
    fun w => ⟨readProfile order fit w.val,w.property.1⟩,fun b => Subtype.ext (rd b.val),fun w => ?_⟩
  apply Subtype.ext
  funext i
  by_cases h : i.val < active
  · simp [paddedProfile,readProfile,h]
  · exact (dite_eq_right h).trans (w.property.2 i (Nat.le_of_not_gt h)).symm

/-- Convert any checked history equivalence, including one obtained by restricting
the physical states to their width capacities, to the same reserved broadcast bank. -/
def acceptedBroadcastOfEquiv {I : Type*} (order : α ≃ Fin active) (fit : active ≤ reserve)
    (ok : (α → Bool) → Prop) (checked : I ≃ {bits : α → Bool // ok bits}) :
    I ≃ {word : Fin reserve → Bool // validProfile order fit ok word} :=
  checked.trans (acceptedPadded order fit ok)

variable {K T : ℕ} {A : ℕ → Type*} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
  {σ : Type*} [Fintype σ]

/-- Each genuine dependent outer pack history corresponds to exactly one accepted
fixed-width physical broadcast word. The flag is the actual compiled outer circuit's
test on the child-major ordering, including all the local epoch checks. -/
noncomputable def acceptedOuterBroadcast (bottom : A 0) (epoch : ∀ j, (Fin K → A j) → ProfileSum (A (j+1)))
    (C : Codec (outerSystem T epoch) G) (rep : Represents A W) (step : Steps K T W G)
    (correct : LocalCorrect C rep step) (f : Frame σ (W 0)) (x : σ → Bool) (hx : rep 0 (f.eval x) bottom)
    (width : ℕ → ℕ) (order : ∀ j, G j ≃ Fin (width j)) (fit : broadcastWidth K width T ≤ reserve) :
    (packHistory bottom epoch T).Index ≃
      {word : Fin reserve → Bool // validProfile (broadcastOrder K width order T) fit
        (fun g => flag step T le_rfl (repeatLeaf K f T) x g = true) word} :=
  acceptedBroadcastOfEquiv _ fit _ (acceptedOuter bottom epoch C rep step correct f x hx)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryOuterReadout

/-! # Public transcript sum of an iterated physical pack expansion -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing Crossing VPVNP.VerifierNetwork
open scoped Classical

variable {K T : ℕ} {A : ℕ → Type*} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
variable {σ R : Type*} [Fintype σ] [AddCommMonoid R]

/-- A public bit assignment contributes the value of its actual outer physical pack.
Invalid assignments contribute zero, and the whole sum reproduces precisely the
manuscript's dependent packHistory with its original multiplicities. -/
theorem sum_outer (bottom : A 0) (epoch : ∀ t, (Fin K → A t) → ProfileSum (A (t+1)))
    (C : Codec (outerSystem T epoch) G) (rep : Represents A W) (step : Steps K T W G)
    (ok : LocalCorrect C rep step) (f : Frame σ (W 0)) (x : σ → Bool) (h : rep 0 (f.eval x) bottom)
    (readout : (W T → Bool) → R) (value : A T → R) (hr : ∀ z s, rep T z s → readout z = value s) :
    (∑ g : Slot K G T → Bool, if flag step T le_rfl (repeatLeaf K f T) x g then
      readout (output step T le_rfl (repeatLeaf K f T) x g) else 0) =
      ∑ q, value ((packHistory bottom epoch T).term q) := by
  have hl (n : ℕ) : LeafState rep x n (repeatLeaf K bottom n) (repeatLeaf K f n) := by
    induction n with
    | zero => exact h
    | succ n ih => exact fun _ => ih
  rw [sum_transcripts C rep step ok T le_rfl _ _ x (hl T) readout value hr]
  rw [← (outerEquiv bottom epoch T le_rfl).sum_comp]
  exact Finset.sum_congr rfl fun q _ => congrArg value (outerEquiv_state bottom epoch T le_rfl q).symm

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedAddress

/-! # Native address preparation on one local packet trial

The unmodified low registers carry the alphabet, grouping-coordinate power,
block count, two ordered symbols, bank stride, base, and local cursor. The
fragment returns the packet base in register 24, its orientation in 25,
its stable index in 26 and its other-coordinate digit string in 29.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube.Physical.Owned

/-- Prepare the packet index and bank address from the current owned-row cursor. -/
def preparePacket : Code := .block [
  .binary .mod 28 18 13, .binary .div 29 18 13,
  .binary .mod 25 29 2, .binary .div 29 29 2,
  .binary .mul 30 14 10, .binary .add 30 30 15,
  .binary .mod 31 29 12, .binary .div 32 29 12,
  .binary .mul 32 11 32, .binary .add 32 30 32, .binary .mul 32 12 32,
  .binary .add 26 31 32, .binary .mul 26 26 2, .binary .add 26 26 25,
  .binary .mul 26 26 13, .binary .add 26 26 28, .binary .mul 24 26 16,
  .binary .add 24 17 24]

private theorem partsFit {w d place blocks lo hi t stride base : ℕ}
    (hp : 0 < place) (hb : 0 < blocks) (hs : 0 < stride)
    (bound : base + trialPacketIndex d place blocks lo hi t * stride < 2^w) :
    let x := t / blocks / 2
    let v := lo*d+hi
    let y := d*d*(x/place)
    let z := place*(v+y)
    let a := x%place+z
    let o := a*2+t/blocks%2
    let k := o*blocks+t%blocks
    lo*d < 2^w ∧ v < 2^w ∧ y < 2^w ∧ v+y < 2^w ∧ z < 2^w ∧
      a < 2^w ∧ a*2 < 2^w ∧ o < 2^w ∧ o*blocks < 2^w ∧ k < 2^w ∧ k*stride < 2^w := by
  dsimp only
  unfold trialPacketIndex insertDigit at bound
  have left (x y : ℕ) (hy : 0 < y) : x ≤ x*y := Nat.le_mul_of_pos_right _ hy
  have right (x y : ℕ) (hy : 0 < y) : x ≤ y*x := Nat.le_mul_of_pos_left _ hy
  generalize hx : t / blocks / 2 = x at *
  generalize hq : d*d*(x/place) = y at *
  generalize ho : t/blocks%2 = o at *
  generalize hr : t%blocks = r at *
  have h₁ := left (((x%place+place*(lo*d+hi+y))*2+o)*blocks+r) stride hs
  have h₂ := left ((x%place+place*(lo*d+hi+y))*2+o) blocks hb
  have h₃ := right (lo*d+hi+y) place hp
  omega

/-- The eighteen native operations return the global packet address and retain
the registers below 24 and the entire memory. The single allocation bound covers
all products and sums in the calculation. -/
theorem preparePacket_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {d place blocks lo hi trial stride base : ℕ}
    (r2 : readings s 2 = 2) (r10 : readings s 10 = d) (r11 : readings s 11 = d*d)
    (r12 : readings s 12 = place) (r13 : readings s 13 = blocks)
    (r14 : readings s 14 = lo) (r15 : readings s 15 = hi)
    (r16 : readings s 16 = stride) (r17 : readings s 17 = base) (r18 : readings s 18 = trial)
    (hp : 0 < place) (hb : 0 < blocks) (hs : 0 < stride)
    (bound : base + trialPacketIndex d place blocks lo hi trial * stride < 2^w) :
    BoundedRun pub macros preparePacket s m 18 (fun z =>
      let k := trialPacketIndex d place blocks lo hi trial
      z.reg 24 = base+k*stride ∧ z.reg 25 = trial/blocks%2 ∧ z.reg 26 = k ∧
      z.reg 29 = trial/blocks/2 ∧ (∀ j : Reg, j.val < 24 → z.reg j = readings s j) ∧
      z.mem = readings m) := by
  let st := NatState.ofWords s m
  have fit := partsFit hp hb hs bound
  dsimp only at fit
  have safe : preparePacket.fixedSafe w (readings pub) st := by
    simp (config := {decide := true}) [preparePacket, Code.block, Code.fixedSafe, Code.safeReadOnly,
      Code.fixedEval, Code.evalNat, addressOp, addressOpFits, st, NatState.ofWords,
      r2,r10,r11,r12,r13,r14,r15,r16,r17,r18, hp, hb]
    unfold trialPacketIndex insertDigit at bound
    tauto
  apply (preparePacket.runFixed pub macros s m safe).mono (by decide)
  intro z hz
  subst z
  refine ⟨?_,?_,?_,?_,fun j hj => preparePacket.fixedEval_protected _ st (by decide) j hj, rfl⟩ <;>
    simp (config := {decide := true}) [preparePacket, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, NatState.ofWords, r2,r10,r11,r12,r13,r14,r15,r16,r17,r18,
      trialPacketIndex, insertDigit]

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedEndpoints

/-! # Native endpoint addresses of a singleton trial

The ordered row symbols are inserted into the two tail addresses before the
singleton filter tests the pair. These are exactly the public base-`d` codes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

/-- Both native endpoint addresses coincide with the full public product labels
of the trial, including labels on a diagonal row. -/
theorem singleEndpointCodes {n d : ℕ} (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d)) :
    let u := (singleOrderedPairs i a b t).val
    (finFunctionFinEquiv u.1).val = insertDigit d (d^i.val) a.val (t.val / d^n) ∧
      (finFunctionFinEquiv u.2).val = insertDigit d (d^i.val) b.val (t.val % d^n) := by
  change (finFunctionFinEquiv (i.insertNth (α := fun _ => Fin d) a
    (finFunctionFinEquiv.symm (finProdFinEquiv.symm t).1))).val = _ ∧
    (finFunctionFinEquiv (i.insertNth (α := fun _ => Fin d) b
    (finFunctionFinEquiv.symm (finProdFinEquiv.symm t).2))).val = _
  rw [rank_insertNth, rank_insertNth, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ⟨rfl,rfl⟩

end Cube.Physical.Owned

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube.Physical.Owned

/-- Insert each fixed grouping symbol into the corresponding quotient or remainder
tail. Outputs 24 and 25 are the public labels, 29 and 30 their unmodified tails. -/
def prepareSingle : Code := .block [
  .binary .div 29 18 11, .binary .mod 30 18 11,
  .binary .mod 31 29 12, .binary .div 32 29 12, .binary .mul 32 10 32,
  .binary .add 32 14 32, .binary .mul 32 12 32, .binary .add 24 31 32,
  .binary .mod 31 30 12, .binary .div 32 30 12, .binary .mul 32 10 32,
  .binary .add 32 15 32, .binary .mul 32 12 32, .binary .add 25 31 32]

private theorem digitFits {d p a t limit : ℕ} (hp : 0 < p)
    (hf : insertDigit d p a t < limit) :
    d*(t/p) < limit ∧ a+d*(t/p) < limit ∧ p*(a+d*(t/p)) < limit := by
  have := Nat.le_mul_of_pos_left (a+d*(t/p)) hp
  unfold insertDigit at hf
  omega

/-- Exact fourteen-tick preparation. Only the actual endpoint codes have to
fit; all intermediate natural products and sums then fit as well. -/
theorem prepareSingle_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {d place tails a b trial : ℕ}
    (r10 : readings s 10 = d) (r11 : readings s 11 = tails) (r12 : readings s 12 = place)
    (r14 : readings s 14 = a) (r15 : readings s 15 = b) (r18 : readings s 18 = trial)
    (hp : 0 < place) (ht : 0 < tails)
    (srcFit : insertDigit d place a (trial/tails) < 2^w)
    (dstFit : insertDigit d place b (trial%tails) < 2^w) :
    BoundedRun pub macros prepareSingle s m 14 (fun z =>
      z.reg 24 = insertDigit d place a (trial/tails) ∧
      z.reg 25 = insertDigit d place b (trial%tails) ∧ z.reg 29 = trial/tails ∧
      z.reg 30 = trial%tails ∧ (∀ j : Reg, j.val < 24 → z.reg j = readings s j) ∧ z.mem = readings m) := by
  let st := NatState.ofWords s m
  have hs := digitFits hp srcFit
  have hd := digitFits hp dstFit
  have safe : prepareSingle.fixedSafe w (readings pub) st := by
    simp (config := {decide := true}) [prepareSingle, Code.block, Code.fixedSafe, Code.safeReadOnly,
      Code.fixedEval, Code.evalNat, addressOp, addressOpFits, st, NatState.ofWords,
      r10,r11,r12,r14,r15,r18,hp,ht]
    unfold insertDigit at srcFit dstFit
    tauto
  apply (prepareSingle.runFixed pub macros s m safe).mono (by decide)
  intro z hz
  subst z
  refine ⟨?_,?_,?_,?_,fun j hj => prepareSingle.fixedEval_protected _ st (by decide) j hj, rfl⟩ <;>
    simp (config := {decide := true}) [prepareSingle, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, NatState.ofWords, r10,r11,r12,r14,r15,r18,insertDigit]

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedFilter

/-! # Native validity tests for packet and singleton row counters

The fixed dimension is unrolled in the instruction table. Packet trials check
that the two symbols in each remaining digit increase. Singleton trials first
compare the grouping symbols and then the remaining endpoint digits. Neither
scan allocates or touches shared memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube.Physical.Owned

/-- Every pair digit in the remaining packet label has increasing symbols. -/
abbrev strictDigits (n d x : ℕ) : Prop :=
  ∀ j : Fin n, let v := x / (d*d)^j.val % (d*d)
               v / d < v % d

/-- The two remaining endpoint labels share a symbol. -/
abbrev commonDigits (n d x y : ℕ) : Prop :=
  ∃ j : Fin n, x / d^j.val % d = y / d^j.val % d

/-- The packet filter reads exactly the other-coordinate fields of the owned
mixed-radix counter. -/
theorem strictDigits_iff_trial {n d blocks : ℕ} (t : Fin (packetTrials n d blocks)) :
    strictDigits n d (t.val / blocks / 2) ↔ packetTrialValid t := by
  apply forall_congr' fun j => ?_
  change _ ↔ ((packetDigits n d blocks t).1.1 j).1.val < ((packetDigits n d blocks t).1.1 j).2.val
  rw [((packetDigits_values t).2.2 j).1, ((packetDigits_values t).2.2 j).2]

/-- The singleton test combines equality at the grouping coordinate with
agreement among the candidate's remaining source and destination digits. -/
theorem commonDigits_iff_trial {n d : ℕ} (i : Fin (n+1)) (a b : Fin d)
    (t : Fin (singlePairTrials n d)) :
    (a.val = b.val ∨ commonDigits n d (t.val / d^n) (t.val % d^n)) ↔
      singleTrialValid i a b t := by
  rw [singleTrialValid_iff, Fin.ext_iff]
  apply or_congr_right
  apply exists_congr fun j => ?_
  rw [Fin.ext_iff, (singleOtherLabels_values t j).1, (singleOtherLabels_values t j).2]

private theorem strict_succ (n d x : ℕ) :
    strictDigits (n+1) d x ↔ x % (d*d) / d < x % (d*d) % d ∧ strictDigits n d (x / (d*d)) := by
  unfold strictDigits
  rw [Fin.forall_fin_succ]
  simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]

private theorem common_succ (n d x y : ℕ) :
    commonDigits (n+1) d x y ↔ x%d = y%d ∨ commonDigits n d (x/d) (y/d) := by
  unfold commonDigits
  rw [Fin.exists_fin_succ]
  simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]

private def packetStep : Code := .block [
  .binary .mod 41 29 11, .binary .div 29 29 11, .binary .div 42 41 10, .binary .mod 43 41 10]

/-- Set register 40 to one iff every remaining packet symbol pair increases. -/
def packetFilter : ℕ → Code
  | 0 => .copy 40 1
  | n+1 => .seq packetStep (.ifLt 42 43 (packetFilter n) (.copy 40 0))

private def singleStep : Code := .block [
  .binary .mod 41 29 10, .binary .mod 42 30 10, .binary .div 29 29 10, .binary .div 30 30 10]

private def singleTail : ℕ → Code
  | 0 => .copy 40 0
  | n+1 => .seq singleStep (.ifEq 41 42 (.copy 40 1) (singleTail n))

/-- Set register 40 to one iff the endpoint labels share a coordinate. -/
def singleFilter (n : ℕ) : Code := .ifEq 14 15 (.copy 40 1) (singleTail n)

/-- The complete packet test has a linear opcode count. -/
theorem packetFilter_slots (n : ℕ) : (packetFilter n).slots = 6*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => change 4 + (1 + (packetFilter n).slots + 1) = _; omega

private theorem singleTail_slots (n : ℕ) : (singleTail n).slots = 6*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => change 4 + (1 + 1 + (singleTail n).slots) = _; omega

/-- The complete singleton test has a linear opcode count. -/
theorem singleFilter_slots (n : ℕ) : (singleFilter n).slots = 6*n+3 := by
  change 1+1+(singleTail n).slots = _
  rw [singleTail_slots]
  omega

/-- The packet filter preserves all low registers, including the packet base,
orientation, and global index returned by address preparation. -/
theorem packetFilter_protects (n : ℕ) {k : ℕ} (hk : k ≤ 29) : (packetFilter n).protects k = true := by
  induction n <;> simp [packetFilter, packetStep, Code.block, Code.protects, *] <;> omega

private theorem singleTail_protects (n : ℕ) {k : ℕ} (hk : k ≤ 29) : (singleTail n).protects k = true := by
  induction n <;> simp [singleTail, singleStep, Code.block, Code.protects, *] <;> omega

/-- Both prepared endpoint addresses survive the singleton test. -/
theorem singleFilter_protects (n : ℕ) {k : ℕ} (hk : k ≤ 29) : (singleFilter n).protects k = true := by
  simp [singleFilter, Code.protects, singleTail_protects n hk]
  omega

/-- The packet test has one deterministic control path on each register bank. -/
theorem packetFilter_deterministic (n : ℕ) : (packetFilter n).deterministic = true := by
  induction n <;> simp [packetFilter, packetStep, Code.block, Code.deterministic, *]

private theorem singleTail_deterministic (n : ℕ) : (singleTail n).deterministic = true := by
  induction n <;> simp [singleTail, singleStep, Code.block, Code.deterministic, *]

/-- The singleton test has one deterministic control path on each register bank. -/
theorem singleFilter_deterministic (n : ℕ) : (singleFilter n).deterministic = true := by
  simp [singleFilter, Code.deterministic, singleTail_deterministic]

private theorem packet_correct {w : ℕ} (env : Arg → ℕ) (n : ℕ) (z : NatState) {d x : ℕ}
    (h0 : z.reg 0 = 0) (h1 : z.reg 1 = 1) (h10 : z.reg 10 = d) (h11 : z.reg 11 = d*d)
    (hx : z.reg 29 = x) (hd : 0 < d) :
    (packetFilter n).fixedSafe w env z ∧
      ((packetFilter n).fixedEval env z).reg 40 = (if strictDigits n d x then 1 else 0) ∧
      ((packetFilter n).fixedEval env z).mem = z.mem := by
  induction n generalizing x z with
  | zero => simp [packetFilter, Code.fixedSafe, Code.safeReadOnly, Code.fixedEval, Code.evalNat, h1]
  | succ n ih =>
    let t := packetStep.fixedEval env z
    have keep (j : Reg) (hj : j.val < 29) : t.reg j = z.reg j :=
      packetStep.fixedEval_protected env z (by decide) j hj
    have safe : packetStep.fixedSafe w env z := by
      simp (config := {decide := true}) [packetStep, Code.block, Code.fixedSafe, Code.safeReadOnly,
        Code.fixedEval, Code.evalNat, addressOpFits, h10,h11, hd, Nat.mul_pos hd hd]
    have fields : t.reg 29 = x/(d*d) ∧ t.reg 42 = x%(d*d)/d ∧ t.reg 43 = x%(d*d)%d := by
      simp (config := {decide := true}) [t,packetStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,hx,h10,h11]
    have tail := ih t ((keep 0 (by decide)).trans h0) ((keep 1 (by decide)).trans h1)
      ((keep 10 (by decide)).trans h10) ((keep 11 (by decide)).trans h11) fields.1
    change (packetStep.fixedSafe w env z ∧
        (if t.reg 42 < t.reg 43 then (packetFilter n).fixedSafe w env t else True)) ∧
      (if t.reg 42 < t.reg 43 then (packetFilter n).fixedEval env t else
        (Code.copy 40 0).fixedEval env t).reg 40 = _ ∧
      (if t.reg 42 < t.reg 43 then (packetFilter n).fixedEval env t else
        (Code.copy 40 0).fixedEval env t).mem = _
    have hm : t.mem = z.mem := rfl
    rw [fields.2.1, fields.2.2]
    by_cases h : x%(d*d)/d < x%(d*d)%d
    · simpa only [strict_succ, h, ite_true, true_and] using And.intro (And.intro safe tail.1)
        (And.intro tail.2.1 (tail.2.2.trans hm))
    · simp only [strict_succ, h, ite_false, false_and, safe, and_true, Code.fixedEval,
        Code.evalNat, Function.update_self, (keep 0 (by decide)).trans h0, hm]

private theorem single_correct {w : ℕ} (env : Arg → ℕ) (n : ℕ) (z : NatState) {d x y : ℕ}
    (h0 : z.reg 0 = 0) (h1 : z.reg 1 = 1) (h10 : z.reg 10 = d)
    (hx : z.reg 29 = x) (hy : z.reg 30 = y) (hd : 0 < d) :
    (singleTail n).fixedSafe w env z ∧
      ((singleTail n).fixedEval env z).reg 40 = (if commonDigits n d x y then 1 else 0) ∧
      ((singleTail n).fixedEval env z).mem = z.mem := by
  induction n generalizing x y z with
  | zero => simp [singleTail, Code.fixedSafe, Code.safeReadOnly, Code.fixedEval, Code.evalNat, h0]
  | succ n ih =>
    let t := singleStep.fixedEval env z
    have keep (j : Reg) (hj : j.val < 29) : t.reg j = z.reg j :=
      singleStep.fixedEval_protected env z (by decide) j hj
    have safe : singleStep.fixedSafe w env z := by
      simp (config := {decide := true}) [singleStep, Code.block, Code.fixedSafe, Code.safeReadOnly,
        Code.fixedEval, Code.evalNat, addressOpFits, h10, hd]
    have fields : t.reg 29 = x/d ∧ t.reg 30 = y/d ∧ t.reg 41 = x%d ∧ t.reg 42 = y%d := by
      simp (config := {decide := true}) [t,singleStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,hx,hy,h10]
    have tail := ih t ((keep 0 (by decide)).trans h0) ((keep 1 (by decide)).trans h1)
      ((keep 10 (by decide)).trans h10) fields.1 fields.2.1
    change (singleStep.fixedSafe w env z ∧
        (if t.reg 41 = t.reg 42 then True else (singleTail n).fixedSafe w env t)) ∧
      (if t.reg 41 = t.reg 42 then (Code.copy 40 1).fixedEval env t else
        (singleTail n).fixedEval env t).reg 40 = _ ∧
      (if t.reg 41 = t.reg 42 then (Code.copy 40 1).fixedEval env t else
        (singleTail n).fixedEval env t).mem = _
    have hm : t.mem = z.mem := rfl
    rw [fields.2.2.1, fields.2.2.2]
    by_cases h : x%d = y%d
    · simp [h, safe, common_succ, Code.fixedEval, Code.evalNat, (keep 1 (by decide)).trans h1, hm]
    · simpa [h, common_succ, hm] using And.intro (And.intro safe tail.1)
        (And.intro tail.2.1 (tail.2.2.trans hm))

/-- Run the native packet filter at word width `w`. The divisor hypotheses
are the only arithmetic guards. All memory and all registers below 29 survive. -/
theorem packetFilter_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (n : ℕ) {d x : ℕ}
    (r0 : readings s 0 = 0) (r1 : readings s 1 = 1) (r10 : readings s 10 = d)
    (r11 : readings s 11 = d*d) (r29 : readings s 29 = x) (hd : 0 < d) :
    BoundedRun pub macros (packetFilter n) s m (6*n+1) (fun z =>
      z.reg 40 = (if strictDigits n d x then 1 else 0) ∧
      (∀ j : Reg, j.val < 29 → z.reg j = readings s j) ∧ z.mem = readings m) := by
  let st := NatState.ofWords s m
  have hc := packet_correct (w := w) (readings pub) n st r0 r1 r10 r11 r29 hd
  apply ((packetFilter n).runFixed pub macros s m hc.1).mono (packetFilter_slots n).le
  rintro z rfl
  exact ⟨hc.2.1, (packetFilter n).fixedEval_protected _ st (packetFilter_protects n le_rfl), hc.2.2⟩

/-- Run the native singleton filter on the fixed ordered row and the two
remaining labels. The full prepared endpoints and memory survive. -/
theorem singleFilter_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (n : ℕ) {d a b x y : ℕ}
    (r0 : readings s 0 = 0) (r1 : readings s 1 = 1) (r10 : readings s 10 = d)
    (r14 : readings s 14 = a) (r15 : readings s 15 = b)
    (r29 : readings s 29 = x) (r30 : readings s 30 = y) (hd : 0 < d) :
    BoundedRun pub macros (singleFilter n) s m (6*n+3) (fun z =>
      z.reg 40 = (if a = b ∨ commonDigits n d x y then 1 else 0) ∧
      (∀ j : Reg, j.val < 29 → z.reg j = readings s j) ∧ z.mem = readings m) := by
  let st := NatState.ofWords s m
  have hc := single_correct (w := w) (readings pub) n st r0 r1 r10 r29 r30 hd
  have rg14 : st.reg 14 = a := r14
  have rg15 : st.reg 15 = b := r15
  have safe : (singleFilter n).fixedSafe w (readings pub) st := by
    by_cases h : a = b <;> simp [singleFilter,Code.fixedSafe,Code.safeReadOnly,rg14,rg15,h,hc.1]
  apply ((singleFilter n).runFixed pub macros s m safe).mono (singleFilter_slots n).le
  rintro z rfl
  refine ⟨?_,(singleFilter n).fixedEval_protected _ st (singleFilter_protects n le_rfl),?_⟩
  · have rg1 : st.reg 1 = 1 := r1
    change (if st.reg 14 = st.reg 15 then (Code.copy 40 1).fixedEval _ st else
      (singleTail n).fixedEval _ st).reg 40 = _
    by_cases h : a = b <;> simp [rg14,rg15,h,hc.2.1, Code.fixedEval, Code.evalNat,rg1]
  · change (if st.reg 14 = st.reg 15 then (Code.copy 40 1).fixedEval _ st else
      (singleTail n).fixedEval _ st).mem = _
    rw [rg14,rg15]
    split
    · rfl
    · exact hc.2.2

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterDigits

/-! # Scattering routed and locally chosen bits to one physical packet

The selector and crossing words have separate read cursors. Every visited packet
position advances the write cursor, including unused reserved positions. Only a
private position issues a binary choice. The ordinary assembly trace, including
the old value observed at each store, is determined by these choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

/-- Origin of a bit in the owned part of the fixed packet reservation. -/
inductive Mode
  | selector | crossing | privateBit | unused
  deriving DecidableEq

/-- Realization of a position. A private position supplies exactly one Boolean choice. -/
inductive Digit
  | selector | crossing | privateBit (bit : Bool) | unused
  deriving DecidableEq

/-- Instruction kind determined before guessing a local bit. -/
def Digit.mode : Digit → Mode
  | .selector => .selector | .crossing => .crossing | .privateBit _ => .privateBit | .unused => .unused

/-- Ordered nondeterministic input consumed by this one instruction fragment. -/
def Digit.choices : Digit → List Bool
  | .privateBit b => [b] | _ => []

/-- The fixed code for one locally guessed bit once its branch is selected. -/
def writeLocal (b : Bool) : Code := .block [
  .constant 60 (if b then 1 else 0), .store 38 60, .binary .add 38 38 59]

/-- One physical source word is loaded at the source cursor and stored at the packet cursor. -/
def copyDigit (src : Reg) : Code := .block [
  .load 60 src, .store 38 60, .binary .add src src 59, .binary .add 38 38 59]

/-- Read cursors are 36 and 37, the destination cursor is 38, and 59 contains one. -/
def Mode.code : Mode → Code
  | .selector => copyDigit 36 | .crossing => copyDigit 37
  | .privateBit => .choose (writeLocal true) (writeLocal false)
  | .unused => .binary .add 38 38 59

/-- Symbolic result of the native opcodes, including chronological read and write events. -/
def Digit.step {w : ℕ} (d : Digit) (s : Bank w) (m : Memory w) : Effect w :=
  effect (match d with | .privateBit b => b | _ => false) s m d.mode.code

/-- Each selected digit has its actual physical execution. -/
theorem step_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (d : Digit) (s : Bank w) (m : Memory w) :
    Runs pub mac d.mode.code s m (d.step s m).trace (d.step s m).bank (d.step s m).mem := by
  apply effect_runs
  cases d <;> rfl

/-- Every returning single-slot execution is the realization of one matching digit. -/
theorem step_inv {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {k : Mode} {s : Bank w} {m es t mt} (run : Runs pub mac k.code s m es t mt) :
    ∃ d : Digit, d.mode = k ∧ es = (d.step s m).trace ∧ t = (d.step s m).bank ∧ mt = (d.step s m).mem := by
  cases k with
  | selector => exact ⟨.selector,rfl,run.unique_of_deterministic (by decide) (step_run _ _ .selector ..)⟩
  | crossing => exact ⟨.crossing,rfl,run.unique_of_deterministic (by decide) (step_run _ _ .crossing ..)⟩
  | unused => exact ⟨.unused,rfl,run.unique_of_deterministic (by decide) (step_run _ _ .unused ..)⟩
  | privateBit =>
    cases run with
    | atom ha _ _ => cases ha
    | choose bit body =>
      cases bit
      all_goals
        have equal := body.unique_of_deterministic (by decide)
          (effect_runs _ _ false s m _ (by decide))
        obtain ⟨rfl,rfl,rfl⟩ := equal
      · exact ⟨.privateBit false,rfl,rfl,rfl,rfl⟩
      · exact ⟨.privateBit true,rfl,rfl,rfl,rfl⟩

/-- A digit contributes at most four positive ordinary events. -/
theorem Digit.trace_spec {w : ℕ} (d : Digit) (s : Bank w) (m : Memory w) :
    let tr := (d.step s m).trace
    TraceOK tr d.choices tr.length ∧ tr.length ≤ 4 ∧ traceCost tr = tr.length := by
  cases d with
  | privateBit bit => cases bit <;> simp [Digit.step, Digit.mode, Digit.choices, Mode.code,
      writeLocal,Code.block,effect,TraceOK,choiceTick,tick,traceCost,VPVNP.RAMBuckets.cost,
      TeamTranscript.Action.extra]
  | _ => simp [Digit.step, Digit.mode, Digit.choices, Mode.code,copyDigit,Code.block,
      effect,TraceOK,tick,traceCost,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra]

/-- A fixed packet layout compiles into actual byte-ISA statements, one per reserved word. -/
def program : List Mode → Code
  | [] => .nop
  | a::«as» => .seq a.code (program «as»)

/-- Execution on the stream of locally chosen bits. -/
def result {w : ℕ} : List Digit → Bank w → Memory w → Effect w
  | [],s,m => ⟨s,m,[tick w]⟩
  | d::ds,s,m =>
    let head := d.step s m
    let tail := result ds head.bank head.mem
    {tail with trace := head.trace++tail.trace}

/-- Every local-choice assignment realizes a path with exactly the corresponding memory image. -/
theorem program_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (ds : List Digit) (s : Bank w) (m : Memory w) :
    Runs pub mac (program (ds.map Digit.mode)) s m (result ds s m).trace (result ds s m).bank
      (result ds s m).mem := by
  induction ds generalizing s m with
  | nil => exact Runs.localStep _ rfl rfl
  | cons d ds ih => exact (step_run _ _ _ _ _).seq (ih _ _)

/-- Conversely, every returning run determines the local bit assignment and its complete trace. -/
theorem program_run_inv {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (ks : List Mode) {s : Bank w} {m es t mt} (h : Runs pub mac (program ks) s m es t mt) :
    ∃ ds, ds.map Digit.mode = ks ∧ es = (result ds s m).trace ∧ t = (result ds s m).bank ∧
      mt = (result ds s m).mem := by
  induction ks generalizing s m es t mt with
  | nil => exact ⟨[],rfl,h.unique_of_deterministic (by decide) (program_run _ _ [] ..)⟩
  | cons k ks ih =>
    obtain ⟨_,_,_,_,he,h1,h2⟩ := Runs.seq_iff.mp h
    obtain ⟨d,hd,rfl,rfl,rfl⟩ := step_inv h1
    obtain ⟨ds,hs,rfl,rfl,rfl⟩ := ih h2
    exact ⟨d::ds,by simp [hd,hs],he,rfl,rfl⟩

/-- Native choices, sign, and word-operation cost of a packet layout with all reserved positions. -/
theorem result_trace {w : ℕ} (ds : List Digit) (s : Bank w) (m : Memory w) :
    let tr := (result ds s m).trace
    TraceOK tr (ds.flatMap Digit.choices) tr.length ∧ traceCost tr ≤ 4*ds.length+1 := by
  induction ds generalizing s m with
  | nil => simp [result,TraceOK,tick,traceCost,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra]
  | cons d ds ih =>
    obtain ⟨h₁,h₂,h₃⟩ := d.trace_spec s m
    obtain ⟨t₁,t₂⟩ := ih (d.step s m).bank (d.step s m).mem
    refine ⟨by simpa [result] using h₁.append t₁, ?_⟩
    simp only [result, traceCost, VPVNP.RAMBuckets.cost_append, List.length_cons]
    change traceCost (d.step s m).trace + traceCost _ ≤ _
    omega

/-- Once the fixed layout is known, the sequence of private choices distinguishes every realization. -/
theorem choices_injective {a b : List Digit} (hm : a.map Digit.mode = b.map Digit.mode)
    (hc : a.flatMap Digit.choices = b.flatMap Digit.choices) : a = b := by
  induction a generalizing b with
  | nil => simpa using hm.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at hm
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at hm
      obtain ⟨hh,ht⟩ := hm
      cases x <;> cases y <;> simp [Digit.mode] at hh <;>
        simp [Digit.choices] at hc <;> first
        | exact congrArg (List.cons _) (ih ht hc)
        | exact congrArg₂ List.cons (congrArg Digit.privateBit hc.1) (ih ht hc.2)

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end
