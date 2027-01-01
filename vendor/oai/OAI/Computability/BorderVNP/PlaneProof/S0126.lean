module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0117
public import OAI.Computability.BorderVNP.PlaneProof.S0086
public import OAI.Computability.BorderVNP.PlaneProof.S0002
public import OAI.Computability.BorderVNP.PlaneProof.S0012
public import OAI.Computability.BorderVNP.PlaneProof.S0100
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import Mathlib.Algebra.BigOperators.Intervals
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0118
public import OAI.Computability.BorderVNP.PlaneProof.S0094

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamTapeInputRouteVerified

/-! # Final owner banks and all-branch clock of the physical team router -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape RAMLayout RAMSerialization TeamTapeSorting

variable {d e w : ℕ}

/-- Both input suffixes are retained verbatim, and the verdict wrapper can read the actual
choice of virtual banks on its saved flag stack. -/
theorem ownerOutput_frame (a : Fields d e w) (v : Word d) (other : Option (Word d))
    (tail rest : List Bool) (s : Stacks Port) :
    let out := ownerOutput a v other tail rest s
    out metadata = tail ∧ out source = rest ∧ out secondFlag = other.isSome :: s secondFlag := by
  intro out
  cases other with
  | none =>
    let f := siteOutput false a v (false::tail) rest s
    have hf := siteOutput_frame false a v (false::tail) rest s
    exact ⟨by simp [out,ownerOutput,marked],hf.2.1,by
      change marked f false tail secondFlag = false :: s secondFlag
      simp only [marked,Function.update_self]
      exact congrArg (false :: ·) (hf.2.2.2.2.2.2.1 .size)⟩
  | some u =>
    let publicTail := Evaluator.InputBank.fieldBits (wordBits u) ++ tail
    let f := siteOutput false a v (true::publicTail) (rowBits a u ++ rest) s
    let mid := marked f true publicTail
    have hf := siteOutput_frame false a v (true::publicTail) (rowBits a u ++ rest) s
    have hu := siteOutput_frame true a u tail rest mid
    refine ⟨hu.1,hu.2.1,?_⟩
    apply (hu.2.2.2.2.2.2.1 .size).trans
    change marked f true publicTail secondFlag = true :: s secondFlag
    simp only [marked,Function.update_self]
    exact congrArg (true :: ·) (hf.2.2.2.2.2.2.1 .size)

/-- The primary virtual bank seen by the terminal sorter contains exactly the real
canonical emitted array, for either public presence bit. -/
theorem ownerOutput_primary (hw : 2 ≤ w) (a : Fields d e w) (v : Word d) (other : Option (Word d))
    (tail rest : List Bool) (s : Stacks Port) (rs : List (WordRecord w))
    (hb : s closedBlock = List.ofFn ((blockFormat (2^e) hw).encode (RecordBuffer.slots (2^e) rs)))
    (hz : ∀ i, s (.post false i) = []) :
    ownerOutput a v other tail rest s ∘ Port.post false = SitePost.prestate v (incoming a v)
      (outgoing a v) (SortReplay.emittedBlock hw e rs, []) (comparisonBits a v) := by
  cases other with
  | none => exact siteOutput_prestate hw false a v s (false::tail) rest rs hb hz
  | some u =>
    let pt := Evaluator.InputBank.fieldBits (wordBits u) ++ tail
    let f := siteOutput false a v (true::pt) (rowBits a u ++ rest) s
    let mid := marked f true pt
    have real := siteOutput_prestate hw false a v s (true::pt) (rowBits a u ++ rest) rs hb hz
    have virtual := siteOutput_frame true a u tail rest mid
    funext p
    exact (virtual.2.2.2.2.2.2.2 p).trans (congrFun real p)

/-- A present second bank sees the canonical vacant block and its own virtual address,
boundary messages and comparator suffix, independent of the contents of the real block. -/
theorem ownerOutput_secondary (hw : 2 ≤ w) (a : Fields d e w) (v u : Word d)
    (tail rest : List Bool) (s : Stacks Port) (rs : List (WordRecord w))
    (hb : s closedBlock = List.ofFn ((blockFormat (2^e) hw).encode (RecordBuffer.slots (2^e) rs)))
    (hz : ∀ i, s (.post true i) = []) :
    ownerOutput a v (some u) tail rest s ∘ Port.post true = SitePost.prestate u (incoming a u)
      (outgoing a u) (SortReplay.emittedBlock hw e [], []) (comparisonBits a u) := by
  let pt := Evaluator.InputBank.fieldBits (wordBits u) ++ tail
  let f := siteOutput false a v (true::pt) (rowBits a u ++ rest) s
  let mid := marked f true pt
  have hf := siteOutput_frame false a v (true::pt) (rowBits a u ++ rest) s
  exact siteOutput_prestate hw true a u mid tail rest rs (hf.2.2.2.2.2.1.trans hb)
    (fun i => (hf.2.2.2.2.2.2.2 i).trans (hz i))

/-- Quadratic clock envelope for a public router whose address width, word width, bucket,
and physical comparison-bit segment each fit within the processor's input length. -/
theorem loader_time_le (n : ℕ) (other : Option (Word d)) (hd : d ≤ n) (hw : w ≤ n)
    (hH : 2^e ≤ n) (hL : comparisonSize d e w ≤ n) :
    7*comparisonSize d e w + 9*Nat.clog 2 (n+1)+3 +
      (lanes other * siteTime d e w (blockBits (2^e) w) + 2) ≤ 600*(n+1)^2 := by
  have hc : Nat.clog 2 (n+1) ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n))
  have bytes : blockBits (2^e) w ≤ 20*(n*n) := by
    unfold blockBits
    rw [show 4*2^e*5*w = 20*(2^e*w) by ring]
    exact Nat.mul_le_mul_left 20 (Nat.mul_le_mul hH hw)
  have half : siteTime d e w (blockBits (2^e) w) ≤ 100*(n*n) + 143*n+49 := by
    unfold siteTime geometryTime rowTime
    omega
  have hlanes : lanes other ≤ 2 := by cases other <;> simp [lanes]
  have both := Nat.mul_le_mul hlanes half
  nlinarith only [both,hL,hc,Nat.zero_le n,Nat.zero_le (n*n)]

/-- On the processor's genuine public fields and raw links, all paths stop at the same
time. Exactly one return reaches the continuation. Its occupied banks are precisely the
prestates used by the physical sorting proof, and it preserves the two unread suffixes. -/
theorem loader_spec (n : ℕ) (hw₂ : 2 ≤ w) (a : Fields d e w) (v : Word d) (other : Option (Word d))
    (s : Stacks Port) (tail rest : List Bool) (rs : List (WordRecord w))
    (hd : d ≤ n) (hw : w ≤ n) (hH : 2^e ≤ n) (hL : comparisonSize d e w ≤ n)
    (hi : s metadata = metadataBits n e w v other ++ tail)
    (hs : s source = ownerBits a v other ++ rest)
    (ww : (s widthSource).length = w) (bc : (s bucket).length = 2^e) (hc : s .suffixSize = [])
    (hb : s (.entry (.inl .bits)) = []) (hh : s (.entry (.inl .high)) = [])
    (htmp : s (.entry (.inl .scratch)) = []) (hm : s (.work .count) = [])
    (ht : s (.work .tmp) = []) (hz : ∀ b i, s (.post b i) = [])
    (hblock : s closedBlock = List.ofFn ((blockFormat (2^e) hw₂).encode (RecordBuffer.slots (2^e) rs))) :
    ∃ t ≤ 600*(n+1)^2, ∃ out, loader.Runs t s out ∧
      out metadata = tail ∧ out source = rest ∧ out secondFlag = other.isSome :: s secondFlag ∧
      out ∘ Port.post false = SitePost.prestate v (incoming a v) (outgoing a v)
        (SortReplay.emittedBlock hw₂ e rs, []) (comparisonBits a v) ∧
      (∀ u, other = some u → out ∘ Port.post true = SitePost.prestate u (incoming a u)
        (outgoing a u) (SortReplay.emittedBlock hw₂ e [], []) (comparisonBits a u)) ∧
      (∀ c fuel, loader.body.count c (fuel+t) s = c fuel out) ∧
      ∀ c fuel, loader.body.AllStops c (fuel+t) s ↔ c fuel out := by
  let suffix := Evaluator.InputBank.fieldBits (wordBits v) ++ (secondId other ++ tail)
  let mid := sized s (comparisonSize d e w) suffix
  let out := ownerOutput a v other tail rest mid
  have hb' : mid closedBlock = _ := hblock
  have hz' (b i) : mid (.post b i) = [] := by simpa [mid,sized] using hz b i
  obtain ⟨t,tt,run⟩ := loader_runs n a v other s tail rest hL hi hs ww bc hc hb hh htmp hm ht hz
  have hlen : (s closedBlock).length = blockBits (2^e) w := by rw [hblock,List.length_ofFn]; rfl
  rw [hlen] at tt
  obtain ⟨hmeta,stream,flag⟩ := ownerOutput_frame a v other tail rest mid
  refine ⟨t,tt.trans (loader_time_le n other hd hw hH hL),out,run,hmeta,stream,flag,
    ownerOutput_primary hw₂ a v other tail rest mid rs hb' (hz' false),?_,run.count_eq,run.allStops_iff⟩
  rintro u rfl
  exact ownerOutput_secondary hw₂ a v u tail rest mid rs hb' (hz' true)

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamContractionWires

/-! # One team's exact fixed interior wire layout

Real processors read any existing incoming and outgoing handoff frames first, followed
by their own virtual sorter block and, if assigned, one padding block. Unused positions
are pinned zero. Each freely summed wire is an actual frame bit, boundary bit or Batcher
send bit; endpoint clamps and padding never introduce a summation index.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Wires

open VPVNP BurstRAM RAMLayout RAMTape TeamTapeInputRoute
open TeamTapeSorting (Fields)

/-- One word for the program counter and one for the cumulative clock in addition to the
register file; the separate status bit canonically encodes an accepted halt. -/
abbrev frameWidth (k w : ℕ) := 1+(k+2)*w

/-- Interior edge names of one team. The actual RAM width and physical sort word width
are separate parameters, allowing an extra address-phase bit in the sorter. -/
abbrev Edge (r k w e W : ℕ) :=
  (Fin (r-1) × Fin (frameWidth k w)) ⊕ SortEdge (Nat.clog 2 r) e W

variable {r k w e W : ℕ}

/-- All raw shared bits, without duplicate endpoint copies, are in bijection with the
raw register frames and the sorter fields. -/
def edgeEquiv : (Edge r k w e W → Bool) ≃
    (Fin (r-1) → Fin (frameWidth k w) → Bool) × Fields (Nat.clog 2 r) e W :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    ((Equiv.curry _ _ _).prodCongr sortEquiv)

/-- Primary virtual index of a real processor. -/
def primary (j : Fin r) : Word (Nat.clog 2 r) := j.castLE (Nat.le_pow_clog (by decide) r)

/-- At most one additional padded virtual index belongs to the same real owner. -/
def secondary (j : Fin r) : Option (Word (Nat.clog 2 r)) :=
  if h : j.val+r < 2^Nat.clog 2 r then some ⟨j.val+r,h⟩ else none

/-- All virtual blocks are assigned once, under the same owner map as the Batcher verifier. -/
theorem owned_iff (hr : 0 < r) (j : Fin r) (v : Word (Nat.clog 2 r)) :
    TeamSorting.owner hr v = j ↔ v = primary j ∨ secondary j = some v := by
  by_cases hv : v.val < r
  · simp only [TeamSorting.owner,dite_eq_left hv]
    constructor
    · intro h; left; apply Fin.ext; exact congrArg (Fin.val (n := r)) h
    · rintro (rfl|he)
      · rfl
      · unfold secondary at he
        split at he
        · cases he; change j.val+r < r at hv; omega
        · contradiction
  · simp only [TeamSorting.owner,dite_eq_right hv]
    constructor
    · intro h
      have he := congrArg Fin.val h
      change v.val-r = j.val at he
      have add : j.val+r = v.val := by omega
      right; simp [secondary,add,v.isLt]
    · rintro (rfl|he)
      · exact (hv j.isLt).elim
      · unfold secondary at he
        split at he
        · cases he; apply Fin.ext; change j.val+r-r = j.val; omega
        · contradiction

/-- Existing boundary index for a received or transmitted register frame. At either
missing endpoint the physical processor obtains no interior bytes from this field. -/
def frameIndex (receive : Bool) (j : Fin r) : Option (Fin (r-1)) :=
  if receive then
    if h : 0 < j.val then some ⟨j.val-1,by have := j.isLt; omega⟩ else none
  else if h : j.val+1 < r then some ⟨j.val,by omega⟩ else none

/-- The frame received by processor `j+1` is exactly the frame sent by processor `j`. -/
theorem adjacent_frame (j : Fin (r-1)) :
    frameIndex false (⟨j.val, by have := j.isLt; omega⟩ : Fin r) =
      frameIndex true ⟨j.val+1,by have := j.isLt; omega⟩ := by
  have hj := j.isLt
  simp [frameIndex,show j.val+1 < r by omega]

/-- Shared bit positions of one existing register frame, or no positions at an absent
boundary. -/
def frameSlots (receive : Bool) (j : Fin r) : List (Option (Edge r k w e W)) :=
  (frameIndex receive j).elim [] (fun i => List.ofFn (fun t => some (.inl (i,t))))

/-- Read a sender-indexed raw register frame at one real site. -/
def frameInput (fs : Fin (r-1) → Fin (frameWidth k w) → Bool) (receive : Bool) (j : Fin r) : List Bool :=
  (frameIndex receive j).elim [] (fun i => List.ofFn (fs i))

private theorem frames_read (f : Edge r k w e W → Bool) (receive : Bool) (j : Fin r) :
    (frameSlots receive j).map (fun i => i.elim false f) = frameInput (edgeEquiv f).1 receive j := by
  cases h : frameIndex receive j <;> simp [frameSlots,frameInput,h,List.map_ofFn,Function.comp_def]
  rfl

/-- Interior fields before padding, in physical read order for the site compiler. -/
def activeSlots (j : Fin r) : List (Option (Edge r k w e W)) :=
  frameSlots true j ++ frameSlots false j ++
    ((sortSlots (primary j)) ++ (secondary j).elim [] sortSlots).map (Option.map Sum.inr)

/-- Fixed common number of interior positions sufficient for every real processor. -/
def innerWidth (r k w e W : ℕ) :=
  2*frameWidth k w + 2*(10*W + comparisonSize (Nat.clog 2 r) e W)

private theorem frameSlots_le (receive : Bool) (j : Fin r) :
    (frameSlots receive j : List (Option (Edge r k w e W))).length ≤ frameWidth k w := by
  cases h : frameIndex receive j <;> simp [frameSlots,h]

/-- Both endpoint payloads and at most two virtual routing chunks fit the declared
fixed-width interior field. -/
theorem activeSlots_le (j : Fin r) :
    (activeSlots j : List (Option (Edge r k w e W))).length ≤ innerWidth r k w e W := by
  have h₁ := frameSlots_le (k := k) (w := w) (e := e) (W := W) true j
  have h₂ := frameSlots_le (k := k) (w := w) (e := e) (W := W) false j
  cases h : secondary j <;> simp only [activeSlots,List.length_append,List.length_map,h,
    Option.elim_none,Option.elim_some,List.length_nil,sortSlots_length,innerWidth] <;> omega

/-- The interior layout argument to the actual `Diagonal.Layout.slots`. Reading beyond the
active local fields supplies only pinned zeros. -/
def ownerSlots (j : Fin r) (i : Fin (innerWidth r k w e W)) : Option (Edge r k w e W) :=
  ((activeSlots j)[i.val]?).join

private theorem ownerList (j : Fin r) : List.ofFn (ownerSlots (k := k) (w := w) (e := e) (W := W) j) =
    activeSlots j ++ List.replicate (innerWidth r k w e W - (activeSlots j : List (Option (Edge r k w e W))).length) none := by
  have h := activeSlots_le (k := k) (w := w) (e := e) (W := W) j
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,List.length_replicate]; omega
  · intro i hi hj
    rw [List.getElem_ofFn]
    by_cases hx : i < (activeSlots j : List (Option (Edge r k w e W))).length
    · rw [List.getElem_append_left hx]
      simp [ownerSlots,List.getElem?_eq_getElem hx]
    · rw [List.getElem_append_right (by omega),List.getElem_replicate]
      simp [ownerSlots,List.getElem?_eq_none (Nat.le_of_not_gt hx)]

private theorem sortRead (f : Edge r k w e W → Bool) (v : Word (Nat.clog 2 r)) :
    (sortSlots v).map (fun i : Option (SortEdge (Nat.clog 2 r) e W) => (i.map Sum.inr).elim false f) =
      rowBits (edgeEquiv f).2 v := by
  have he (i : Option (SortEdge (Nat.clog 2 r) e W)) :
      (i.map Sum.inr).elim false f = i.elim false (fun z => f (.inr z)) := by cases i <;> rfl
  simp only [he]
  exact sortSlots_read (fun z => f (.inr z)) v

/-- Exact bits consumed by the handoff and sorting parsers, including the common
trailing zero-clamp padding. Interior variables are never used to supply these clamps. -/
theorem ownerSlots_read (f : Edge r k w e W → Bool) (j : Fin r) :
    List.ofFn (fun i => (ownerSlots j i).elim false f) =
      frameInput (edgeEquiv f).1 true j ++ frameInput (edgeEquiv f).1 false j ++
      ownerBits (edgeEquiv f).2 (primary j) (secondary j) ++
      List.replicate (innerWidth r k w e W - (activeSlots j : List (Option (Edge r k w e W))).length) false := by
  change List.ofFn ((fun i : Option (Edge r k w e W) => i.elim false f) ∘ ownerSlots j) = _
  rw [← List.map_ofFn,ownerList,List.map_append,List.map_replicate]
  cases h : secondary j <;> simp only [activeSlots,List.map_append,List.map_map,Function.comp_def,frames_read,
    h,Option.elim_some,Option.elim_none,sortRead,ownerBits,List.append_nil]

end TeamContraction.Wires

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionPinsRead

/-! # Native initialization and addressing of the secondary pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

private theorem readFrameSafe {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0 + f.val < 2^w := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.safeReadOnly, Code.evalNat,
    addressOpFits]
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
/-- Pin setup loads the frame and computes every persistent register without wrapping. -/
theorem pinSetup_run {w : ℕ} (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (h : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) :
    ∃ es t, Runs pub macros pinSetup s m es t m ∧ traceCost es ≤ pinSetup.slots ∧ Ready L 0 t := by
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hframe
  have safe : pinSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [pinSetup, Code.block, Code.safeReadOnly, readFrameSafe,
      readFrameFixed, Code.evalNat, addressOp, addressOpFits, h.teams, h.link, h.literal,
      h.processors]
    unfold Layout.stride Layout.offset at hs
    unfold Layout.count at hc
    omega
  obtain ⟨es, t, run, cost, agree⟩ := pinSetup.runReadOnly pub macros m s safe
  refine ⟨es, t, run, cost, ?_⟩
  constructor <;>
    simp (config := { decide := true }) [agree, pinSetup, Code.block, readFrameFixed, Code.evalNat,
      addressOp, h.team, h.teams, h.processors, h.literal, h.link, h.width, h.ibase, h.hbase,
      h.starbase, Layout.offset, Layout.stride, Layout.count]

/-- The processor stride and pin-field offset give the physical address used by the reader. -/
theorem livePinAddress_layout (L : Layout) (x : ℕ) :
    livePinAddress L.teams L.literal L.link x =
      x / L.literal * L.stride + L.offset + x % L.literal := by
  unfold livePinAddress Layout.stride Layout.offset
  rw [show 2 * L.literal + (L.teams-1)*L.link =
    L.literal + (L.teams-1)*L.link + L.literal by omega]

/-- Every valid flat cursor addresses a word inside the physical processor region. -/
theorem livePinAddress_lt (L : Layout) {x : ℕ} (hx : x < L.count) :
    livePinAddress L.teams L.literal L.link x < L.processors * L.stride := by
  change x < L.processors * L.literal at hx
  have hl : 0 < L.literal := Nat.pos_of_ne_zero (by
    intro h
    simp [h] at hx)
  have hq : x / L.literal < L.processors := (Nat.div_lt_iff_lt_mul hl).2 hx
  rw [livePinAddress_layout]
  calc
    _ < x / L.literal * L.stride + L.stride := by
      have hr := Nat.mod_lt x hl
      unfold Layout.stride
      omega
    _ = (x / L.literal + 1) * L.stride := by rw [Nat.add_mul, one_mul]
    _ ≤ L.processors * L.stride := Nat.mul_le_mul_right _ hq

/-- Reading a secondary pin returns the word at its physical address and preserves the cursor. -/
theorem fetchLivePin_run {w : ℕ} (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (h : Ready L x s)
    (hl : 0 < L.literal) (ha : livePinAddress L.teams L.literal L.link x < 2^w) :
    ∃ es t, Runs pub macros fetchLivePin s m es t m ∧ traceCost es ≤ fetchLivePin.slots ∧
      Ready L x t ∧ readings t 14 = readings m (livePinAddress L.teams L.literal L.link x) := by
  rw [livePinAddress_layout] at ha ⊢
  have safe : fetchLivePin.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [fetchLivePin, Code.block, Code.safeReadOnly, Code.evalNat,
      addressOp, addressOpFits, h.cursor, h.literal, h.stride, h.offset, hl]
    omega
  obtain ⟨es, t, run, cost, agree⟩ := fetchLivePin.runReadOnly pub macros m s safe
  refine ⟨es, t, run, cost, h.congr (fun i hi ↦ ?_), ?_⟩
  · rw [agree]
    exact fetchLivePin.evalNat_protected _ _ _ (by decide : fetchLivePin.protects 12 = true) i hi
  · simp (config := { decide := true }) [agree, fetchLivePin, Code.block, Code.evalNat, addressOp,
      h.cursor, h.literal, h.stride, h.offset]

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACheckLoop

/-! # Exact tests with nonuniform per-iteration costs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM Finset

/-- A checked fragment returns precisely when its stated test succeeds. Every
returned path satisfies the postcondition, and successful tests have a path
within the specified tick allowance. -/
structure TestRun {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (c : Code) (s : Bank w) (m : Memory w) (cost : ℕ) (ok : Prop)
    (post : NatState → Prop) : Prop where
  /-- Completeness with the actual traced cost. -/
  complete : ok → BoundedRun pub macros c s m cost post
  /-- Converse on arbitrary returning runs. -/
  sound {es t mt} : Runs pub macros c s m es t mt → ok ∧ post (.ofWords t mt)

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {c a b : Code}
  {s : Bank w} {m : Memory w} {cost ca cb : ℕ} {ok oa ob : Prop} {P Q : NatState → Prop}

/-- A bounded deterministic return can be used as an unconditional stage. -/
theorem BoundedRun.asTest (run : BoundedRun pub macros c s m cost P) (hd : c.deterministic = true) :
    TestRun pub macros c s m cost True P := by
  refine ⟨fun _ => run, ?_⟩
  obtain ⟨gs,u,mu,actual,_,hp⟩ := run
  intro es t mt other
  obtain ⟨_,rfl,rfl⟩ := other.unique_of_deterministic hd actual
  exact ⟨trivial,hp⟩

/-- Join two consecutive tests and add their physical costs. -/
theorem TestRun.seq (first : TestRun pub macros a s m ca oa P)
    (second : ∀ t mt, P (.ofWords t mt) → TestRun pub macros b t mt cb ob Q) :
    TestRun pub macros (.seq a b) s m (ca+cb) (oa ∧ ob) Q := by
  refine ⟨fun ho => (first.complete ho.1).seq (fun t mt h => (second t mt h).complete ho.2),?_⟩
  intro es t mt run
  cases run with
  | atom ha _ _ => cases ha
  | seq r r' =>
    obtain ⟨left,h⟩ := first.sound r
    obtain ⟨right,h'⟩ := (second _ _ h).sound r'
    exact ⟨⟨left,right⟩,h'⟩

/-- Relax the budget, identify the success predicate, and weaken the final state. -/
theorem TestRun.mono {cost' : ℕ} {ok' : Prop} (h : TestRun pub macros c s m cost ok P)
    (fit : cost ≤ cost') (test : ok ↔ ok') (weaken : ∀ z, P z → Q z) :
    TestRun pub macros c s m cost' ok' Q :=
  ⟨fun good => (h.complete (test.mpr good)).mono fit weaken, fun r =>
    ⟨test.mp (h.sound r).1, weaken _ (h.sound r).2⟩⟩

/-- A counted loop with rejecting body tests validates every index in its
half-open interval. Its allowance sums the individual index costs. -/
theorem test_counted_loop (x y : Reg) (body : Code) (N : ℕ) (cost : ℕ → ℕ)
    (good : ℕ → Prop) (I : ℕ → NatState → Prop)
    (regs : ∀ i z, I i z → z.reg x = i ∧ z.reg y = N)
    (step : ∀ i < N, ∀ t mt, I i (.ofWords t mt) →
      TestRun pub macros body t mt (cost i) (good i) (I (i+1)))
    (i : ℕ) (hi : i ≤ N) (s : Bank w) (m : Memory w) (hs : I i (.ofWords s m)) :
    TestRun pub macros (.whileLt x y body) s m ((∑ j ∈ Ico i N, (cost j + 1)) + 1)
      (∀ j, i ≤ j → j < N → good j) (I N) := by
  obtain ⟨hx,hy⟩ := regs _ _ hs
  change (s x).val = i at hx
  change (s y).val = N at hy
  by_cases h : i = N
  · rw [h] at hs hx ⊢
    have hg : ¬ s x < s y := show ¬ (s x).val < (s y).val by omega
    refine ⟨fun _ => ⟨_,s,m,Runs.whileDone hg,by simp [traceCost,tick,VPVNP.RAMBuckets.cost,
      TeamTranscript.Action.extra],hs⟩,?_⟩
    intro es t mt run
    obtain ⟨_,rfl,rfl⟩ := CellDispatch.while_last run hg
    exact ⟨fun j lo high => (not_lt.mpr lo high).elim,hs⟩
  · have lt : i < N := by omega
    have hg : s x < s y := show (s x).val < (s y).val by omega
    have first := step i lt s m hs
    have next t mt (hn : I (i+1) (.ofWords t mt)) := test_counted_loop x y body N cost good I
      regs step (i+1) lt t mt hn
    constructor
    · intro checks
      obtain ⟨es,t,mt,run,cap,hn⟩ := first.complete (checks i le_rfl lt)
      obtain ⟨fs,z,mz,tail,cap',post⟩ := (next t mt hn).complete (fun j lo hi => checks j (by omega) hi)
      refine ⟨_,z,mz,Runs.whileStep hg run tail,?_,post⟩
      change 1 + traceCost (es ++ fs) ≤ _
      rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..,
        Finset.sum_eq_sum_Ico_succ_bot lt]
      omega
    · intro es t mt run
      obtain ⟨gs,z,mz,fs,_,r,r'⟩ := CellDispatch.while_next run hg
      obtain ⟨pass,hn⟩ := first.sound r
      obtain ⟨rest,post⟩ := (next z mz hn).sound r'
      exact ⟨fun j lo hi => (Nat.eq_or_lt_of_le lo).elim (fun he => he ▸ pass) (fun h' => rest j h' hi),post⟩
termination_by N-i

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAMReplay

/-!
# Uniqueness of the residue reader on ordinary binary choices

An ordinary branch consumes exactly one bit; arithmetic and memory probes
consume none. Two terminating paths whose flattened tapes extend to the same
word consequently agree in every event, register and memory write.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM RoutingISA

variable {w : ℕ} {S : Type*}

/-- A native instruction does not call a private machine with a separate choice tape. -/
def ordinary (i : TeamRAM.Instr w S) : Bool :=
  match i with
  | .call .. => false
  | _ => true

private theorem guess_agrees (i : TeamRAM.Instr w S) (h : ordinary i = true)
    {bs cs rest rest' : List Bool} {old : List (Word w)} {v v' : S × TeamRAM.Sign}
    (hb : i.advance bs old = some v) (hc : i.advance cs old = some v')
    (ht : bs ++ rest = cs ++ rest') : bs = cs := by
  cases i with
  | accept | reject => contradiction
  | call => contradiction
  | localStep | load | store =>
    cases bs <;> cases cs <;> first | rfl | contradiction
  | choose f =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      cases cs with
      | nil => contradiction
      | cons c cs =>
        cases bs <;> cases cs <;> first | contradiction | simpa using (List.cons.inj ht).1

/-- Native execution without private calls has at most one terminating trace
compatible with a given extended stream of binary guesses. -/
theorem native_unique {P : S → TeamRAM.Instr w S} (ordinaryTable : ∀ s, ordinary (P s) = true)
    {s m es t mt} (a : NativePrefix P s m es t mt) (endA : P t = .accept)
    {fs z mz} (b : NativePrefix P s m fs z mz) (endB : P z = .accept)
    {tail tail' : List Bool}
    (shared : es.flatMap TeamRAM.Event.choices ++ tail = fs.flatMap TeamRAM.Event.choices ++ tail') :
    es = fs ∧ t = z ∧ mt = mz := by
  induction a generalizing fs z mz tail tail' with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons ha _ _ => simp [endA,TeamRAM.Instr.action] at ha
  | @cons s m act bits next sign rs t mt ha hs _ ih =>
    cases b with
    | nil => simp [endB,TeamRAM.Instr.action] at ha
    | @cons _ _ act' bits' next' sign' rs' _ _ ha' hs' run' =>
      have he := Option.some.inj (ha.symm.trans ha')
      subst act'
      simp only [List.flatMap_cons, List.append_assoc] at shared
      obtain rfl := guess_agrees (P s) (ordinaryTable s) hs hs' shared
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans hs'))
      obtain ⟨rfl,rfl,rfl⟩ := ih endA run' endB (List.append_cancel_left shared)
      exact ⟨rfl,rfl,rfl⟩

/-- An execution of a whole structured program ends at the last native PC
with the very same post-state. -/
theorem at_last {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (r : Runs pub macros c s m es t mt) :
    NativePrefix (c.program.fetch pub macros) ⟨0,s⟩ m es ⟨Fin.last c.slots,t⟩ mt := by
  let lab (i : ℕ) : Fin (c.slots+1) := ⟨min i c.slots, by omega⟩
  have hc : Contains c.row lab 0 c.slots c := by
    intro i _ hi
    have hlt : i < c.slots := by omega
    simp [lab, Code.row, min_eq_left hlt.le, hlt]
  have h := r.nativePrefix c.row lab hc
  rw [show fetch c.row pub macros = c.program.fetch pub macros by funext q; exact fetch_row c pub macros q] at h
  simpa only [show lab 0 = 0 by ext; simp [lab], show lab c.slots = Fin.last c.slots by ext; simp [lab]] using h

/-- For an all-ordinary opcode table, structured returns on compatible guess
streams agree, including final registers. -/
theorem unique_returns {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} (h : ∀ pc, c.program.tag pc = .native)
    {s m es t mt} (a : Runs pub macros c s m es t mt)
    {fs z mz} (b : Runs pub macros c s m fs z mz) {tail tail' : List Bool}
    (shared : es.flatMap TeamRAM.Event.choices ++ tail = fs.flatMap TeamRAM.Event.choices ++ tail') :
    es = fs ∧ t = z ∧ mt = mz := by
  have ordinaryTable (q) : ordinary (c.program.fetch pub macros q) = true := by
    simp only [TeamOpcode.Program.fetch,h]
    split
    · cases ((c.program.base.code q.pc).resize w).runLogged pub q.logged <;> simp [TeamOpcode.nativeAction,ordinary]
      rename_i result
      cases result <;> rfl
    · rfl
  obtain ⟨he, hs, hm⟩ := native_unique ordinaryTable (at_last a) (c.fetch_finish pub macros t)
    (at_last b) (c.fetch_finish pub macros z) shared
  exact ⟨he,congrArg TeamOpcode.State.reg hs,hm⟩

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionScan

/-! # Executing one whole physical bit interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

variable {w : ℕ}

/-- The five nonempty roles for a team in a range. -/
inductive Role where
  | sharedHere | dataHere | sendData | receiveA | receiveB
  deriving DecidableEq

/-- Fixed bit code selected for each role. -/
def Role.bitCode : Role → Code
  | .sharedHere => localShared
  | .dataHere => localData
  | .sendData => send
  | .receiveA => receive 10 13
  | .receiveB => receive 9 14

/-- The expected memory update for one physical bit. Only the co-located shared case
takes a free bit; sendData is a check and changes no memory. -/
def Role.output (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) (b : Bool) : Memory w :=
  match mode with
  | .sharedHere => let v := if b then s 1 else s 2; write s (write s m 13 v) 14 v
  | .dataHere => write s m 14 (m (s 12+s 16).val)
  | .sendData => m
  | .receiveA => write s m 13 (m (endpointNat 10 pub s m))
  | .receiveB => write s m 14 (m (endpointNat 9 pub s m))

/-- Numeric safety of endpoint arithmetic and, for a data sender, agreement of the live
link bit with the actual prescribed source. -/
def Role.permits (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) : Prop :=
  let safe := fun peer => (endpoint peer).safeReadOnly w (readings pub) (readings m) (readings s)
  match mode with
  | .sharedHere | .dataHere => True
  | .sendData => safe 10 ∧ m (s 12+s 16).val = m (endpointNat 10 pub s m)
  | .receiveA => safe 10
  | .receiveB => safe 9

/-- The endpoint formula depends only on the indicated peer, ordinal, current offset, and
the true memory frame and address directory. Scratch words never select a physical wire. -/
theorem endpointNat_eq (peer : Reg) (pub : Arg → Word w) (s : Bank w) (m : Memory w) :
    endpointNat peer pub s m =
      let p := readings pub
      let a := readings m
      let self := frameField p a 0
      let R := frameField p a 1
      let ordinal := (s 15).val + (s 16).val
      routedAddress p a self (endpointRelay R self (s peer).val ordinal)
        (s peer).val (ordinal / (R-2)) := by
  simp [endpointNat,endpoint,Code.block,Code.evalNat,readings,endpointAddress_evalNat,addressOp]

private theorem output_sameRange (mode : Role) (pub : Arg → Word w) {s t : Bank w}
    (m : Memory w) (b : Bool) (h : sameRange s t) : mode.output pub t m b = mode.output pub s m b := by
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h9 := h 9 (by decide)
  have h10 := h 10 (by decide)
  have h12 := h 12 (by decide)
  have h13 := h 13 (by decide)
  have h14 := h 14 (by decide)
  have h15 := h 15 (by decide)
  have h16 := h 16 (by decide)
  cases mode <;> simp_all only [Role.output,write,endpointNat_eq]

/-- A selected bit handler realizes exactly the memory update at constant cost. -/
theorem role_runs (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (b : Bool) (ok : mode.permits pub s m) :
    ∃ es t, Runs pub macros mode.bitCode s m es t (mode.output pub s m b) ∧
      traceCost es ≤ mode.bitCode.slots ∧ sameRange s t := by
  have get {es t mt} (h : Runs pub macros mode.bitCode s m es t mt) :
      traceCost es ≤ mode.bitCode.slots ∧ sameRange s t := by
    exact ⟨h.cost_le_slots (by cases mode <;> decide), h.sameRange (by cases mode <;> decide)⟩
  cases mode with
  | sharedHere =>
    obtain ⟨es,t,r,_⟩ := localShared_runs pub macros s m b
    exact ⟨es,t,r,get r⟩
  | dataHere =>
    obtain ⟨es,t,r,_⟩ := localData_runs pub macros s m
    exact ⟨es,t,r,get r⟩
  | receiveA =>
    obtain ⟨es,t,r,_⟩ := receive_runs pub macros 10 13 (by decide) s m ok
    exact ⟨es,t,r,get r⟩
  | receiveB =>
    obtain ⟨es,t,r,_⟩ := receive_runs pub macros 9 14 (by decide) s m ok
    exact ⟨es,t,r,get r⟩
  | sendData =>
    obtain ⟨es,t,r⟩ := (send_runs_iff pub macros s m ok.1).mpr ok.2
    exact ⟨es,t,r,get r⟩

/-- Expected memory states while processing a range, with the independent local-wire
bits specified by their offset. -/
def rangeMemory (mode : Role) (pub : Arg → Word w) (s : Bank w) (initial : Memory w)
    (bits : ℕ → Bool) : ℕ → Memory w
  | 0 => initial
  | j+1 => mode.output pub (Function.update s 16 (Fin.ofNat _ j)) (rangeMemory mode pub s initial bits j) (bits j)

/-- Scanning an incident range realizes its ordered sequence of updates with one comparison
and one increment per bit, plus its constant-cost bit handler. -/
theorem scan_runs (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bits : ℕ → Bool) (hone : s 1 = 1) (hzero : s 16 = 0)
    (ok : ∀ j < (s 11).val, ∀ t, sameRange (Function.update s 16 (Fin.ofNat _ j)) t →
      mode.permits pub t (rangeMemory mode pub s m bits j)) :
    ∃ es t, Runs pub macros (scan mode.bitCode) s m es t
        (rangeMemory mode pub s m bits (s 11).val) ∧
      sameRange (Function.update s 16 (s 11)) t ∧
      traceCost es ≤ (s 11).val * (mode.bitCode.slots+2)+1 := by
  let Inv := fun j (t : Bank w) mt =>
    sameRange (Function.update s 16 (Fin.ofNat _ j)) t ∧ mt = rangeMemory mode pub s m bits j ∧ j ≤ (s 11).val
  have fields j t mt (h : Inv j t mt) : (t 16).val = j ∧ (t 11).val = (s 11).val := by
    have hfit := h.2.2.trans_lt (s 11).isLt
    simp only [h.1 16 (by decide),h.1 11 (by decide), Function.update_self, Function.update_of_ne (by decide : (11 : Reg) ≠ 16),
      Fin.val_ofNat,Nat.mod_eq_of_lt hfit,and_self]
  have step j (hj : j < (s 11).val) t mt (h : Inv j t mt) :
      ∃ es z mz, Runs pub macros (.seq mode.bitCode (.binary .add 16 16 1)) t mt es z mz ∧
        Inv (j+1) z mz ∧ traceCost es ≤ mode.bitCode.slots + 1 := by
    rcases h with ⟨ht,rfl,hj'⟩
    obtain ⟨es,u,ru,cost,low⟩ := role_runs mode pub macros t _ (bits j) (ok j hj t ht)
    let mz := mode.output pub t (rangeMemory mode pub s m bits j) (bits j)
    let z := Function.update u 16 (u 16 + u 1)
    have inc : Runs pub macros (.binary .add 16 16 1) u mz [tick w] z mz := Runs.localStep _ rfl rfl
    refine ⟨_,z,mz,.seq ru inc, ⟨?_,?_,hj⟩,?_⟩
    · intro i hi
      by_cases he : i = 16
      · subst i
        simp only [z, Function.update_self, low 1 (by decide), low 16 (by decide), ht 1 (by decide), ht 16 (by decide),Function.update_of_ne (by decide : (1 : Reg) ≠ 16),hone]
        exact Fin.ext (Nat.add_mod ..).symm
      · simp [z,he,low i hi,ht i hi]
    · exact output_sameRange _ _ _ _ ht
    · rw [cost_append]; exact Nat.add_le_add_right cost 1
  have init : Inv 0 s m := ⟨fun i _ => by by_cases e : i=16 <;> simp [e,hzero],rfl,Nat.zero_le _⟩
  obtain ⟨es,t,mt,r,ht,cost⟩ := loop_runs 16 11 _ _ (fun _ => mode.bitCode.slots+1) Inv fields step 0 (Nat.zero_le _) s m init
  refine ⟨es,t,ht.2.1 ▸ r,?_,?_⟩
  · simpa using ht.1
  · simpa [Nat.mul_comm] using cost

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyBitsLoop

/-! # Packing every claimed subtotal at its allocated physical destination -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK effect effect_runs)
open VPVNP.TapeWord (value value_lt)

variable {w : ℕ}

/-- The input buffer is a list of consecutive little-endian words. -/
def WordsAt (m : Memory w) : ℕ → List (List Bool) → Prop
  | _, [] => True
  | p, b::bs => BitsAt m p b ∧ WordsAt m (p+b.length) bs

/-- Write the decoded words at successive destination addresses. -/
def outputMemory : Memory w → ℕ → List (List Bool) → Memory w
  | m, _, [] => m
  | m, d, b::bs => outputMemory (Function.update m d (word w (value b))) (d+1) bs

private theorem bits_congr (m m' : Memory w) (p : ℕ) (bs : List Bool) (hb : BitsAt m p bs)
    (he : ∀ j, p ≤ j → j < p+bs.length → m' j = m j) : BitsAt m' p bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    have h := he p le_rfl (by simp)
    refine ⟨h ▸ hb.1, ih _ hb.2 (fun j hj hn => he j (by omega) ?_)⟩
    simp at *; omega

/-- The encoded words can be read from any memory agreeing throughout the raw bit interval. -/
theorem words_congr (m m' : Memory w) (p width : ℕ) (xs : List (List Bool))
    (hx : WordsAt m p xs) (hw : ∀ b ∈ xs, b.length = width)
    (he : ∀ j, p ≤ j → j < p+xs.length*width → m' j = m j) : WordsAt m' p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b xs ih =>
    have h := hw b List.mem_cons_self
    have he' : ∀ j, p ≤ j → j < p+width+xs.length*width → m' j = m j := by
      simpa [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using he
    refine ⟨bits_congr _ _ _ _ hx.1 (fun j hj hh => he' j hj (by omega)),
      ih (p+b.length) hx.2 (fun l hl => hw _ (.tail _ hl)) ?_⟩
    intro j hj hn; exact he' j (by omega) (by omega)

/-- A complete word consumes three setup instructions, eight instructions per
bit including its loop test, a terminal bit-loop test, and three write instructions. -/
theorem wordBody_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bs : List Bool) {p d i : ℕ}
    (hp : (s 50).val = p) (hd : (s 53).val = d) (hi : (s 54).val = i)
    (hw : (s 52).val = bs.length) (hone : (s 63).val = 1)
    (hfit : p+bs.length < 2^w) (hdfit : d+1 < 2^w) (hifit : i+1 < 2^w)
    (hb : BitsAt m p bs) :
    ∃ es t, Runs pub mac wordBody s m es t (Function.update m d (word w (value bs))) ∧
      TraceOK es [] (8*bs.length+7) ∧ Preserves scratch s t ∧
      (t 50).val = p+bs.length ∧ (t 53).val = d+1 ∧ (t 54).val = i+1 := by
  let a := effect false s m startWord
  have ha := effect_runs pub mac false s m startWord (by decide)
  change Runs pub mac startWord s m a.trace a.bank m at ha
  have a50 : (a.bank 50).val = p := by simpa [a,startWord,effect,Code.block,Function.update] using hp
  have a55 : (a.bank 55).val = 0 := by simp [a,startWord,effect,Code.block,Function.update]
  have a52 : (a.bank 52).val = 0+bs.length := by simpa [a,startWord,effect,Code.block,Function.update] using hw
  have a63 : (a.bank 63).val = 1 := by simpa [a,startWord,effect,Code.block,Function.update] using hone
  obtain ⟨fs,y,loop,ht,hy,hy50,hy56⟩ := bitLoop_runs pub mac a.bank m bs a50 a55 a52 a63 rfl hfit hb
  have h1 : s 63 = 1 := Fin.ext (by rw [hone, ← DiagonalResidueRAM.word_one]; exact
    (word_val w 1 (hone ▸ (s 63).isLt)).symm)
  have hyacc : y 56 = word w (value bs) := by
    simpa [a,startWord,Code.block,effect,Function.update,h1] using hy56
  have y53 : (y 53).val = d := by
    rw [hy 53 (by decide)]
    simpa [a,startWord,Code.block,effect,Function.update] using hd
  have y54 : (y 54).val = i := by
    rw [hy 54 (by decide)]
    simpa [a,startWord,Code.block,effect,Function.update] using hi
  have y63 : (y 63).val = 1 := (congrArg Fin.val (hy 63 (by decide))).trans a63
  let e := effect false y m finishWord
  have run := effect_runs pub mac false y m finishWord (by decide)
  change Runs pub mac finishWord y m e.trace e.bank e.mem at run
  have hem : e.mem = Function.update m d (word w (value bs)) := by
    simp [e,finishWord,Code.block,effect,y53,hyacc]
  rw [hem] at run
  refine ⟨_,e.bank,.seq ha (.seq loop run),?_,?_,?_,?_,?_⟩
  · have hta : TraceOK a.trace [] 3 := by simp [a,startWord,Code.block,effect,TraceOK,tick]
    have hte : TraceOK e.trace [] 3 := by simp [e,finishWord,Code.block,effect,TraceOK,tick]
    have he : 3 + (8*bs.length+1+3) = 8*bs.length+7 := by omega
    simpa only [List.nil_append, he] using hta.append (ht.append hte)
  · intro j hj
    have hd' : j ∉ digitScratch := fun h => hj (by simpa [scratch,digitScratch] using
      (show j = 50 ∨ j = 53 ∨ j = 54 ∨ j = 55 ∨ j = 56 ∨ j = 57 ∨ j = 59 ∨ j = 60 ∨ j = 61 from by
        simp [digitScratch] at h; tauto))
    have h₁ := hy j hd'
    simp [scratch] at hj
    simpa [e,finishWord,Code.block,effect,a,startWord,Function.update,hj] using h₁
  · simpa [e,finishWord,Code.block,effect,Function.update] using hy50
  · simp only [e,finishWord,Code.block,effect,BinaryOp.eval]
    simp [Function.update,Fin.val_add_eq_of_add_lt (show (y 53).val+(y 63).val < 2^w by omega),y53,y63]
  · simp only [e,finishWord,Code.block,effect,BinaryOp.eval]
    simp [Function.update,Fin.val_add_eq_of_add_lt (show (y 54).val+(y 63).val < 2^w by omega),y54,y63]

/-- All words are packed in sequence, on disjoint bounded input and output intervals.
The destination stores coincide with the mathematical little-endian interpretation. -/
theorem wordsLoop_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (xs : List (List Bool)) {p d i width total : ℕ}
    (hp : (s 50).val = p) (hd : (s 53).val = d) (hi : (s 54).val = i)
    (hc : (s 51).val = total) (hw : (s 52).val = width) (hone : (s 63).val = 1)
    (hlen : i+xs.length = total) (hwidth : ∀ b ∈ xs, b.length = width)
    (hfit : p+xs.length*width < 2^w) (hdfit : d+xs.length < 2^w)
    (hsep : p+xs.length*width ≤ d ∨ d+xs.length ≤ p) (hb : WordsAt m p xs) :
    ∃ es t, Runs pub mac (.whileLt 54 51 wordBody) s m es t (outputMemory m d xs) ∧
      TraceOK es [] (xs.length*(8*width+8)+1) ∧ Preserves scratch s t ∧
      (t 50).val = p+xs.length*width ∧ (t 53).val = d+xs.length := by
  induction xs generalizing s m p d i with
  | nil =>
    have heq : s 54 = s 51 := Fin.ext (by simp_all)
    refine ⟨_,s,.whileDone (by simp [heq]),?_,(fun _ _ => rfl),by simpa using hp,by simpa using hd⟩
    simp [TraceOK,tick]
  | cons b xs ih =>
    obtain ⟨hbits,hrest⟩ := hb
    have hbwidth := hwidth b List.mem_cons_self
    have hn := fun l (h : l ∈ xs) => hwidth l (.tail b h)
    simp only [List.length_cons, Nat.succ_mul] at hlen hfit hdfit hsep
    have htotal : total < 2^w := hc ▸ (s 51).isLt
    have guard : s 54 < s 51 := by change (s 54).val < (s 51).val; omega
    obtain ⟨es,t,run,htrace,hp',ht50,ht53,ht54⟩ := wordBody_runs pub mac s m b hp hd hi
      (hw.trans hbwidth.symm) hone (by omega) (by omega) (by omega) hbits
    let m' := Function.update m d (word w (value b))
    have hr : WordsAt m' (p+b.length) xs :=
      words_congr m m' _ width xs hrest hn (fun j hj hj' => by
        have : j ≠ d := by omega
        simp [m',this])
    obtain ⟨fs,z,loop,hft,hpr,hz50,hz53⟩ := ih t m' ht50 ht53 ht54
      ((congrArg Fin.val (hp' 51 (by decide))).trans hc) ((congrArg Fin.val (hp' 52 (by decide))).trans hw)
      ((congrArg Fin.val (hp' 63 (by decide))).trans hone) (by omega) hn (by omega) (by omega)
      (by omega) hr
    refine ⟨_,z,.whileStep guard run loop,?_,hp'.trans hpr,by simp only [List.length_cons, Nat.succ_mul]; omega,by simp only [List.length_cons]; omega⟩
    have he : 8*b.length+7+(xs.length*(8*width+8)+1)+1 = (b::xs).length*(8*width+8)+1 := by rw [List.length_cons,Nat.succ_mul xs.length (8*width+8)]; omega
    simpa only [he, List.nil_append] using (htrace.append hft).cons_tick

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyBitsWidth

/-! # Native validation of the bit width for a tally broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (TraceOK effect effect_runs)

/-- Width zero takes the short branch. Positive width performs a highest-bit test. -/
def widthTicks (width : ℕ) := if width = 0 then 3 else 6

/-- The physical width test accepts every fitting width, preserving every register
other than the two scratch values used for the high-bit calculation. -/
theorem widthGuard_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hone : (s 63).val = 1) (hfit : (s 52).val ≤ w) :
    ∃ es t, Runs pub mac widthGuard s m es t m ∧ TraceOK es [] (widthTicks (s 52).val) ∧
      Preserves [60,61] s t := by
  let a := Function.update s (60 : Reg) (0 : Word w)
  have init : Runs pub mac (.constant 60 0) s m [tick w] a m := Runs.localStep _ rfl rfl
  by_cases hz : (s 52).val = 0
  · have eq : a 52 = a 60 := by apply Fin.ext; simp [a,hz]
    have tail : Runs pub mac (.ifEq 52 60 .nop (.seq (.binary .sub 61 52 63) (.seq (.binary .shiftLeft 61 63 61)
      (.ifEq 61 60 .reject .nop)))) a m [tick w,tick w] a m :=
      .ifEq (by rw [ite_eq_left eq]; exact Runs.localStep _ rfl rfl)
    refine ⟨_,a,.seq init tail,?_,?_⟩
    · simp [TraceOK,tick,widthTicks,hz]
    · intro j hj
      simp at hj
      simp [a,hj]
  · have neq : a 52 ≠ a 60 := fun he => hz (by simpa [a] using congrArg Fin.val he)
    let y := Function.update a (61 : Reg) (a 52-a 63)
    let z := Function.update y (61 : Reg) (BinaryOp.shiftLeft.eval (y 63) (y 61))
    have sub : Runs pub mac (.binary .sub 61 52 63) a m [tick w] y m := Runs.localStep _ rfl rfl
    have shift : Runs pub mac (.binary .shiftLeft 61 63 61) y m [tick w] z m := Runs.localStep _ rfl rfl
    have hle : s 63 ≤ s 52 := by change (s 63).val ≤ (s 52).val; omega
    have sy : (y 61).val = (s 52).val-1 := by simp [y,a,Fin.sub_val_of_le hle,hone]
    have sy63 : (y 63).val = 1 := by simpa [y,a,Function.update] using hone
    have hk : (s 52).val-1 < w := by omega
    have hpow : 2 ^ ((s 52).val-1) < 2^w := Nat.pow_lt_pow_right Nat.one_lt_two hk
    have high : (z 61).val = 2 ^ ((s 52).val-1) := by
      simp [z,BinaryOp.eval,sy,sy63,hk,Nat.shiftLeft_eq,Nat.mod_eq_of_lt hpow]
    have zero : (z 60).val = 0 := by simp [z,y,a,Function.update]
    have test : z 61 ≠ z 60 := fun he => by rw [he,zero] at high; exact (Nat.ne_of_gt (Nat.two_pow_pos _)) high.symm
    have yes : Runs pub mac (.ifEq 61 60 .reject .nop) z m [tick w,tick w] z m :=
      .ifEq (by rw [ite_eq_right test]; exact Runs.localStep _ rfl rfl)
    have main := Runs.ifEq (s := a) (x := 52) (y := 60) (a := .nop)
      (b := .seq (.binary .sub 61 52 63) (.seq (.binary .shiftLeft 61 63 61) (.ifEq 61 60 .reject .nop)))
      (by simpa only [ite_eq_right neq] using Runs.seq sub (Runs.seq shift yes))
    refine ⟨_,z,.seq init main,?_,?_⟩
    · simp [TraceOK,tick,widthTicks,hz]
    · intro j hj
      simp at hj
      simp [z,y,a,Function.update,hj]

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteChunkFrame

/-!
# Greedy finite-PC chunks and the transmitted word-sized register frame

A locally executed prefix evolves the architectural registers and cumulative
clock exactly as the word-PC replay used by the global handoff chain. At its
boundary, a remaining instruction yields a live handoff precisely when its full
charge exceeds the residual local budget. A terminal instruction yields the
canonical accepted frame even if the local countdown has reached zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamRAM
open TeamLocalClock

variable {w p r k m : ℕ}

/-- End-of-block status on a valid native continuation. -/
def chunkMode (tail : List (TeamRAM.Event w)) (s : TeamOpcode.State w p r) : Finish.Mode p :=
  if tail.isEmpty then .accepted else .live s.pc

/-- Physical pre-callback clock exit for a completed block. -/
def chunkExit (tail : List (TeamRAM.Event w)) (s : TeamOpcode.State w p r) : TeamLocalClock.Loop.Exit p r m :=
  if tail.isEmpty then .accepted else .handoff s.pc

/-- The word-sized register replay on every actual locally charged chunk returns the
encoded finite-PC state reached by the very same guessed words and branch bits. -/
theorem Chunk.word_advance {P : TeamOpcode.Program p r k m} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w m} {s z : TeamOpcode.State w p r} {c fin : Window w}
    {es : List (TeamRAM.Event w)} (run : Chunk (P.fetch pub lib) s c es z fin) (fits : p ≤ 2^w) :
    TeamTapeHandoff.advance (Model.wordFetch P pub lib) (Model.encode s) es = some (Model.encode z) := by
  induction run with
  | nil => rfl
  | cons action step budget bound rest ih =>
    simp only [TeamTapeHandoff.advance, Model.fetch_encode P pub lib fits, Model.advance_mapControl,
      step, Option.map_some, ih]

/-- Capturing the word-sized continuation transmits exactly its finite PC and registers
until the residual native path is empty, when it transmits the canonical halt. -/
theorem capture_local (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w m) (z : TeamOpcode.State w p r) (fits : p ≤ 2^w)
    (tail : List (TeamRAM.Event w)) (valid : Local (P.fetch pub lib) z tail) (elapsed : Word w) :
    capture (Model.wordFetch P pub lib) (Model.encode z) elapsed =
      Finish.frame (chunkMode tail z) z.reg elapsed := by
  rw [capture, Model.fetch_encode P pub lib fits]
  cases tail with
  | nil =>
    change P.fetch pub lib z = .accept at valid
    rw [valid]; rfl
  | cons e es =>
    have ha := valid.1
    cases h : P.fetch pub lib z <;> first | rfl | simp [h, TeamRAM.Instr.action] at ha

/-- The full-word handoff chain tests the exact outcome produced by the finite-PC
signed local execution, including the non-wrapping cumulative elapsed clock. -/
theorem Chunk.nextFrame {P : TeamOpcode.Program p r k m} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w m} {s z : TeamOpcode.State w p r} {c fin : Window w}
    {es tail : List (TeamRAM.Event w)} (run : Chunk (P.fetch pub lib) s c es z fin)
    (valid : Local (P.fetch pub lib) z tail) (fits : p ≤ 2^w) (limit : Word w)
    (total : limit.val = c.elapsed.val+c.global.val) :
    TeamTapeHandoff.nextFrame (Model.wordFetch P pub lib) limit
      (.live (packed w s.pc.val) s.reg c.elapsed) es =
      some (Finish.frame (chunkMode tail z) z.reg fin.elapsed) := by
  have safe : c.Safe := by change c.elapsed.val + c.global.val < 2^w; rw [← total]; exact limit.isLt
  obtain ⟨_,hg,_,_,_,ht,_⟩ := run.clock safe
  have cap : c.elapsed.val + cost es ≤ limit.val := by omega
  have he : packed w (c.elapsed.val+cost es) = fin.elapsed := by
    apply Fin.ext
    rw [packed_val (lt_of_le_of_lt cap limit.isLt), ht]
  change (if c.elapsed.val + cost es ≤ limit.val then
    (TeamTapeHandoff.advance (Model.wordFetch P pub lib) (Model.encode s) es).map
      (fun a => capture (Model.wordFetch P pub lib) a (packed w (c.elapsed.val+cost es))) else none) = _
  simp only [cap, ite_true, run.word_advance fits, Option.map_some, he, capture_local P pub lib z fits tail valid]

/-- A locally charged chunk has the prescribed physical end exit exactly when it is greedy.
The residual path's first opcode is inspected with its full burst before any mutation. -/
theorem Chunk.close_iff_maximal {P : TeamOpcode.Program p r k m} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w m} {s z : TeamOpcode.State w p r} {c fin : Window w}
    {es tail : List (TeamRAM.Event w)} (run : Chunk (P.fetch pub lib) s c es z fin)
    (valid : Local (P.fetch pub lib) z tail) (safe : c.Safe)
    (burst : ∀ e ∈ tail, e.action.extra ≤ fin.cap.val) :
    TeamLocalClock.Loop.result P pub z fin.block fin.global fin.elapsed fin.cap =
      (chunkExit tail z, fin.bank pub z) ↔ Team.MaximalBlock (fun e => e.action.extra) c.block.val es tail := by
  obtain ⟨hb,_,_,hfin,_,_,_⟩ := run.clock safe
  cases tail with
  | nil =>
    change P.fetch pub lib z = .accept at valid
    have hk := (accept_iff P pub lib z).mp valid
    simp [TeamLocalClock.Loop.result, hk, chunkExit, Window.bank, Team.MaximalBlock, hb]
  | cons e xs =>
    have act := valid.1
    have eq := opcodeBurst_eq P pub lib z _ act
    have hr := result_action P pub lib z fin _ act (burst e (by simp))
    have max : Team.MaximalBlock (fun e : TeamRAM.Event w => e.action.extra) c.block.val es (e::xs) ↔
        fin.block.val < 1 + (opcodeBurst P z).val := by
      simp [Team.MaximalBlock, hb, eq]
      unfold TeamTapeHandoff.cost at hfin hb
      omega
    rw [hr, max, ← decision_handoff_iff fin.block.val fin.global.val (opcodeBurst P z).val]
    cases hd : decision fin.block.val fin.global.val (opcodeBurst P z).val <;>
      simp [TeamLocalClock.Loop.afterGuard, hd, chunkExit, Window.bank]

/-- A greedy valid processor block closes with exactly the frame expected by the global
word-PC chain. The bank returned by its physical preflight is the complete end bank
of this signed local chunk. -/
theorem Chunk.scheduled {P : TeamOpcode.Program p r k m} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w m} {s z : TeamOpcode.State w p r} {c fin : Window w}
    {es tail : List (TeamRAM.Event w)} (run : Chunk (P.fetch pub lib) s c es z fin)
    (valid : Local (P.fetch pub lib) z tail) (fits : p ≤ 2^w) (limit : Word w)
    (total : limit.val = c.elapsed.val+c.global.val) (burst : ∀ e ∈ tail, e.action.extra ≤ fin.cap.val)
    (greedy : Team.MaximalBlock (fun e => e.action.extra) c.block.val es tail) :
    TeamLocalClock.Loop.result P pub z fin.block fin.global fin.elapsed fin.cap = (chunkExit tail z, fin.bank pub z) ∧
      TeamTapeHandoff.nextFrame (Model.wordFetch P pub lib) limit
        (.live (packed w s.pc.val) s.reg c.elapsed) es =
        some (Finish.frame (chunkMode tail z) z.reg fin.elapsed) :=
  ⟨(run.close_iff_maximal valid (by change c.elapsed.val + c.global.val < 2^w; rw [← total]; exact limit.isLt) burst).mpr greedy, run.nextFrame valid fits limit total⟩

end TeamSite

end BorderVNP
end Computability
end OAI

end
