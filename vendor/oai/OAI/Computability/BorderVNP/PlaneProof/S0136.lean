module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0126
public import OAI.Computability.BorderVNP.PlaneProof.S0055
public import OAI.Computability.BorderVNP.PlaneProof.S0100
public import OAI.Computability.BorderVNP.PlaneProof.S0013
public import OAI.Computability.VPVNP.RAMRecordIndex
public import OAI.Computability.BorderVNP.PlaneProof.S0117
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0079

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamTapeInputRouteVerify

/-! # Validating the occupied physical sorter banks selected by the router

The saved public presence bit selects the ordinary checker or the conjunction of two
virtual-site checkers. Each canonicality guard has separate scratch; the bank of each
post-pass is wired directly to the router output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute.Verify

open VPVNP BurstRAM RAMTape RAMLayout RAMSerialization TeamTapeSorting

attribute [local instance] TeamTapeSorting.portDecidableEq

/-- Guard scratch for the two virtual blocks alongside the router's actual stacks. -/
abbrev Port := (Bool × Sorter.Port) ⊕ TeamTapeInputRoute.Port

/-- The canonicality guard and sorter on each lane share the physical bank prepared by
the owner, with disjoint scratch. -/
def lanePort (b : Bool) : TeamTapeSorting.Port → Port
  | .inl k => .inl (b,k)
  | .inr k => .inr (.post b k)

private theorem lane_inj (b : Bool) : Function.Injective (lanePort b) := by
  rintro (k | k) (j | j) h <;> simp_all [lanePort]

private def lanePair (p : Bool × TeamTapeSorting.Port) := lanePort p.1 p.2

private theorem pair_inj : Function.Injective lanePair := by
  rintro ⟨b, k | k⟩ ⟨c, j | j⟩ h <;> simp_all [lanePair,lanePort]

private abbrev presence : Port := .inr secondFlag
private def one := TeamTapeSorting.program.onPorts (lanePort false)
private def two := (Lanes.both TeamTapeSorting.program).onPorts lanePair

/-- One closed checker on the primary bank, or two closed checks linked by the accepting
halt of the first. The selector is the actual bit retained by the metadata parser. -/
def terminal : FiniteRoutine Port := .ofRoutine
  (Routine.popCase presence (Routine.halt false) one.body two.body)

private theorem stops_choice {K Q R : Type} [DecidableEq K] (k : K) (low : Routine K Q)
    (high : Routine K R) (b : Bool) (s : Stacks K) (rest : List Bool) (h : s k = b :: rest)
    (c : ℕ → Stacks K → Prop) (t : ℕ) :
    (Routine.popCase k (Routine.halt false) low high).AllStops c (t+1) s ↔
      if b then high.AllStops c t (Function.update s k rest)
      else low.AllStops c t (Function.update s k rest) := by
  let outer := Routine.popCase k (Routine.halt false) low high
  change outer.AllStopsFrom c (t+1) (some outer.entry) s ↔ _
  rw [Routine.AllStopsFrom]
  cases b with
  | false =>
    simpa only [outer,Routine.popCase,h,List.head?_cons,List.tail_cons,Function.comp_apply,
      Option.elim_some,Routine.allStopsFrom_none,Bool.false_eq_true,ite_false] using
      Routine.allStopsFrom_install outer low (Sum.inr ∘ Sum.inr ∘ Sum.inl) none (fun _ => rfl)
        c t (some low.entry) (Function.update s k rest)
  | true =>
    simpa only [outer,Routine.popCase,h,List.head?_cons,List.tail_cons,Function.comp_apply,
      Option.elim_some,Routine.allStopsFrom_none,ite_true] using
      Routine.allStopsFrom_install outer high (Sum.inr ∘ Sum.inr ∘ Sum.inr) none (fun _ => rfl)
        c t (some high.entry) (Function.update s k rest)

variable {d e w : ℕ}

/-- Local message formatting and memory consistency at one virtual block. -/
def valid (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w) (a : Fields d e w)
    (x : ℕ → Option (WordRecord w)) (v : Word d) : Prop :=
  FormatAt hw hc a v ∧ MemoryAt (memory hw hc a) v (RAMSort.block (2+e) v.val (wire x))

/-- The conjunction of the checks on precisely the virtual blocks of the real owner. -/
def ownerValid (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w) (a : Fields d e w)
    (x : ℕ → Option (WordRecord w)) (v : Word d) (other : Option (Word d)) : Prop :=
  valid hw hc a x v ∧ ∀ u, other = some u → valid hw hc a x u

/-- For every clock above the two-site budget the branch selected by the public flag
checks exactly the owner's occupied banks. Every branch halts. -/
theorem terminal_spec (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w) (a : Fields d e w)
    (x : ℕ → Option (WordRecord w)) (v : Word d) (other : Option (Word d))
    (s : Stacks Port) (tail : List Bool) (hflag : s presence = other.isSome :: tail)
    (hfirst : s ∘ lanePort false = siteInput hw a v x)
    (hsecond : ∀ u, other = some u → s ∘ lanePort true = siteInput hw a u x)
    (t : ℕ) (ht : 2*siteBudget d e w+1 ≤ t) :
    (∀ c, terminal.body.count c t s =
      @ite ℕ (ownerValid hw hc a x v other) (Classical.propDecidable _) 1 0) ∧
    ∀ c, terminal.body.AllStops c t s := by
  classical
  let n := t-1
  let next := Function.update s presence tail
  have he : t = n+1 := by dsimp [n]; omega
  have hn : siteBudget d e w ≤ n := by dsimp [n]; omega
  have eq (b : Bool) : next ∘ lanePort b = s ∘ lanePort b := by
    funext k; cases k <;> simp [next,lanePort]
  cases other with
  | none =>
    have hr := program_spec hw hc a v x n hn
    have ec (c) : one.body.count c n next =
        @ite ℕ (valid hw hc a x v) (Classical.propDecidable _) 1 0 := by
      rw [one, FiniteRoutine.count_onPorts _ _ (lane_inj false), eq, hfirst]
      exact hr.1 _
    have es (c) : one.body.AllStops c n next := by
      rw [one, FiniteRoutine.allStops_onPorts _ _ (lane_inj false), eq, hfirst]; exact hr.2 _
    constructor
    · intro c
      change (Routine.popCase presence (Routine.halt false) one.body two.body).count c t s = _
      rw [he, Routine.count_popCase, hflag]
      simpa [ownerValid] using ec c
    · intro c
      rw [he]
      exact (stops_choice presence one.body two.body false s tail hflag c n).mpr (es c)
  | some u =>
    let k := siteBudget d e w
    let m := n-k
    have hm : k ≤ m := by dsimp [m,k,n]; omega
    have hk : n = k+m := by dsimp [m,k]; omega
    let bank := next ∘ lanePair
    have hi₀ : bank ∘ Prod.mk false = siteInput hw a v x := (eq false).trans hfirst
    have hi₁ : bank ∘ Prod.mk true = siteInput hw a u x := (eq true).trans (hsecond u rfl)
    let I (p : Word d) := @ite ℕ (valid hw hc a x p) (Classical.propDecidable _) 1 0
    have first : (∀ c, TeamTapeSorting.program.body.count c k (bank ∘ Prod.mk false) = I v) ∧
        ∀ c, TeamTapeSorting.program.body.AllStops c k (bank ∘ Prod.mk false) := by
      rw [hi₀]; exact program_spec hw hc a v x k le_rfl
    have second : ∀ t ≥ m, (∀ c, TeamTapeSorting.program.body.count c t (bank ∘ Prod.mk true) = I u) ∧
        ∀ c, TeamTapeSorting.program.body.AllStops c t (bank ∘ Prod.mk true) := by
      intro t ht; rw [hi₁]; exact program_spec hw hc a u x t (hm.trans ht)
    have checks := Lanes.both_spec TeamTapeSorting.program bank k m (I v) (I u) first second
    have answer : I v * I u = @ite ℕ (ownerValid hw hc a x v (some u)) (Classical.propDecidable _) 1 0 := by
      by_cases hv : valid hw hc a x v <;> by_cases hu : valid hw hc a x u <;> simp [I,ownerValid,hv,hu]
    have ec (c) : two.body.count c n next = I v * I u := by
      rw [two, FiniteRoutine.count_onPorts _ _ pair_inj, hk]; exact checks.1 _
    have es (c) : two.body.AllStops c n next := by
      rw [two, FiniteRoutine.allStops_onPorts _ _ pair_inj, hk]; exact checks.2 _
    constructor
    · intro c
      change (Routine.popCase presence (Routine.halt false) one.body two.body).count c t s = _
      rw [he,Routine.count_popCase,hflag]
      exact (ec c).trans answer
    · intro c
      rw [he]
      exact (stops_choice presence one.body two.body true s tail hflag c n).mpr (es c)

end TeamTapeInputRoute.Verify

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionPinsInput

/-! # Pin lookup in the initialized memory of the actual processor tapes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP BurstRAM

/-- The three fields extracted from each processor tape by the public input parser. -/
structure ProcessorFields (L : Layout) where
  /-- The whole literal, including its pinned program prefix and length words. -/
  literal : Fin L.processors → List Bool
  /-- The separate exterior bit strings in physical order. -/
  exterior : Fin L.processors → List (List Bool)
  /-- The final, literal-width array carrying the additional pins. -/
  pins : Fin L.processors → List Bool
  /-- Each literal has the publicly specified bit count. -/
  literal_length (i) : (literal i).length = L.literal
  /-- Each processor has an exterior block for every other team. -/
  exterior_count (i) : (exterior i).length = L.teams-1
  /-- Each partner block occupies the public link width. -/
  link_length (i) (bs : List Bool) (h : bs ∈ exterior i) : bs.length = L.link
  /-- The additional pin array has exactly the same width as the literal. -/
  pins_length (i) : (pins i).length = L.literal

namespace ProcessorFields

variable {L : Layout} (r : ProcessorFields L)

/-- The exterior fields occupy a consecutive array of link-width blocks. -/
theorem exterior_length (i : Fin L.processors) : (r.exterior i).flatten.length = (L.teams-1) * L.link := by
  have lengths : (r.exterior i).map List.length = (r.exterior i).map (fun _ => L.link) :=
    List.map_congr_left (r.link_length i)
  simp [List.length_flatten, lengths, r.exterior_count]

/-- One complete RAM initialization segment as returned by the processor's input parser. -/
def row (i : Fin L.processors) : List Bool :=
  TeamTapeInput.inputData (r.literal i) (r.exterior i) (r.pins i)

/-- The actual concatenation of the processor segments in memory address order. -/
def header : List Bool := (List.ofFn r.row).flatten

/-- The consecutive additional pins obtained by omitting each literal and exterior block. -/
def pinBits : List Bool := (List.ofFn r.pins).flatten

/-- Every physical processor segment occupies exactly one stride. -/
theorem row_length (i : Fin L.processors) : (r.row i).length = L.stride := by
  simp [row, TeamTapeInput.inputData, r.literal_length, r.exterior_length, r.pins_length,
    Layout.stride, Layout.offset, Nat.add_assoc]

/-- The initialized memory occupies the full declared processor interval. -/
theorem header_length : r.header.length = L.processors * L.stride := by
  simp [header, List.length_flatten, List.map_ofFn, Function.comp_def, r.row_length]

/-- The total flat width of all additional pin blocks. -/
theorem pinBits_length : r.pinBits.length = L.count := by
  simp [pinBits, List.length_flatten, List.map_ofFn, Function.comp_def, r.pins_length, Layout.count]

/-- Read a rectangular array of processor rows at its row-major address. -/
theorem getElem?_rows {α : Type*} {N W : ℕ} (f : Fin N → List α)
    (hw : ∀ i, (f i).length = W) (i : Fin N) (j : ℕ) (hj : j < W) :
    (List.ofFn f).flatten[i.val * W + j]? = (f i)[j]? := by
  apply (RAMSort.getElem?_flatten_rect (rows := List.ofFn f) (W := W) ?_
    (by simp : i.val < (List.ofFn f).length) hj).trans
  · simp only [List.getElem_ofFn, Fin.eta]
  · intro a ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    exact hw k

/-- Reading an actual live pin address gives the corresponding entry in the
concatenated secondary fields, for every flat index. -/
theorem header_pin (x : ℕ) (hx : x < L.count) :
    r.header[livePinAddress L.teams L.literal L.link x]? = r.pinBits[x]? := by
  change x < L.processors * L.literal at hx
  have hl : 0 < L.literal := Nat.pos_of_ne_zero (by intro h; simp [h] at hx)
  let i : Fin L.processors := ⟨x / L.literal, (Nat.div_lt_iff_lt_mul hl).2 hx⟩
  have hj := Nat.mod_lt x hl
  have hj' : L.offset + x % L.literal < L.stride := by unfold Layout.stride; omega
  have lookup := getElem?_rows r.row r.row_length i (L.offset+x%L.literal) hj'
  have pinsLookup := getElem?_rows r.pins r.pins_length i (x%L.literal) hj
  have hflat : i.val * L.literal + x%L.literal = x := Nat.div_add_mod' x L.literal
  rw [hflat] at pinsLookup
  rw [header, livePinAddress_layout, Nat.add_assoc, lookup, pinBits, pinsLookup]
  unfold row TeamTapeInput.inputData
  have hlen : (r.literal i ++ (r.exterior i).flatten).length = L.offset := by
    simp [Layout.offset, r.literal_length, r.exterior_length]
  rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]

/-- A literal lookup reads the original program-prefix or free literal bit at its offset. -/
theorem header_literal (i : Fin L.processors) (j : Fin L.literal) :
    r.header[i.val*L.stride+j.val]? = (r.literal i)[j.val]? := by
  have hj : j.val < L.stride := by unfold Layout.stride; omega
  rw [header, getElem?_rows r.row r.row_length i j hj]
  unfold row TeamTapeInput.inputData
  have lit : j.val < (r.literal i).length := by rw [r.literal_length]; exact j.isLt
  rw [List.append_assoc, List.getElem?_append_left lit]

/-- The genuine input segment agrees word for word with the initialized processor tapes. -/
def ContainsInput {w : ℕ} (m : Memory w) : Prop :=
  ∀ a < r.header.length, m a = TeamTapeInputEmit.headerWord w r.header a

/-- The time-zero memory reconstructed from the actual read/write records has the input segment. -/
theorem containsInput_initial (w : ℕ) :
    r.ContainsInput (RAMMemory.initialMemory r.header.length (TeamTapeInputEmit.headerWord w r.header)) :=
  fun _ h ↦ ite_eq_left h

/-- Booting a frame above the input segment preserves every actual processor bit. -/
theorem ContainsInput.boot {w : ℕ} {r : ProcessorFields L} {m : Memory w} (h : r.ContainsInput m)
    (pub : Arg → Word w) (count : ℕ) (above : r.header.length ≤ (pub 0).val) :
    r.ContainsInput (bootMemory pub m count) := by
  intro a ha
  have lt : a < (pub 0).val := ha.trans_le above
  simpa [bootMemory, Nat.not_le.mpr lt] using h a ha

/-- A later store outside the input segment preserves the actual processor words. -/
theorem ContainsInput.store {w : ℕ} {r : ProcessorFields L} {m : Memory w} (h : r.ContainsInput m)
    (a : ℕ) (v : Word w) (above : r.header.length ≤ a) : r.ContainsInput (Function.update m a v) :=
  fun _ hi ↦ (Function.update_of_ne (hi.trans_le above).ne ..).trans (h _ hi)

/-- Every preserved live-word probe decodes the secondary pin at the same flat index. -/
theorem ContainsInput.pin {w : ℕ} {r : ProcessorFields L} {m : Memory w} (h : r.ContainsInput m)
    (x : ℕ) (hx : x < L.count) :
    m (livePinAddress L.teams L.literal L.link x) = TeamTapeInputEmit.headerWord w r.pinBits x := by
  rw [h _ (r.header_length ▸ livePinAddress_lt L hx)]
  simp only [TeamTapeInputEmit.headerWord, r.header_pin x hx]

/-- A preserved literal probe returns the original bit of that processor's literal. -/
theorem ContainsInput.literal {w : ℕ} {r : ProcessorFields L} {m : Memory w}
    (h : r.ContainsInput m) (i : Fin L.processors) (j : Fin L.literal) :
    m (i.val*L.stride+j.val) = TeamTapeInputEmit.headerWord w (r.literal i) j.val := by
  have hj : j.val < L.stride := by unfold Layout.stride; omega
  have ha : i.val * L.stride + j.val < r.header.length := by
    rw [r.header_length]
    exact (Nat.add_lt_add_left hj _).trans_le ((Nat.succ_mul _ _).symm ▸
      Nat.mul_le_mul_right L.stride i.isLt)
  rw [h _ ha]
  simp only [TeamTapeInputEmit.headerWord, r.header_literal]

/-- In the transcript checker's actual time-zero memory, the addressed word encodes
the same bit as the flat index into the collected pin fields. -/
theorem initialized_pin (w x : ℕ) (hx : x < L.count) :
    RAMMemory.initialMemory r.header.length (TeamTapeInputEmit.headerWord w r.header)
        (livePinAddress L.teams L.literal L.link x) =
      TeamTapeInputEmit.headerWord w r.pinBits x :=
  (r.containsInput_initial w).pin x hx

end ProcessorFields

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAAdviceProof

/-! # Exact memory image of the literal advice copy -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The address directory for one bit of advice in each of the first processors. -/
structure AdviceLayout where
  /-- Offset from the start of each source processor's literal. -/
  offset : ℕ
  /-- Number of actual copied words. -/
  count : ℕ
  /-- Start of the consecutive output array. -/
  dst : ℕ

/-- The three directory entries are loaded from the original shared-memory frame. -/
def AdviceLayout.At (a : AdviceLayout) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop :=
  frameField pub mem 26 = a.offset ∧ frameField pub mem 27 = a.count ∧ frameField pub mem 28 = a.dst

/-- Address of the advice bit in the literal field of the specified processor. -/
def AdviceLayout.src (a : AdviceLayout) (f : BroadcastFrame) (i : ℕ) := i*f.stride+a.offset

/-- The physical source and destination intervals are addressable and disjoint. -/
structure AdviceLayout.Fits (a : AdviceLayout) (f : BroadcastFrame) (w base : ℕ) : Prop where
  /-- The source offset belongs to the first literal, before the exterior bits. -/
  literal : a.offset < f.literal
  /-- There is an initialized processor segment for every requested advice bit. -/
  count : a.count ≤ f.processors
  /-- Every destination word fits. -/
  dest : a.dst + a.count ≤ 2^w
  /-- Stores cannot overwrite any part of an initialized processor tape. -/
  sourceDisjoint : ∀ x < f.processors*f.stride, ¬ (a.dst ≤ x ∧ x-a.dst < a.count)
  /-- Stores cannot overwrite any of the 31 boot-frame fields. -/
  frameDisjoint : ∀ j < 31, ¬ (a.dst ≤ base+j ∧ base+j-a.dst < a.count)

/-- The array after processing the first `n` source processors. -/
def AdviceLayout.copied (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ) (n x : ℕ) : ℕ :=
  if a.dst ≤ x ∧ x-a.dst < n then original (a.src f (x-a.dst)) else original x

/-- Every addressed output word is exactly the processor's original literal word. -/
theorem AdviceLayout.copied_at (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ) {i n : ℕ}
    (hi : i < n) : a.copied f original n (a.dst+i) = original (a.src f i) := by simp [copied,hi]

/-- Any physical address outside the output interval retains its original word. -/
theorem AdviceLayout.copied_outside (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ)
    {x n : ℕ} (hx : ¬ (a.dst ≤ x ∧ x-a.dst < n)) : a.copied f original n x = original x := by
  simp [copied,hx]

private theorem copied_next (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ) (i : ℕ) :
    Function.update (a.copied f original i) (a.dst+i) (original (a.src f i)) = a.copied f original (i+1) := by
  funext x
  by_cases hx : x = a.dst+i
  · subst x; simp [AdviceLayout.copied]
  · rw [Function.update_of_ne hx]
    unfold AdviceLayout.copied
    split_ifs <;> first | rfl | omega

/-- A requested literal slot is inside the corresponding processor's input segment. -/
theorem AdviceLayout.src_lt_input {a : AdviceLayout} {f : BroadcastFrame} {w base : ℕ}
    (fit : a.Fits f w base) {i : ℕ} (hi : i < a.count) : a.src f i < f.processors*f.stride := by
  have h₁ : a.offset < f.stride := by unfold BroadcastFrame.stride; have := fit.literal; omega
  have h₂ := Nat.mul_le_mul_right f.stride (hi.trans_le fit.count : i < f.processors)
  rw [Nat.succ_mul] at h₂
  unfold src; omega

private structure AdviceState (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ) (bank : Reg → ℕ)
    (i : ℕ) (z : NatState) : Prop where
  off : z.reg 34 = a.offset
  count : z.reg 35 = a.count
  dst : z.reg 36 = a.dst
  stride : z.reg 38 = f.stride
  cursor : z.reg 39 = i
  one : z.reg 40 = 1
  two : z.reg 41 = 2
  memory : z.mem = a.copied f original i
  keep : ∀ j : Reg, j.val < 30 → z.reg j = bank j

private theorem advice_setup {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val) :
    BoundedRun pub macros literalAdviceSetup s m literalAdviceSetup.slots
      (AdviceState a f (readings m) (readings s) 0) := by
  obtain ⟨_,r,p,lit,link,_,_⟩ := image
  obtain ⟨off,count,dst⟩ := fields
  have hs : f.stride < 2^w := by
    have hh := Nat.le_mul_of_pos_left f.stride fit.procs
    exact hh.trans_lt (fit.input.trans_lt (pub 0).isLt)
  have size : (pub 0).val + 28 < 2^w := by have := fit.frame; have := fit.out; omega
  have nonzero : w ≠ 0 := by rintro rfl; simp at size
  have read (d : Reg) (k : Word 8) (hk : k.val ≤ 28) (t : Reg → ℕ) :
      (readFrame d 62 63 k).safeReadOnly w (readings pub) (readings m) t := by
    simp (config := {decide := true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,readings]
    omega
  have guard : ¬ f.processors < a.count := Nat.not_lt.mpr room.count
  have safe : literalAdviceSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [literalAdviceSetup,Code.block,readFrameFixed,requireLt,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r,p,lit,link,off,count,dst,guard,
      room.literal,read _ _ (by decide : (1:Word 8).val ≤ 28),
      read _ _ (by decide : (2:Word 8).val ≤ 28), read _ _ (by decide : (3:Word 8).val ≤ 28),
      read _ _ (by decide : (4:Word 8).val ≤ 28), read _ _ (by decide : (26:Word 8).val ≤ 28),
      read _ _ (by decide : (27:Word 8).val ≤ 28), read _ _ (by decide : (28:Word 8).val ≤ 28)]
    have := fit.three
    unfold BroadcastFrame.stride at hs
    omega
  obtain ⟨es,t,run,cap,val⟩ := literalAdviceSetup.runReadOnly pub macros m s safe
  refine ⟨es,t,m,run,cap,?_⟩
  constructor
  case keep =>
    intro j hj
    exact (congrFun val j).trans (literalAdviceSetup.evalNat_protected _ _ _
      (by decide : literalAdviceSetup.protects 30 = true) j hj)
  case memory => funext x; simp [AdviceLayout.copied,NatState.ofWords]
  all_goals
    change readings t _ = _
    rw [val]
    simp (config := {decide := true}) [literalAdviceSetup,Code.block,
      Code.evalNat,readFrameFixed,addressOp,requireLt,r,p,lit,link,off,count,dst,guard,
      room.literal,BroadcastFrame.stride,Nat.add_comm,Nat.mul_comm]

private theorem advice_bit {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (original : ℕ → ℕ) (bank : Reg → ℕ)
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val)
    (boolean : ∀ i < a.count, original (a.src f i) < 2)
    (i : ℕ) (hi : i < a.count) (s : Bank w) (m : Memory w)
    (hs : AdviceState a f original bank i (.ofWords s m)) :
    BoundedRun pub macros literalAdviceBit s m literalAdviceBit.slots (AdviceState a f original bank (i+1)) := by
  let st := NatState.ofWords s m
  have off : st.reg 34 = a.offset := hs.off
  have count : st.reg 35 = a.count := hs.count
  have dest : st.reg 36 = a.dst := hs.dst
  have stride : st.reg 38 = f.stride := hs.stride
  have cur : st.reg 39 = i := hs.cursor
  have one : st.reg 40 = 1 := hs.one
  have two : st.reg 41 = 2 := hs.two
  have addr := AdviceLayout.src_lt_input room hi
  have inside : i*f.stride+a.offset < 2^w := addr.trans_le (fit.input.trans (pub 0).isLt.le)
  have outside : ¬ (a.dst ≤ a.src f i ∧ a.src f i - a.dst < i) :=
    fun h => room.sourceDisjoint _ addr ⟨h.1,h.2.trans hi⟩
  have originalBit : st.mem (i*f.stride+a.offset) = original (a.src f i) :=
    (congrFun hs.memory _).trans (a.copied_outside f original outside)
  have bit := boolean i hi
  have stridePos : 0 < f.stride := by unfold BroadcastFrame.stride; have := room.literal; omega
  have procFits : f.processors < 2^w :=
    (Nat.le_mul_of_pos_right _ stridePos).trans_lt (fit.input.trans_lt (pub 0).isLt)
  have safe : literalAdviceBit.fixedSafe w (readings pub) st := by
    simp (config := {decide := true}) [literalAdviceBit,Code.block,Code.fixedSafe,Code.fixedEval,
      requireLt,Code.evalNat,Code.safeReadOnly,addressOpFits,addressOp,cur,stride,off,dest,one,two,originalBit,bit]
    have := room.dest
    have := room.count
    omega
  apply (literalAdviceBit.runFixed pub macros s m safe).mono le_rfl
  intro z hz
  rw [hz]
  constructor
  case keep =>
    intro j hj
    exact (literalAdviceBit.fixedEval_protected (readings pub) st
      (by decide : literalAdviceBit.protects 30 = true) j hj).trans (hs.keep j hj)
  case memory =>
    change (literalAdviceBit.fixedEval (readings pub) st).mem = _
    simp (config := {decide := true}) [literalAdviceBit,Code.block,Code.fixedEval,Code.evalNat,
      requireLt,addressOp,cur,stride,off,dest,two,originalBit,bit,← copied_next]
    exact congrArg (fun b => Function.update b (a.dst+i) (original (a.src f i))) hs.memory
  all_goals
    change (literalAdviceBit.fixedEval (readings pub) st).reg _ = _
    simp (config := {decide := true}) [literalAdviceBit,Code.block,Code.fixedEval,Code.evalNat,
      requireLt,addressOp,cur,one,off,dest,two,stride,originalBit,bit,count]

/-- A fitted finite word table copies exactly the declared physical literal bits.
The formula for the memory image covers every address, including untouched
input tapes and frame slots. Each copied bit uses a constant number of ticks. -/
theorem readLiteralAdvice_run {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val)
    (boolean : ∀ i < a.count, readings m (a.src f i) < 2) :
    BoundedRun pub macros readLiteralAdvice s m (literalAdviceSetup.slots+a.count*(literalAdviceBit.slots+1)+1)
      (fun z => z.mem = a.copied f (readings m) a.count ∧ ∀ j : Reg, j.val < 30 → z.reg j = (s j).val) := by
  have start := advice_setup f a pub macros s m image fields fit room
  let I := AdviceState a f (readings m) (readings s)
  have loop t mt (h : I 0 (.ofWords t mt)) := run_counted_loop pub macros 39 35 literalAdviceBit
    a.count literalAdviceBit.slots I (fun _ _ h => ⟨h.cursor,h.count⟩)
    (fun i hi => advice_bit f a pub macros (readings m) (readings s) fit room boolean i hi)
    0 (Nat.zero_le _) t mt h
  apply (start.seq loop).mono
  · simp [Nat.add_assoc]
  · exact fun _ h => ⟨h.memory,h.keep⟩

/-- Arbitrary successful native returns have the identical memory image and
preserve the same low registers. -/
theorem readLiteralAdvice_test {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val)
    (boolean : ∀ i < a.count, readings m (a.src f i) < 2) :
    TestRun pub macros readLiteralAdvice s m (literalAdviceSetup.slots+a.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = a.copied f (readings m) a.count ∧ ∀ j : Reg, j.val < 30 → z.reg j = (s j).val) :=
  (readLiteralAdvice_run f a pub macros s m image fields fit room boolean).asTest (by decide)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionPinsStep

/-! # Semantics of one substituted index position -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

instance (L : Layout) (x : ℕ) : Decidable (L.active x) := inferInstanceAs
  (Decidable (L.team = 0 ∧ x < L.width))

/-- Only the real prefix on team zero contributes a bit to the nondeterministic path. -/
def stepBits (L : Layout) (x : ℕ) (b : Bool) : List Bool :=
  if L.active x then [b] else []

/-- The exact scratch-memory updates, retaining the true physical live word at active positions. -/
def nextMemory (L : Layout) (x : ℕ) (m : Memory w) (b : Bool) : Memory w :=
  if L.active x then
    Function.update (Function.update m (L.hbase+x) (m (livePinAddress L.teams L.literal L.link x)))
      (L.ibase+x) (Fin.ofNat _ b.toNat)
  else Function.update m (L.ibase+x) 0

private theorem word_sum {s : Bank w} {u v : Reg} {a b : ℕ}
    (hu : readings s u = a) (hv : readings s v = b) (fit : a+b < 2^w) :
    (s u + s v).val = a+b := by
  change ((s u).val+(s v).val) % 2^w = a+b
  rw [show (s u).val = a from hu, show (s v).val = b from hv, Nat.mod_eq_of_lt fit]

private theorem Ready.agree {L : Layout} {x : ℕ} {s t : Bank w} (h : Ready L x s)
    (he : SamePrefix s t) : Ready L x t := h.congr fun i hi => congrArg Fin.val (he i hi)

private theorem Ready.advance {L : Layout} {x : ℕ} {s t : Bank w} (h : Ready L x s)
    (hx : x < L.count) (he : SamePrefix (Function.update s 6 (s 6+s 1)) t) :
    Ready L (x+1) t := by
  have fit : x+1 < 2^w := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hx) (h.count ▸ (s 7).isLt)
  have h6 := word_sum h.cursor h.one fit
  have hup : Ready L (x+1) (Function.update s 6 (s 6+s 1)) := by
    rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    constructor <;> simp (config := {decide := true}) only [readings, Function.update_apply, ite_false,
      ite_true] at * <;> assumption
  exact hup.agree he

private def condition : Code :=
  .ifEq 0 2 (.ifLt 6 8 chooseRealPin (.copy 15 2)) (.copy 15 2)

private theorem zeroBit (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (L : Layout) (x : ℕ) (h : Ready L x s) :
    ∃ es t, Runs pub macros (.copy 15 2) s m es t m ∧ traceCost es = 1 ∧
      es.flatMap TeamRAM.Event.choices = [] ∧ Ready L x t ∧ t 15 = 0 := by
  refine ⟨_,_,Runs.localStep m rfl rfl, rfl, rfl, h.agree ?_, ?_⟩
  · intro i hi
    have ne : i ≠ 15 := by intro he; subst i; omega
    simp [ne]
  · exact (Function.update_self ..).trans (Fin.ext h.zero)

private theorem chooseRealPin_run (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (b : Bool)
    (h : Ready L x s) (hl : 0<L.literal)
    (ha : livePinAddress L.teams L.literal L.link x < 2^w) (hc : L.hbase+x < 2^w) :
    ∃ es t, Runs pub macros chooseRealPin s m es t
      (Function.update m (L.hbase+x) (m (livePinAddress L.teams L.literal L.link x))) ∧
      traceCost es ≤ 10 ∧ es.flatMap TeamRAM.Event.choices = [b] ∧ Ready L x t ∧
      t 15 = Fin.ofNat _ b.toNat := by
  obtain ⟨es,t,r,ct,hr,h14⟩ := fetchLivePin_run L x pub macros m s h hl ha
  obtain ⟨fs,z,q,cs,hs,hpref,hbit⟩ := realTail_run pub macros t m b
  have read : t 14 = m (livePinAddress L.teams L.literal L.link x) := Fin.ext h14
  rw [word_sum hr.hbase hr.cursor hc, read] at q
  refine ⟨es++fs,z, r.seq q, ?_, ?_, hr.agree hpref, ?_⟩
  · have : fetchLivePin.slots = 6 := rfl
    have hcost : traceCost (es++fs) = traceCost es + traceCost fs := VPVNP.RAMBuckets.cost_append ..
    rw [hcost, cs]
    omega
  · simp [List.flatMap_append, noChoices r (by rfl), hs]
  · rw [hbit]
    cases b
    · exact Fin.ext hr.zero
    · apply Fin.ext
      change (t 1).val = 1 % 2^w
      exact hr.one.trans (Nat.mod_eq_of_lt (hr.one ▸ (t 1).isLt)).symm

private theorem condition_run (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (b : Bool)
    (h : Ready L x s) (hl : 0<L.literal)
    (ha : livePinAddress L.teams L.literal L.link x < 2^w) (hc : L.active x → L.hbase+x < 2^w) :
    ∃ es t, Runs pub macros condition s m es t
      (if L.active x then Function.update m (L.hbase+x) (m (livePinAddress L.teams L.literal L.link x)) else m) ∧
      traceCost es ≤ 12 ∧ es.flatMap TeamRAM.Event.choices = stepBits L x b ∧ Ready L x t ∧
      t 15 = (if L.active x then Fin.ofNat _ b.toNat else 0) := by
  have he : s 0 = s 2 ↔ L.team = 0 := (Fin.ext_iff).trans (by change readings s 0 = readings s 2 ↔ _; rw [h.team,h.zero])
  have hw : s 6 < s 8 ↔ x < L.width := by change readings s 6 < readings s 8 ↔ _; rw [h.cursor,h.width]
  by_cases ht : L.team = 0
  · by_cases hh : x < L.width
    · have hact : L.active x := ⟨ht,hh⟩
      obtain ⟨es,t,r,ct,bs,hr,hb⟩ := chooseRealPin_run L x pub macros m s b h hl ha (hc hact)
      refine ⟨tick w :: tick w :: es,t,.ifEq ?_, ?_, ?_, hr, ?_⟩
      · rw [ite_eq_left (he.mpr ht), ite_eq_left hact]
        exact .ifLt (by rw [ite_eq_left (hw.mpr hh)]; exact r)
      · change 1+(1+traceCost es) ≤ 12; omega
      · simp [tick,stepBits,hact,bs]
      · simpa [hact] using hb
    · have hact : ¬ L.active x := fun a => hh a.2
      obtain ⟨es,t,r,ct,bs,hr,hb⟩ := zeroBit pub macros s m L x h
      refine ⟨tick w :: tick w :: es,t,.ifEq ?_, ?_, ?_, hr, ?_⟩
      · rw [ite_eq_left (he.mpr ht), ite_eq_right hact]
        exact .ifLt (by rw [ite_eq_right (hw.not.mpr hh)]; exact r)
      · change 1+(1+traceCost es) ≤ 12; omega
      · simp [tick,stepBits,hact,bs]
      · simpa [hact] using hb
  · have hact : ¬ L.active x := fun a => ht a.1
    obtain ⟨es,t,r,ct,bs,hr,hb⟩ := zeroBit pub macros s m L x h
    refine ⟨tick w :: es,t,.ifEq ?_, ?_, ?_, hr, ?_⟩
    · rw [ite_eq_right (he.not.mpr ht), ite_eq_right hact]
      exact r
    · change 1+traceCost es ≤ 12; omega
    · simp [tick,stepBits,hact,bs]
    · simpa [hact] using hb

/-- One actual evaluation-loop iteration costs at most sixteen ticks, records its guess
only on the real prefix, preserves the frame registers and makes precisely the prescribed
physical memory updates. -/
theorem preparePinStep_run (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (b : Bool) (h : Ready L x s)
    (hx : x < L.count) (hl : 0<L.literal)
    (ha : livePinAddress L.teams L.literal L.link x < 2^w) (hi : L.ibase+x < 2^w)
    (hc : L.active x → L.hbase+x < 2^w) :
    ∃ es t, Runs pub macros preparePinStep s m es t (nextMemory L x m b) ∧
      traceCost es ≤ 16 ∧ es.flatMap TeamRAM.Event.choices = stepBits L x b ∧ Ready L (x+1) t := by
  obtain ⟨es,t,r,ct,bs,hr,hv⟩ := condition_run L x pub macros m s b h hl ha hc
  obtain ⟨fs,z,q,cs,hs,pref⟩ := stepTail_run pub macros t _
  rw [word_sum hr.ibase hr.cursor hi, hv] at q
  refine ⟨es++fs,z, ?_, ?_, ?_, hr.advance hx pref⟩
  · have run := r.seq q
    by_cases act : L.active x <;> simpa only [preparePinStep, condition, stepTail, Code.block,
      nextMemory, act, ite_true, ite_false] using run
  · have hcost : traceCost (es++fs) = traceCost es + traceCost fs := VPVNP.RAMBuckets.cost_append ..
    rw [hcost, cs]; omega
  · simp only [List.flatMap_append, bs, hs, List.append_nil]

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionPinsReplay

/-!
# Exact multiplicity of a fixed-length pin guess

The original native fetch semantics determines the full chronological trace from a stream
of guesses. Padding a returned stream is used only in this proof, to show that prescribed
fixed-length executions exhaust every possible successful return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w k : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
  {s : Bank w} {m : Memory w}

/-- One possible return of the preparation code, recording the whole trace and both
the actual final register bank and the actual final memory. -/
def Return (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  {z : List (TeamRAM.Event w) × Bank w × Memory w // Runs pub macros preparePins s m z.1 z.2.1 z.2.2}

/-- Two returns of pin preparation on compatible complete guess streams coincide, including
all accesses, words and the final bank. -/
theorem return_eq_of_stream {a b : Return pub macros s m} {u v : List Bool}
    (h : a.val.1.flatMap TeamRAM.Event.choices ++ u = b.val.1.flatMap TeamRAM.Event.choices ++ v) :
    a = b := by
  obtain ⟨he,hr,hm⟩ := DiagonalResidueRAM.unique_returns (c := preparePins)
    (by decide) a.property b.property h
  exact Subtype.ext (Prod.ext he (Prod.ext hr hm))

/-- Every return of the actual native pin preparation is represented by the fixed
number of guessed bits, provided one returning execution has been constructed for
each of these bit assignments. Its effects and trace are uniquely determined. -/
noncomputable def returnEquiv (run : (Fin k → Bool) → Return pub macros s m)
    (bits : ∀ b, (run b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b) :
    (Fin k → Bool) ≃ Return pub macros s m := Equiv.ofBijective run (by
  constructor
  · intro a b he
    exact List.ofFn_injective ((bits a).symm.trans (he ▸ bits b))
  · intro z
    let stream := z.val.1.flatMap TeamRAM.Event.choices ++ List.replicate k false
    have hk : k ≤ stream.length := by simp [stream]
    let b (i : Fin k) := stream[i.val]'(i.isLt.trans_le hk)
    have cut : List.ofFn b = stream.take k := by
      apply List.ext_getElem (by simp [hk])
      intro i _ _
      simp [b]
    have shared : (run b).val.1.flatMap TeamRAM.Event.choices ++ stream.drop k =
        z.val.1.flatMap TeamRAM.Event.choices ++ List.replicate k false := by
      rw [bits, cut, List.take_append_drop]
    exact ⟨b, return_eq_of_stream shared⟩)

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionDispatch

/-! # Sparse role selection on a physical team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The small decision tree at the entry to a range. An unrelated team skips its payload. -/
inductive Decision where
  | skip | invalid
  | active (mode : Role)
  | test (x y : Reg) (yes no : Decision)

/-- Compile the decisions to physical comparison instructions. -/
def Decision.code : Decision → Code
  | .skip => .nop
  | .invalid => .reject
  | .active m => scan m.bitCode
  | .test x y a b => .ifEq x y a.code b.code

/-- Interpret the same decisions on the current team, tag, and endpoint words.
The outer option rejects malformed tags; the inner option omits nonincident ranges. -/
def Decision.role (s : Bank w) : Decision → Option (Option Role)
  | .skip => some none
  | .invalid => none
  | .active m => some (some m)
  | .test x y a b => if s x = s y then a.role s else b.role s

/-- Maximum number of comparisons before reaching the selected role. -/
def Decision.depth : Decision → ℕ
  | .test _ _ a b => 1+max a.depth b.depth
  | _ => 0

/-- The actual team-side tests for shared and data intervals. -/
def decision : Decision :=
  .test 8 2
    (.test 0 9 (.test 9 10 (.active .sharedHere) (.active .receiveA))
      (.test 0 10 (.active .receiveB) .skip))
    (.test 8 1
      (.test 0 9 (.test 9 10 (.active .dataHere) (.active .sendData))
        (.test 0 10 (.active .receiveB) .skip))
      .invalid)

/-- The emitted decision tree is the one used by the native evaluator. -/
theorem decision_code : decision.code = dispatch := rfl

/-- Memory after skipping or processing this range. -/
def finishedMemory (role : Option Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    (bits : ℕ → Bool) : Memory w :=
  role.elim m fun mode => rangeMemory mode pub s m bits (s 11).val

/-- The bit-dependent cost is charged to the selected endpoint only. -/
def payloadCost (role : Option Role) (len : ℕ) : ℕ :=
  role.elim 0 fun mode => len*(mode.bitCode.slots+2)

/-- A range selected at the current team has safe arithmetic and passes all sender checks
in the sequence of true memories. An unselected range needs no payload checks. -/
def Ready (role : Option Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) (bits : ℕ → Bool) : Prop :=
  ∀ mode, role = some mode → ∀ j < (s 11).val, ∀ t, sameRange (Function.update s 16 (Fin.ofNat _ j)) t →
    mode.permits pub t (rangeMemory mode pub s m bits j)

/-- Dispatch executes the chosen scan and preserves every lower register except its offset.
The total bound charges the number of comparisons even for skipped ranges. -/
theorem Decision.run {D : Decision} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bits : ℕ → Bool) {role : Option Role}
    (hrole : D.role s = some role) (h1 : s 1 = 1) (h0 : s 16 = 0)
    (ok : Ready role pub s m bits) :
    ∃ es t, Runs pub macros D.code s m es t (finishedMemory role pub s m bits) ∧
      (∀ i : Reg, i.val < 16 → t i = s i) ∧ traceCost es ≤ D.depth + payloadCost role (s 11).val + 1 := by
  induction D with
  | invalid => cases hrole
  | skip =>
    cases hrole
    exact ⟨_,_,Runs.localStep _ rfl rfl,fun _ _ => rfl,le_rfl⟩
  | active mode =>
    cases hrole
    obtain ⟨es,t,r,hl,hc⟩ := scan_runs mode pub macros s m bits h1 h0 (ok mode rfl)
    refine ⟨es,t,r,fun i hi => ?_,by simpa [Decision.depth,payloadCost] using hc⟩
    exact (hl i hi.le).trans (Function.update_of_ne (fun he => by subst i; omega) ..)
  | test x y a b iha ihb =>
    by_cases eq : s x = s y
    · have hr : a.role s = some role := by simpa [Decision.role,eq] using hrole
      obtain ⟨es,t,r,hl,hc⟩ := iha hr
      refine ⟨_,t,.ifEq (by rw [ite_eq_left eq]; exact r),hl,?_⟩
      change 1 + traceCost es ≤ 1 + max a.depth b.depth + _ + 1
      omega
    · have hr : b.role s = some role := by simpa [Decision.role,eq] using hrole
      obtain ⟨es,t,r,hl,hc⟩ := ihb hr
      refine ⟨_,t,.ifEq (by rw [ite_eq_right eq]; exact r),hl,?_⟩
      change 1 + traceCost es ≤ 1 + max a.depth b.depth + _ + 1
      omega

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyBitsPack

/-! # Exact native trace and output words of the broadcast decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK)
open VPVNP.TapeWord (value value_lt)

variable {w : ℕ}

/-- Outside the destination interval the final memory agrees with its input. -/
theorem outputMemory_outside (m : Memory w) (d a : ℕ) (xs : List (List Bool))
    (h : a < d ∨ d+xs.length ≤ a) : outputMemory m d xs a = m a := by
  induction xs generalizing d m with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at h
    rw [outputMemory, ih _ _ (by omega),Function.update_of_ne (by omega)]

/-- The output word at each coordinate is the decoded little-endian value of exactly
its own `width` bits, including when the width is zero. -/
theorem outputMemory_word (m : Memory w) (d : ℕ) (xs : List (List Bool)) (i : ℕ) (hi : i < xs.length) :
    outputMemory m d xs (d+i) = word w (value xs[i]) := by
  induction xs generalizing m d i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => simp [outputMemory,outputMemory_outside _ _ _ _ (.inl (Nat.lt_succ_self _))]
    | succ i =>
      have hi' : i < bs.length := by simpa using hi
      simpa [outputMemory,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        ih (Function.update m d (word w (value b))) (d+1) i hi'

/-- The raw value fits without truncation under the checked machine-width condition. -/
theorem outputMemory_word_val (m : Memory w) (d : ℕ) (xs : List (List Bool)) (i : ℕ)
    (hi : i < xs.length) (hfit : xs[i].length ≤ w) :
    (outputMemory m d xs (d+i)).val = value xs[i] := by
  rw [outputMemory_word m d xs i hi]
  exact word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide) hfit))

/-- The exact number of ticks through the width guard, setup, and both packing loops. -/
def ticks (count width : ℕ) := widthTicks width + 1 + (count*(8*width+8)+1)

/-- The decoder has linear cost in the number of input bits and output words. -/
theorem ticks_le (count width : ℕ) : ticks count width ≤ 8*count*(width+1)+8 := by
  unfold ticks widthTicks
  split <;> nlinarith

/-- On a disjoint bounded layout and a canonical bit stream the physical instruction
table decodes every broadcast word. Registers outside the documented ABI scratch
are preserved and the event record has no private guesses or sign changes. -/
theorem pack_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (xs : List (List Bool)) {p d width : ℕ} (hp : (s 50).val = p) (hd : (s 53).val = d)
    (hc : (s 51).val = xs.length) (hw : (s 52).val = width) (hone : (s 63).val = 1)
    (hwidth : width ≤ w) (hwords : ∀ b ∈ xs, b.length = width)
    (hfit : p+xs.length*width < 2^w) (hdfit : d+xs.length < 2^w)
    (hsep : p+xs.length*width ≤ d ∨ d+xs.length ≤ p) (hb : WordsAt m p xs) :
    ∃ es t, Runs pub mac pack s m es t (outputMemory m d xs) ∧
      TraceOK es [] (ticks xs.length width) ∧ Preserves scratch s t ∧
      (t 50).val = p+xs.length*width ∧ (t 53).val = d+xs.length := by
  obtain ⟨es,t,guard,ht,hp₁⟩ := widthGuard_runs pub mac s m hone (hw ▸ hwidth)
  let u := Function.update t (54 : Reg) (0 : Word w)
  have init : Runs pub mac (.constant 54 0) t m [tick w] u m := Runs.localStep _ rfl rfl
  have hu (j : Reg) (h : j ∉ [54,60,61]) : u j = s j := by
    simp at h
    simp [u,h,hp₁ j (by simp [h])]
  obtain ⟨fs,z,run,hfs,hp₂,hz,hz'⟩ := wordsLoop_runs pub mac u m xs
    ((congrArg Fin.val (hu 50 (by decide))).trans hp) ((congrArg Fin.val (hu 53 (by decide))).trans hd)
    (i := 0) (by simp [u]) ((congrArg Fin.val (hu 51 (by decide))).trans hc)
    ((congrArg Fin.val (hu 52 (by decide))).trans hw) ((congrArg Fin.val (hu 63 (by decide))).trans hone)
    (Nat.zero_add _) hwords hfit hdfit hsep hb
  refine ⟨_,z,.seq guard (.seq init run),?_,?_,hz,hz'⟩
  · have h₁ : TraceOK [tick w] [] 1 := by simp [TraceOK,tick]
    simpa [ticks,hw,Nat.add_assoc] using ht.append (h₁.append hfs)
  · intro j hj
    apply (hp₂ j hj).trans
    apply hu
    simp [scratch] at hj
    simp [hj]

/-- Native acceptance at any choice tape is unique for a returning pack execution. -/
theorem pack_execute_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt}
    (h : Runs pub mac pack s m es t mt) (bits : List (List Bool)) (fs : List (TeamRAM.Event w)) :
    TeamRAM.execute (pack.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
      fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  rw [Code.execute_iff_runs (c := pack) (by decide)]
  constructor
  · rintro ⟨⟨z,mz,run⟩,rfl⟩
    obtain ⟨rfl,_,_⟩ := h.unique_of_deterministic (by decide) run
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨t,mt,h⟩,rfl⟩

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAMCount

/-! # Exact native path multiplicity of the advised residue-entry circuit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
variable (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
variable (s : Bank w) (m : Memory w)
variable (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
variable (hx : queryLoaded m base x) (ha : hasAdvice m base advice c)

include hf hs hx ha in
private theorem eval_cover {es t mt} (r : Runs pub macros evaluate s m es t mt) :
    ∃ y : Fin v → Bool, TraceOK es (List.ofFn y) (6*v+14*k+11) ∧
      t 42 = wordBit w (c.eval (Sum.elim x y)) ∧ t 38 = 1 := by
  let read := es.flatMap TeamRAM.Event.choices
  let stream := read ++ List.replicate v false
  have hlen : v ≤ stream.length := by simp [stream]
  let y (i : Fin v) := stream[i.val]'(i.isLt.trans_le hlen)
  have cut : List.ofFn y = stream.take v := by
    apply List.ext_getElem (by simp [hlen])
    intro i _ _
    simp [y]
  obtain ⟨z,mz,⟨fs,rr,tr⟩,hbit,hone⟩ :=
    evaluate_checked pub macros base advice c x y s m hf hs hx ha
  have ht : es.flatMap TeamRAM.Event.choices ++ List.replicate v false =
      fs.flatMap TeamRAM.Event.choices ++ stream.drop v := by
    rw [tr.2.1,cut,List.take_append_drop]
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns (c := evaluate) (by decide) r rr ht
  exact ⟨y,tr,hbit,hone⟩

include hf hs hx ha in
/-- Every native accepting trace comes from one accepting verifier witness;
its signed weight is positive and its exact tick count is independent of the
witness. The result covers every native tape, including malformed blocks. -/
theorem reader_complete {tape es} (ok : TeamRAM.execute (machine.fetch pub macros)
    ⟨0,s⟩ m tape = some es) :
    ∃ y : Fin v → Bool, c.eval (Sum.elim x y) = true ∧ TraceOK es (List.ofFn y) (ticks k v) := by
  obtain ⟨⟨z,mz,run⟩,_⟩ := (Code.execute_iff_runs (c := reader) (by decide)).mp ok
  change Runs pub macros (.seq evaluate (.ifEq 42 38 .nop .reject)) s m es z mz at run
  cases run with
  | atom h => contradiction
  | @seq _ _ _ _ ds t mt fs _ _ ev guard =>
    obtain ⟨y,tr,hbit,hone⟩ := eval_cover pub macros base advice c x s m hf hs hx ha ev
    have equal : t 42 = t 38 := by
      by_contra hn
      cases guard with
      | atom h => contradiction
      | ifEq branch =>
        rw [ite_eq_right hn] at branch
        cases branch with
        | atom h => contradiction
    have bit : c.eval (Sum.elim x y) = true := by
      cases he : c.eval (Sum.elim x y) with
      | true => rfl
      | false =>
        have bound := hf.1.trans_lt ((Nat.le_add_right advice _).trans_lt hf.2)
        change base + 2 + u + v + k < 2^w at bound
        have hh : 1 < 2^w := by omega
        rw [hbit,hone,he] at equal
        have h₀ : (wordBit w false).val = 0 := wordBit_val hh false
        have h₁ : (1 : Word w).val = 1 := word_val w 1 hh
        exact False.elim (by rw [equal,h₁] at h₀; contradiction)
    have good : Runs pub macros (.ifEq 42 38 .nop .reject) t mt [tick w,tick w] t mt :=
      .ifEq (by rw [ite_eq_left equal]; exact Runs.localStep mt rfl rfl)
    obtain ⟨rfl,rfl,rfl⟩ := good.unique_of_deterministic (by decide) guard
    have endTrace : TraceOK [tick w,tick w] [] 2 := by simp [TraceOK,tick]
    exact ⟨y,bit,by simpa [ticks,Nat.add_assoc] using tr.append endTrace⟩

/-- The actual accepting event lists, including every shared load, store
and private binary guess. -/
def Paths (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  {es : List (TeamRAM.Event w) //
    TeamRAM.execute (machine.fetch pub macros) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es}

/-- The accepted native event traces are in bijection with the accepting
Boolean witnesses, even when different branch choices coincide later. -/
noncomputable def witnessEquiv : {y : Fin v → Bool // c.eval (Sum.elim x y) = true} ≃ Paths pub macros s m := by
  classical
  let path (y : {y : Fin v → Bool // c.eval (Sum.elim x y) = true}) :=
    reader_accepts pub macros base advice c x y.val s m hf hs hx ha y.property
  let f (y : {y : Fin v → Bool // c.eval (Sum.elim x y) = true}) : Paths pub macros s m :=
    ⟨(path y).choose,(path y).choose_spec.1⟩
  have ht (y) : TraceOK (f y).val (List.ofFn y.val) (ticks k v) := (path y).choose_spec.2
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    have hb := (ht a).2.1.symm.trans ((congrArg (fun z : Paths pub macros s m =>
      z.val.flatMap TeamRAM.Event.choices) h).trans (ht b).2.1)
    exact Subtype.ext (List.ofFn_injective hb)
  · intro p
    obtain ⟨y,hy,tr⟩ := reader_complete pub macros base advice c x s m hf hs hx ha p.property
    let a : {y : Fin v → Bool // c.eval (Sum.elim x y) = true} := ⟨y,hy⟩
    refine ⟨a,Subtype.ext ?_⟩
    obtain ⟨⟨z,mz,h₁⟩,_⟩ := (Code.execute_iff_runs (c := reader) (by decide)).mp (f a).property
    obtain ⟨⟨z',mz',h₂⟩,_⟩ := (Code.execute_iff_runs (c := reader) (by decide)).mp p.property
    exact (unique_returns (c := reader) (by decide) h₁ h₂ (tail := []) (tail' := [])
      (by rw [(ht a).2.1,tr.2.1])).1

include hf hs hx ha in
/-- The number of native positive-weight accepting paths is the integer sum
of the bit verifier over its Boolean witnesses. -/
theorem native_count :
    (Nat.card (Paths pub macros s m) : ℤ) =
      ∑ y : Fin v → Bool, if c.eval (Sum.elim x y) then (1 : ℤ) else 0 := by
  classical
  let e := witnessEquiv pub macros base advice c x s m hf hs hx ha
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Finset.sum_boole,
    ← Fintype.card_subtype]

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end
