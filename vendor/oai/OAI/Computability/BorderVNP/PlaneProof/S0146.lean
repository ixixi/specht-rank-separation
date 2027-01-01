module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0136
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Order.Floor.Div
public import OAI.Computability.BorderVNP.PlaneProof.S0117
public import Mathlib.Logic.Equiv.Fin.Basic
public import OAI.Computability.BorderVNP.PlaneProof.S0137

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamTapeInputRouteProcessor

/-! # One closed sorter from the physical owner streams and emitted record array -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute.Verify

open VPVNP BurstRAM RAMTape RAMLayout RAMSerialization TeamTapeSorting

attribute [local instance] TeamTapeSorting.portDecidableEq

/-- Stage all of the owner's virtual banks, then use the actual saved flag to run the
correct number of complete physical sorters. -/
def processor : FiniteRoutine Port := (loader.onPorts Sum.inr).followedBy terminal

/-- The processor's two canonicality guard workspaces start empty, alongside the real
parser and closed record-buffer stacks. -/
def initial (s : Stacks TeamTapeInputRoute.Port) : Stacks Port := Sum.elim (fun _ => []) s

variable {d e w : ℕ}

private theorem bank_eq (hw : 2 ≤ w) (lane : Bool) (a : Fields d e w) (v : Word d)
    (rows : Word d → List (WordRecord w)) (out : Stacks TeamTapeInputRoute.Port)
    (h : out ∘ TeamTapeInputRoute.Port.post lane = SitePost.prestate v (incoming a v) (outgoing a v)
      (SortReplay.emittedBlock hw e (rows v),[]) (comparisonBits a v)) :
    initial out ∘ lanePort lane = siteInput hw a v (rowInput e rows) := by
  rw [siteInput,rawBlock_eq_emitted]
  funext p; cases p with
  | inl => rfl
  | inr => exact congrFun h _

/-- Starting from the raw metadata, incident link bits, and closed physical record array,
the owner checker counts exactly the joint local memory/format decision on its assigned
virtual blocks. It halts on all paths, including inconsistent or malformed link messages. -/
theorem processor_spec (n : ℕ) (hw₂ : 2 ≤ w) (cap : 2^d*2^e < 2^w)
    (a : Fields d e w) (v : Word d) (other : Option (Word d))
    (rows : Word d → List (WordRecord w)) (empty : ∀ u, other = some u → rows u = [])
    (s : Stacks TeamTapeInputRoute.Port) (tail rest : List Bool) (hd : d ≤ n) (hw : w ≤ n)
    (hH : 2^e ≤ n) (hL : comparisonSize d e w ≤ n)
    (hi : s metadata = metadataBits n e w v other ++ tail) (hs : s source = ownerBits a v other ++ rest)
    (ww : (s widthSource).length = w) (bc : (s bucket).length = 2^e) (hc : s .suffixSize = [])
    (hb : s (.entry (.inl .bits)) = []) (hh : s (.entry (.inl .high)) = [])
    (htmp : s (.entry (.inl .scratch)) = []) (hm : s (.work .count) = [])
    (ht : s (.work .tmp) = []) (hz : ∀ b i, s (.post b i) = [])
    (hblock : s closedBlock = List.ofFn ((blockFormat (2^e) hw₂).encode (RecordBuffer.slots (2^e) (rows v))))
    (fuel : ℕ) (hbudget : 600*(n+1)^2 + 2*siteBudget d e w+1 ≤ fuel) :
    (∀ c, processor.body.count c fuel (initial s) =
      @ite ℕ (ownerValid hw₂ cap a (rowInput e rows) v other) (Classical.propDecidable _) 1 0) ∧
      ∀ c, processor.body.AllStops c fuel (initial s) := by
  obtain ⟨t,bound,out,run,_,_,hflag,hfirst,hsecond,_,_⟩ :=
    loader_spec n hw₂ a v other s tail rest (rows v) hd hw hH hL hi hs ww bc hc hb hh htmp hm ht hz hblock
  have frame : (loader.onPorts Sum.inr).Runs t (initial s) (initial out) := by
    apply loader.runs_onPorts_framed Sum.inr_injective run (fun _ => rfl) (fun _ => rfl)
    rintro (k|k) h
    · rfl
    · exact (h k rfl).elim
  have hreal := bank_eq hw₂ false a v rows out hfirst
  have hvirtual (u : Word d) (hu : other = some u) := bank_eq hw₂ true a u rows out
    (by simpa only [empty u hu] using hsecond u hu)
  have hx := terminal_spec hw₂ cap a (rowInput e rows) v other (initial out) _ hflag hreal hvirtual
    (fuel-t) (by omega)
  have he : fuel = (fuel-t)+t := by omega
  constructor
  · intro c
    change ((loader.onPorts Sum.inr).body.followedBy terminal.body).count c fuel (initial s) = _
    rw [Routine.count_followedBy, he, frame.count_eq]
    exact hx.1 _
  · intro c
    change ((loader.onPorts Sum.inr).body.followedBy terminal.body).AllStops c fuel (initial s)
    rw [Routine.allStops_followedBy, he, frame.allStops_iff]
    exact hx.2 _

end TeamTapeInputRoute.Verify

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionExteriorInput

/-! # Physical exterior reads from the initialized processor tapes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP BurstRAM

/-- Processor containing a flat bit position of an exterior link. -/
def Layout.exteriorProcessor (L : Layout) (pos : ℕ) (hpos : pos < L.processors * L.link) :
    Fin L.processors :=
  ⟨pos / L.link, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (by
    intro h
    simp [h] at hpos))).2 hpos⟩

namespace ProcessorFields

variable {L : Layout} (r : ProcessorFields L)

/-- The processor's exterior string for the designated partner. Its slot in the
input tape skips the calling team. -/
def exteriorBlock (i : Fin L.processors) (partner : ℕ) : List Bool :=
  (r.exterior i)[if partner < L.team then partner else partner - 1]?.getD []

/-- The physical link address selects the intended processor, exterior string
and bit inside that string in the flattened initialization stream. -/
theorem header_exterior (partner pos : ℕ) (ht : L.team < L.teams) (hp : partner < L.teams)
    (hd : partner ≠ L.team) (hpos : pos < L.processors * L.link) :
    r.header[physicalBitAddress L.team L.teams L.literal L.link partner pos]? =
      (r.exteriorBlock (L.exteriorProcessor pos hpos) partner)[pos % L.link]? := by
  let i := L.exteriorProcessor pos hpos
  let k := if partner < L.team then partner else partner - 1
  have hk : k < L.teams - 1 := by dsimp [k]; split <;> omega
  have hk' : k < (r.exterior i).length := r.exterior_count i ▸ hk
  have hj : pos % L.link < L.link := Nat.mod_lt _ (by
    by_contra! h
    simp [show L.link = 0 by omega] at hpos)
  let off := k * L.link + pos % L.link
  have hoff : off < (L.teams - 1) * L.link := by
    have h := Nat.mul_le_mul_right L.link (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at h
    dsimp [off]
    omega
  have hrow : L.literal + off < L.stride := by unfold Layout.stride Layout.offset; omega
  have addr : physicalBitAddress L.team L.teams L.literal L.link partner pos =
      i.val * L.stride + (L.literal + off) := by
    simp only [physicalBitAddress, i, Layout.exteriorProcessor, Layout.stride, Layout.offset, off, k]
    ring
  rw [addr, header, getElem?_rows r.row r.row_length i _ hrow, row, TeamTapeInput.inputData]
  have hpre : L.literal + off < (r.literal i ++ (r.exterior i).flatten).length := by
    rw [List.length_append, r.literal_length, r.exterior_length]
    omega
  rw [List.getElem?_append_left hpre,
    List.getElem?_append_right (by rw [r.literal_length]; omega), r.literal_length,
    Nat.add_sub_cancel_left]
  change (r.exterior i).flatten[k * L.link + pos % L.link]? =
    ((r.exterior i)[k]?.getD [])[pos % L.link]?
  rw [RAMSort.getElem?_flatten_rect (r.link_length i) hk' hj, List.getElem?_eq_getElem hk']
  rfl

/-- Every valid exterior address falls inside the complete processor header. -/
theorem exterior_address_lt_header (partner pos : ℕ) (ht : L.team < L.teams)
    (hp : partner < L.teams) (hd : partner ≠ L.team) (hpos : pos < L.processors * L.link) :
    physicalBitAddress L.team L.teams L.literal L.link partner pos < r.header.length := by
  have hl : 0 < L.link := Nat.pos_of_ne_zero (by intro h; simp [h] at hpos)
  obtain ⟨hq, _, hu⟩ := physicalBitAddress_bounds (literal := L.literal) ht hp hd hl hpos
  have hs : 2 * L.literal + (L.teams - 1) * L.link = L.stride := by
    unfold Layout.stride Layout.offset
    omega
  have hh := Nat.mul_le_mul_right L.stride (Nat.succ_le_of_lt hq)
  rw [Nat.succ_mul] at hh
  rw [hs] at hu
  rw [r.header_length]
  have : L.literal + (L.teams - 1) * L.link ≤ L.stride := by
    unfold Layout.stride Layout.offset
    omega
  omega

/-- Any memory preserving the initialized processor input reads this exterior word,
including after boot or scratch stores above the header. -/
theorem ContainsInput.exterior {w : ℕ} {r : ProcessorFields L} {m : Memory w}
    (h : r.ContainsInput m) (partner pos : ℕ) (ht : L.team < L.teams)
    (hp : partner < L.teams) (hd : partner ≠ L.team) (hpos : pos < L.processors * L.link) :
    m (physicalBitAddress L.team L.teams L.literal L.link partner pos) =
      TeamTapeInputEmit.headerWord w (r.exteriorBlock (L.exteriorProcessor pos hpos) partner)
        (pos % L.link) := by
  rw [h _ (r.exterior_address_lt_header partner pos ht hp hd hpos)]
  simp only [TeamTapeInputEmit.headerWord, r.header_exterior partner pos ht hp hd hpos]

/-- The checker’s actual time-zero memory reads the addressed exterior bit
as the word encoding of the partner string at the link remainder. -/
theorem initialized_exterior (w partner pos : ℕ) (ht : L.team < L.teams)
    (hp : partner < L.teams) (hd : partner ≠ L.team) (hpos : pos < L.processors * L.link) :
    RAMMemory.initialMemory r.header.length (TeamTapeInputEmit.headerWord w r.header)
        (physicalBitAddress L.team L.teams L.literal L.link partner pos) =
      TeamTapeInputEmit.headerWord w (r.exteriorBlock (L.exteriorProcessor pos hpos) partner)
        (pos % L.link) :=
  (r.containsInput_initial w).exterior partner pos ht hp hd hpos

end ProcessorFields

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAAdviceInput

/-! # The advice array contains bits of the actual initialized processor literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ} {f : BroadcastFrame} {a : AdviceLayout} {L : Pins.Layout}
  {pub : Arg → Word w} {m : Memory w}

private theorem same_geometry (broadcast : f.At (readings pub) (readings m))
    (pins : Pins.Frame L (readings pub) (readings m)) :
    f.processors = L.processors ∧ f.literal = L.literal ∧ f.stride = L.stride := by
  obtain ⟨_,teams,proc,lit,link,_,_⟩ := broadcast
  refine ⟨proc.symm.trans pins.processors,lit.symm.trans pins.literal,?_⟩
  rw [BroadcastFrame.stride,Pins.Layout.stride,Pins.Layout.offset,teams.symm.trans pins.teams,
    lit.symm.trans pins.literal,link.symm.trans pins.link]
  omega

/-- A physical advice word is the actual specified bit of the specified
processor's original literal field, including program-prefix bits. -/
theorem AdviceLayout.src_literal {r : Pins.ProcessorFields L}
    (broadcast : f.At (readings pub) (readings m)) (pins : Pins.Frame L (readings pub) (readings m))
    (input : r.ContainsInput m) (i : Fin L.processors)
    (j : Fin L.literal) (off : j.val = a.offset) :
    m (a.src f i) = TeamTapeInputEmit.headerWord w (r.literal i) j := by
  have h := (same_geometry broadcast pins).2.2
  simpa only [src,h,← off] using input.literal i j

private theorem headerWord_lt_two (bits : List Bool) (i : ℕ) :
    (TeamTapeInputEmit.headerWord w bits i).val < 2 := by
  have hb : (bits[i]?.getD false).toNat ≤ 1 := by cases (bits[i]?.getD false) <;> decide
  change (bits[i]?.getD false).toNat % 2^w < 2
  exact (Nat.mod_le ..).trans_lt (by omega)

/-- Every source word of the fitted copy is Boolean by the initialized tape
layout; no separate advice-bit premise is needed. -/
theorem AdviceLayout.source_bits {r : Pins.ProcessorFields L}
    (broadcast : f.At (readings pub) (readings m)) (pins : Pins.Frame L (readings pub) (readings m))
    (input : r.ContainsInput m) (room : a.Fits f w (pub 0).val) :
    ∀ i < a.count, readings m (a.src f i) < 2 := by
  intro i hi
  obtain ⟨procs,lit,_⟩ := same_geometry broadcast pins
  let k : Fin L.processors := ⟨i,procs ▸ hi.trans_le room.count⟩
  let j : Fin L.literal := ⟨a.offset,lit ▸ room.literal⟩
  change (m (a.src f k)).val < 2
  rw [AdviceLayout.src_literal broadcast pins input k j rfl]
  exact headerWord_lt_two (r.literal k) j

/-- The accepted startup execution copies bits from the actual parser fields
to consecutive destination addresses and preserves every other physical word. -/
theorem readLiteralAdvice_processorFields (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (r : Pins.ProcessorFields L) (broadcast : f.At (readings pub) (readings m))
    (pins : Pins.Frame L (readings pub) (readings m)) (input : r.ContainsInput m)
    (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val) :
    TestRun pub macros readLiteralAdvice s m (literalAdviceSetup.slots+a.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = a.copied f (readings m) a.count ∧
        (∀ j : Reg, j.val < 30 → z.reg j = (s j).val) ∧
        ∀ i : Fin L.processors, i.val < a.count → ∀ j : Fin L.literal, j.val = a.offset →
          z.mem (a.dst+i) = (TeamTapeInputEmit.headerWord w (r.literal i) j).val) := by
  apply (readLiteralAdvice_test f a pub macros s m broadcast fields fit room
    (AdviceLayout.source_bits broadcast pins input room)).mono le_rfl Iff.rfl
  rintro z ⟨hm,hr⟩
  refine ⟨hm,hr,?_⟩
  intro i hi j off
  rw [hm,a.copied_at f (readings m) hi]
  exact congrArg Fin.val (AdviceLayout.src_literal broadcast pins input i j off)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionPinsLoop

/-! # Native pin preparation through the full physical array

The counted loop preserves the physical live bits whenever the scratch arrays are
disjoint from the inputs. Its only choices are the index bits in increasing order
on team zero, including when the index has width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Memory after the first `k` concrete write steps. -/
def preparedMemory (L : Layout) (guess : ℕ → Bool) (m : Memory w) : ℕ → Memory w
  | 0 => m
  | k+1 => nextMemory L k (preparedMemory L guess m k) (guess k)

/-- Chronological choice list from the first `k` pin-preparation steps. -/
def preparedBits (L : Layout) (guess : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | k+1 => preparedBits L guess k ++ stepBits L k (guess k)

/-- Choices are exactly the genuine prefix on team zero. -/
theorem preparedBits_eq (L : Layout) (guess : ℕ → Bool) (k : ℕ) :
    preparedBits L guess k =
      List.ofFn (fun j : Fin (if L.team = 0 then min k L.width else 0) => guess j.val) := by
  induction k with
  | zero => simp [preparedBits]
  | succ k ih =>
    rw [preparedBits, ih]
    by_cases h : L.team = 0
    · by_cases hk : k < L.width
      · simp only [h, stepBits, Layout.active, hk, true_and, ite_true, Nat.min_eq_left hk.le,
          Nat.min_eq_left (Nat.succ_le_of_lt hk), Fin.val_cast, List.ofFn_succ',
          List.concat_eq_append, Fin.val_castSucc, Fin.val_last]
      · simp [h, stepBits, Layout.active, hk, Nat.min_eq_right (Nat.le_of_not_gt hk),
          Nat.min_eq_right (Nat.le_succ_of_le (Nat.le_of_not_gt hk))]
    · simp [h, stepBits, Layout.active]

/-- Bounds on each of the arithmetic addresses calculated by a pin-preparation step. -/
structure LoopFits (w : ℕ) (L : Layout) : Prop where
  /-- The processor bit width used as divisor is positive. -/
  literal : 0 < L.literal
  /-- Physical addresses of live inputs fit in a word. -/
  live : ∀ x < L.count, livePinAddress L.teams L.literal L.link x < 2^w
  /-- Every substituted position has an address in range. -/
  substitute : ∀ x < L.count, L.ibase+x < 2^w
  /-- Every active live-copy address fits in a word. -/
  copy : ∀ x < L.count, L.active x → L.hbase+x < 2^w

private theorem prepare_loop (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (guess : ℕ → Bool) (m : Memory w) (fits : LoopFits w L) (k x : ℕ)
    (he : x+k = L.count) (s : Bank w) (h : Ready L x s) :
    ∃ es t, Runs pub macros (.whileLt 6 7 preparePinStep) s (preparedMemory L guess m x) es t
        (preparedMemory L guess m L.count) ∧ traceCost es ≤ 17*k+1 ∧
      preparedBits L guess x ++ es.flatMap TeamRAM.Event.choices = preparedBits L guess L.count ∧
      Ready L L.count t := by
  induction k generalizing x s with
  | zero =>
    have hx : x = L.count := by omega
    subst x
    have hg : ¬ s 6 < s 7 := by
      change ¬ readings s 6 < readings s 7
      rw [h.cursor, h.count]
      omega
    refine ⟨_, s, Runs.whileDone hg, ?_, ?_, h⟩
    · exact le_rfl
    · simp [tick]
  | succ k ih =>
    have hx : x < L.count := by omega
    have hg : s 6 < s 7 := by
      change readings s 6 < readings s 7
      rwa [h.cursor, h.count]
    obtain ⟨es, u, r, cost, bits, hu⟩ := preparePinStep_run L x pub macros
      (preparedMemory L guess m x) s (guess x) h hx fits.literal (fits.live x hx)
      (fits.substitute x hx) (fits.copy x hx)
    obtain ⟨fs, t, r', cost', bits', ht⟩ := ih (x+1) (by omega) u hu
    refine ⟨_, t, Runs.whileStep hg r r', ?_, ?_, ht⟩
    · change 1 + traceCost (es ++ fs) ≤ _
      rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
      omega
    · simp only [tick, List.flatMap_cons, List.nil_append, List.flatMap_append, bits]
      simpa only [preparedBits, List.append_assoc] using bits'

/-- Running the actual preparation program produces the full scratch state, records precisely
the active guessed word, and costs at most seventeen ticks per physical slot plus setup. -/
theorem preparePins_run (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (guess : ℕ → Bool) (frame : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) (hwidth : L.width ≤ L.count) (fits : LoopFits w L) :
    ∃ es t, Runs pub macros preparePins s m es t (preparedMemory L guess m L.count) ∧
      traceCost es ≤ pinSetup.slots + 17*L.count + 1 ∧
      es.flatMap TeamRAM.Event.choices =
        List.ofFn (fun j : Fin (if L.team = 0 then L.width else 0) => guess j.val) ∧
      Ready L L.count t := by
  obtain ⟨es,u,r,ct,hr⟩ := pinSetup_run L pub macros m s frame hframe ht hs hc
  obtain ⟨fs,t,r',ct',hb,hr'⟩ := prepare_loop L pub macros guess m fits L.count 0 (by omega) u hr
  refine ⟨_, t, r.seq r', ?_, ?_, hr'⟩
  · rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    omega
  · simp only [List.flatMap_append, noChoices r (by decide), List.nil_append]
    simpa only [preparedBits, List.nil_append, preparedBits_eq, Nat.min_eq_right hwidth, Fin.val_cast] using hb

private theorem nextMemory_other (L : Layout) (m : Memory w) (b : Bool) (x a : ℕ)
    (hi : a ≠ L.ibase+x) (hh : L.active x → a ≠ L.hbase+x) : nextMemory L x m b a = m a := by
  by_cases ha : L.active x <;> simp [nextMemory, ha, hi, hh]

/-- Any address outside the written prefix retains its initial value. -/
theorem preparedMemory_other (L : Layout) (guess : ℕ → Bool) (m : Memory w) (k a : ℕ)
    (hi : ∀ x < k, a ≠ L.ibase+x) (hh : ∀ x < k, L.active x → a ≠ L.hbase+x) :
    preparedMemory L guess m k a = m a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [preparedMemory, nextMemory_other L _ _ k a (hi k (by omega)) (hh k (by omega))]
    exact ih (fun x hx => hi x (by omega)) (fun x hx => hh x (by omega))

/-- Distinct scratch arrays and a read-only physical input range for the native loop. -/
structure Separated (L : Layout) : Prop where
  /-- Every substituted cell is disjoint from every written live copy. -/
  scratch : ∀ x < L.count, ∀ y < L.count, L.active y → L.ibase+x ≠ L.hbase+y
  /-- No substituted cell overwrites a physical live bit that will be read. -/
  inputI : ∀ x < L.count, L.active x → ∀ y < L.count,
    livePinAddress L.teams L.literal L.link x ≠ L.ibase+y
  /-- No live-copy cell overwrites a physical live bit that will be read. -/
  inputH : ∀ x < L.count, L.active x → ∀ y < L.count, L.active y →
    livePinAddress L.teams L.literal L.link x ≠ L.hbase+y

/-- Placing both scratch intervals after the processor inputs, in either disjoint order,
suffices for preservation of every live input. -/
theorem Separated.of_intervals (L : Layout) (hi : L.processors * L.stride ≤ L.ibase)
    (hh : L.processors * L.stride ≤ L.hbase)
    (disjoint : L.ibase + L.count ≤ L.hbase ∨ L.hbase + L.width ≤ L.ibase) : Separated L := by
  constructor
  · intro x hx y _ hy
    have := hy.2
    omega
  · intro x hx _ y _
    have := livePinAddress_lt L hx
    omega
  · intro x hx _ y _ _
    have := livePinAddress_lt L hx
    omega

/-- All physical slots of the substituted array are initialized, including the zero padding. -/
theorem preparedMemory_substitute (L : Layout) (guess : ℕ → Bool) (m : Memory w)
    (sep : Separated L) {k x : ℕ} (hk : k ≤ L.count) (hx : x < k) :
    preparedMemory L guess m k (L.ibase+x) =
      (if L.active x then Fin.ofNat _ (guess x).toNat else 0) := by
  classical
  induction k with
  | zero => omega
  | succ k ih =>
    rw [preparedMemory]
    by_cases he : x=k
    · subst x
      by_cases h : L.active k <;> simp [nextMemory, h]
    · rw [nextMemory_other L _ _ k _ (by omega) (sep.scratch x (by omega) k (by omega))]
      exact ih (by omega) (by omega)

/-- Every active live-copy cell contains the original physical word of that position. -/
theorem preparedMemory_liveCopy (L : Layout) (guess : ℕ → Bool) (m : Memory w)
    (sep : Separated L) {k x : ℕ} (hk : k ≤ L.count) (hx : x < k) (ha : L.active x) :
    preparedMemory L guess m k (L.hbase+x) = m (livePinAddress L.teams L.literal L.link x) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [preparedMemory]
    by_cases he : x=k
    · subst x
      simp only [nextMemory, ha, ite_true,
        Function.update_of_ne (Ne.symm (sep.scratch k (by omega) k (by omega) ha)),
        Function.update_self]
      exact preparedMemory_other L guess m k _
        (fun y hy => sep.inputI k (by omega) ha y (by omega))
        (fun y hy => sep.inputH k (by omega) ha y (by omega))
    · rw [nextMemory_other L _ _ k _ (Ne.symm (sep.scratch k (by omega) x (by omega) ha))
        (fun _ => by omega)]
      exact ih (by omega) (by omega)

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionModel

/-! # The transmission interval as a physical memory operation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Normalize the scratch and directory registers, retaining just the fields needed for
an interval. The table interpreter need not actually initialize these scratch words. -/
def Range.bank (r : Range w) (self : Word w) : Bank w := fun i =>
  match i.val with
  | 0 => self
  | 1 => 1
  | 8 => r.kind
  | 9 => r.teamA
  | 10 => r.teamB
  | 11 => r.width
  | 12 => r.source
  | 13 => r.dstA
  | 14 => r.dstB
  | 15 => r.ordinal
  | 16 => 0
  | _ => 0

/-- Selecting the team-side role only requires the public descriptor and the team number. -/
def Range.selected (r : Range w) (self : Word w) : Option (Option Role) :=
  decision.role (r.bank self)

/-- The expected addressed memory transformation on the selected team. -/
def Range.apply (r : Range w) (self : Word w) (pub : Arg → Word w) (m : Memory w) (bits : ℕ → Bool) : Memory w :=
  (r.selected self).elim m (fun role => finishedMemory role pub (r.bank self) m bits)

/-- The number of payload bits handled by this team. -/
def Range.teamCost (r : Range w) (self : Word w) : ℕ :=
  (r.selected self).elim 0 (fun role => payloadCost role r.width.val)

private theorem fields {r : Range w} {self : Word w} {s : Bank w} (hr : rangeBank s = r)
    (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0) :
    ∀ i : Reg, i = 0 ∨ i = 1 ∨ i = 2 ∨ (8 ≤ i.val ∧ i.val ≤ 15) → s i = r.bank self i := by
  intro i hi
  subst r
  rcases hi with rfl | rfl | rfl | h
  · exact hself
  · exact h1
  · exact h0
  · rcases i with ⟨i,hi⟩
    obtain ⟨hlo,hhi⟩ := h
    interval_cases i <;> rfl

/-- Scratch contents cannot change which interval a team selects. -/
theorem Range.role_eq {r : Range w} {s : Bank w} {self : Word w}
    (hr : rangeBank s = r) (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0) :
    decision.role s = r.selected self := by
  have h := fields hr hself h1 h0
  simp only [Range.selected,decision,Decision.role,h 0 (by decide),h 1 (by decide),
    h 2 (by decide),h 8 (by decide),h 9 (by decide),h 10 (by decide)]

/-- The ideal memory after any number of processed bits is independent of scratch values
and the directory cursors. The endpoint address and source are re-read from the real memory
at that bit. -/
theorem Range.memory_eq {r : Range w} {s : Bank w} {self : Word w}
    (hr : rangeBank s = r) (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0)
    (mode : Role) (pub : Arg → Word w) (m : Memory w) (bits : ℕ → Bool) (k : ℕ) :
    rangeMemory mode pub s m bits k = rangeMemory mode pub (r.bank self) m bits k := by
  have h := fields hr hself h1 h0
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rangeMemory, ih]
    cases mode <;>
      simp only [Role.output,write,endpointNat_eq,Function.update_self,Function.update_of_ne (by decide : (1 : Reg) ≠ 16),
        Function.update_of_ne (by decide : (2 : Reg) ≠ 16),Function.update_of_ne (by decide : (9 : Reg) ≠ 16),
        Function.update_of_ne (by decide : (10 : Reg) ≠ 16),Function.update_of_ne (by decide : (12 : Reg) ≠ 16),
        Function.update_of_ne (by decide : (13 : Reg) ≠ 16),Function.update_of_ne (by decide : (14 : Reg) ≠ 16),
        Function.update_of_ne (by decide : (15 : Reg) ≠ 16),
        h 1 (by decide),h 2 (by decide),h 9 (by decide),h 10 (by decide),h 12 (by decide),
        h 13 (by decide),h 14 (by decide),h 15 (by decide)]

/-- The forward dispatch theorem returns the pure addressed memory transformation of its row. -/
theorem Range.finished_eq {r : Range w} {s : Bank w} {self : Word w} {role : Option Role}
    (hr : rangeBank s = r) (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0)
    (sel : r.selected self = some role) (pub : Arg → Word w) (m : Memory w) (bits : ℕ → Bool) :
    finishedMemory role pub s m bits = r.apply self pub m bits := by
  rw [Range.apply,sel]
  cases role with
  | none => rfl
  | some mode =>
    change rangeMemory mode pub s m bits (s 11).val = rangeMemory mode pub (r.bank self) m bits r.width.val
    rw [Range.memory_eq hr hself h1 h0, show s 11 = r.width from congrArg Range.width hr]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.GeometryAdviceStripe

/-! # Distributed geometry advice in the processors' actual literal fields

Bits of the geometry circuit are stored consecutively in a fixed stripe of each
processor literal. The finite RAM table reads only the occupied prefix of these
stripes. Its destination is a dense sequence of bit words for the shared gate reader.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Runtime locations and public sizes of the striped advice. -/
structure Stripe where
  /-- Offset of the geometry bits within each processor's literal. -/
  offset : ℕ
  /-- Bits reserved per processor. -/
  width : ℕ
  /-- First dense scratch address. -/
  dense : ℕ
  /-- Total number of native words in the encoded advice. -/
  words : ℕ

/-- Public scalar arguments are actual shared-memory words in the extended frame. -/
def Stripe.At (a : Stripe) (w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop :=
  frameField pub mem 96 = a.offset ∧ frameField pub mem 97 = a.width ∧
    frameField pub mem 98 = a.dense ∧ frameField pub mem 100 = a.words ∧ frameField pub mem 101 = w

/-- Source word for the `i`-th bit of the serialized geometry advice. -/
def Stripe.src (a : Stripe) (stride i : ℕ) := i/a.width*stride+a.offset+i%a.width

/-- Source and destination fit the real physical processor fields and memory word. -/
structure Stripe.Fits (a : Stripe) (f : BroadcastFrame) (w frame : ℕ) : Prop where
  /-- Nonempty stripe for Euclidean division. -/
  positive : 0 < a.width
  /-- The literal prefix of each processor contains its assigned stripe. -/
  literal : a.offset+a.width ≤ f.literal
  /-- Only initialized source bits are read. -/
  capacity : a.words*w ≤ f.processors*a.width
  /-- Dense storage is disjoint from physical input and the extended frame. -/
  afterFrame : frame+112 ≤ a.dense
  /-- The dense end sentinel fits the machine word. -/
  denseFit : a.dense+a.words*w < 2^w

/-- Every requested bit is in the literal of the indicated processor. -/
theorem Stripe.src_lt {a : Stripe} {f : BroadcastFrame} {w b i : ℕ} (h : a.Fits f w b)
    (hi : i < a.words*w) : a.src f.stride i < f.processors*f.stride := by
  have hp := (Nat.div_lt_iff_lt_mul h.positive).mpr (hi.trans_le h.capacity)
  have hh := Nat.mul_le_mul_right f.stride (show i/a.width+1 ≤ f.processors from hp)
  have hj := Nat.mod_lt i h.positive
  have hl := h.literal
  have hstride : f.literal ≤ f.stride := by unfold BroadcastFrame.stride; omega
  rw [Nat.succ_mul] at hh
  unfold src; omega

/-- Read geometry locations and form the processor stride and occupied bit count. -/
def beginStripe : Code := .block [
  .constant 0 0,.constant 1 1,.constant 17 2,
  readFrame 2 62 63 1,readFrame 3 62 63 2,readFrame 4 62 63 3,readFrame 5 62 63 4,
  readFrame 6 62 63 96,readFrame 7 62 63 97,readFrame 8 62 63 98,
  readFrame 9 62 63 100,readFrame 10 62 63 101,
  .binary .sub 11 2 1,.binary .mul 11 11 5,.binary .mul 16 4 17,.binary .add 11 16 11,
  .binary .mul 12 9 10,.copy 13 0]

/-- Decode the source processor and bit offset, copy the actual word, and advance. -/
def copyStripeBit : Code := .block [
  .binary .div 14 13 7,.binary .mul 14 14 11,.binary .add 14 14 6,
  .binary .mod 15 13 7,.binary .add 14 14 15,.load 16 14,
  .binary .add 15 8 13,.store 15 16,.binary .add 13 13 1]

/-- Fixed table, independent of the graph, its profiles and its Boolean circuit. -/
def readStripe : Code := .seq beginStripe (.whileLt 13 12 copyStripeBit)

/-- Memory after the first `n` geometry-advice bits have been copied. -/
def Stripe.image (a : Stripe) (stride : ℕ) {α : Type*} (m : ℕ → α) (n j : ℕ) : α :=
  if a.dense ≤ j ∧ j-a.dense < n then m (a.src stride (j-a.dense)) else m j

/-- Read the deinterleaved bit from its dense position. -/
theorem Stripe.image_at {a : Stripe} {stride n i : ℕ} {α : Type*} (m : ℕ → α) (hi : i<n) :
    a.image stride m n (a.dense+i) = m (a.src stride i) := by simp [image,hi]

/-- Other words survive the entire advice-copy prefix. -/
theorem Stripe.image_outside {a : Stripe} {stride n j : ℕ} {α : Type*} (m : ℕ → α)
    (h : j < a.dense ∨ a.dense+n ≤ j) : a.image stride m n j = m j := by
  simp [image, show ¬ (a.dense ≤ j ∧ j-a.dense<n) by omega]

private theorem image_succ (a : Stripe) (stride n : ℕ) {α : Type*} (m : ℕ → α) :
    Function.update (a.image stride m n) (a.dense+n) (m (a.src stride n)) = a.image stride m (n+1) := by
  funext j
  by_cases he : j = a.dense+n
  · subst j
    simp [Stripe.image]
  · rw [Function.update_of_ne he]
    unfold Stripe.image
    split_ifs <;> first | rfl | omega

private structure State (a : Stripe) (stride w : ℕ) (m : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop where
  one : z.reg 1 = 1
  offset : z.reg 6 = a.offset
  width : z.reg 7 = a.width
  dest : z.reg 8 = a.dense
  strideEq : z.reg 11 = stride
  count : z.reg 12 = a.words*w
  cursor : z.reg 13 = i
  mem : z.mem = a.image stride m i

private theorem read_fit {w : ℕ} (d : Reg) (field : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) : (readFrame d 62 63 field).safeReadOnly w pub mem s ↔ pub 0 + field.val < 2^w := by
  simp (config := { decide := true }) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits]
  omega

private theorem setup_run {w : ℕ} (a : Stripe) (f : BroadcastFrame) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (frame : f.At (readings pub) (readings m))
    («given» : a.At w (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (space : a.Fits f w (pub 0).val) :
    BoundedRun pub mac beginStripe s m beginStripe.slots (State a f.stride w (readings m) 0) := by
  obtain ⟨_,R,r,lit,link,_,_⟩ := frame
  obtain ⟨o,b,d,c,v⟩ := «given»
  have frameRoom : readings pub 0+101 < 2^w := by change (pub 0).val+101 < _; have := space.afterFrame; have := space.denseFit; omega
  have sr : 2*f.literal+(f.teams-1)*f.link < 2^w :=
    (Nat.le_mul_of_pos_left f.stride fit.procs).trans_lt (fit.input.trans_lt (pub 0).isLt)
  have hw : w ≠ 0 := by rintro rfl; simp at frameRoom
  have safe : beginStripe.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [beginStripe,Code.block,Code.safeReadOnly,Code.evalNat,
      read_fit,readFrameFixed,addressOpFits,addressOp,R,lit,link,c,v,hw]
    have := fit.three
    have := space.denseFit
    omega
  obtain ⟨es,z,run,ct,hz⟩ := beginStripe.runReadOnly pub mac m s safe
  refine ⟨es,z,m,run,ct,?_⟩
  constructor
  case mem => funext i; simp [Stripe.image,NatState.ofWords]
  all_goals
    change readings z _ = _
    rw [hz]
    simp (config := {decide := true}) [beginStripe,Code.block,Code.evalNat,readFrameFixed,addressOp,
      BroadcastFrame.stride,R,lit,link,o,b,d,c,v,Nat.mul_comm]

private theorem copy_run {w : ℕ} (a : Stripe) (f : BroadcastFrame) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (original : ℕ → ℕ) (fit : f.Fits w (pub 0).val)
    (space : a.Fits f w (pub 0).val) (i : ℕ) (hi : i<a.words*w) (s : Bank w) (m : Memory w)
    (h : State a f.stride w original i (.ofWords s m)) :
    BoundedRun pub mac copyStripeBit s m copyStripeBit.slots (State a f.stride w original (i+1)) := by
  let z := NatState.ofWords s m
  change State a f.stride w original i z at h
  obtain ⟨hone,hoff,hb,hd,hs,hn,hi',hm⟩ := h
  have before := (a.src_lt space hi).trans_le fit.input
  have atSource : z.mem (a.src f.stride i) = original (a.src f.stride i) :=
    (congrFun hm _).trans (a.image_outside original (Or.inl (by have := space.afterFrame; omega)))
  have srcRoom := lt_trans before (pub 0).isLt
  have destRoom := space.denseFit
  have safe : copyStripeBit.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [copyStripeBit,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,hi',hs,hoff,hb,hd,hone,space.positive]
    dsimp only [Stripe.src] at srcRoom
    omega
  apply (copyStripeBit.runFixed pub mac s m safe).mono le_rfl
  intro z' hz
  rw [hz]
  change State a f.stride w original (i+1) (copyStripeBit.fixedEval (readings pub) z)
  constructor
  case mem =>
    simp (config := {decide := true}) [copyStripeBit,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      hi',hs,hoff,hb,hd]
    change Function.update z.mem (a.dense+i) (z.mem (a.src f.stride i)) = _
    rw [atSource,hm,image_succ]
  all_goals
    simp (config := {decide := true}) [copyStripeBit,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      hi',hs,hoff,hb,hd,hone,hn]

/-- A caller with a different startup frame can reuse the same native stripe loop.
The seven registers give unit, offset, stripe width, dense base, processor stride,
bit count and the initial zero index. -/
theorem copyStripeLoop_runs {w : ℕ} (a : Stripe) (f : BroadcastFrame) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (fit : f.Fits w (pub 0).val)
    (space : a.Fits f w (pub 0).val) (one : (s 1).val = 1) (off : (s 6).val = a.offset)
    (width : (s 7).val = a.width) (dst : (s 8).val = a.dense) (stride : (s 11).val = f.stride)
    (count : (s 12).val = a.words*w) (zero : (s 13).val = 0) :
    ∃ es z, Runs pub mac (.whileLt 13 12 copyStripeBit) s m es z (a.image f.stride m (a.words*w)) ∧
      traceCost es ≤ (a.words*w)*(copyStripeBit.slots+1)+1 := by
  let I := State a f.stride w (readings m)
  have init : I 0 (.ofWords s m) := ⟨one,off,width,dst,stride,count,zero,by
    funext i; simp [Stripe.image,NatState.ofWords]⟩
  obtain ⟨es,z,mz,run,ct,h⟩ := run_counted_loop pub mac 13 12 copyStripeBit (a.words*w) copyStripeBit.slots I
    (fun _ _ h => ⟨h.cursor,h.count⟩) (fun i hi => copy_run a f pub mac _ fit space i hi) 0 (Nat.zero_le _) s m init
  have out : mz = a.image f.stride m (a.words*w) := by
    funext i
    apply Fin.ext
    simpa only [NatState.ofWords,readings,Stripe.image,apply_ite Fin.val] using congrFun h.mem i
  exact ⟨es,z,out ▸ run,by simpa only [Nat.sub_zero] using ct⟩

/-- Actual word loads deinterleave the complete serialized advice with nine ordinary
instructions and one loop guard per bit. The postcondition gives every memory word. -/
theorem readStripe_runs {w : ℕ} (a : Stripe) (f : BroadcastFrame) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (frame : f.At (readings pub) (readings m))
    («given» : a.At w (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (space : a.Fits f w (pub 0).val) :
    ∃ es t, Runs pub mac readStripe s m es t (a.image f.stride m (a.words*w)) ∧
      traceCost es ≤ beginStripe.slots+(a.words*w)*(copyStripeBit.slots+1)+1 := by
  obtain ⟨es,t,mt,setup,ct,h⟩ := setup_run a f pub mac s m frame «given» fit space
  have same : mt = m := by
    funext j
    apply Fin.ext
    simpa only [NatState.ofWords,readings,Stripe.image,Nat.not_lt_zero,and_false,ite_false] using congrFun h.mem j
  subst mt
  obtain ⟨fs,z,loop,ft⟩ := copyStripeLoop_runs a f pub mac t m fit space h.one h.offset h.width h.dest
    h.strideEq h.count h.cursor
  refine ⟨_,z,setup.seq loop,?_⟩
  rw [show traceCost (es++fs) = traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
  omega

end GeometryAdvice

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAMPayload

/-! # The finite payload of gate records, public operands, and query addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- The six word operands consumed by the fixed entry evaluator. -/
def headerWords (w : ℕ) (d : Frame) : List (Word w) :=
  [word w d.gates,word w d.guesses,word w d.advice,word w d.base,word w d.output,word w d.query]

/-- The single packed literal payload: frame words, gate records, gather addresses. -/
def payload (w base start : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) (src : Fin u → ℕ) : List (Word w) :=
  headerWords w (frame base (start+6) c) ++
    adviceData (List.ofFn (rows base c.program)) ++ List.ofFn (word w ∘ src)

/-- Literal length is independent of query values and private guesses. -/
theorem payload_length (base start : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) (src : Fin u → ℕ) :
    (payload w base start c src).length = 6+3*k+u := by
  simp [payload,headerWords,adviceData_length]; omega

/-- All words are present in memory at successive addresses. -/
def Words (m : Memory w) (start : ℕ) (xs : List (Word w)) : Prop :=
  ∀ i : Fin xs.length, m (start+i.val) = xs[i.val]

/-- Split a contiguous word array at the known first-block length. -/
theorem Words.append {m : Memory w} {start : ℕ} {xs ys : List (Word w)}
    (h : Words m start (xs++ys)) : Words m start xs ∧ Words m (start+xs.length) ys := by
  constructor
  · intro i
    exact (h ⟨i.val,by simp; omega⟩).trans (List.getElem_append_left i.isLt)
  · intro i
    have hx := h ⟨xs.length+i.val, by simp⟩
    simpa [Nat.add_assoc,List.getElem_append_right] using hx

/-- The bit packing routine reproduces the original word array. -/
theorem words_after_pack (m : Memory w) (start : ℕ) (xs : List (Word w)) :
    Words (DiagonalTallyBits.outputMemory m start (xs.map BurstRAM.wordBits)) start xs := by
  intro i
  rw [DiagonalTallyBits.outputMemory_word m start _ i.val (by simp), List.getElem_map,
    TapeWord.value_wordBits]
  exact Fin.ext (word_val w _ xs[i.val].isLt)

/-- The advised words split into a valid six-word header, the circuit's
three-word records, and the address of each public bit. -/
theorem payload_parts {m : Memory w} {base start : ℕ} {c : Circuit (Fin u ⊕ Fin v) k}
    {src : Fin u → ℕ} (h : Words m start (payload w base start c src)) :
    Words m start (headerWords w (frame base (start+6) c)) ∧ hasAdvice m base (start+6) c ∧
      (∀ i, m (start+6+3*k+i.val) = word w (src i)) := by
  obtain ⟨h₁,hs⟩ := h.append
  obtain ⟨hh,hg⟩ := h₁.append
  refine ⟨hh,hg,?_⟩
  intro i
  have h' := hs ⟨i.val, by simp⟩
  simp [headerWords,adviceData_length] at h'
  convert h' using 2; omega

/-- The list of address/bit pairs is independent of private branch choices. -/
def pairs (src : Fin u → ℕ) (x : Fin u → Bool) : List (ℕ × Bool) :=
  List.ofFn (fun i => (src i,x i))

/-- Reconstruct the semantic source-list contract from real memory words. -/
theorem sourcesAt_of_words (m : Memory w) (ip : ℕ) (xs : List (ℕ × Bool))
    (ha : Words m ip (xs.map (word w ∘ Prod.fst)))
    (hb : ∀ t ∈ xs, t.1 < 2^w ∧ m t.1 = wordBit w t.2) : sourcesAt m ip xs := by
  induction xs generalizing ip with
  | nil => trivial
  | cons t ts ih =>
    obtain ⟨a,b⟩ := t
    have h₀ := ha ⟨0,by simp⟩
    have h := hb (a,b) (by simp)
    refine ⟨by simpa using h₀,h.1,h.2,ih (ip+1) ?_ (fun t ht => hb _ (by simp [ht]))⟩
    intro i
    have h' := ha ⟨i.val+1,by simpa using i.isLt⟩
    simpa [Nat.add_assoc,Nat.add_comm 1] using h'

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAMInputs

/-! # Loading the residue reader from actual words and splitting its numbered inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ} {σ τ : Type*}

private def renameRef (f : σ → τ) (a : Ref Bool σ k) : Ref Bool τ k := a.subst (Sum.inl ∘ f) id

private def renameGate (f : σ → τ) : Gate σ k → Gate τ k
  | .and a b => .and (renameRef f a) (renameRef f b)
  | .not a => .not (renameRef f a)

private def renameProgram (f : σ → τ) : {k : ℕ} → Program σ k → Program τ k
  | _, .nil => .nil
  | _, .snoc p g => .snoc (renameProgram f p) (renameGate f g)

private theorem rename_read (f : σ → τ) (x : τ → Bool) (g : Fin k → Bool) (a : Ref Bool σ k) :
    (renameRef f a).read id x g = a.read id (x ∘ f) g := by cases a <;> rfl

private theorem rename_run (f : σ → τ) (x : τ → Bool) (p : Program σ k) :
    (renameProgram f p).run x = p.run (x ∘ f) := by
  induction p with
  | nil => rfl
  | snoc p g ih =>
    cases g <;> simp [renameProgram, renameGate, BooleanTranscript.Program.run, BooleanTranscript.Gate.eval, ih, rename_read]

/-- Relabel arbitrary input pins without changing any shared gate. -/
def relabelCircuit (f : σ → τ) (c : Circuit σ k) : Circuit τ k :=
  ⟨renameProgram f c.program, renameRef f c.output⟩

/-- Evaluating a relabeled DAG pulls the Boolean assignment back along its pin map. -/
theorem relabelCircuit_eval (f : σ → τ) (c : Circuit σ k) (z : τ → Bool) :
    (relabelCircuit f c).eval z = c.eval (z ∘ f) := by
  simp only [relabelCircuit, BooleanTranscript.Circuit.eval, rename_run, rename_read]

/-- Split the numbered Boolean circuit's input tape into query and guess
words. Every operation, shared-gate address and output bit is preserved. -/
def separateInputs (c : Circuit (Fin (u+v)) k) : Circuit (Fin u ⊕ Fin v) k :=
  relabelCircuit finSumFinEquiv.symm c

/-- Tape concatenation in the numbered circuit is exactly the sum-type input
assignment used by the fixed RAM. -/
theorem separateInputs_eval (c : Circuit (Fin (u+v)) k) (x : Fin u → Bool) (y : Fin v → Bool) :
    (separateInputs c).eval (Sum.elim x y) = c.eval (Fin.append x y) := by
  rw [separateInputs, relabelCircuit_eval]
  have h : Sum.elim x y ∘ finSumFinEquiv.symm = Fin.append x y := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp
  rw [h]

/-- Install a word array in a consecutive interval of existing memory. -/
def install (m : Memory w) (start : ℕ) (data : List (Word w)) (j : ℕ) : Word w :=
  if h : start ≤ j ∧ j-start < data.length then data[j-start] else m j

private theorem install_get (m : Memory w) (a : ℕ) (data : List (Word w)) (i : Fin data.length) :
    install m a data (a+i.val) = data[i.val] := by simp [install]

private theorem install_before (m : Memory w) (a : ℕ) (data : List (Word w)) (j : ℕ) (h : j < a) :
    install m a data j = m j := by simp [install, Nat.not_le.mpr h]

/-- Initial valuation words contain false, true and the query bits. -/
def queryData (w : ℕ) (x : Fin u → Bool) : List (Word w) :=
  wordBit w false :: wordBit w true :: List.ofFn (wordBit w ∘ x)

/-- Lay down the query and gate advice, preserving all other memory. -/
def initialMemory (m : Memory w) (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) : Memory w :=
  install (install m base (queryData w x)) advice (adviceData (List.ofFn (rows base c.program)))

/-- The RAM operand bank is initialized from the six explicit scalar words. -/
def initialBank (s : Bank w) (d : Frame) : Bank w :=
  fun j => if j = 32 then word w d.gates else if j = 33 then word w d.guesses
    else if j = 34 then word w d.advice else if j = 35 then word w d.base
    else if j = 36 then word w d.output else if j = 37 then word w d.query else s j

/-- The concrete operand installation satisfies the reader's full frame contract. -/
theorem initialBank_loaded (s : Bank w) (d : Frame) : d.loaded (initialBank s d) := by
  simp [initialBank, Frame.loaded]

/-- Every serialized gate word is present in the advised memory. -/
theorem initialMemory_advice (m : Memory w) (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) : hasAdvice (initialMemory m base advice c x) base advice c :=
  fun i => install_get _ _ _ i

/-- The constant and query words preceding the advice are preserved. -/
theorem initialMemory_query (m : Memory w) (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) (h : base+2+u ≤ advice) : queryLoaded (initialMemory m base advice c x) base x := by
  constructor
  · intro b
    have hb : base+b.toNat < advice := by cases b <;> simp <;> omega
    rw [initialMemory, install_before _ _ _ _ hb]
    have hi : b.toNat < (queryData w x).length := by cases b <;> simp [queryData]
    rw [install_get _ _ _ ⟨b.toNat,hi⟩]
    cases b <;> rfl
  · intro i
    have hj : base+2+i.val < advice := by omega
    rw [initialMemory, install_before _ _ _ _ hj, Nat.add_assoc]
    have hi : 2+i.val < (queryData w x).length := by simp [queryData]; omega
    rw [install_get _ _ _ ⟨2+i.val,hi⟩]
    simp [queryData, Nat.add_comm 2]

/-- A real compiled, numbered verifier in concrete RAM memory has exactly the
integer Boolean witness count. Every scratch register and unrelated initial
memory word may be arbitrary. -/
theorem numbered_count (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (base advice : ℕ) (c : Circuit (Fin (u+v)) k) (x : Fin u → Bool) (s : Bank w) (m : Memory w)
    (hfit : gateBase base u v + k ≤ advice ∧ advice + 3*k < 2^w) :
    (Nat.card (Paths pub macros (initialBank s (frame base advice (separateInputs c)))
      (initialMemory m base advice (separateInputs c) x)) : ℤ) =
      ∑ y : Fin v → Bool, if c.eval (Fin.append x y) then (1 : ℤ) else 0 := by
  rw [native_count pub macros base advice (separateInputs c) x _ _ hfit (initialBank_loaded ..)
    (initialMemory_query m base advice (separateInputs c) x (by unfold gateBase at hfit; omega))
    (initialMemory_advice m base advice (separateInputs c) x)]
  simp [separateInputs_eval]

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteChunkJoint

/-!
# Finite-PC charged rows of the unique native execution transcript

The quantitative native path correspondence fixes not just a word-PC handoff
chain, but the actual finite-PC charged execution in each block. Arbitrary
signed private choices, old-word guesses, and globally compared memory records
are retained in the same transcript.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamLocalClock Filter

variable {w p r k a teams h : ℕ}

/-- Local accepting path replay is invariant under finite-PC encoding, including the
precise sign and old-word data required at each continuation. -/
theorem local_encode (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (fits : p ≤ 2^w) (s : TeamOpcode.State w p r) (es : List (TeamRAM.Event w)) :
    TeamRAM.Local (Model.wordFetch P pub lib) (Model.encode s) es ↔ TeamRAM.Local (P.fetch pub lib) s es := by
  induction es generalizing s with
  | nil =>
    change Model.wordFetch P pub lib (Model.encode s) = .accept ↔ P.fetch pub lib s = .accept
    rw [Model.fetch_encode P pub lib fits]
    cases P.fetch pub lib s <;> simp [Model.mapControl]
  | cons e xs ih =>
    simp only [TeamRAM.Local, Model.fetch_encode P pub lib fits, Model.action_mapControl, Model.advance_mapControl]
    apply and_congr_right
    intro _
    cases ha : (P.fetch pub lib s).advance e.choices e.old with
    | none => simp
    | some z =>
      obtain ⟨next,sg⟩ := z
      simp [ih]

/-- A valid joint signed-RAM transcript directly supplies finite-PC charged rows for
every physical processor, with its own admitted bursts, precise clock and terminal frame. -/
theorem joint_chargedRows (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (H limit cap : Word w) (fits : p ≤ 2^w) (s : TeamOpcode.State w p r)
    (t : Joint w r teams h) {hr : 0 < teams} {I : ℕ} {header : ℕ → Word w} {es : List (TeamRAM.Event w)}
    {bits : List (List Bool)} {place : Equiv.Perm (Fin (2^(h+Nat.clog 2 teams)))}
    (valid : t.Valid hr H.val (Model.wordFetch P pub lib) (Model.encode s) limit I header es bits place)
    (bounds : ∀ e ∈ es, e.action.extra ≤ cap.val) (time : cost es ≤ limit.val) :
    ChargedRows P pub lib H limit cap (initial (packed w s.pc.val) s.reg) t.history.chunks t.frames := by
  have flat := valid.1.2.1
  have path := (local_encode P pub lib fits s es).mp valid.2.1
  apply (chargedRows_iff P pub lib H limit cap fits s _ _ (flat ▸ path)
    (fun e he => bounds e (flat ▸ he)) (flat ▸ time)).mpr
  exact ⟨valid.1.2.2.1,valid.2.2.2.2.1⟩

/-- At the paper's quantitative team clock the native finite-PC accepting path is
equivalent to one joint transcript with both actual finite-PC charged rows and the
globally checked signed memory and successor data. -/
theorem eventually_execute_iff_charged {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3/2) :
    ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, ∀ hr : 0 < teams, ∀ {w p r k a : ℕ}
      (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a),
      p ≤ 2^w → ∀ (start : TeamOpcode.State w p r) (H limit cap : Word w),
      H.val = TeamScales.block ξ n → limit.val = TeamScales.ticks ξ teams n → cap.val = TeamScales.width n (1/2) →
      ∀ I : ℕ, I ≤ teams*(3*H.val) →
      ∀ (header : ℕ → Word w) (es : List (TeamRAM.Event w)) (bits : List (List Bool)),
      (∀ e ∈ es, e.action.extra ≤ cap.val) → cost es ≤ limit.val →
      let h := Nat.clog 2 (4*H.val)
      ∀ place : Equiv.Perm (Fin (2^(h+Nat.clog 2 teams))),
        TeamRAM.execute (P.fetch pub lib) start (RAMMemory.initialMemory I header) bits = some es ↔
        ∃! t : Joint w r teams h,
          t.Valid hr H.val (Model.wordFetch P pub lib) (Model.encode start) limit I header es bits place ∧
          ChargedRows P pub lib H limit cap (initial (packed w start.pc.val) start.reg) t.history.chunks t.frames := by
  filter_upwards [Model.eventually_execute_iff_joint hξ hξ'] with n native
  intro teams hr w p r k a P pub lib fits start H limit cap hH hlim hcap I hI header es bits bounds time h place
  have raw := native teams hr P pub lib fits start limit hlim I (hH ▸ hI) header es bits
    (fun e he => hcap ▸ bounds e he) time
  rw [← hH] at raw
  rw [raw place]
  apply existsUnique_congr
  intro t
  exact ⟨fun ht => ⟨ht,joint_chargedRows P pub lib H limit cap fits start t ht bounds time⟩,fun ht => ht.1⟩

end TeamSite

end BorderVNP
end Computability
end OAI

end
