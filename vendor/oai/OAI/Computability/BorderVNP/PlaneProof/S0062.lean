module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0052
public import OAI.Computability.BorderVNP.PlaneProof.S0047
public import OAI.Computability.BorderVNP.PlaneProof.S0046

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeTeamNativeModel

/-! # Integer words for the rational team loads of Section 8.2 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

/-- Section 8.2's joint group weight, expressed in millionths of one word. -/
def scaledWeight (shared data raw : ℕ) : ℕ := 1000000*(shared+data)+raw

/-- Interpret the stored integer in the original rational units. -/
def unscale (x : ℕ) : ℚ := (x : ℚ)/1000000

/-- The integer weight records the exact raw-load charge. -/
theorem unscale_scaledWeight (shared data raw : ℕ) :
    unscale (scaledWeight shared data raw) = shared+data+(raw : ℚ)/1000000 := by
  simp [unscale,scaledWeight]
  ring

/-- Positive rescaling preserves the same minimizing team, including ties. -/
theorem firstMinimum_unscale {r : ℕ} (f : Fin (r+1) → ℕ) :
    firstMinimum (fun j => unscale (f j)) = firstMinimum f := by
  apply (firstMinimum_eq_iff _ _).2
  obtain ⟨hm,hfirst⟩ := (firstMinimum_eq_iff f _).1 rfl
  have he (a b : ℕ) : unscale a ≤ unscale b ↔ a ≤ b := by
    simp [unscale,div_le_div_iff_of_pos_right (by norm_num : (0:ℚ) < 1000000)]
  exact ⟨fun j => (he _ _).2 (hm j), fun j hj => hfirst j ((he _ _).1 hj)⟩

/-- Team loads after the first `k` groups, measured in millionths of a word. -/
def loads (r : ℕ) (ws : ℕ → ℕ) : ℕ → Fin (r+1) → ℕ
  | 0 => fun _ => 0
  | k+1 => let x := loads r ws k; let team := firstMinimum x
           Function.update x team (x team + ws k)

/-- Public owner recorded when group `k` enters the schedule. -/
def owner (r : ℕ) (ws : ℕ → ℕ) (k : ℕ) := firstMinimum (loads r ws k)

/-- No intermediate load exceeds the total charge of the groups already assigned. -/
theorem loads_le (r : ℕ) (ws : ℕ → ℕ) (k : ℕ) (j : Fin (r+1)) :
    loads r ws k j ≤ ∑ i ∈ Finset.range k, ws i := by
  induction k generalizing j with
  | zero => simp [loads]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    by_cases h : j = owner r ws k
    · subst j
      simpa [loads,owner] using Nat.add_le_add_right (ih (owner r ws k)) (ws k)
    · simpa [loads,owner,show j ≠ firstMinimum (loads r ws k) from h] using
        (ih j).trans (Nat.le_add_right _ _)

/-- The computed team totals agree, in the original units, with the paper's
greedy traversal in public symbol order. -/
theorem loads_unscale (r : ℕ) (ws : ℕ → ℕ) (k : ℕ) :
    (fun j => unscale (loads r ws k j)) =
      assignGroups ((List.range k).map (fun i => unscale (ws i))) (fun _ : Fin (r+1) => 0) := by
  induction k with
  | zero => simp [loads,unscale,assignGroups]
  | succ k ih =>
    rw [List.range_succ, List.map_append]
    simp only [assignGroups, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons,
      List.foldl_nil]
    rw [show ((List.range k).map (fun i => unscale (ws i))).foldl assignGroup
        (fun _ : Fin (r+1) => 0) = _ from ih.symm]
    funext j
    by_cases h : j = firstMinimum (loads r ws k)
    · simp [loads,assignGroup,firstMinimum_unscale,h]
      simp [unscale,add_div]
    · simp [loads,assignGroup,firstMinimum_unscale,h]

end Cube.TeamNative

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentBucketOrder

/-!
# Stable addresses for sparse fragment records

The count pass allocates one contiguous interval per cell. The scatter pass appends each
input record at the current cursor of its cell. The resulting order is exactly the
original input order restricted to that cell, including when some or all cells are empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open Crossing.Profile

variable {n cells : ℕ} (w : Fin n → Fin cells)

/-- Number of records assigned to a cell. -/
abbrev count := histogram w

/-- Number of records assigned to a cell among inputs strictly before position `t`. -/
abbrev prior := prefixCount w

/-- Exclusive prefix sum of the cell counts. -/
def start (k : ℕ) : ℕ :=
  ∑ c ∈ Finset.range k, if h : c < cells then count w ⟨c,h⟩ else 0

/-- The prefix scan starts at address zero. -/
theorem start_zero : start w 0 = 0 := by simp [start]

/-- Advancing to the next cell adds the complete width of the current cell. -/
theorem start_step (c : Fin cells) : start w (c.val+1) = start w c.val + count w c := by
  simp [start, Finset.sum_range_succ, c.isLt]

/-- Every input record contributes one to the sum of the cell counts. -/
theorem sum_count : ∑ c, count w c = n := by
  simpa only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Nat.cast_id] using (cableWidth w rfl (fun _ => 1)).symm

/-- The exclusive prefix just past the last cell is the number of records. -/
theorem start_end : start w cells = n := (Finset.sum_fin_eq_sum_range (count w)).symm.trans (sum_count w)

/-- All cell-local write cursors start at zero. -/
theorem prior_zero (c : Fin cells) : prior w 0 c = 0 := prefixCount_zero w c

/-- Reading one record increments precisely the cursor of its own cell. -/
theorem prior_step (i : Fin n) (c : Fin cells) :
    prior w (i.val+1) c = prior w i.val c + if w i = c then 1 else 0 :=
  prefixCount_step w i c

/-- When the scatter finishes, each cell has received its entire allocated count. -/
theorem prior_end (c : Fin cells) : prior w n c = count w c := prefixCount_end w c

private def inputSlot : (Σ c, Fin (count w c)) ≃ Fin n :=
  (Equiv.sigmaCongrRight fun c => (slots w c rfl).toEquiv.trans
    (Equiv.subtypeEquivRight fun i => by simp [positions] : positions w c ≃ {i // w i = c})).trans
    (Equiv.sigmaFiberEquiv w)

private def outputSlot : (Σ c, Fin (count w c)) ≃ Fin n :=
  finSigmaFinEquiv.trans (finCongr (sum_count w))

/-- The flattened address of a particular entry of the contiguous cell block. -/
def cellPos (c : Fin cells) (k : Fin (count w c)) : Fin n := outputSlot w ⟨c,k⟩

/-- Block address as computed by the exclusive prefix scan. -/
theorem cellPos_val (c : Fin cells) (k : Fin (count w c)) :
    (cellPos w c k).val = start w c.val + k.val := by
  change (finSigmaFinEquiv (n := count w) ⟨c,k⟩).val = _
  rw [finSigmaFinEquiv_apply, start, Finset.sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp only [dite_eq_left (a.isLt.trans c.isLt)]
  rfl

/-- Stable scatter, as a bijection from input row IDs onto the allocated output addresses. -/
def dest : Fin n ≃ Fin n := (inputSlot w).symm.trans (outputSlot w)

/-- The native destination is the cell base plus its cursor before the current record. -/
theorem dest_val (i : Fin n) : (dest w i).val = start w (w i).val + prior w i.val (w i) := by
  obtain ⟨⟨c,k⟩,rfl⟩ := (inputSlot w).surjective i
  have own : w (inputSlot w ⟨c,k⟩) = c := by
    exact (Finset.mem_filter.mp (slots w c rfl k).property).2
  have offset : prior w (inputSlot w ⟨c,k⟩).val c = k.val := prefixCount_slot w rfl c k
  rw [own, offset]
  simpa only [dest, cellPos, Equiv.trans_apply, Equiv.symm_apply_apply] using cellPos_val w c k

private theorem read_cell (c : Fin cells) (k : Fin (count w c)) :
    (dest w).symm (cellPos w c k) = (positions w c).orderEmbOfFin (rfl : _ = count w c) k := by
  change (inputSlot w) ((outputSlot w).symm ((outputSlot w) ⟨c,k⟩)) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem sorted_positions (c : Fin cells) :
    (positions w c).sort = (List.finRange n).filter fun i => w i = c := by
  let ids := (List.finRange n).filter fun i => w i = c
  have positions_eq : positions w c = ids.toFinset := by
    ext i
    simp [positions, ids]
  rw [positions_eq]
  apply (List.toFinset_sort (· ≤ ·) ((List.nodup_finRange _).filter _)).mpr
  apply List.Pairwise.filter
  rw [← Fin.sort_univ]
  exact Finset.pairwise_sort _ _

/-- Reading the scattered records across a cell gives exactly the original rows filtered
to this cell, in their original order. Payloads can be arbitrary, including repeated records. -/
theorem stable_cell {A : Type*} (value : Fin n → A) (c : Fin cells) :
    (List.finRange (count w c)).map (fun k => value ((dest w).symm (cellPos w c k))) =
      ((List.finRange n).filter fun i => w i = c).map value := by
  simp_rw [read_cell]
  have ids := (Finset.listMap_orderEmbOfFin_finRange (positions w c) (rfl : _ = count w c)).trans
    (sorted_positions w c)
  simpa only [List.map_map, Function.comp_def] using congrArg (List.map value) ids

end FragmentBucket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDirectoryInverse

/-! # Inverting the source-bit address of a populated delivery interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

private theorem quotient {x i block : ℕ} (hb : 0 < block) (lo : i*block ≤ x)
    (hi : x < i*block+block) : x/block = i :=
  Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr
    (by simpa only [Nat.succ_mul] using hi))) ((Nat.le_div_iff_mul_le hb).mpr lo)

private theorem inside {start len block k e : ℕ} (h : e < (slice start len block k).2) :
    let x := (slice start len block k).1+e
    start ≤ x ∧ x < start+len ∧ (start/block+k)*block ≤ x ∧ x < (start/block+k)*block+block :=
  (mem_slice_iff ..).mp ⟨Nat.le_add_right ..,Nat.add_lt_add_left h _⟩

/-- Reconstruct the originating candidate and its local bit offset from a physical
processor and a bit of its private literal tail. -/
def Layout.recoverPrivate (d : Layout) (team proc off : ℕ) : ℕ × ℕ :=
  let tail := d.literal/2
  let procNum := team*d.processors+proc
  let x := procNum*tail+off
  let j := x/d.description
  let k := procNum-(j*d.description/tail)
  (privateIndex j k,x-(slice (j*d.description) d.description tail k).1)

/-- Reconstruct the originating candidate and offset from a processor's literal or
additional pinned field. -/
def Layout.recoverLive (d : Layout) (team proc field off : ℕ) : ℕ × ℕ :=
  let start := proc*d.stride+field*(d.literal+(d.teams-1)*d.link)
  let pos := start+off
  let k := pos/d.block-start/d.block
  (d.liveIndex team proc field k,pos-(slice start d.literal d.block k).1)

/-- A private source bit is inside the reserved tail, and determines its row and
intra-row offset uniquely, even at a boundary between processors. -/
theorem Layout.recover_privateRow (d : Layout) (pp : ℕ → ℕ × ℕ) (j k e : ℕ) :
    let row := d.privateRow pp j k
    let off := row.offset+e-(d.literal-d.literal/2)
    e < row.width → off < d.literal/2 ∧
      d.recoverPrivate row.team row.processor off = (privateIndex j k,e) := by
  let start := j*d.description
  let tail := d.literal/2
  let num := start/tail+k
  let sl := slice start d.description tail k
  let off := sl.1-num*tail+e
  let pos := sl.1+e
  have hlow : num*tail ≤ sl.1 := le_max_right ..
  have ho : d.literal-tail+(sl.1-num*tail)+e-(d.literal-tail) = off := by dsimp [off]; omega
  dsimp only
  intro hd
  change e < sl.2 at hd
  obtain ⟨hstart,hend,_,hblock⟩ := inside hd
  change start ≤ pos at hstart
  change pos < start+d.description at hend
  change pos < num*tail+tail at hblock
  have hx : num*tail+off = pos := by dsimp only [off,pos]; omega
  have hdiv : pos/d.description = j := quotient (by omega) hstart hend
  change d.literal-tail+(sl.1-num*tail)+e-(d.literal-tail) < tail ∧
    d.recoverPrivate (num/d.processors) (num%d.processors)
      (d.literal-tail+(sl.1-num*tail)+e-(d.literal-tail)) = _
  rw [ho]
  refine ⟨by omega,?_⟩
  simp only [recoverPrivate,Nat.div_add_mod',show num*(d.literal/2)+off = pos from hx,hdiv]
  have hsub : num-j*d.description/(d.literal/2) = k := by dsimp only [num,start,tail]; omega
  rw [hsub]
  change (_,pos-sl.1) = _
  congr 1
  dsimp only [pos]
  omega

/-- A live delivery address lies within the processor field and determines its original
public row and local offset. -/
theorem Layout.recover_liveRow (d : Layout) (lp : ℕ → ℕ × ℕ) (t p f k e : ℕ)
    (hb : 0 < d.block) :
    let row := d.liveRow lp t p f k
    e < row.width → row.offset+e < d.literal ∧
      d.recoverLive row.team row.processor row.field (row.offset+e) = (d.liveIndex t p f k,e) := by
  let start := p*d.stride+f*(d.literal+(d.teams-1)*d.link)
  let sl := slice start d.literal d.block k
  let pos := sl.1+e
  dsimp only
  intro hd
  change e < sl.2 at hd
  obtain ⟨_,hend,hlo,hhi⟩ := inside hd
  change pos < start+d.literal at hend
  have hleft : start ≤ sl.1 := le_max_left ..
  have hx : start+(sl.1-start+e) = pos := by dsimp only [pos]; omega
  have hdiv : pos/d.block = start/d.block+k := quotient hb hlo hhi
  change sl.1-start+e < d.literal ∧ d.recoverLive t p f (sl.1-start+e) = _
  refine ⟨by omega,?_⟩
  change (d.liveIndex t p f ((start+_)/d.block-start/d.block),
    (start+_)-(slice start d.literal d.block ((start+_)/d.block-start/d.block)).1) = _
  rw [hx,hdiv,Nat.add_sub_cancel_left]
  change (_,pos-sl.1) = _
  congr 1
  dsimp only [pos]
  omega

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamNativeNonzeroCongr

/-! # Native signed values after adding zero-returning timeouts

A zero private result kills the weight of the entire chronological path.
Instructions may differ on such paths while the actual mutable-memory
execution, every choice block, and every nonzero path weight agree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamRAM

open VPVNP.BurstRAM
open scoped Classical

variable {w : ℕ} {S : Type*}

/-- Agreement of the real external actions and of every nonzero return on the
same probed old words and the same choice string. -/
structure Instr.NonzeroAgreement (a b : Instr w S) : Prop where
  /-- The two tables finish a successful computation in the same states. -/
  accepts : a = .accept ↔ b = .accept
  /-- The memory address, write and burst length coincide before the call. -/
  action : a.action = b.action
  /-- Positive and negative local returns have exactly the same successors. -/
  advance : ∀ bits vs next sign, sign ≠ .zero →
    (a.advance bits vs = some (next,sign) ↔ b.advance bits vs = some (next,sign))

/-- Interchange two tables in a nonzero agreement. -/
theorem Instr.NonzeroAgreement.symm {a b : Instr w S} (h : a.NonzeroAgreement b) :
    b.NonzeroAgreement a :=
  ⟨h.accepts.symm,h.action.symm,fun bits vs next sg hz => (h.advance bits vs next sg hz).symm⟩

private theorem transfer_execution {P R : S → Instr w S} (agree : ∀ s, (P s).NonzeroAgreement (R s))
    (s : S) (mem : Memory w) (tape : List (List Bool)) (es : List (Event w))
    (hn : ∀ e ∈ es, e.sign ≠ .zero) (run : execute P s mem tape = some es) :
    execute R s mem tape = some es := by
  induction tape generalizing s mem es with
  | nil =>
    have ha : P s = .accept ∧ es = [] := by
      cases h : P s <;> simp_all [execute]
    simp [execute,(agree s).accepts.mp ha.1,ha.2]
  | cons bits tail ih =>
    rw [execute] at run
    cases hact : (P s).action with
    | none => simp [hact] at run
    | some act =>
      cases hstep : (P s).advance bits (previous mem act) with
      | none => simp [hact,hstep] at run
      | some z =>
        rcases z with ⟨next,sg⟩
        simp only [hact,hstep,Option.map_eq_some_iff] at run
        obtain ⟨rest,hr,rfl⟩ := run
        have hsg : sg ≠ .zero := hn _ (List.mem_cons_self)
        have hr' := ih next (afterAction mem act) rest (fun e he => hn e (List.mem_cons_of_mem _ he)) hr
        have hs' := (agree s).advance bits (previous mem act) next sg hsg
        simp [execute,← (agree s).action,hact,hs'.mp hstep,hr']

/-- Agreement on nonzero instructions extends to the complete real-memory
execution with its entire ordered event list and every original choice bit. -/
theorem execute_nonzero_iff {P R : S → Instr w S} (agree : ∀ s, (P s).NonzeroAgreement (R s))
    (s : S) (mem : Memory w) (bits : List (List Bool)) (es : List (Event w))
    (h : ∀ e ∈ es, e.sign ≠ .zero) :
    execute P s mem bits = some es ↔ execute R s mem bits = some es :=
  ⟨transfer_execution agree s mem bits es h,transfer_execution (fun s => (agree s).symm) s mem bits es h⟩

end TeamRAM

namespace TeamContraction

open VPVNP TeamRAM
open scoped BigOperators Classical

variable {w : ℕ} {S : Type*}

private theorem signs_nonzero {es : List (Event w)} (h : pathWeight es ≠ 0) :
    ∀ e ∈ es, e.sign ≠ .zero := by
  induction es with
  | nil => simp
  | cons x xs ih =>
    have h' : x.sign.value * pathWeight xs ≠ 0 := h
    have hx : x.sign ≠ .zero := by intro hz; apply h'; simp [hz,Sign.value]
    have ht : pathWeight xs ≠ 0 := by intro hz; apply h'; simp [hz]
    intro e he
    obtain rfl | he := List.mem_cons.mp he
    · exact hx
    · exact ih ht e he

private theorem sum_support {X : Type*} [Fintype X] (f : X → ℤ) :
    ∑ x, f x = ∑ x : {x : X // f x ≠ 0}, f x.val := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun x : X => f x ≠ 0) f
  have hz : ∑ x : {x : X // ¬ f x ≠ 0}, f x.val = 0 :=
    Finset.sum_eq_zero fun x _ => not_not.mp x.property
  rw [hz,add_zero] at h
  exact h.symm

/-- A private timeout can add zero-weight accepting histories. The same real
positive and negative path lists give the same signed value under all three
bounds on ticks, burst length and private choices. -/
theorem nativeValue_congr_nonzero (M N : MachineInput w S) (start : M.start = N.start)
    (size : M.inputSize = N.inputSize) (header : M.header = N.header)
    (agree : ∀ s, (M.program s).NonzeroAgreement (N.program s)) (ticks burst privateClock : ℕ) :
    nativeValue M ticks burst privateClock = nativeValue N ticks burst privateClock := by
  let A := NativePath M ticks burst privateClock
  let B := NativePath N ticks burst privateClock
  let : Fintype A := Fintype.ofFinite _
  let : Fintype B := Fintype.ofFinite _
  have ok (es : List (Event w)) (nz : pathWeight es ≠ 0) :
      (execute M.program M.start (RAMMemory.initialMemory M.inputSize M.header) (es.map Event.choices) = some es) ↔
      (execute N.program N.start (RAMMemory.initialMemory N.inputSize N.header) (es.map Event.choices) = some es) := by
    rw [start,size,header]
    exact execute_nonzero_iff agree _ _ _ _ (signs_nonzero nz)
  let e : {a : A // pathWeight a.val ≠ 0} ≃ {b : B // pathWeight b.val ≠ 0} :=
    { toFun := fun a => ⟨⟨a.val.val,(ok _ a.property).mp a.val.property.1,a.val.property.2⟩,a.property⟩
      invFun := fun b => ⟨⟨b.val.val,(ok _ b.property).mpr b.val.property.1,b.val.property.2⟩,b.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  change (∑ a : A, pathWeight a.val) = ∑ b : B, pathWeight b.val
  rw [sum_support (fun a : A => pathWeight a.val),sum_support (fun b : B => pathWeight b.val)]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

end TeamContraction

end BorderVNP
end Computability
end OAI

end
