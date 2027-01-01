module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0194
public import OAI.Computability.BorderVNP.PlaneProof.S0223
public import OAI.Computability.BorderVNP.PlaneProof.S0224
public import OAI.Computability.BorderVNP.PlaneProof.S0167
public import OAI.Computability.BorderVNP.PlaneProof.S0141
public import OAI.Computability.BorderVNP.PlaneProof.S0139
public import OAI.Computability.BorderVNP.PlaneProof.S0183
public import OAI.Computability.BorderVNP.PlaneProof.S0176
public import OAI.Computability.BorderVNP.PlaneProof.S0168
public import OAI.Computability.BorderVNP.PlaneProof.S0098
public import OAI.Computability.BorderVNP.PlaneProof.S0097
public import OAI.Computability.BorderVNP.PlaneProof.S0091

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyRAMArena

/-!
# Physical allocation for the generated sparse pairs and the subtotal buffers

Starting immediately after the existing source data, the program writes the pairs,
clears the local counters, decodes the common rows, computes the global totals and
writes the machine-word bits. One spare word separates the totals and their bit output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyScatter
open DiagonalTallyMaterialize (Operand storeAll storeAll_before)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0183 (resident_congr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0108 (recordsAt_congr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0216 (supplied_fits)

/-- Runtime sizes and the fresh starting address for the tally workspace. -/
structure Arena where
  /-- First word after existing source buffers, including selected cube IDs. -/
  fresh : ℕ
  /-- Start of the subtotal fields in the common prefix. -/
  raw : ℕ
  /-- Number of parameters and gadget coordinates combined. -/
  dim : ℕ
  /-- Number of local weighted-use and checked scalar-count operands. -/
  count : ℕ
  /-- Number of teams sharing the common prefix. -/
  teams : ℕ
  /-- This team's position in the common prefix. -/
  team : ℕ
  /-- Fixed bit width of each common subtotal. -/
  width : ℕ

/-- A packed allocation of the four word arrays used by the tally table. -/
def Arena.frame (a : Arena) : Frame :=
  let localBase := a.fresh+2*a.count
  let claims := localBase+a.dim
  let totals := claims+a.teams*a.dim+a.dim
  {dim := a.dim, teams := a.teams,claims := claims,totals := totals,localBase := localBase,
   records := a.fresh,count := a.count,rawBits := a.raw,team := a.team,width := a.width}

/-- Address range for the Fourier query's little-endian bits. -/
def Arena.bitFrame (a : Arena) (w : ℕ) : DiagonalTallyUnpack.Frame :=
  {src := a.frame.totals, width := w, dst := a.frame.totals+a.dim+1,total := a.dim*w}

/-- The only initial bounds on the new memory and the common prefix. -/
structure Arena.Fits (a : Arena) (w directory : ℕ) : Prop where
  /-- Initial directory precedes the first writable output. -/
  dir : directory+45 ≤ a.fresh
  /-- Raw subtotal bits are already in the common header. -/
  raw : a.raw+(a.teams*a.dim)*a.width ≤ a.fresh
  /-- The end sentinel of the last allocated array fits. -/
  room : (a.bitFrame w).dst+a.dim*w < 2^w
  /-- This team's rectangular row exists. -/
  team : a.team<a.teams
  /-- The broadcast loop counter fits even for a zero-dimensional table. -/
  teams : a.teams<2^w
  /-- Common fields fit in a physical word. -/
  width : a.width≤w
  /-- Physical serialization has a positive digit width. -/
  positive : 0<w

theorem Arena.Fits.frameFit {a : Arena} {w directory : ℕ} (h : a.Fits w directory) :
    a.frame.addressesFit w directory := by
  obtain ⟨dir,raw,room,team,teams,width,_⟩ := h
  simp only [Arena.bitFrame,Arena.frame] at room ⊢
  unfold Frame.addressesFit
  dsimp only
  omega

theorem Arena.Fits.bitFit {a : Arena} {w directory : ℕ} (h : a.Fits w directory) :
    (a.bitFrame w).fits w := by
  obtain ⟨_,_,room,_,_,_,hw⟩ := h
  simp [Arena.bitFrame,DiagonalTallyUnpack.Frame.fits,Nat.mul_div_cancel _ hw,hw] at room ⊢
  omega

variable {w : ℕ}

/-- Source memory following record generation and explicit zero initialization. -/
def Arena.initialized (a : Arena) (m : Memory w) (os : List Operand) : Memory w :=
  cleared (storeAll m a.fresh os) a.frame.localBase a.dim

theorem Arena.initialized_before (a : Arena) (m : Memory w) (os : List Operand)
    (p : ℕ) (hp : p<a.fresh) : a.initialized m os p=m p := by
  have h : p<a.frame.localBase := by change p<a.fresh+2*a.count; omega
  simp [Arena.initialized,cleared,Nat.not_le_of_lt h,storeAll_before m a.fresh p os hp]

private theorem increment_outside (base dim p : ℕ) (rs : List (ℕ × ℕ)) (hc : ∀ r∈rs,r.1<dim)
    (hp : p<base ∨ base+dim≤p) : incrementAt base p rs=0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hd := hc r List.mem_cons_self
    have he : base+r.1≠p := by omega
    simp [incrementAt,he,ih (fun x hx => hc x (.tail _ hx))]

/-- Derive all native-input conditions from the source memory, raw fields, and ordinary
word bounds. Local counters may contain arbitrary values on entry. -/
theorem Arena.input (a : Arena) (pub : Arg → Word w) (m : Memory w) (os : List Operand)
    (xs : List (List Bool)) (p : ℕ) (hfit : a.Fits w (pub 0).val) (hr : a.frame.resident pub m)
    (hops : DiagonalTallyMaterialize.supplied m a.fresh p os)
    (hcount : os.length=a.count) (coords : ∀ o∈os,o.pair.1<a.dim)
    (sums : ∀ j<a.dim,incrementAt a.frame.localBase (a.frame.localBase+j) (os.map Operand.pair)<2^w)
    (bits : DiagonalTallyBits.WordsAt m a.raw xs) (num : xs.length=a.teams*a.dim)
    (lengths : ∀ x∈xs,x.length=a.width) :
    Input a.frame pub (a.initialized m os) (os.map Operand.pair) xs := by
  let f := a.frame
  let m' := a.initialized m os
  have hdr := hfit.dir
  have hraw := hfit.raw
  have hc (r : ℕ × ℕ) (hr : r ∈ os.map Operand.pair) : r.1 < a.dim := by
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hr
    exact coords o ho
  have resident := resident_congr f pub m m' hr (fun j _ hj => a.initialized_before m os j (by omega))
  have generated := DiagonalTallyMaterialize.storeAll_recordsAt m a.fresh os (supplied_fits m _ p os hops)
  have recAt := recordsAt_congr _ m' _ _ generated (by
    intro j _ hj
    simp only [List.length_map,hcount] at hj
    have ht : j<f.localBase := hj
    simp [m',Arena.initialized,cleared,show ¬a.frame.localBase≤j from Nat.not_le_of_lt ht])
  refine Input.of_disjoint f pub m' _ xs hfit.frameFit resident recAt
    (by simpa only [f,Arena.frame,List.length_map] using hcount) hc ?_ ?_ num lengths ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro q
    by_cases hq : f.localBase≤q ∧ q<f.localBase+a.dim
    · change a.frame.localBase≤q ∧ q<a.frame.localBase+a.dim at hq
      have zeroWord : m' q=0 := by simp [m',Arena.initialized,cleared,hq.1,hq.2]
      rw [zeroWord,Fin.val_zero,zero_add]
      have he := sums (q-a.frame.localBase) (by omega)
      change incrementAt a.frame.localBase q (os.map Operand.pair) < 2^w
      simpa only [Nat.add_sub_of_le hq.1] using he
    · have hz := increment_outside f.localBase a.dim q _ hc (by omega)
      rw [hz,Nat.add_zero]; exact (m' q).isLt
  · apply DiagonalTallyBits.words_congr m m' a.raw a.width xs bits lengths
    intro j _ hj
    rw [num] at hj
    exact a.initialized_before m os j (by omega)
  all_goals dsimp only [f,Arena.frame,separated]; first | omega | rw [Nat.mul_comm a.dim a.teams]; omega

/-- The output-bit frame is readable after the generated counters and decoded broadcast
have been written. -/
theorem Arena.finalFrame (a : Arena) (pub : Arg → Word w) (m : Memory w) (os : List Operand)
    (xs : List (List Bool)) (hfit : a.Fits w (pub 0).val)
    (hframe : serializeFrame pub m (a.bitFrame w) a.dim)
    (hi : Input a.frame pub (a.initialized m os) (os.map Operand.pair) xs) :
    serializeFrame pub (resultBank a.frame (os.map Operand.pair) xs (a.initialized m os)) (a.bitFrame w) a.dim := by
  have hdr := hfit.dir
  apply resultBank_serializeFrame a.frame (a.bitFrame w) pub _ _ xs hi
  · dsimp only [serializeFrame] at hframe ⊢
    repeat' rw [a.initialized_before m os _ (by omega)]
    exact hframe
  all_goals dsimp only [Arena.frame,separated]; omega

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeGroupWeightCheckedSchedule

/-! # Checked native group schedules and their exact aggregate load -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private theorem loads_sum (r : ℕ) (ws : ℕ → ℕ) (k : ℕ) :
    (∑ j, TeamNative.loads r ws k j) = ∑ i ∈ Finset.range k, ws i := by
  induction k with
  | zero => simp [TeamNative.loads]
  | succ k ih =>
    let j := TeamNative.owner r ws k
    let x := TeamNative.loads r ws k
    change (∑ i, Function.update x j (x j + ws k) i) = _
    rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase,
      Finset.sum_range_succ, ← ih]
    have h := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)
    change x j + ws k + ∑ u ∈ Finset.univ.erase j, x u = (∑ u, x u)+ws k
    omega

/-- The sum of the actual team-total words counts every group charge exactly once. -/
theorem ScheduleResult.aggregate {l : Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    (result : ScheduleResult l teams orig mem) :
    (∑ i ∈ Finset.range (teams.r+1), mem (teams.totals+i)) =
      ∑ i ∈ Finset.range l.groups, l.weight orig i := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [result.totals, loads_sum]

/-- Aggregate physical cost represented by the written team totals. -/
theorem ScheduleResult.aggregate_physical {l : Layout} {teams : TeamNative.Layout}
    {orig mem : ℕ → ℕ} {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups}
    {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
    {recv : A → Fin l.cells} {w : A → ℕ} (result : ScheduleResult l teams orig mem)
    (image : PhysicalImage l orig blocks b K h D label recv w) :
    TeamNative.unscale (∑ i ∈ Finset.range (teams.r+1), mem (teams.totals+i)) =
      ∑ s, jointCost blocks b K h D label recv w s := by
  rw [result.aggregate,← Fin.sum_univ_eq_sum_range,TeamNative.unscale,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  simpa [TeamNative.unscale, result.weights s.val s.isLt] using result.weight_physical image s

/-- The paper's physical aggregate and team bounds make the exact native
capacity predicates true on the output memory of an authentic schedule. -/
theorem ScheduleResult.passes_of_physical {l : Layout} {teams : TeamNative.Layout}
    {orig mem : ℕ → ℕ} {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups}
    {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
    {recv : A → Fin l.cells} {w : A → ℕ} (result : ScheduleResult l teams orig mem)
    (image : PhysicalImage l orig blocks b K h D label recv w) (X : ℕ)
    (caps : (∑ u, jointCost blocks b K h D label recv w u) ≤ ((X*(teams.r+1) : ℕ) : ℚ)/1024 ∧
      ∀ j : Fin (teams.r+1), TeamNative.unscale (mem (teams.totals+j.val)) ≤ (X : ℚ)/256) :
    (TeamBudget.Layout.mk (teams.r+1) X teams.totals).Passes mem := by
  rw [TeamBudget.Layout.passes_iff_rational]
  refine ⟨fun i hi => caps.2 ⟨i,hi⟩,?_⟩
  change TeamNative.unscale (∑ i ∈ Finset.range (teams.r+1), mem (teams.totals+i)) ≤ _
  rw [result.aggregate_physical image]
  simpa only [Nat.cast_mul] using caps.1

/-- Actual histogram and group assignment followed by the two independent capacity checks. -/
def checkedSchedule : Code := schedule.seq TeamBudget.check

/-- The native checks on the physical arrays agree with the mathematical group weights. -/
theorem ScheduleResult.passes_iff {l : Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    (result : ScheduleResult l teams orig mem) (X₀ : ℕ) :
    let budget : TeamBudget.Layout := ⟨teams.r+1,X₀,teams.totals⟩
    budget.Passes mem ↔
      (∀ j, TeamNative.loads teams.r (l.weight orig) l.groups j ≤ budget.teamLimit) ∧
        (∑ i ∈ Finset.range l.groups, l.weight orig i) ≤ budget.totalLimit := by
  dsimp only [TeamBudget.Layout.Passes, TeamBudget.Layout.prefix]
  rw [result.aggregate]
  apply and_congr_left
  intro _
  exact ⟨fun h j => result.totals j ▸ h j.val j.isLt, fun h i hi => result.totals ⟨i,hi⟩ ▸ h ⟨i,hi⟩⟩

/-- From the verified schedule execution, the physical capacity test returns
exactly when the computed allocation obeys the per-team and aggregate bounds. -/
theorem checked_test {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (teams : TeamNative.Layout) (s : Bank w) (m : Memory w) (X₀ : ℕ)
    (hs : BoundedRun pub macros schedule s m (ticks l+TeamNative.assignmentTicks teams)
      (fun z => ScheduleResult l teams (readings m) z.mem))
    (budget : TeamBudget.Layout) (hb : budget = ⟨teams.r+1,X₀,teams.totals⟩)
    (fields : budget.Fields (readings pub 0) (readings m)) (fit : budget.Fits (readings pub 0) w)
    (separate : ∀ f ∈ ([1,31,76] : List ℕ),
      (∀ i < l.groups, readings pub 0+f ≠ l.weights+i) ∧
      (∀ j : Fin (teams.r+1), readings pub 0+f ≠ teams.totals+j.val) ∧
      (∀ i < l.groups, readings pub 0+f ≠ teams.owners+i)) :
    TestRun pub macros checkedSchedule s m
      (ticks l+TeamNative.assignmentTicks teams+(TeamBudget.setup.slots+budget.teams*(TeamBudget.row.slots+1)+1))
      ((∀ j, TeamNative.loads teams.r (l.weight (readings m)) l.groups j ≤ budget.teamLimit) ∧
        (∑ i ∈ Finset.range l.groups, l.weight (readings m) i) ≤ budget.totalLimit)
      (fun z => ScheduleResult l teams (readings m) z.mem) := by
  subst budget
  let cap : TeamBudget.Layout := ⟨teams.r+1,X₀,teams.totals⟩
  let ok := (∀ j, TeamNative.loads teams.r (l.weight (readings m)) l.groups j ≤ cap.teamLimit) ∧
    (∑ i ∈ Finset.range l.groups, l.weight (readings m) i) ≤ cap.totalLimit
  have stage (u : Bank w) (mu : Memory w) (hr : ScheduleResult l teams (readings m) (readings mu)) :
      TestRun pub macros TeamBudget.check u mu
        (TeamBudget.setup.slots+cap.teams*(TeamBudget.row.slots+1)+1) ok
        (fun z => ScheduleResult l teams (readings m) z.mem) := by
    have keep (f : ℕ) (hf : f ∈ ([1,31,76] : List ℕ)) :
        readings mu (readings pub 0+f) = readings m (readings pub 0+f) :=
      hr.other _ (separate f hf).1 (separate f hf).2.1 (separate f hf).2.2
    have fs : cap.Fields (readings pub 0) (readings mu) :=
      ⟨(keep 1 (by decide)).trans fields.teams,
       (keep 31 (by decide)).trans fields.X₀,(keep 76 (by decide)).trans fields.totals⟩
    apply (TeamBudget.check_test pub macros cap u mu fs fit).mono le_rfl (hr.passes_iff X₀)
    intro z hz
    rw [hz]
    exact hr
  exact ((hs.asTest schedule_deterministic).seq stage).mono le_rfl (Iff.of_eq (true_and ok)) (fun _ h => h)

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamContractionGeneralLeaves

/-! # Signed contraction from a physical row dictionary with arbitrary finite leaf sets

The first public frame initiates traversal. A successful row provides the next frame on
the true shared links. This reconstructs the incoming frames even though arbitrary link
assignments, viewed independently of a successful leaf, need not encode valid frames.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSiteConsistency Wires TeamSite TeamSiteEvents TeamTapeHandoff TeamSiteTraversal
open scoped BigOperators Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0223 (elapsed)

variable {teams w p regs k a e m g : ℕ} {Q Γ : Type}

/-- Finite physical leaf sets indexed by the actual interior bits and the real processor. -/
abbrev SiteLeaves (teams regs w e : ℕ) :=
  (Edge teams regs w e (w+1) → Bool) → Fin teams → Finset (List Bool × Bool)

/-- Row recognition on a supplied decoded predecessor, with all register, sort and sign checks. -/
def LeafDictionary (M : Setup teams w p regs k a e) (leaves : SiteLeaves teams regs w e) : Prop :=
  ∀ links j incoming, Reads (edgeEquiv links).1 M.first j incoming → ∀ bits neg,
    (bits,neg) ∈ leaves links j ↔
      ∃ es out, EndpointRow M.program M.pub M.lib M.block M.limit M.cap incoming es out ∧
        Writes (edgeEquiv links).1 j out ∧ sorted M.width M.sorter M.input links j incoming es ∧
        bits = chunkBits es ∧ chunkSign (some false) es = some neg

private abbrev LeafTuple (leaves : SiteLeaves teams regs w e) :=
  Σ links, (j : Fin teams) → ↥(leaves links j)

variable (M : Setup teams w p regs k a e) (leaves : SiteLeaves teams regs w e)
variable (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (hlib : M.lib = macros lib fuel)
variable (bound : max 1 (fuel-1) ≤ M.privateClock) (law : LeafDictionary M leaves)

private theorem sign_get (z : M.NonzeroHistories) (j : Fin teams) :
    chunkSign (some false) (z.val.val.blocks j) = some ((chunkSign (some false) (z.val.val.blocks j)).getD false) := by
  have h := (rawWeight_ne_zero_iff z.val.val).mp z.property j
  cases eq : chunkSign (some false) (z.val.val.blocks j) with
  | none => simp [eq] at h
  | some b => rfl

/-- The unique script tuple of a nonzero history, reading its own register wires and signs. -/
private def spell (z : M.NonzeroHistories) : LeafTuple leaves :=
  ⟨z.val.val.links, fun j => ⟨(chunkBits (z.val.val.blocks j),(chunkSign (some false) (z.val.val.blocks j)).getD false),by
    obtain ⟨rows,last,frames,owners⟩ := (M.endpointChecks_iff_fuel z.val.val lib fuel hlib bound).mpr z.val.property
    let f := predecessor M.first z.val.val.frames j
    have both := frame_conditions (edgeEquiv z.val.val.links).1 M.first _ _ frames last j
    exact (law _ j f both.1 ..).mpr ⟨_,_,rows j,both.2,
      (sorted_iff_global M.width M.sorter M.input _ _ j f (elapsed M rows j)).mpr (owners j),rfl,sign_get M z j⟩⟩⟩

private theorem spell_injective : Function.Injective (spell M leaves lib fuel hlib bound law) := by
  intro x y eq
  apply Subtype.ext
  apply histories_unique_fuel M lib fuel hlib bound x.val y.val
  · exact congrArg Sigma.fst eq
  · intro j
    exact congrArg (fun z : LeafTuple leaves => (z.2 j).val.1) eq

private theorem spell_surjective : Function.Surjective (spell M leaves lib fuel hlib bound law) := by
  rintro ⟨links,tuple⟩
  let row (j : Fin teams) (f : Frame w regs) (es : List (TeamRAM.Event w)) (out : Frame w regs) :=
    EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
      sorted M.width M.sorter M.input links j f es ∧ chunkBits es = (tuple j).val.1 ∧
      chunkSign (some false) es = some (tuple j).val.2
  have find (j : Fin teams) (f : Frame w regs) (read : Reads (edgeEquiv links).1 M.first j f) :
      ∃ es out, row j f es out ∧ Writes (edgeEquiv links).1 j out := by
    obtain ⟨es,out,check,write,sort,bits,sign⟩ := (law links j f read ..).mp (tuple j).property
    exact ⟨es,out,⟨check,sort,bits.symm,sign⟩,write⟩
  obtain ⟨blocks,input,outs,frames,rows,last⟩ := collect (edgeEquiv links).1 M.first row find
  obtain rfl : input = predecessor M.first outs := (frameChecks_iff.mp frames).2
  let z : RawHistory teams regs w e := ⟨blocks,outs,links⟩
  have checks : M.EndpointChecks z := by
    refine ⟨fun j => (rows j).1,last,frames,fun j => ?_⟩
    exact (sorted_iff_global M.width M.sorter M.input links blocks j (predecessor M.first outs j)
      (elapsed M (fun j => (rows j).1) j)).mp (rows j).2.1
  have nz : z.weight ≠ 0 := (rawWeight_ne_zero_iff z).mpr (fun j => (rows j).2.2.2 ▸ rfl)
  let hist : M.NonzeroHistories := ⟨⟨z,(M.endpointChecks_iff_fuel z lib fuel hlib bound).mp checks⟩,nz⟩
  refine ⟨hist,congrArg (Sigma.mk links) (funext fun j => Subtype.ext (Prod.ext (rows j).2.2.1 ?_))⟩
  change (chunkSign (some false) (blocks j)).getD false = _
  rw [(rows j).2.2.2]
  rfl

include hlib bound law in
/-- The entire finite signed leaf contraction equals the native value on the true shared
memory. Only the row dictionary for a decoded predecessor is required of the physical leaves. -/
theorem nativeValue_of_leaf_dictionary :
    (∑ links, ∏ j, ∑ z : ↥(leaves links j), TeamTape.haltWeight true z.val.2) =
      nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  let weight (s : LeafTuple leaves) : ℤ := ∏ j, TeamTape.haltWeight true (s.2 j).val.2
  let bij : M.NonzeroHistories ≃ LeafTuple leaves := Equiv.ofBijective _
    ⟨spell_injective M leaves lib fuel hlib bound law,spell_surjective M leaves lib fuel hlib bound law⟩
  have wgt (z : M.NonzeroHistories) : weight (bij z) = z.val.val.weight := by
    rw [rawWeight_prod]
    apply Finset.prod_congr rfl
    intro j _
    change TeamTape.haltWeight true ((chunkSign (some false) (z.val.val.blocks j)).getD false) = _
    have h := sign_get M z j
    generalize eq : chunkSign (some false) (z.val.val.blocks j) = b at h ⊢
    rcases b with _ | (_ | _) <;> first | contradiction | rfl
  let := Fintype.ofFinite (NativePath M.machine M.limit.val M.cap.val M.privateClock)
  rw [nativeValue_nonzero]
  calc
    _ = ∑ s : LeafTuple leaves, weight s := by
      refine Eq.trans ?_ (Fintype.sum_sigma' (fun links tuple => weight ⟨links,tuple⟩)).symm
      exact Finset.sum_congr rfl fun links _ => Fintype.prod_sum (fun j (z : ↥(leaves links j)) =>
        TeamTape.haltWeight true z.val.2)
    _ = _ := by
      apply Fintype.sum_equiv (bij.symm.trans M.nonzeroEquiv)
      intro s
      exact ((congrArg weight (bij.apply_symm_apply s)).symm.trans (wgt (bij.symm s))).trans
        (M.rawEquivNative_weight (bij.symm s).val)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionDataColumns

/-! # Correspondence of the two native seven-column encodings -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory
open DiagonalResidueRAM (word word_val)
open Packing.Directory.ISA (encodeRows encodeRows_length)

variable {w : ℕ}

private theorem row_words (r : Row) : r.words.length = 7 := rfl

private theorem encodeRows_at (rows : List Row) (i : Fin rows.length) (j : Fin 7) :
    (encodeRows w rows)[i.val*7+j.val]? = some (word w ((rows[i.val]).words[j.val]'j.isLt)) := by
  induction rows with
  | nil => exact i.elim0
  | cons r rows ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add,encodeRows,List.flatMap_cons,List.getElem_cons_zero]
      rw [List.getElem?_append_left (by simpa only [List.length_map,row_words] using j.isLt),
        List.getElem?_eq_getElem (by simpa only [List.length_map,row_words] using j.isLt),
        List.getElem_map]
    · change (r.words.map (word w) ++ encodeRows w rows)[(k.val+1)*7+j.val]? = some _
      have atEnd : (r.words.map (word w)).length ≤ (k.val+1)*7+j.val := by rw [List.length_map,row_words]; omega
      rw [List.getElem?_append_right atEnd,List.length_map,row_words,
        show (k.val+1)*7+j.val-7 = k.val*7+j.val by omega]
      exact ih k

/-- A read from the true input published by the placement generator recovers the
seven original natural fields, at their true compacted row number. -/
theorem DataWriter.demandAt_published (m : Memory w) (frame base : ℕ) (rows : List Row)
    (before : frame+9 < base) (i : Fin rows.length)
    (fitted : ∀ x ∈ rows[i.val].words, x < 2^w) :
    demandAt (readings (Packing.Directory.ISA.publish m frame base rows)) (base+i.val*7) = rows[i.val] := by
  obtain ⟨_,read⟩ := Packing.Directory.ISA.publish_read m frame base rows before
  have atWord (j : Fin 7) : readings (Packing.Directory.ISA.publish m frame base rows)
      (base+i.val*7+j.val) = (rows[i.val]).words[j.val]'j.isLt := by
    have room : i.val*7+j.val < (encodeRows w rows).length := by rw [encodeRows_length]; have := i.isLt; have := j.isLt; omega
    have eq := encodeRows_at (w := w) rows i j
    rw [List.getElem?_eq_getElem room] at eq
    have h := read ⟨i.val*7+j.val,room⟩
    change (Packing.Directory.ISA.publish m frame base rows (base+i.val*7+j.val)).val = _
    rw [Nat.add_assoc, h]
    change ((encodeRows w rows)[i.val*7+j.val]'room).val = _
    exact (congrArg Fin.val (Option.some.inj eq)).trans (word_val _ _ (fitted _ (List.getElem_mem j.isLt)))
  exact congrArg₇_row (atWord 0) (atWord 1) (atWord 2) (atWord 3) (atWord 4) (atWord 5) (atWord 6)
where
  congrArg₇_row {a b c d e f g a' b' c' d' e' f' g' : ℕ}
      (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (he : e = e') (hf : f = f') (hg : g = g') :
      Row.mk a b c d e f g = Row.mk a' b' c' d' e' f' g' := by subst_vars; rfl

/-- Native scheduled rows have the destination columns used by `data_lastWrite`
whenever the public owner table encodes the fixed-stride bank allocation and the
shared-row appender retains the data prefix written by the native compiler. -/
theorem DataColumns.of_image {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ} {after : Memory w}
    (image : l.Image row before (readings after)) (al : l.Allocated w)
    (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → ℕ) (origin stride : ℕ)
    (emit : DataWriter.Layout) (m : Memory w) (count : (d.directory pp lp).length ≤ l.count)
    (owners : ∀ i : Fin (d.directory pp lp).length,
      let cell := (d.directory pp lp)[i.val].cell
      readings m (emit.owners+cell*2) = owner cell ∧
      readings m (emit.owners+cell*2+1) = origin+cell*stride)
    (recorded : ∀ i : Fin (d.directory pp lp).length, ∀ j : Fin 7,
      before (l.records+i.val*7+j.val) =
        (DataWriter.record emit (readings m) (d.directory pp lp)[i.val])[j.val]'j.isLt) :
    DataColumns (tableRange l after) d pp lp owner origin stride := by
  have fields (i : Fin (d.directory pp lp).length) :=
    DataWriter.range_fields image al (i.isLt.trans_le count) emit m (d.directory pp lp)[i.val] (recorded i)
  refine ⟨fun i => ?_,fun i => (fields i).2.2.1.trans (owners i).1,
    fun i => (fields i).2.2.2.1,fun i => ?_⟩
  · apply Fin.ext
    have bound := (tableRange l after i).kind.isLt
    rw [(fields i).1] at bound ⊢
    rw [Fin.val_one',Nat.mod_eq_of_lt bound]
  · rw [(fields i).2.2.2.2.2.2,(owners i).2]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterTransmissionHeader

/-! # Recovering the unique common header from the native startup copies -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP BurstRAM Diagonal.Layout RoutingISA Routing DiagonalResidueRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0194 (exists_partner)

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- An arbitrary return of the actual pre-scheduling header reader equates
the prefixes of every two incident physical blocks. -/
theorem incident_of_header_return (u : Fin (R+1)) (ib hb sb dst : ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w) (hw : 0 < w)
    (physical : (G.processorFields u pin ext ib hb sb).ContainsInput m)
    (frame : (G.transferFrame u L.header dst).At (readings pub) (readings m))
    (fit : (G.transferFrame u L.header dst).Fits w (pub 0).val)
    {es r' m'} (run : Runs pub mac readBroadcast r m es r' m') :
    ∀ b c : Block (R+1), Incident u b → Incident u c →
      (L.exteriorEquiv ext).broadcast b = (L.exteriorEquiv ext).broadcast c := by
  let f := G.transferFrame u L.header dst
  obtain ⟨ne,lt⟩ := f.partner_spec L.three
  let partner : Fin (R+1) := ⟨f.partner,lt⟩
  have hp : u ≠ partner := fun eq => ne (congrArg Fin.val eq.symm)
  have read (v : Fin (R+1)) (diff : u ≠ v) (i : Fin L.header) :
      readings m (f.addr v i.val) = ((L.exteriorEquiv ext).broadcast (blockOf u v diff) i).toNat :=
    G.read_message_header L u v diff pin ext ib hb sb m physical hw i
  have bits : f.ReferenceBits (readings m) := fun i hi => (read partner hp ⟨i,hi⟩).trans_lt (Bool.toNat_lt _)
  have ok := (readBroadcast_test f pub mac r m frame fit bits).sound run
  have each (v : Fin (R+1)) (diff : u ≠ v) (i : Fin L.header) :
      ((L.exteriorEquiv ext).broadcast (blockOf u v diff) i).toNat =
        ((L.exteriorEquiv ext).broadcast (blockOf u partner hp) i).toNat :=
    (read v diff i).symm.trans ((ok.1 v v.isLt (fun eq => diff (Fin.ext eq.symm)) i.val i.isLt).trans (read partner hp i))
  intro b c atB atC
  obtain ⟨v,hv,rfl⟩ := exists_partner atB
  obtain ⟨z,hz,rfl⟩ := exists_partner atC
  funext i
  exact (show Function.Injective Bool.toNat by decide) ((each v hv i).trans (each z hz i).symm)

/-- The observed header is the full physical prefix of a fixed unordered block. -/
def observed (L : WireLayout (R+1) r link) (ext : Exterior R r link → Bool) (fixed : Block (R+1)) : List Bool :=
  List.ofFn ((L.exteriorEquiv ext).broadcast fixed)

@[simp] theorem observed_length (L : WireLayout (R+1) r link) (ext : Exterior R r link → Bool) (fixed : Block (R+1)) :
    (observed L ext fixed).length = L.header := List.length_ofFn

/-- The observed list records the genuine broadcast function at the fixed block. -/
theorem observed_bits (L : WireLayout (R+1) r link) (ext : Exterior R r link → Bool) (fixed : Block (R+1)) :
    headerBits (observed L ext fixed) (observed_length ..) = (L.exteriorEquiv ext).broadcast fixed := by
  funext i
  simp only [headerBits,observed,List.getElem_ofFn]

/-- All returning native header copies store this one exact list in every team's
RAM, including the branch bit and every advertised coordinate. -/
theorem observed_of_returns (fixed : Block (R+1)) (ib hb sb dst : Fin (R+1) → ℕ)
    (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
    (regs : Fin (R+1) → Bank w) (m : Fin (R+1) → Memory w) (hw : 0 < w)
    (physical : ∀ u, (G.processorFields u pin ext (ib u) (hb u) (sb u)).ContainsInput (m u))
    (frame : ∀ u, (G.transferFrame u L.header (dst u)).At (readings (pub u)) (readings (m u)))
    (fit : ∀ u, (G.transferFrame u L.header (dst u)).Fits w (pub u 0).val)
    (z : ∀ u, Evaluator.Returns readBroadcast (pub u) (mac u) (regs u) (m u)) :
    LocalBroadcast (L.exteriorEquiv ext).broadcast ∧
      ∀ u, FlatAt (z u).val.2.2 (dst u) (observed L ext fixed) := by
  have all : LocalBroadcast (L.exteriorEquiv ext).broadcast := fun u =>
    incident_of_header_return u (ib u) (hb u) (sb u) (dst u) (pub u) (mac u) (regs u) (m u) hw
      (physical u) (frame u) (fit u) (z u).property
  refine ⟨all,?_⟩
  intro u
  obtain ⟨es,bank,mem,canon,_,_,_,read⟩ := native_copy L G u pin ext (observed L ext fixed) (observed_length ..)
    (fun k => (broadcast_eq all k fixed).trans (observed_bits ..).symm)
    (ib u) (hb u) (sb u) (dst u) (pub u) (mac u) (regs u) (m u) hw (physical u) (frame u) (fit u)
  have same := (canon.unique_of_deterministic (by decide) (z u).property).2.2
  exact same ▸ flatAt_of_values hw mem (dst u) (observed L ext fixed) read

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionAcrossHistory

/-! # Delivered words in returned native team histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- A successful native relay scan checks both legs of every actual nonlocal descriptor
bit. The quotient is computed from the prefix ordinal in the scheduler output. -/
theorem TableLayout.Image.checked_record {l : TableLayout} {row : ℕ → TableRow}
    {before after : ℕ → ℕ} (im : l.Image row before after) {hR : 2 < l.teams}
    {u z : Fin l.teams} (hd : u ≠ z) {i k : ℕ} (hi : i < l.count) (hk : k < (row i).width)
    (ends : (row i).first = u.val ∧ (row i).second = z.val ∨
      (row i).first = z.val ∧ (row i).second = u.val)
    (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (checked : let v := Routing.relay hR hd (after (l.ordinals+i)+k)
      RelayChecks l.teams (fun x y ↦ l.partnerLength row x v y) pub mem v) :
    let j := after (l.ordinals+i)+k
    RelayWordAgrees pub mem u (Routing.relay hR hd j) z (j/(l.teams-2)) := by
  let j := after (l.ordinals+i)+k
  have hj : j < Routing.demand (l.widthMatrix row) u z := im.recordBit_lt_demand hd hi hk ends
  let bit : Routing.Hop hR (l.widthMatrix row) u (Routing.relay hR hd j) :=
    ⟨z, ⟨j, by simp [Routing.pairBits, hd, hj]⟩⟩
  exact ((relayChecks_iff_hops l row hR _ pub mem).mp checked) u bit

end RoutingISA

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission

variable {R r t d link inner n w header : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool}
variable {ext : Exterior R r link → Bool} {width : Fin (R+1) → Fin (R+1) → ℕ}

/-- The physical peer and ordinal read by the handler on a receiver in register nine. -/
private theorem receiver_regs (b : Range w) (team : Word w) (j : ℕ) (fit : j < 2^w) :
    (b.bitBank team j 9).val = b.teamA.val ∧
    (b.bitBank team j 15).val + (b.bitBank team j 16).val = b.ordinal.val+j := by
  simp only [Range.bitBank, Function.update_self, Function.update_of_ne (by decide : (9 : Reg) ≠ 16),
    Function.update_of_ne (by decide : (15 : Reg) ≠ 16), Fin.val_ofNat, Nat.mod_eq_of_lt fit]
  exact ⟨rfl, rfl⟩

/-- The physical peer and ordinal read by the handler on a sender or shared receiver
in register ten. -/
private theorem sender_regs (a : Range w) (team : Word w) (j : ℕ) (fit : j < 2^w) :
    (a.bitBank team j 10).val = a.teamB.val ∧
    (a.bitBank team j 15).val + (a.bitBank team j 16).val = a.ordinal.val+j := by
  simp only [Range.bitBank, Function.update_self, Function.update_of_ne (by decide : (10 : Reg) ≠ 16),
    Function.update_of_ne (by decide : (15 : Reg) ≠ 16), Fin.val_ofNat, Nat.mod_eq_of_lt fit]
  exact ⟨rfl, rfl⟩

/-- The word in the returned remote consumer's final address equals the literal or
substituted pin word at the sender's original source address. The physical wire
equality follows from the relay test and shared exterior inputs. -/
theorem TransferBank.remote_data {u z : Fin (R+1)} (hd : u ≠ z)
    (sender receiver : TeamHistory w) {i j dst : ℕ}
    (row : i < sender.count) (slot : j < (sender.rows i).width.val)
    (sending : (sender.rows i).selected sender.team = some (some .sendData))
    (receiving : LastWrite receiver.rows receiver.team receiver.count i .receiveB j dst)
    (A : TransferBank G pin ext width w header u) (B : TransferBank G pin ext width w header z)
    (ap : A.pub = sender.pub) (am : A.mem = sender.before i)
    (bp : B.pub = receiver.pub)
    (bm : B.mem = bitMemory receiver.rows receiver.team receiver.pub receiver.initial receiver.bits i .receiveB j)
    (peerA : (sender.rows i).teamB.val = z.val) (peerB : (receiver.rows i).teamA.val = u.val)
    (ord : (sender.rows i).ordinal.val = (receiver.rows i).ordinal.val)
    {h : 2 < R+1} (bound : (sender.rows i).ordinal.val+j < Routing.demand width u z)
    (V : TransferBank G pin ext width w header (Routing.relay h hd ((sender.rows i).ordinal.val+j)))
    (checked : let k := (sender.rows i).ordinal.val+j
      RelayWordAgrees (readings V.pub) (readings V.mem) u (Routing.relay h hd k) z (k/(R+1-2))) :
    receiver.history.val.2.2 dst = sender.before i ((sender.rows i).source.val+j) := by
  have fit := slot.trans (sender.rows i).width.isLt
  have sa := sender_regs (sender.rows i) sender.team j fit
  have rb := receiver_regs (receiver.rows i) receiver.team j fit
  have wire := A.endpoint_eq hd B bound V checked 10 9 _ _ (sa.1.trans peerA) (rb.1.trans peerB)
    sa.2 (rb.2.trans (congrArg (·+j) ord.symm))
  rw [ap, am, bp, bm] at wire
  apply sender.remote_data receiver row slot sending receiving
  unfold TeamHistory.linkWord
  convert wire using 2
  rw [endpointNat_eq]
  simp only [Range.senderAddress, sa.1, sa.2]

/-- The two final consumer cells of a remote shared interval read the same physical
assignment after their relay has checked its two incident legs. -/
theorem TransferBank.remote_shared {u z : Fin (R+1)} (hd : u ≠ z)
    (left right : TeamHistory w) {i j a b : ℕ}
    (toA : LastWrite left.rows left.team left.count i .receiveA j a)
    (toB : LastWrite right.rows right.team right.count i .receiveB j b)
    (A : TransferBank G pin ext width w header u) (B : TransferBank G pin ext width w header z)
    (ap : A.pub = left.pub)
    (am : A.mem = bitMemory left.rows left.team left.pub left.initial left.bits i .receiveA j)
    (bp : B.pub = right.pub)
    (bm : B.mem = bitMemory right.rows right.team right.pub right.initial right.bits i .receiveB j)
    (peerA : (left.rows i).teamB.val = z.val) (peerB : (right.rows i).teamA.val = u.val)
    (ord : (left.rows i).ordinal.val = (right.rows i).ordinal.val)
    {h : 2 < R+1} (bound : (left.rows i).ordinal.val+j < Routing.demand width u z)
    (V : TransferBank G pin ext width w header (Routing.relay h hd ((left.rows i).ordinal.val+j)))
    (checked : let k := (left.rows i).ordinal.val+j
      RelayWordAgrees (readings V.pub) (readings V.mem) u (Routing.relay h hd k) z (k/(R+1-2))) :
    left.history.val.2.2 a = right.history.val.2.2 b := by
  have fit := toA.slot_lt.trans (left.rows i).width.isLt
  have sa := sender_regs (left.rows i) left.team j fit
  have rb := receiver_regs (right.rows i) right.team j fit
  have wire := A.endpoint_eq hd B bound V checked 10 9 _ _ (sa.1.trans peerA) (rb.1.trans peerB)
    sa.2 (rb.2.trans (congrArg (·+j) ord.symm))
  rw [ap, am, bp, bm] at wire
  exact left.remote_shared right toA toB wire

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeRoute

/-! # All four native routing stages, including every locally guessed slot

The finite word program constructs its own scheduling tables, checks actual relay and
padding bits, then transmits the ranges. The complete path family retains the local
choice string, exact destination writes and its charged cost.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM Transmission Finset
open scoped BigOperators Classical

variable {w : ℕ}

/-- The deterministic table construction and both incident physical tests. -/
def routeBeforeTransmit : Code := .seq scheduleTable (.seq checkPadding checkRelays)

private theorem route_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt} :
    Runs pub mac route s m es t mt ↔ Runs pub mac (.seq routeBeforeTransmit transmitRanges) s m es t mt :=
  Runs.block_append_iff (a := [scheduleTable,checkPadding,checkRelays]) (b := [transmitRanges])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

private noncomputable def joinRoute {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m pre t mt}
    (setup : Runs pub mac routeBeforeTransmit s m pre t mt) :
    TableReturn pub mac t mt ≃ Returns route pub mac s m := by
  let f (p : TableReturn pub mac t mt) : Returns route pub mac s m :=
    ⟨(pre++p.val.1,p.val.2),route_iff.mpr (setup.seq p.property)⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b eq
    have same : (pre++a.val.1,a.val.2) = (pre++b.val.1,b.val.2) := congrArg Subtype.val eq
    obtain ⟨head,tail⟩ := Prod.mk.inj same
    exact Subtype.ext (Prod.ext (List.append_cancel_left head) tail)
  · rintro ⟨⟨es,z,mz⟩,r⟩
    obtain ⟨u,mu,hs,fs,rfl,first,rest⟩ := Runs.seq_iff.mp (route_iff.mp r)
    obtain ⟨rfl,rfl,rfl⟩ := setup.unique_of_deterministic (by decide) first
    exact ⟨⟨(fs,z,mz),rest⟩,rfl⟩

/-- Resource conditions on the actual decoded rows after scheduling. All destinations
are allocated beyond the scheduling arrays, and each sent range fits its source. -/
structure RouteRanges (l : TableLayout) (pub : Arg → Word w) (m : Memory w) : Prop where
  /-- The actually selected role writes only to a fitted destination beyond the ordinal array. -/
  destinations : ∀ i < l.count, let r := tableRange l m i
    let self := directoryFrame pub m 0
    ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
      l.ordinals+l.count ≤ (r.bank self d).val ∧ (r.bank self d).val+r.width.val ≤ 2^w
  /-- Source ranges fit their native word addresses. -/
  sources : ∀ i < l.count, let r := tableRange l m i
    r.selected (directoryFrame pub m 0) = some (some .sendData) → r.source.val+r.width.val ≤ 2^w

/-- The two actual checks on the resulting public routing image. -/
def routingChecks (l : TableLayout) (row : ℕ → TableRow) (f : BroadcastFrame) (pub : Arg → Word w)
    (fit : f.Fits w (pub 0).val) (teams : f.teams = l.teams) (m : Memory w) : Prop :=
  (∀ v : Fin f.teams, v.val ≠ f.team →
    f.ZeroFrom (readings m) (f.usedPrefix fit (tableWidth l row teams) v) v) ∧
    RelayChecks l.teams (fun x y => l.partnerLength row x f.team y) (readings pub) (readings m) f.team

/-- Complete route cost outside the transmission scan. The latter charges only incident
bits in addition to the row loop. -/
def routeSetupBudget (l : TableLayout) (row : ℕ → TableRow) (f : BroadcastFrame) : ℕ :=
  256*((l.teams+1)^3+l.count+1) +
    (f.linkCheckTicks (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots +
      relayCheckCost l.teams (fun x y => l.partnerLength row x f.team y))

/-- End-to-end native routing on the true pre-scheduler memory. The word-level image is
computed by the real scheduler. Failure of either physical validation leaves no returns.
On a valid image there is one real complete return per passing sender/slot word, with
its exact decoded memory and its positive chronological contribution. -/
theorem route_image_returns (l : TableLayout) (row : ℕ → TableRow) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (al : l.Allocated w) (ordered : l.Ordered) (rowsFit : l.RowsFit w row)
    (hf : (pub 0).val = l.frame) (loaded : l.frameFields (readings m)) (initial : l.recordsMatch row (readings m))
    (f : BroadcastFrame) (im : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (teams : f.teams = l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity) :
    ∃ es t mt, Runs pub mac scheduleTable s m es t mt ∧ l.Image row (readings m) (readings mt) ∧
      (¬ routingChecks l row f pub fit teams mt → IsEmpty (Returns route pub mac s m)) ∧
      (routingChecks l row f pub fit teams mt → RouteRanges l pub mt →
        let rows := tableRange l mt
        let team := directoryFrame pub mt 0
        ∃ E : SenderWords rows pub mt ≃ Returns route pub mac s m, ∀ b,
          (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val ∧
          (E b).val.2.2 = tableMemory rows team pub mt (decodeChoices rows team (List.ofFn b.val)) l.count ∧
          traceCost (E b).val.1 ≤ routeSetupBudget l row f + 256*(1+l.count+∑ i ∈ range l.count, (rows i).incident team) ∧
          ∀ e ∈ (E b).val.1, e.sign = .plus) := by
  obtain ⟨es,t,mt,pre,ct,_,image⟩ := scheduleTable_image pub mac s m l row al rowsFit hf loaded initial
  change l.Image row (readings m) (readings mt) at image
  have check := route_checks pub mac t mt image al ordered rowsFit hf loaded f im fit teams capacity
  refine ⟨es,t,mt,pre,image,?_,?_⟩
  · intro bad
    constructor
    rintro ⟨⟨gs,q,mq⟩,r⟩
    obtain ⟨_,_,_,_,_,setup,_⟩ := Runs.seq_iff.mp (route_iff.mp r)
    obtain ⟨_,_,_,_,_,sched,checks⟩ := Runs.seq_iff.mp setup
    obtain ⟨_,rfl,rfl⟩ := pre.unique_of_deterministic (by decide) sched
    exact bad (check.sound checks).2
  · intro passed ranges rows team
    obtain ⟨gs,q,checked,cost⟩ := check.complete passed
    have done : Runs pub mac routeBeforeTransmit s m (es++gs) q mt := pre.seq checked
    obtain ⟨E,effects⟩ := image_sender_equiv image al rowsFit initial pub mac q hf loaded f
      (image.broadcast_of_ordered ordered hf im) fit teams capacity
      (fun i hi => Range.directorySeparated_of_ordered ordered _ _ (ranges.destinations i hi))
      (fun i hi => teams ▸ Range.scheduleSeparated_of_ordered image ordered pub hf loaded _ _ (ranges.destinations i hi))
      ranges.sources
    refine ⟨E.trans (joinRoute done),?_⟩
    intro b
    obtain ⟨hb,hm,hc,hp⟩ := effects b
    have eq : ((E.trans (joinRoute done)) b).val = ((es++gs)++(E b).val.1,(E b).val.2) := rfl
    have no : (es++gs).flatMap TeamRAM.Event.choices = [] := Pins.noChoices done (by decide)
    have pos := done.positive (by decide)
    rw [eq]
    refine ⟨?_,hm,?_,fun e he => (List.mem_append.mp he).elim (pos e) (hp e)⟩
    · change ((es++gs)++(E b).val.1).flatMap TeamRAM.Event.choices = _
      rw [List.flatMap_append,no,List.nil_append,hb]
    change traceCost ((es++gs)++(E b).val.1) ≤ _
    rw [Transmission.cost_append,Transmission.cost_append]
    exact Nat.add_le_add (Nat.add_le_add ct cost) hc

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalGreedyTally

/-! # Native greedy ownership in the tagged path expansion

The owner of each symbol is computed from the actual selected cut, its crossing
lists, incoming deliveries and raw padded slots. Thus two selector tuples can
give different team allocations in the same polynomial path sum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries MvPolynomial
open scoped Classical

variable {n d blocks b h K s B D r : ℕ} {Cell A : Type*} [Fintype A]

/-- The integral weight word charged to the group entering the first-minimum schedule.
Addresses outside the group list have zero weight. -/
def declarationWeight (blocks b K h : ℕ) (decl : LengthDeclaration n d)
    (label : Cell → Label (n+1) d) (recv : A → Cell) (dataWidth : A → ℕ) (k : ℕ) : ℕ :=
  if hk : k < d then TeamNative.scaledWeight (incidentWidth blocks K h decl ⟨k,hk⟩)
    (incomingWidth label recv dataWidth decl.1 ⟨k,hk⟩) (groupRaw (blocks*(h*b)) decl.1 ⟨k,hk⟩)
  else 0

/-- Group ownership in the physical schedule generated from the unique passing declaration. -/
def greedyOwner (r b s : ℕ) (label : Cell → Label (n+1) d) (recv : A → Cell) (dataWidth : A → ℕ)
    (select : Packet n d blocks → Selector n K h) (g : Fin d) : Fin (r+1) :=
  let i := chosen b s select
  let decl : LengthDeclaration n d := (i,subtotals itemRow (crossCount b s select) i)
  TeamNative.owner r (declarationWeight blocks b K h decl label recv dataWidth) g.val

private theorem loads_congr (r k : ℕ) (f g : ℕ → ℕ) (he : ∀ j < k, f j = g j) :
    TeamNative.loads r f k = TeamNative.loads r g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [TeamNative.loads,ih (fun j hj => he j (by omega)),he k (by omega)]

/-- The owner RAM word written by the native group-weight program equals the physical
least-loaded team for this very selector tuple. -/
theorem greedyOwner_stored {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    (result : GroupWeights.ScheduleResult l teams orig mem)
    {decl : LengthDeclaration n l.groups} (select : Packet n l.groups blocks → Selector n K h)
    (pass : passesLengths b s select decl) (label : Fin l.cells → Label (n+1) l.groups)
    (recv : A → Fin l.cells) (dataWidth : A → ℕ)
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv dataWidth)
    (g : Fin l.groups) :
    mem (teams.owners+g.val) = (greedyOwner teams.r b s label recv dataWidth select g).val := by
  obtain rfl := (passesLengths_iff _ _ _ _).mp pass
  rw [result.owners g g.isLt]
  unfold greedyOwner TeamNative.owner
  apply congrArg Fin.val
  apply congrArg firstMinimum
  apply loads_congr
  intro j hj
  have hk : j < l.groups := hj.trans g.isLt
  exact (image.weight_eq ⟨j,hk⟩).trans (by simp [declarationWeight,hk])

section Network
variable {P : Type*} {bits : P → ℕ} {C : Type} [Fintype C] [DecidableEq C]
variable {Param Gadget E : Type*} [Fintype Param] [Fintype Gadget] [Field E]

set_option synthInstance.maxSize 768 in
/-- The mean-balanced physical placement and the path's own native greedy team assignment
give the original network value as the sum of the realized team tallies. -/
theorem value_eq_greedy_tallied_paths {m : ℕ} (N : Network D P bits) (cell : N.Site → C)
    (recv : A → C) (dataWidth : A → ℕ) (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List C) (nodup : cs.Nodup) (cover : cs.toFinset = Finset.univ) (hd : 0 < d) (hb : 0 < h*b)
    {W : ℝ} {M : ℕ} (budget : PackedLabelBudget N cell recv dataWidth W M (d^(n+1)))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : TableEntry n b h K s → Gadget) (values : Gadget → E) (valid : ValidTables (values ∘ pos))
    (words : PowerWords (Fin (r+1)) Param Gadget B N tags) :
    let slot := meanPackedEmbedding N cell recv dataWidth ord cs nodup cover n d hd hb budget
    let label := meanPackedLabel N cell recv dataWidth cs n d hd
    let record := pathTag N cell slot tags x (fun _ => pos)
    let tally (a : Path N cell n d (blocksFor W (h*b) (d^(n+1))) b h K s) :=
      pathTally slot tags x (fun _ => pos) words label (greedyOwner r b s label recv dataWidth a.2.2.2.1) a
    N.value (fun v e p => interpret values (tags v e p)) x =
      ∑ a ∈ Finset.univ.filter (fun a => record a ≠ 0), monomial (tally a).exponents ((tally a).coefficient values) := by
  intro slot label record tally
  rw [value_eq_physical_paths N cell slot tags x (fun _ => pos) values (fun _ => valid),Finset.sum_filter]
  refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) ?_
  intro a _
  by_cases hz : record a = 0
  · simp only [hz,ne_self_iff_false,ite_false]
    exact congrArg (interpret values) hz
  · rw [ite_eq_left hz]
    exact interpret_path_tally slot tags x (fun _ => pos) words label
      (greedyOwner r b s label recv dataWidth a.2.2.2.1) values a hz

end Network
end Cube.Physical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamRowCoverage

/-! # Coverage of the actual endpoint roles by the distributed row traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical

/-- Every ordered view occurs at exactly its actual owner team and ordinal. -/
def visitEquiv {d : ℕ} {Team : Type*} (owner : Fin d → Team) :
    (Σ team : Team, {q : Fin (d*d) // owner (pairAt d q).1 = team}) ≃ Fin d × Fin d where
  toFun a := pairAt d a.2.val
  invFun p := ⟨owner p.1,finProdFinEquiv p,by simp [pairAt]⟩
  left_inv a := by
    obtain ⟨t,⟨q,hq⟩⟩ := a
    subst t
    simp [pairAt]
    exact Subtype.ext (finProdFinEquiv.apply_symm_apply q)
  right_inv p := by simp [pairAt]

/-- A co-owned strict pair still has two different physical endpoint visits. -/
theorem swapped_ordinals_ne {d : ℕ} {u v : Fin d} (huv : u ≠ v) :
    finProdFinEquiv (u,v) ≠ finProdFinEquiv (v,u) := by
  intro eqn
  exact huv (congrArg Prod.fst (finProdFinEquiv.injective eqn))

/-- Acceptance of every incident row at every physical team checks all unordered
rows, including repeated symbols. The global minimum check then forces the
unique declaration. -/
theorem rows_and_minimum_iff {n d blocks K h : ℕ} {Team : Type*} (owner : Fin d → Team)
    (b s : ℕ) (select : Packet n d blocks → Selector n K h) (D : LengthDeclaration n d) :
    ((∀ team (q : Fin (d*d)), owner (pairAt d q).1 = team →
        ∀ j, D.2 (Sym2.mk (pairAt d q).1 (pairAt d q).2) j =
          subtotals itemRow (crossCount b s select) D.1 (Sym2.mk (pairAt d q).1 (pairAt d q).2) j) ∧
      D.1 = firstMinimum (fun j => ∑ r, D.2 r j)) ↔ passesLengths b s select D := by
  change (_ ∧ _) ↔ (∀ r j, D.2 r j = subtotals _ _ D.1 r j) ∧ _
  apply and_congr_left
  intro _
  constructor
  · intro checks row
    induction row using Sym2.inductionOn with
    | _ u v =>
      have check := checks (owner u) (finProdFinEquiv (u,v)) (by simp [pairAt])
      simpa [pairAt] using check
  · exact fun all _ q _ => all _

/-- The checked rows and the native minimum pin both the cut index and every
length entry to the values obtained from the recovered packet selectors. -/
theorem rows_force_declaration {n d blocks K h : ℕ} {Team : Type*} (owner : Fin d → Team)
    (b s : ℕ) (select : Packet n d blocks → Selector n K h) (D : LengthDeclaration n d)
    (rows : ∀ team (q : Fin (d*d)), owner (pairAt d q).1 = team →
      ∀ j, D.2 (Sym2.mk (pairAt d q).1 (pairAt d q).2) j =
        subtotals itemRow (crossCount b s select) D.1 (Sym2.mk (pairAt d q).1 (pairAt d q).2) j)
    (least : D.1 = firstMinimum (fun j => ∑ r, D.2 r j)) :
    D = (chosen b s select,subtotals itemRow (crossCount b s select) (chosen b s select)) :=
  (passesLengths_iff b s select D).mp ((rows_and_minimum_iff owner b s select D).mp ⟨rows,least⟩)

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end
