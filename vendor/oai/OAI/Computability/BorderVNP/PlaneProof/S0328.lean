module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0317
public import OAI.Computability.BorderVNP.PlaneProof.S0264
public import OAI.Computability.BorderVNP.PlaneProof.S0275
public import OAI.Computability.BorderVNP.PlaneProof.S0238
public import OAI.Computability.BorderVNP.PlaneProof.S0286
public import OAI.Computability.BorderVNP.PlaneProof.S0252
public import OAI.Computability.BorderVNP.PlaneProof.S0168

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeScatterSinglePrepared

/-! # Feeding native singleton trials from their ordered row interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.SingleRowData

open RoutingISA Physical Physical.Owned VPVNP.BurstRAM

variable {w n d blocks width : ℕ} (D : SingleRowData n d (blocks*width))

/-- Total label-indexed input for the singleton row machine obtained from an
assignment on the genuine singleton slots. Only pairs with an equal coordinate
reach a singleton visit. -/
def extendSlots (single : SingleSlot n d blocks width → Bool) (uv : Label (n+1) d × Label (n+1) d)
    (j : Fin (blocks*width)) : Bool :=
  if h : ¬∀ i, uv.1 i ≠ uv.2 i then single (⟨uv,h⟩,j) else false

/-- Restricting the extended bits to a physical singleton recovers its exact input word. -/
theorem extendSlots_apply (single : SingleSlot n d blocks width → Bool) (z : SingleSlot n d blocks width) :
    extendSlots single z.1.val z.2 = single z := by
  simp only [extendSlots,dite_eq_left z.1.property]

/-- The prescribed bit of one genuine singleton slot. -/
def slotBit (z : SingleSlot n d blocks width) : Bool := D.value z.1.val z.2

/-- The crossing words consumed by this trial. Diagonal bits are private. -/
def trialWords (t : Fin (singlePairTrials n d)) : List Bool :=
  if D.selected t ∧ D.left ≠ D.right then D.bits t else []

/-- The ordered singleton words actually copied by this row, empty on the diagonal. -/
def crossingWords := if D.left = D.right then [] else (singleVisits blocks width D.axis D.left D.right).map D.slotBit

/-- Filtering one trial's slot offsets emits precisely the selected singleton bits. -/
theorem candidate_bits (t : Fin (singlePairTrials n d)) :
    (((List.finRange (blocks*width)).filterMap (singleTrial D.axis D.left D.right t)).map D.slotBit) =
      if D.selected t then D.bits t else [] := by
  by_cases ok : D.selected t
  · rw [ite_eq_left ok]
    let f := fun j : Fin (blocks*width) => (singleOrderedEquiv blocks width D.axis D.left D.right (⟨t,ok⟩,j)).val
    have eq := (List.filterMap_eq_map_iff_forall_eq_some (f := singleTrial D.axis D.left D.right t)
      (g := f) (l := List.finRange (blocks*width))).mpr (fun j _ => by simp only [singleTrial,dite_eq_left ok]; rfl)
    rw [eq,List.map_map,bits,List.ofFn_eq_map]
    rfl
  · have skipped : (List.finRange (blocks*width)).filterMap (singleTrial D.axis D.left D.right t) = ([] : List (SingleSlot n d blocks width)) :=
      List.filterMap_eq_nil_iff.mpr (fun _ _ => by simp only [singleTrial,dite_eq_right ok])
    rw [ite_eq_right ok,skipped,List.map_nil]

private theorem all_words : (List.finRange (singlePairTrials n d)).flatMap D.trialWords = D.crossingWords := by
  by_cases eq : D.left = D.right
  · simp [crossingWords,eq,trialWords]
  · rw [crossingWords,ite_eq_right eq,singleVisits,List.map_flatMap]
    apply List.flatMap_congr
    intro t _
    rw [D.candidate_bits]
    by_cases yes : D.selected t
    · rw [trialWords,ite_eq_left ⟨yes,eq⟩,ite_eq_left yes]
    · rw [trialWords,ite_eq_right (fun h => yes h.1),ite_eq_right yes]

/-- The native cursor counts exactly the preceding accepted off-diagonal bit intervals. -/
theorem before_cursor (m : Memory w) (k : ℕ) (hk : k ≤ singlePairTrials n d) :
    (D.before m k).1 = D.crossing+(trialPrefix D.trialWords k).length := by
  induction k with
  | zero => simp [before,trialPrefix]
  | succ k ih =>
    let t : Fin (singlePairTrials n d) := ⟨k,hk⟩
    have tv : t.val = k := rfl
    have prev := ih (by omega)
    rw [trialPrefix_step _ t]
    by_cases ok : D.selected t
    · rw [D.before_visit m t ok]
      by_cases eq : D.left=D.right
      · have skip : ¬ (D.selected t ∧ D.left ≠ D.right) := fun h => h.2 eq
        simp only [crossWords,ite_eq_left eq,trialWords,ite_eq_right skip,List.append_nil,Nat.add_zero,tv,prev]
      · have go : D.selected t ∧ D.left ≠ D.right := ⟨ok,eq⟩
        simp only [crossWords,ite_eq_right eq,trialWords,ite_eq_left go,List.length_append,bits,List.length_ofFn,tv,prev,Nat.add_assoc]
    · rw [D.before_skip m t ok]
      simpa only [trialWords,ok,false_and,ite_false,List.append_nil] using prev

/-- At the row boundary the cursor has consumed the complete ordered singleton list. -/
theorem final_cursor (m : Memory w) : (D.before m (singlePairTrials n d)).1 = D.crossing+D.crossingWords.length := by
  simpa only [trialPrefix_full,all_words] using D.before_cursor m _ le_rfl

private theorem single_streams (same : Bool) (bs : List Bool) :
    (singlePositions same bs).filterMap Position.selectorBit = [] ∧
      (singlePositions same bs).filterMap Position.crossBit = if same then [] else bs := by
  cases same <;> induction bs with
    | nil => simp [singlePositions]
    | cons x xs ih => simp_all [singlePositions,List.filterMap_cons,Position.selectorBit,Position.crossBit]

/-- An ordered shared interval and separated singleton banks prepare all native
trials. The diagonal needs only destination separation because its bits are private. -/
theorem preparedRow_of_streams (src : Set ℕ) (m : Memory w) (stream : Resident src m D.crossing D.crossingWords)
    (dest : ∀ (t : Fin (singlePairTrials n d)), D.selected t → ∀ j < blocks*width,
      D.address t+j ∉ src ∧ D.address t+j < 2^w) : D.PreparedRow src m := by
  rw [← D.all_words] at stream
  intro t ok
  let c : Cursor := ⟨D.selector,(D.before m t.val).1,D.address t⟩
  have ss := single_streams (decide (D.left=D.right)) (D.bits t)
  have sel : Resident src m c.selector ((D.positions t).filterMap Position.selectorBit) :=
    ss.1 ▸ Resident.nil src m c.selector
  have eq : (D.positions t).filterMap Position.crossBit = D.trialWords t := by
    rw [positions,ss.2]
    by_cases he : D.left=D.right <;> simp [trialWords,he,ok]
  have cr : Resident src m c.crossing ((D.positions t).filterMap Position.crossBit) := by
    change Resident src m (D.before m t.val).1 _
    rw [eq,D.before_cursor m t.val t.isLt.le]
    exact Resident.atTrial D.trialWords t stream
  exact prepared_of_streams src (D.positions t) c m sel.bits cr.bits sel.addresses cr.addresses
    (fun j hj => dest t ok j (by simpa only [positions,singlePositions,List.length_map,bits,List.length_ofFn] using hj))

end Cube.Scatter.SingleRowData

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamScatterRowClock

/-! # Team clock for the actual native packet and singleton scatter loops -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical Physical.Owned Finset

variable {n d : ℕ}

/-- Exact packet-row tick allowance from `PacketRowData.scatterRow_run`. -/
def packetTicks (n d blocks b h K s : ℕ) :=
  (∑ t : Fin (packetTrials n d blocks), (6*n+22 +
    if packetTrialValid t then Scatter.ownedPacketCost n b h K s else 1)) + 1

/-- Exact ordered singleton-row tick allowance from `SingleRowData.scatterRow_run`. -/
def singleTicks (blocks width : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  (∑ t : Fin (singlePairTrials n d), (6*n+20 + if singleTrialValid i u v t then
    Scatter.startSingle.slots+5*(blocks*width)+2 else 1)) + 1

/-- One owned role in an unordered row. A strict row scatters its packet
sides and both orientations of its singleton intervals. -/
def scatterRoleTicks (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  if u = v then singleTicks blocks (h*b) i u v else
    packetTicks n d blocks b h K s + singleTicks blocks (h*b) i u v + singleTicks blocks (h*b) i v u

/-- Coefficient on the fixed-cost trial preparation in an owned row. -/
def scatterProbe (n : ℕ) := 2*(6*n+22+Scatter.startSingle.slots)+3

/-- Work factor for a raw packet wire or an actual singleton bit. -/
def scatterBit (n b h K s : ℕ) := max (4^n*(6*n+23+Scatter.ownedPacketCost n b h K s)) 5

private theorem packetCount_strict (blocks : ℕ) (i : Fin (n+1)) (sym : Symbols d) :
    packetCount blocks i sym.val.1 sym.val.2 =
      Fintype.card {p : Packet n d blocks // p.1.1 i = sym} :=
  Fintype.card_congr (Equiv.subtypeEquivRight fun _ => packet_itemRow_eq_iff (width := 0) i sym _)

/-- Padded candidate work in a strict packet row is proportional to its physical packet count. -/
theorem packetTicks_le (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) (hne : u ≠ v) :
    packetTicks n d blocks b h K s ≤
      scatterBit n b h K s * packetCount blocks i u v + 1 := by
  let C := 6*n+23+Scatter.ownedPacketCost n b h K s
  have count : packetTrials n d blocks ≤ 4^n * packetCount blocks i u v := by
    rcases lt_or_gt_of_ne hne with huv | hvu
    · let sym : Symbols d := ⟨(u,v),huv⟩
      rw [packetCount_strict blocks i sym]
      exact packetTrials_le_four_pow_card i sym
    · let sym : Symbols d := ⟨(v,u),hvu⟩
      have swap : packetCount blocks i u v = packetCount blocks i v u := by
        unfold packetCount
        rw [show Sym2.mk u v = Sym2.mk v u from Sym2.eq_swap]
      rw [swap,packetCount_strict blocks i sym]
      exact packetTrials_le_four_pow_card i sym
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _ : Fin (packetTrials n d blocks), C := sum_le_sum fun t _ => by dsimp [C]; split <;> omega
    _ = packetTrials n d blocks*C := by simp
    _ ≤ (4^n*packetCount blocks i u v)*C := Nat.mul_le_mul_right _ count
    _ = (4^n*C)*packetCount blocks i u v := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (le_max_left ..)

private def singleProbe (n : ℕ) := 6*n+22+Scatter.startSingle.slots

/-- Only the valid ordered singleton families consume any per-bit ticks. -/
theorem singleTicks_le_trials (blocks width : ℕ) (i : Fin (n+1)) (u v : Fin d) :
    singleTicks blocks width i u v ≤ (6*n+22+Scatter.startSingle.slots)*(d^n)^2 +
      5*Fintype.card (SingleScan blocks width i u v) + 1 := by
  let good := singleTrialValid i u v
  have bits : (∑ t : Fin (singlePairTrials n d), if good t then 5*(blocks*width) else 0) =
      5*Fintype.card (SingleScan blocks width i u v) := by
    rw [← sum_filter, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype]
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,good]
    ring
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ t : Fin (singlePairTrials n d), (singleProbe n + if good t then 5*(blocks*width) else 0) :=
      sum_le_sum fun t _ => by
        by_cases h : good t <;> simp [singleProbe,show good t = singleTrialValid i u v t from rfl] at h ⊢ <;> simp [h] <;> omega
    _ = singleProbe n * singlePairTrials n d + 5*Fintype.card (SingleScan blocks width i u v) := by
      rw [sum_add_distrib,bits]; simp [Nat.mul_comm]
    _ = _ := by rw [pow_two]; rfl

/-- Concrete row callbacks used by the scatter code satisfy the generic physical-row budget. -/
theorem scatterRoleTicks_le_trials (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) (positive : 0 < h*b) :
    scatterRoleTicks blocks b h K s i u v ≤
      scatterProbe n*(d^n)^2 + scatterBit n b h K s*rowRaw blocks (h*b) i u v := by
  let Z := (d^n)^2
  let C := scatterBit n b h K s
  let B := singleProbe n
  have zpos : 1 ≤ Z := pow_pos (pow_pos (Nat.zero_lt_of_lt u.isLt) _) _
  have cb : 5 ≤ C := le_max_right ..
  have pw : 0 < 2^n*(h*b) := Nat.mul_pos (pow_pos (by decide) _) positive
  let count := packetCount blocks i u v
  have wire := Nat.le_mul_of_pos_right count pw
  have cover := Nat.mul_le_mul_left C wire
  have probeEq : scatterProbe n*Z = 2*(B*Z)+3*Z := by dsimp [scatterProbe,B,singleProbe]; ring
  have h1 := singleTicks_le_trials blocks (h*b) i u v
  change singleTicks blocks (h*b) i u v ≤ B*Z+5*Fintype.card (SingleScan blocks (h*b) i u v)+1 at h1
  by_cases diag : u = v
  · subst v
    have hd : Fintype.card (SingleScan blocks (h*b) i u u) = singleCount blocks (h*b) i u u :=
      Fintype.card_congr (singleDiagRowEquiv blocks (h*b) i u)
    rw [hd] at h1
    have bits := Nat.mul_le_mul_right (singleCount blocks (h*b) i u u) cb
    simp only [scatterRoleTicks,ite_true,rowRaw,Nat.mul_add]
    change _ ≤ scatterProbe n*Z + (C*(_*_) + C*_)
    rw [probeEq]
    omega
  · have h2 := singleTicks_le_trials blocks (h*b) i v u
    change singleTicks blocks (h*b) i v u ≤ B*Z+5*Fintype.card (SingleScan blocks (h*b) i v u)+1 at h2
    have hc : Fintype.card (SingleScan blocks (h*b) i u v) + Fintype.card (SingleScan blocks (h*b) i v u) =
        singleCount blocks (h*b) i u v := by
      rw [← Fintype.card_sum]
      exact Fintype.card_congr (singleStrictRowEquiv blocks (h*b) i u v diag)
    have bits : 5*Fintype.card (SingleScan blocks (h*b) i u v) + 5*Fintype.card (SingleScan blocks (h*b) i v u) ≤
        C*singleCount blocks (h*b) i u v := by
      rw [← Nat.mul_add,hc]
      exact Nat.mul_le_mul_right _ cb
    have pack := packetTicks_le blocks b h K s i u v diag
    change packetTicks n d blocks b h K s ≤ C*count+1 at pack
    simp only [scatterRoleTicks,diag,ite_false,rowRaw,Nat.mul_add]
    change _ ≤ scatterProbe n*Z + (C*(count*_) + C*_)
    rw [probeEq]
    omega

/-- The full-label preparation bound follows from the smaller exact two-tail bound. -/
theorem scatterRoleTicks_le (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) (positive : 0 < h*b) :
    scatterRoleTicks blocks b h K s i u v ≤
      scatterProbe n*(d^(n+1))^2 + scatterBit n b h K s*rowRaw blocks (h*b) i u v := by
  have hd : d^n ≤ d^(n+1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt u.isLt)
  exact (scatterRoleTicks_le_trials blocks b h K s i u v positive).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)) _)

/-- The exact owned-role scatter work of a native team is within the paper's local clock. -/
theorem scatterTeamClock_le_exterior {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) (X overhead s : ℕ) (positive : 0 < h*b)
    (cap : TeamNative.unscale (mem (teams.totals+team.val)) ≤ (X : ℚ)/256) :
    teamClock (fun u : Fin l.groups => mem (teams.owners+u.val)) team.val overhead (scatterRoleTicks blocks b h K s D.1) ≤
      (overhead+scatterProbe n)*(l.groups^(n+1))^4 + scatterBit n b h K s*(1000000*X/256) :=
  teamClock_le_exterior result image team X overhead _ _ _ (fun u v => scatterRoleTicks_le _ _ _ _ _ _ u v positive) cap

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedDictionary

/-! # Installing the timed row dictionary on the sewn physical words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM UniversalMachine Filter TeamTapeHandoff
open TeamContraction TeamContraction.ProcessorSlots TeamSiteConsistency TeamSiteTraversal
open scoped Classical

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) (mark : Fin routines → Γ)
local notation "body" => code P lib mark
local notation "input" => Layout.input (r:=reg) (k:=k) (d:=(m+1)*g)

/-- The actual signed leaf set after the independent trusted startup has been
charged against the fixed source site clock. -/
noncomputable def installedLeaves (n : ℕ) (raw : List Bool) :=
  TeamContraction.Replay.leaves body (negative P) (n^36-TeamClocked.prepSteps 25 n)
    (.site Processor.start) (TrustedClock.installed input raw)

omit [Fintype Q] in
/-- A true processor row for any fixed interpreter on the RAM site geometry.
Its time-zero record base is the chronological address in the flattened input. -/
theorem installedContext (physical : UniversalMachine.Program) {R r w a d link e n : ℕ}
    (S : SiteData R r reg k w a) (fit : fitsWith physical reg k r w a R link n e) (hr : 0 < r)
    (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e) (hw : w+1 ≤ n)
    (hd : 2+e+Nat.clog 2 r ≤ n) (hL : TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n)
    (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (links : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) (f : Frame w reg) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    ∀ own : ∀ j, (F.row j).length ≤ 3*S.block.val,
      let M := geo.setup hr P (S.publicWords u) (fun j => (lib j).timedEval (mark j) (n^25))
        ⟨P.base.entry,S.registers u⟩ (n^25) F.row own
      Reads (Wires.edgeEquiv links).1 M.first j f →
      ∃ X : Row.Site P lib mark n (Nat.clog 2 r) e w,
        RowInstalled S u j links f (List.ofFn (G.word pin ext links u j)) (F.row j)
          (TeamTapeInputEmit.rowStart F.row j) X := by
  intro G F own M received
  let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
  have offset (j : Fin r) : j.val*stride = TeamTapeInputEmit.rowStart F.row j := by
    apply Eq.trans _ (processor_rowStart F j).symm
    apply congrArg (j.val * ·)
    let lit := entryLiteral physical (w+1) n (prefixCapacity r k reg w n+1+a)
    change 2*lit + R*link = (lit + ((R+1)-1)*link)+lit
    rw [Nat.add_sub_cancel,Nat.two_mul]; ac_rfl
  have ingressEq := (ingress_eq_iff (S.start P u) f links j).mpr received
  have room := row_input_size F.row M.header j
  rw [← offset j] at room
  have space : 2*(F.row j).length+2*S.block.val ≤ 4*2^e := by
    have := own j; have := geo.rowCapacity; omega
  obtain ⟨X,installed⟩ := siteRowContextWith physical P (fun j => extend (lib j) (mark j)) S d link n e fit
    (by have := geo.width; omega) geo.localSort (by omega) hw hL geo.sorter geo.pcs u j pin ext links
    ibase hbase starbase f ingressEq room space
  exact ⟨X,offset j ▸ installed⟩

/-- Installing the two complete physical row models supplies the timed local
dictionary on the same true wiring used by the integer contraction. -/
theorem eventually_installed_rows_of_models
    (allModels : ∀ {n d e w} (X : Row.Site P lib mark n d e w),
      Row.forward X (X.raw.length^25) ∧ Row.supplied X (X.raw.length^25))
    (physical : UniversalMachine.Program := machine P lib mark) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith physical reg k r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiringWith physical P S d link n e fit
        let F := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (F.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (fun j => (lib j).timedEval (mark j) (n^25))
            ⟨P.base.entry,S.registers u⟩ (n^25) F.row own
          ∀ links j f, Reads (Wires.edgeEquiv links).1 M.first j f → ∀ (bits : List Bool) (sg : Option Bool),
            let raw := List.ofFn (G.word pin ext links u j)
            let observed := ∃ es out, EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
              Writes (Wires.edgeEquiv links).1 j out ∧ sorted M.width M.sorter M.input links j f es ∧
              bits = chunkBits es ∧ chunkSign (some false) es = sg
            ((∃ t < n^36-TeamClocked.prepSteps 25 n, ∃ q bank, StackRuns (TeamPrivateFragment.replay body) t
                (.site Processor.start,bits) (TrustedClock.installed input raw) (q,[]) bank ∧ Row.Checked q sg) ↔ observed) ∧
              (∀ z, sg = some z → ((bits,z) ∈ installedLeaves P lib mark n raw ↔ observed)) := by
  filter_upwards [Row.eventually_budget P lib mark] with n costs
  intro R r w a d link e S fit hr geo hw hd hL hH u pin ext ibase hbase starbase G F own M links j f received bits sg raw observed
  obtain ⟨X,installed⟩ := installedContext P lib mark physical S fit hr geo hw hd hL u pin ext
    ibase hbase starbase links j f own received
  have len : X.raw.length = n := installed.rawEq ▸ List.length_ofFn
  obtain ⟨emit,coverage⟩ := allModels X
  rw [len] at emit coverage
  have clock := costs X (F.row j).length (installed.blockEq ▸ hH) hd installed.dataWithin installed.prefix_le
  have rhs : Row.certified X (n^25) bits sg ↔ observed := by
    unfold Row.certified Row.Endpoint
    simp only [installed.pubEq,installed.blockEq,installed.limitEq,installed.capEq,installed.frameEq,
      installed.guard_iff,installed.sorted_iff F.row rfl rfl]
    rfl
  constructor
  · have h := Row.checked_iff X emit coverage clock bits sg
    unfold Row.checkedRun at h
    rw [installed.rawEq] at h
    exact h.trans rhs
  · rintro z rfl
    have h := Row.leaf_iff X emit coverage clock bits z
    rw [installed.rawEq] at h
    exact h.trans rhs

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedRowStart

/-! # Actual trusted-clock row startup on every predecessor frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP RAMTape RAMTape.PublicExprMachine BurstRAM TeamLocalClock TeamPrivateFragment TeamTapeHandoff
variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}
variable (X : Site P lib mark n d e w)
local notation "old" => Processor.code P (fun j => extend (lib j) (mark j))
local notation "initial" => TrustedClock.installed (Layout.input (r:=r) (k:=k) (d:=(m+1)*g)) X.raw
local notation "result" => Startup.result p X.frame X.limit
local notation "decoded" => Startup.decoded X.pub X.frame X.block (Startup.remaining p X.frame X.limit) X.cap []

/-- The physically installed ordinary site after the incoming frame is decoded. -/
noncomputable def decodedSite :=
  installStacks Processor.endpoint X.base (installStacks Endpoint.startup (X.base ∘ Processor.endpoint) decoded)

/-- The installed trusted timer and the physically decoded incoming frame. -/
noncomputable def startBank := installStacks TeamClocked.Port.user initial (decodedSite X)

/-- The deterministic prefix up to the decoded predecessor, just before the
ordinary and timed machines leave startup. No private callback can occur here. -/
theorem decoded_before :
    ∃ t ≤ X.preludeTicks+Startup.budget r w,
      StackRuns old t Processor.start (StackCompiler.labeledInput Layout.input X.raw)
        (.block (.startup X.last (.done result))) (decodedSite X) := by
  let lib' := fun j => extend (lib j) (mark j)
  obtain ⟨t,ht,run⟩ := Startup.run p X.fits X.pub X.frame X.block X.limit X.cap []
  rw [List.append_nil] at run
  let base := X.base ∘ Processor.endpoint
  have hr := run.lift Endpoint.startup Endpoint.startup_injective (Endpoint.Label.startup (P:=P) X.last) base
    (target:=Endpoint.code P lib') (by intro q h; cases q with | done res => cases res <;> contradiction | _ => rfl)
  rw [installStacks_eq Endpoint.startup_injective base _ (congrFun X.startup)] at hr
  have hp := hr.lift Processor.endpoint Processor.endpoint_injective Processor.Label.block X.base (target:=old)
    (by intro q h; cases q <;> first | rfl | simp [Endpoint.code] at h)
  rw [installStacks_eq Processor.endpoint_injective X.base base (fun _ => rfl)] at hp
  exact ⟨_,by omega,X.prelude.trans hp⟩

/-- The ordinary and metered tables have the same deterministic execution up to the
decoded incoming frame. Only the metered table carries the trusted template. -/
theorem decoded_start (bits : List Bool) :
    ∃ t ≤ X.preludeTicks+Startup.budget r w+1,
      StackRuns (replay old) t (Processor.start,bits) (StackCompiler.labeledInput Layout.input X.raw)
        (.block (Endpoint.afterStartup X.last result),bits) (decodedSite X) ∧
      StackRuns (replay (code P lib mark)) t (.site Processor.start,bits) initial
        (.site (.block (Endpoint.afterStartup X.last result)),bits) (startBank X) := by
  obtain ⟨t,ht,oldPrefix⟩ := decoded_before X
  have earlier : ¬ TrustedClock.afterStartup P (.block (.startup X.last (.done result)) : Processor.Label P Q (m+1) g) :=
    not_false
  have newPrefix := prelude_run P lib mark X.raw oldPrefix earlier
  have lastOld : StackRuns old 1 (.block (.startup X.last (.done result))) (decodedSite X)
      (.block (Endpoint.afterStartup X.last result)) (decodedSite X) := .cons (.goto rfl) (.nil ..)
  have lastNew : StackRuns (code P lib mark) 1 (.site (.block (.startup X.last (.done result)))) (startBank X)
      (.site (.block (Endpoint.afterStartup X.last result))) (startBank X) := .cons (.goto rfl) (.nil ..)
  exact ⟨_,by omega,replay_segment (oldPrefix.trans lastOld) bits,replay_segment (newPrefix.trans lastNew) bits⟩

/-- Out-of-range predecessor counters and clocks reject at the actual invalid label. -/
theorem invalid_startup (bad : result = .reject) : ∃ T, Model X [] none False T := by
  obtain ⟨t,_,_,run⟩ := decoded_start X []
  rw [bad] at run
  exact ⟨t+1,t,by omega,_,_,false,run,rfl,by simp,fun z => by simp [Checked,Endpoint.afterStartup],by simp⟩

/-- A genuine live predecessor installs its true clock and registers in the
same work bank as the initialized time-zero records. -/
theorem start_live (s : TeamOpcode.State w p r) (elapsed : Word w)
    (frame : X.frame = .live (packed w s.pc.val) s.reg elapsed) (safe : elapsed ≤ X.limit)
    (bits : List Bool) :
    ∃ t ≤ X.preludeTicks+Startup.budget r w+1,
      StackRuns (replay (code P lib mark)) t (.site Processor.start,bits) initial
        (loopLabel X.last (.clock (some false) (.enter s.pc)),bits) (startBank X) ∧
      startBank X ∘ loopPort = X.loopBank s elapsed ∧ MeterReady (startBank X) (X.raw.length^25) := by
  obtain ⟨t,ht,_,run⟩ := decoded_start X bits
  have hv : (packed w s.pc.val).val = s.pc.val := packed_val (lt_of_lt_of_le s.pc.isLt X.fits)
  have hl : TeamLocalClockPC.lookup p s.pc.val = .live s.pc := by
    simpa only [hv] using TeamLocalClockPC.lookup_packed s.pc X.fits
  simp only [frame,Startup.result,Frame.elapsed,safe,ite_true,hv,hl] at run
  refine ⟨t,ht,run,?_,(installed_ready X.raw).install _⟩
  have hremaining : Startup.remaining p X.frame X.limit = packed w (X.limit.val-elapsed.val) := by
    simp only [frame,Startup.remaining,hv,s.pc.isLt,safe,and_self,ite_true]
  have read (j : TeamSite.Port r k ((m+1)*g)) :
      startBank X (loopPort j) = installStacks Endpoint.startup (X.base ∘ Processor.endpoint) decoded (.site j) :=
    (installStacks_at (fun _ _ => TeamClocked.Port.user.inj) initial (decodedSite X) (Layout.site j)).trans
      (installStacks_at Processor.endpoint_injective X.base _ (.site j))
  have he := Endpoint.startup_site (X.base ∘ Processor.endpoint) X.pub s.pc (packed w s.pc.val) s.reg X.block
    (packed w (X.limit.val-elapsed.val)) elapsed X.cap []
  funext j
  rw [Function.comp_apply,read,hremaining,frame]
  exact congrFun he j

/-- A physical rejected chunk before sorting determines a zero terminal on its
complete consumed spelling, regardless of any earlier signed private result. -/
theorem rejected_loop_model (s z : TeamOpcode.State w p r) (elapsed : Word w)
    (frame : X.frame = .live (packed w s.pc.val) s.reg elapsed) (safe : elapsed ≤ X.limit)
    (bits : List Bool) (sg : Option Bool) {steps q out}
    (run : StackRuns (replay (code P lib mark)) steps
      (loopLabel X.last (.clock (some false) (.enter s.pc)),bits) (startBank X) (q,[]) out)
    (bad : outcome P lib mark X.last sg z.pc q .reject) : ∃ T, Model X bits none False T := by
  obtain ⟨t,_,pre,_,_⟩ := start_live X s elapsed frame safe bits
  obtain ⟨⟨q,rfl⟩,halt⟩ := bad
  exact ⟨t+steps+1,_,by omega,_,_,false,pre.trans run,halt,by simp,fun z => by simp [Checked],by simp⟩

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedStageInverse

/-! # Converse and trace uniqueness for the complete oriented singleton stages -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open VPVNP.BurstRAM DiagonalResidueRAM Cube.Scatter Owned Cube.Physical.Owned

/-- The entire addressed setup and singleton row have native tags. -/
theorem singleStage_nativeOnly (n : ℕ) : (singleStage n).nativeOnly = true := by
  have setup : OwnedRowSetup.single.nativeOnly = true := by decide
  have candidate := (singleCandidate n).nativeOnly_of_unsigned (singleCandidate_frame n).1
  have body : scatterSingle.nativeOnly = true := by decide
  simp only [singleStage,rowLoop,Code.nativeOnly,setup,candidate,body,Bool.and_self]

/-- All PCs of the two successive setup and scatter stages, including both label swaps, are native. -/
theorem doubleStage_native (n : ℕ) : ∀ pc, (doubleStage n).program.tag pc = .native := by
  apply Code.program_tag_native
  have swap : OwnedRowSetup.swap.nativeOnly = true := by decide
  simp only [doubleStage,Code.nativeOnly,singleStage_nativeOnly,swap,Bool.and_self]

/-- Every return from the complete addressed singleton stage, including its frame reads, is
the physical scatter of the reconstructed diagonal values on that exact chronological tape. -/
theorem singleStage_recover {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : OwnedRowSetup.Layout) (D : SingleRowData n l.d (l.blocks*l.bc)) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (entry : Entry D.axis D.left D.right r)
    (sel : r 36 = word w D.selector) (cross : r 37 = word w D.crossing)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : l.Fits w n (readings pub 0))
    (prepared : D.PreparedRow src m) (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = l.d^(n+1)) (bankAt : readings m ((pub 0).val+88) = D.bank)
    (frameFit : (pub 0).val+88 < 2^w) (keys : l.d^(n+1)*l.d^(n+1) ≤ 2^w)
    (allocation : D.bank+l.d^(n+1)*l.d^(n+1)*(l.blocks*l.bc) < 2^w)
    {es t mt} (run : Runs pub mac (singleStage n) r m es t mt) :
    let E := D.withTape (ChoiceTape.extend (es.flatMap TeamRAM.Event.choices))
    let out := E.before m (singlePairTrials n l.d)
    TraceOK es (rowChoices E.selected E.localBits) es.length ∧ traceCost es ≤ singleStageCost D ∧
      Keeps r t ∧ t 36 = word w D.selector ∧ t 37 = word w out.1 ∧ mt = out.2 := by
  intro E out
  let bs := es.flatMap TeamRAM.Event.choices
  let tape := ChoiceTape.extend bs
  obtain ⟨fs,y,my,canon,tr,cost,state⟩ := singleStage_run pub mac l E src r m entry sel cross loaded fit
    (D.prepared_withTape tape m prepared) frameZ frameBank zAt bankAt frameFit keys allocation
  obtain ⟨a,a',compat⟩ := ChoiceTape.compatible bs (ChoiceTape.offset D.privateWidth (singlePairTrials n l.d))
  have agree := (congrArg (· ++ a) (tr.2.1.trans (D.withTape_choices tape))).trans compat
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns ((singleStage n).program_tag_native (singleStage_nativeOnly n)) canon run agree
  exact ⟨tr,cost,state⟩

/-- Between distinct groups all singleton words are loaded from the shared crossing list. -/
theorem strictChoices {n d len : ℕ} (D : SingleRowData n d len) (strict : D.left ≠ D.right) :
    rowChoices D.selected D.localBits = [] := by
  have empty (t) : D.localBits t = [] := by rw [D.localBits_eq,ite_eq_right strict]
  simp [rowChoices,empty]

/-- If the two addressed passes run at opposite orientations of a strict row, the forward
image also characterizes every returning path. All loads, stores, old words and the restored
control bank agree with the prescribed, choice-free execution. -/
theorem strict_double_return {w n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r : Bank w} {m : Memory w} {l : OwnedRowSetup.Layout}
    (first second : SingleRowData n l.d (l.blocks*l.bc))
    (strictA : first.left ≠ first.right) (strictB : second.left ≠ second.right)
    {cost : ℕ} {Q : Bank w → Memory w → Prop}
    (forward : TraceRun pub mac (doubleStage n) r m
      (rowChoices first.selected first.localBits ++ rowChoices second.selected second.localBits) cost Q)
    {es t mt} (run : Runs pub mac (doubleStage n) r m es t mt) :
    TraceOK es [] es.length ∧ traceCost es ≤ cost ∧ Q t mt := by
  rw [strictChoices first strictA,strictChoices second strictB] at forward
  obtain ⟨fs,y,my,canon,tr,budget,post⟩ := forward
  have empty : fs.flatMap TeamRAM.Event.choices = [] := tr.2.1
  have agree : fs.flatMap TeamRAM.Event.choices ++ es.flatMap TeamRAM.Event.choices =
      es.flatMap TeamRAM.Event.choices ++ [] := by rw [empty]; simp
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns (doubleStage_native n) canon run agree
  exact ⟨tr,budget,post⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedPacketTape

/-! # Realizing a complete chronological choice tape on a fixed packet row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.PacketRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned Physical.VertexIndex VPVNP.BurstRAM VPVNP.MotifBase
open DiagonalResidueRAM Tally ChoiceTape

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s)

/-- Replace just the bit assignments while retaining the selected ranks and physical layout. -/
def withWords (x : Packet n d blocks → Ends n → Fin (h*b) → Bool)
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (D.select p).2 e) → Bool) :=
  { D with demand := x, supply := z }

/-- Both routed input cursors depend only on the public selectors, even if every private bit
is changed. -/
theorem withWords_cursors (x z) (m : Memory w) (k : ℕ) :
    ((D.withWords x z).before m k).sel = (D.before m k).sel ∧
    ((D.withWords x z).before m k).cross = (D.before m k).cross := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [before,before]
    change (match RoutingISA.OwnedVertex.packetAtNat D.axis D.pair k with
      | none => _ | some p => (D.withWords x z).visit p _).sel = _ ∧ _
    split <;> simp_all [visit,withWords,crossLength]

/-- Recovered private fields still meet the initial source conditions as long as every routed
position agrees with its original requirement. -/
theorem prepared_withWords {src : Set ℕ} (m : Memory w) (ready : D.PreparedRow src m) (x z)
    (routed : ∀ p, (D.body p).map Position.routed = ((D.withWords x z).body p).map Position.routed) :
    (D.withWords x z).PreparedRow src m := by
  intro t ok
  let p := D.packet t ok
  have same : (D.withWords x z).cursor p ((D.withWords x z).before m t.val) = D.cursor p (D.before m t.val) := by
    unfold cursor
    rw [(D.withWords_cursors x z m t.val).1,(D.withWords_cursors x z m t.val).2]
    rfl
  change Prepared src (selectorPositions (D.select p) ++ (D.withWords x z).body p)
    ((D.withWords x z).cursor p ((D.withWords x z).before m t.val)) m
  rw [same]
  exact (ready t ok).of_routed (by simp only [List.map_append,routed,p])

/-- Count the private digit slots of the packet at each actual candidate. -/
def privateWidth (t : Fin (packetTrials n d blocks)) :=
  if ok : packetTrialValid t then
    let p := D.packet t ok
    privateCount (bodyModes b s (D.select p) D.axis (ownerBit D.axis p.1.2 D.high))
  else 0

/-- Bit fields off the visited row or off its owned side retain their original assignments.
In particular, all incoming crossing supplies are preserved. -/
def KeepsExterior (x : Packet n d blocks → Ends n → Fin (h*b) → Bool)
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (D.select p).2 e) → Bool) : Prop :=
  ∀ p, (p.1.1 D.axis ≠ D.pair → x p = D.demand p ∧ z p = D.supply p) ∧
    (∀ e j, finTwoEquiv ((if e.2 then stop e.1 else start e.1) D.axis) ≠ ownerBit D.axis p.1.2 D.high →
      x p e j = D.demand p e j) ∧
    (∀ e j, e.2 = D.axis ∨ finTwoEquiv (e.1 D.axis) ≠ ownerBit D.axis p.1.2 D.high → z p e j = D.supply p e j)

/-- Every prescribed tape admits a physical demand/supply assignment whose native row consumes
its entire predicted prefix. Unvisited or non-owned values stay fixed. -/
theorem realize_tape (tape : ℕ → Bool) :
    ∃ x z, D.KeepsExterior x z ∧
      (∀ p, (D.body p).map Position.routed = ((D.withWords x z).body p).map Position.routed) ∧
      rowChoices packetTrialValid (D.withWords x z).choices =
        segment tape 0 (offset D.privateWidth (packetTrials n d blocks)) := by
  classical
  let modes (p : Packet n d blocks) := bodyModes b s (D.select p) D.axis (ownerBit D.axis p.1.2 D.high)
  let rank (p : Packet n d blocks) (hp : p.1.1 D.axis = D.pair) :=
    ((packetRowEquiv D.axis D.pair).symm ⟨p,hp⟩).val
  let rect (p : Packet n d blocks) := bodyPositions (b := b) (s := s) (D.select p) D.axis (ownerBit D.axis p.1.2 D.high)
  have draw (p : Packet n d blocks) :
      ∃ x z, (p.1.1 D.axis ≠ D.pair → x = D.demand p ∧ z = D.supply p) ∧
        (∀ e j, finTwoEquiv ((if e.2 then stop e.1 else start e.1) D.axis) ≠ ownerBit D.axis p.1.2 D.high →
          x e j = D.demand p e j) ∧
        (∀ e j, e.2 = D.axis ∨ finTwoEquiv (e.1 D.axis) ≠ ownerBit D.axis p.1.2 D.high → z e j = D.supply p e j) ∧
        (D.body p).map Position.routed = (rect p x z).map Position.routed ∧
        ∀ hp : p.1.1 D.axis = D.pair, (rect p x z).map Position.digit =
          fill tape (offset D.privateWidth (rank p hp).val) (modes p) := by
    by_cases hp : p.1.1 D.axis = D.pair
    · have read := fill_spec tape (offset D.privateWidth (rank p hp).val) (modes p)
      obtain ⟨x,z,ds,hx,hz,agree⟩ := bodyDigits_recover (D.select p) D.axis (ownerBit D.axis p.1.2 D.high)
        _ read.1 (D.demand p) (D.supply p)
      exact ⟨x,z,fun no => (no hp).elim,hx,hz,agree,fun _ => ds⟩
    · exact ⟨_,_,fun _ => ⟨rfl,rfl⟩,fun _ _ _ => rfl,fun _ _ _ => rfl,rfl,fun h => (hp h).elim⟩
  choose x z unchanged hx hz routed digits using draw
  refine ⟨x,z,fun p => ⟨unchanged p,hx p,hz p⟩,routed,?_⟩
  apply row_segment
  intro t
  by_cases ok : packetTrialValid t
  · let p := D.packet t ok
    have hp : p.1.1 D.axis = D.pair := (packetRowEquiv D.axis D.pair ⟨t,ok⟩).property
    have inv : rank p hp = t := congrArg Subtype.val ((packetRowEquiv D.axis D.pair).symm_apply_apply ⟨t,ok⟩)
    have hd := digits p hp
    rw [inv] at hd
    rw [ite_eq_left ok,choices,dite_eq_left ok,privateWidth,dite_eq_left ok]
    change ((rect p (x p) (z p)).map Position.digit).flatMap Digit.choices = segment tape _ (privateCount (modes p))
    rw [hd,(fill_spec ..).2]
  · simp [ok,privateWidth,ChoiceTape.segment]

end Cube.Scatter.PacketRowData

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterRowCrossKeys

/-! # Every raw crossing word decodes to one valuation of its strict row

The order starts with native packet trials and their active cut lanes, then
continues with the two directed singleton scans. Each physical shared bit of
the row occurs once in this list.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.Owned VPVNP.MotifBase

variable {n d blocks h K : ℕ}

/-- A physical shared bit on this strict row, either a cut lane in its selected
packet or one singleton bit from the unordered row. -/
abbrev RowCrossBit (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :=
  (Σ p : {p : Packet n d blocks // p.1.1 i = sym}, CrossLane (select p.val) i s) ⊕
    {z : SingleSlot n d blocks (h*b) // itemRow i (.inr z : Item n d blocks (h*b)) = Sym2.mk sym.val.1 sym.val.2}

private def rowPackets (blocks : ℕ) (i : Fin (n+1)) (sym : Symbols d) :=
  (packetVisits blocks i sym).attachWith (fun p => p.1.1 i = sym) (fun p hp => (mem_packetVisits blocks i sym p).mp hp)

private def rowSingles (blocks width : ℕ) (i : Fin (n+1)) (sym : Symbols d) :=
  (singleVisits blocks width i sym.val.1 sym.val.2 ++ singleVisits blocks width i sym.val.2 sym.val.1).attachWith
    (fun z => itemRow i (.inr z : Item n d blocks width) = Sym2.mk sym.val.1 sym.val.2)
    (fun z hz => (mem_singleVisits_append blocks width i sym.val.1 sym.val.2 z).mp hz)

/-- All row keys in their actual raw suffix order. -/
def rowCrossKeys (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :
    List (RowCrossBit b s select i sym) :=
  ((rowPackets blocks i sym).sigma (fun p => crossKeys b (select p.val) i s)).map Sum.inl ++
    (rowSingles blocks (h*b) i sym).map Sum.inr

/-- Every physical key of the strict row occurs in its emitted list. -/
theorem rowCrossKeys_mem (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d)
    (x : RowCrossBit b s select i sym) : x ∈ rowCrossKeys b s select i sym := by
  rw [rowCrossKeys,List.mem_append]
  cases x with
  | inl q =>
    obtain ⟨p,k⟩ := q
    apply Or.inl
    refine List.mem_map.mpr ⟨⟨p,k⟩,List.mem_sigma.mpr ⟨?_,crossKeys_mem b (select p.val) i k⟩,rfl⟩
    exact (List.mem_attachWith _ p).mpr ((mem_packetVisits blocks i sym p.val).mpr p.property)
  | inr z =>
    apply Or.inr (List.mem_map.mpr ⟨z,?_,rfl⟩)
    exact (List.mem_attachWith _ z).mpr ((mem_singleVisits_append blocks (h*b) i _ _ z.val).mpr z.property)

/-- No two raw suffix offsets refer to the same physical row bit. -/
theorem rowCrossKeys_nodup (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :
    (rowCrossKeys b s select i sym).Nodup := by
  have hp : (rowPackets blocks i sym).Nodup := List.Nodup.of_map Subtype.val
    (by simpa only [rowPackets,List.attachWith_map_subtype_val] using packetVisits_nodup blocks i sym)
  have hs : (rowSingles blocks (h*b) i sym).Nodup := List.Nodup.of_map Subtype.val
    (by simpa only [rowSingles,List.attachWith_map_subtype_val] using singleVisits_append_nodup blocks (h*b) i _ _ sym.property.ne)
  refine List.nodup_append.mpr ⟨(hp.sigma (fun _ => crossKeys_nodup ..)).map Sum.inl_injective,
    hs.map Sum.inr_injective,?_⟩
  intro x hx y hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact Sum.inl_ne_inr

/-- The physical value of one shared row bit. -/
def rowCrossValue {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {sym : Symbols d}
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot n d blocks (h*b) → Bool) : RowCrossBit b s select i sym → Bool
  | .inl ⟨p,k⟩ => z p.val (k.1,i) k.2
  | .inr x => single x.val

/-- Encoding the physical valuation gives exactly the native packet and
singleton crossing stream, bit for bit. -/
theorem commonCrossings_eq_keys (b : ℕ) (i : Fin (n+1)) (sym : Symbols d) (select : Packet n d blocks → Selector n K h)
    {s : ℕ} (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot n d blocks (h*b) → Bool) :
    commonCrossings b i sym select z single = (rowCrossKeys b s select i sym).map (rowCrossValue z single) := by
  rw [rowCrossKeys,List.map_append,List.map_map,List.map_map,commonCrossings,List.append_assoc]
  congr 1
  · rw [List.sigma,List.map_flatMap]
    let f := fun p : Packet n d blocks => crossingStream b (select p) i (z p)
    change (packetVisits blocks i sym).flatMap f = _
    rw [← (List.attachWith_map_subtype_val (fun p hp => (mem_packetVisits blocks i sym p).mp hp)),List.flatMap_map]
    apply List.flatMap_congr
    intro p _
    simp only [f,List.map_map,crossingStream_eq_keys]
    rfl
  · change _ = (rowSingles blocks (h*b) i sym).map (fun x => single x.val)
    rw [rowSingles,List.attachWith_map_val,List.map_append]

/-- The number of raw key positions is exactly the declared row width at its grouping cut. -/
theorem rowCrossKeys_length (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :
    (rowCrossKeys b s select i sym).length = subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i := by
  have eq := commonCrossings_length (b := b) (s := s) i sym select (fun _ _ _ => false) (fun _ => false)
  rwa [commonCrossings_eq_keys,List.length_map] at eq

/-- Bijection between valuations on exactly the physical shared bits of this
row and arbitrary raw suffixes of the declared length. -/
noncomputable def rowCrossEquiv (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :
    (RowCrossBit b s select i sym → Bool) ≃
      {xs : List Bool // xs.length = subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i} := by
  classical
  let ks := rowCrossKeys b s select i sym
  let ord := List.Nodup.getEquivOfForallMemList ks (rowCrossKeys_nodup ..) (rowCrossKeys_mem b s select i sym)
  have len := rowCrossKeys_length b s select i sym
  refine ⟨fun f => ⟨ks.map f,by simpa only [List.length_map] using len⟩,
    fun xs q => xs.val[(ord.symm q).val]'(by rw [xs.property,← len]; exact (ord.symm q).isLt),?_,?_⟩
  · intro f
    funext q
    simp only [List.getElem_map]
    exact congrArg f (ord.apply_symm_apply q)
  · intro xs
    apply Subtype.ext
    apply List.ext_getElem (by simpa only [List.length_map] using len.trans xs.property.symm)
    intro j hj _
    have hlt : j < ks.length := by simpa using hj
    have eq : ord.symm (ks[j]) = ⟨j,hlt⟩ := ord.symm_apply_apply ⟨j,hlt⟩
    simp [eq]

/-- Encoding the row valuation recovers the native common suffix. -/
theorem rowCrossEquiv_encode (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d)
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot n d blocks (h*b) → Bool) :
    ((rowCrossEquiv b s select i sym) (rowCrossValue z single)).val = commonCrossings b i sym select z single :=
  (commonCrossings_eq_keys ..).symm

/-- Supply digits recovered from a row valuation on its active cut. Other
positions receive a fixed zero extension. -/
def rowSupply {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {sym : Symbols d}
    (f : RowCrossBit b s select i sym → Bool) (p : Packet n d blocks) (e : Edge (n+1))
    (j : Fin (payload (onEdge s) (select p).2 e)) : Bool :=
  if hp : p.1.1 i = sym then
    if he : e.2 = i then f (.inl ⟨⟨p,hp⟩,e.1,⟨j.val,by simpa only [← he] using j.isLt⟩⟩) else false
  else false

/-- Singleton digits recovered from this unordered row. -/
def rowSingleton {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {sym : Symbols d}
    (f : RowCrossBit b s select i sym → Bool) (z : SingleSlot n d blocks (h*b)) : Bool :=
  if hz : itemRow i (.inr z : Item n d blocks (h*b)) = Sym2.mk sym.val.1 sym.val.2 then f (.inr ⟨z,hz⟩) else false

/-- The two concrete arrays recovered from the row valuation restrict to that
same valuation at every physical key. -/
theorem rowCrossValue_extend {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {sym : Symbols d}
    (f : RowCrossBit b s select i sym → Bool) : rowCrossValue (rowSupply f) (rowSingleton f) = f := by
  funext x
  cases x with
  | inl q => rcases q with ⟨p,v,j⟩; simp only [rowCrossValue,rowSupply,dite_eq_left p.property,dite_true]
  | inr z => simp only [rowCrossValue,rowSingleton,dite_eq_left z.property]

/-- Decoding a raw suffix and populating the physical arrays produces those
exact raw bits again in the native trial order. -/
theorem commonCrossings_decode (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d)
    (raw : {xs : List Bool // xs.length = subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i}) :
    let f := (rowCrossEquiv b s select i sym).symm raw
    commonCrossings b i sym select (rowSupply f) (rowSingleton f) = raw.val := by
  intro f
  rw [commonCrossings_eq_keys,rowCrossValue_extend]
  exact congrArg Subtype.val ((rowCrossEquiv b s select i sym).apply_symm_apply raw)

/-- Each arbitrary word of the declared length encodes precisely one assignment
on the physical shared row bits. -/
theorem existsUnique_rowCrossValue (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d)
    (raw : List Bool) (len : raw.length = subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i) :
    ∃! f : RowCrossBit b s select i sym → Bool, (rowCrossKeys b s select i sym).map f = raw := by
  let e := rowCrossEquiv b s select i sym
  let x : {xs : List Bool // xs.length = subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i} := ⟨raw,len⟩
  exact ⟨e.symm x,congrArg Subtype.val (e.apply_symm_apply x),fun f hf => e.injective ((Subtype.ext hf).trans (e.apply_symm_apply x).symm)⟩

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end
