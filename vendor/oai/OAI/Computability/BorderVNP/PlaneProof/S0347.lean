module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0337
public import OAI.Computability.BorderVNP.PlaneProof.S0252
public import OAI.Computability.BorderVNP.PlaneProof.S0317
public import OAI.Computability.BorderVNP.PlaneProof.S0327
public import OAI.Computability.BorderVNP.PlaneProof.S0167
public import OAI.Computability.BorderVNP.PlaneProof.S0287
public import OAI.Computability.BorderVNP.PlaneProof.S0338

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteProcessorInstallation

/-! # Field-valued team simulation on its genuine physical site geometry

The universal program in every site word is the actual field-instrumented
processor. Its raw prefix length also determines every literal, pin and memory
offset used by the concrete parser and handoff/sort network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP BurstRAM RAMTape TeamSite TeamSiteEvents TeamContraction TeamSiteConsistency
open TeamContraction.ProcessorSlots TeamSiteTraversal TeamTapeHandoff Filter
open scoped BigOperators Classical

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q] {F : Type*} [Field F] [Fintype F]

set_option maxHeartbeats 1000000 in
/-- For every bounded native routine and valid physical dimensions, the actual
field team sum equals its adaptive finite-field RAM execution on the initialized
header. The native private bound is n²⁵ transitions plus one halt check. -/
theorem eventually_installed (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g)
    (weights : Returns Q Γ F m routines) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith (machine P lib weights) reg k r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      (∀ j vs, vs.length ≤ S.burst.val → (lib j).bounded (n^25+1) (vs : List (Word w))) →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiringWith (machine P lib weights) P S d link n e fit
        let fields := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (fields.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1)) ⟨P.base.entry,S.registers u⟩ (n^25) fields.row own
          FieldTeam.fieldValue G F pin ext u = nativeSum M lib weights (n^25+1) ∧
          SpellingBijection M G lib pin ext u ∧ CheckedDictionary M G lib pin u ext ∧ RowValues M lib weights G pin ext u (n^25+1) := by
  filter_upwards [Processor.Row.eventually_row_clock P lib, eventually_witnesses P lib weights, eventually_ge_atTop 1] with n rowClock readout hn
  intro R r w a d link e S fit hr geo hw hd hL hH bounded u pin ext ibase hbase starbase G fields own M
  let physical := machine P lib weights
  let fuel := n^25+1
  let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
  have offset (j : Fin r) : j.val*stride = TeamTapeInputEmit.rowStart fields.row j := by
    apply Eq.trans _ (processor_rowStart fields j).symm
    apply congrArg (j.val * ·)
    let lit := entryLiteral physical (w+1) n (prefixCapacity r k reg w n+1+a)
    change 2*lit+R*link = (lit+((R+1)-1)*link)+lit
    rw [Nat.add_sub_cancel,Nat.two_mul]
    ac_rfl
  have lookup (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) (f : Frame w reg)
      (received : Reads (Wires.edgeEquiv int).1 M.first j f) :
      ∃ X : Processor.Row.Context P lib n (Nat.clog 2 r) e w,
        RowInstalled S u j int f (List.ofFn (G.word pin ext int u j)) (fields.row j) (j.val*stride) X ∧
        X.raw = G.input pin ext int u j ∧
        X.coversClock fuel (n^36) (fun es => X.cost (Processor.Row.nativeCost w m g fuel es) es) := by
    have incoming := (ingress_eq_iff (S.start P u) f int j).mpr received
    have room := row_input_size fields.row M.header j
    rw [← offset j] at room
    have space : 2*(fields.row j).length+2*S.block.val ≤ 4*2^e := by
      have h := own j
      have r := geo.rowCapacity
      omega
    obtain ⟨X,hX⟩ := siteRowContextWith physical P lib S d link n e fit (by have := geo.width; omega)
      geo.localSort (by omega) hw hL geo.sorter geo.pcs u j pin ext int ibase hbase starbase f incoming room space
    exact ⟨X,hX,hX.rawEq.trans (G.read_bits pin ext (fun _ => int) u j),rowClock X fuel (fields.row j).length
      (hX.blockEq ▸ hH) hd hX.dataWithin le_rfl hX.prefix_le⟩
  have dict : RowDictionary M G lib pin ext u := by
    intro int j f recv bits neg
    obtain ⟨X,hX,raw,clock⟩ := lookup int j f recv
    have bound (j : Fin routines) (vs : List (Word w)) (len : vs.length ≤ X.cap.val) : (lib j).bounded fuel vs := bounded j vs (hX.capEq ▸ len)
    have row := X.row_iff fuel (n^36) bound clock bits neg
    rw [raw] at row
    refine row.trans ?_
    unfold Processor.Row.Context.certified
    simp only [hX.pubEq,hX.blockEq,hX.limitEq,hX.capEq,hX.frameEq,hX.guard_iff,hX.sorted_iff fields.row rfl (offset j)]
    rfl
  have checked : CheckedDictionary M G lib pin u ext := by
    intro int j f recv bits sg
    obtain ⟨X,hX,raw,clock⟩ := lookup int j f recv
    have bound (j : Fin routines) (vs : List (Word w)) (len : vs.length ≤ X.cap.val) : (lib j).bounded fuel vs := bounded j vs (hX.capEq ▸ len)
    have row := X.checked_row_iff fuel (n^36) bound clock bits sg
    unfold Processor.Row.Context.checkedRun at row
    rw [raw] at row
    refine row.trans ?_
    unfold Processor.Row.Context.certified
    simp only [hX.pubEq,hX.blockEq,hX.limitEq,hX.capEq,hX.frameEq,hX.guard_iff,hX.sorted_iff fields.row rfl (offset j)]
    rfl
  have values : RowValues M lib weights G pin ext u fuel := by
    intro int j f recv es out cert write sort nonzero
    obtain ⟨X,hX,raw,clock⟩ := lookup int j f recv
    have pm : M.program = P := rfl
    have pubM : M.pub = S.publicWords u := rfl
    have libM : M.lib = macros lib fuel := rfl
    have hb : M.block = S.block := rfl
    have hl : M.limit = S.limit := rfl
    have hcap : M.cap = S.burst := rfl
    rw [pm,pubM,libM,hb,hl,hcap] at cert
    rw [pm,pubM]
    have hc : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out := by
      simpa only [hX.pubEq,hX.blockEq,hX.limitEq,hX.capEq,hX.frameEq] using cert
    have run := row_leaf P lib weights X fuel (n^36) es out hc ((hX.guard_iff out).mpr write)
      ((hX.sorted_iff fields.row rfl (offset j) es).mpr sort) nonzero (clock es out hc)
    simpa only [raw,hX.pubEq,hX.frameEq] using run
  have limit : max 1 (fuel-1) ≤ M.privateClock := by
    change max 1 (n^25+1-1) ≤ n^25
    have := Nat.pow_pos (by omega : 0 < n) (n := 25)
    omega
  refine ⟨?_,dict.bijection fuel rfl limit,checked,values⟩
  have sum := witnesses_sum M lib weights G pin ext u fuel rfl limit dict values
  have hm : M.program = P := rfl
  rw [hm] at sum
  have evaluated := readout R r _ d link _ (Wires.Edge r reg w e (w+1)) G rfl pin ext u
  refine evaluated.trans (Eq.trans ?_ sum)
  apply Finset.sum_congr
  · ext s; simp only [Finset.mem_univ]
  · intro s _; rfl

/-- For every bounded native routine and valid physical dimensions, the actual
field team sum equals its adaptive finite-field RAM execution on the initialized
header. The native private bound is n²⁵ transitions plus one halt check. -/
theorem eventually_installed_value (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g)
    (weights : Returns Q Γ F m routines) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith (machine P lib weights) reg k r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      (∀ j vs, vs.length ≤ S.burst.val → (lib j).bounded (n^25+1) (vs : List (Word w))) →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiringWith (machine P lib weights) P S d link n e fit
        let fields := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (fields.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1)) ⟨P.base.entry,S.registers u⟩ (n^25) fields.row own
          FieldTeam.fieldValue G F pin ext u = nativeSum M lib weights (n^25+1) := by
  filter_upwards [eventually_installed P lib weights] with n h
  intro R r w a d link e S fit hr geo hw hd hL hH bounded u pin ext ib hb sb G fields own M
  exact (h R r w a d link e S fit hr geo hw hd hL hH bounded u pin ext ib hb sb own).1

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedStrictScatter

/-! # All three scatters at one incident side of a strict group row

The copied common words supply every routed bit in public packet order
followed by both ordered singleton families. The two oriented passes
restore the symbol registers before the vertex-directory pass.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Physical Physical.Owned Cube.Tally VPVNP.BurstRAM DiagonalResidueRAM Owned

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s)

/-- Layout of one complete physical row under the installed frame and power table. -/
def layout (power header : ℕ) : OwnedRowSetup.Layout :=
  ⟨d,blocks,h*b,power,header,D.base⟩

/-- Packet scatter followed by both ordered singleton passes. -/
def strictScatter (n b h K s : ℕ) : Code := .seq (packetStage n b h K s) (doubleStage n)

/-- Data and allocation bounds for the singleton reservation and the real source words. -/
structure SingleRoom (w n d len frame bank : ℕ) : Prop where
  /-- Highest primary singleton frame operand. -/
  frameFit : frame+88 < 2^w
  /-- All product label-pair keys fit. -/
  keys : d^(n+1)*d^(n+1) ≤ 2^w
  /-- The whole singleton output interval, including its sentinel. -/
  allocation : bank+d^(n+1)*d^(n+1)*len < 2^w

/-- The full native scatter starting from the routed strict-row lists. Every
call consumes the correct private choices and the end of the crossing stream
is the actual end of the common list. -/
theorem strictScatter_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (power header bank : ℕ)
    (value : Label (n+1) d × Label (n+1) d → Fin (blocks*(h*b)) → Bool)
    (entry : Entry D.axis D.pair.val.1 D.pair.val.2 r)
    (group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val)
    (sel : r 36 = word w D.selector) (cross : r 37 = word w D.crossing)
    (stride : D.stride = bankWidth n b h K s)
    (loaded : (layout D power header).Loaded n (readings pub) (readings m))
    (fit : PacketRoom (layout D power header) w n b h K s (pub 0).val)
    (singleFit : SingleRoom w n d (blocks*(h*b)) (pub 0).val bank)
    (protect : Protected (layout D power header) n (pub 0).val src)
    (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = d^(n+1)) (bankAt : readings m ((pub 0).val+88) = bank)
    (sels : Resident src m D.selector (commonSelectors D.select D.axis D.pair))
    (crosses : Resident src m D.crossing (commonCrossings b D.axis D.pair D.select D.supply (fun z => value z.1.val z.2)))
    (packetDest : ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair → ∀ j < bankWidth n b h K s,
      OwnedVertex.bankAt D.base D.stride p+j ∉ src ∧ OwnedVertex.bankAt D.base D.stride p+j < 2^w)
    (singleDest : ∀ u v : Label (n+1) d, ∀ j < blocks*(h*b),
      let addr := singleBase bank (d^(n+1)) (blocks*(h*b)) (finFunctionFinEquiv u).val (finFunctionFinEquiv v).val+j
      addr ∉ src ∧ addr < 2^w) :
    let N := singlePairTrials n d
    let endP := D.before m (packetTrials n d blocks)
    let first := D.singletonRow D.pair.val.1 D.pair.val.2 bank endP.sel endP.cross value
    let endA := first.before endP.mem N
    let second := D.singletonRow D.pair.val.2 D.pair.val.1 bank endP.sel endA.1 value
    let endB := second.before endA.2 N
    TraceRun pub mac (strictScatter n b h K s) r m
      (rowChoices packetTrialValid D.choices ++ (rowChoices first.selected first.localBits ++
        rowChoices second.selected second.localBits))
      (packetStageCost n d blocks b h K s+(singleStageCost first+(3+(singleStageCost second+3)))) (fun t mt =>
        Keeps r t ∧ t 36 = word w endP.sel ∧ t 37 = word w endB.1 ∧ mt = endB.2 ∧
        endB.1 = D.crossing+(commonCrossings b D.axis D.pair D.select D.supply (fun z => value z.1.val z.2)).length ∧
        ∀ j ∈ src, mt j = m j) := by
  intro N endP first endA second endB
  obtain ⟨pReady,aReady,bReady,fullEnd,unchanged⟩ := D.strictRows_prepared src m bank value sels crosses packetDest singleDest
  have prefixRun := packetStage_run (layout D power header) D pub mac src r m entry group sel cross loaded fit
    rfl stride pReady
  let post (t : Bank w) (mt : Memory w) := Keeps r t ∧ t 36 = word w endP.sel ∧ t 37 = word w endB.1 ∧
    mt = endB.2 ∧ endB.1 = D.crossing+(commonCrossings b D.axis D.pair D.select D.supply (fun z => value z.1.val z.2)).length ∧
    ∀ j ∈ src, mt j = m j
  apply prefixRun.seq (Q := post)
  rintro u mu ⟨keep,h36,h37,hm⟩
  subst mu
  have source j hj := D.before_source m pReady (packetTrials n d blocks) j hj
  have load := protect.loaded loaded source
  have secondRun := doubleStage_run pub mac (layout D power header) first second src u endP.mem
    (entry.keep keep) rfl rfl rfl rfl rfl rfl h36 h37 load fit.layout protect aReady bReady frameZ frameBank
    ((congrArg Fin.val (source _ frameZ)).trans zAt) ((congrArg Fin.val (source _ frameBank)).trans bankAt)
    singleFit.frameFit singleFit.keys singleFit.allocation
  apply secondRun.mono le_rfl
  rintro t mt ⟨rest,rs,rc,mem⟩
  exact ⟨fun j hj => (rest j hj).trans (keep j hj),rs,rc,mem,fullEnd,fun j hj =>
    (congrFun mem j).trans (unchanged j hj)⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamCheckedRowClock

/-! # Fixed-format bound on the native checked row clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open RoutingISA Physical

variable {n d : ℕ}

/-- The strict scatter and vertex passes each prepare the packet frame. Both
singleton orientations load their frame and perform the two three-tick swaps. -/
def strictSetupSlots (n b h K s : ℕ) :=
  2*(OwnedRowSetup.packet n b h K s).slots + 2*OwnedRowSetup.single.slots + 6

/-- Fixed allowance for scatter, directory and local tally setup plus the two final
guards of the clear and comparison loops and the strict tally's final register swap. -/
def roleFixed (n b h K s : ℕ) (tallySetup tallyFinish : Code) :=
  strictSetupSlots n b h K s + tallySetup.slots + tallyFinish.slots + 5

/-- Four ticks to clear a coordinate, then the actual comparison body and its guard. -/
def coordinateTicks := 4+(CubeLengths.rowBody.slots+1)

/-- Each scanned coordinate costs thirteen ticks across initialization and comparison. -/
theorem coordinateTicks_eq : coordinateTicks = 13 := by decide

/-- The per-role native clock with its separate strict/diagonal setups, all three
candidate loops, zeroing of the local tallies and the final comparison. -/
def checkedRoleTicks (blocks b h K s : ℕ) (tallySetup tallyFinish : Code) (i : Fin (n+1)) (u v : Fin d) :=
  (if u = v then OwnedRowSetup.single.slots else strictSetupSlots n b h K s) +
    tallySetup.slots + (4*(n+1)+1) + tallyFinish.slots + ((n+1)*(CubeLengths.rowBody.slots+1)+1) +
    (if u = v then 0 else 3) + scatterRoleTicks blocks b h K s i u v + tallyTicks blocks b h K i u v +
    vertexTicks n d blocks K h u v

/-- The strict preparation cost bounds both roles, including the single diagonal orientation. -/
theorem checkedRoleTicks_le (blocks b h K s : ℕ) (tallySetup tallyFinish : Code) (i : Fin (n+1)) (u v : Fin d) :
    checkedRoleTicks blocks b h K s tallySetup tallyFinish i u v ≤
      nativeRoleTicks blocks b h K s (roleFixed n b h K s tallySetup tallyFinish) coordinateTicks i u v := by
  have fixed : (if u = v then OwnedRowSetup.single.slots else strictSetupSlots n b h K s) ≤
      strictSetupSlots n b h K s := by
    split_ifs <;> simp only [strictSetupSlots] <;> omega
  have swap : (if u = v then 0 else 3) ≤ 3 := by split_ifs <;> decide
  simp only [checkedRoleTicks,nativeRoleTicks,roleFixed,coordinateTicks,Nat.mul_add,Nat.mul_comm 4 (n+1)]
  omega

/-- Coefficient in the team clock. Every quantity in it is fixed once the packet
format and tally setup instructions are fixed, independently of the label count and padding. -/
def formatCoefficient (n b h K s : ℕ) (tallySetup tallyFinish : Code) :=
  TeamRowPrepare.setup.slots+1 + TeamRowPrepare.prepare.slots+5 +
    nativeProbe n K h (roleFixed n b h K s tallySetup tallyFinish) coordinateTicks +
    1000000*nativeBit n b h K s

private theorem absorb_clock (setup Q V Z X : ℕ) (positive : 0 < Z) :
    setup+(Q*Z+V*(1000000*X/256))+1 ≤ (setup+1+Q+1000000*V)*(Z+X) := by
  have init := Nat.le_mul_of_pos_right (setup+1) positive
  have raw := Nat.mul_le_mul_left V (Nat.div_le_self (1000000*X) 256)
  have rearrange : (setup+1+Q+1000000*V)*(Z+X) = (setup+1)*Z + Q*Z + V*(1000000*X) +
      ((setup+1)*X+Q*X+(1000000*V)*Z) := by ring
  rw [rearrange]
  omega

/-- For a passing physical schedule, the team clock is at most a format-dependent
multiple of `Z⁴+X₀`. The owner queries, row cost and both capacity comparisons are
those used by the native programs. -/
theorem checkedTeamTicks_le {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) (dispatch : TeamRowPrepare.Layout) (hd : dispatch.d = l.groups)
    (ht : dispatch.teamID = team.val) (X s : ℕ) (tallySetup tallyFinish : Code)
    (positive : 0 < h*b) (groups : 0 < l.groups)
    (pass : (TeamBudget.Layout.mk (teams.r+1) X teams.totals).Passes mem) :
    TeamRows.ticks dispatch (fun u => mem (teams.owners+u))
      (roleAt (checkedRoleTicks blocks b h K s tallySetup tallyFinish D.1 : Fin l.groups → Fin l.groups → ℕ)) ≤
      formatCoefficient n b h K s tallySetup tallyFinish*((l.groups^(n+1))^4+X) := by
  let F := roleFixed n b h K s tallySetup tallyFinish
  let U := TeamRowPrepare.setup.slots+1
  let Q := TeamRowPrepare.prepare.slots+5+nativeProbe n K h F coordinateTicks
  let V := nativeBit n b h K s
  let Z := (l.groups^(n+1))^4
  have cap := (TeamBudget.Layout.le_teamLimit ⟨teams.r+1,X,teams.totals⟩ _).1 (pass.1 team.val team.isLt)
  have run := nativeTeamTicks_le result image team dispatch hd ht X s F coordinateTicks _ positive
    (fun u v => (roleAt_pair _ u v).le.trans (checkedRoleTicks_le blocks b h K s tallySetup tallyFinish D.1 u v)) cap
  apply run.trans
  have cEq : formatCoefficient n b h K s tallySetup tallyFinish = U+Q+1000000*V := by
    dsimp only [formatCoefficient,F,U,Q,V]
    omega
  rw [cEq]
  exact absorb_clock TeamRowPrepare.setup.slots Q V Z X (pow_pos (pow_pos groups _) _)

/-- The role cost of the actual local checker, including its strict-only register swap. -/
def physicalRoleTicks (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  checkedRoleTicks blocks b h K s (LocalRow.setup n b h K s) LocalRow.finish i u v

/-- The actual packet and tally instruction tables determine a single constant. -/
def physicalCoefficient (n b h K s : ℕ) :=
  formatCoefficient n b h K s (LocalRow.setup n b h K s) LocalRow.finish

/-- Counting only the two unfixed label tails gives the stronger native bound
`formatCoefficient*(Z²+X₀)` for the physically assembled scatter, check and directory loops. -/
theorem checkedTeamTicks_le_sq {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) (dispatch : TeamRowPrepare.Layout) (hd : dispatch.d = l.groups)
    (ht : dispatch.teamID = team.val) (X s : ℕ) (positive : 0 < h*b) (groups : 0 < l.groups)
    (pass : (TeamBudget.Layout.mk (teams.r+1) X teams.totals).Passes mem) :
    TeamRows.ticks dispatch (fun u => mem (teams.owners+u))
      (roleAt (physicalRoleTicks blocks b h K s D.1 : Fin l.groups → Fin l.groups → ℕ)) ≤
      physicalCoefficient n b h K s*((l.groups^(n+1))^2+X) := by
  let U := TeamRowPrepare.setup.slots
  let overhead := TeamRowPrepare.prepare.slots+5
  let F := roleFixed n b h K s (LocalRow.setup n b h K s) LocalRow.finish
  let Q := nativeProbe n K h F coordinateTicks
  let V := nativeBit n b h K s
  let Z := (l.groups^(n+1))^2
  let role : Fin l.groups → Fin l.groups → ℕ := physicalRoleTicks blocks b h K s D.1
  let owner (u : Fin l.groups) := mem (teams.owners+u.val)
  have rows (u v : Fin l.groups) : role u v ≤ Q*(l.groups^n)^2+V*rowRaw blocks (h*b) D.1 u v :=
    (checkedRoleTicks_le blocks b h K s _ _ D.1 u v).trans (nativeRoleTicks_le_trials _ _ _ _ _ _ _ _ u v positive)
  have clock := teamClock_le_sq blocks (h*b) D.1 owner team.val overhead Q V role rows
  have raw : ownedRaw owner team.val (blocks*(h*b)) D.1 ≤ 1000000*X/256 :=
    (ownedRaw_le_stored result image team).trans (pass.1 team.val team.isLt)
  have clock' := clock.trans (Nat.add_le_add_left (Nat.mul_le_mul_left V raw) _)
  have coeff : physicalCoefficient n b h K s = U+1+(overhead+Q)+1000000*V := by
    dsimp only [physicalCoefficient,formatCoefficient,U,overhead,Q,F,V]
    omega
  rw [TeamRows.ticks,hd,ht,linear_teamClock l.groups (fun u => mem (teams.owners+u)) (roleAt role) team.val overhead]
  simp only [roleAt_pair]
  rw [coeff]
  exact (Nat.add_le_add_right (Nat.add_le_add_left clock' U) 1).trans
    (absorb_clock U (overhead+Q) V Z X (pow_pos (pow_pos groups _) _))

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedVertexStage

/-! # Writing the owned vertices from the actual packet-bank selector words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Cube.Physical.Owned Cube.Tally VPVNP.BurstRAM Owned OwnedVertex

/-- Initialize the mixed-radix iterator and emit the vertices on this side of the row. -/
def vertexStage (n b h K s : ℕ) : Code := .seq (OwnedRowSetup.packet n b h K s) (vertexRow n)

/-- Tick allowance for preparation, packet selection, and the actual three-word vertex records. -/
def vertexStageCost (n d blocks b h K s : ℕ) : ℕ :=
  (OwnedRowSetup.packet n b h K s).slots + ((∑ t : Fin (packetTrials n d blocks),
    (6*n+22 + if packetTrialValid t then 2+emitPacketCost n (selectorWidth n K h) else 1))+1)

/-- The vertex row has an unsigned trace and keeps both routed stream cursors. -/
theorem vertexRow_frame (n : ℕ) : (vertexRow n).unsigned = true ∧ (vertexRow n).keeps 36 = true ∧
    (vertexRow n).keeps 37 = true := by
  obtain ⟨u,c36,c37⟩ := packetCandidate_frame n
  change ((packetCandidate n).unsigned && true) = true ∧
    ((packetCandidate n).keeps 36 && true) = true ∧ ((packetCandidate n).keeps 37 && true) = true
  simpa only [Bool.and_true] using And.intro u (And.intro c36 c37)

/-- The complete vertex stage is deterministic. In particular the selector already in
addressed memory determines every directory word on any returning path. -/
theorem vertexStage_deterministic (n b h K s : ℕ) : (vertexStage n b h K s).deterministic = true := by
  change ((OwnedRowSetup.packet n b h K s).deterministic && ((packetCandidate n).deterministic && true)) = true
  simp [OwnedRowSetup.packet_deterministic,packetCandidate_deterministic]

/-- Installed selector bits produce the exact dense vertex directory. The row advances only
its output cursor among the outer control registers. Both routed stream cursors survive. -/
theorem vertexStage_run {w n b h K s : ℕ} (l : OwnedRowSetup.Layout)
    (D : PacketRowData n l.d l.blocks b h K s) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (out : ℕ) (entry : Entry D.axis D.pair.val.1 D.pair.val.2 r)
    (group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : PacketRoom l w n b h K s (pub 0).val)
    (base : D.base = l.bank) (stride : D.stride = bankWidth n b h K s) (output : readings r 7 = out)
    (bankRoom : D.base+(l.d*l.d)^(n+1)*2*l.blocks*D.stride ≤ out)
    (directoryRoom : out+(2*l.blocks*(l.d.choose 2)^n)*(3*2^n) < 2^w)
    (stored : ∀ p : Packet n l.d l.blocks, p.1.1 D.axis = D.pair →
      SelectorRead.Stored (readings m) (bankAt D.base D.stride p) (D.select p)) :
    TraceRun pub mac (vertexStage n b h K s) r m [] (vertexStageCost n l.d l.blocks b h K s) (fun t mt =>
      (∀ j, Control j → j ≠ 7 → t j = r j) ∧ t 36 = r 36 ∧ t 37 = r 37 ∧
      readings t 7 = out+(2*l.blocks*(l.d.choose 2)^n)*(3*2^n) ∧
      readings mt = (rowImage (blocks := l.blocks) D.axis D.pair D.high D.base D.stride
        (selectorWidth n K h) out (readings m) (packetTrials n l.d l.blocks)).2) := by
  have width : selectorWidth n K h ≤ w := Nat.clog_le_of_le_pow ((le_max_left ..).trans fit.keys.le)
  have within : selectorWidth n K h ≤ D.stride := by rw [stride]; unfold bankWidth supplyBase; omega
  have small : 3 < 2^w := by have h := fit.layout.primary; omega
  have valid (p : Packet n l.d l.blocks) (hp : p.1.1 D.axis = D.pair) :
      SelectorRead.Valid (readings m) (bankAt D.base D.stride p) (selectorWidth n K h) (Fintype.card (Selector n K h)) := by
    have word := stored p hp
    refine ⟨fun j hj => ?_,word.rank ▸ (selectorOrder n K h (D.select p)).isLt⟩
    rw [word ⟨j,hj⟩]
    exact Nat.lt_succ_of_le (Bool.toNat_le _)
  change TraceRun pub mac (.seq _ _) r m ([] ++ []) (_ + _) _
  apply (preparePacketStage l D pub mac r m entry group loaded fit base stride).seq
  rintro u mu ⟨ready,owner,dim,bits,choices,keep,hm⟩
  subst mu
  have tested := vertexRow_run pub mac D.axis D.pair D.high D.base D.stride out (selectorWidth n K h)
    (Fintype.card (Selector n K h)) u m ready owner ((keep _ (by decide)).trans entry.axis) dim
    ((keep _ (by decide)).trans output) bits choices (stride ▸ fit.positive) width within bankRoom
    directoryRoom fit.trials ((le_max_right ..).trans fit.keys.le) small
  obtain ⟨unsigned,c36,c37⟩ := vertexRow_frame n
  obtain ⟨es,t,mt,run,ok,cost,image,cursor,_,low⟩ := traceRun_unsigned (tested.complete valid) unsigned
  refine ⟨es,t,mt,run,ok,cost,?_,(run.keepsReg c36).trans (Fin.ext (keep _ (by decide))),
    (run.keepsReg c37).trans (Fin.ext (keep _ (by decide))),cursor,image⟩
  intro j hj h7
  have bounds := (by decide : ∀ j : Reg, Control j → j.val < 24 ∧ j ≠ 18 ∧ OwnedRowSetup.Held j) j hj
  exact Fin.ext ((low j bounds.1 h7 bounds.2.1).trans (keep j bounds.2.2))

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedRowLive

/-! # From a timed native live chunk to the actual physical sorter verdict -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP RAMTape RAMTape.PublicExprMachine BurstRAM TeamLocalClock TeamPrivateFragment TeamTapeHandoff
open TeamSiteChoices TeamSiteEvents SupplyRun

variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}
variable (X : Site P lib mark n d e w)
local notation "oldLib" => fun j => extend (lib j) (mark j)
local notation "N" => X.raw.length^25

/-- A closed chronological row is realized by the trusted processor from its
actual initialized bank through every signed private call, successor comparison,
record closure and both possible physical sorter lanes. -/
theorem live_model (s z : TeamOpcode.State w p r) (elapsed : Word w)
    (inputFrame : X.frame = .live (packed w s.pc.val) s.reg elapsed) (safe : elapsed ≤ X.limit)
    (es : List (TeamRAM.Event w)) (fin : Window w) (live : Option (Fin p))
    (chunk : Chunk (P.fetch X.pub (fun j => (lib j).timedEval (mark j) N)) s (X.window elapsed) es z fin)
    (closed : Closed P X.pub z fin live) :
    Model X (chunkBits es) (chunkSign (some false) es)
      (X.guard (Finish.frame (TeamSite.Endpoint.closeMode live) z.reg fin.elapsed) = true ∧ X.sorted es)
      (budget X N es) := by
  let sg := chunkSign (some false) es
  let body := TimedBudget.body m g (TimedBudget.meterCoefficient m g) N es
  obtain ⟨t,ht,pre,read,meter⟩ := start_live X s elapsed inputFrame safe (chunkBits es)
  have sc := X.windowSafe elapsed safe
  have cr : startBank X ∘ loopPort ∘ TeamSite.Port.clock = (X.window elapsed).bank X.pub s := by
    rw [← Function.comp_assoc,read]; exact X.loopBank_clock ..
  obtain ⟨t',out,ht',ch,wr,cb,fr⟩ := TimedProcessor.close_complete P X.pub lib mark N X.last chunk live closed
    (some false) X.initial (startBank X) [] sc cr (read ▸ X.loopBank_work s elapsed) meter X.space
  rw [List.append_nil] at ch
  let ordinary := out ∘ TeamClocked.Port.user
  let localBank := ordinary ∘ Processor.endpoint
  obtain ⟨stream,payload,tmp⟩ := endpoint_streams X fr
  have fc : fin.cap = X.cap := (chunk.clock sc).2.2.2.2.2.2
  obtain ⟨time,htime,b,endRun,preserve⟩ := TeamSite.Endpoint.close_run P oldLib sg live X.last X.pub z.logged
    fin.block fin.global fin.elapsed X.cap [] [] localBank (fun i => by rw [← fc]; exact congrFun cb i) payload tmp
  rw [show localBank .outgoing = X.base .outgoing from stream] at endRun
  let after := installStacks Processor.endpoint ordinary b
  let full := installStacks TeamClocked.Port.user out after
  have ep := Processor.endpoint_replay P oldLib endRun ordinary rfl
  have post := postlude_run P lib mark ep (by trivial) out
  rw [installStacks_eq (fun _ _ => TeamClocked.Port.user.inj) out ordinary (fun _ => rfl)] at post
  have underlying : full ∘ TeamClocked.Port.user = after :=
    funext fun i => installStacks_at (fun _ _ => TeamClocked.Port.user.inj) out after i
  have route : Processor.RouteReady n X.fields X.primary X.secondary ordinary := by
    dsimp only [ordinary]
    rw [← endpoint_frame X fr]
    exact X.route.installEndpoint localBank
  have hb : RecordBuffer.Holds X.hw₂ (2^e) (X.slots es) (full ∘ TeamClocked.Port.user ∘ Layout.buffer) := by
    have same : full ∘ TeamClocked.Port.user ∘ Layout.buffer = (out ∘ loopPort) ∘ probe ∘ TeamProbeEmit.Port.buffer := by
      funext i
      exact (congrFun underlying (Layout.buffer i)).trans ((installStacks_at Processor.endpoint_injective ordinary b
        (.site (probe (.buffer i)))).trans (preserve (probe (.buffer i))))
    rw [same,Processor.Row.Context.slots,inputFrame]
    exact wr.buffer
  rw [X.guard_frame]
  apply finish X es sg _ body _ ((pre.trans ch).trans post) (underlying ▸ route.installEndpoint b) hb
  change t' ≤ body at ht'
  unfold Processor.Budget.endpoint
  have hc := Nat.mul_le_mul_right (w+1) (show 7*r+40 ≤ 7*r+45 by omega)
  omega

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowFrame

/-! # Control and register preservation of the native per-role declaration checks

The inner tallies retain the outer loop cursors, both saved addresses, and the
fixed data used by the following comparison. The full row verifiers include
the header installation and restore the caller's vertex cursor before returning.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open Constants

/-- Fixed arithmetic literals only write register 58. -/
private theorem literalKeeps (bits : List Bool) (k : Reg) (ne : k ≠ 58) : (literal bits).keeps k = true := by
  induction bits with
  | nil => simp [literal,Code.keeps,ne]
  | cons b bs ih => cases b <;> simp [literal,Code.keeps,ne,ih]

private theorem detOfUnsigned (c : Code) (h : c.unsigned = true) : c.deterministic = true := by
  induction c <;> simp_all [Code.unsigned,Code.deterministic]

private theorem candidatesKeep (n : ℕ) (k : Reg) (hk : k ∈ ([0,1,5,9,22,23,59,61] : List Reg)) :
    (Owned.packetCandidate n).keeps k = true ∧ (Owned.singleCandidate n).keeps k = true := by
  induction n with
  | zero =>
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  | succ n ih =>
    have unfoldCandidate :
        (Owned.packetCandidate (n+1)).keeps k = ((Owned.packetCandidate n).keeps k && true) ∧
        (Owned.singleCandidate (n+1)).keeps k = (Owned.singleCandidate n).keeps k := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
    simp only [unfoldCandidate.1,unfoldCandidate.2,Bool.and_true,ih,and_self]

/-- Each scalar orientation preserves the row verifier's persistent word registers. -/
theorem diagonalTally_keeps (n : ℕ) (k : Reg) (hk : k ∈ ([0,1,5,9,22,23,59,61] : List Reg)) :
    (SingleTally.oriented n).keeps k = true := by
  have h := (candidatesKeep n k hk).2
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals change ((Owned.singleCandidate n).keeps _ && true) = true
  all_goals simpa only [Bool.and_true] using h

/-- The packet loop and both scalar orientations preserve all the words needed
at the final comparison, including the saved claim address and vertex cursor. -/
theorem strictTally_keeps (n : ℕ) (k : Reg) (hk : k ∈ ([0,1,5,9,22,23,59,61] : List Reg)) :
    (DeclaredRow.strict n).keeps k = true := by
  have p := (candidatesKeep n k hk).1
  have s := diagonalTally_keeps n k hk
  have expand : (DeclaredRow.strict n).keeps k =
      (((Owned.packetCandidate n).keeps k && true) &&
        ((SingleTally.oriented n).keeps k && (SingleTally.oriented n).keeps k)) := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  simp only [expand,p,s,Bool.and_true]

private theorem setupKeeps (n b h K s : ℕ) (k : Reg) (hk : k = 22 ∨ k = 23) :
    (setup n b h K s).keeps k = true := by
  rcases hk with rfl|rfl
  all_goals
    simp (config := {decide := true}) [setup,prime,metadata,OwnedRowSetup.parameters,pushLiteral,
      Code.block,Code.keeps,literalKeeps]

/-- The complete strict-row verifier never assigns either outer unordered-pair loop register. -/
theorem strictChecked_keeps (n b h K s : ℕ) (k : Reg) (hk : k = 22 ∨ k = 23) :
    (strictChecked n b h K s).keeps k = true := by
  have su := setupKeeps n b h K s k hk
  have t := DeclaredRow.strict_keeps n k hk
  rcases hk with rfl|rfl
  all_goals change ((setup n b h K s).keeps _ && (true && ((DeclaredRow.strict n).keeps _ && true))) = true
  all_goals simp only [su,t,Bool.and_true]

/-- The complete diagonal-row verifier preserves the same outer cursor and bound. -/
theorem diagonalChecked_keeps (n b h K s : ℕ) (k : Reg) (hk : k = 22 ∨ k = 23) :
    (diagonalChecked n b h K s).keeps k = true := by
  have su := setupKeeps n b h K s k hk
  have t := DeclaredRow.diagonal_keeps n k hk
  rcases hk with rfl|rfl
  all_goals change ((setup n b h K s).keeps _ && (true && ((SingleTally.oriented n).keeps _ && true))) = true
  all_goals simp only [su,t,Bool.and_true]

private theorem candidates (n : ℕ) :
    (Owned.packetCandidate n).unsigned = true ∧ (Owned.singleCandidate n).unsigned = true ∧
    (Owned.packetCandidate n).withoutAccept = true ∧ (Owned.singleCandidate n).withoutAccept = true := by
  induction n with
  | zero => decide
  | succ n ih =>
    change ((Owned.packetCandidate n).unsigned && true) = true ∧ (Owned.singleCandidate n).unsigned = true ∧
      ((Owned.packetCandidate n).withoutAccept && true) = true ∧ (Owned.singleCandidate n).withoutAccept = true
    simpa only [Bool.and_true] using ih

/-- The singleton tally uses positive, choice-free instructions. -/
theorem diagonalTally_unsigned (n : ℕ) : (SingleTally.oriented n).unsigned = true := by
  change ((Owned.singleCandidate n).unsigned && true) = true
  simp [(candidates n).2.1]

/-- The complete strict tally uses positive, choice-free instructions. -/
theorem strictTally_unsigned (n : ℕ) : (DeclaredRow.strict n).unsigned = true := by
  change (((Owned.packetCandidate n).unsigned && true) &&
    ((SingleTally.oriented n).unsigned && (SingleTally.oriented n).unsigned)) = true
  simp [(candidates n).1,diagonalTally_unsigned]

/-- Every returning execution of the singleton tally is deterministic. -/
theorem diagonalTally_deterministic (n : ℕ) : (SingleTally.oriented n).deterministic = true :=
  detOfUnsigned _ (diagonalTally_unsigned n)

/-- Every returning execution of the strict tally is deterministic. -/
theorem strictTally_deterministic (n : ℕ) : (DeclaredRow.strict n).deterministic = true :=
  detOfUnsigned _ (strictTally_unsigned n)

private theorem diagonalTallyReturns (n : ℕ) : (SingleTally.oriented n).withoutAccept = true := by
  change ((Owned.singleCandidate n).withoutAccept && true) = true
  simp [(candidates n).2.2.2]

private theorem strictTallyReturns (n : ℕ) : (DeclaredRow.strict n).withoutAccept = true := by
  change (((Owned.packetCandidate n).withoutAccept && true) &&
    ((SingleTally.oriented n).withoutAccept && (SingleTally.oriented n).withoutAccept)) = true
  simp [(candidates n).2.2.1,diagonalTallyReturns]

private theorem setupUnsigned (n b h K s : ℕ) : (setup n b h K s).unsigned = true := by
  simp (config := {decide := true}) [setup,prime,metadata,pushLiteral,OwnedRowSetup.parameters_unsigned,
    Code.block,Code.unsigned,(literal_unsigned _).1]

private theorem setupReturns (n b h K s : ℕ) : (setup n b h K s).withoutAccept = true := by
  simp (config := {decide := true}) [setup,prime,metadata,pushLiteral,OwnedRowSetup.parameters,
    Code.block,Code.withoutAccept,(literal_unsigned _).2]

/-- The complete strict-row verifier emits only unsigned, choice-free events. -/
theorem strictChecked_unsigned (n b h K s : ℕ) : (strictChecked n b h K s).unsigned = true := by
  change ((setup n b h K s).unsigned && (true && ((DeclaredRow.strict n).unsigned && true))) = true
  simp [setupUnsigned,strictTally_unsigned]

/-- The complete diagonal-row verifier emits only unsigned, choice-free events. -/
theorem diagonalChecked_unsigned (n b h K s : ℕ) : (diagonalChecked n b h K s).unsigned = true := by
  change ((setup n b h K s).unsigned && (true && ((SingleTally.oriented n).unsigned && true))) = true
  simp [setupUnsigned,diagonalTally_unsigned]

/-- The whole strict role returns to its continuation on a successful execution. -/
theorem strictChecked_withoutAccept (n b h K s : ℕ) : (strictChecked n b h K s).withoutAccept = true := by
  change ((setup n b h K s).withoutAccept && (true && ((DeclaredRow.strict n).withoutAccept && true))) = true
  simp [setupReturns,strictTallyReturns]

/-- The whole diagonal role returns to its continuation on a successful execution. -/
theorem diagonalChecked_withoutAccept (n b h K s : ℕ) : (diagonalChecked n b h K s).withoutAccept = true := by
  change ((setup n b h K s).withoutAccept && (true && ((SingleTally.oriented n).withoutAccept && true))) = true
  simp [setupReturns,diagonalTallyReturns]

/-- The complete strict-row verifier has at most one returning execution. -/
theorem strictChecked_deterministic (n b h K s : ℕ) : (strictChecked n b h K s).deterministic = true :=
  detOfUnsigned _ (strictChecked_unsigned n b h K s)

/-- The complete diagonal-row verifier has at most one returning execution. -/
theorem diagonalChecked_deterministic (n b h K s : ℕ) : (diagonalChecked n b h K s).deterministic = true :=
  detOfUnsigned _ (diagonalChecked_unsigned n b h K s)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPacketPreservation

/-! # Retaining already scattered vertices when both endpoint groups share a team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.Owned Physical.VertexIndex VPVNP.MotifBase VPVNP.BurstRAM DiagonalResidueRAM Tally
open RoutingISA.OwnedVertex (bankAt)

/-- A reserved unused slot has no physical store. Its original word survives the list of opcodes. -/
theorem image_unused {w : ℕ} (ps : List Position) (dst : ℕ) (m : Memory w) (k : Fin ps.length)
    (none : ps[k].value = Option.none) : image ps dst m (dst+k.val) = m (dst+k.val) := by
  induction ps generalizing dst m with
  | nil => exact Fin.elim0 k
  | cons p ps ih =>
    refine Fin.cases ?_ (fun j => ?_) k none
    · intro h
      have e : p.value = Option.none := h
      rw [image,image_outside _ _ _ (Or.inl (by simp)),Position.write,e]
    · intro h
      have preserved := ih (dst+1) (p.write dst m) j h
      have other : p.write dst m (dst+1+j.val) = m (dst+1+j.val) := by
        cases p <;> simp [Position.write,Position.value,Function.update_of_ne (show dst+1+j.val ≠ dst by omega)]
      simpa [image,Nat.add_assoc,Nat.add_comm 1] using preserved.trans other

namespace PacketRowData

variable {n d blocks b h K s w : ℕ} (D : PacketRowData n d blocks b h K s)

private theorem visit_keeps_body (p : Packet n d blocks) (z : State w) (hw : 0 < w)
    (q : BodySlot n b h s) (bit : Bool)
    (ok : (ownedPosition (D.select p) D.axis (ownerBit D.axis p.1.2 D.high) (D.demand p) (D.supply p) q).value ∈
      ([some bit,none] : List (Option Bool)))
    (old : (z.mem (bankAt D.base D.stride p+selectorWidth n K h+(bodyOrder n b h s q).val)).val = bit.toNat) :
    ((D.visit p z).mem (bankAt D.base D.stride p+selectorWidth n K h+(bodyOrder n b h s q).val)).val = bit.toNat := by
  let base := bankAt D.base D.stride p
  let sel := image (selectorPositions (D.select p)) base z.mem
  let j := bodyOrder n b h s q
  have len : (D.body p).length = bodyWidth n b h s := List.length_ofFn
  let k : Fin (D.body p).length := ⟨j.val, by rw [len]; exact j.isLt⟩
  have state : (D.body p)[k].value ∈ ([some bit,none] : List (Option Bool)) := by
    simpa only [body,bodyPositions,List.getElem_ofFn,Fin.getElem_fin,k,j,Fin.eta,Equiv.symm_apply_apply] using ok
  change (image (D.body p) (base+selectorWidth n K h) sel (base+selectorWidth n K h+k.val)).val = bit.toNat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at state
  obtain assigned | skipped := state
  · rw [image_at _ _ _ k assigned]
    exact Nat.mod_eq_of_lt (bit.toNat_le.trans_lt (one_lt_pow₀ (by decide) hw.ne'))
  · rw [image_unused _ _ _ k skipped]
    have pre : (selectorPositions (D.select p)).length = selectorWidth n K h := List.length_ofFn
    have stay := image_outside (selectorPositions (D.select p)) base z.mem (a := base+selectorWidth n K h+k.val)
      (Or.inr (by rw [pre]; omega))
    exact (congrArg Fin.val stay).trans old

/-- Visiting the same packet from either symbol side preserves every previously correct
vertex lookup. Crossing and selector words are shared, and an unused local slot has no store. -/
theorem visit_preserves_vertexAt (p : Packet n d blocks) (v : Vertex (n+1)) (z : State w)
    (hw : 0 < w)
    (old : VertexAt z.mem (bankAt D.base D.stride p) (D.select p) v (D.demand p) (D.supply p)) :
    VertexAt (D.visit p z).mem (bankAt D.base D.stride p) (D.select p) v (D.demand p) (D.supply p) := by
  let base := bankAt D.base D.stride p
  constructor
  · intro j
    have body := image_outside (D.body p) (base+selectorWidth n K h) (image (selectorPositions (D.select p)) base z.mem)
      (a := base+j.val) (Or.inl (Nat.add_lt_add_left j.isLt base))
    exact (congrArg Fin.val body).trans ((selectorImage_stored z.mem base (D.select p) (one_lt_pow₀ (by decide) hw.ne')) j)
  · intro e atV j
    rw [← bodyOrder_end (s := s) e j,← Nat.add_assoc]
    apply D.visit_keeps_body p z hw (.inl (e,j))
    · simp only [ownedPosition]; split_ifs <;> simp [Position.value]
    · rw [Nat.add_assoc,bodyOrder_end]
      exact old.demand e atV j
  · intro e atV j
    let k : Fin (h*s) := ⟨j.val,j.isLt.trans_le (supplyWidth_le (D.select p) e s)⟩
    rw [show j.val = k.val from rfl,← bodyOrder_supply (b := b) e k,← Nat.add_assoc]
    apply D.visit_keeps_body p z hw (.inr (e,k))
    · simp only [ownedPosition,dite_eq_left (show k.val < payload (onEdge s) (D.select p).2 e from j.isLt)]
      split_ifs <;> simp [Position.value,k]
    · rw [Nat.add_assoc,bodyOrder_supply]
      exact old.supply e atV j

/-- Every prefix of a subsequent oriented row preserves a previously correct vertex. -/
theorem before_preserves_vertexAt (p : Packet n d blocks) (v : Vertex (n+1)) (m : Memory w) (hw : 0 < w)
    (stride : bankWidth n b h K s ≤ D.stride)
    (old : VertexAt m (bankAt D.base D.stride p) (D.select p) v (D.demand p) (D.supply p))
    (k : ℕ) (hk : k ≤ packetTrials n d blocks) :
    VertexAt (D.before m k).mem (bankAt D.base D.stride p) (D.select p) v (D.demand p) (D.supply p) := by
  apply D.before_invariant m (fun m => VertexAt m (bankAt D.base D.stride p) (D.select p) v (D.demand p) (D.supply p)) old _ k hk
  intro q _ z previous
  by_cases eq : p = q
  · subst q; exact D.visit_preserves_vertexAt p v z hw previous
  constructor
  · intro j
    have bound : j.val < bankWidth n b h K s := by unfold bankWidth supplyBase; have := j.isLt; omega
    exact (congrArg Fin.val (D.visit_other_bank p q eq z stride ⟨_,bound⟩)).trans (previous.selector j)
  · intro e atV j
    have bound := (demandOffset_range (K := K) e j).2
    have below : demandOffset n b h K e j < bankWidth n b h K s := by unfold bankWidth; omega
    exact (congrArg Fin.val (D.visit_other_bank p q eq z stride ⟨_,below⟩)).trans (previous.demand e atV j)
  · intro e atV j
    exact (congrArg Fin.val (D.visit_other_bank p q eq z stride ⟨_,(supplyOffset_range (b := b) (D.select p) e j).2⟩)).trans
      (previous.supply e atV j)

end PacketRowData
end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowMetadata

/-! # Writing the physical packet-tally descriptor for a local declaration row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open Cube Cube.Tally VPVNP.BurstRAM Constants

/-- First descriptor address immediately after the sparse packet-trial reservation. -/
def metadataHead (base trials radix stride : ℕ) := base+trials*radix*stride

/-- Complete eight-word physical metadata in consecutive write order. -/
def metadataWords (n K h row head s : ℕ) : List ℕ := [
  selectorWidth n K h,Fintype.card (Selector n K h),Fintype.card (Edge (n+1)),
  row,n+1,head+8,h,s]

private theorem push_eval (src : Reg) (p : Arg → ℕ) (z : NatState) (one : z.reg 1 = 1) :
    (push src).fixedEval p z =
      ⟨Function.update z.reg 51 (z.reg 51+1),Function.update z.mem (z.reg 51) (z.reg src)⟩ := by
  simp [push,Code.block,Code.fixedEval,Code.evalNat,addressOp,one]

private theorem push_safe (src : Reg) (p : Arg → ℕ) (z : NatState) {w : ℕ}
    (one : z.reg 1 = 1) (room : z.reg 51+1 < 2^w) : (push src).fixedSafe w p z := by
  simp [push,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,addressOpFits,one,room]

private theorem lit_eval (x w : ℕ) (p : Arg → ℕ) (z : NatState)
    (one : z.reg 1 = 1) (unit : z.reg 57 = 1) (fits : x < 2^w) :
    (pushLiteral x).fixedEval p z = ⟨Function.update (Function.update z.reg 58 x) 51 (z.reg 51+1),
      Function.update z.mem (z.reg 51) x⟩ := by
  simp (config := {decide:=true}) [pushLiteral,Code.fixedEval,(literal_word_effect x w p z unit fits).2,push_eval,one]

private theorem lit_safe (x w : ℕ) (p : Arg → ℕ) (z : NatState)
    (one : z.reg 1 = 1) (unit : z.reg 57 = 1) (fits : x < 2^w) (room : z.reg 51+1 < 2^w) :
    (pushLiteral x).fixedSafe w p z := by
  obtain ⟨safe,value⟩ := literal_word_effect x w p z unit fits
  simp (config := {decide:=true}) [pushLiteral,Code.fixedSafe,value,safe,push_safe,one,room]

private theorem secondary_eval (p : Arg → ℕ) (z : NatState) :
    (CubeLengths.field 9 0).fixedEval p z =
      ⟨Function.update (Function.update (Function.update z.reg 63 0) 62 (z.mem (p 0+63)))
        9 (z.mem (z.mem (p 0+63))),z.mem⟩ := by
  simp (config := {decide:=true}) [CubeLengths.field,Code.block,Code.fixedEval,Code.evalNat,addressOp,readFrame_fixedEval]
  funext j
  by_cases h9 : j = 9 <;> by_cases h62 : j = 62 <;> by_cases h63 : j = 63 <;> simp_all

private theorem secondary_safe (p : Arg → ℕ) (z : NatState) (w : ℕ)
    (hf : p 0+63 < 2^w) (hh : z.mem (p 0+63) < 2^w) : (CubeLengths.field 9 0).fixedSafe w p z := by
  simp (config := {decide:=true}) [CubeLengths.field,Code.block,readFrame,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,
    Code.evalNat,addressOpFits,addressOp,hf,hh]
  omega

/-- The eight table entries give exactly the packet tally's checked header. -/
theorem metadataWords_header (n K h row head s : ℕ) (m : ℕ → ℕ) :
    PacketTally.Header (Constants.image head (metadataWords n K h row head s) m) head n K h row (head+8) s := by
  have field (k : Fin 8) := Constants.image_at head (metadataWords n K h row head s) m
    (⟨k.val,k.isLt⟩ : Fin (metadataWords n K h row head s).length)
  exact ⟨field 0,field 1,field 2,field 3,field 4,field 5,field 6,field 7⟩

/-- The local row's descriptor writer fetches the true H[0], issues all eight consecutive
stores, restores the descriptor and subtotal pointers, and leaves all other addresses alone.
The two actual frame reads are below the descriptor reservation. -/
theorem metadata_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w)
    (n K h s base trials radix stride header row : ℕ)
    (one : readings r 1 = 1) (dim : readings r 5 = n) (bits : readings r 8 = selectorWidth n K h)
    (count : readings r 9 = Fintype.card (Selector n K h)) (rad : readings r 11 = radix)
    (span : readings r 16 = stride) (bank : readings r 17 = base) (steps : readings r 19 = trials)
    (unit : readings r 57 = 1)
    (primary : readings m ((pub 0).val+63) = header) (secondary : readings m header = row)
    (primaryBefore : (pub 0).val+63 < metadataHead base trials radix stride)
    (headerBefore : header < metadataHead base trials radix stride)
    (productFit : trials*radix < 2^w)
    (room : metadataHead base trials radix stride + 8 + h < 2^w)
    (edgesFit : Fintype.card (Edge (n+1)) < 2^w) (axesFit : n+1 < 2^w) (sFit : s < 2^w) :
    let head := metadataHead base trials radix stride
    BoundedRun pub mac (metadata n h s) r m (metadata n h s).slots (fun z =>
      z.reg 8 = head ∧ z.reg 9 = row ∧ PacketTally.Header z.mem head n K h row (head+8) s ∧
      (∀ a, a < head ∨ head+8 ≤ a → z.mem a = readings m a) ∧
      (∀ j : Reg, j ∉ ([8,9,50,51,53,58,62,63] : List Reg) → z.reg j = readings r j)) := by
  intro head
  let p := readings pub
  let st := NatState.ofWords r m
  have r8 : st.reg 8 = selectorWidth n K h := bits
  have r9 : st.reg 9 = Fintype.card (Selector n K h) := count
  have r11 : st.reg 11 = radix := rad
  have r16 : st.reg 16 = stride := span
  have r17 : st.reg 17 = base := bank
  have r19 : st.reg 19 = trials := steps
  have r1 : st.reg 1 = 1 := one
  have r57 : st.reg 57 = 1 := unit
  have r5 : st.reg 5 = n := dim
  let A := p 0+63
  have hA : A < head := primaryBefore
  have hH : header < head := headerBefore
  have atA : st.mem A = header := primary
  have atH : st.mem header = row := secondary
  have hRoom : head+8+h < 2^w := room
  have space (k : ℕ) (hk : k ≤ 8) : head+k < 2^w := by omega
  have noA (k : ℕ) : A ≠ head+k := by omega
  have noH (k : ℕ) : header ≠ head+k := by omega
  have termEq : base+trials*radix*stride = head := rfl
  have mulFit : trials*radix*stride < 2^w := by omega
  have fitH : h < 2^w := by omega
  have fitA : A < 2^w := by omega
  have fitHeader : header < 2^w := by omega
  have rd (z : NatState) := secondary_eval p z
  have lv (x : ℕ) (z : NatState) := lit_eval x w p z
  have ls (x : ℕ) (z : NatState) := lit_safe x w p z
  simp at edgesFit
  have hv : 8 < 2^w := by omega
  have headFit : head < 2^w := by omega
  have belowA : A ≠ head := Nat.ne_of_lt hA
  have belowH : header ≠ head := Nat.ne_of_lt hH
  have aeq : p 0+63 = A := rfl
  have safe : (metadata n h s).fixedSafe w p st := by
    simp (config := {decide:=true,maxDischargeDepth:=20}) [metadata,beginHeader,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,push_eval,push_safe,lv,ls,rd,secondary_safe,r1,r5,r8,r9,r11,r16,r17,r19,r57,Nat.add_assoc,
      termEq,aeq,atA,atH,belowA,belowH,noA,noH,space,headFit,productFit,mulFit,hv,fitH,fitA,fitHeader,edgesFit,axesFit,sFit]
  obtain ⟨es,t,mt,run,cost,out⟩ := (metadata n h s).runFixed pub mac r m safe
  have eval : NatState.ofWords t mt = (metadata n h s).fixedEval p st := out
  let ws := metadataWords n K h row head s
  have results : (NatState.ofWords t mt).reg 8 = head ∧ (NatState.ofWords t mt).reg 9 = row ∧
      (NatState.ofWords t mt).mem = Constants.image head ws st.mem := by
    rw [eval]
    simp (config := {decide:=true,maxDischargeDepth:=20}) [metadata,beginHeader,Code.block,Code.fixedEval,Code.evalNat,addressOp,push_eval,
      lv,rd,r1,r5,r8,r9,r11,r16,r17,r19,r57,Nat.add_assoc,termEq,aeq,atA,atH,belowA,belowH,noA,noH,fitH,edgesFit,sFit,
      ws,metadataWords,Constants.image]
  obtain ⟨out8,out9,image⟩ := results
  refine ⟨es,t,mt,run,cost,out8,out9,image ▸ metadataWords_header n K h row head s st.mem,?_,?_⟩
  · intro a ha
    rw [image]
    exact Constants.image_outside head ws _ _ ha
  · intro j hj
    have keepsLit (bs : List Bool) (hn : j ≠ 58) : (literal bs).keeps j = true := by
      induction bs with
      | nil => simpa only [literal,Code.keeps,decide_eq_true_eq] using hn
      | cons b bs ih => cases b <;> simp [literal,Code.keeps,ih,hn]
    have ne := hj
    simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at ne
    obtain ⟨h8,h9,h50,h51,h53,h58,h62,h63⟩ := ne
    apply congrArg Fin.val (run.keepsReg ?_)
    simp [metadata,beginHeader,Code.block,push,pushLiteral,CubeLengths.field,readFrame,Code.keeps,
      h8,h9,h50,h51,h53,h62,h63,keepsLit _ h58]

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end
