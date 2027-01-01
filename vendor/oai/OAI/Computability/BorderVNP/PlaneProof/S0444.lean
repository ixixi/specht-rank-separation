module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0438
public import OAI.Computability.BorderVNP.PlaneProof.S0194
public import OAI.Computability.BorderVNP.PlaneProof.S0245
public import OAI.Computability.BorderVNP.PlaneProof.S0320
public import OAI.Computability.BorderVNP.PlaneProof.S0149
public import OAI.Computability.BorderVNP.PlaneProof.S0382
public import OAI.Computability.BorderVNP.PlaneProof.S0365
public import OAI.Computability.BorderVNP.PlaneProof.S0248
public import OAI.Computability.BorderVNP.PlaneProof.S0276
public import OAI.Computability.BorderVNP.PlaneProof.S0426
public import OAI.Computability.BorderVNP.PlaneProof.S0374
public import OAI.Computability.BorderVNP.PlaneProof.S0347
public import OAI.Computability.BorderVNP.PlaneProof.S0242
public import OAI.Computability.BorderVNP.PlaneProof.S0220
public import OAI.Computability.BorderVNP.PlaneProof.S0426B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockRuns

/-! # Measured native grouping work on the actual boundary memories

The eleven boundary checks are the frame reads, representability and
non-aliasing premises of the individual word programs. A failed validation
has no returning run. Every returning execution with the indicated layout
satisfies the clock derived from the counted native loops.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube

/-- Concrete placements of the public arrays at their stages. -/
structure Placements where
  /-- Processed cable interval directory. -/
  intervals : NativeIntervals.Layout
  /-- Scalar data used to install the secondary header. -/
  header : CubeHeaderInstall.Inputs
  /-- Base of the copied broadcast. -/
  broadcast : ℕ
  /-- Address of the little-endian powers table. -/
  powers : ℕ
  /-- Histogram of local traffic by symbol. -/
  groups : GroupWeights.Layout
  /-- Owner and team load arrays. -/
  teams : TeamNative.Layout
  /-- True per-team exterior budget. -/
  exterior : ℕ
  /-- Computed two-word cell entries. -/
  banks : CellBanks.Layout
  /-- The full product-label pair directory. -/
  pairs : PairDirectory.Layout
  /-- Shared intervals appended to the data demand prefix. -/
  shared : SharedRows.Layout

private theorem bounded_cost {w k : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} {post : NatState → Prop} (r : Runs pub mac c s m es t mt)
    (det : c.deterministic=true) (b : BoundedRun pub mac c s m k post) : traceCost es ≤ k := by
  obtain ⟨fs,u,mu,r',h,_⟩ := b
  obtain ⟨rfl,_,_⟩ := r'.unique_of_deterministic det r
  exact h

private theorem checked_cost {w k : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} {ok : Prop} {post : NatState → Prop} (r : Runs pub mac c s m es t mt)
    (det : c.deterministic=true) (test : TestRun pub mac c s m k ok post) : traceCost es ≤ k :=
  bounded_cost r det (test.complete (test.sound r).1)

/-- A word fragment and its clock derived from raw operands at entry. -/
structure Pass {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) where
  /-- Native instructions. -/
  code : Code
  /-- Computed allowance. -/
  ticks : ℕ
  /-- Required addresses, field contents and representable values. -/
  ready : Memory w → Prop
  /-- Bound on every returning execution at a ready memory. -/
  measured : ∀ {s m es t mt}, ready m → Runs pub mac code s m es t mt → traceCost es ≤ ticks

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- The actual frame satisfies each successive operand precondition on all
memories returned by the preceding fragments. -/
def AtEntries : List (Pass pub mac) → Bank w → Memory w → Prop
  | [], _, _ => True
  | p :: ps, s, m => p.ready m ∧ ∀ es t mt, Runs pub mac p.code s m es t mt → AtEntries ps t mt

private theorem block_cost (ps : List (Pass pub mac)) (nonempty : ps ≠ []) {s m es t mt}
    (ready : AtEntries pub mac ps s m) (run : Runs pub mac (.block (ps.map Pass.code)) s m es t mt) :
    traceCost es ≤ (ps.map Pass.ticks).sum := by
  induction ps generalizing s m es t mt with
  | nil => contradiction
  | cons p tail ih =>
    cases tail with
    | nil => simpa using p.measured ready.1 run
    | cons q qs =>
      obtain ⟨e,u,mu,f,rfl,first,rest⟩ := CellDispatch.seq_split run
      simpa only [traceCost,VPVNP.RAMBuckets.cost_append,List.map_cons,List.sum_cons] using
        Nat.add_le_add (p.measured ready.1 first) (ih (by simp) (ready.2 e u mu first) rest)

private def labels (z : ℕ) (m₀ : Memory w) : Pass pub mac :=
  let base := (pub 0).val
  let old := readings m₀
  let l := LabelIndex.layout base old
  let lab := old (base+48)
  ⟨LabelIndex.directoryProgram,LabelIndex.directoryTicks l z old,fun m =>
    m=m₀ ∧ LabelIndex.Endpoints l old ∧ LabelIndex.Allocated l ∧ l.labels=z+1 ∧
    lab+l.cells ≤ l.heads ∧ base+56 < l.heads ∧ l.dataMean+l.labels ≤ 2^w ∧
    LabelIndex.wordEnvelope l.labels (LabelIndex.inputWidth l old) < 2^w,
    by
      rintro s m es t mt ⟨rfl,ep,alloc,sz,sep,frame,room,cap⟩ run
      obtain ⟨fs,u,mu,other,b,_⟩ := LabelIndex.native_table_codes pub mac z s m ep alloc sz sep frame room cap
      obtain ⟨rfl,_,_⟩ := other.unique_of_deterministic LabelIndex.directoryProgram_deterministic run
      exact b⟩

private def intervals (l : LabelIndex.Layout) (p : Placements) : Pass pub mac :=
  let i := p.intervals
  ⟨NativeIntervals.prepare,NativeIntervals.setup.slots+(4*l.labels^2+2)+(2+l.cableCount*(NativeIntervals.cableStep.slots+1)),
    fun m => i.Fits w (readings m) ∧ (pub 0).val=i.frame ∧ i.Fields (readings m) ∧ i.alphabet=l.labels ∧ i.count=l.cableCount,
    by
      rintro s m es t mt ⟨fit,base,fields,z,rows⟩ run
      simpa only [← z,← rows] using bounded_cost run (by decide) (NativeIntervals.run_prepare pub mac i s m fit base fields)⟩

private def powers (p : Placements) : Pass pub mac :=
  let d := p.header.d
  let a := p.header.a
  ⟨CubePowers.install,16+5*a,fun m =>
    readings m (readings pub 0+59)=d ∧ readings m (readings pub 0+60)=a ∧
    readings m (readings pub 0+62)=p.powers ∧ 1 ≤ d ∧ readings pub 0+62 < 2^w ∧ p.powers+a < 2^w ∧ d^a < 2^w,
    by
      rintro s m es t mt ⟨hd,ha,hb,positive,base,room,count⟩ run
      exact bounded_cost run (by decide) (CubePowers.install_run pub mac s m d a p.powers hd ha hb positive base room count)⟩

private def installHeader (n bits : ℕ) (p : Placements) : Pass pub mac :=
  let h := p.header
  ⟨CubeHeaderInstall.install n bits,h.cost n bits,fun m => h.Loaded (readings pub) (readings m) ∧ h.Fits w n bits (readings pub 0),
    by
      rintro s m es t mt ⟨load,fit⟩ run
      exact bounded_cost run (CubeHeaderInstall.install_deterministic ..) (CubeHeaderInstall.install_run pub mac s m h load fit)⟩

private def decodeHeader (p : Placements) : Pass pub mac :=
  let d := p.header.decoder p.broadcast
  ⟨HeaderDecode.program,HeaderDecode.cost d + HeaderTotals.cost d.a (d.d*d.d),fun m =>
    HeaderDecode.Fits d w ∧ HeaderDecode.AtFrame d (readings pub) (readings m) ∧
    readings pub 0+63 < 2^w ∧ d.header+12 < 2^w ∧ d.totals+d.a ≤ 2^w ∧
    (d.dense+d.entries ≤ d.totals ∨ d.totals+d.a ≤ d.dense) ∧ d.d*d.d*d.cap < 2^w,
    by
      rintro s m es t mt ⟨fit,fields,base,header,totals,apart,sumFits⟩ run
      exact checked_cost run (by decide) (HeaderDecode.program_run _ _ _ fit fields base header totals apart sumFits)⟩

private def minimum (p : Placements) : Pass pub mac :=
  ⟨CubeLengths.minimum,CubeLengths.minSetup.slots+CubeLengths.pivot.slots+p.header.a*(CubeLengths.minBody.slots+1)+2,
    fun m => CubeLengths.Fits w (readings pub) (readings m) ∧
      (CubeLengths.layout (readings pub) (readings m)).coordinates=p.header.a,
    by
      rintro s m es t mt ⟨fit,axes⟩ run
      simpa only [axes] using checked_cost run (by decide) (CubeLengths.minimum_run s m fit)⟩

private def assign (p : Placements) : Pass pub mac :=
  let g := p.groups
  let t := p.teams
  let X := p.exterior
  ⟨GroupWeights.checkedSchedule,GroupWeights.checkedTicks g t,fun m =>
    readings pub 0=g.frame ∧ GroupWeights.CheckedFrame g t (readings m) w X ∧
    ∑ i ∈ Finset.range g.groups,g.weight (readings m) i < 2^w,
    by
      rintro s m es u mu ⟨base,h,sumFits⟩ run
      let first := GroupWeights.run_schedule pub mac g t s m base h.fields h.setup h.fits h.allocated h.frameFit h.frame
        h.groups h.weights h.keepAssign sumFits
      let test := GroupWeights.checked_test pub mac g t s m X first _ rfl (base ▸ h.budgetFields)
        (base ▸ h.budgetFits) (base ▸ h.keepBudget)
      exact checked_cost run (by decide) test⟩

private def cellBanks (l : LabelIndex.Layout) (p : Placements) : Pass pub mac :=
  let b := p.banks
  ⟨CellBanks.install,CellBanks.setup.slots+l.cells*15+1,fun m =>
    readings pub 0=b.frame ∧ b.Fields (readings m) ∧ b.Fits w ∧ b.cells=l.cells,
    by
      rintro s m es t mt ⟨base,fields,fit,cells⟩ run
      simpa only [cells] using bounded_cost run (by decide) (CellBanks.install_run pub mac b s m base fields fit)⟩

private def pairs (l : LabelIndex.Layout) (p : Placements) : Pass pub mac :=
  let v := p.pairs
  ⟨PairDirectory.directory,30+l.labels*l.labels*(24+27*p.header.a),fun m =>
    v.Fits w ∧ (pub 0).val=v.frame ∧ v.Fields (readings m) ∧ v.Z=l.labels ∧ v.axes=p.header.a,
    by
      rintro s m es t mt ⟨fit,base,fields,z,axes⟩ run
      simpa only [PairDirectory.Layout.count,z,axes] using
        (PairDirectory.directory_image_of_run pub mac v fit base fields run).1⟩

private def data (l : LabelIndex.Layout) : Pass pub mac :=
  ⟨Transmission.DataWriter.program,Transmission.DataWriter.setup.slots+l.deliveryCount*(Transmission.DataWriter.step.slots+1)+5,
    fun m => let d := Transmission.DataWriter.layout (readings pub) (readings m)
      (pub 0).val+72 < 2^w ∧ 0 < d.pins.teams ∧ d.pins.stride < 2^w ∧
      d.output+d.count*7 < 2^w ∧ Transmission.DataWriter.Separate d (readings m) ∧
      (∀ i < d.count, Transmission.DataWriter.RowFits w d (readings m) i) ∧ d.count=l.deliveryCount,
    by
      rintro s m es t mt ⟨base,teams,stride,endFit,apart,rowFit,count⟩ run
      obtain ⟨fs,u,other,b⟩ := Transmission.DataWriter.program_runs pub mac s m base teams stride endFit apart rowFit
      obtain ⟨rfl,_,_⟩ := other.unique_of_deterministic (by decide) run
      simpa only [count] using b⟩

private def sharedRows (p : Placements) : Pass pub mac :=
  let x := p.shared
  ⟨SharedRows.program,SharedRows.budget p.groups.groups,fun m =>
    x.Fits w (readings m) ∧ (pub 0).val=x.frame ∧ x.Fields (readings m) ∧ x.groups=p.groups.groups,
    by
      rintro s m es t mt ⟨fit,base,fields,g⟩ run
      simpa only [g] using bounded_cost run (by decide) (SharedRows.run_program pub mac x s m fit base fields)⟩

/-- The native stage checks in the precise sequence of `scheduleGroups`. -/
def passes (z n bits : ℕ) (m : Memory w) (p : Placements) : List (Pass pub mac) :=
  let l := LabelIndex.layout (pub 0).val (readings m)
  [labels pub mac z m,intervals pub mac l p,powers pub mac p,installHeader pub mac n bits p,
    decodeHeader pub mac p,minimum pub mac p,assign pub mac p,cellBanks pub mac l p,pairs pub mac l p,
    data pub mac l,sharedRows pub mac p]

/-- Every returning execution incurs at most the sum of the two measured
components. The only hypotheses on the path are the public input, word-room
and layout predicates at each preceding fragment's output. -/
theorem scheduleGroups_traceCost (z n bits : ℕ) (p : Placements) {s m es t mt}
    (ready : AtEntries pub mac (passes pub mac z n bits m p) s m)
    (run : Runs pub mac (scheduleGroups n bits) s m es t mt) :
    let l := LabelIndex.layout (pub 0).val (readings m)
    traceCost es ≤ descriptorTicks l (readings m) z p.header.a p.groups p.teams +
      declarationTicks (p.header.decoder p.broadcast) n bits := by
  let ps := passes pub mac z n bits m p
  have charged := block_cost pub mac ps (by simp [ps,passes]) ready run
  apply charged.trans_eq
  simp only [ps,passes,labels,intervals,powers,installHeader,decodeHeader,minimum,assign,cellBanks,
    pairs,data,sharedRows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    descriptorTicks,declarationTicks,CubeHeaderInstall.Inputs.cost,CubeHeaderInstall.Inputs.decoder]
  ac_rfl

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockCube

/-! # Charging the local cube passes and the packet ID loop

The number of local gadget queries is the vertex count written by the
owned-group traversal. Each strict row emits at most one vertex per trial
scanned by that role. The sum over the executing team's owner fiber bounds
all ID, reference, and five-word increment writes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube Physical TeamRowClock Finset

private theorem strictVertices_le_trials (n d blocks : ℕ) :
    TeamRows.strictVertices n d blocks ≤ Physical.Owned.packetTrials n d blocks := by
  have bin : d.choose 2 * 2 ≤ d*d := by
    rw [Nat.choose_two_right]
    exact (Nat.div_mul_le_self ..).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  calc
    TeamRows.strictVertices n d blocks = (d.choose 2*2)^n*2*blocks := by
      unfold TeamRows.strictVertices
      rw [mul_pow]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left bin n))

private theorem trials_le_scan (n d blocks cb : ℕ) :
    Physical.Owned.packetTrials n d blocks ≤ packetScan n d blocks cb := by
  unfold packetScan
  have h := sum_le_sum (s := (univ : Finset (Fin (Physical.Owned.packetTrials n d blocks))))
    (fun i _ => show 1 ≤ 6*n+22+(if Physical.Owned.packetTrialValid i then cb else 1) by omega)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  exact h.trans (Nat.le_succ _)

/-- Number of physical triples emitted up to the end of the row scan. Its
local cost bound includes precisely the rows owned by the given team. -/
theorem vertexPrefix_le_roleTicks (dispatch : TeamRowPrepare.Layout) (owner : ℕ → ℕ)
    (n blocks b h K s : ℕ) {d : ℕ} (hd : dispatch.d=d) (axis : Fin (n+1)) :
    TeamRows.vertexPrefix dispatch owner n blocks (dispatch.d*dispatch.d) ≤
      TeamRows.ticks dispatch owner (roleAt
        (physicalRoleTicks blocks b h K s axis : Fin d → Fin d → ℕ)) := by
  subst d
  let role : Fin dispatch.d → Fin dispatch.d → ℕ := physicalRoleTicks blocks b h K s axis
  unfold TeamRows.vertexPrefix TeamRows.ticks
  apply le_trans _ (Nat.le_succ _)
  apply le_trans _ (Nat.le_add_left ..)
  apply sum_le_sum
  intro q hq
  by_cases own : owner (q/dispatch.d)=dispatch.teamID
  · by_cases eq : q/dispatch.d=q%dispatch.d
    · simp [eq]
    · simp only [own,true_and,ite_true,ite_eq_left eq]
      apply le_trans _ (Nat.le_add_left ..)
      let k : Fin (dispatch.d*dispatch.d) := ⟨q,mem_range.mp hq⟩
      have unequal : k.divNat ≠ k.modNat := by
        intro h
        exact eq (congrArg Fin.val h)
      change TeamRows.strictVertices n dispatch.d blocks ≤ roleAt role q
      simp only [roleAt,dite_eq_left (mem_range.mp hq),finProdFinEquiv_symm_apply,role,physicalRoleTicks,checkedRoleTicks]
      apply le_trans _ (Nat.le_add_left ..)
      change TeamRows.strictVertices n dispatch.d blocks ≤ vertexTicks n dispatch.d blocks K h k.divNat k.modNat
      rw [vertexTicks,ite_eq_right unequal]
      exact (strictVertices_le_trials ..).trans (trials_le_scan ..)
  · simp [own]

/-- Charges of the physical reference emitter, selected ID lookup and cube
suffix appender for the number of triples in the actual directory. -/
def packetIDTicks (count width : ℕ) :=
  (DiagonalTallyPacketEmit.setup.slots+DiagonalTallyPacket.setup.slots+4+
    count*(2*(DiagonalTallyPacketEmit.descStep.slots+1)+11)+(count*width)*(DiagonalTallyPacketEmit.refStep.slots+1+8)) +
  (DiagonalTallyCubeSuffix.setup.slots+count*(DiagonalTallyCubeSuffix.step.slots+1)+1+(writeFrame 15 62 63 35).slots)

/-- Numeric packet charges include every traversed binary input address. -/
theorem packetIDTicks_eq (count width : ℕ) : packetIDTicks count width = 109+(43+33*width)*count := by
  change (43+19+4+count*(2*(8+1)+11)+(count*width)*(24+1+8))+
    (38+count*(13+1)+1+4) = _
  ring

/-- Constant for a fixed packet format and argument width, uniform in all
alphabet, ownership, packet, and cable counts. -/
def cubeCoefficient (n b h K s width : ℕ) :=
  (44+33*width)*physicalCoefficient n b h K s+100000000

/-- Costs of owned row roles, padding, host scatter and the actual gadget-ID
and tally suffix loops, including the scalar instructions that align the residue
arena. Only the single scan of the public cable list is outside the team
raw volume and the square product-alphabet term. -/
theorem cubeTicks_le {g : GroupWeights.Layout} {t : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n g.groups}
    {A : Type*} [Fintype A] {label : Fin g.cells → Label (n+1) g.groups}
    {recv : A → Fin g.cells} {incoming : A → ℕ}
    (result : GroupWeights.ScheduleResult g t orig mem)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (t.r+1)) (dispatch : TeamRowPrepare.Layout) (hd : dispatch.d=g.groups)
    (ht : dispatch.teamID=team.val) (X s width : ℕ) (positive : 0 < h*b) (alphabet : 0 < g.groups)
    (pass : (TeamBudget.Layout.mk (t.r+1) X t.totals).Passes mem)
    (pad : Padding.Layout) (padMem used : ℕ → ℕ)
    (tail : Padding.TailHeader D.1 (fun u : Fin g.groups => mem (t.owners+u.val))
      (Function.Embedding.refl ℕ) team.val pad padMem used blocks b h K s)
    (host : HostScatter.Layout) (hostMem : ℕ → ℕ) (hostTeam : host.team=team.val)
    (hostRows : host.ScheduledCables hostMem (blocks*(h*b)) D.1 (fun u : Fin g.groups => mem (t.owners+u.val))) :
    let owner (u : ℕ) := mem (t.owners+u)
    let count := TeamRows.vertexPrefix dispatch owner n blocks (dispatch.d*dispatch.d)
    let visits := TeamRows.ticks dispatch owner (roleAt (physicalRoleTicks blocks b h K s D.1 :
      Fin g.groups → Fin g.groups → ℕ))
    4+(visits+11)+pad.budget padMem+
      (HostScatter.setup.slots+HostScatter.traversalTicks host hostMem)+packetIDTicks count width+DiagonalTallyRAM.alignTallies.slots ≤
      82*host.count+cubeCoefficient n b h K s width*((g.groups^(n+1))^2+X+1) := by
  intro owner count visits
  let Z := (g.groups^(n+1))^2
  let C := physicalCoefficient n b h K s
  have rows : visits ≤ C*(Z+X) := checkedTeamTicks_le_sq result image team dispatch hd ht X s positive alphabet pass
  have vc : count ≤ visits := by
    exact vertexPrefix_le_roleTicks dispatch owner n blocks b h K s hd D.1
  have cap := (TeamBudget.Layout.le_teamLimit ⟨t.r+1,X,t.totals⟩ _).mp (pass.1 team.val team.isLt)
  have endpoints := host.incident_le_teamLimit hostMem result image team hostTeam hostRows X cap
  have raw := (ownedRaw_le_stored result image team).trans (pass.1 team.val team.isLt)
  have padBits := tail.assigned_le_raw
  have pt : pad.team = team.val := tail.site
  have bt : ∑ k ∈ range pad.count,(pad.assigned padMem k false+pad.assigned padMem k true) ≤
      2*(1000000*X/256) := by
    apply padBits.trans
    simpa only [Function.Embedding.refl_apply,pt,ownedRaw,TeamBudget.Layout.teamLimit,Nat.mul_comm X 1000000] using Nat.mul_le_mul_left 2 raw
  have pcount : pad.count = Z := by
    simp only [Padding.Layout.count,tail.alphabet.1,Z,pow_two]
  have fit : 1000000*X/256 ≤ 1000000*X := Nat.div_le_self ..
  have hpad : pad.budget padMem ≤ 66+130*Z+46000000*X := by
    change 64+2+pad.count*(2*64+2)+23*(∑ k ∈ range pad.count, _) ≤ _
    rw [← pcount]
    omega
  have hhost : HostScatter.setup.slots+HostScatter.traversalTicks host hostMem ≤
      68+82*host.count+44000000*X := by rw [HostScatter.program_ticks]; omega
  have vv := Nat.mul_le_mul_left (43+33*width) (vc.trans rows)
  rw [packetIDTicks_eq]
  have align : DiagonalTallyRAM.alignTallies.slots ≤ 32 := by decide
  change _ ≤ 82*host.count+((44+33*width)*C+100000000)*(Z+X+1)
  calc
    _ ≤ 4+(C*(Z+X)+11)+(66+130*Z+46000000*X)+(68+82*host.count+44000000*X)+
        (109+(43+33*width)*(C*(Z+X)))+32 := by gcongr
    _ ≤ _ := by ring_nf; omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeSignedTags

/-! # The actual evaluation body and its ordinary memory probes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open BorderVNP.Cube BorderVNP.Cube.Tally VPVNP.BurstRAM

/-- The genuine residue-evaluation branch inside the fixed signed processor program. -/
noncomputable def signedBody {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) : Code :=
  evaluate epochPlacement (scheduleGroups n (selectorWidth n K h))
    (signedInputs id (TeamRows.ownedGroups n b h K s)) signedOccurrences

/-- The three startup fragments, broadcast and tag selection contain exactly the signed body. -/
theorem withStartup_signedBody {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) :
    withStartup (signedBody id) = signedProgram id := rfl

/-- Acceptance occurs at the end of the whole fixed evaluation body. -/
theorem signedBody_withoutAccept {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) :
    (signedBody id).withoutAccept = true := by
  have input := signedInputs_returns id (TeamRows.ownedGroups_returns n b h K s)
  simp only [signedBody,evaluate,Code.block,Code.withoutAccept,scheduleGroups_returns,input,
    show preparePins.withoutAccept = true by decide,show epochPlacement.withoutAccept = true by decide,
    show Packing.Directory.ISA.program.withoutAccept = true by decide,show route.withoutAccept = true by decide,
    show callOwnedCells.withoutAccept = true by decide,show signedOccurrences.withoutAccept = true by decide,
    show DiagonalTallyRAM.complete.withoutAccept = true by decide,show leadEntry.withoutAccept = true by decide,
    Bool.and_self]

/-- Every reported cube ID, materialization, counter initialization and occurrence scan is deterministic. -/
theorem signedOccurrences_deterministic : signedOccurrences.deterministic = true := by decide

private theorem header_native (n bits : ℕ) : (CubeHeaderInstall.install n bits).nativeOnly = true := by
  have rep (op : PrivateRAM.BinaryOp) (x y : Reg) (k : ℕ) :
      (CubeHeaderInstall.repeatOp op x y k).nativeOnly = true := by
    induction k <;> simp [CubeHeaderInstall.repeatOp,Code.nativeOnly, *]
  simp only [CubeHeaderInstall.install,CubeHeaderInstall.volumeCode,Code.nativeOnly,rep,
    show CubeHeaderInstall.setup.nativeOnly=true by decide,show HeaderInstall.width.nativeOnly=true by decide,
    show CubeHeaderInstall.nextWidth.nativeOnly=true by decide,
    show (Packing.Directory.ISA.pushWords CubeHeaderInstall.columns).nativeOnly=true by decide,Bool.and_self]

private theorem groups_native (n bits : ℕ) : (scheduleGroups n bits).nativeOnly = true := by
  simp only [scheduleGroups,Code.block,Code.nativeOnly,header_native,
    show LabelIndex.directoryProgram.nativeOnly = true by decide,show NativeIntervals.prepare.nativeOnly=true by decide,
    show CubePowers.install.nativeOnly=true by decide,show HeaderDecode.program.nativeOnly=true by decide,
    show CubeLengths.minimum.nativeOnly=true by decide,show GroupWeights.checkedSchedule.nativeOnly=true by decide,
    show CellBanks.install.nativeOnly=true by decide,show PairDirectory.directory.nativeOnly=true by decide,
    show Transmission.DataWriter.program.nativeOnly=true by decide,show SharedRows.program.nativeOnly=true by decide,
    Bool.and_self]

private theorem owned_native (n b h K s : ℕ) : (TeamRows.ownedGroups n b h K s).nativeOnly = true := by
  have strict := (LocalRow.strictChecked n b h K s).nativeOnly_of_unsigned (LocalRow.strictChecked_unsigned ..)
  have diag := (LocalRow.diagonalChecked n b h K s).nativeOnly_of_unsigned (LocalRow.diagonalChecked_unsigned ..)
  simp only [TeamRows.ownedGroups,TeamRows.scan,TeamRows.body,TeamRows.select,TeamRows.strictRole,TeamRows.diagonalRole,
    Code.block,Code.nativeOnly,OwnedStages.strictSide_nativeOnly,OwnedStages.diagonalSide,OwnedStages.singleStage_nativeOnly,
    strict,diag,Bool.and_self,Bool.true_and]
  rfl

/-- All preparations, even the binary selector and routing guesses, use no private bursts.
The only such bursts in the signed evaluator occur in the subsequent cell dispatcher. -/
theorem signedPrepare_nativeOnly {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) :
    (prepareExpansion epochPlacement (scheduleGroups n (selectorWidth n K h))
      (signedInputs id (TeamRows.ownedGroups n b h K s))).nativeOnly = true := by
  have constants := (CubeConstants.install id).nativeOnly_of_unsigned (CubeConstants.install_unsigned id).1
  simp only [prepareExpansion,signedInputs,signedInputPrefix,List.cons_append,List.nil_append,Code.block,Code.nativeOnly,groups_native,constants,owned_native,
    show epochPlacement.nativeOnly = true by decide,show Packing.Directory.ISA.program.nativeOnly=true by decide,
    show route.nativeOnly=true by decide,show Padding.verify.nativeOnly=true by decide,
    show HostScatter.program.nativeOnly=true by decide,show Packing.BundleDirectory.program.nativeOnly=true by decide,
    show CellControlRows.program.nativeOnly=true by decide,show DiagonalTallyCellReports.prepareCellReports.nativeOnly=true by decide,
    show FragmentRows.program.nativeOnly=true by decide,show FragmentBucket.program.nativeOnly=true by decide,
    show TypedTaskBuilder.program.nativeOnly=true by decide,show CellPacket.Supplement.Batch.entry.nativeOnly=true by decide,
    show SparseExterior.prepare.nativeOnly=true by decide,
    show TypedBatch.entry.nativeOnly=true by decide,Bool.and_self]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenMeasuredNode

/-! # The actual selected geometric stage emits the four chronological tape sections -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Packing Packing.Inherited Packing.InheritedHook Packing.InheritedBank Packing.DirectoryCircuit
open Epoch Epoch.Round CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m k d d' sites n np C pbits kbits bbits C₀ db₀ kb₀ w : ℕ} [NeZero D]
variable {I P K Bin : Type} [Fintype I] [Fintype P] [Fintype Bin] [Field K] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
variable (q : s.Index e) (data : ∀ i, RecordData (child i).pack.layout)
variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (S : FrozenTape.Schema R B)
private abbrev Seed (I Bin : Type) (d' : ℕ) := (I → Deck (d'+1)) × Bin
variable (pop : PublicPopulation.Pins (Fin s.rowCount) σ bbits w) (col : Columns σ s.rowCount D w)
variable (code : Seed I Bin d' ↪ Fin (2^bbits)) (seed : Seed I Bin d' ≃ Fin n)
variable (oldSite : (raw child).layout.Site ↪ Fin sites) (portID : Fin k × P ↪ Fin np)
variable (dummy : Fin (edgeCapacity e s.rowCount n) → SiteShape e s.input (Seed I Bin d'))
variable (oldF : Fields sites s.rowCount np C₀ db₀ kb₀ w σ)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e s.rowCount n) np C pbits kbits w σ)
variable (literal : Bool → σ) (counts : Frame σ (Seed I Bin d' × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin s.rowCount × Band D) × CutCircuit.Result × Fin w))
variable (carried : Frame σ (FrozenTape.Pins R B pbits)) (work extent : Fin sites → Fin w → σ)
variable (ports : Fin np → Bool) (occupied : Fin (edgeCapacity e s.rowCount n) → σ)
variable (states : (raw child).layout.Site → Site) (name : Seed I Bin d' → ℕ) (position : e.Entry → ℕ)
local notation3 "sID" => siteRows e s.input oldSite seed.toEmbedding
local notation3 "eID" => outputRows e s.input s.label s.perm s.orient (0,false) q
  (CutCircuit.denseRows (raw child).layout s.slot) seed.toEmbedding
local notation3 "L" => (s.result e q).pack.layout
local notation3 "key" => (sID).trans (F.sites.trans Fin.valEmbedding)
local notation3 "slices" => (fun v => Layer.orderedCuts s.input (CutCircuit.denseRows (raw child).layout s.slot)
  portID v e s.label s.perm name s.orient (0,false) q eID)

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full immutable tape image is obtained from the selected ready table, the
old and saved endpoint pins, and the independently verified child records.
The geometric measurement bounds each population and the row-count pass bounds
every physical tile, including unused ordinal slots. -/
theorem frozen_node (hm : 0 < m) (radius : ℝ) (hk : 0 < k) {ν u v : ℝ} (measure : s.Measurements hk radius ν u v)
    (x : σ → Bool) (lit : ∀ b,x (literal b) = b)
    (ready : Ready e pop col code seed (raw child) s.bin s.positive oldSite s.slot dummy x)
    (cuts : ComputesCuts (m := m) pop code s.perm cut)
    (oldEnds : Views.EndpointData (raw child).layout oldF oldSite s.slot portID x)
    (ends : Views.EndpointData L F sID eID portID x) (enabled : ∀ r,x (occupied r) = true ↔ r ∈ Set.range eID)
    (hist : ∀ a i,value (fun j => counts.eval x (a,i,j)) = i.elim (s.matched a) (q a).val)
    (previous : S.Section (carried.eval x) key (FrozenTape.carriedRows e s.input states))
    (hw : ∀ v,value (x ∘ work (oldSite v)) = (states v).work)
    (he : ∀ v,value (x ∘ extent (oldSite v)) = (states v).size)
    (hin : ∀ v,(states v).incoming = incoming (raw child).layout v)
    (paid : ∀ v,(states v).work ≤ (data v.1).payload v.2) (hp : ∀ r,ports r = true ↔ r ∈ Set.range portID)
    {factor T M U : ℕ} (cert : s.RecordFactor e factor) (hT : 0 < T)
    (childCap : ∀ i,RecordsWithin (child i) (data i) true T)
    (recordsFit : loadMultiplier e*factor*k*T ≤ M)
    (binsFit : (measured_population_cap (I := I) (B := Bin) e radius).choose*(factor*k*T) ≤ U)
    (room : HookTape.sourceRoom e (0,false) M U < 2^w) :
    (FrozenTape.Node.schema e (0,false) (A := Seed I Bin d') S s.rowCount np w).Image
      ((FrozenTape.Node.frame e (0,false) hm seed.toEmbedding carried oldF (Views.literalFields F literal) cut counts
        work extent col.occupied ports occupied).eval x) key
      (roundSites e s.input s.label s.perm s.orient (0,false) q name position sID eID portID states slices) := by
  have source := s.frozenMeasuredSourceData e q data pop col code seed oldSite portID dummy F literal counts occupied
    radius hk measure x lit ready ends enabled hist cert hT childCap recordsFit binsFit room
  have cap := s.bankRecordData_within e q data cert true T hT childCap
  have bound : M < 2^w := by
    have f := (HookTape.sourceRoom_fits e (0,false) M U room).2.1
    omega
  have masks (r : Fin s.rowCount) : x (col.occupied r) = true ↔ r ∈ Set.range (CutCircuit.denseRows (raw child).layout s.slot) := by
    rw [ready.occupied]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨Names.denseSlot (raw child).layout s.slot z,by simp [CutCircuit.denseRows]⟩
    · rintro ⟨z,rfl⟩
      exact ⟨(Names.denseSlot (raw child).layout s.slot).symm z,rfl⟩
  apply FrozenTape.Node.image e (0,false) hm seed.toEmbedding S carried oldF (Views.literalFields F literal) cut counts
    work extent col.occupied ports occupied pop code s.perm cuts (raw child) s.slot s.bin s.positive q oldSite portID
    states (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2) position sID (fun _ => 0)
    x M U source previous oldEnds hw he hin paid _ masks hp name
  intro r
  apply (HookTape.virtual_capacity L sID (fun v => productAddress d' ((s.result e q).site v)) M _ _ _ r).trans_lt bound
  intro t
  exact ((Nat.le_add_left _ 1).trans (cap t)).trans recordsFit

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end
