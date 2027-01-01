module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0025
public import OAI.Computability.BorderVNP.PlaneProof.S0013
public import OAI.Computability.BorderVNP.PlaneProof.S0383
public import OAI.Computability.BorderVNP.PlaneProof.S0266
public import OAI.Computability.BorderVNP.PlaneProof.S0309
public import OAI.Computability.BorderVNP.PlaneProof.S0208
public import OAI.Computability.BorderVNP.PlaneProof.S0337
public import OAI.Computability.BorderVNP.PlaneProof.S0356
public import OAI.Computability.BorderVNP.PlaneProof.S0200
public import OAI.Computability.BorderVNP.PlaneProof.S0339
public import OAI.Computability.BorderVNP.PlaneProof.S0384
public import OAI.Computability.BorderVNP.PlaneProof.S0375
public import OAI.Computability.BorderVNP.PlaneProof.S0349

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalScheduleProgramBudget

/-! # The executable processor table and the normalized shortening recurrence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales TeamContraction TeamContraction.ProcessorSlots TeamSite VPVNP BurstRAM
open GeometryAdviceRate (packetWords)

/-- Quantitative (6.1) iteration, at the same rounded epoch count and exterior
link budget as the physical machine. -/
def nonlocalWidthAt (τ : ℝ) (d : ℕ) (A B ε : ℝ) (n r : ℕ) : Prop :=
  ∀ I : ℕ → ℝ, I 0 ≤ A*volume τ r n*(logWidth r n:ℝ)^d →
    (∀ i < epochs τ n, I (i+1) ≤ I i/2+B*r*(n:ℝ)^(9/10:ℝ)) →
    I (epochs τ n) ≤ ε*exterior (τ/5) r n

/-- The concrete stream for the processor's true (possibly timed) table and
its private half-literal. The prefix is computed from that table's code. -/
def programStreamAt (physical : UniversalMachine.Program) (E d : ℕ) (α A : ℝ) (n r : ℕ) : Prop :=
  ∀ original gates u o b dense : ℕ, ∀ L : Packing.Directory.Layout,
    1 ≤ b → gates ≤ 4*original →
    ((original+u+o*b:ℕ):ℝ) ≤ A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^d →
    L.literal = literal α n →
    let w := logWidth r n^(E+1)
    let start := freeStartWith physical r 32 64 w n
    let words := packetWords gates u o b
    let bits := words*w
    let stripe := geometryStripe L.literal bits r dense words
    JointRoom L start (FieldProcessor.freeWidth physical α 32 64 r w n) (emptyBoot start) stripe ∧
      bits ≤ r*stripe.width ∧ GeometryAdviceRate.ticks gates u o b w+bits ≤ r*width n (95/100:ℝ)

/-- Geometry for the actual supplied public table, including the trusted
private timer, and the nonlocal-width allowance for every measured history. -/
structure ProgramBudget (α τ : ℝ) (E d : ℕ) (ω : ℝ) : Prop where
  table : ∀ {pc μ g : ℕ} {Q Γ : Type} [Fintype Q]
    (_P : TeamOpcode.Program pc 64 32 8) (_lib : Fin 8 → Macro Q Γ μ g)
    (physical : UniversalMachine.Program), AdmissibleRange ω (fun n r => ∀ other : ℕ,
      FieldProcessor.Scale physical pc 64 32 α (τ/5) r n other (logWidth r n^(E+1))
        (Wires.sortExponent (block (τ/5) n)))
  stream : ∀ A : ℝ, 0 ≤ A → ∀ physical, AdmissibleRange ω (programStreamAt physical E d α A)
  nonlocalWidth : ∀ A B ε : ℝ, 0 ≤ A → 0 ≤ B → 0 < ε →
    AdmissibleRange ω (nonlocalWidthAt τ d A B ε)

theorem ProgramBudget.shrink {α τ : ℝ} {E d : ℕ} {u v : ℝ}
    (h : ProgramBudget α τ E d v) (le : u ≤ v) : ProgramBudget α τ E d u where
  table P lib physical := (h.table P lib physical).shrink le
  stream A ha physical := (h.stream A ha physical).shrink le
  nonlocalWidth A B ε ha hb hε := (h.nonlocalWidth A B ε ha hb hε).shrink le

theorem exists_programBudget {α τ : ℝ} (_ha : 0 < α) (hs : α < 1/1000)
    (ht : 0 < τ) (hts : τ < α/100) (E d : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ProgramBudget α τ E d ω := by
  obtain ⟨wp,hp,programs⟩ := FieldProcessor.eventually_programGeometry E
    (show α < 3 by linarith) (show 0 < τ/5 by positivity) (by linarith) (by linarith)
  obtain ⟨wd,hd,decay⟩ := Packing.eventually_charged_width ht (by linarith) d
  obtain ⟨ws,hws,stripes⟩ := GeometryAdviceRate.eventually_fits d (E+1) (α := α) (by linarith)
  refine ⟨min wp (min ws wd),lt_min hp (lt_min hws hd),⟨?_,?_,?_⟩⟩
  · intro pc μ g Q Γ inst P lib physical
    exact (show AdmissibleRange wp _ from programs P lib physical).shrink (min_le_left ..)
  · intro A hA physical
    apply AdmissibleRange.shrink (v := ws) _ ((min_le_right ..).trans (min_le_left ..))
    filter_upwards [stripes A 1 hA (by norm_num) physical 32 64] with n fit
    intro r hr range original gates u o b dense L hb hg size lit w start words bits stripe
    have hw : (w:ℝ) ≤ 1*(logWidth r n:ℝ)^(E+1) := by simp [w]
    obtain ⟨time,head,cap,_,endCap⟩ := fit r original gates u o b w hr range hb hg size hw
    have hstart : start ≤ L.literal/4 := lit ▸ head.le
    refine ⟨⟨?_,le_rfl,?_,?_⟩,cap,time⟩
    · change start+(literal α n-start)=L.literal
      rw [← lit]; omega
    · change start+0 ≤ L.literal/4
      omega
    · simpa only [stripe,geometryStripe,lit] using endCap
  · intro A B ε ha hb hε
    exact (show AdmissibleRange wd _ from decay A B ε ha hb hε).shrink ((min_le_right ..).trans (min_le_right ..))

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellTeamGeometryCharge

/-! # Public words, delivered sites and supplemental bindings of a team

The public words and the reserved descriptors are disjoint sections of the
true sparse geometry arrays. Delivered one-copy strings and bottom bundles
are indexed by their actual source ordinals. The additional count vectors
charge their existing public address words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry Cube.TeamRowClock DiagonalTallyCellReports
open scoped Classical

/-- Restriction of an actual group load to the team's selected cells. -/
theorem assigned_eq_sum {I : Type*} [Fintype I] (owner : I → ℕ) (team : ℕ) (f : I → ℕ) :
    assignedSum owner team f = ∑ i ∈ Finset.univ.filter (fun i => owner i=team), f i := by
  rw [assignedSum,Finset.sum_filter]

/-- Each selected item ordinal occurs once in its declared delivery range. -/
theorem delivered_ordinals {C A : Type*} [Fintype C] [Fintype A]
    (owner : C → ℕ) (team desc : ℕ) (num : C → ℕ) (recv : A → C) (width : A → ℕ)
    (item : ((c : C) × Fin (num c)) ↪ A) (route : ∀ c j, recv (item ⟨c,j⟩)=c)
    (span : ∀ c j, desc ≤ width (item ⟨c,j⟩)) :
    desc*assignedSum owner team num ≤ assignedSum (owner ∘ recv) team width := by
  let I := (c : C) × Fin (num c)
  have h := assignedSum_subitems item (fun x : I => x.1) recv owner team (fun _ => desc) width
    (fun x => route x.1 x.2) (fun x => span x.1 x.2)
  apply le_trans _ h
  rw [assignedSum,assignedSum,Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  by_cases own : owner c=team
  · simp [own,Nat.mul_comm]
  · simp [own]

/-- The word count of the geometry packet pays for both of the physical sorts,
including the bit-width cost of examining a public word in a cell initializer. -/
theorem geometry_words_le_ticks (p d k u b w : ℕ) (hb : 1 ≤ b) (hw : 1 ≤ w) :
    (w+1)*(2^p+2^d) ≤ GeometryAdviceRate.ticks k u (Total p d) b w := by
  let o := Total p d
  have oSize : o = 2*(2^p+2^d) := by dsimp [o,Total]; ring
  have oBits : o ≤ o*b := Nat.le_mul_of_pos_right _ hb
  have words : o ≤ GeometryAdviceRate.packetWords k u o b := by unfold GeometryAdviceRate.packetWords; omega
  have copies : 1 ≤ GeometryAdvice.copyStripeBit.slots+1 := by omega
  have stripe := Nat.mul_le_mul (Nat.mul_le_mul_right w words) copies
  have base : (w+1)*(2^p+2^d) ≤ (o*w)*1 := by
    rw [oSize,mul_one]
    have c : 2^p+2^d ≤ (2^p+2^d)*w := Nat.le_mul_of_pos_right _ hw
    nlinarith only [c]
  apply base.trans (stripe.trans ?_)
  unfold GeometryAdviceRate.ticks
  change _ ≤ GeometryAdvice.beginStripe.slots + GeometryAdviceRate.packetWords k u o b*w*(GeometryAdvice.copyStripeBit.slots+1)+1+
    GeometryAdvicePrepare.stageTicks u k (GeometryAdviceRate.packetWords k u o b) w+GeometryOutput.ticks o b
  omega

/-- Agreement of the real per-cell public fields with their shared live geometry
sections. The four fields come from the frozen merged site streams. -/
structure SourceShape {Site S : Type} {C : ℕ} (p : Fin C → Placed Site) (D : SiteWords.Directory S Site C) : Prop where
  privateWires : ∀ c, (p c).privateWires=D.privateWires c
  boxes : ∀ c, (p c).boxes=D.cellBoxes c
  records : ∀ c, (p c).rows=D.cellRecords c
  reports : ∀ c, (p c).reports=D.reports c

/-- The public sort pays the full word count, and the descriptor sort pays
the box count of each cell. These counts allow a stable reorder of public
records within a cell, as performed by the frozen history emitter. -/
structure SourceFootprint {Site J : Type} {C : ℕ} (p : Fin C → Placed Site) (D : SiteWords.Directory J Site C) : Prop where
  /-- Total number of actual published source packet words. -/
  publicWords : (∑ c, ((p c).parts.flatMap Part.publicBuffer).length)=D.words.length
  /-- Actual one-copy box count at each original cell. -/
  boxes : ∀ c, (p c).boxes.length=(D.cellBoxes c).length

/-- Pointwise typed source replay supplies the public footprint immediately. -/
theorem SourceShape.footprint {Site J : Type} {C : ℕ} {p : Fin C → Placed Site} {D : SiteWords.Directory J Site C}
    (source : SourceShape p D) : SourceFootprint p D :=
  ⟨by simpa only [Placed.parts,source.privateWires,source.boxes,source.records,source.reports] using D.public_sum,
    fun c => congrArg List.length (source.boxes c)⟩

/-- Actual public field counts and all base and spare descriptors of the owned
cell array are bounded by the two geometry sort sizes. -/
theorem geometry_counts_of_footprint {s C p d : ℕ} {E I Site : Type}
    (T : LiveWords.Template E I Site s C) (cell : Fin s → Fin C) (args : E → ℕ) (fields : Fin s → I → ℕ)
    (places : Fin C → Placed Site) (shape : SourceFootprint places (T.directory cell args fields))
    (fit : C+T.atoms.length+C ≤ 2^p) (space : C+(Schema.coords T.chunkLabels.length).length+C ≤ 2^d)
    (owner : Fin C → ℕ) (team : ℕ) :
    assignedSum owner team (fun c => ((places c).parts.flatMap Part.publicBuffer).length) ≤ 2^p ∧
      assignedSum owner team (fun c => (places c).boxes.length+6) ≤ 2^d := by
  let selected := Finset.univ.filter fun c => owner c=team
  let D := T.directory cell args fields
  have total := shape.publicWords.trans (T.wordCapacity cell args fields)
  have pub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ selected)
    (fun c _ _ => Nat.zero_le (((places c).parts.flatMap Part.publicBuffer).length))
  have paid := pub.trans_eq total
  have headers := T.descriptors_sum_le cell args fields space selected
  rw [assigned_eq_sum,assigned_eq_sum]
  constructor
  · exact paid.trans (by omega)
  · apply le_trans _ headers
    apply Finset.sum_le_sum
    intro c _
    change (places c).boxes.length+6 ≤ 3*((plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).length+3)
    rw [shape.boxes c]
    change (D.cellBoxes c).length+6 ≤ _
    simp [plan]
    omega


/-- Actual public field counts and all base and spare descriptors of the owned
cell array are bounded by the two geometry sort sizes. -/
theorem geometry_counts {s C p d : ℕ} {E I Site : Type}
    (T : LiveWords.Template E I Site s C) (cell : Fin s → Fin C) (args : E → ℕ) (fields : Fin s → I → ℕ)
    (places : Fin C → Placed Site) (shape : SourceShape places (T.directory cell args fields))
    (fit : C+T.atoms.length+C ≤ 2^p) (space : C+(Schema.coords T.chunkLabels.length).length+C ≤ 2^d)
    (owner : Fin C → ℕ) (team : ℕ) :
    assignedSum owner team (fun c => ((places c).parts.flatMap Part.publicBuffer).length) ≤ 2^p ∧
      assignedSum owner team (fun c => (places c).boxes.length+6) ≤ 2^d :=
  geometry_counts_of_footprint T cell args fields places shape.footprint fit space owner team

/-- The physical owner scan stops before the terminal emitter's spare row.
Give this sentinel a different owner to restrict the emitted buffer counts
exactly to the actual cells, including when there are no real cells. -/
theorem real_geometry_counts_of_footprint {s C p d : ℕ} {E I Site : Type} (T : LiveWords.Template E I Site s (C+1))
    (cell : Fin s → Fin (C+1)) (arg : E → ℕ) (fields : Fin s → I → ℕ) (places : ℕ → Placed Site)
    (shape : SourceFootprint (fun c : Fin (C+1) => places c.val) (T.directory cell arg fields))
    (pf : (C+1)+T.atoms.length+(C+1) ≤ 2^p)
    (df : (C+1)+(Schema.coords T.chunkLabels.length).length+(C+1) ≤ 2^d)
    (owner : Fin C → ℕ) (team : ℕ) :
    assignedSum owner team (fun c => ((places c.val).parts.flatMap Part.publicBuffer).length) ≤ 2^p ∧
      assignedSum owner team (fun c => (places c.val).boxes.length+6) ≤ 2^d := by
  let full : Fin (C+1) → ℕ := Fin.lastCases (team+1) owner
  have eqn (size : ℕ → ℕ) : assignedSum full team (fun c => size c.val) = assignedSum owner team (fun c => size c.val) := by
    unfold assignedSum
    rw [Fin.sum_univ_castSucc]
    simp only [full,Fin.lastCases_castSucc,Fin.val_castSucc,Fin.lastCases_last,Nat.add_one_ne_self,ite_false,add_zero]
  obtain ⟨pub,box⟩ := geometry_counts_of_footprint T cell arg fields (fun c => places c.val) shape pf df full team
  exact ⟨(eqn (fun c => ((places c).parts.flatMap Part.publicBuffer).length)).symm.trans_le pub,
    (eqn (fun c => (places c).boxes.length+6)).symm.trans_le box⟩

/-- Restriction to emitted real cells of an exactly replayed public directory. -/
theorem real_geometry_counts {s C p d : ℕ} {E I Site : Type} (T : LiveWords.Template E I Site s (C+1))
    (cell : Fin s → Fin (C+1)) (arg : E → ℕ) (fields : Fin s → I → ℕ) (places : ℕ → Placed Site)
    (shape : SourceShape (fun c : Fin (C+1) => places c.val) (T.directory cell arg fields))
    (pf : (C+1)+T.atoms.length+(C+1) ≤ 2^p)
    (df : (C+1)+(Schema.coords T.chunkLabels.length).length+(C+1) ≤ 2^d)
    (owner : Fin C → ℕ) (team : ℕ) :
    assignedSum owner team (fun c => ((places c.val).parts.flatMap Part.publicBuffer).length) ≤ 2^p ∧
      assignedSum owner team (fun c => (places c.val).boxes.length+6) ≤ 2^d :=
  real_geometry_counts_of_footprint T cell arg fields places shape.footprint pf df owner team

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportCost

/-! # Charging the native report preparation to its physical sparse input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA DiagonalTallyOperandArray

/-- The one gadget block uses a single descriptor and one address vector per gadget. -/
theorem countWriter_cost (f : Frame) :
    f.cost .count=19+10*(f.gadgets*f.width)+105*f.gadgets := by
  unfold Frame.cost
  change 6+(f.gadgets*f.width*(6+3+1)+1)+5+(5*f.gadgets*(17+3+1)+1)+6=_
  ring

/-- The unary descriptor writer's cost is linear in the number of actual marked copies. -/
theorem unaryWriter_cost (f : Frame) : f.cost .unary=20+125*(f.marked*f.copies) := by
  unfold Frame.cost
  change 7+(f.marked*f.copies*(1+3+1)+1)+5+(5*(f.marked*f.copies)*(20+3+1)+1)+6=_
  ring

/-- The compact original-site scalar metadata costs one scan per bundle. Only the
marked positions incur the second, per-copy charge. -/
theorem ReportBundle.sparse_cost (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor) :
    b.cost l q ≤ 128*(1+b.positions.length)*(l.fieldWidth+1)+125*b.useCount := by
  have h := DiagonalTallyBits.ticks_le 1 l.fieldWidth
  have h' := DiagonalTallyBits.ticks_le (3*b.positions.length) l.fieldWidth
  unfold ReportBundle.cost
  rw [unaryWriter_cost]
  change 14+(5+DiagonalTallyBits.ticks 1 l.fieldWidth+3+
    DiagonalTallyBits.ticks (3*b.positions.length) l.fieldWidth+(28*b.positions.length+23)+
    (20+125*(b.positions.length*b.header.copies))+6) ≤
    128*(1+b.positions.length)*(l.fieldWidth+1)+125*(b.positions.length*b.header.copies)
  nlinarith [Nat.zero_le (b.positions.length*l.fieldWidth)]

/-- Number of weighted one-copy positions plus one header per genuine source bundle. -/
def originalFields (bs : List ReportBundle) := (bs.map (fun b => 1+b.positions.length)).sum

/-- Number of actual weighted copies, the only report work proportional to clone multiplicity. -/
def weightedCopies (bs : List ReportBundle) := (bs.map ReportBundle.useCount).sum

/-- Uniform bound on the actual retained-bundle loop, including its final guard. -/
theorem bundleTicks_sparse (l : ReportLayout) (bs : List ReportBundle) (q : LocalReportCursor) :
    bundleTicks l bs q ≤ 1+129*originalFields bs*(l.fieldWidth+1)+125*weightedCopies bs := by
  induction bs generalizing q with
  | nil => simp [bundleTicks,originalFields,weightedCopies]
  | cons b bs ih =>
    have step := b.sparse_cost l q
    have tail := ih (q.advance b)
    change 1+b.cost l q+bundleTicks l bs (q.advance b) ≤ _
    simp only [originalFields,weightedCopies,List.map_cons,List.sum_cons] at ⊢
    unfold originalFields weightedCopies at tail
    nlinarith [Nat.zero_le (b.positions.length*l.fieldWidth)]

/-- Cost of the whole per-cell prefix, counter publication and exact compact bit
sampling. The parameter count occurs only in addresses; no length-h array is visited here. -/
theorem ReportCell.sparse_cost {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    c.prefixCost q + publishCell.slots + (6*c.bits.length+6) ≤
      78+105*l.gadgets+16*(l.gadgets*l.countWidth)+
      129*originalFields c.bundles*(l.fieldWidth+1)+131*weightedCopies c.bundles := by
  have hb := bundleTicks_sparse l c.bundles (c.localStart q)
  rw [ReportCell.prefixCost,countWriter_cost,c.bits_length]
  change 34+(19+10*(l.gadgets*l.countWidth)+105*l.gadgets)+
    bundleTicks l c.bundles (c.localStart q)+18+
    (6*(l.gadgets*l.countWidth+weightedCopies c.bundles)+6) ≤ _
  omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedContraction

/-! # The sewn physical signed contraction on trusted-clock RAM teams

The source timer is reset on every burst using the measured length of the whole
processor word. Consequently arbitrary malformed bursts are covered by the same
row dictionary as the intended generated packets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM UniversalMachine Filter TeamTapeHandoff TeamSiteEvents
open TeamContraction TeamContraction.ProcessorSlots TeamSiteConsistency TeamSiteTraversal
open scoped BigOperators Classical
variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) (mark : Fin routines → Γ)
local notation "physical" => machine P lib mark
local notation "body" => code P lib mark
local notation "input" => Layout.input (r:=reg) (k:=k) (d:=(m+1)*g)

/-- The physically accepted and unmasked checked timed rows coincide with the exact
native events, links and signs. The statement also counts valid zero-return paths. -/
theorem eventually_installed_rows (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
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
              (∀ z, sg = some z → ((bits,z) ∈ installedLeaves P lib mark n raw ↔ observed)) :=
  eventually_installed_rows_of_models P lib mark (fun X => Row.models X distinct)

/-- Fixing the external links and summing the true internal bits of a team gives
the original bounded RAM computation on its actual initialized memory image. -/
theorem eventually_installed_value (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith physical reg k r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiringWith physical P S d link n e fit
        let F := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (F.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1))
            ⟨P.base.entry,S.registers u⟩ (n^25) F.row own
          G.value pin ext u = nativeValue M.machine M.limit.val M.cap.val M.privateClock :=
  eventually_installed_value_of_models P lib mark distinct (fun X => Row.models X distinct)

/-- At the true universal clock the complete physical contraction is the exterior
sum of products of original RAM values. The common threshold is chosen before
all word geometries, public tables, free pin values and exterior inputs. -/
theorem eventually_installed_contraction (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith physical reg k r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      ∀ (pin : Fin d → Bool) (ibase hbase starbase : Fin (R+1) → ℕ),
        let G := wiringWith physical P S d link n e fit
        let F := fun (ext : Exterior R r link → Bool) (u : Fin (R+1)) =>
          G.processorFields u pin ext (ibase u) (hbase u) (starbase u)
        ∀ own : ∀ ext u j, ((F ext u).row j).length ≤ 3*S.block.val,
          Diagonal.signedContraction G.slot pin = ∑ ext, ∏ u,
            let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1)) ⟨P.base.entry,S.registers u⟩
              (n^25) (F ext u).row (own ext u)
            nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  filter_upwards [eventually_installed_value P lib mark distinct] with n value
  intro R r w a d link e S fit hr geo hw hd hL hH pin ibase hbase starbase G F own
  rw [G.contraction_eq]
  apply Finset.sum_congr rfl
  intro ext _
  exact Finset.prod_congr rfl fun u _ =>
    value R r w a d link e S fit hr geo hw hd hL hH u pin ext (ibase u) (hbase u) (starbase u) (own ext u)

/-- The explicit sewn-tape specialization at the paper's paired row of positive
length. The true per-processor literal determines its global source address and
the private macro clock is measured from that entire word. -/
theorem eventually_sewn_contraction (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    ∀ᶠ t : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith physical reg k r w a R link (t+1) e) (hr : 0 < r)
      (geo : Geometry r (t+1) pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ t+1 → 2+e+Nat.clog 2 r ≤ t+1 →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ t+1 → S.block.val ≤ t+1 →
      ∀ (pin : Fin d → Bool) (ibase hbase starbase : Fin (R+1) → ℕ),
        let G := Diagonal.CellEntries.SewnTape.wiring (R:=R) (r:=r) (regs:=reg) (w:=w) (ec:=e)
          (width:=w+1) (k:=t) (link:=link) physical fit
          (fun u j => entryTail (w+1) (t+1)
            (j.val*entryStride physical (w+1) (t+1) (prefixCapacity r k reg w (t+1)+1+a) R link)
            (2^e) (S.siteBits P (t+1) e u j)) d
        let F := fun (ext : Exterior R r link → Bool) (u : Fin (R+1)) =>
          G.processorFields u pin ext (ibase u) (hbase u) (starbase u)
        ∀ own : ∀ ext u j, ((F ext u).row j).length ≤ 3*S.block.val,
          Diagonal.signedContraction G.slot pin = ∑ ext, ∏ u,
            let M := geo.setup hr P (S.publicWords u) (macros lib ((t+1)^25+1)) ⟨P.base.entry,S.registers u⟩
              ((t+1)^25) (F ext u).row (own ext u)
            nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_installed_contraction P lib mark distinct)] with t ht
  exact ht

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedScaleData

/-! # The manuscript's literal, exterior and native rows for the timed signed processor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM UniversalMachine TeamContraction TeamContraction.ProcessorSlots TeamScales
open TeamSiteConsistency TeamSiteEvents
open FieldProcessor (Scale freeWidth)
open scoped BigOperators Classical

variable {pc reg args routines m g teams other n w e : ℕ} {Q Γ : Type} [Fintype Q] {α ξ : ℝ}
variable (P : TeamOpcode.Program pc reg args routines) (lib : Fin routines → Macro Q Γ m g) (mark : Fin routines → Γ)
variable (geo : Scale (machine P lib mark) pc reg args α ξ teams n other w e)

/-- The actual parser header pins the logical block, burst and team cutoff to their
paper values. Its free portion follows the real trusted-clock executable prefix. -/
noncomputable def scaleData (pub : Fin (other+1) → Fin args → Word w) (regs : Fin (other+1) → Fin reg → Word w)
    (advice : Fin (other+1) → Fin teams → Bool)
    (free : Fin (other+1) → Fin teams → Fin (freeWidth (machine P lib mark) α args reg teams w n) → Bool) :
    SiteData other teams reg args w (freeWidth (machine P lib mark) α args reg teams w n) :=
  ⟨pub,⟨block ξ n,geo.baseline.blockWord⟩,⟨ticks ξ teams n,geo.baseline.tickWord⟩,
    ⟨width n (1/2),geo.baseline.capWord⟩,regs,advice,free⟩

/-- Every processor reads two full literal fields and one directed exterior field for
each other team. The size bound is independent of their chosen bits. -/
theorem scaleInput (S : SiteData other teams reg args w (freeWidth (machine P lib mark) α args reg teams w n))
    {d : ℕ} (u : Fin (other+1)) (j : Fin teams) (pin : Fin d → Bool)
    (ext : Exterior other teams (link ξ (other+1) n) → Bool) (ib hb sb : ℕ) :
    let G := wiringWith (machine P lib mark) P S d (link ξ (other+1) n) n e geo.fits
    ((G.processorFields u pin ext ib hb sb).row j).length ≤ 3*block ξ n := by
  intro G
  apply ((G.processorFields u pin ext ib hb sb).row_length j).trans_le
  let lit := entryLiteral (machine P lib mark) (w+1) n (prefixCapacity teams args reg w n+1+freeWidth (machine P lib mark) α args reg teams w n)
  change lit + ((other+1)-1)*link ξ (other+1) n + lit ≤ 3*block ξ n
  have hl : lit = literal α n := geo.literalSize
  rw [Nat.add_sub_cancel,hl]
  exact (show literal α n+other*link ξ (other+1) n+literal α n = 2*literal α n+other*link ξ (other+1) n by omega) ▸ geo.localInput

/-- One native signed execution value per team uses the true initial row bits,
the original private instruction tables with the exact `n^25` cutoff, and its
actual finite-PC start. -/
noncomputable def scaleMachine (pub : Fin args → Word w) (regs : Fin reg → Word w) (rows : Fin teams → List Bool) :
    MachineInput w (TeamOpcode.State w pc reg) :=
  ⟨P.fetch pub (macros lib (n^25+1)),⟨P.base.entry,regs⟩,(List.ofFn rows).flatten.length,
    TeamTapeInputEmit.headerWord w (List.ofFn rows).flatten⟩

/-- Exact signed contraction on the real trusted processor at a fixed admissible scale,
for every external pin and all independent data literal choices. -/
def AtScale : Prop :=
  ∀ (pub : Fin (other+1) → Fin args → Word w) (regs : Fin (other+1) → Fin reg → Word w)
    (advice : Fin (other+1) → Fin teams → Bool)
    (free : Fin (other+1) → Fin teams → Fin (freeWidth (machine P lib mark) α args reg teams w n) → Bool)
    {d : ℕ} (pin : Fin d → Bool) (ib hb sb : Fin (other+1) → ℕ),
    let S := scaleData P lib mark geo pub regs advice free
    let G := wiringWith (machine P lib mark) P S d (link ξ (other+1) n) n e geo.fits
    Diagonal.signedContraction G.slot pin =
      ∑ ext, ∏ u, let rows := (G.processorFields u pin ext (ib u) (hb u) (sb u)).row
        nativeValue (scaleMachine (n := n) P lib (pub u) (regs u) rows) (ticks ξ teams n) (width n (1/2)) (n^25)

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalEnrichedTape

/-! # The wired polynomial row on the histories of the physical bit-frame machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance batchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

/-- Original routed box table on the actual initial state, chosen before
the input program's private literal values are installed. -/
noncomputable def base (z : Fin copies → W.Hidden position) :
    Tracked (Fin copies × Unit) (PairedParameters k s) Gadget (Nat.clog 2 (r*(2*k+1)+1)) bottom.val.pack.layout :=
  (W.bundle position copies z).castLayout installed.symm

/-- The physical sewn layout on this particular public computation history.
It retains the actual cable-row ordering and saved frame data. -/
noncomputable abbrev network (q : (packHistory bottom M.epoch T).Index) :=
  enrichedSewnLayout (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom installed q

/-- All true private parameters, unary uses and gadget positions read on
the public state's actual sewn network. -/
noncomputable def tags (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position) :
    Tracked (Port (EnrichedOuter.fan S) (Fin copies × Unit) T) (PairedParameters k s) Gadget
      (Nat.clog 2 (r*(2*k+1)+1)) (network p fit position free count M bottom installed q) :=
  enrichedSewnTerm (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom installed
    y hy pos (base p fit W position bottom installed) hg q z

/-- The full sum over the compiler's enriched histories, including every
field assignment and both copies of the original private cable coordinates. -/
theorem substituted_eq (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (pin : Fin pins → Bool) (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))
    (delivered : ∀ z, let a := freeLane hg (gridRoom (SewnTape.wiring p fit free pins) Fintype.card_pos) z
      bank a.1 a.2 = freeBits (SewnTape.wiring p fit free pins) pin z) :
    substituted E k s (SewnTape.wiring p fit free pins).slot pin = ∑ q : (packHistory bottom M.epoch T).Index,
      ∑ z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position,
        ((tags p fit W position free count M bottom installed y hy pos hg q z).valued values).tensor bank := by
  have eqv := W.tape_groups count p fit position values free pin
  refine eqv.trans (Eq.trans ?_ (sum_enriched_sewn (SewnTape.wiring p fit free pins)
    axes gridDepth order position count M bottom installed y hy pos (base p fit W position bottom installed)
    values lookup hg pin bank delivered))
  apply Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _))
  intro ext _
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _))
  intro z _
  exact (Tracked.castLayout_tensor installed.symm (W.bundle position copies z) values _).symm

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSelectedEpochOffset

/-! # The level of each selected public node in its enclosing enriched epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening PublicCapacity Packing Diagonal Filter TeamScales
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The scheduled kernel operates at the same depth as its physical
enriched program, at every inner stage including the terminal boundary. -/
theorem level_offset {start T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) (j : ℕ) :
    S.level (EnrichedOuter.offset S start t) j = stageLevel S start t j := by
  let word := fun i => (S.source.pattern i).word
  change Adaptive.Levels.level word (S.high (EnrichedOuter.offset S start t)-S.drop) S.last j =
    Adaptive.Levels.level word (start-S.drop*(t+1)) S.last j
  rw [SiteSchedule.high,Nat.add_sub_cancel]
  exact congrArg (fun d => Adaptive.Levels.level word d S.last j) (EnrichedOuter.levels S deep ht).2.1

/-- The actual rounded initial depth permits all outer enriched epochs and
bounds the bottom grid volume uniformly in r. -/
theorem eventually_offsets {a x : ℕ} (s : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      S.floor+1+S.drop*epochs s.τ n ≤ start ∧
        (CoverScale.sites (Cube D) start:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) := by
  have τ : 0 ≤ (s.τ:ℝ) := by exact_mod_cast s.tau_pos.le
  have cov := s.rate (epochCoverLoss_pos S) (epochGrowth_bounds S x).2.2.1
  have rate : (s.τ:ℝ)*Real.logb 2 ((CoverScale.factor (Cube D):ℝ)^S.drop) ≤ (s.α:ℝ)/10 := by
    simpa only [epochCoverLoss,Nat.cast_pow] using cov
  filter_upwards [CoverScale.eventually_depths (Cube D) S.drop S.floor τ rate (by linarith [s.alpha_small])]
    with n room
  intro r hr start
  obtain ⟨floor,eq,_,vol,_⟩ := room r hr
  exact ⟨(Nat.add_le_add_right floor _).trans_eq eq,vol⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEnrichedPathFrames

/-! # Selecting the actual frame family of a prepared shortening path

The finite source path fixes its denominators, decoding cutoffs and a common
cost coefficient and exponent. Once the scheduled public rectangles and word
width satisfy their arithmetic ranges, each stage has one named frame. The
frame is selected before any child assignment or histogram word is given.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Hecke Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PublicDenseReceipt Shortening.PublicParallel
open Shortening.PreparedBins Shortening.StaticRows BankCircuit NamedKernel
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m b : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {h H ν : ℝ} (p : SourcePath b e h H ν)

/-- The seed directory at a scheduled node contains all absolute tile and
relative bin pairs. -/
noncomputable def stageSeeds (last high : ℕ) (i : Fin b) : ℕ :=
  Fintype.card (Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1)))

/-- The public depth and integer range conditions of one scheduled physical
node, including the exact next rectangle allocated for its full seed list. -/
structure NodeRange (last high k : ℕ) (V E : ℕ → ℕ) (W : Fin b → ℕ) (w : ℕ)
    (i : Fin b) (den cut : ℕ) : Prop where
  /-- The positive auxiliary depth used by the prepared motion. -/
  depth : ∃ d, 1 ≤ d ∧ p.asPath.depth last high (i.val+1)+1 = d+2*(p.pattern i).word
  /-- The input pack meets the geometric floor of its preparation. -/
  floor : (p.pattern i).floor ≤ p.asPath.depth last high (i.val+1)
  /-- The deep input address meets the decoder cutoff. -/
  cutoff : cut ≤ p.asPath.depth last high i.val+1
  /-- Site identifiers of the saved successor. -/
  sites : V (i.val+1) = siteCapacity e (k*V i.val) (p.stageSeeds last high i)
  /-- Cable identifiers of the saved successor. -/
  cables : E (i.val+1) = edgeCapacity e (k*E i.val) (p.stageSeeds last high i)
  /-- The finite candidate denominator, input width and selector score fit. -/
  counts : den < 2^w ∧ k*W i < 2^w ∧
    packRunWidth (Fintype.card (Cube D → Deck (p.asPath.depth last high (i.val+1)+1))) den k (W i) ≤ w
  /-- Both public rectangles, the seed list and the multiplied cable population fit. -/
  pointers : k*V i.val ≤ 2^w ∧ p.stageSeeds last high i ≤ 2^w ∧ V (i.val+1) ≤ 2^w ∧ E (i.val+1) ≤ 2^w ∧
    Nat.clog 2 (DirectoryCircuit.widthMultiplier e*(k*W i)+1) ≤ w

/-- The envelope used for one complete node, including the child validity
conjunction and all guessed histogram words. -/
noncomputable def nodeRows (last high k : ℕ) (V E : ℕ → ℕ) (i : Fin b) : ℕ :=
  k*V i.val + 2*(k*E i.val) +
    k*(Fintype.card (Cube D → Deck (p.asPath.depth last high (i.val+1)+1))+1) + p.stageSeeds last high i+1

/-- Compile every stage of a finite source path once on its named public pins.
All compiler thresholds precede the varying cover level and the actual table
capacities. Each compiled frame has both the measured source semantics and
the common polylogarithmic gate-and-word envelope. -/
theorem pathNode_frames (hm : 0 < m) :
    ∃ (den cut : Fin b → ℕ) (A z : ℕ), (∀ i, 0 < den i) ∧
      ∀ {P : Type} {bits : P → ℕ} (last high k : ℕ) (hk : 0 < k)
        (V E : ℕ → ℕ) (W : Fin b → ℕ) (w : ℕ),
        (∀ i, p.NodeRange last high k V E W w i (den i) (cut i)) →
        ∃ nodes : ∀ i : Fin b, p.Node last high V E w k i,
          (∀ i, SourceTemplate.NodeRun.{u,v} (P := Port k P i.val) (bits := width bits k i.val)
            (p.pattern i) (p.stepDepth last high i) hk (p.catalog (i.val+1)) (W i) (nodes i)) ∧
          ∀ i T, k*V i.val ≤ T → k*E i.val ≤ T → w ≤ Nat.clog 2 (T+1) →
            let vol := Fintype.card (Cube D → Deck (p.asPath.depth last high (i.val+1)+1))
            (nodes i).size + (2*k+4) + Fintype.card (Words (Seed (p.pattern i).bins
              (p.asPath.depth last high (i.val+1))) e.count w) ≤
              p.nodeRows last high k V E i * A * (Nat.clog 2 (T+vol+2)+1)^z := by
  choose den cut C e' hden make using fun i : Fin b => SourceTemplate.scheduledNode_envelope.{u,v} (p.pattern i) hm
  let A := Finset.univ.sup C
  let z := Finset.univ.sup e'
  refine ⟨den,cut,A,z,hden,?_⟩
  intro P bits last high k hk V E W w ranges
  let level := p.asPath.depth last high
  have one (i : Fin b) : ∃ f : p.Node last high V E w k i,
      SourceTemplate.NodeRun.{u,v} (P := Port k P i.val) (bits := width bits k i.val)
        (p.pattern i) (p.stepDepth last high i) hk (p.catalog (i.val+1)) (W i) f ∧
      ∀ T, k*V i.val ≤ T → k*E i.val ≤ T → w ≤ Nat.clog 2 (T+1) →
        let vol := Fintype.card (Cube D → Deck (level (i.val+1)+1))
        f.size+(2*k+4)+Fintype.card (Words (Seed (p.pattern i).bins (level (i.val+1))) e.count w) ≤
          p.nodeRows last high k V E i*A*(Nat.clog 2 (T+vol+2)+1)^z := by
    have r := ranges i
    obtain ⟨d,hd,hl⟩ := r.depth
    let seed := (seedLevel (A := (p.pattern i).bins.Bin) hl).symm.trans
      (Fintype.equivFin (Seed (p.pattern i).bins (level (i.val+1))))
    obtain ⟨dencap,total,score⟩ := r.counts
    obtain ⟨sites,seedcap,outSites,outEdges,charge⟩ := r.pointers
    obtain ⟨f,hcost,hsem⟩ := make i (P := Port k P i.val) (bits := width bits k i.val)
      (level i.val) (level (i.val+1)) d k (p.stepDepth last high i) r.floor hd hl hk r.cutoff
      (V i.val) (E i.val) (V (i.val+1)) (E (i.val+1)) (p.stageSeeds last high i) (W i) w
      (p.catalog (i.val+1)) (p.next i) r.sites r.cables seed dencap total score sites seedcap outSites outEdges charge
    refine ⟨f,hsem,?_⟩
    intro T hV hE hw vol
    have hc : C i ≤ A := Finset.le_sup (Finset.mem_univ i)
    have he : e' i ≤ z := Finset.le_sup (Finset.mem_univ i)
    apply (hcost T hV hE hw).trans
    exact Nat.mul_le_mul (Nat.mul_le_mul_left (p.nodeRows last high k V E i) hc)
      (Nat.pow_le_pow_right (Nat.succ_pos _) he)
  choose nodes semantics costs using one
  exact ⟨nodes,semantics,costs⟩

end PackedHistoryCircuit.Normalized.SourcePath

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryScheduleBudget

/-! # Sparse arrays throughout the calibrated history of the actual bottom grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The actual reserved rectangle at the boundary below outer level t. -/
noncomputable def boundary (start t : ℕ) : Shape :=
  epochRows e S.fanIn S.rounds (interiors S) (seedCount S start) (bottom (D := D) start) t

/-- Both boundaries and every input subdivision fit the processor address range. -/
theorem eventually_boundaries {a x : ℕ} (s : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let T := epochs s.τ n
      (∀ t ≤ T, (boundary S start t).volume V ≤ r*n) ∧
      ∀ t < T, ((boundary S start t).subdivide (interiors S)).volume V ≤ r*n := by
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  let g := PublicCapacity.epochFactor e S.fanIn S.rounds (interiors S) (bins S)
  have hg : 1 ≤ g := epochFactor_pos e S.positiveFanIn _ _ _
  have hτ : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have gr : (s.τ:ℝ)*Real.logb 2 g ≤ (s.α:ℝ)/10 := s.rate hg (epochGrowth_bounds S x).2.2.2.2.1
  have all := eventually_rectangle_range s.alpha_small hτ.le hg gr (dirs+3)
  filter_upwards [all, eventually_grid_volume (Cube D) dirs, eventually_ranges S s (fun _ => 0) (fun _ => 0)]
    with n hmax hbottom hrange
  intro r hr start V T
  have hs := (hrange r hr).1
  have cap : g^T*(bottom (D := D) start).volume V ≤ r*n := hmax r _ (hbottom r hr)
  constructor
  · intro t ht
    exact (epochRows_le e S.positiveFanIn _ _ V _ _ hs (bottom (D := D) start) t).trans
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hg ht)).trans cap)
  · intro t ht
    let sub := (boundary S start t).subdivide (interiors S)
    have bound : (sub.parallel S.fanIn).volume V ≤ g^T*(bottom (D:=D) start).volume V :=
      joinedRows_le e S.positiveFanIn _ _ V _ _ hs _ ht S.rounds_pos
    have hsite := Nat.le_mul_of_pos_left sub.sites S.positiveFanIn
    have hedge := Nat.le_mul_of_pos_left sub.edges S.positiveFanIn
    have mono : sub.volume V ≤ (sub.parallel S.fanIn).volume V := by
      dsimp only [Shape.volume,Shape.parallel]
      omega
    exact mono.trans (bound.trans cap)

/-- On the fixed site schedule the actual calibrated copy and rectangular
growth rates pay for the entire accepted-word circuit and all of its count
pins, including every boundary pass and every repeated bottom input. -/
theorem eventually_schedule_history {a x : ℕ} (s : EpochScales S a x) (C exponent Q : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let T := epochs s.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      ∀ (σ : Type) [Fintype σ] (O : ℕ → Type) (W G : ℕ → ℕ → Type)
        [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
        (f : Frame σ (O 0)) (inner : ∀ t, t<T → Steps S.fanIn S.rounds (W t) (G t))
        (pre : ∀ t, t<T → Frame (Fin (S.fanIn^S.rounds) × O t) (Fin (S.fanIn^S.rounds) × W t 0))
        (post : ∀ t, t<T → Frame ((Fin (S.fanIn^S.rounds) × O t) ⊕ W t S.rounds) (O (t+1))),
        RectangleWork e (interiors S) V (logWidth r n) C exponent (seedCount S start) (bottom (D:=D) start) f inner pre post →
        ((Q*(compile (nestedSteps inner pre post) T le_rfl (repeatLeaf (S.fanIn^S.rounds) f T)).size +
          Fintype.card (Slot (S.fanIn^S.rounds) (fun t => Slot S.fanIn (G t) S.rounds) T) : ℕ) : ℝ) <
          r*(n:ℝ)^(92/100:ℝ) := by
  have hτ : 0<(s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have copies := s.rate (epochCopies_pos S) (epochGrowth_bounds S x).2.1
  have growth := s.rate (epochFactor_pos e S.positiveFanIn S.rounds (interiors S) (bins S))
    (epochGrowth_bounds S x).2.2.2.2.1
  have ht : (s.τ:ℝ)*Real.logb 2 (S.fanIn^S.rounds : ℕ) ≤ (s.α:ℝ) :=
    copies.trans (by linarith [show 0 < (s.α:ℝ) by exact_mod_cast s.alpha_pos])
  obtain ⟨ω,hω,work⟩ := eventually_rectangular_history_92 e (interiors S) (bins S) C exponent Q
    s.alpha_small hτ s.tau_small S.positiveFanIn ht growth
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  refine ⟨ω,hω,?_⟩
  filter_upwards [work (dirs+3) (by positivity),eventually_grid_volume (Cube D) dirs,
    eventually_ranges S s (fun _ => 0) (fun _ => 0)] with n bound bottomBound ranges
  intro r hr hr' T start V
  exact bound r hr hr' V (seedCount S start) (bottom (D:=D) start) (ranges r hr).1 (bottomBound r hr)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end
