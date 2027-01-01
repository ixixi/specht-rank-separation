module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0277
public import OAI.Computability.BorderVNP.PlaneProof.S0391
public import OAI.Computability.BorderVNP.PlaneProof.S0366
public import OAI.Computability.BorderVNP.PlaneProof.S0383
public import OAI.Computability.BorderVNP.PlaneProof.S0241
public import OAI.Computability.BorderVNP.PlaneProof.S0121
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0290
public import OAI.Computability.BorderVNP.PlaneProof.S0311
public import OAI.Computability.BorderVNP.PlaneProof.S0030

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointSchedule

/-! # A simultaneous physical schedule for the border diagonal

The shortening and cube fix the rational scales. The common processor
exponent is reduced to meet all fixed-program bounds. The replication
and candidate-circuit exponents are chosen strictly inside that range.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Packing PackedHistoryCircuit.Normalized Cover Epoch TeamScales

universe u v

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}

theorem EpochScales.copy_rate {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra) :
    (s.τ : ℝ)*Real.logb 2 (epochCopies S) ≤ (s.α : ℝ) := by
  have h := s.rate (epochCopies_pos S) (epochGrowth_bounds S extra).2.1
  have pos : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  linarith

/-- Exponents and uniform runtime estimates for the same normalized epoch
and fixed machine-size choices. The fourth and fifth integer parameters
bound the packet translator, independent of the later field chart. -/
structure JointSchedule {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra)
    (E d Q A B j : ℕ) where
  /-- Largest admitted batch exponent. -/
  ω : ℝ
  /-- Exponent of the actual batch size. -/
  ρ : ℝ
  /-- Exponent of the candidate circuit size. -/
  σ : ℝ
  sigma_pos : 0 < σ
  sigma_rho : σ < ρ
  rho_omega : ρ < ω
  parse_gap : 3*ρ < (s.τ:ℝ)/20
  publicWork : WorkBudget s d Q ω
  geometry : GeometryBudget E d (epochCopies S) s.α s.τ ω
  program : ProgramBudget s.α s.τ E d ω
  machine : MachineBudget.{u} s.α s.τ E d A B j ω

/-- Choose the processor exponent after the fixed machine and history bounds
are known. Any additional fixed-program cutoff can be included in the same
choice. Neither stretched-exponential parameter has yet been selected. -/
theorem exists_jointSchedule {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra)
    (ha : 1 ≤ a) (E d Q A B j : ℕ) {limit : ℝ} (hlimit : 0 < limit) :
    ∃ b : JointSchedule.{u} s E d Q A B j, b.ω ≤ limit := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  obtain ⟨wm,hm,machine⟩ := exists_machineBudget.{u} α0 s.alpha_small τ0 s.tau_small E d A B j
  obtain ⟨wg,hg,geometry⟩ := exists_geometryBudget α0 s.alpha_small τ0 s.tau_small E d (epochCopies S)
  obtain ⟨wp,hp,work⟩ := exists_workBudget s ha d Q
  obtain ⟨wt,ht,program⟩ := exists_programBudget α0 s.alpha_small τ0 s.tau_small E d
  let ω := min limit (min wt (min wp (min wg wm)))
  have hω : 0 < ω := lt_min hlimit (lt_min ht (lt_min hp (lt_min hg hm)))
  let ρ := min ω ((s.τ:ℝ)/60)/2
  have hρ : 0 < ρ := by dsimp [ρ]; exact div_pos (lt_min hω (by positivity)) (by norm_num)
  have hρw : ρ < ω := by
    have h := min_le_left ω ((s.τ:ℝ)/60)
    dsimp [ρ]; linarith
  have gap : 3*ρ < (s.τ:ℝ)/20 := by
    have h := min_le_right ω ((s.τ:ℝ)/60)
    dsimp [ρ]; linarith
  have hus : ω ≤ min wt (min wp (min wg wm)) := min_le_right ..
  have hu := hus.trans (min_le_right ..)
  have hgm := hu.trans (min_le_right ..)
  exact ⟨⟨ω,ρ,ρ/2,by positivity,by linarith,hρw,gap,
    work.shrink (hu.trans (min_le_left ..)), geometry.shrink (hgm.trans (min_le_left ..)),
    program.shrink (hus.trans (min_le_left ..)),machine.shrink (hgm.trans (min_le_right ..))⟩,min_le_left ..⟩

variable {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- Use the actual evaluator's 64-register sorter edge type. The subtotal
and occurrence words share the chosen RAM word capacity. -/
noncomputable def JointSchedule.physical (b : JointSchedule.{u} s E d Q A B j) : StretchSchedule :=
  physicalSchedule b.sigma_pos b.sigma_rho (epochCopies S) (epochCopies_pos S)
    (by exact_mod_cast s.tau_pos.le) s.copy_rate (by linarith [s.alpha_small]) 64 (E+1) (E+1) (E+1)

/-- The source multiplicity and all machine widths agree on every positive input. -/
theorem JointSchedule.sizes (b : JointSchedule.{u} s E d Q A B j) {n : ℕ} (hn : 1 ≤ n) :
    let R := teams s.α s.τ (epochCopies S) n
    let w := logWidth (stretch b.ρ n) n^(E+1)
    b.physical.teamsPred n+1 = R ∧ b.physical.link n = link ((s.τ:ℝ)/5) R n ∧
    b.physical.word n = w ∧ b.physical.tally n = w ∧ b.physical.multBits n = w := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  apply physicalSchedule_teams
  · exact_mod_cast s.alpha_pos.le
  · exact hn

/-- Calibration precedes all hardware and length choices. The returned
normalized epoch runs on enriched public states, including complete-pin programs. -/
theorem exists_calibrated_scales (K : Type*) [Field K] (e : PaidIdentity F D m)
    (hm : 0 < m) (minimum extra : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
      ∃ S : SiteSchedule e, (∀ t ≥ S.floor, S.FitsLevels t ∧ S.HasLeaves t ∧ S.RunsEnriched.{v} t) ∧
        Nonempty (EpochScales S (cube.pred+1) extra) := by
  obtain ⟨cube,hc⟩ := exists_fixedCube K minimum
  obtain ⟨S,run⟩ := exists_enriched_executions.{v} e hm
  exact ⟨cube,hc,S,run,exists_epochScales S (cube.pred+1) extra (by omega)⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportCell

/-! # Native execution and exact chronological choices of one owned cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Full native memory image for an owned cell, including its exact physically sampled tail. -/
def ReportCell.image {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (m : ℕ → ℕ) :=
  c.finalImage (c.localEnd q) (c.prefixImage q m)

/-- All numeric input and allocation conditions of an owned cell, on its chronological
natural memory images. No machine execution is assumed. -/
def ReportCell.Input {l : ReportLayout} (c : ReportCell l) (q : ReportCursor)
    (w p description : ℕ) (m : ℕ → ℕ) :=
  c.PrefixInput q w p description m ∧ c.PublishFit (c.localEnd q) w (c.prefixImage q m)

/-- Work for exactly this cell's compiled native instructions. -/
def ReportCell.work {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :=
  c.prefixCost q+publishCell.slots+(6*c.bits.length+6)

/-- Each step preserves the uniform outer inputs and advances the four persistent cursors.
The only choices are the emitted count and use flags of this one cell. -/
theorem ReportCell.runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (c : ReportCell l) (q : ReportCursor)
    (p description : ℕ) (hs : l.stable (readings s)) (hq : q.loaded (readings s))
    (cursor : (s 0).val=p) (input : c.Input q w p description (readings m)) :
    ∃ es t mt, Runs pub mac cellReports s m es t mt ∧ TraceOK es c.bits es.length ∧
      traceCost es ≤ c.work q ∧ l.stable (readings t) ∧ (c.after q).loaded (readings t) ∧
      (t 0).val=p+6 ∧ readings mt=c.image q (readings m) := by
  obtain ⟨a,u,mu,r₁,c₁,pre,img⟩ := c.prefix_runs pub mac s m l q p description hs hq cursor input.1
  obtain ⟨loc,ptr,num,start,sbase⟩ := pre
  obtain ⟨ls,lq,_,_,ext,_,supp,rows⟩ := loc
  have regs : c.PublishRegs (c.localEnd q) (readings u) := ⟨ls.1,num,start,sbase,ext,supp,rows⟩
  obtain ⟨b,t,mt,r₂,tr₂,cb,img₂,keep⟩ := publishGuess_runs pub mac u mu l c (c.localEnd q)
    regs (img ▸ input.2) (c.external_end q)
  have fields := r₁.unsigned_events (by decide)
  have tr₁ : TraceOK a [] a.length :=
    ⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (fields e he).1,fun e he => (fields e he).2⟩
  have run := r₁.seq r₂
  refine ⟨_,t,mt,run,?_,?_,l.stable_after run hs (by decide),?_,?_,?_⟩
  · rw [List.length_append,tr₂.1]
    simpa only [List.nil_append] using tr₁.append tr₂
  · rw [show traceCost (a++b)=traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..,cb,work,
      Nat.add_assoc]
    exact Nat.add_le_add_right c₁ _
  · rw [c.global_end q] at lq
    obtain ⟨packed,desc,refs,prior⟩ := lq
    exact ⟨(congrArg Fin.val (keep 20 (by decide) (by decide) (by decide))).trans packed,
      (congrArg Fin.val (keep 30 (by decide) (by decide) (by decide))).trans desc,
      (congrArg Fin.val (keep 31 (by decide) (by decide) (by decide))).trans refs,
      (congrArg Fin.val (keep 32 (by decide) (by decide) (by decide))).trans prior⟩
  · exact (congrArg Fin.val (keep 0 (by decide) (by decide) (by decide))).trans ptr
  · rw [img₂,img,image]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellTeamPreparedUnits

/-! # Complete sparse input charge for the Section 11 owned cell tasks

The common geometry packet pays for its public words, its box ordinals and all
count addresses. Both original-site tables and per-bundle binding records charge
the delivered source intervals. Extra individual-use bits are indexed by their
original batch, parameter and binary place.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open BorderVNP.Cube Cube.Physical Cube.TeamRowClock Crossing Packing.CellAddresses CellPacket
open DiagonalTallyCellReports CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacketGeometry
open scoped Classical

private theorem report_width {l : ReportLayout} {Site : Type} (p : Placed Site)
    (number : p.reports.length=l.gadgets) (widths : ∀ v ∈ p.reports, v.length=l.countWidth) :
    l.gadgets*l.countWidth ≤ (p.parts.flatMap Part.publicBuffer).length := by
  have eq : (p.reports.map List.length).sum = p.reports.length*l.countWidth := by
    rw [List.map_congr_left (g := fun _ => l.countWidth) (fun v h => widths v h)]
    simp
  rw [←number,←eq]
  exact count_digits_le_public p

/-- Account for the genuine public and private parts of a supplemented packet.
The true external input may be either a contiguous field or a compressed stream. -/
theorem prepared_by_width {Site A : Type} [Fintype A] {dim blocks b K h : ℕ}
    {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ} {D : LengthDeclaration dim g.groups}
    {label : Fin g.cells → Label (dim+1) g.groups} {recv : A → Fin g.cells} {incoming : A → ℕ}
    (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (X w description : ℕ) (positive : 1 ≤ description)
    (pass : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256)
    (places : Fin g.cells → Placed Site) (p d : ℕ)
    (counts : ∀ owner team, assignedSum owner team (fun c => ((places c).parts.flatMap Part.publicBuffer).length) ≤ 2^p ∧
      assignedSum owner team (fun c => (places c).boxes.length+6) ≤ 2^d)
    (l : ReportLayout) (r : Fin g.cells → ReportCell l) (cursor : Fin g.cells → LocalReportCursor)
    (bundleBase : Fin g.cells → ℕ) (memory : Fin g.cells → ℕ → ℕ)
    (rc : ∀ c, (places c).reports.length=l.gadgets)
    (digits : ∀ c, ∀ v ∈ (places c).reports, v.length=l.countWidth)
    (supply : Fin g.cells → ℕ) (limit : ℕ)
    (exterior : ∀ c, assigned (teams.owners+(label c D.1).val)=team.val →
      (places c).external.length=supply c+(r c).tailWidth)
    (hidden : BitDelivery (fun j : (c : Fin g.cells) × Fin ((places c).boxes.filterMap Sum.getRight?).length => j.1)
      (fun _ => description) recv incoming)
    (bundles : BitDelivery (fun j : (c : Fin g.cells) × Fin (r c).bundles.length => j.1) (fun _ => description) recv incoming)
    (R H B : ℕ) :
    let owner := fun c : Fin g.cells => assigned (teams.owners+(label c D.1).val)
    assignedSum owner team.val supply ≤ limit →
    (∀ c, owner c=team.val → bundleInputs w l description (r c).bundles (cursor c) (bundleBase c) (memory c)) →
    (((c : {c : Fin g.cells // owner c=team.val}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) →
    assignedSum owner team.val (fun c => Supplement.units (places c) (bindingRows (r c).bundles (cursor c)) w description) ≤
      2*(w+1)*(2^p+2^d) + 18*(w+1)*X + 2*X + limit + R*(H*B) := by
  intro owner supplied bundleInput original
  let selected := Finset.univ.filter fun c => owner c=team.val
  let Pwords (c : Fin g.cells) := ((places c).parts.flatMap Part.publicBuffer).length
  let Box (c : Fin g.cells) := (places c).boxes.length+6
  let O (c : Fin g.cells) := ((places c).boxes.filterMap Sum.getRight?).length
  let Fwords (c : Fin g.cells) := ((bindingRows (r c).bundles (cursor c)).flatMap record).length
  let U (c : Fin g.cells) := ((r c).bundles.map ReportBundle.useCount).sum
  let weight (f : Fin g.cells → ℕ) := ∑ c ∈ selected, f c
  have re (f : Fin g.cells → ℕ) : assignedSum owner team.val f = weight f := assigned_eq_sum ..
  obtain ⟨pub,box⟩ := counts owner team.val
  change assignedSum owner team.val Pwords ≤ 2^p at pub
  change assignedSum owner team.val Box ≤ 2^d at box
  rw [re] at pub box
  obtain ⟨del,_⟩ := assigned_input_bounds schedule image team X pass
  change assignedSum (owner ∘ recv) team.val incoming ≤ X at del
  have o := (hidden.ordinal_load O description owner team.val).trans del
  have ob := (bundles.ordinal_load (fun c => (r c).bundles.length) description owner team.val).trans del
  rw [re] at o ob
  have Fbound : weight Fwords ≤ 18*X := by
    have each (c : Fin g.cells) (hc : c ∈ selected) :
        Fwords c ≤ 18*description*(r c).bundles.length := by
      have h := binding_words_le l _ _ _ _ (bundleInput c (Finset.mem_filter.mp hc).2)
      exact h.trans (Nat.mul_le_mul_right _ (by omega))
    have h := Finset.sum_le_sum (s:=selected) each
    rw [←Finset.mul_sum,Nat.mul_assoc] at h
    exact h.trans (Nat.mul_le_mul_left 18 ob)
  have metadataCost : (description+1)*weight O ≤ 2*X := by
    have bound := Nat.le_mul_of_pos_left (weight O) positive
    rw [Nat.add_mul,Nat.one_mul]; omega
  rw [re] at supplied
  have uses := owned_use_le owner team.val (fun c => (r c).bundles) original
  change assignedSum owner team.val U ≤ R*(H*B) at uses
  rw [re] at uses
  have countBits : weight (fun _ => l.gadgets*l.countWidth) ≤ weight Pwords :=
    Finset.sum_le_sum (fun c _ => report_width (places c) (rc c) (digits c))
  have eq (c : Fin g.cells) (hc : owner c=team.val) : Supplement.units (places c) (bindingRows (r c).bundles (cursor c)) w description =
      (w+1)*(Pwords c+Box c+Fwords c) + (description+1)*O c + supply c + l.gadgets*l.countWidth + U c := by
    rw [Supplement.units,Placed.units_plan,exterior c hc,ReportCell.tailWidth]
    dsimp only [Pwords,Box,Fwords,O,U]
    ring
  rw [assigned_eq_sum]
  change (∑ c ∈ selected, _) ≤ _
  rw [Finset.sum_congr rfl (fun c (hc : c ∈ selected) => eq c (Finset.mem_filter.mp hc).2)]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  rw [show l.gadgets*(∑ _ ∈ selected,l.countWidth) = weight (fun _ => l.gadgets*l.countWidth) from Finset.mul_sum ..]
  change (w+1)*(weight Pwords+weight Box+weight Fwords)+(description+1)*weight O+weight supply+
    weight (fun _ => l.gadgets*l.countWidth)+weight U ≤ _
  have geom := Nat.mul_le_mul_left (w+1) (Nat.add_le_add pub box)
  have extra := Nat.mul_le_mul_left (w+1) Fbound
  have pay : weight Pwords ≤ (w+1)*(2^p+2^d) := pub.trans ((Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ (by omega)))
  rw [Nat.mul_add (w+1) _ (weight Fwords)]
  calc
    _ ≤ (w+1)*(2^p+2^d)+(w+1)*(18*X)+2*X+limit+(w+1)*(2^p+2^d)+R*(H*B) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add geom extra) metadataCost) supplied)
        (countBits.trans pay)) uses
    _ = _ := by ring

/-- True source ordinals, geometry sections and group-schedule loads bound the sum
of every native input unit in the owned supplemental tasks. The hypothesis about
power slots is a map on individual marked uses and preserves their multiplicity. -/
theorem prepared_units {Site E I A P : Type} [Fintype A] [Fintype P] {z s dim edges blocks b K h : ℕ}
    {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ} {D : LengthDeclaration dim g.groups}
    {label : Fin g.cells → Label (dim+1) g.groups} {recv : A → Fin g.cells} {incoming : A → ℕ}
    {bits : P → ℕ} (N : Network z P bits) (cell : N.Site → Fin g.cells) (ord : N.CrossingEdge cell ≃ Fin edges)
    (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (X w description : ℕ) (positive : 1 ≤ description)
    (pass : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256)
    (capacity : ∀ pair, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) pair ≤ blocks*(h*b))
    (portDelivery : BitDelivery (cell ∘ N.attach) bits recv incoming)
    (T : LiveWords.Template E I Site s g.cells) (site : Fin s → Fin g.cells) (arg : E → ℕ)
    (fields : Fin s → I → ℕ) (places : Fin g.cells → Placed Site) (shape : SourceShape places (T.directory site arg fields))
    (p d : ℕ) (pf : g.cells+T.atoms.length+g.cells ≤ 2^p)
    (df : g.cells+(Schema.coords T.chunkLabels.length).length+g.cells ≤ 2^d)
    (l : ReportLayout) (r : Fin g.cells → ReportCell l) (cursor : Fin g.cells → LocalReportCursor)
    (bundleBase : Fin g.cells → ℕ) (memory : Fin g.cells → ℕ → ℕ)
    (rc : ∀ c, (places c).reports.length=l.gadgets)
    (digits : ∀ c, ∀ v ∈ (places c).reports, v.length=l.countWidth)
    (exterior : ∀ c, (places c).external.length=suppliedSize N cell c+(r c).tailWidth)
    (hidden : BitDelivery (fun j : (c : Fin g.cells) × Fin ((places c).boxes.filterMap Sum.getRight?).length => j.1)
      (fun _ => description) recv incoming)
    (bundles : BitDelivery (fun j : (c : Fin g.cells) × Fin (r c).bundles.length => j.1) (fun _ => description) recv incoming)
    (R H B : ℕ) :
    let owner := fun c : Fin g.cells => assigned (teams.owners+(label c D.1).val)
    (∀ c, owner c=team.val → bundleInputs w l description (r c).bundles (cursor c) (bundleBase c) (memory c)) →
    (((c : {c : Fin g.cells // owner c=team.val}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) →
    assignedSum owner team.val (fun c => Supplement.units (places c) (bindingRows (r c).bundles (cursor c)) w description) ≤
      2*(w+1)*(2^p+2^d) + 18*(w+1)*X + 3*X + 2*(1000000*X/256) + R*(H*B) := by
  intro owner bundleInput original
  have supplied := supplied_le N cell ord schedule image team X pass capacity portDelivery
  have paid := prepared_by_width schedule image team X w description positive pass places p d
    (geometry_counts T site arg fields places shape pf df) l r cursor bundleBase memory rc digits (fun c => suppliedSize N cell c) (2*(1000000*X/256)+X)
    (fun c _ => exterior c) hidden bundles R H B supplied bundleInput original
  dsimp only [owner]
  omega

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeTimedModes

/-! # The two physical broadcast modes in the timed signed diagonal contraction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator TeamScales Filter Diagonal.Layout
open scoped Classical BigOperators

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- True native value of the installed startup and evaluator, on the original
header determined by the processor input and the external wire assignment. -/
noncomputable def packetNative (G : Wiring R r t d link inner n Edge) (eval : Code) (mac : TeamOpcode.Macros w 8)
    (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ticks burst clock : ℕ) (ext : Exterior R r link → Bool) (u : Fin (R+1)) : ℤ :=
  let a := args u
  let F := G.processorFields u pin ext a.ibase a.hbase a.starbase
  nativeValue (processorMachine (withStartup eval) (pub u) mac (reg u) F) ticks burst clock

/-- Only the positive branch tag contributes to the evaluator term. Its signed
integer counts the same native program with the same original charged cutoff. -/
noncomputable def positiveMaskedNativeValue (G : Wiring R r t d link inner n Edge) (eval : Code) (mac : TeamOpcode.Macros w 8)
    (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ticks burst clock : ℕ) (ext : Exterior R r link → Bool) (u : Fin (R+1)) : ℤ :=
  if modeTag (w:=w) G args pin ext u=0 then 0 else packetNative G eval mac pub reg args pin ticks burst clock ext u

/-- On each true physical packet, every nonzero signed native value forces the common
broadcast guard. The proof covers both tags and uses no assumption about success. -/
theorem packetNative_guarded (physical : UniversalMachine.Program) {a e : ℕ} (eval : Code)
    (mac : TeamOpcode.Macros w 8) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n e) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1))
    (he : eval.withoutAccept = true) :
    let P := (withStartup eval).program
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let a := args u
    let f := G.transferFrame u a.header a.dst
    let L := G.pinLayout u a.ibase a.hbase a.starbase
    a.Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n) →
    packetUnitBudget a.advice.count w f L ≤ S.limit.val →
    packetNative G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u ≠ 0 →
      f.Agrees (readings (modeMemory (w:=w) G args pin ext u)) := by
  intro P G a f L ready time nonzero
  let p := pack u
  by_cases zero : modeTag (w:=w) G args pin ext u = 0
  · obtain ⟨stride,count,cap,identity⟩ := ready.pinRoom
    have unit := jointPacket_unit_valueWith physical P S pack link n e fit u pin ext a.header a.dst a.ibase a.hbase a.starbase
      (S.publicWords u) mac (S.registers u) a.advice eval he S.limit.val S.burst.val (n^25)
      ready.operands ready.physical ready.gather ready.extended ready.literalOffset ready.packet ready.reference zero
      stride count cap ready.apart (fun _ => identity) time
    apply mode_agrees_of_unit G args pin ext p.reference ready.physical
    by_contra failed
    exact nonzero (unit.trans (ite_eq_right failed))
  · have small : jointBudget a.advice.count w+f.readTicks+2 ≤ S.limit.val := by
      unfold packetUnitBudget at time
      omega
    have checked := jointPacket_eval_valueWith physical P S pack link n e fit u pin ext a.header a.dst a.ibase a.hbase a.starbase
      (S.publicWords u) mac (S.registers u) a.advice eval he S.limit.val S.burst.val (n^25)
      ready.operands ready.physical ready.gather ready.extended ready.literalOffset ready.packet ready.reference zero small
    by_contra failed
    exact nonzero (checked.1 failed)

/-- A nonzero positive masked coefficient actually ran the selected evaluator
after the common packet copy. Its remaining tick allowance subtracts the physical
prefix already consumed, and the copied header and reference are available in RAM. -/
theorem positiveMasked_residual (physical : UniversalMachine.Program) {a e : ℕ} (eval : Code)
    (mac : TeamOpcode.Macros w 8) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n e) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1)) (he : eval.withoutAccept = true) :
    let P := (withStartup eval).program
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let a := args u
    let f := G.transferFrame u a.header a.dst
    let L := G.pinLayout u a.ibase a.hbase a.starbase
    let F := G.processorFields u pin ext a.ibase a.hbase a.starbase
    let scalar := positiveMaskedNativeValue G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u
    a.Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n) →
    packetUnitBudget a.advice.count w f L ≤ S.limit.val → scalar ≠ 0 →
    modeTag (w:=w) G args pin ext u ≠ 0 ∧ f.Agrees (readings (modeMemory (w:=w) G args pin ext u)) ∧
    ∃ used b mb, used ≤ jointBudget a.advice.count w+f.readTicks+2 ∧ F.ContainsInput mb ∧
      Frame L (readings (S.publicWords u)) (readings mb) ∧
      (∀ j < a.header, readings mb (a.dst+j) = readings (modeMemory (w:=w) G args pin ext u) (f.addr f.partner j)) ∧
      scalar = boundedValue eval (S.publicWords u) mac b mb (S.limit.val-used) S.burst.val (n^25) := by
  intro P G a f L F scalar ready time nonzero
  have tag : modeTag (w:=w) G args pin ext u ≠ 0 := fun zero => nonzero (ite_eq_left zero)
  have live : scalar = packetNative G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u :=
    ite_eq_right tag
  have guard := packetNative_guarded physical eval mac S pack fit args pin ext u he ready time (live ▸ nonzero)
  have small : jointBudget a.advice.count w+f.readTicks+2 ≤ S.limit.val := by unfold packetUnitBudget at time; omega
  have replay := jointPacket_eval_valueWith physical P S pack link n e fit u pin ext a.header a.dst a.ibase a.hbase a.starbase
    (S.publicWords u) mac (S.registers u) a.advice eval he S.limit.val S.burst.val (n^25) ready.operands ready.physical
    ready.gather ready.extended ready.literalOffset ready.packet ready.reference tag small
  obtain ⟨used,b,mb,ticks,input,frame,copied,_,eq⟩ := replay.2 guard
  exact ⟨tag,guard,used,b,mb,ticks,input,frame,copied,live.trans eq⟩

/-- The native sum has one reference column and an independent positive-evaluator
contribution. All physical zero-tag and positive-tag products come from actual
finite RAM executions on real installed wires, and mixed successful tags are impossible. -/
theorem eventually_packet_modes {ξ η : ℝ} (hξ : 0 < ξ) (small : ξ ≤ 1) (eta : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (physical : UniversalMachine.Program) (R r w a d e : ℕ) (eval : Code)
      (mac : TeamOpcode.Macros w 8) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
      (fit : fitsWith physical 64 32 r w a R (TeamScales.link ξ (R+1) n) n e)
      (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool), eval.withoutAccept = true →
      R+1 ≤ width n η → ticks ξ r n ≤ S.limit.val →
      let G := wiringWith physical (withStartup eval).program (S.withPacket pack) d (TeamScales.link ξ (R+1) n) n e fit
      (∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
      (∑ ext, ∏ u, packetNative G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u) =
        (if pin = (pack 0).reference then 1 else 0) +
        ∑ ext, ∏ u, positiveMaskedNativeValue G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u := by
  filter_upwards [eventually_wired_unit_columnWith hξ small eta,eventually_packetUnitBudget_le_ticks hξ small eta] with n unit budget
  intro physical R r w a d e eval mac S pack fit args pin he bound cutoff G fitted
  let V := packetNative G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25)
  have agreed (ext : Exterior R r (TeamScales.link ξ (R+1) n) → Bool) (u : Fin (R+1)) (hz : V ext u ≠ 0) :
      (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w:=w) G args pin ext u)) := by
    let a := args u
    let f := G.transferFrame u a.header a.dst
    let L := G.pinLayout u a.ibase a.hbase a.starbase
    have team : (f.teams:ℝ) ≤ (n:ℝ)^η :=
      (Nat.cast_le.mpr bound).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have h := fitted u
    have time := budget w d ((S.publicWords u) 0).val (pack u) a.advice f L h.physical rfl team h.packet h.gather.count rfl
    exact packetNative_guarded physical eval mac S pack fit args pin ext u he h (time.trans cutoff) hz
  have split := sum_mode_products G pin args (fun u => ((S.publicWords u) 0).val) (fun u => (fitted u).physical) V agreed
  apply split.trans
  apply congrArg₂ (· + ·)
  · exact unit physical R r w a d e eval mac S pack fit args pin he bound cutoff fitted
  · rfl

/-- Apply the mode decomposition to the sewn signed contraction of the genuine
trusted-clock packet program. The unit-tag part is the Kronecker reference column;
the positive part retains exactly the original finite RAM path clocks and weights. -/
theorem eventually_sewn_packet_modes {Q Γ : Type} [Fintype Q] {m g : ℕ} {ξ η : ℝ}
    (hξ : 0 < ξ) (small : ξ ≤ 1) (eta : η ≤ 1-ξ) (eval : Code) (he : eval.withoutAccept = true)
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (mark : Fin 8 → Γ) (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    let P := (withStartup eval).program
    let physical := TeamSite.TimedProcessor.machine P lib mark
    ∀ᶠ t : ℕ in atTop, ∀ (R r w a d e : ℕ) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
      (fit : fitsWith physical 64 32 r w a R (TeamScales.link ξ (R+1) (t+1)) (t+1) e) (_hr : 0 < r)
      (_geo : TeamSiteConsistency.Geometry r (t+1) ((withStartup eval).slots+1) w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ t+1 → 2+e+Nat.clog 2 r ≤ t+1 →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ t+1 → S.block.val ≤ t+1 →
      R+1 ≤ width (t+1) η → ticks ξ r (t+1) ≤ S.limit.val →
      ∀ (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool),
        let G := wiringWith physical P (S.withPacket pack) d (TeamScales.link ξ (R+1) (t+1)) (t+1) e fit
        (∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w (t+1))) →
        (∀ ext u j, ((G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase).row j).length ≤ 3*S.block.val) →
        Diagonal.signedContraction G.slot pin =
          (if pin=(pack 0).reference then 1 else 0) +
          ∑ ext, ∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib ((t+1)^25+1))
            S.publicWords S.registers args pin S.limit.val S.burst.val ((t+1)^25) ext u := by
  intro P physical
  filter_upwards [TeamSite.TimedProcessor.eventually_sewn_contraction P lib mark distinct,
    (tendsto_add_atTop_nat 1).eventually (eventually_packet_modes hξ small eta)] with t sewn modes
  intro R r w a d e S pack fit hr geo hw hd hL hblock hteams hlimit args pin G fitted own
  let mac : TeamOpcode.Macros w 8 := TeamSiteEvents.macros lib ((t+1)^25+1)
  have machineValue := sewn R r w a d (TeamScales.link ξ (R+1) (t+1)) e (S.withPacket pack) fit hr geo hw hd hL hblock pin
    (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) own
  have split := modes physical R r w a d e eval mac S pack fit args pin he hteams hlimit fitted
  exact machineValue.trans split

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNumberedEnrichedTape

/-! # Numbered formal row on the actual public bit-frame execution -/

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
noncomputable local instance numberedBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type} [Fintype Gadget]
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (encode : Pin → Fin pins → Bool)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

/-- Each physical path has one public geometry history, one original private
route assignment per batch copy, then one passing packed cube assignment.
The public rows retain their actual per-branch sparse names and saved bits. -/
noncomputable abbrev assignedPath (i : Pin) :=
  Assigned.Path (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg)
    (fun i _ => bank i) cubePos i

/-- All scalar positions, including selected zero positions, and all real
parameter occurrences on this assignment, in the reader's native order. -/
noncomputable def assigned (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (i : Pin) (v : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i) :=
  Assigned.numbered (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg)
    (fun i _ => bank i) cubePos ord (SewnTape.teamNumber _ T copies R count) i v

/-- Equation (11.2) on the original wired parse table. The same named
fine verifier is used on every substituted pin, on all subsequent choices
of literal tails and at every finite scalar specialization. -/
theorem numbered_expansion (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (cube : ValidTables (values ∘ cubePos)) (i : Pin)
    (delivered : ∀ z, let a := freeLane hg (gridRoom (SewnTape.wiring p fit free pins) Fintype.card_pos) z
      bank i a.1 a.2 = freeBits (SewnTape.wiring p fit free pins) (encode i) z) :
    numberedSubstituted E k s ord (SewnTape.wiring p fit free pins).slot (encode i) =
      ∑ v : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i,
        monomial (assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i v).exponents
          ((assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i v).coefficient values) :=
by
  have row := Assigned.numbered_row (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos
    ord (SewnTape.teamNumber _ T copies R count) (SewnTape.wiring p fit free pins).slot encode values cube i
  have sewn := substituted_eq p fit W position free count M bottom installed y hy pos hg
    values lookup (encode i) (bank i) delivered
  refine Eq.trans ?_ (Eq.trans (row (sewn.trans ?_)) ?_)
  · unfold numberedSubstituted
    exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl
  · apply Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _))
    intro q _
    exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl
  · exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSelectedRecordRanges

/-! # Record capacities of the assigned public arrays before each selector

The input subdivision, every measured combining step, and final site motion
use their own factors from the selected schedule. Their product is bounded
by its single calibrated epoch factor. This supplies the selector count
range for any admissible input carrying the stated true local record bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Epoch.Round Packing Shortening Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The local record multiplier incurred by the actual input subdivision. -/
noncomputable def subdivisionRecords :=
  1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius))

/-- Common per-stage multiplier in the prepared path's calibrated epoch bound. -/
noncomputable def combiningRecords := 1+∑ i, (S.source.pattern i).record*S.fanIn

private theorem record_pos : 1 ≤ S.recordFactor := by
  unfold SiteSchedule.recordFactor Epoch.Round.epochRecordFactor
  change 0 < _
  positivity

/-- Bound on localRecords in the outer boundary state, which omits the extra unit used by RecordsWithin. -/
noncomputable def boundaryBudget (base t : ℕ) := S.recordFactor^t*(1+base)-1

/-- Per-tile RecordsWithin capacity at a physical inner state. -/
noncomputable def innerCap (base t j : ℕ) := (combiningRecords S)^j*subdivisionRecords S*(1+boundaryBudget S base t)

/-- The outer budget counts the preceding local cap with the epoch factor. -/
theorem boundary_add (base t : ℕ) : 1+boundaryBudget S base t = S.recordFactor^t*(1+base) := by
  have pos : 0 < S.recordFactor^t*(1+base) := Nat.mul_pos (Nat.one_le_pow _ _ (record_pos S)) (by omega)
  unfold boundaryBudget
  omega

/-- The initial rectangle uses exactly the starting tile's assigned budget. -/
theorem boundary_zero (base : ℕ) : boundaryBudget S base 0 = base := by simp [boundaryBudget]

/-- The same outer budget supplies the terminal motion's record factor. -/
theorem boundary_next (base t : ℕ) :
    S.recordFactor*(1+boundaryBudget S base t) = 1+boundaryBudget S base (t+1) := by
  rw [boundary_add,boundary_add,pow_succ']; ring

/-- The input subdivision starts the combining recurrence on the actual prior budget. -/
theorem inner_zero (base t : ℕ) : innerCap S base t 0 = subdivisionRecords S*(1+boundaryBudget S base t) := by
  simp [innerCap]

/-- The expanded child record bound is closed under every actual prepared-stage factor. -/
theorem inner_next (base t : ℕ) (i : Fin S.rounds) :
    (S.source.pattern i).record*S.fanIn*innerCap S base t i.val ≤ innerCap S base t (i.val+1) := by
  have stage := Finset.single_le_sum (f := fun j => (S.source.pattern j).record*S.fanIn)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have cap : (S.source.pattern i).record*S.fanIn ≤ combiningRecords S :=
    stage.trans (Nat.le_add_left _ 1)
  apply (Nat.mul_le_mul_right _ cap).trans_eq
  unfold innerCap
  rw [pow_succ']; ring

/-- Even the final inner table remains within the next outer capacity with its unit included. -/
theorem inner_le_boundary (base t j : ℕ) (hj : j ≤ S.rounds) :
    innerCap S base t j ≤ 1+boundaryBudget S base (t+1) := by
  rw [←boundary_next]
  have pos : 1 ≤ combiningRecords S := by unfold combiningRecords; omega
  have cap : combiningRecords S^j * subdivisionRecords S ≤ S.recordFactor := by
    calc
      _ ≤ combiningRecords S^S.rounds * subdivisionRecords S := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos hj)
      _ ≤ (1+S.finalCap)*(combiningRecords S^S.rounds*subdivisionRecords S) := Nat.le_mul_of_pos_left _ (by omega)
      _ = _ := by
        unfold SiteSchedule.recordFactor Epoch.Round.epochRecordFactor combiningRecords subdivisionRecords
        ring
  exact Nat.mul_le_mul_right _ cap

/-- Every inner expanded record capacity fits one processor word scale once
the one-copy bundle plus all its initial private payload fits the square-root scale. -/
theorem caps_le_length {a x : ℕ} (s : EpochScales S a x) {base n : ℕ} (hn : 1 ≤ n)
    (hb : 1+base ≤ TeamScales.width n (1/2:ℝ)) :
    (∀ t ≤ epochs s.τ n, 1+boundaryBudget S base t ≤ n) ∧
    ∀ t < epochs s.τ n, ∀ j ≤ S.rounds, innerCap S base t j ≤ n := by
  have rate := s.rate (record_pos S) (epochGrowth_bounds S x).2.2.2.1
  have τ : 0 ≤ (s.τ:ℝ) := by exact_mod_cast s.tau_pos.le
  have hg := epoch_growth_le (by exact_mod_cast record_pos S : 1 ≤ (S.recordFactor:ℝ)) hn τ rate
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hb' : ((1+base:ℕ):ℝ) ≤ (n:ℝ)^(1/2:ℝ) :=
    (by exact_mod_cast hb : ((1+base:ℕ):ℝ) ≤ (TeamScales.width n (1/2:ℝ):ℝ)).trans
      (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
  have bound (t : ℕ) (ht : t ≤ epochs s.τ n) : 1+boundaryBudget S base t ≤ n := by
    rw [boundary_add]
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_pow]
    have power := Nat.pow_le_pow_right (record_pos S) ht
    have hpow : (S.recordFactor:ℝ)^t ≤ (n:ℝ)^((s.α:ℝ)/10) :=
      (by exact_mod_cast power : (S.recordFactor:ℝ)^t ≤ (S.recordFactor:ℝ)^epochs s.τ n).trans hg
    calc
      _ ≤ (n:ℝ)^((s.α:ℝ)/10)*(n:ℝ)^(1/2:ℝ) := mul_le_mul hpow hb' (Nat.cast_nonneg _) (by positivity)
      _ = (n:ℝ)^((s.α:ℝ)/10+1/2) := (Real.rpow_add (zero_lt_one.trans_le hn') _ _).symm
      _ ≤ (n:ℝ)^1 := Real.rpow_le_rpow_of_exponent_le hn' (by linarith [s.alpha_small])
      _ = n := Real.rpow_one _
  exact ⟨bound,fun t ht j hj => (inner_le_boundary S base t j hj).trans (bound (t+1) ht)⟩

/-- The geometric product tile count and the calibrated capacity bound the
actual total cable width presented to each selected kernel's comparator. -/
theorem eventually_record_words {a x : ℕ} (s : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → ∀ base : ℕ, 1+base ≤ TeamScales.width n (1/2:ℝ) →
      let T := epochs s.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      ∀ t < T, ∀ j ≤ S.rounds,
        Fintype.card (Cube D → Deck (S.level (EnrichedOuter.offset S start t) j+1))*innerCap S base t j ≤ (2*n*r)^2 := by
  filter_upwards [eventually_offsets S s,eventually_ge_atTop 1] with n offsets hn
  intro r hr base hb T start t ht j hj
  let d := EnrichedOuter.offset S start t
  obtain ⟨deep,vol⟩ := offsets r hr
  have old := EnrichedOuter.levels S deep ht
  let word := fun i => (S.source.pattern i).word
  have high := Adaptive.Levels.le_start word (S.high d-S.drop) S.last j
  change S.level d j ≤ S.level d 0 at high
  rw [S.start_level,old.2.2] at high
  have shallow : S.level d j ≤ start := high.trans (Nat.sub_le ..)
  have tile := PublicCapacity.tiles_mono (Cube D) (Nat.succ_le_succ shallow)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have expo : (n:ℝ)^(9/10:ℝ) ≤ n := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (9/10:ℝ) ≤ 1)
  have vnat : CoverScale.sites (Cube D) start ≤ r*n := by
    exact_mod_cast vol.trans (mul_le_mul_of_nonneg_left expo (Nat.cast_nonneg r))
  have vsize : Fintype.card (Cube D → Deck (S.level d j+1)) ≤ 2*n*r :=
    tile.trans (vnat.trans (by nlinarith))
  have count := (caps_le_length S s hn hb).2 t ht j hj
  have nfit : n ≤ 2*n*r := by nlinarith [Nat.mul_le_mul_left n hr]
  exact (Nat.mul_le_mul vsize (count.trans nfit)).trans_eq (sq _).symm

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSelectedTreeWork

/-! # Summing the measured public combining work over the true copy tree

All possible count words at each node are charged together with that node's
Boolean gates. The number of nodes at a height cancels the child factors
already included in the occupied and padded rows at that height.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening PublicCapacity Packing Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The common geometric factor used by the inner clause of the history compiler. -/
def receiptFactor (fan bins A p : ℕ) := (fan+bins+3)*A*63^p

/-- Convert the literal selected-node resource estimate to the physical
rectangle and processor address length of that same public stage. -/
theorem receipt_rowWork {r n start t : ℕ} {j : Fin S.rounds} {den cut : ℕ}
    (ranges : Ranges S r n start t j den cut) (A p cost : ℕ) :
    let shape := before S start t j
    let k := S.fanIn
    let vol := CoverScale.sites (Cube D) (stageLevel S start t (j.val+1))
    let V := CoverScale.sites (Cube D) start
    let L := logWidth r n
    let seeds := seedCount S start t j
    cost ≤ (k*shape.sites+2*(k*shape.edges)+k*(vol+1)+seeds+1)*A*
      (Nat.clog 2 (2^(60*L)+vol+2)+1)^p →
    cost ≤ rowWork (receiptFactor k (bins S) A p) V L p (shape.parallel k) := by
  intro shape k vol V L seeds hc
  have ht : vol ≤ V := ranges.tiles
  have hs : seeds ≤ V*bins S := by
    have hb := Finset.le_sup (f := fun i => Fintype.card (S.source.pattern i).bins.Bin) (Finset.mem_univ j)
    change Fintype.card (S.source.pattern j).bins.Bin ≤ bins S at hb
    simpa only [seeds,seedCount,dite_eq_left j.isLt,CoverScale.sites,vol] using Nat.mul_le_mul ht hb
  let rows := (shape.parallel k).volume V
  have hrow : k*shape.sites+2*(k*shape.edges)+k*(vol+1)+seeds+1 ≤ (k+bins S+3)*rows := by
    change k*shape.sites+2*(k*shape.edges)+k*(vol+1)+seeds+1 ≤ (k+bins S+3)*(k*shape.sites+k*shape.edges+V+1)
    have hvol := Nat.mul_le_mul_left k (Nat.succ_le_succ ht)
    nlinarith only [hs,hvol,Nat.zero_le (k*(k*shape.sites+k*shape.edges)),Nat.zero_le (bins S*(k*shape.sites+k*shape.edges+1))]
  have log : Nat.clog 2 (2^(60*L)+vol+2)+1 ≤ 63*L := ranges.words.2.2.2.2.2.2.2.2.2.2
  calc
    cost ≤ _ := hc
    _ ≤ ((k+bins S+3)*rows)*A*(63*L)^p :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hrow) (Nat.pow_le_pow_left log _)
    _ = _ := by dsimp only [rowWork,receiptFactor,rows]; rw [mul_pow]; ring

/-- Number of selected nodes at each static level times their actual
resource counts, summed over the entire rooted physical history. -/
def treeWork (fan rounds T : ℕ) (cost : Fin T → Fin rounds → ℕ) :=
  ∑ tj : Fin T × Fin rounds, fan^(rounds*T-(rounds*tj.1.val+tj.2.val+1))*cost tj.1 tj.2

/-- The true number of visited copies multiplies the attained row rectangle.
Its fan-in powers cancel exactly against the powers in that rectangle. -/
theorem treeWork_le (start T C L p : ℕ)
    (seeds : ∀ t j, seedCount S start t j ≤ CoverScale.sites (Cube D) start*bins S)
    (cost : Fin T → Fin S.rounds → ℕ)
    (measured : ∀ t j, cost t j ≤ rowWork C (CoverScale.sites (Cube D) start) L p
      ((before S start t j).parallel S.fanIn)) :
    treeWork S.fanIn S.rounds T cost ≤
      (T*S.rounds*((epochRowFactor S)^T*(bottom (D := D) start).volume (CoverScale.sites (Cube D) start)))*(C*L^p) := by
  let V := CoverScale.sites (Cube D) start
  let mult (tj : Fin T × Fin S.rounds) := S.fanIn^(S.rounds*T-(S.rounds*tj.1.val+tj.2.val+1))
  let rows (tj : Fin T × Fin S.rounds) := ((before S start tj.1 tj.2).parallel S.fanIn).volume V
  have hrow := tree_volume e S.positiveFanIn S.rounds (interiors S) V (bins S) (seedCount S start)
    seeds (bottom (D := D) start) T
  change (∑ tj : Fin T × Fin S.rounds, mult tj * rows tj) ≤
    T*S.rounds*((epochRowFactor S)^T*(bottom (D := D) start).volume V) at hrow
  change (∑ tj : Fin T × Fin S.rounds, mult tj*cost tj.1 tj.2) ≤ _
  calc
    _ ≤ ∑ tj : Fin T × Fin S.rounds, mult tj * rows tj * (C*L^p) :=
      Finset.sum_le_sum fun tj _ => (Nat.mul_le_mul_left _ (measured tj.1 tj.2)).trans_eq (by unfold rowWork; dsimp only [rows]; ring)
    _ = (∑ tj : Fin T × Fin S.rounds, mult tj * rows tj) * (C*L^p) := by rw [Finset.sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hrow

/-- All measured selected combining gates, child guards and guessed bits
together fit below the exponent 0.915, uniformly in the number of processors. -/
theorem eventually_treeWork {a x : ℕ} (s : EpochScales S a x) (C p : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let T := epochs s.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      (∀ t j, seedCount S start t j ≤ V*bins S) →
      ∀ cost : Fin T → Fin S.rounds → ℕ,
        (∀ t j, cost t j ≤ rowWork C V (logWidth r n) p ((before S start t j).parallel S.fanIn)) →
        (treeWork S.fanIn S.rounds T cost:ℝ) < r*(n:ℝ)^(915/1000:ℝ) := by
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  let G := epochRowFactor S
  have hG : 1 ≤ G := epochFactor_pos e S.positiveFanIn S.rounds (interiors S) (bins S)
  have τ : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have α : 0 ≤ (s.α:ℝ) := by exact_mod_cast s.alpha_pos.le
  have hteams := s.rate (epochCopies_pos S) (epochGrowth_bounds S x).2.1
  have hrow := s.rate hG (epochGrowth_bounds S x).2.2.2.2.1
  obtain ⟨ω,hω,work⟩ := eventually_sparse_resources_below s.alpha_small τ s.tau_small (epochCopies_pos S)
    (hteams.trans (by linarith)) (by exact_mod_cast hG : 1 ≤ (G:ℝ)) hrow p (915/1000:ℝ)
    (by linarith [s.alpha_small,s.tau_small])
  let A : ℝ := S.rounds*(dirs+3)*C
  refine ⟨ω,hω,?_⟩
  filter_upwards [work 1 (by norm_num),work A (by dsimp [A]; positivity),eventually_offsets S s,eventually_ge_atTop 1]
    with n growth charge offset hn
  intro r hr hrmax T start V seeds cost measured
  have htree := treeWork_le S start T C (logWidth r n) p seeds cost measured
  have ht : (treeWork S.fanIn S.rounds T cost:ℝ) ≤
      ((T:ℝ)*S.rounds*((G:ℝ)^T*((bottom (D := D) start).volume V:ℝ)))*(C*(logWidth r n:ℝ)^p) := by
    exact_mod_cast htree
  have hw : 1 ≤ width n (s.α:ℝ) := Nat.le_floor (by
    simpa using Real.one_le_rpow (by exact_mod_cast hn : 1≤(n:ℝ)) α)
  have g : (G:ℝ)^T ≤ (n:ℝ)^(1/100:ℝ) := by
    have gh := (growth r hr hrmax).2.1
    have hwidth : 1 ≤ (width n (s.α:ℝ):ℝ) := by exact_mod_cast hw
    calc
      _ ≤ (G:ℝ)^T*(width n (s.α:ℝ):ℝ) := le_mul_of_one_le_right (by positivity) hwidth
      _ ≤ (TeamScales.width n (1/100):ℝ) := by simpa only [one_mul] using gh
      _ ≤ _ := Nat.floor_le (Real.rpow_nonneg (by positivity) _)
  have team : 1 ≤ (teams s.α s.τ (epochCopies S) n:ℝ) := by
    have tpos : 1 ≤ teams s.α s.τ (epochCopies S) n := Nat.mul_pos hw (Nat.one_le_pow T _ (epochCopies_pos S))
    exact_mod_cast tpos
  have init : ((bottom (D := D) start).volume V:ℝ) ≤ (dirs+3:ℝ)*(r*(n:ℝ)^(9/10:ℝ)) := by
    have size : ((bottom (D := D) start).volume V:ℝ) ≤ (dirs+3:ℝ)*V := by
      exact_mod_cast grid_volume (Fintype.card_pos : 1 ≤ V) dirs
    exact size.trans (mul_le_mul_of_nonneg_left (offset r hr).2 (by positivity))
  calc
    _ ≤ _ := ht
    _ ≤ (T:ℝ)*S.rounds*((n:ℝ)^(1/100:ℝ)*((dirs+3)*(r*(n:ℝ)^(9/10:ℝ))))*(C*(logWidth r n:ℝ)^p) := by gcongr
    _ ≤ A*T*(teams s.α s.τ (epochCopies S) n:ℝ)*(r*(n:ℝ)^(9/10:ℝ))*(n:ℝ)^(1/100:ℝ)*(logWidth r n:ℝ)^p := by
      dsimp only [A]
      calc
        _ = ((S.rounds:ℝ)*(dirs+3)*C*T*1)*(r*(n:ℝ)^(9/10:ℝ))*(n:ℝ)^(1/100:ℝ)*(logWidth r n:ℝ)^p := by ring
        _ ≤ _ := by gcongr
    _ < _ := (charge r hr hrmax).2.2

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end
