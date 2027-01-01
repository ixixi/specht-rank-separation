module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0357
public import OAI.Computability.BorderVNP.PlaneProof.S0238
public import OAI.Computability.BorderVNP.PlaneProof.S0375
public import OAI.Computability.BorderVNP.PlaneProof.S0025
public import OAI.Computability.BorderVNP.PlaneProof.S0309
public import OAI.Computability.BorderVNP.PlaneProof.S0112
public import OAI.Computability.BorderVNP.PlaneProof.S0269
public import OAI.Computability.BorderVNP.PlaneProof.S0278
public import OAI.Computability.BorderVNP.PlaneProof.S0088
public import OAI.Computability.BorderVNP.PlaneProof.S0199
public import OAI.Computability.BorderVNP.PlaneProof.S0366
public import OAI.Computability.BorderVNP.PlaneProof.S0277
public import OAI.Computability.BorderVNP.PlaneProof.S0214
public import OAI.Computability.BorderVNP.PlaneProof.S0300
public import OAI.Computability.BorderVNP.PlaneProof.S0271
public import OAI.Computability.BorderVNP.PlaneProof.S0280
public import OAI.Computability.BorderVNP.PlaneProof.S0291
public import OAI.Computability.BorderVNP.PlaneProof.S0190

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedGeometry

/-! # Physical geometry for the trusted private timer and the sewn parse table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP UniversalMachine TeamScales TeamContraction TeamContraction.ProcessorSlots TeamSite Filter
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0357 (start_le)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0238 (log_dominates)

/-- One team exponent suffices for every fixed processor table, including the
table with a trusted timer. All startup words, both literal copies and the actual
interior sorting edges fit, uniformly in the number of exterior teams. -/
theorem eventually_programGeometry (D : ℕ) {α ξ : ℝ} (hα : α < 3) (hξ : 0 < ξ)
    (hsmall : ξ < 3/2) (horder : ξ ≤ α) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ {pc reg args routines m g : ℕ} {Q Γ : Type} [Fintype Q]
      (_P : TeamOpcode.Program pc reg args routines) (_lib : Fin routines → Macro Q Γ m g)
      (physical : Program), ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r →
        (r : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) → ∀ other : ℕ,
        Scale physical pc reg args α ξ r n other (logWidth r n^(D+1)) (Wires.sortExponent (block ξ n)) := by
  obtain ⟨u,hu,sites⟩ := eventually_siteGeometry D hα hξ hsmall horder
  obtain ⟨v,hv,caps⟩ := exists_common_exponent (D+1) hα hξ
  refine ⟨min u v,lt_min hu hv,?_⟩
  intro pc reg args routines m g Q Γ inst P lib physical
  let C := 2*((programPrefix physical).length+args+reg+48)
  filter_upwards [sites P lib,caps C,eventually_ge_atTop 1] with n site cap hn
  intro r hr bound other
  have geo := site r hr (admissible_smaller hn (min_le_left ..) bound) other
  have room := (cap r hr (admissible_smaller hn (min_le_right ..) bound)).1
  have wide : logWidth r n ≤ logWidth r n^(D+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (log_dominates hr hn).1 (show 1 ≤ D+1 by omega)
  apply Scale.of_reserved P lib physical geo
  exact (Nat.mul_le_mul_left 2 (start_le physical args reg r _ n hr hn wide)).trans (by rwa [← Nat.mul_assoc])

end FieldProcessor

namespace TeamSite.TimedProcessor

open VPVNP TeamContraction TeamContraction.ProcessorSlots

/-- The installed native processor and the sewn polynomial row have the same
physical wiring. Each free string includes the true globally addressed parser
header and the site data chosen after the template. -/
theorem wiringWith_eq_sewn {pc reg args routines R r w a k e : ℕ}
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg args routines)
    (S : SiteData R r reg args w a) (pins link : ℕ)
    (fit : fitsWith physical reg args r w a R link (k+1) e) :
    wiringWith physical P S pins link (k+1) e fit =
      Diagonal.CellEntries.SewnTape.wiring physical fit
        (fun u j => entryTail (w+1) (k+1)
          (j.val*entryStride physical (w+1) (k+1) (prefixCapacity r args reg w (k+1)+1+a) R link)
          (2^e) (S.siteBits P (k+1) e u j)) pins := rfl

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalScheduleWorkBudget

/-! # Public, local and geometric work on one admissible range of processor sizes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing PackedHistoryCircuit PackedHistoryCircuit.Normalized Packing TeamScales Filter
open VPVNP.VerifierNetwork Shortening.Adaptive
open scoped Classical

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}

/-- Combined Boolean-frame and public-profile pin budget at the actual rounded height. -/
def historyWorkAt (k b d Q : ℕ) (α τ growth A : ℝ) (n r : ℕ) : Prop :=
  let T := epochs τ n
  let cap := A * (r * (n : ℝ)^(9/10 : ℝ)) * (growth^T * TeamScales.width n α) * (logWidth r n : ℝ)^d
  ∀ (σ : Type) [Fintype σ] (W G : ℕ → Type) [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
    (step : Steps k (b*T) W G) (fs : Leaves k (Frame σ (W 0)) (b*T)) (L M U : ℕ),
    ((L+1 : ℕ) : ℝ) ≤ cap → (M : ℝ) ≤ cap → (U : ℝ) ≤ cap →
    everyLeaf (fun f : Frame σ (W 0) => f.size ≤ L) (b*T) fs →
    (∀ j (hj : j<b*T), (step j hj).size + (2*k+4) ≤ M) →
    (∀ j < b*T, Fintype.card (G j) ≤ U) →
    ((Q*(compile step (b*T) le_rfl fs).size + Fintype.card (Slot k G (b*T)) : ℕ) : ℝ) <
      r * (n : ℝ)^(92/100:ℝ)

/-- Per-cell caps after external sewing, with the pre-sewing record counts. -/
def sewnWorkAt (α τ C A : ℝ) (d n r : ℕ) : Prop :=
  ∀ pub expanded : ℕ,
    (pub : ℝ) ≤ A*C^(epochs τ n)*TeamScales.width n α →
    (expanded : ℝ) ≤ A*C^(epochs τ n)*TeamScales.width n α*(n : ℝ)^(1/10+τ/20)*(logWidth r n : ℝ)^d →
    5*TeamScales.width n α*pub ≤ TeamScales.width n (1/100) ∧ 7*expanded ≤ TeamScales.width n (1/5)

/-- The instruction count of the linked evaluator on the source number of teams. -/
def evaluatorWorkAt (a d copies : ℕ) (α τ A B : ℝ) (n r : ℕ) : Prop :=
  let R := teams α τ copies n
  ∀ N core publicSteps localSteps : ℕ,
    core ≤ 2048*(exterior (τ/5) r n+(R+1)^3+N+r+1) →
    (N:ℝ) ≤ A*RoutingISA.Evaluator.publicWork a α r n R →
    (publicSteps:ℝ) ≤ B*RoutingISA.Evaluator.publicWork a α r n R →
    (localSteps:ℝ) ≤ B*RoutingISA.Evaluator.localWork a d α (τ/5) r n R →
    core+publicSteps+localSteps ≤ ticks (τ/5) r n

/-- All three families of budgets hold for one admissible batch-size exponent,
which precedes the constants multiplying the measured costs. -/
structure WorkBudget {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra)
    (d Q : ℕ) (ω : ℝ) : Prop where
  history : ∀ A : ℝ, 0 ≤ A → AdmissibleRange ω
    (historyWorkAt S.fanIn S.rounds d Q s.α s.τ (epochGrowth S extra) A)
  sewn : ∀ A : ℝ, 0 ≤ A → AdmissibleRange ω (sewnWorkAt s.α s.τ (epochGrowth S extra) A d)
  evaluator : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
    AdmissibleRange ω (evaluatorWorkAt a d (epochCopies S) s.α s.τ A B)

theorem WorkBudget.shrink {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra}
    {d Q : ℕ} {u v : ℝ} (budget : WorkBudget s d Q v) (le : u ≤ v) : WorkBudget s d Q u where
  history A ha := (budget.history A ha).shrink le
  sewn A ha := (budget.sewn A ha).shrink le
  evaluator A B ha hb := (budget.evaluator A B ha hb).shrink le

theorem exists_workBudget {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra)
    (ha : 1 ≤ a) (d Q : ℕ) : ∃ ω : ℝ, 0 < ω ∧ WorkBudget s d Q ω := by
  have α0 : 0 < (s.α : ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ : ℝ) := by exact_mod_cast s.tau_pos
  have αsmall := s.alpha_small
  have τsmall := s.tau_small
  have caps := epochGrowth_bounds S extra
  have hG : 1 ≤ (epochGrowth S extra : ℝ) := by exact_mod_cast caps.1
  have growth := s.rate (epochCopies_pos S) caps.2.1
  have hcopy : (s.τ : ℝ)*Real.logb 2 (epochCopies S) ≤ (s.α : ℝ) := by linarith
  obtain ⟨vh,hh,hist⟩ := eventually_compiled_history_92 S.rounds d Q αsmall τ0 τsmall
    S.positiveFanIn hcopy hG s.growth.le
  obtain ⟨vs,hs,sew⟩ := ExternalSew.eventually_sewn_resources αsmall τ0 τsmall
    (epochCopies_pos S) hcopy hG s.growth.le d
  obtain ⟨ve,he,exec⟩ := RoutingISA.Evaluator.eventually_eval_clock a d ha α0.le
    s.alpha_cube (by positivity : 0 < (s.τ : ℝ)/5) (by linarith : (s.τ : ℝ)/5 < 1/25)
  refine ⟨min vh (min vs ve), lt_min hh (lt_min hs he), ⟨?_,?_,?_⟩⟩
  · intro A hA
    exact (show AdmissibleRange vh _ from hist A hA).shrink (min_le_left ..)
  · intro A hA
    exact (show AdmissibleRange vs _ from sew A hA).shrink ((min_le_right ..).trans (min_le_left ..))
  · intro A B hA hB
    apply AdmissibleRange.shrink (v := ve) _ ((min_le_right ..).trans (min_le_right ..))
    filter_upwards [exec A B hA hB, eventually_many_teams α0 (s.τ:ℝ) (epochCopies_pos S) 1,
      eventually_ge_atTop 1] with n hn hR one
    intro r hr up N c pub loc hc hN hp hl
    exact hn r _ N c pub loc hr hR up (teams_le (epochCopies_pos S) one τ0.le hcopy) hc hN hp hl

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellTeamReportCharge

/-! # The sizes of the true supplemental cell reports in Section 11

There is one equality record per listed position in a delivered bottom-bundle
description and one padding row. Repetition enters the use-bit bank through
actual original power occurrences. Each count bit already has its own public
address word in the geometry packet.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Cube.TeamRowClock RoutingISA CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open Packing.BottomReports
open scoped Classical

/-- The exact ordered list of supplemental records produced by the original-bundle
loop. Each successive bundle reads the updated private-use cursor. -/
def bindingRows : List ReportBundle → LocalReportCursor → List Record
  | [],_ => []
  | b::bs,q => b.rows q ++ bindingRows bs (q.advance b)

/-- The native row writer emits nine public words per actual listed position and
six for the one bundle padding row, with no repetition of that row stream. -/
theorem binding_words (bs : List ReportBundle) (q : LocalReportCursor) :
    ((bindingRows bs q).flatMap record).length = (bs.map fun b => 9*b.positions.length+6).sum := by
  induction bs generalizing q with
  | nil => rfl
  | cons b bs ih =>
    rw [bindingRows,List.flatMap_append,List.length_append,ih,List.map_cons,List.sum_cons]
    congr 1
    rw [ReportBundle.rows,List.flatMap_append,List.length_append,Writer.Frame.rows_words_length]
    rfl

/-- Reading a genuine sidecar controls its marked position count even if a bundle
has zero expanded copies. -/
theorem ReportBundle.Input.marked_le {w desc p : ℕ} {l : ReportLayout} {b : ReportBundle}
    {q : LocalReportCursor} {m : ℕ → ℕ} (data : b.Input (w:=w) l q p desc m) :
    b.positions.length ≤ desc := by
  have room := data.descriptionRoom
  rw [TallySidecar.bits_length] at room
  by_cases h : l.fieldWidth = 0
  · have f := data.values b.positions.length (by simp [TallySidecar.fields])
    rw [h] at f
    omega
  · have hc := Nat.le_mul_of_pos_left (1+3*b.positions.length) (show 0 < l.fieldWidth by omega)
    omega

/-- The supplemental word count can be charged to the original delivered string
once per bottom bundle. The bound also covers an empty marked-position list. -/
theorem binding_words_le {w desc : ℕ} (l : ReportLayout) (bs : List ReportBundle)
    (q : LocalReportCursor) (p : ℕ) (m : ℕ → ℕ) (input : bundleInputs w l desc bs q p m) :
    ((bindingRows bs q).flatMap record).length ≤ 9*(desc+1)*bs.length := by
  rw [binding_words]
  induction bs generalizing q p m with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨h,rest⟩ := input
    have bound := h.marked_le
    have tail := ih _ _ _ rest
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.mul_succ (9*(desc+1))]
    exact Nat.add_le_add (by omega : 9*b.positions.length+6 ≤ 9*(desc+1)) tail |>.trans_eq (Nat.add_comm ..)

/-- The genuine one-copy count vectors' digit addresses are already public
words in the cell packet, independently of its other records and hidden boxes. -/
theorem count_digits_le_public {Site : Type} (p : Placed Site) :
    (p.reports.map List.length).sum ≤ (p.parts.flatMap Part.publicBuffer).length := by
  have bound (rs : List (List ℕ)) : (rs.map List.length).sum ≤ (fieldList vector rs).length := by
    induction rs with
    | nil => simp [fieldList]
    | cons r rs ih =>
      simp only [fieldList,List.flatMap_cons,List.length_cons,List.length_append,vector,List.map_cons,List.sum_cons] at ih ⊢
      omega
  have h := bound p.reports
  simp only [Placed.parts,plan,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,Part.publicBuffer,
    List.length_append,List.length_cons,List.length_nil,List.append_nil]
  omega

/-- True report-use bits of a group of bundles, indexed by their physical bundle
ordinal and the position/copy ordinal consumed by its native writer. -/
abbrev UsePositions (bs : List ReportBundle) := (j : Fin bs.length) × Fin bs[j.val].useCount

/-- Counting these actual occurrence indices gives exactly the allocated use-bit width. -/
theorem use_card (bs : List ReportBundle) :
    Fintype.card (UsePositions bs) = (bs.map ReportBundle.useCount).sum := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,←List.sum_ofFn]
  rw [List.ofFn_getElem_eq_map bs ReportBundle.useCount]

/-- A distinct original power slot pays each checked per-copy use bit. This
bound includes all batches, parameters and binary places in their original order. -/
theorem owned_use_le {C T H B : ℕ} (owner : Fin C → ℕ) (team : ℕ) (bs : Fin C → List ReportBundle)
    (original : ((c : {c : Fin C // owner c=team}) × UsePositions (bs c.val)) ↪
      Diagonal.CellEntries.PowerSlot (Fin T) (Fin H) B) :
    assignedSum owner team (fun c => ((bs c).map ReportBundle.useCount).sum) ≤ T*(H*B) := by
  have card := Fintype.card_le_of_injective original original.injective
  rw [Fintype.card_sigma] at card
  simp only [use_card,Diagonal.CellEntries.PowerSlot,Fintype.card_prod,Fintype.card_fin] at card
  change ∑ c : Fin C, (if owner c=team then ((bs c).map ReportBundle.useCount).sum else 0) ≤ _
  rw [←Finset.sum_filter,Finset.sum_subtype (p:=fun c => owner c=team) _ (fun _ => by simp) _]
  exact card

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportCellPrefix

/-! # Preparing all actual descriptors before sampling the owned cell's reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyOperandArray

/-- The physical local state after emitting the fixed gadget count descriptors. -/
def ReportCell.localStart {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) : LocalReportCursor :=
  ⟨q.afterCounts l,c.external+c.supplied+l.gadgets*l.countWidth,
    c.privateWires+c.supplied+l.gadgets*l.countWidth,l.supplement+c.number*l.supplementStride,0⟩

/-- Exact terminal local cursors once all bundles of the cell have been visited. -/
def ReportCell.localEnd {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) : LocalReportCursor :=
  c.bundles.foldl LocalReportCursor.advance (c.localStart q)

/-- Numeric effect of the two array writes for counts and every subsequent bundle write. -/
def ReportCell.prefixImage {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (m : ℕ → ℕ) :=
  bundleImages l c.bundles (c.localStart q) ((c.countFrame q).image .count m)

/-- Every live physical input of one owned cell, including the zero-bundle case. -/
structure ReportCell.PrefixInput {l : ReportLayout} (c : ReportCell l) (q : ReportCursor)
    (w p description : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Public header emitted for this genuine owned cell. -/
  row : CellPacket.WordsAt m p c.headerWords
  /-- Header array and canonical count-and-use start addresses fit the machine word. -/
  headerFit : c.headerFits p w
  /-- The two actual public allocation controls used for its supplemental row stream. -/
  supplement : m (l.control+12)=l.supplement ∧ m (l.control+13)=l.supplementStride
  /-- The count pointer arrays and their updates fit. -/
  countFit : (c.countFrame q).Fits .count w
  /-- Genuine grouped physical inputs for the later bottom-bundle scan. -/
  bundles : bundleInputs w l description c.bundles (c.localStart q) (l.bundleTable+6*c.first)
    ((c.countFrame q).image .count m)

/-- Cursor state immediately before publishing the two counters and guessing the compact tail. -/
def ReportCell.prepared {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (p : ℕ) (r : Reg → ℕ) :=
  let endPtr := l.bundleTable+6*(c.first+c.bundles.length)
  (c.localEnd q).ready l endPtr endPtr r ∧ r 0=p+6 ∧ r 7=c.number ∧
    r 4=c.external+c.supplied ∧ r 8=l.supplement+c.number*l.supplementStride

/-- Tick cost of the count and variable-size use descriptor preparations in this cell. -/
def ReportCell.prefixCost {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :=
  enterCell.slots+(c.countFrame q).cost .count+bundleTicks l c.bundles (c.localStart q)

/-- Native execution of the complete owned-cell prefix, with the actual memory image and
end cursors used by the width publisher and outer branch guesses. -/
theorem ReportCell.prefix_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (c : ReportCell l) (q : ReportCursor)
    (p description : ℕ) (hs : l.stable (readings s)) (hq : q.loaded (readings s))
    (cursor : (s 0).val=p) (input : c.PrefixInput q w p description (readings m)) :
    ∃ es t mt, Runs pub mac cellPrefix s m es t mt ∧ traceCost es ≤ c.prefixCost q ∧
      c.prepared q p (readings t) ∧ readings mt=c.prefixImage q (readings m) := by
  obtain ⟨a,t₁,r₁,c₁,enter⟩ := enterCell_runs pub mac s m l c p cursor hs input.headerFit
    input.supplement.1 input.supplement.2 input.row
  obtain ⟨step,number,start,_,first,last,ext,use,sbase,supp,rows,copies⟩ := enter
  have k₁ (j : Reg) (h : enterCell.keeps j=true) : readings t₁ j=readings s j := congrArg Fin.val (r₁.keepsReg h)
  have st₁ := l.stable_after r₁ hs (by decide)
  obtain ⟨_,_,par,g,H,zero,_,_⟩ := st₁
  obtain ⟨pack,desc,refs,prior⟩ := hq
  let f := c.countFrame q
  have lf : f.Loaded (readings t₁) := ⟨par,g,H,zero,(k₁ 20 (by decide)).trans pack,copies,ext,
    (k₁ 30 (by decide)).trans desc,(k₁ 31 (by decide)).trans refs,(k₁ 32 (by decide)).trans prior⟩
  obtain ⟨b,t₂,m₂,r₂,c₂,mimg,ext₂,desc₂,ref₂,prior₂⟩ := writer_runs f .count pub mac t₁ m lf input.countFit trivial
  have k₂ (j : Reg) (h : (writer .count).keeps j=true) : readings t₂ j=readings t₁ j :=
    congrArg Fin.val (r₂.keepsReg h)
  have stop : l.bundleTable+6*(c.first+c.bundles.length)=(l.bundleTable+6*c.first)+6*c.bundles.length := by omega
  have ready : (c.localStart q).ready l (l.bundleTable+6*c.first)
      ((l.bundleTable+6*c.first)+6*c.bundles.length) (readings t₂) :=
    ⟨l.stable_after (r₁.seq r₂) hs (by decide),
    ⟨(k₂ 20 (by decide)).trans ((k₁ 20 (by decide)).trans pack),desc₂,ref₂,prior₂⟩,
    (k₂ 5 (by decide)).trans first,(k₂ 6 (by decide)).trans (last.trans stop),ext₂,
    (k₂ 24 (by decide)).trans use,(k₂ 28 (by decide)).trans supp,(k₂ 29 (by decide)).trans rows⟩
  obtain ⟨e,t,mt,r₃,c₃,ending,img⟩ := bundleLoop_runs pub mac l description c.bundles (c.localStart q)
    (l.bundleTable+6*c.first) t₂ m₂ ready (mimg ▸ input.bundles)
  have rest := r₂.seq r₃
  refine ⟨_,t,mt,r₁.seq rest,?_,?_,?_⟩
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+traceCost e) ≤ _
    rw [prefixCost,Nat.add_assoc]
    exact Nat.add_le_add c₁ (Nat.add_le_add c₂ c₃)
  · rw [← stop] at ending
    have k₃ (j : Reg) (h : (Code.seq (writer .count) (.whileLt 5 6 bundleReports)).keeps j=true) :
        readings t j=readings t₁ j := congrArg Fin.val (rest.keepsReg h)
    exact ⟨ending,(k₃ 0 (by decide)).trans step,(k₃ 7 (by decide)).trans number,
      (k₃ 4 (by decide)).trans start,(k₃ 8 (by decide)).trans sbase⟩
  · rw [img,mimg,ReportCell.prefixImage]

/-- The publisher derives the precise guess count by subtracting the physical first-bit
address from the advancing actual output cursor. -/
theorem ReportCell.external_end {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    (c.localEnd q).external=c.external+c.supplied+c.tailWidth := by
  rw [localEnd,local_fold_external]
  simp [localStart,tailWidth,Nat.add_assoc]

theorem ReportCell.global_end {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    (c.localEnd q).toReportCursor=c.after q := local_fold_global c.bundles (c.localStart q)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNumberedTape

/-! # Complete numbered parse-row expansion on the actual physical tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.SewnTape


open Crossing Shortening Adaptive Packing Packing.DeckGrid Packing.PhysicalEpochs Cover TeamContraction
open ExternalSew ExternalSew.GridHosts VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical

set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} (U : Factory.Dense.Programs S)
    {R r pins link k axes gridDepth a regs w ec width s copies T start : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)

/-- Row-major enumeration of the original batches after these packing stages. -/
noncomputable local instance numberedBatchFinite {j : ℕ} :
    Fintype (Port (Factory.ofDenseSchedule U).fan (Fin copies × Unit) j) :=
  Replay.batchFinite (Factory.ofDenseSchedule U).fan (Fin copies × Unit) j

variable (deep : (Factory.ofDenseSchedule U).floor+1+(Factory.ofDenseSchedule U).drop*T ≤ start) (count : (Factory.ofDenseSchedule U).fan^T*copies = R+1)
    (bottom : (Factory.ofDenseSchedule U).State (fun _ : Fin (tileCount axes gridDepth) => copies*(inputBlockWidth r (k+1) axes gridDepth)) start 0)
    (installed : bottom.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => (inputBlockWidth r (k+1) axes gridDepth)) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < (inputBlockWidth r (k+1) axes gridDepth))


/-- Original exponent-word teams in the row-major order of the physical machine. -/
def teamNumber (fan T copies R : ℕ) (count : fan^T*copies = R+1) :
    Port fan (Fin copies × Unit) T ≃ Fin (R+1) :=
  (portEquiv fan (Fin copies × Unit) T).trans
    (((Equiv.refl (Fin (fan^T))).prodCongr (Equiv.prodUnique (Fin copies) Unit)).trans
      (teamBlocks (fan^T) copies count).symm)

variable {cn cd cb ch cK cs : ℕ} {Pin : Type} [Fintype Gadget]
    (packet : ∀ q, PacketPlacement (Port (Factory.ofDenseSchedule U).fan (Fin copies × Unit) T)
      cn cd cb ch cK (network U p fit position free deep count bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (encode : Pin → Fin pins → Bool)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

/-- Each physical path has one public geometry history, one original private
route assignment per batch copy, then one passing packed cube assignment.
The scalar and length declaration choices are attached to that same path. -/
noncomputable abbrev assignedPath (i : Pin) :=
  Assigned.Path (network U p fit position free deep count bottom installed) packet
    (tags U p fit W position free deep count bottom installed y hy pos hg)
    (fun i _ => bank i) cubePos i

/-- All scalar positions, including selected zero positions, and all real
parameter occurrences on this assignment, in the reader's native order. -/
noncomputable def assigned (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (i : Pin) (v : assignedPath U p fit W position free deep count bottom installed y hy pos hg packet cubePos bank i) :=
  Assigned.numbered (network U p fit position free deep count bottom installed) packet
    (tags U p fit W position free deep count bottom installed y hy pos hg)
    (fun i _ => bank i) cubePos ord (teamNumber _ T copies R count) i v

/-- Equation (11.2) on the original wired parse table. The same named
fine verifier is used on every substituted pin, on all subsequent choices
of literal tails and at every finite scalar specialization. -/
theorem numbered_expansion (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (cube : ValidTables (values ∘ cubePos)) (i : Pin)
    (delivered : ∀ z, let a := freeLane hg (gridRoom (wiring p fit free pins) Fintype.card_pos) z
      bank i a.1 a.2 = freeBits (wiring p fit free pins) (encode i) z) :
    numberedSubstituted E k s ord (wiring p fit free pins).slot (encode i) =
      ∑ v : assignedPath U p fit W position free deep count bottom installed y hy pos hg packet cubePos bank i,
        monomial (assigned U p fit W position free deep count bottom installed y hy pos hg packet cubePos bank ord i v).exponents
          ((assigned U p fit W position free deep count bottom installed y hy pos hg packet cubePos bank ord i v).coefficient values) :=
by
  have row := Assigned.numbered_row (network U p fit position free deep count bottom installed) packet
    (tags U p fit W position free deep count bottom installed y hy pos hg) (fun i _ => bank i) cubePos
    ord (teamNumber _ T copies R count) (wiring p fit free pins).slot encode values cube i
  have sewn := substituted_eq U p fit W position free deep count bottom installed y hy pos hg
    values lookup (encode i) (bank i) delivered
  refine Eq.trans ?_ (Eq.trans (row (sewn.trans ?_)) ?_)
  · unfold numberedSubstituted
    exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl
  · apply Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _))
    intro q _
    exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl
  · exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl

end Diagonal.CellEntries.SewnTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewEnrichedSum

/-! # Exterior sewing on the histories returned by the enriched site machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)
    {Team Param Gadget Hidden : Type} [Fintype Team] [Fintype Param] [Fintype Hidden] {exp : ℕ}
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

/-- Enumerate the nested original team owners of the tagged terminal. -/
noncomputable local instance {j : ℕ} : Fintype (Port (fan S) Team j) := Replay.batchFinite (fan S) Team j

/-- The actual tagged terminal after pairing the partner-field intervals at
their retained hosts and grouping the free literal and pin fields. -/
noncomputable def enrichedSewnTerm (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden) :=
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
  let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos ((fan S)^T) copies count
  h.grouped hg (GridHosts.gridRoom G Fintype.card_pos)
    (FineView.tracked L lane (EnrichedOuterReplay.terminal M y hy pos bottom base q z).flat)

omit [Fintype Hidden] in
/-- The partner-wire intervals and grouped free words feed the original
local table at the same retained vertex. Its scalar occurrences therefore
use the payload already charged to that vertex before sewing. -/
theorem enrichedSewn_payloadBound (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden)
    (payload : ((packHistory bottom M.epoch T).term q).val.pack.layout.Site → ℕ)
    (bound : PayloadBound (EnrichedOuterReplay.terminal M y hy pos bottom base q z).flat.tags payload) :
    PayloadBound (enrichedSewnTerm G axes gridDepth order position count M bottom installed
      y hy pos base hg q z).tags payload := by
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
  let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos ((fan S)^T) copies count
  have preserve (tag : Tracked (Port (fan S) Team T) Param Gadget exp L)
      (ht : PayloadBound tag.tags payload) :
      PayloadBound (h.grouped hg (GridHosts.gridRoom G Fintype.card_pos) (FineView.tracked L lane tag)).tags payload :=
    fun v _ _ g => ht v _ _ g
  exact preserve _ bound

/-- Literal, pin and shared wire bits at the actual original grid lanes. -/
noncomputable def enrichedGridInputs (pin : Fin pins → Bool) (ext : Exterior R r link → Bool) :=
  FineView.extend (GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos
    ((fan S)^T) copies count) (fun p _ => Prewire.publicBits G p.1 pin ext p.2)

/-- An original processor sees its own ordered public bits at its copy's
actual lane in the bottom grouped word. -/
theorem enrichedGridInputs_read (pin : Fin pins → Bool) (ext : Exterior R r link → Bool)
    (i : Fin ((fan S)^T)) (c : Fin copies) (v : Fin r × Fin (Prewire.publicWidth G)) :
    let N := GridHosts.tileCount axes gridDepth
    let g := GridHosts.inputBlockWidth r n axes gridDepth
    let lane := Network.repeatLane (fun _ : Fin N => g) (GridHosts.wiredLane G N Fintype.card_pos) copies (c,v)
    enrichedGridInputs G axes gridDepth count pin ext (i,lane.1) lane.2 =
      Prewire.publicBits G ((GridHosts.teamBlocks ((fan S)^T) copies count).symm (i,c)) pin ext v :=
  GridHosts.grouped_publicBits G Fintype.card_pos ((fan S)^T) copies count pin ext i c v

set_option maxHeartbeats 2000000 in
/-- Summing the post-sew terms of the complete enriched program computes
the common exterior-wire sum, retaining its actual public branch enumeration
and independent private choices on all original copies. -/
theorem sum_enriched_sewn (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth) (pin : Fin pins → Bool)
    (bank : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
      GridHosts.inputBlockWidth r n axes gridDepth))
    (delivered : ∀ p, let a := freeLane hg (GridHosts.gridRoom G Fintype.card_pos) p
      bank a.1 a.2 = freeBits G pin p) :
    (∑ ext : Exterior R r link → Bool, ∏ i : Fin ((fan S)^T), ∑ z : Hidden,
      ((base z).valued values).tensor (fun p => enrichedGridInputs G axes gridDepth count pin ext (i,p))) =
      ∑ q : (packHistory bottom M.epoch T).Index, ∑ z : Fin ((fan S)^T) → Hidden,
        ((enrichedSewnTerm G axes gridDepth order position count M bottom installed y hy pos base hg q z).valued values).tensor bank := by
  let H := packHistory bottom M.epoch T
  let input := enrichedGridInputs G axes gridDepth count pin
  let tag := EnrichedOuterReplay.terminal M y hy pos bottom base
  let term (q : H.Index) (z : Fin ((fan S)^T) → Hidden) (ext : Exterior R r link → Bool) :=
    ((tag q z).flat.valued values).tensor (input ext)
  calc
    _ = ∑ ext, ∑ q : H.Index, ∑ z, term q z ext :=
      Finset.sum_congr rfl fun ext _ => EnrichedOuterReplay.terminal_sum M y hy pos bottom base values lookup (input ext)
    _ = ∑ q : H.Index, ∑ z, ∑ ext, term q z ext := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro z _
      let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
      let L := (flattenPack T (H.term q).val.pack).layout
      exact (physical_grouped G h hg (GridHosts.gridRoom G Fintype.card_pos)
        (FineView.tracked L _ (tag q z).flat) values pin bank delivered).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalEnrichedTerminalPayload

/-! # Scalar counts on the record payload of the full enriched physical history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedOuterReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open scoped Classical BigOperators BorderVNP.Epoch.Cube
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0298 (move)
attribute [local instance] portFintype

universe u

variable {D m exp start T : ℕ} [NeZero D] {K E Team Param Gadget Hidden P : Type}
  [Field K] [Field E] [Fintype Team] [Fintype Param] [Fintype P] {bits : P → ℕ}
  {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e}
  {shape : ℕ → Shape} {W : ℕ → Type} [∀ j, Fintype (W j)] {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)]
  {w : ℕ → ℕ → ℕ} {good : ∀ j, EnrichedOuter.State S start P bits shape W j → Prop}
  {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{0,u} deep good V w)

/-- Enumerate nested team labels in the actual outer recursion. -/
noncomputable local instance {n : ℕ} : Fintype (Port (fan S) Team n) := Replay.batchFinite (fan S) Team n

omit [∀ j, Fintype (W j)] in
private theorem transported_bound {n : ℕ} {c : Fin (fan S) → Admissible good n}
    {r : ∀ i, RecordData (c i).val.pack.layout} {p q : ProfileSum (Admissible good (n+1))}
    (eq : p = q) (tag : ∀ j : p.Index, Tracked (Port (fan S) Team (n+1)) Param Gadget exp (p.term j).val.pack.layout)
    (recs : ReturnedFields c r p) (h : ∀ j, PayloadBound (tag j).tags (recs.field j).payload) :
    ∀ j : q.Index, PayloadBound
      ((move (V := fun a => Tracked (Port (fan S) Team (n+1)) Param Gadget exp a.val.pack.layout) eq tag j).tags)
      (((congrArg (ReturnedFields c r) eq.symm).mpr recs).field j).payload := by
  subst q
  exact h

variable (y : e.Entry → E)
  (hy : ∀ p : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry p = 0 →
    MvPolynomial.eval₂Hom (Int.castRingHom E) y p = 0)
  (pos : e.Entry → Gadget)

/-- One active enriched outer node preserves the scalar count against the actual
payload recorded by this same node's returned-field operation. -/
theorem node_payloadBound (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (tag : ∀ i, Tracked (Port (fan S) Team n) Param Gadget exp (c i).val.pack.layout)
    (r : ∀ i, RecordData (c i).val.pack.layout) (old : ∀ i, PayloadBound (tag i).tags (r i).payload)
    (q : (M.epoch n c).Index) :
    PayloadBound (advance M y hy pos n c tag q).tags ((M.nodeRecords n c r).field q).payload := by
  let : Fintype (Port (fan S) P n) := portFintype
  let epoch := M n hn
  have h (i : (epoch.choice c).Index) :
      PayloadBound (emit epoch y hy pos c tag i).tags ((epoch.returnedFields c r).field i).payload :=
    EnrichedSiteReplay.term_payloadBound epoch.saveNames y hy pos (epoch.run c) tag r old i
  have eq : M.epoch n c = epoch.choice c := dite_eq_left hn
  unfold advance EnrichedOuter.Machine.nodeRecords
  rw [dite_eq_left hn,dite_eq_left hn]
  exact transported_bound eq.symm (emit epoch y hy pos c tag) (epoch.returnedFields c r) h q

variable [Fintype Hidden] (bottom : Admissible good 0)
  (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)
  (fields : RecordData bottom.val.pack.layout)

omit [Fintype Hidden] in
/-- All recursively computed specialized scalar occurrences are covered by the
corresponding original or paid box at the same terminal histogram, even when
several different private bottom assignments share a public transcript. -/
theorem history_payloadBound (leaf : ∀ z, PayloadBound (base z).tags fields.payload)
    (n : ℕ) (hn : n ≤ T) (z : Fin ((fan S)^n) → Hidden) (q : (packHistory bottom M.epoch n).Index) :
    PayloadBound (Outer.term (fun _ (a : Admissible good _) => a.val.pack.layout) bottom M.epoch base
      (advance M y hy pos) n z q).tags (M.historyFields bottom fields n q).payload := by
  induction n with
  | zero => exact leaf (z 0)
  | succ n ih =>
    let c (i : Fin (fan S)) := (packHistory bottom M.epoch n).term (q.1 i)
    let tags (i : Fin (fan S)) := Outer.term (fun _ (a : Admissible good _) => a.val.pack.layout) bottom M.epoch
      base (advance M y hy pos) n (fun j => z (copyIndex (fan S) n (i,j))) (q.1 i)
    let r (i : Fin (fan S)) := M.historyFields bottom fields n (q.1 i)
    exact node_payloadBound M y hy pos n (Nat.lt_of_succ_le hn) c tags r
      (fun i => ih (by omega) (fun j => z (copyIndex (fan S) n (i,j))) (q.1 i)) q.2

omit [Fintype Hidden] in
/-- The flattened row-major terminal tag table uses the same site charge as the
true complete public history's accumulated `RecordData.payload`. -/
theorem terminal_payloadBound (leaf : ∀ z, PayloadBound (base z).tags fields.payload)
    (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden) :
    PayloadBound (terminal M y hy pos bottom base q z).flat.tags (M.historyFields bottom fields T q).payload := by
  have h := history_payloadBound M y hy pos bottom base fields leaf T le_rfl z q
  exact fun v wires _ g => h v wires _ g

end Diagonal.CellEntries.EnrichedOuterReplay

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalBottomScalarCounts

/-! # No replacement scalar occurrences in the actual private bottom checker -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Tracked

open Crossing Packing
open scoped Classical

variable {D exp : ℕ} {P Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    {bits : P → ℕ} {N M : Network D P bits}

/-- Empty scalar multiplicities are preserved when the tagged tables are
installed through equality of their physical layouts. -/
theorem cast_no_gadgets (t : Tracked Team Param Gadget exp N) (eqn : N = M)
    (empty : ∀ v a x, (counters (t.tags v a x)).2 = 0) :
    ∀ v a x, (counters ((t.castLayout eqn).tags v a x)).2 = 0 := by
  cases eqn
  exact empty

variable {H A : Type} {N : Network D P (fun _ => 1)} (width : A → ℕ)
    (lane : P ↪ Σ a, Fin (width a)) (owner : A → N.Site)
    (aligned : ∀ p, owner (lane p).1 = N.attach p)
    (base : H → Tracked Team Param Gadget exp N)

/-- Concatenating copies and grouping the external tile words introduces
only existing factors and keeps every scalar multiplicity at zero. -/
theorem grouped_no_gadgets {copies : ℕ} (z : Fin copies → H)
    (empty : ∀ j v a x, (counters ((base j).tags v a x)).2 = 0)
    (v a x) : (counters ((groupedCopies width lane owner aligned base z).tags v a x)).2 = 0 :=
  repeat_no_gadgets (fun i => (base (z i)).tags) (fun i => empty (z i)) v a _

end Diagonal.CellEntries.Tracked

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal.CellEntries Cover TeamContraction ParseBatch.Prewire
open Diagonal.ExternalSew.GridHosts
open scoped Classical

variable {D q depth R r t pins link inner n g copies : ℕ} {Edge Gadget : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {state : Fin g}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The named grouped, routed seed checker contains precisely zero gadget
ID occurrences on every private assignment and every incident wire word. -/
theorem bundle_no_gadgets (z : Fin copies → W.Hidden position) (v a x) :
    (counters ((W.bundle (Gadget := Gadget) position copies z).tags v a x)).2 = 0 := by
  apply Tracked.grouped_no_gadgets
  intro j
  exact Tracked.cast_no_gadgets ⟨W.seedTags (Gadget := Gadget) position j,W.seedWords position j⟩
    (W.seedGrid_eq position) (W.seed_no_gadgets position j)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSelectedScheduleRanges

/-! # Public ranges for the actual selected combining stages

The starting rectangle belongs to the repeated bottom grid, whose repetition
increases widths. Every subdivision and all copies at each combining node
then determine the successor rectangle. The fixed source path gives the
literal number of seeds at every stage, including both the absolute tile
address and the relative bin. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Cover.AddressCircuit Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Largest number of relative bins in the fixed source path. -/
noncomputable def bins := Finset.univ.sup fun i => Fintype.card (S.source.pattern i).bins.Bin

/-- Subdivision capacity for a route at the site's prescribed move budget. -/
noncomputable def interiors := ⌈S.budget/S.radius⌉₊

/-- The depth on the scheduled path just before stage number j. -/
noncomputable def stageLevel (start t j : ℕ) :=
  let word := fun i => (S.source.pattern i).word
  Adaptive.Levels.level word (terminalDepth word S.last start t) S.last j

/-- Number of rows in the full seed-by-bin directory at a combining stage. -/
noncomputable def seedCount (start t j : ℕ) : ℕ :=
  if h : j<S.rounds then Fintype.card (Cube D → Deck (stageLevel S start t (j+1)+1)) *
    Fintype.card (S.source.pattern ⟨j,h⟩).bins.Bin else 0

/-- Initial reserved sites and cables of the repeated public grid. -/
noncomputable def bottom (start : ℕ) := gridShape (CoverScale.sites (Cube D) start)
  (Fintype.card (DeckGrid.Direction (Fintype.card (Cube D))))

/-- The exact geometry rectangle of one child at a public combining node. -/
noncomputable def before (start t j : ℕ) :=
  let seeds := seedCount S start
  let incoming := epochRows e S.fanIn S.rounds (interiors S) seeds (bottom (D := D) start) t
  combineRows e S.fanIn (seeds t) (incoming.subdivide (interiors S)) j

/-- The next public rectangle follows the literal template allocation. -/
theorem before_next (start t j : ℕ) : before S start t (j+1) =
    ((before S start t j).parallel S.fanIn).sew e (seedCount S start t j) := rfl

/-- The actual relative bin cardinal at every tile fits the fixed source maximum. -/
theorem seeds_le (start : ℕ) (levels : ∀ (t : ℕ) (j : Fin S.rounds), stageLevel S start t (j.val+1)+1 ≤ start+1)
    (t j : ℕ) : seedCount S start t j ≤ CoverScale.sites (Cube D) start * bins S := by
  by_cases h : j<S.rounds
  · simp only [seedCount,dite_eq_left h]
    exact Nat.mul_le_mul (tiles_mono (Cube D) (levels t ⟨j,h⟩)) (Finset.le_sup (f := fun i => Fintype.card (S.source.pattern i).bins.Bin) (Finset.mem_univ (⟨j,h⟩ : Fin S.rounds)))
  · simp [seedCount,h]

/-- All padded identifiers and words needed by a selected kernel at its
actual scheduled rectangle, with one processor word for both pointers and scores. -/
structure Ranges (r n start t : ℕ) (j : Fin S.rounds) (den cut : ℕ) : Prop where
  /-- Admissible auxiliary depth and selector cutoff. -/
  depth : ∃ d : ℕ, 1≤d ∧ stageLevel S start t (j.val+1)+1 = d+2*(S.source.pattern j).word ∧
    (S.source.pattern j).floor ≤ stageLevel S start t (j.val+1) ∧ cut ≤ stageLevel S start t j.val+1
  /-- The incoming level is exactly two prepared word lengths above the output level. -/
  step : stageLevel S start t j.val = stageLevel S start t (j.val+1)+2*(S.source.pattern j).word
  /-- Score denominators, counts, site rows, seed rows and the two successor name spaces fit. -/
  words :
    let vol := CoverScale.sites (Cube D) (stageLevel S start t (j.val+1))
    let sub := (before S start t j).parallel S.fanIn
    let next := before S start t (j.val+1)
    let W := (2*n*r)^2
    let w := 60*logWidth r n
    let T := 2^w
    den<T ∧ S.fanIn*W<T ∧ packRunWidth vol den S.fanIn W ≤ w ∧
      sub.sites ≤ T ∧ sub.edges ≤ T ∧ seedCount S start t j ≤ T ∧ next.sites ≤ T ∧ next.edges ≤ T ∧
      Nat.clog 2 (DirectoryCircuit.widthMultiplier e*(S.fanIn*W)+1) ≤ w ∧
      w ≤ Nat.clog 2 (T+1) ∧ Nat.clog 2 (T+vol+2)+1 ≤ 63*logWidth r n
  /-- The tile rectangle at this stage is a quotient of the original one. -/
  tiles : CoverScale.sites (Cube D) (stageLevel S start t (j.val+1)) ≤ CoverScale.sites (Cube D) start

/-- The complete selector range holds at every internal node of every epoch
for all sufficiently large lengths, uniformly over the processor count. -/
theorem eventually_ranges {a x : ℕ} (s : EpochScales S a x) (den cut : Fin S.rounds → ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      (∀ t j, seedCount S start t j ≤ CoverScale.sites (Cube D) start * bins S) ∧
      ∀ t < epochs s.τ n, ∀ j : Fin S.rounds, Ranges S r n start t j (den j) (cut j) := by
  let word := fun i => (S.source.pattern i).word
  let lim := Finset.univ.sup fun i => cut i + (S.source.pattern i).floor + 2*word i + 2
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  have ht : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have cover := s.rate (epochCoverLoss_pos S) (epochGrowth_bounds S x).2.2.1
  have cover' : (s.τ:ℝ)*Real.logb 2 ((CoverScale.factor (Cube D):ℝ)^S.drop) ≤ (s.α:ℝ)/10 := by
    simpa only [epochCoverLoss,Nat.cast_pow] using cover
  have small : (s.α:ℝ)/10 < 9/10 := by linarith [s.alpha_small]
  have stages := eventually_schedule_levels word S.last (Cube D) lim ht.le cover' small
  have rowRate := s.rate (epochFactor_pos e S.positiveFanIn S.rounds (interiors S) (bins S))
    (epochGrowth_bounds S x).2.2.2.2.1
  let A : ℝ := dirs+3
  have rowNames := eventually_row_names e S.positiveFanIn S.rounds (interiors S) (bins S)
    s.alpha_small ht.le rowRate A
  have large := ((tendsto_rpow_atTop (show 0 < (9/10 : ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (CoverScale.sites (Cube D) 1 : ℝ)
  filter_upwards [stages,rowNames,large,eventually_ge_atTop 1,
    eventually_ge_atTop (Finset.univ.sup den),eventually_ge_atTop (bins S),
    eventually_ge_atTop (DirectoryCircuit.widthMultiplier e),eventually_ge_atTop S.fanIn,
    eventually_ge_atTop (sewFactor e (bins S))] with n stage rows base hn hden hbins hmul hk hsew
  intro r hr start
  let V := CoverScale.sites (Cube D) start
  obtain ⟨shallow,depth⟩ := stage r hr
  have tile (t : ℕ) (j : Fin S.rounds) : CoverScale.sites (Cube D) (stageLevel S start t (j.val+1)) ≤ V :=
    tiles_mono (Cube D) (shallow t j)
  have hs := seeds_le S start shallow
  refine ⟨hs,fun t ht' j => ?_⟩
  let lev := stageLevel S start t (j.val+1)
  let sub := (before S start t j).parallel S.fanIn
  let U := 2*n*r
  let L := logWidth r n
  have hu : 2 ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul hn hr]
  have hnu : n ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul_left n hr]
  have hl : 1 ≤ L := by
    rw [show L = Nat.clog 2 U from public_logWidth n r]
    exact (by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 hu)
  have hnR : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  change (CoverScale.sites (Cube D) 1 : ℝ) ≤ (n:ℝ)^(9/10:ℝ) at base
  have scale := (CoverScale.initial_sites (Cube D) (r := r) (n := n)
    (base.trans (le_mul_of_one_le_left (by positivity) hnR))).2
  have initCap : ((bottom (D := D) start).volume V:ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) := by
    have ini : ((bottom (D := D) start).volume V:ℝ) ≤ (dirs+3:ℝ)*V := by
      exact_mod_cast grid_volume (Fintype.card_pos : 1 ≤ V) dirs
    exact ini.trans (mul_le_mul_of_nonneg_left scale (by positivity))
  have rc : sub.volume V ≤ r*n := rows r V (seedCount S start) (bottom (D := D) start) hs initCap t ht' j.val j.isLt
  have rU : r*n ≤ U := by dsimp [U]; nlinarith
  have oldCap : sub.sites+sub.edges+V+1 ≤ U := (show sub.volume V ≤ U from rc.trans rU)
  have dcap := (Finset.le_sup (f := den) (Finset.mem_univ j)).trans (hden.trans hnu)
  let vol := CoverScale.sites (Cube D) lev
  have vcap := tile t j
  change vol ≤ V at vcap
  obtain ⟨dfit,_,run,edge,site,pad,log⟩ := selector_word_ranges n r vol (den j) S.fanIn (U^2)
    sub.edges sub.sites hn hr (by omega) dcap (hk.trans hnu) le_rfl (by omega) (by omega)
  have uPow : U ≤ 2^L := by rw [show L = Nat.clog 2 U from public_logWidth n r]; exact Nat.le_pow_clog (by decide) _
  have big : U^5 ≤ 2^(60*L) := by
    calc
      _ ≤ (2^L)^5 := Nat.pow_le_pow_left uPow _
      _ ≤ _ := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have score : DirectoryCircuit.widthMultiplier e * (S.fanIn*U^2)+1 ≤ 2^(60*L) := by
    have u4 : DirectoryCircuit.widthMultiplier e*(S.fanIn*U^2) ≤ U*(U*U^2) :=
      Nat.mul_le_mul (hmul.trans hnu) (Nat.mul_le_mul_right _ (hk.trans hnu))
    have inc : U^4+1 ≤ U^5 := by
      rw [show U^5=U^4*U by ring]
      have z := Nat.mul_le_mul_left (U^4) hu
      have p := Nat.one_le_pow 4 U (by omega)
      omega
    exact (Nat.succ_le_succ (u4.trans_eq (by ring))).trans (inc.trans big)
  have μ : 1 ≤ DirectoryCircuit.widthMultiplier e := by unfold DirectoryCircuit.widthMultiplier; omega
  have packed : S.fanIn*U^2 < 2^(60*L) := lt_of_lt_of_le
    (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ μ)) score
  have successor := successorPointers_fit e sub V (seedCount S start t j) (bins S) r n hn hr rc (hs t j) hsew
  have lift : 2^(3*L) ≤ 2^(60*L) := Nat.pow_le_pow_right (by decide) (by omega)
  have square : U*U ≤ U^5 := by rw [←sq]; exact Nat.pow_le_pow_right (by omega) (by decide : 2≤5)
  have seedFit : seedCount S start t j ≤ 2^(60*L) := (hs t j).trans
    ((Nat.mul_le_mul (by omega : V ≤ U) (hbins.trans hnu)).trans (square.trans big))
  change Nat.clog 2 (2^(60*L)+vol+2)+1 ≤ 60*L+3 at log
  have log63 := log.trans (by omega : 60*L+3 ≤ 63*L)
  have link := Adaptive.Levels.step word (terminalDepth word S.last start t) S.last j
  change stageLevel S start t j.val + 1 = lev+1+2*word j at link
  have step : stageLevel S start t j.val = lev+2*word j := by omega
  obtain ⟨d,hd,dl,hcut,_⟩ := depth t ht' j
  change d+2*word j = lev+1 at dl
  have floor := Finset.le_sup (f := fun i => cut i+(S.source.pattern i).floor+2*word i+2) (Finset.mem_univ j)
  change lim ≤ d+2*word j+2*word j at hcut
  change cut j+(S.source.pattern j).floor+2*word j+2 ≤ lim at floor
  exact ⟨⟨d,hd,dl.symm,by omega,by omega⟩,step,⟨dfit,packed,run,site,edge,seedFit,
    successor.1.trans lift,successor.2.trans lift,Nat.clog_le_of_le_pow score,pad,log63⟩,vcap⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end
