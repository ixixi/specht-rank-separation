module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0357
public import OAI.Computability.BorderVNP.PlaneProof.S0298
public import OAI.Computability.BorderVNP.PlaneProof.S0025
public import OAI.Computability.BorderVNP.PlaneProof.S0234
public import OAI.Computability.BorderVNP.PlaneProof.S0319
public import OAI.Computability.BorderVNP.PlaneProof.S0220
public import OAI.Computability.BorderVNP.PlaneProof.S0100
public import OAI.Computability.BorderVNP.PlaneProof.S0339
public import OAI.Computability.BorderVNP.PlaneProof.S0214

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewDenseSum

/-! # The post-sew expansion on the very dense schedule used by the public allocator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.PhysicalEpochs Packing.DeckGrid
open CellEntries TeamContraction ParseBatch
open scoped BigOperators Classical

variable {D m : ℕ} [NeZero D] {K E : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} (program : Factory.Dense.Programs S)
    {R r t pins link inner n : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {start T copies : ℕ}
    (deep : (Factory.ofDenseSchedule program).floor+1+(Factory.ofDenseSchedule program).drop*T ≤ start)
    (count : (Factory.ofDenseSchedule program).fan^T*copies = R+1)
    (bottom : (Factory.ofDenseSchedule program).State (fun _ : Fin (GridHosts.tileCount axes gridDepth) =>
      copies*GridHosts.inputBlockWidth r n axes gridDepth) start 0)
    (installed : bottom.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)
    {Team Param Gadget Hidden : Type} [Fintype Team] [Fintype Param] [Fintype Hidden] {exp : ℕ}
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (base : Hidden → Tracked Team Param Gadget exp bottom.pack.layout)

section

/-- Unary slot owners after the complete public tree of dense epochs. -/
noncomputable local instance denseSewnOwnerFinite {j : ℕ} :
    Fintype (Port (Factory.ofDenseSchedule program).fan Team j) :=
  Replay.batchFinite (Factory.ofDenseSchedule program).fan Team j

/-- The exact tagged network with the dense allocator's real row order, the
physical paired cables and one remaining input word per team and initial site. -/
noncomputable def denseSewnTerm (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index)
    (z : Fin ((Factory.ofDenseSchedule program).fan^T) → Hidden) :=
  factorySewnTerm (Factory.ofDenseSchedule program) G axes gridDepth order position deep count bottom
    installed (denseOuterHosts program deep bottom) (DenseTerminal.terminal program deep y hy pos bottom base)
    hg q z

/-- The exact post-sew formula on the dense, input-sorted profile histories.
The grouped input and the delivered words are those of the physical
processor layout. The original port owners travel through the actual
subdivisions, input sorts, profile insertions and subsequent dense saves. -/
theorem sum_dense_sewn (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth) (pin : Fin pins → Bool)
    (bank : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
      GridHosts.inputBlockWidth r n axes gridDepth))
    (delivered : ∀ p, let a := freeLane hg (GridHosts.gridRoom G Fintype.card_pos) p
      bank a.1 a.2 = freeBits G pin p) :
    (∑ ext : Exterior R r link → Bool, ∏ i : Fin ((Factory.ofDenseSchedule program).fan^T), ∑ z : Hidden,
      ((base z).valued values).tensor (fun p =>
        factoryInputs (Factory.ofDenseSchedule program) G axes gridDepth count pin ext (i,p))) =
      ∑ q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index,
        ∑ z : Fin ((Factory.ofDenseSchedule program).fan^T) → Hidden,
          ((denseSewnTerm program G axes gridDepth order position deep count bottom installed
            y hy pos base hg q z).valued values).tensor bank :=
  sum_factory_sewn (Factory.ofDenseSchedule program) G axes gridDepth order position deep count bottom
    installed (denseOuterHosts program deep bottom) (DenseTerminal.terminal program deep y hy pos bottom base)
    base values (DenseTerminal.terminal_sum program deep y hy pos bottom base values lookup)
    hg pin bank delivered

end
end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalScheduleMachineBudget

/-! # A common admissible batch exponent for the private packet and finite field processor

The packet word and transition allowances refer to the physical packed burst
and the generated sparse validator. The team installation uses the exact
register, argument and routine counts of the fixed diagonal machine. The
batch exponent is chosen before the field, processor code and private returns.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales TeamContraction TeamSite VPVNP BurstRAM
open RoutingISA CellSparse CellMacro CellMacro.Generator
universe u

/-- The manuscript's packed-word and native step allowances for each actual compact
packet at this length and batch count, with the separate physical translation clock. -/
def PacketBudgetAt (A B j n r : ℕ) : Prop :=
  ∀ M E w p t : ℕ, M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
    ∀ (D : Directory) (ext : List Bool), ext.length ≤ E →
    D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
    D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
    Packet.storedMass D ≤ A*(M+1)^2 → (∀ v ∈ Packet.words D p, v.size ≤ B*(logWidth r n+1)^j) →
    t ≤ B*(M+E+1)^96*(logWidth r n+1)^j →
    (CompactFrame.pack w (Packet.input D p ext)).length ≤ width n (1/2) ∧
    let s := D.program p
    let ops := (CompactMachine.withExternal ext s).expand []
    2*(3*((CompactFrame.pack w (Packet.input D p ext)).length*w)+
      CompactPacket.generationCost 8 (Packet.bits D p) ext s t+(2*(stream ops).length+1)+budget ops) ≤ n^25

/-- The actual finite-field installation and path/weight correspondence, at every exterior
team count, on the physical word and Batcher-sort geometry for this diagonal schedule. -/
def FieldBudgetAt (α τ : ℝ) (E : ℕ) {pc m g : ℕ} {Q Γ : Type} [Fintype Q]
    {F : Type u} [Field F] [Fintype F] (P : TeamOpcode.Program pc 64 32 8)
    (lib : Fin 8 → Macro Q Γ m g) (weights : FieldProcessor.Returns Q Γ F m 8) (n r : ℕ) : Prop :=
  ∀ hr : 0 < r, ∀ other : ℕ,
    ∃ geo : FieldProcessor.Scale (FieldProcessor.machine P lib weights) pc 64 32 α (τ/5) r n other
      ((logWidth r n)^(E+1)) (Wires.sortExponent (block (τ/5) n)),
      FieldProcessor.AtScale P lib weights geo hr

/-- A single admissible batch exponent simultaneously bounds the validator, word-width
logarithms, interior port count, and the actual installations over all finite fields. -/
structure MachineBudget (α τ : ℝ) (E d A B j : ℕ) (ω : ℝ) : Prop where
  packet : AdmissibleRange ω (PacketBudgetAt A B j)
  log : AdmissibleRange ω (fun n r => (logWidth r n : ℝ)^d ≤ (n : ℝ)^(τ/2000))
  ports : ∀ c : ℕ, AdmissibleRange ω (fun n r =>
    let w := (logWidth r n)^(E+1)
    c*Wires.innerWidth r 64 w (Wires.sortExponent (block (τ/5) n)) (w+1) ≤ n)
  field : ∀ {pc m g : ℕ} {Q Γ : Type} [Fintype Q] {F : Type u} [Field F] [Fintype F]
    (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → Macro Q Γ m g)
    (weights : FieldProcessor.Returns Q Γ F m 8), AdmissibleRange ω (FieldBudgetAt α τ E P lib weights)

/-- Any smaller batch exponent preserves the same four uniform machine guarantees. -/
theorem MachineBudget.shrink {α τ u' v : ℝ} {E d A B j : ℕ} (h : MachineBudget.{u} α τ E d A B j v)
    (huv : u' ≤ v) : MachineBudget.{u} α τ E d A B j u' where
  packet := h.packet.shrink huv
  log := h.log.shrink huv
  ports c := (h.ports c).shrink huv
  field P lib weights := (h.field P lib weights).shrink huv

/-- Choose a common strictly positive exponent before fixing a field, processor,
private library, or return weights. Thresholds for their installations may depend on
these subsequently fixed data. -/
theorem exists_machineBudget {α τ : ℝ} (hα : 0 < α) (ha : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) (E d A B j : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ MachineBudget.{u} α τ E d A B j ω := by
  obtain ⟨v,hv,packet⟩ := CompactPacket.eventually_global_clock A B j
  obtain ⟨w,hw,log,ports,field⟩ := FieldProcessor.lemma7_1.{u} E d (α := α) (ξ := τ/5) (γ := τ/2000)
    (by linarith only [ha]) (by positivity) (by linarith only [ha,ht])
    (by linarith only [hα,ht]) (by positivity)
  have packet' : AdmissibleRange v (PacketBudgetAt A B j) := by
    filter_upwards [packet] with n atPacket
    intro r hr room M E' w' p t hm he hpos hlen
    exact atPacket r M E' w' p t hr room hm he hpos hlen
  refine ⟨min v w,lt_min hv hw,packet'.shrink (min_le_left ..),?_,?_,?_⟩
  · exact (show AdmissibleRange w (fun n r => (logWidth r n : ℝ)^d ≤ (n : ℝ)^(τ/2000)) from log).shrink
      (min_le_right ..)
  · intro c
    exact (show AdmissibleRange w _ from ports 64 c).shrink (min_le_right ..)
  · intro pc m g Q Γ instQ F instF fintypeF P lib weights
    apply AdmissibleRange.shrink (v := w) _ (min_le_right ..)
    filter_upwards [field P lib weights] with n atField
    intro r hr room positive other
    exact atField r positive room other

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankInheritedDenseEpochs

/-! # Cumulative bank records on complete normalized physical epochs

The measured normalized machine supplies the record factor of each chosen
stage and both public cable orderings. Initial subdivision and final rounding
put its cumulative fields on the actual expansion ordinals and routed sites.
The same per-epoch factor then applies throughout the outer physical tree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Epoch Epoch.Round Shortening.Adaptive Packing.InheritedBank
open scoped Classical Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}

/-- Fixed factor for the cumulative fields after a full normalized site epoch. -/
noncomputable def SiteSchedule.bankRecordFactor (S : SiteSchedule e) :=
  epochRecordFactor (Cube D) S.budget S.radius (fun i => loadMultiplier e*(S.source.pattern i).record*S.fanIn) S.finalCap

namespace SiteExecution

variable {S : SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Mch : SiteMachine S d P bits}
  {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : SiteExecution S Mch input route) (fields : ∀ i, RecordData (input i).layout)

/-- Cumulative fields at a given stored histogram over any subarray of the genuine input occurrences. -/
noncomputable def partialBankFields (n : ℕ) (hn : n ≤ S.rounds) (pick : Fin (S.fanIn^n) → Fin (S.fanIn^S.rounds))
    (q : Mch.F.FlatHist n hn (run.flat ∘ pick)) : RecordData (Mch.F.flatPack n hn (run.flat ∘ pick) q).pack.layout :=
  Mch.F.replayBankRecords Mch.saveNames n hn (run.flat ∘ pick)
    (fun i => (run.initialSites (pick i)).installedData (run.inputFields fields (pick i))) q

/-- Every chosen intermediate ordinal inherits the actual subdivided input cap, followed
by one normalized bank multiplier per selected stage. -/
theorem partialBankFields_bound (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M)
    (n : ℕ) (hn : n ≤ S.rounds) (pick : Fin (S.fanIn^n) → Fin (S.fanIn^S.rounds))
    (q : Mch.F.FlatHist n hn (run.flat ∘ pick)) :
    RecordsWithin (Mch.F.flatPack n hn (run.flat ∘ pick) q) (run.partialBankFields fields n hn pick q) ex
      ((1+∑ i, loadMultiplier e*(S.source.pattern i).record*S.fanIn)^n *
        ((1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*(1+M))) := by
  have hin := run.inputFields_bound fields ex M hm
  let init := (1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*(1+M)
  exact Mch.F.replayBankRecords_bound Mch.saveNames (fun i => (S.source.pattern i).record) Mch.records ex init
    (by dsimp [init]; positivity) n hn (run.flat ∘ pick)
    (fun i => (run.initialSites (pick i)).installedData (run.inputFields fields (pick i)))
    (fun i => (run.initialSites (pick i)).installedData_within _ ex M (hin (pick i))) q

/-- Cumulative fields of the normalized execution's original flattened summand. -/
noncomputable def expansionBankRecords (j : Fin run.expansion.terms) : RecordData (run.expansion.pack j).layout :=
  let result := run.partialBankFields fields S.rounds le_rfl id (run.enum j)
  ⟨result.prior,result.payload⟩

/-- The flat summand's original ordinal and actual terminal site motion obey the fixed
cumulative bank factor on each routed tile. -/
theorem expansionBankRecords_bound (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) (j : Fin run.expansion.terms) (t) :
    1+localRecords (run.expansion.pack j).layout ex (run.expansionBankRecords fields j).prior
      (run.expansionBankRecords fields j).payload (fun v => reduceMove (d+1) ((run.expansion.routes j).origin v) = t) ≤
        S.bankRecordFactor*(1+M) := by
  let q := run.enum j
  let result := run.partialBankFields fields S.rounds le_rfl id q
  have replay := run.partialBankFields_bound fields ex M hm S.rounds le_rfl id q
  have rounded := flat_output_record_bound (Mch.F.terminal run.flat q) (run.out q) result ex (by positivity) replay t
  exact rounded.trans_eq (by unfold SiteSchedule.bankRecordFactor epochRecordFactor; ring)

end SiteExecution
end PackedHistoryCircuit.Normalized

namespace Packing.PhysicalEpochs.ExecutedRecords

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0319 (cap_reindex)
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
variable (U : Factory.Dense.Programs S) {start T : ℕ} (deep : S.floor+1+S.drop*T ≤ start)

/-- Feed each normalized epoch's actual cumulative fields into the next epoch of the outer tree. -/
noncomputable def denseBankRecordStep (t : ℕ)
    (child : Fin (S.fanIn^S.rounds) → (Factory.ofDenseSchedule U).State bits start t)
    (data : ∀ i, RecordData (child i).pack.layout) :
    (Factory.ofDenseSchedule U).RecordStep child data ((Factory.ofDenseSchedule U).epoch deep t child) S.bankRecordFactor := by
  let F := Factory.ofDenseSchedule U
  by_cases ht : t < T
  · let input := fun i => (child i).pack
    let route := fun i => reindexRoutes (F.levels deep ht).2.2.symm (child i).route
    let actual := U.run _ (F.levels deep ht).1 _ _ input route
    let H := actual.expansion
    let Z : ProfileSum (F.State bits start (t+1)) :=
      ⟨Fin H.terms,inferInstance,fun j => ⟨H.pack j,reindexRoutes (F.levels deep ht).2.1 (H.routes j)⟩⟩
    rw [show F.epoch deep t child = Z from dite_eq_left ht]
    refine ⟨actual.expansionBankRecords data,?_⟩
    intro ex B hc j
    have hchild (i) := (cap_reindex (child i).route (F.levels deep ht).2.2.symm (data i) ex B).mpr (hc i)
    have hfan : 0 < F.fan := pow_pos S.positiveFanIn _
    have hpos := hchild ⟨0,hfan⟩ 1
    have hB : 1+(B-1) = B := by omega
    let tested (f : Fintype (Port F.fan P (t+1))) := @SiteCap D K _ _ f _ _ _ _
      (Z.term j).pack (Z.term j).route (actual.expansionBankRecords data j) ex (S.bankRecordFactor*B)
    apply (congrArg tested (Subsingleton.elim (portFintype (P := P) (k := F.fan) (b := t+1))
      (instFintypeProd (Fin F.fan) (Port F.fan P t)))).mpr
    apply (cap_reindex (H.routes j) (F.levels deep ht).2.1 _ ex _).mpr
    intro tile
    have bound := actual.expansionBankRecords_bound data ex (B-1) (fun i x => by
      apply Nat.le_sub_of_add_le
      rw [Nat.add_comm]
      exact hchild i x) j tile
    rwa [hB] at bound
  · let Z : ProfileSum (F.State bits start (t+1)) := ⟨Empty,inferInstance,Empty.elim⟩
    rw [show F.epoch deep t child = Z from dite_eq_right ht]
    exact ⟨fun j => Empty.elim j,fun _ _ _ j => Empty.elim j⟩

/-- The schedule's cumulative bank factor bounds every attained normalized outer history
at every routed site tile after any number of complete epochs. -/
theorem denseBankHistory_bound (bottom : (Factory.ofDenseSchedule U).State bits start 0)
    (base : RecordData bottom.pack.layout) (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.route base ex B)
    (t : ℕ) (j : ((Factory.ofDenseSchedule U).histories deep bottom t).Index) :
    SiteCap (((Factory.ofDenseSchedule U).histories deep bottom t).term j).route
      ((Factory.ofDenseSchedule U).historyRecords deep (denseBankRecordStep U deep) bottom base t j) ex (S.bankRecordFactor^t*B) :=
  (Factory.ofDenseSchedule U).historyRecords_bound deep (denseBankRecordStep U deep) bottom base ex B hbase t j

end Packing.PhysicalEpochs.ExecutedRecords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportBundleStep

/-! # Consuming a real retained-site header and its delivered private payload -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyBits TallySidecar Packing.BottomReports

/-- Registers with fixed input data throughout the cell traversal. -/
def stableRegs : List Reg := [2,3,9,10,11,12,17,23]

/-- The layout-wide input registers remain available across native fragments that do not write them. -/
theorem ReportLayout.stable_after {w : ℕ} (l : ReportLayout) {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {c : Code} {s m es t mt} (r : Runs pub mac c s m es t mt)
    (hs : l.stable (readings s)) (kept : stableRegs.all c.keeps=true) : l.stable (readings t) := by
  have eq (j : Reg) (hj : j∈stableRegs) : readings t j=readings s j :=
    congrArg Fin.val (r.keepsReg ((List.all_eq_true.mp kept) j hj))
  simpa only [ReportLayout.stable,eq 2 (by decide),eq 3 (by decide),eq 9 (by decide),eq 10 (by decide),
    eq 11 (by decide),eq 12 (by decide),eq 17 (by decide),eq 23 (by decide)] using hs

/-- Explicit tick allowance charged to one source description and its actual weighted copies. -/
def ReportBundle.cost (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor) :=
  enterBundle.slots + (TallySidecar.headerSetup.slots+DiagonalTallyBits.ticks 1 l.fieldWidth+rowsSetup.slots+
  DiagonalTallyBits.ticks (3*b.positions.length) l.fieldWidth + (28*b.positions.length+23)+
  (b.frame l q.toReportCursor q.external).cost .unary+advancePacked.slots)

/-- One whole bundle iteration consumes the genuine six-word geometry row and opaque site
string. The next cursor state and numerical memory image contain no predicted reads. -/
theorem ReportBundle.runs {w : ℕ} (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor)
    (p stop description : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (ready : q.ready l p stop (readings s)) (input : b.Input (w := w) l q p description (readings m)) :
    ∃ es t mt, Runs pub mac bundleReports s m es t mt ∧ traceCost es ≤ b.cost l q ∧
      (q.advance b).ready l (p+6) stop (readings t) ∧ readings mt=b.image l q (readings m) := by
  obtain ⟨stable,loaded,ptr,stopReg,ext,priv,supp,rows⟩ := ready
  obtain ⟨ctrl,tab,params,gadgets,width,zero,H,skip⟩ := stable
  obtain ⟨packed,descs,refs,prior⟩ := loaded
  have data := input.descriptionRoom
  have rawEnd := input.rawEnd
  obtain ⟨a,t₁,r₁,c₁,next,site,copies,base,stride,cap,orig⟩ :=
    enterBundle_runs pub mac s m b.header p _ ptr skip input.headerEnd (by omega) input.header
  let f := b.frame l q.toReportCursor q.external
  let g := b.header.writer q.packed q.privateUse q.supplement q.previousRows
  have keep (j : Reg) (hj : enterBundle.keeps j=true) : readings t₁ j=readings s j :=
    congrArg Fin.val (r₁.keepsReg hj)
  have lf : f.Loaded (readings t₁) := ⟨(keep 9 (by decide)).trans params,(keep 10 (by decide)).trans gadgets,
    (keep 11 (by decide)).trans width,(keep 12 (by decide)).trans zero,(keep 20 (by decide)).trans packed,
    copies,(keep 22 (by decide)).trans ext,(keep 30 (by decide)).trans descs,(keep 31 (by decide)).trans refs,
    (keep 32 (by decide)).trans prior⟩
  have lg : g.loaded (.ofWords t₁ m) := ⟨⟨orig,(keep 20 (by decide)).trans packed,copies,base,stride,cap⟩,
    (keep 24 (by decide)).trans priv,(keep 28 (by decide)).trans supp,(keep 29 (by decide)).trans rows⟩
  have raw := delivered_words m b.header.siteSlot l.fieldWidth l.bodyCap b.factors b.positions
    input.bodyRoom input.descriptionRoom input.received
  have len := bits_length l.fieldWidth b.positions
  have rawRoom : b.header.siteSlot+l.fieldWidth+l.bodyCap+(1+3*b.positions.length)*l.fieldWidth<2^w := by
    rw [← Nat.mul_comm,← len]; omega
  have sideRoom := input.operandFit.sideEnd
  change q.packed+1+3*b.positions.length<2^w at sideRoom
  have apart := input.rawPacked
  have rawSep : b.header.siteSlot+l.fieldWidth+l.bodyCap+(1+3*b.positions.length)*l.fieldWidth ≤ q.packed ∨
      q.packed+(1+3*b.positions.length) ≤ b.header.siteSlot+l.fieldWidth+l.bodyCap := by
    rw [← Nat.mul_comm,← len]; omega
  obtain ⟨e,t,mt,r₂,c₂,img,post⟩ := bundleKernel_runs pub mac t₁ m f g _ _ b.positions b.relative lf lg
    input.operandFit input.rowFit rfl (by simpa [Nat.add_assoc] using site) ((keep 17 (by decide)).trans H)
    input.width rawRoom (by change q.packed+(1+3*b.positions.length)<2^w; omega)
    rawSep
    input.values raw (fun i hi => by simp [ReportBundle.relative,List.getElem?_eq_getElem hi])
    input.outputAfter.1 input.outputAfter.2
  have run := r₁.seq r₂
  refine ⟨_,t,mt,run,?_,?_,?_⟩
  · rw [show traceCost (a++e)=traceCost a+traceCost e from VPVNP.RAMBuckets.cost_append ..]
    exact Nat.add_le_add c₁ c₂
  · refine ⟨l.stable_after run ⟨ctrl,tab,params,gadgets,width,zero,H,skip⟩ (by decide),
      ⟨post.packed,post.descriptors,post.refs,post.operands⟩,?_,?_,post.external,
      post.privateUse,post.supplement,post.supplementCount⟩
    · exact (congrArg Fin.val (r₂.keepsReg (by decide))).trans next
    · exact (congrArg Fin.val (run.keepsReg (by decide))).trans stopReg
  · rw [img]
    unfold bundleImage ReportBundle.image
    rw [packed_readings _ _ _ _ input.width input.values]
    rfl

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportPublish

/-! # Publishing supplemental counters and guessing the actual compact report bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM Packing.BottomReports

/-- Actual terminal register values after the cell's count and bundle writers. -/
structure ReportCell.PublishRegs {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor)
    (r : Reg → ℕ) : Prop where
  control : r 2 = l.control
  number : r 7 = c.number
  start : r 4 = c.external+c.supplied
  packet : r 8 = l.supplement+c.number*l.supplementStride
  external : r 22 = q.external
  supplement : r 28 = q.supplement
  rows : r 29 = q.previousRows

/-- Bounds and pointer reads for the terminal three native stores. The tail-directory
pointer is read after both counter stores. -/
structure ReportCell.PublishFit {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor)
    (w : ℕ) (m : ℕ → ℕ) : Prop where
  counters : m (l.control+14) = l.counters
  widths : m (l.control+7) = l.tailWidths
  controlEnd : l.control+14 < 2^w
  counterEnd : l.counters+2*c.number+1 < 2^w
  widthEnd : l.tailWidths+c.number < 2^w
  supplementLe : l.supplement+c.number*l.supplementStride ≤ q.supplement
  externalLe : c.external+c.supplied ≤ q.external
  firstClear : l.control+7 ≠ l.counters+2*c.number
  pastClear : l.control+7 ≠ l.counters+2*c.number+1

/-- Memory after installing the record count, its actual scalar payload length, and the
exact number of supplemental bits obtained from the external cursor difference. -/
def ReportCell.publishImage {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor)
    (m : ℕ → ℕ) : ℕ → ℕ :=
  let counted := Writer.write m (l.counters+2*c.number)
    [q.previousRows,q.supplement-(l.supplement+c.number*l.supplementStride)]
  Function.update counted (l.tailWidths+c.number) (q.external-(c.external+c.supplied))

/-- The actual bit guesses follow the three scalar stores in chronological order. -/
def ReportCell.finalImage {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor) (m : ℕ → ℕ) :=
  Writer.write (c.publishImage q m) (c.external+c.supplied) (c.bits.map Bool.toNat)

/-- Every physical report lane contains its prescribed choice in the complete image. -/
theorem ReportCell.finalBits {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor) (m : ℕ → ℕ) :
    CellPacket.WordsAt (c.finalImage q m) (c.external+c.supplied) (c.bits.map Bool.toNat) :=
  Writer.write_read _ _ _

/-- The two counter words and the actual tail width survive the subsequent guesses
when their physical addresses lie outside the compact bit interval. -/
theorem ReportCell.finalCounters {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor) (m : ℕ → ℕ)
    (eqEnd : q.external=c.external+c.supplied+c.tailWidth)
    (separate : l.tailWidths+c.number < l.counters+2*c.number ∨ l.counters+2*c.number+2 ≤ l.tailWidths+c.number)
    (counterGap : l.counters+2*c.number+2 ≤ c.external+c.supplied ∨ q.external ≤ l.counters+2*c.number)
    (widthGap : l.tailWidths+c.number < c.external+c.supplied ∨ q.external ≤ l.tailWidths+c.number) :
    CellPacket.WordsAt (c.finalImage q m) (l.counters+2*c.number)
      [q.previousRows,q.supplement-(l.supplement+c.number*l.supplementStride)] ∧
    c.finalImage q m (l.tailWidths+c.number)=c.tailWidth := by
  have len : (c.bits.map Bool.toNat).length=c.tailWidth := by simp [bits_length]
  constructor
  · intro i
    have hi : i.val<2 := i.isLt
    rw [finalImage,Writer.write_outside _ _ _ _ (by rw [len]; omega),publishImage,
      Function.update_of_ne (by omega)]
    exact Writer.write_read _ _ _ i
  · rw [finalImage,Writer.write_outside _ _ _ _ (by rw [len]; omega),publishImage,Function.update_self,eqEnd]
    omega

private theorem publish_trace {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {es t mt} (r : Runs pub mac publishCell s m es t mt) :
    TraceOK es [] publishCell.slots := by
  have h := effect_runs pub mac false s m publishCell (by decide)
  obtain ⟨rfl,_,_⟩ := r.unique_of_deterministic (by decide) h
  simp [publishCell,readControl,Code.block,effect,TraceOK,tick,Code.slots]

/-- Native execution writes both counters and the tail width, resets the bit cursor,
and leaves the exact positive deterministic trace. -/
theorem publishCell_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (c : ReportCell l) (q : LocalReportCursor)
    (regs : c.PublishRegs q (readings s)) (fit : c.PublishFit q w (readings m)) :
    ∃ es t mt, Runs pub mac publishCell s m es t mt ∧ TraceOK es [] publishCell.slots ∧
      traceCost es=publishCell.slots ∧ readings mt=c.publishImage q (readings m) ∧
      readings t 22=c.external+c.supplied ∧ readings t 18=q.external-(c.external+c.supplied) := by
  let z := NatState.ofWords s m
  obtain ⟨r₂,r₇,r₄,r₈,r₂₂,r₂₈,r₂₉⟩ := regs
  obtain ⟨hc,ht,bc,br,bt,hs,he,clear₁,clear₂⟩ := fit
  change z.reg 2=_ at r₂
  change z.reg 7=_ at r₇
  change z.reg 4=_ at r₄
  change z.reg 8=_ at r₈
  change z.reg 22=_ at r₂₂
  change z.reg 28=_ at r₂₈
  change z.reg 29=_ at r₂₉
  change z.mem (l.control+14)=_ at hc
  change z.mem (l.control+7)=_ at ht
  have hw : w ≠ 0 := by rintro rfl; simp at bc
  have safe : publishCell.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [publishCell,readControl,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,Function.update,hw,r₂,r₇,r₄,r₈,r₂₂,r₂₈,
      r₂₉,hc,ht,clear₁,clear₂,bc,br,bt,hs,he]
    omega
  obtain ⟨es,t,mt,r,_,state⟩ := publishCell.runFixed pub mac s m safe
  change NatState.ofWords t mt = publishCell.fixedEval (readings pub) z at state
  have tr := publish_trace pub mac s m r
  refine ⟨es,t,mt,r,tr,(plain_return publishCell (by decide) r).1.trans tr.1,?_,?_,?_⟩
  · change (NatState.ofWords t mt).mem = _
    rw [state]
    simp (config := {decide := true}) [publishCell,readControl,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      ReportCell.publishImage,Writer.write,Function.update,r₂,r₇,r₄,r₈,r₂₂,r₂₈,r₂₉,hc,ht,clear₁,clear₂]
    rfl
  · change (NatState.ofWords t mt).reg 22 = _
    rw [state]
    simp [publishCell,readControl,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update,r₄]
  · change (NatState.ofWords t mt).reg 18 = _
    rw [state]
    simp [publishCell,readControl,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update,r₄,r₂₂]

/-- All and only the actual report choices are consumed on this execution. Its counter
stores, compact report image and native tick charge refer to the same path. -/
theorem publishGuess_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (c : ReportCell l) (q : LocalReportCursor)
    (regs : c.PublishRegs q (readings s)) (fit : c.PublishFit q w (readings m))
    (eqEnd : q.external=c.external+c.supplied+c.tailWidth) :
    ∃ es t mt, Runs pub mac (.seq publishCell guessReports) s m es t mt ∧
      TraceOK es c.bits (publishCell.slots+(6*c.bits.length+6)) ∧
      traceCost es=publishCell.slots+(6*c.bits.length+6) ∧ readings mt=c.finalImage q (readings m) ∧
      ∀ j : Reg, j.val<33 → j≠18 → j≠22 → t j=s j := by
  obtain ⟨xs,u,mu,ru,tu,_,mi,hs,hn⟩ := publishCell_runs pub mac s m l c q regs fit
  have he := (s 22).isLt
  change readings s 22 < 2^w at he
  rw [regs.external,eqEnd] at he
  have hl : (u 18).val=c.bits.length := by rw [show (u 18).val=_ from hn,eqEnd,c.bits_length]; omega
  obtain ⟨ys,t,rt,tt,keep⟩ := guessReports_runs pub mac u mu (c.external+c.supplied) c.bits hs hl
    (by rwa [c.bits_length])
  have run := ru.seq rt
  have tr : TraceOK (xs++ys) c.bits (publishCell.slots+(6*c.bits.length+6)) := by
    simpa only [List.nil_append] using tu.append tt
  refine ⟨_,_,_,run,tr,(plain_return _ (by decide) run).1.trans tr.1,?_,?_⟩
  · rw [guessed_readings _ _ _ (by have := fit.controlEnd; omega),mi]
    rfl
  · intro j hj h18 h22
    have kept : ∀ i : Reg, i.val<33 → i≠18 → i≠22 → publishCell.keeps i=true := by decide
    exact (keep j hj).trans (ru.keepsReg (kept j hj h18 h22))

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewEnrichedLayout

/-! # Exterior cable layout on the histories returned by the enriched site machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch
open BorderVNP.Epoch.Round Packing.PhysicalEpochs
open scoped BigOperators Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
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

/-- The original grid block hosts on the actual routed terminal of this
enriched histogram, before connecting the shared exterior wires. -/
noncomputable def enrichedBlockHosts (q : (packHistory bottom M.epoch T).Index) :=
  let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
  let retained := (Retains.parallel fun _ : Fin ((fan S)^T) => Retains.ofEq installed.symm).trans
    (enrichedOuterHosts M bottom q)
  GridHosts.blockHosts G axes gridDepth order position ((fan S)^T) copies count L retained

/-- The sewn physical layout with one grouped word per team and initial tile,
and one cable for each paired interval of its original partner fields. -/
noncomputable abbrev enrichedSewnLayout (q : (packHistory bottom M.epoch T).Index) :
    Network D (FreeBlock R (GridHosts.tileCount axes gridDepth)) (fun _ => GridHosts.inputBlockWidth r n axes gridDepth) :=
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  h.bundle.freeGroups h.groupOwner

/-- The grouped literal and pin word for a team is delivered to the
final routed tile of the corresponding original grid host. -/
theorem enrichedSewn_freeTile (q : (packHistory bottom M.epoch T).Index)
    (a : FreeBlock R (GridHosts.tileCount axes gridDepth)) :
    let state := ((packHistory bottom M.epoch T).term q).val
    reduceMove (depth S start T) (state.route.origin
      ((enrichedSewnLayout G axes gridDepth order position count M bottom installed q).attach a)) =
      enrichedOriginTile M bottom q (GridHosts.teamBlocks ((fan S)^T) copies count a.1).1
        (bottom.val.pack.layout.attach a.2) := by
  let state := ((packHistory bottom M.epoch T).term q).val
  let retained := (Retains.parallel fun _ : Fin ((fan S)^T) => Retains.ofEq installed.symm).trans
    (enrichedOuterHosts M bottom q)
  let L := (flattenPack T state.pack).layout
  have owner := GridHosts.groupOwner_eq G axes gridDepth order position ((fan S)^T) copies count L retained a
  exact (congrArg (fun v => reduceMove (depth S start T) (state.route.origin v)) owner).trans
    (enrichedOriginTile_attach M bottom q _ a.2).symm

/-- The additional cable width across any terminal cell partition is paid
for by the original exterior incidence budget. -/
theorem enrichedSewn_intercell {Cell : Type*} (q : (packHistory bottom M.epoch T).Index)
    (cell : ((packHistory bottom M.epoch T).term q).val.pack.layout.Site → Cell) (X₀ : ℕ)
    (exterior : r*R*link ≤ X₀) :
    intercellWidth (enrichedSewnLayout G axes gridDepth order position count M bottom installed q) cell ≤
      intercellWidth (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout cell + (R+1)*X₀ := by
  let retained := (Retains.parallel fun _ : Fin ((fan S)^T) => Retains.ofEq installed.symm).trans
    (enrichedOuterHosts M bottom q)
  exact GridHosts.grouped_intercell_increment G axes gridDepth order position ((fan S)^T) copies count _ retained
    cell X₀ exterior

/-- Record counts on the actual final hosts pay for all the new physical
exterior endpoints and grouped free words in either counting mode. -/
theorem enrichedSewn_records (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (small : GridHosts.inputBlockWidth r n axes gridDepth ≤ link)
    (q : (packHistory bottom M.epoch T).Index) (expanded : Bool)
    (fields : Epoch.Round.RecordData ((packHistory bottom M.epoch T).term q).val.pack.layout)
    (test : ((packHistory bottom M.epoch T).term q).val.pack.layout.Site → Prop) :
    localRecords (enrichedSewnLayout G axes gridDepth order position count M bottom installed q)
      expanded fields.prior fields.payload test ≤
      (if expanded then 7 else 5*copies) *
        localRecords (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
          expanded fields.prior fields.payload test := by
  let retained := (Retains.parallel fun _ : Fin ((fan S)^T) => Retains.ofEq installed.symm).trans
    (enrichedOuterHosts M bottom q)
  exact GridHosts.grouped_records G axes gridDepth order position ((fan S)^T) copies count _ retained
    hg small expanded fields.prior fields.payload test

/-- Every final routed tile pays for its actual post-sew records from the
initial cap, with the measured schedule factor at each complete epoch. -/
theorem enrichedSewn_historyRecords (base : RecordData bottom.val.pack.layout) (expanded : Bool) (B : ℕ)
    (hbase : SiteCap bottom.val.route base expanded B) (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (small : GridHosts.inputBlockWidth r n axes gridDepth ≤ link) (q : (packHistory bottom M.epoch T).Index)
    (tile : Epoch.Cube D → Deck (depth S start T+1)) :
    let state := ((packHistory bottom M.epoch T).term q).val
    let fields := M.historyFields bottom base T q
    localRecords (enrichedSewnLayout G axes gridDepth order position count M bottom installed q)
      expanded fields.prior fields.payload (fun v => reduceMove (depth S start T) (state.route.origin v) = tile) ≤
        (if expanded then 7 else 5*copies)*(S.recordFactor^T*B) := by
  let state := ((packHistory bottom M.epoch T).term q).val
  let fields := M.historyFields bottom base T q
  let test (v : state.pack.layout.Site) := reduceMove (depth S start T) (state.route.origin v) = tile
  have sew := enrichedSewn_records G axes gridDepth order position count M bottom installed hg small q expanded fields test
  have flat := SiteRoutes.flatten_records state.pack expanded fields.prior fields.payload test
  have cap := M.historyFields_bound bottom base expanded B hbase T q tile
  change 1+localRecords state.pack.layout expanded fields.prior fields.payload test ≤ S.recordFactor^T*B at cap
  exact sew.trans (Nat.mul_le_mul_left _ (flat.le.trans ((Nat.le_add_left _ 1).trans cap)))

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalEnrichedOuterReplay

/-! # Tagged local replay on a full assigned outer geometry state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedOuterReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open scoped BigOperators Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m exp start T t : ℕ} [NeZero D] {K E Team Param Gadget P : Type}
  [Field K] [Field E] [Fintype Team] [Fintype Param] [Fintype P] {bits : P → ℕ}
  {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e}
  {shape : ℕ → Shape} {W V : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (V j)]
  {w : ℕ → ℕ} {good : ∀ j, EnrichedOuter.State S start P bits shape W j → Prop}
  {deep : S.floor+1+S.drop*T ≤ start} {ht : t < T}
  (M : EnrichedOuter.Epoch.{u} deep ht good V w)

/-- Enumerate the nested row-major team labels in this public epoch. -/
noncomputable local instance {n : ℕ} : Fintype (Port (fan S) Team n) := Replay.batchFinite (fan S) Team n

variable (y : e.Entry → E)
  (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
    MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
  (pos : e.Entry → Gadget)

/-- Attach specialized factors to the very branch whose pin array, record directory
and histogram the installed public circuit returns. -/
noncomputable def emit (c : Fin (fan S) → Admissible good t)
    (tags : ∀ i, Tracked (Port (fan S) Team t) Param Gadget exp (c i).val.pack.layout)
    (q : (M.choice c).Index) :
    Tracked (Port (fan S) Team (t+1)) Param Gadget exp ((M.choice c).term q).val.pack.layout := by
  letI : Fintype (Port (fan S) P t) := portFintype
  exact EnrichedSiteReplay.term (M.run c) M.saveNames y hy pos tags q

/-- The product identity for this genuine compiled epoch, on its complete input states
and the exact local output indices of the outer public system. -/
theorem correct (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (c : Fin (fan S) → Admissible good t)
    (tags : ∀ i, Tracked (Port (fan S) Team t) Param Gadget exp (c i).val.pack.layout)
    (x : Ports (width bits (fan S) (t+1))) :
    (∏ i, ((tags i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((emit M y hy pos c tags q).valued values).tensor x := by
  let : Fintype (Port (fan S) P t) := portFintype
  exact EnrichedSiteReplay.sum_terms (M.run c) M.saveNames y hy pos tags values lookup x

end Diagonal.CellEntries.EnrichedOuterReplay

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalEnrichedLeafPayload

/-! # Scalar counts on the equality subdivisions actually installed by an enriched epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0277 (sameStorage)

variable {D k exp : ℕ} {Team Param Gadget P : Type} [Fintype Team] [Fintype Param] {bits : P → ℕ}

/-- Cast both a tagged site and its actual record fields along the same equality
of layouts. The scalar charge is unchanged at the corresponding physical box. -/
theorem PayloadBound.sameLayout {α : Type*} (net : α → Network D P bits) {a b : α} (eq : a = b)
    (t : Tracked Team Param Gadget exp (net a)) (data : RecordData (net a))
    (h : PayloadBound t.tags data.payload) :
    PayloadBound ((sameStorage (congrArg net eq)).tracked t).tags
      (cast (congrArg (fun a => RecordData (net a)) eq) data).payload := by
  subst b
  exact h.stored (Storage.id _)

/-- The old site factors keep their own scalar payload. Every new equality
site has value zero or one and therefore carries zero scalar occurrences. -/
theorem PayloadBound.subdivision {N : Network D P bits} (t : Tracked Team Param Gadget exp N)
    (routes : N.WireRoutes) (data : RecordData N) (h : PayloadBound t.tags data.payload) :
    PayloadBound (t.subdivide routes).tags (Sum.elim data.payload (fun _ => 0)) := by
  classical
  intro v z x g
  rcases v with old | new
  · exact h old _ _ g
  · change (counters (if _ then 1 else (0 : Entry Param Gadget))).2 g ≤ 0
    split <;> rfl

namespace EnrichedSiteReplay

open PackedHistoryCircuit.Normalized

universe u

variable {m d : ℕ} [NeZero D] {K : Type} [Field K] [Fintype P]
  {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
  {A : ℕ → Type u} {view : S.GeometricView d P bits A} {F : S.EnrichedProgram d view}
  {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution F input route)

/-- The conditioned tag table and payload map travel through precisely the
same original-pack equality, geodesic equality subdivision and leaf-state save. -/
theorem installed_payloadBound (fields : ∀ i, RecordData (input i).layout)
    (i : Fin (S.fanIn^S.rounds)) (t : Tracked Team Param Gadget exp (input i).layout)
    (h : PayloadBound t.tags (fields i).payload) :
    PayloadBound (installed run i t).tags ((run.initialSites i).installedData (run.inputFields fields i)).payload := by
  let d := run.initialSites i
  let moved := (sameStorage (congrArg Pack.layout (run.originalPack i).symm)).tracked t
  let r := d.routes.routes S.radius
  have original := h.sameLayout (fun p : Pack D P bits K => p.layout) (run.originalPack i).symm t (fields i)
  have subdiv := original.subdivision moved r (run.inputFields fields i)
  let data : RecordData (d.pack.layout.subdivide r) :=
    ⟨Sum.elim (run.inputFields fields i).prior (fun _ => 0),Sum.elim (run.inputFields fields i).payload (fun _ => 0)⟩
  exact subdiv.sameLayout (fun p => p.pack.layout) d.realizes.symm (moved.subdivide r) data

end EnrichedSiteReplay
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEnrichedNode

/-!
# Scheduled named-state form of the actual selected combining circuit

The occupied site/cable input and the output use the depth and catalog of
their own schedule level. Equality of public depths and rectangle dimensions
identifies the literal serializer rows. The physical guard and the saved
directory refer to the stage selected from the exact assigned child bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourceTemplate

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Hecke Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PublicDenseReceipt Shortening.PublicParallel
open Shortening.PreparedBins Shortening.StaticRows BankCircuit NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)
    {P : Type} {bits : P → ℕ}

/-- A single exact physical stage on canonical named state pins at arbitrary
scheduled levels. All child arrays and directories are supplied literally. -/
def NodeRun {old lev k V E V' E' w : ℕ} (hold : old = lev+2*src.word)
    (hk : 0 < k) (S' : Finset (HyperbolicHost (Cube D))) (widthCap : ℕ)
    (f : Frame ((Fin k × Pins S (old+1) V E w) ⊕ Words (Seed src.bins lev) e.count w)
      (Pins S' (lev+1) V' E' w ⊕ Unit)) : Prop :=
  ∃ seeds : ℕ, ∃ seed : Seed src.bins lev ≃ Fin seeds,
  ∃ O : Operands (Fin k × Pins S (old+1) V E w) (Seed src.bins lev) D (k*E) w,
    O.keyBits = operandBits D src.bins.Bin lev ∧ O.frame.size ≤ f.size ∧
  ∀ {Extra : Type v} (child : Fin k → NamedState D P bits K old V E (Pins S (old+1) V E w) Extra),
    (∀ i, Catalog.PlacedAt S h (child i).placed) →
    (∀ i, (child i).names.Reads S (segmentField (factorEnum D) S rfl) (child i).words) →
    (∀ i, (∑ a, (child i).placed.pack.layout.width a) ≤ widthCap) →
    let input := fun i => (child i).placed
    let oldWords := fun z : Fin k × Pins S (old+1) V E w => (child z.1).words z.2
    let before : CableSlots (raw input) := ⟨k*E,parallelName fun i => (child i).names.cables⟩
    ∃ (sel : src.SelectionAt hold input hk) (s : Stage m src.bins.Bin lev input)
      (dir : ∀ hist : s.Index e, Directory (s.result e hist) V' E'),
      src.ReceiptAt hold input hk sel before s ∧
      (∀ hist v,
        ((dir hist).sites v).val = (siteRows e s.input (parallelName fun i => (child i).names.sites) seed.toEmbedding v).val) ∧
      (∀ hist z, ((dir hist).cables z).val = s.cableNumber e seed.toEmbedding hist z) ∧
      O.OnStage e s (parallelName fun i => (child i).names.sites) before.number seed oldWords ∧
      ∃ room : ∀ a, s.matched a < 2^w,
      (∀ z, f.eval (Sum.elim oldWords z) (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
      ∀ hist : s.Index e, (dir hist).dense.Reads S' (segmentField (factorEnum D) S' rfl)
        (f.eval (Sum.elim oldWords (NamedReceipt.word s room hist)) ∘ Sum.inl)

/-- Install the actual compiled receipt on canonical named pins. It uses the
native stage's exact number of gates and accepts exactly the same word tuples. -/
theorem node_from_native {lev d k V E seeds w widthCap : ℕ} (hm : 0 < m) (hk : 0 < k)
    (level : lev+1=d+2*src.word) (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    {S' : Finset (HyperbolicHost (Cube D))} (hs : S'=src.bins.successorSites src.word e)
    {V' E' : ℕ} (hv : V'=siteCapacity e (k*V) seeds) (he : E'=edgeCapacity e (k*E) seeds)
    (fits : k*widthCap < 2^w)
    (f : Frame ((Fin k × Pins S (lev+2*src.word+1) V E w) ⊕ Words (Seed src.bins lev) e.count w)
      (PublicDenseReceipt.Result src.bins e d src.word k V E seeds w))
    (O : Operands (Fin k × Pins S (lev+2*src.word+1) V E w) (Seed src.bins lev) D (k*E) w)
    (keySize : O.keyBits = operandBits D src.bins.Bin lev) (work : O.frame.size ≤ f.size)
    (native : ∀ {Extra : Type v} (child : Fin k → NamedState D P bits K (lev+2*src.word) V E
        (Pins S (lev+2*src.word+1) V E w) Extra), (∀ i, Catalog.PlacedAt S h (child i).placed) →
      (∀ i, (child i).names.Reads S (segmentField (factorEnum D) S rfl) (child i).words) →
      (∀ i, (∑ a, (child i).placed.pack.layout.width a) ≤ widthCap) →
      OperandNodeReads src O level hk seed (fun i => (child i).placed) (fun i => (child i).names.sites)
        (fun i => (child i).names.cables) (fun i => (child i).names.dummy) (fun z => (child z.1).words z.2) f) :
    ∃ f' : Frame ((Fin k × Pins S (lev+2*src.word+1) V E w) ⊕ Words (Seed src.bins lev) e.count w)
        (Pins S' (lev+1) V' E' w ⊕ Unit),
      f'.size = f.size ∧ NodeRun.{u,v} (P := P) (bits := bits) src rfl hk S' widthCap f' := by
  let back := outputPin (w := w) level hs hv he
  let kernel := scheduled f id back
  refine ⟨kernel,scheduled_size f id back,?_⟩
  refine ⟨seeds,(seedLevel level).trans seed,O,keySize,work.trans_eq (scheduled_size f id back).symm,?_⟩
  intro Extra child prep ready cap
  obtain ⟨sel,s,dir,receipt,sites,cables,operands,room,guard,next⟩ := NamedReceipt.install_operands_at_named src hm level hk seed child O f
    (native child prep ready cap) widthCap cap fits
  let oldWords := fun z : Fin k × Pins S (lev+2*src.word+1) V E w => (child z.1).words z.2
  refine ⟨sel,s,fun q => directoryAt hv he (dir q),receipt,?_,?_,operands,room,?_,?_⟩
  · intro hist v
    exact (directoryAt_site hv he (dir hist) v).trans (congrArg (fun rows => (rows v).val) (sites hist))
  · intro hist z
    exact (directoryAt_cable hv he (dir hist) z).trans (cables hist z)
  · intro z
    have hx : kernel.eval (Sum.elim oldWords z) (.inr ()) = f.eval (Sum.elim oldWords z) (.inr ()) :=
      congrFun (scheduled_eval f id back oldWords z) (.inr ())
    rw [hx]
    exact guard z
  · intro hist
    let z := NamedReceipt.word s room hist
    let data := f.eval (Sum.elim oldWords z) ∘ Sum.inl
    have bitsOut : kernel.eval (Sum.elim oldWords z) ∘ Sum.inl = data ∘ back := by
      funext j
      exact congrFun (scheduled_eval f id back oldWords z) (.inl j)
    rw [bitsOut]
    exact directoryAt_reads level hs hv he (dir hist) data (next hist).1

end PackedHistoryCircuit.Normalized.SourceTemplate

end BorderVNP
end Computability
end OAI

end
