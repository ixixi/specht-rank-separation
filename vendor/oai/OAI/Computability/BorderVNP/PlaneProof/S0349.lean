module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0319
public import OAI.Computability.BorderVNP.PlaneProof.S0234
public import OAI.Computability.BorderVNP.PlaneProof.S0339
public import OAI.Computability.BorderVNP.PlaneProof.S0288
public import OAI.Computability.BorderVNP.PlaneProof.S0220
public import OAI.Computability.BorderVNP.PlaneProof.S0278
public import OAI.Computability.BorderVNP.PlaneProof.S0229
public import OAI.Computability.BorderVNP.PlaneProof.S0291
public import OAI.Computability.BorderVNP.PlaneProof.S0340
public import OAI.Computability.BorderVNP.PlaneProof.S0277
public import OAI.Computability.BorderVNP.PlaneProof.S0311
public import OAI.Computability.BorderVNP.PlaneProof.S0300

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSpecializedDenseSiteEpoch

/-! # Cross-field replay on the physical dense site epoch

The reference field determines every sorted cable slot, sample selector and minimizing
terminal motion. Independent input tags and a relation-preserving specialization of
the crossing entries are installed on those same layouts. The summation uses the
execution's own enumeration of dense histories.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseSiteReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing
open PackedHistoryCircuit.Normalized
open scoped Classical BigOperators BorderVNP.Epoch.Cube
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0277 (sameStorage)
attribute [local instance] portFintype

variable {D m d exp : ℕ} [NeZero D] {K E Team Param Gadget P : Type} [Field K] [Field E]
  [Fintype Team] [Fintype Param] [Fintype P] {bits : P → ℕ}
  {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {M : PackedHistoryCircuit.Normalized.SiteMachine S d P bits}
  {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : PackedHistoryCircuit.Normalized.SiteExecution S M input route)

/-- Install independent scalar tags through the equality subdivision of the actual leaf. -/
noncomputable def installed (i : Fin (S.fanIn^S.rounds)) (t : Tracked Team Param Gadget exp (input i).layout) :
    Tracked Team Param Gadget exp (run.flat i).val.pack.layout := by
  let data := run.initialSites i
  let original := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let saved := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact saved.tracked ((original.tracked t).subdivide (data.routes.routes S.radius))

/-- The subdivision preserves the evaluated leaf polynomial, for every external assignment. -/
theorem installed_tensor (i : Fin (S.fanIn^S.rounds)) (t : Tracked Team Param Gadget exp (input i).layout)
    (values : Gadget → E) (x : Ports bits) :
    ((installed run i t).valued values).tensor x = (t.valued values).tensor x := by
  let data := run.initialSites i
  let original := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let saved := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact (saved.tracked_tensor _ values x).trans
    (((original.tracked t).subdivide_tensor (data.routes.routes S.radius) values x).trans
      (original.tracked_tensor t values x))

/-- The public stage sends each edge to the dense rank of its actual stored row number. -/
noncomputable def storage (M : PackedHistoryCircuit.Normalized.SiteMachine S d P bits) : DenseReplay.Saved M.F :=
  fun i c q => by
    change Storage ((M.F.stage i c).result e q).pack.layout (M.F.advance i c q).val.pack.layout
    rw [M.stored i c q]
    exact Storage.dense _ (M.after i c (M.F.stage i c) q).number

variable (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (t : ∀ i, Tracked Team Param Gadget exp (input i).layout)

/-- Tagged specialized summand at the finite ordinal of the true stored and flattened
reference site layout, preserving the same row-major external ports and unary labels. -/
noncomputable def term (j : Fin run.expansion.terms) :
    Tracked (Fin (S.fanIn^S.rounds) × Team) Param Gadget exp (run.expansion.pack j).layout :=
  Replay.publicFlat M.F.system (fun _ a => a.val.pack.layout)
    (DenseReplay.move M.F y hy pos (storage M)) S.rounds le_rfl run.flat
    (fun i => installed run i (t i)) (run.enum j)

/-- Evaluate the actual finite set of stored histories on independent tagged leaves
in the specialization field. No geometric choices are made over that field. -/
theorem sum_terms (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports (fun p : Fin (S.fanIn^S.rounds) × P => bits p.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ j, ((term run y hy pos t j).valued values).tensor x := by
  let leaf := fun i => installed run i (t i)
  refine Eq.trans (Finset.prod_congr rfl fun i _ => (installed_tensor run i (t i) values (fun p => x (i,p))).symm) ?_
  refine (Replay.publicFlat_sum M.F.system (fun _ a => a.val.pack.layout)
    (DenseReplay.move M.F y hy pos (storage M)) values (DenseReplay.move_exact M.F y hy pos (storage M) values lookup)
    S.rounds le_rfl run.flat leaf x).trans ?_
  exact (run.enum.sum_comp (fun q => ((Replay.publicFlat M.F.system (fun _ a => a.val.pack.layout)
    (DenseReplay.move M.F y hy pos (storage M)) S.rounds le_rfl run.flat leaf q).valued values).tensor x)).symm

variable (values : Gadget → E)

/-- Use the original site coordinates on the independently valued leaf. -/
noncomputable def inputRoutes (i : Fin (S.fanIn^S.rounds)) :
    SiteRoutes ((t i).valued values) (Cube D) (S.high d) S.budget :=
  (route i).withTables ((t i).valued values).table

/-- Use the reference minimizing motion and actual stored endpoint addresses on the
specialized output. Only the scalar tables have been installed from the specialization. -/
noncomputable def outputRoutes (j : Fin run.expansion.terms) :
    SiteRoutes ((term run y hy pos t j).valued values) (Cube D) (d+1) S.budget :=
  (run.expansion.routes j).withTables ((term run y hy pos t j).valued values).table

/-- Width and spatial concentration are measured on the same true terminal routes. -/
theorem output_measurements (j : Fin run.expansion.terms) :
    let r := outputRoutes run y hy pos t values j
    let shadow := M.F.terminal run.flat (run.enum j)
    r.nonlocalWidth = (run.expansion.routes j).nonlocalWidth ∧
      r.incidenceConcentration = (run.expansion.routes j).incidenceConcentration ∧
      r.nonlocalWidth ≤ S.finalWidth*shadow.length ∧ r.incidenceConcentration ≤ S.finalConcentration*shadow.concentration :=
  ⟨rfl,rfl,(run.out (run.enum j)).width_le,(run.out (run.enum j)).concentration_le⟩

/-- The reference potential inequality applies without changing the density order,
calibrated saving, selected motion or the absolute epoch level. -/
theorem potential_bound (j : Fin run.expansion.terms) :
    (outputRoutes run y hy pos t values j).potential S.weight / (S.fanIn:ℝ)^S.rounds ≤
      maximumLeaf S.positiveFanIn id (fun i => (inputRoutes (route := route) t values i).potential S.weight)/2 +
        S.error*Fintype.card (Cube D → Deck (S.high d+1)) := run.expansion.bound j

/-- Both sparse and expanded input record fields obey the same calibrated bound on
the identical output enumeration and physical row order. -/
theorem records_bound (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (cap : ℕ)
    (hm : ∀ i u, localRecords ((t i).valued values).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((inputRoutes (route := route) t values i).origin v) = u) ≤ cap) :
    ∀ (j : Fin run.expansion.terms) u,
      1+localRecords ((term run y hy pos t j).valued values).layout ex
        (run.expansionRecords fields j).prior (run.expansionRecords fields j).payload
        (fun v => reduceMove (d+1) ((outputRoutes run y hy pos t values j).origin v) = u) ≤
        S.recordFactor*(1+cap) :=
  run.expansionRecords_bound fields ex cap hm

end Diagonal.CellEntries.DenseSiteReplay

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDenseFactory

/-! # Public packing factory for the actual sorted cable directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs.Factory

open Crossing Cover Epoch Epoch.Round Shortening
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}

namespace Dense



variable (S : PackedHistoryCircuit.Normalized.SiteSchedule e)

/-- The level-specific sorted machine precedes each child tuple. Its run
keeps the actual directory, histograms and attained minimizing terminal move. -/
structure Programs where
  /-- Fixed public schedule with its true sorted rows and finite stage choices. -/
  machine : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ),
    PackedHistoryCircuit.Normalized.SiteMachine S d P bits
  /-- Same public machine evaluated at each legal child tuple. -/
  run : ∀ d (hd : d ≥ S.floor) (P : Type) [Fintype P] (bits : P → ℕ)
    (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget),
    PackedHistoryCircuit.Normalized.SiteExecution S (machine d hd P bits) input route

/-- The public program can use the specified row requests and selections
from the compiler. Subsequent quantitative and tagged proofs work on those
actual machines and their selected executions. -/
theorem exists_programs
    (cert : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ),
      S.HasPrograms d P bits ∧ ∀ M : PackedHistoryCircuit.Normalized.SiteMachine S d P bits, S.RunsInputs M)
    (before : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ), S.InputRows d P bits)
    (after : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ), S.OutputRows d P bits)
    (sel : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ), S.Selections d P bits) :
    ∃ U : Programs S, ∀ d hd P (fp : Fintype P) bits,
      (@U.machine d hd P fp bits).before = @before d hd P fp bits ∧
      (@U.machine d hd P fp bits).after = @after d hd P fp bits ∧
      (@U.machine d hd P fp bits).select = @sel d hd P fp bits := by
  let choose := fun d hd P (fp : Fintype P) bits =>
    (@cert d hd P fp bits).1.2 (@before d hd P fp bits) (@after d hd P fp bits) (@sel d hd P fp bits)
  let U : Programs S := ⟨fun d hd P fp bits => (choose d hd P fp bits).choose,
    fun d hd P fp bits input route =>
      (PackedHistoryCircuit.Normalized.SiteSchedule.RunsInputs.exists_run S
        ((@cert d hd P fp bits).2 _) input route).some⟩
  exact ⟨U,fun d hd P fp bits => (choose d hd P fp bits).choose_spec⟩

end Dense

/-- Physical outer factory using the real normalized histogram expansion.
No change of scalar field or replacement of the sorted cable order occurs. -/
noncomputable def ofDenseSchedule {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    (program : Dense.Programs S) : Factory D K where
  L := S.budget
  hL := S.budget_pos
  generators := S.generators
  stages := S.rounds
  stages_pos := S.rounds_pos
  k := S.fanIn
  k_two := S.fanIn_two
  drop := S.drop
  floor := S.floor
  weight := S.weight
  weight_pos := S.weight_pos
  E := S.error
  E_pos := S.error_pos
  choose d hd _ _ _ input route := (program.run d hd _ _ input route).expansion

end Packing.PhysicalEpochs.Factory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportHeaderRun

/-! # Native reads of the six-word cell and bottom-bundle headers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA Packing.BottomReports

/-- The invariant frame-wide operands of the two nested scans. -/
def ReportLayout.stable (l : ReportLayout) (r : Reg → ℕ) : Prop :=
  r 2=l.control ∧ r 3=l.bundleTable ∧ r 9=l.parameters ∧ r 10=l.gadgets ∧
  r 11=l.countWidth ∧ r 12=l.zeroAddr ∧ r 17=l.fieldWidth ∧ r 23=l.fieldWidth+l.bodyCap

/-- The four output cursors at the beginning of a cell or bundle. -/
def ReportCursor.loaded (q : ReportCursor) (r : Reg → ℕ) : Prop :=
  r 20=q.packed ∧ r 30=q.descriptors ∧ r 31=q.refs ∧ r 32=q.prior

/-- The independently populated common directory and sparse-writer control scalars. -/
def ReportLayout.seed (l : ReportLayout) (q : ReportCursor) (owned : ℕ) (m : ℕ → ℕ) : Prop :=
  m (l.frame+92)=l.control ∧ m (l.frame+90)=owned ∧ m (l.frame+95)=l.parameters ∧
  m (l.frame+81)=l.zeroAddr ∧ m (l.frame+44)=q.descriptors ∧
  m (l.control+17)=l.headers ∧ m (l.control+19)=l.bundleTable ∧
  m (l.control+22)=l.countWidth ∧ m (l.control+23)=l.fieldWidth ∧ m (l.control+24)=l.bodyCap ∧
  m (l.control+25)=q.packed ∧ m (l.control+26)=q.refs ∧ m (l.control+27)=l.gadgets

/-- The compact header traversal starts with zero prior cell operands. -/
theorem prepareSetup_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (l : ReportLayout) (q : ReportCursor) (owned : ℕ) (fp : (pub 0).val=l.frame)
    (zero : q.prior=0) (seed : l.seed q owned (readings m))
    (frame : l.frame+95<2^w) (ctl : l.control+27<2^w) (data : l.headers+6*owned<2^w)
    (raw : l.fieldWidth+l.bodyCap<2^w) :
    ∃ es t, Runs pub mac prepareSetup s m es t m ∧ traceCost es ≤ prepareSetup.slots ∧
      l.stable (readings t) ∧ q.loaded (readings t) ∧
      (t 0).val=l.headers ∧ (t 1).val=l.headers+6*owned := by
  obtain ⟨ctrl,num,pars,zaddr,desc,heads,bundles,hc,field,body,packed,refs,u⟩ := seed
  simp only [readings] at ctrl num pars zaddr desc heads bundles hc field body packed refs u
  have safe : prepareSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [prepareSetup,readControl,readFrame,Code.block,Code.safeReadOnly,
      Code.evalNat,Function.update,addressOpFits,addressOp,readings,fp,ctrl,num,heads,field,body]
    omega
  obtain ⟨es,t,r,cost,eq⟩ := prepareSetup.runReadOnly pub mac m s safe
  refine ⟨es,t,r,cost,?_⟩
  change l.stable (readings t) ∧ q.loaded (readings t) ∧ readings t 0=_ ∧ readings t 1=_
  rw [eq]
  simp (config := {decide := true}) [prepareSetup,readControl,readFrame,Code.block,Code.evalNat,
    Function.update,addressOp,readings,fp,ctrl,num,pars,zaddr,desc,heads,bundles,hc,field,body,packed,
    refs,u,ReportLayout.stable,ReportCursor.loaded,zero,Nat.mul_comm 6]

/-- Local cursors immediately after reading the genuine owned header. -/
def ReportCell.entered {l : ReportLayout} (c : ReportCell l) (p : ℕ) (r : Reg → ℕ) : Prop :=
  r 0=p+6 ∧ r 7=c.number ∧ r 4=c.external+c.supplied ∧ r 15=c.privateWires ∧
  r 5=l.bundleTable+6*c.first ∧ r 6=l.bundleTable+6*(c.first+c.bundles.length) ∧
  r 22=c.external+c.supplied ∧ r 24=c.privateWires+c.supplied+l.gadgets*l.countWidth ∧
  r 8=l.supplement+c.number*l.supplementStride ∧ r 28=l.supplement+c.number*l.supplementStride ∧
  r 29=0 ∧ r 21=0

/-- All header arithmetic and native array cursors fit in this cell. -/
def ReportCell.headerFits {l : ReportLayout} (c : ReportCell l) (p w : ℕ) : Prop :=
  l.control+13<2^w ∧ p+6<2^w ∧ c.external+c.supplied<2^w ∧
  c.privateWires+c.supplied+l.gadgets*l.countWidth<2^w ∧
  l.bundleTable+6*(c.first+c.bundles.length)<2^w ∧ l.supplement+c.number*l.supplementStride<2^w

/-- Reading the actual compact row, without consulting the later typed task's extent,
provides the canonical private and external addresses for its own supplement. -/
theorem enterCell_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (l : ReportLayout) (c : ReportCell l) (p : ℕ)
    (hp : (s 0).val=p) (hs : l.stable (readings s)) (fit : c.headerFits p w)
    (supp : (m (l.control+12)).val=l.supplement) (stride : (m (l.control+13)).val=l.supplementStride)
    (row : CellPacket.WordsAt (readings m) p c.headerWords) :
    ∃ es t, Runs pub mac enterCell s m es t m ∧ traceCost es ≤ enterCell.slots ∧ c.entered p (readings t) := by
  obtain ⟨ctl,btable,_,u,Hc,_,_,_⟩ := hs
  simp only [readings] at ctl btable u Hc
  obtain ⟨hctl,hend,hext,hprivate,hpast,hsupp⟩ := fit
  have r0 := row ⟨0,by simp [ReportCell.headerWords]⟩
  have r1 := row ⟨1,by simp [ReportCell.headerWords]⟩
  have r2 := row ⟨2,by simp [ReportCell.headerWords]⟩
  have r3 := row ⟨3,by simp [ReportCell.headerWords]⟩
  have r4 := row ⟨4,by simp [ReportCell.headerWords]⟩
  have r5 := row ⟨5,by simp [ReportCell.headerWords]⟩
  simp [ReportCell.headerWords,readings] at r0 r1 r2 r3 r4 r5
  have hw : w≠0 := by rintro rfl; simp at hend
  have safe : enterCell.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [enterCell,consume,readControl,Code.block,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,addressOp,readings,hp,ctl,btable,u,Hc,r0,r1,r2,r3,r4,r5,supp,stride,hw,
      Nat.add_assoc,Nat.mul_comm _ 6]
    omega
  obtain ⟨es,t,r,cost,eq⟩ := enterCell.runReadOnly pub mac m s safe
  refine ⟨es,t,r,cost,?_⟩
  rw [eq]
  simp (config := {decide := true}) [ReportCell.entered,enterCell,consume,readControl,Code.block,Code.evalNat,
    Function.update,addressOp,readings,hp,ctl,btable,u,Hc,r0,r1,r2,r3,r4,r5,supp,stride,Nat.add_assoc,
    Nat.mul_comm _ 6]

/-- The public six-word bundle row supplies exactly the addresses and dimensions used by the
private row writer. Its sidecar is at the fixed offset from the *delivered* site address. -/
theorem enterBundle_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (b : BundleHeader) (p skip : ℕ) (hp : (s 5).val=p) (hs : (s 23).val=skip)
    (hend : p+6<2^w) (hraw : b.siteSlot+skip<2^w) (row : CellPacket.WordsAt (readings m) p b.words) :
    ∃ es t, Runs pub mac enterBundle s m es t m ∧ traceCost es ≤ enterBundle.slots ∧
      (t 5).val=p+6 ∧ (t 16).val=b.siteSlot+skip ∧ (t 21).val=b.copies ∧
      (t 25).val=b.boxBase ∧ (t 26).val=b.stride ∧ (t 27).val=b.cap ∧ (t 19).val=b.orig := by
  have r0 := row ⟨0,by simp [BundleHeader.words]⟩
  have r1 := row ⟨1,by simp [BundleHeader.words]⟩
  have r2 := row ⟨2,by simp [BundleHeader.words]⟩
  have r3 := row ⟨3,by simp [BundleHeader.words]⟩
  have r4 := row ⟨4,by simp [BundleHeader.words]⟩
  have r5 := row ⟨5,by simp [BundleHeader.words]⟩
  simp [BundleHeader.words,readings] at r0 r1 r2 r3 r4 r5
  have hw : w≠0 := by rintro rfl; simp at hend
  have safe : enterBundle.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [enterBundle,consume,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
      readings,hw,hp,hs,r0,Nat.add_assoc]; omega
  obtain ⟨es,t,r,cost,eq⟩ := enterBundle.runReadOnly pub mac m s safe
  refine ⟨es,t,r,cost,?_⟩
  change readings t 5=_ ∧ readings t 16=_ ∧ readings t 21=_ ∧ readings t 25=_ ∧
    readings t 26=_ ∧ readings t 27=_ ∧ readings t 19=_
  rw [eq]
  simp (config := {decide := true}) [enterBundle,consume,Code.block,Code.evalNat,Function.update,
    addressOp,readings,hp,hs,r0,r1,r2,r3,r4,r5,Nat.add_assoc]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorBatch

/-! # Replacing the live external pointer in the seven-word typed call rows

The original logical cell bank and its report tail stay at their physical
addresses. The scanner reads the compact cell and span directories, encodes
only the true live data at the reserved compressed address, and publishes the
two fields consumed by the subsequent typed initializer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellPacketEncode

/-- Absolute pointers of the real compact task table and the sparse argument arenas. -/
structure Layout where
  /-- Base address of the team frame. -/
  frame : ℕ
  /-- Address of the extended geometry control header. -/
  control : ℕ
  /-- Number of compact rows owned by the team. -/
  count : ℕ
  /-- Address of the seven-word task array. -/
  tasks : ℕ
  /-- Address of the six-word owned-cell metadata. -/
  six : ℕ
  /-- Start of the per-cell fragment offset and count pairs. -/
  pairs : ℕ
  /-- Start of the stable fragment descriptor triples. -/
  triples : ℕ
  /-- Start of the reserved compressed external buffers. -/
  compact : ℕ
  /-- Reserved external-buffer words per global cell. -/
  stride : ℕ
  /-- Address of the used external lengths indexed by global cell. -/
  counts : ℕ

/-- The global host ordinal, dense bank and owned section of one typed row. -/
structure Owned where
  /-- Global cell ordinal in the full call directory. -/
  global : ℕ
  /-- Address of its logical supplied bank in team memory. -/
  dense : ℕ
  /-- Index of its first live fragment in the bucket. -/
  first : ℕ
  /-- Live fragment and report data for this cell. -/
  field : Field

/-- The original typed row and six-word header name the same supplied region. -/
structure Owned.Stored (o : Owned) (l : Layout) (i : ℕ) (m : ℕ → ℕ) : Prop where
  number : m (l.six+6*i)=o.global
  width : m (l.six+6*i+2)=o.field.width
  base : m (l.tasks+7*i+2)=o.dense
  size : m (l.tasks+7*i+3)=o.field.width+o.field.tail.length
  start : m (l.pairs+2*o.global)=o.first
  length : m (l.pairs+2*o.global+1)=o.field.spans.length

/-- The finite set of scalar addresses used by the batch row loader. -/
def Owned.addresses (o : Owned) (l : Layout) (i : ℕ) :=
  [l.six+6*i,l.six+6*i+2,l.tasks+7*i+2,l.tasks+7*i+3,l.pairs+2*o.global,l.pairs+2*o.global+1]

/-- Actual compressed field address in this team's workspace. -/
def Owned.dest (o : Owned) (l : Layout) := l.compact+o.global*l.stride

/-- Logical source intervals and staging destinations all lie in machine address space. -/
structure Owned.Fits (o : Owned) (l : Layout) (i w : ℕ) : Prop where
  constants : 7 < 2^w
  header : l.six+6*i+2 < 2^w
  task : l.tasks+7*i+3 < 2^w
  pair : l.pairs+2*o.global+1 < 2^w
  triples : l.triples+3*(o.first+o.field.spans.length) < 2^w
  tail : o.dense+o.field.width+o.field.tail.length < 2^w
  output : o.dest l+o.field.bytes.length < 2^w
  counter : l.counts+o.global < 2^w
  advance : i+1 < 2^w

/-- Numeric memory image of one native compression and publication. -/
def Owned.image (o : Owned) (l : Layout) (i : ℕ) (m : ℕ → ℕ) :=
  let z := putDigits m (o.dest l) o.field.bytes
  let z := Function.update z (l.tasks+7*i+2) (o.dest l)
  let z := Function.update z (l.tasks+7*i+3) o.field.bytes.length
  Function.update z (l.counts+o.global) o.field.bytes.length

/-- Read an indirect sparse arena control word; register 61 retains the actual header. -/
private def controlWord (r : Reg) (offset : Word 8) :=
  Code.block [.constant 63 offset,.binary .add 62 61 63,.load r 62]

/-- Load the ordinary owned-task and six-word bases, bucket starts and reserved
compressed output. The task loop only iterates over physically owned cells. -/
def setup : Code := .block [
  readFrame 40 62 63 90,readFrame 41 62 63 89,readFrame 61 62 63 92,
  controlWord 42 17,controlWord 43 31,controlWord 44 32,controlWord 45 34,
  controlWord 46 35,controlWord 47 36,.constant 48 0,.constant 53 1]

/-- Set the single-cell writer's six input registers from the actual table words. -/
def readOwned : Code := .block [
  .constant 54 6,.binary .mul 54 48 54,.binary .add 54 42 54,.load 50 54,
  .constant 55 2,.binary .add 54 54 55,.load 23 54,
  .constant 54 7,.binary .mul 54 48 54,.binary .add 49 41 54,
  .binary .add 49 49 55,.load 24 49,.binary .add 54 49 53,.load 25 54,
  .binary .add 24 24 23,.binary .sub 25 25 23,
  .binary .mul 54 50 55,.binary .add 54 43 54,.load 56 54,.binary .add 54 54 53,.load 57 54,
  .constant 55 3,.binary .mul 21 56 55,.binary .add 21 44 21,.binary .mul 22 57 55,.binary .add 22 21 22,
  .binary .mul 51 50 46,.binary .add 51 45 51,.copy 20 51,.binary .add 52 47 50]

/-- Publish the encoded external base and length in the original typed row,
plus the actual used length at the sparse-arena count word. -/
def publish : Code := .block [.binary .sub 54 20 51,.store 49 51,.binary .add 49 49 53,
  .store 49 54,.store 52 54,.binary .add 48 48 53]

/-- Compress one genuine cell and advance the compact task row. -/
def step : Code := .seq readOwned (.seq Native.write publish)

/-- The fixed native sparse exterior stage. Invoke it after the supplemental
descriptor prepass and immediately before the true typed initializer. -/
def prepare : Code := .seq setup (.whileLt 48 40 step)

/-- No private choices or premature halts occur in the sparse serialization stage. -/
theorem ordinary : prepare.deterministic=true ∧ prepare.withoutAccept=true := by decide

/-- Registers held across the scan and each invocation of the private-burst writer. -/
def Layout.Ready (l : Layout) (i : ℕ) (s : Reg → ℕ) : Prop :=
  s 40=l.count ∧ s 41=l.tasks ∧ s 42=l.six ∧ s 43=l.pairs ∧ s 44=l.triples ∧ s 45=l.compact ∧
  s 46=l.stride ∧ s 47=l.counts ∧ s 48=i ∧ s 53=1

/-- Live native operands on entry to the RLE writer, including registers retained
for subsequent publication into the current typed row. -/
def Owned.Ready (o : Owned) (l : Layout) (i : ℕ) (s : Reg → ℕ) : Prop :=
  l.Ready i s ∧ s 21=l.triples+3*o.first ∧ s 22=l.triples+3*(o.first+o.field.spans.length) ∧
  s 23=o.field.width ∧ s 24=o.dense+o.field.width ∧ s 25=o.field.tail.length ∧ s 20=o.dest l ∧
  s 49=l.tasks+7*i+2 ∧ s 51=o.dest l ∧ s 52=l.counts+o.global

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryNormalizedMachine

/-! # Exact profile transcripts of repeated enriched site epochs

Every node runs the fixed circuit for its outer level on the actual arrays
of its children. Accepted words name precisely the dependent histories of
this machine and preserve its complete returned state, including padding.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
    [∀ t, Fintype (W t)] (deep : S.floor+1+S.drop*T ≤ start)
    (good : ∀ t, State S start P bits shape W t → Prop)
    (V : ℕ → ℕ → Type) [∀ t i, Fintype (V t i)] (w : ℕ → ℕ → ℕ)

/-- The fixed public node program and its compiled physical frames at each
active outer depth, before the child states or their histograms are chosen. -/
abbrev Machine := ∀ t (ht : t<T), Epoch deep ht good (V t) (w t)

namespace Machine

variable {deep good V w} (M : Machine deep good V w)

/-- The exact native finite branching system, including the actual returned arrays. -/
noncomputable def system : System (fan S) T (Admissible good) :=
  ⟨fun t ht c => (M t ht).choice c⟩

/-- The same choice as an epoch family for the repeated physical pack history. -/
noncomputable def epoch (t : ℕ) (c : Fin (fan S) → Admissible good t) : ProfileSum (Admissible good (t+1)) :=
  if ht : t<T then (M t ht).choice c else ⟨Empty,inferInstance,Empty.elim⟩

/-- The two outer-history presentations use the same native local enumeration. -/
theorem system_eq : M.system = outerSystem T M.epoch := by
  unfold system outerSystem
  congr 1
  funext t ht c
  rw [epoch,dite_eq_left ht]

/-- Fixed guess pins of one full inner count tree at each outer node. -/
abbrev Guess (S : SiteSchedule e) (start : ℕ) (w : ℕ → ℕ → ℕ) (t : ℕ) :=
  Slot S.fanIn (Count S start t (w t)) S.rounds

/-- Encode each native outer choice by the canonical inner histogram count fields. -/
noncomputable def codec : Codec M.system (Guess S start w) where
  word t ht c := ((M t ht).run c).word (M t ht).room
  injective t ht c := ((M t ht).run c).word_injective (M t ht).room

/-- One copy of each level's actual subdivision, inner traversal and terminal placement. -/
noncomputable def steps : Steps (fan S) T W (Guess S start w) :=
  fun t ht => wrappedEpoch (M t ht).pre (M t ht).step (M t ht).post

/-- Every represented outer state carries exactly the complete bit vector produced at that node. -/
def represents : Represents (Admissible good) W := fun _ z a => z = a.val.words

/-- Each accepted outer word returns the actual post-frame assignment on the
enriched terminal state of that same physical branch. -/
theorem correct : LocalCorrect (A := Admissible good) (W := W) (G := Guess S start w)
    (k := fan S) (b := T) (S := M.system) M.codec (represents (good := good)) M.steps := by
  constructor
  · intro t ht c y g hy
    have h : y = fun i => (c i).val.words := funext hy
    subst y
    let E := M t ht
    change (wrappedEpoch E.pre E.step E.post).eval (Sum.elim (childWords c) g) (.inr ()) = true ↔
      ∃ q, g = (E.run c).word E.room q
    rw [wrappedEpoch_flag]
    exact (flatEpoch_correct (G := Count S start t (w t)) (W := V t) (E.F.codec E.room)
      (fun j z a => z = E.pins j a) E.step E.checked (E.run c).flat
      (fun i j => E.pre.eval (childWords c) (i,j)) (E.initial c) g).1
  · intro t ht c y g q hy hg
    have h : y = fun i => (c i).val.words := funext hy
    subst y
    let E := M t ht
    change g = (E.run c).word E.room q at hg
    change (fun j => (wrappedEpoch E.pre E.step E.post).eval (Sum.elim (childWords c) g) (.inl j)) =
      E.post.eval (Sum.elim (childWords c) (E.pins S.rounds ((E.run c).root q)))
    have hroot := (flatEpoch_correct (G := Count S start t (w t)) (W := V t) (E.F.codec E.room)
      (fun j z a => z = E.pins j a) E.step E.checked (E.run c).flat
      (fun i j => E.pre.eval (childWords c) (i,j)) (E.initial c) g).2 q hg
    exact (wrappedEpoch_state E.pre E.step E.post (childWords c) g).trans
      (congrArg (fun z => E.post.eval (Sum.elim (childWords c) z)) hroot)

/-- The checked native choice system preserves every external tensor entry at each level. -/
theorem exact : M.system.Exact (fun _ a => a.val.pack) :=
  fun t ht c x => (M t ht).epochTensor c x

/-- All genuine profiles on arbitrary inputs reproduce their full parallel
tensor, flattened back onto the row-major exterior port names. -/
theorem flat_tensor (n : ℕ) (hn : n ≤ T) (flat : Fin ((fan S)^n) → Admissible good 0)
    (x : Ports (fun z : Fin ((fan S)^n) × P => bits z.2)) :
    (parallelPacks (fun i => (flat i).val.pack)).tensor x =
      ∑ q, (flattenPack n ((state (S := M.system) n hn (leavesEquiv (fan S) _ n flat) q).val.pack)).tensor x :=
  M.system.tensor_flatHistories (fun _ a => a.val.pack) M.exact n hn flat x

omit [Fintype P] [∀ t, Fintype (W t)] in
private theorem flat_repeat (a : Admissible good 0) (n : ℕ) :
    leavesEquiv (fan S) _ n (fun _ => a) = repeatLeaf (fan S) a n := by
  induction n with
  | zero => rfl
  | succ n ih => exact funext fun _ => ih

/-- The public packing history on repeated bottom inputs has the same physical
tensor sum on its exact native terminals, with every branch multiplicity. -/
theorem repeated_tensor (bottom : Admissible good 0) (n : ℕ) (hn : n ≤ T)
    (x : Ports (fun z : Fin ((fan S)^n) × P => bits z.2)) :
    (parallelPacks (fun _ : Fin ((fan S)^n) => bottom.val.pack)).tensor x =
      ∑ q, (flattenPack n ((packHistory bottom M.epoch n).term q).val.pack).tensor x := by
  have h := M.flat_tensor n hn (fun _ => bottom) x
  rw [flat_repeat bottom n,M.system_eq] at h
  let E := outerEquiv bottom M.epoch n hn
  let f (q : (packHistory bottom M.epoch n).Index) :=
    (flattenPack n ((packHistory bottom M.epoch n).term q).val.pack).tensor x
  apply h.trans
  exact (Finset.sum_congr rfl (fun q _ => congrArg (fun a : Admissible good n => (flattenPack n a.val.pack).tensor x)
    (outerEquiv_state bottom M.epoch n hn q).symm)).trans (E.sum_comp f)

end Machine
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryNamedReceipt

/-! # Installing the genuinely selected public pass on its assigned child states

The child's stored directory, exact pin assignment and measured tensor are
read together. One execution of the selector fixes the labels, samples and
sorted input before any histogram word. For each attained histogram the
saved dense physical pack and the actual kernel output satisfy the next
directory and catalog contracts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.NamedReceipt

open Cover Cover.Frame Cover.AddressCircuit Crossing Packing Shortening StaticRows CombiningStep
open Epoch Catalog PreparedBins PublicDenseReceipt PublicSegments PublicParallel PublicDirectory
open PublicRelative ParseBatchSort BankCircuit VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)
    {lev d k V E seeds w : ℕ} {Data P : Type} [Fintype Data] {bits : P → ℕ} {Extra : Type*}

/-- All named predecessor data of the selected kernel, including its immutable local payload. -/
abbrev Child := NamedState D P bits K (lev+2*src.word) V E (Fin E ⊕ Raw Data V E w w) Extra

/-- Raw boolean coordinates of the canonical histogram for the sorted physical stage. -/
noncomputable def word {I Bin : Type} [Fintype I] [Fintype Bin] {level old : ℕ}
    {child : Fin k → PlacedPack D P bits K I old} (stage : Stage m Bin level child)
    (room : ∀ a, stage.matched a < 2^w) (hist : stage.Index e) :
    Words ((I → Deck (level+1)) × Bin) e.count w → Bool :=
  let raw := ((branches e stage.matched room).symm hist).val
  fun z => raw z.1 z.2.1 z.2.2

/-- The selected histogram is recovered at every physical seed and term. -/
theorem word_value {I Bin : Type} [Fintype I] [Fintype Bin] {level old : ℕ}
    {child : Fin k → PlacedPack D P bits K I old} (stage : Stage m Bin level child)
    (room : ∀ a, stage.matched a < 2^w) (hist : stage.Index e) (a : (I → Deck (level+1)) × Bin) (t : Fin e.count) :
    (hist a).val t = value (fun j => word stage room hist (a,t,j)) := by
  let E := branches e stage.matched room
  let g := E.symm hist
  have hv := branches_count e stage.matched room g a t
  change (E g a).val t = _ at hv
  rw [show E g = hist from E.apply_symm_apply hist] at hv
  exact hv

omit [Field K] in
/-- Uniform room for the matched-size words at any installed physical step,
derived from the true expanded cable widths of its input children. -/
theorem room_of_total {I Bin : Type} [Fintype I] [Fintype Bin] {level old : ℕ}
    {child : Fin k → PlacedPack D P bits K I old} (stage : Stage m Bin level child)
    (hm : 0 < m) (W : ℕ) (widths : ∀ i, (∑ z, (child i).pack.layout.width z) ≤ W)
    (fits : k*W < 2^w) : ∀ a, stage.matched a < 2^w := by
  have total : (∑ c, (Normalized.raw child).layout.width c) ≤ k*W := by
    change (∑ c : Σ i, (child i).pack.layout.Edge, (child c.1).pack.layout.width c.2) ≤ _
    rw [Fintype.sum_sigma]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => widths i)
  intro a
  rw [Stage.matched_eq]
  apply (blocks_le_donor _ _ _ hm a).trans_lt
  rw [SeedIntervals.count_eq_sum]
  apply lt_of_le_of_lt _ (total.trans_lt fits)
  exact Finset.sum_le_sum fun z _ => by split <;> first | exact le_rfl | exact Nat.zero_le _

set_option maxHeartbeats 1500000 in
/-- Choose the certified stage at one fixed array of named inputs. The returned
flag and next directory work for all guesses at those very inputs, and each saved
state uses the actual output words. The closure and stage receipts refer to this
same chosen crossing, with the sparse row IDs of the actual child states. -/
theorem install_at_named (hm : 0 < m) (level : lev+1=d+2*src.word) (hk : 0<k)
    (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    (child : Fin k → Child (src := src) (P := P) (bits := bits) (Data := Data)
      (lev := lev) (V := V) (E := E) (w := w) (Extra := Extra))
    (f : Frame ((Fin k × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (PublicDenseReceipt.Seed src.bins lev) e.count w)
      (PublicDenseReceipt.Result src.bins e d src.word k V E seeds w))
    (read : NodeReads src level hk seed (fun i => (child i).placed) (fun i => (child i).names.sites)
      (fun i => (child i).names.cables) (fun i => (child i).names.dummy) (fun z => (child z.1).words z.2) f)
    (W : ℕ) (widths : ∀ i, (∑ z, (child i).placed.pack.layout.width z) ≤ W) (fits : k*W < 2^w) :
    let input := fun i => (child i).placed
    let oldWords := fun z : Fin k × (Fin E ⊕ Raw Data V E w w) => (child z.1).words z.2
    let slot := parallelName (fun i => (child i).names.cables)
    ∃ (sel : src.SelectionAt (d := lev) rfl input hk) (stage : Stage m src.bins.Bin lev input)
      (names : ∀ hist : stage.Index e, Directory (stage.result e hist)
        (siteCapacity e (k*V) seeds) (edgeCapacity e (k*E) seeds)),
      src.ReceiptAt rfl input hk sel ⟨k*E,slot⟩ stage ∧
      (∀ hist, (names hist).sites = siteRows e stage.input (parallelName fun i => (child i).names.sites)
        ((seedLevel level).trans seed).toEmbedding) ∧
      (∀ hist z, ((names hist).cables z).val = stage.cableNumber e ((seedLevel level).trans seed).toEmbedding hist z) ∧
      ∃ room : ∀ a, stage.matched a < 2^w,
        (∀ z, f.eval (Sum.elim oldWords z) (.inr ()) = true ↔ Accepted e stage.matched (fun a t j => z (a,t,j))) ∧
        ∀ hist : stage.Index e,
          let dir := names hist
          let bits' := f.eval (Sum.elim oldWords (word stage room hist)) ∘ Sum.inl
          dir.dense.Reads (src.bins.successorSites src.word e)
            (segmentField (factorEnum D) (src.bins.successorSites src.word e) level) bits' ∧
          PlacedAt (src.bins.successorSites src.word e) h ((stage.result e hist).dense dir.cables) := by
  intro input oldWords slot
  obtain ⟨L,ω,g,dev,⟨R⟩,run⟩ := read
  let stage := src.bins.densePlacedStep input L ω slot g
  let id := (seedLevel level).trans seed
  let dummy := nextDummy e (Normalized.raw input) slot (parallelDummy fun i => (child i).names.dummy) id
  let dir := stage.directory e (parallelName fun i => (child i).names.sites) id.toEmbedding dummy
  let sel : src.Selection input hk := ⟨L,ω,dev⟩
  let room := room_of_total stage hm W widths fits
  refine ⟨sel,stage,dir,⟨R⟩,fun _ => rfl,fun _ _ => rfl,room,fun z => (run z).1,?_⟩
  intro hist
  exact ⟨(run (word stage room hist)).2 hist (word_value stage room hist),
    (R.closure hist).dense (dir hist).cables⟩

set_option maxHeartbeats 1500000 in
/-- The selected histogram guard and saved geometric state on the literal predecessor pins. -/
theorem install_at (hm : 0 < m) (level : lev+1=d+2*src.word) (hk : 0<k)
    (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    (child : Fin k → Child (src := src) (P := P) (bits := bits) (Data := Data)
      (lev := lev) (V := V) (E := E) (w := w) (Extra := Extra))
    (f : Frame ((Fin k × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (PublicDenseReceipt.Seed src.bins lev) e.count w)
      (PublicDenseReceipt.Result src.bins e d src.word k V E seeds w))
    (read : NodeReads src level hk seed (fun i => (child i).placed) (fun i => (child i).names.sites)
      (fun i => (child i).names.cables) (fun i => (child i).names.dummy) (fun z => (child z.1).words z.2) f)
    (W : ℕ) (widths : ∀ i, (∑ z, (child i).placed.pack.layout.width z) ≤ W) (fits : k*W < 2^w) :
    let input := fun i => (child i).placed
    let oldWords := fun z : Fin k × (Fin E ⊕ Raw Data V E w w) => (child z.1).words z.2
    let slot := parallelName (fun i => (child i).names.cables)
    ∃ (sel : src.SelectionAt (d := lev) rfl input hk) (stage : Stage m src.bins.Bin lev input)
      (names : ∀ hist : stage.Index e, Directory (stage.result e hist)
        (siteCapacity e (k*V) seeds) (edgeCapacity e (k*E) seeds)),
      src.ReceiptAt rfl input hk sel ⟨k*E,slot⟩ stage ∧
      ∃ room : ∀ a, stage.matched a < 2^w,
        (∀ z, f.eval (Sum.elim oldWords z) (.inr ()) = true ↔ Accepted e stage.matched (fun a t j => z (a,t,j))) ∧
        ∀ hist : stage.Index e,
          let dir := names hist
          let bits' := f.eval (Sum.elim oldWords (word stage room hist)) ∘ Sum.inl
          dir.dense.Reads (src.bins.successorSites src.word e)
            (segmentField (factorEnum D) (src.bins.successorSites src.word e) level) bits' ∧
          PlacedAt (src.bins.successorSites src.word e) h ((stage.result e hist).dense dir.cables) := by
  obtain ⟨sel,stage,names,receipt,_,_,rest⟩ := install_at_named src hm level hk seed child f read W widths fits
  exact ⟨sel,stage,names,receipt,rest⟩

end PackedHistoryCircuit.Normalized.NamedReceipt

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSelectedNodeCost

/-!
# Size of a selected combining node

The selector, the dense successor directory, the conjunction of child flags,
and every physical histogram input fit one linear row-count factor times a
polynomial in the address length. The coefficients depend on the prepared
stage and on the permitted polynomial payload width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SelectedNodeCost

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Shortening Catalog StaticRows
open PreparedBins Framed PublicSegments PublicRelative PublicPopulation PublicParallel
open Packing DirectoryCircuit PublicDirectory BankCircuit VPVNP.VerifierNetwork PublicDenseReceipt
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

/-- The exact post-selection summand in the gate bound of `selectedReceipt_frames`. -/
def backend (bins bank q n C p F s k V E seeds d l : ℕ) : ℕ :=
  (1 + k*E*(C*(d+1)^p) + k*E*Nat.clog 2 bins*(2*bins+1) + 1) +
    seeds*(bank + 90*q*(d+2*n+1)) + (k*V+k*E+seeds+1)*F*l^s

private theorem lane {r R L p e x b : ℕ} (c : ℕ) (hr : r ≤ R) (hL : 1 ≤ L)
    (hx : x ≤ b*L) (hp : p ≤ e) :
    r*c*x^p ≤ (R*L^e)*(c*b^p) := by
  calc
    _ ≤ R*c*(b*L)^p := Nat.mul_le_mul (Nat.mul_le_mul_right _ hr) (Nat.pow_le_pow_left hx _)
    _ = (R*L^p)*(c*b^p) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL hp))

/-- The front-end bound and the actual directory callback yield one joint
budget, including the tree conjunction cost and the exact number of guessed
histogram bits. The selected backend word bound is large enough for both its
address key and its paid-count key. -/
theorem bound_le (a : FrontCosts) (kinds bins bank terms q n G g C p F s : ℕ) :
    ∃ A e : ℕ, ∀ (k V E w data lev d vol T seeds : ℕ),
      k*V ≤ T → k*E ≤ T → w ≤ Nat.clog 2 (T+1) → lev+1 ≤ Nat.clog 2 vol+2 →
      lev+1 = d+2*n → data ≤ G*(lev+1+2*n+1)^g → seeds = vol*bins →
      ∃ l : ℕ, d+1 ≤ l ∧
        Nat.clog 2 (seeds+k*E)+(Nat.clog 2 bins+keyWidth q (d+2*n))+w+1 ≤ l ∧
        w+Nat.clog 2 (terms+1)+1 ≤ l ∧
        a.bound k V E w data kinds q (lev+1) n vol T +
          backend bins bank q n C p F s k V E seeds d l + (2*k+4) + seeds*terms*w ≤
          (k*V+2*(k*E)+k*(vol+1)+seeds+1)*A*(Nat.clog 2 (T+vol+2)+1)^e := by
  obtain ⟨A₀,e₀,front⟩ := a.bound_le kinds q n G g
  let B := Nat.clog 2 (bins+1) + Nat.clog 2 bins + Nat.clog 2 (terms+1) + 360*q + 10
  let e := max e₀ (max p (max s 1))
  let A := A₀ + C*4^p + Nat.clog 2 bins*(2*bins+1) + bank+360*q + F*B^s + terms + 8
  refine ⟨A,e,?_⟩
  intro k V E w data lev d vol T seeds hv hr hw hdepth hlevel hdata hs
  let L := Nat.clog 2 (T+vol+2)+1
  let R := k*V+2*(k*E)+k*(vol+1)+seeds+1
  let U := R*L^e
  have hL : 1 ≤ L := Nat.le_add_left _ _
  have h1 : 1 ≤ e := by dsimp [e]; omega
  have hp : p ≤ e := by dsimp [e]; omega
  have hs' : s ≤ e := by dsimp [e]; omega
  have hfront := front k V E w data (lev+1) vol T hv hr hw hdepth hdata
  have hR : 1 ≤ R := Nat.le_add_left _ _
  have hRU : R ≤ U := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hL)
  have hrows : k*E ≤ R := by dsimp [R]; omega
  have hseeds : seeds ≤ R := by dsimp [R]; omega
  have hk : k ≤ R := by dsimp [R]; rw [Nat.mul_add, Nat.mul_one]; omega
  have hfront' : a.bound k V E w data kinds q (lev+1) n vol T ≤ U*A₀ := by
    have hx : k*V+2*(k*E)+k*(vol+1)+1 ≤ R := by dsimp [R]; omega
    have hy := Nat.mul_le_mul_right A₀ (Nat.mul_le_mul hx
      (Nat.pow_le_pow_right hL (le_max_left e₀ (max p (max s 1)))))
    apply hfront.trans
    simpa only [U,e,L,Nat.mul_right_comm _ A₀] using hy
  have hbits : w ≤ L := hw.trans ((Nat.clog_mono_right 2 (by omega : T+1 ≤ T+vol+2)).trans (Nat.le_succ _))
  have hlogvol := Nat.clog_mono_right 2 (by omega : vol ≤ T+vol+2)
  have hdeep : d+2*n+1 ≤ 4*L := by dsimp [L]; omega
  have hd : d+1 ≤ 4*L := by omega
  have hkey : keyWidth q (d+2*n) ≤ 360*q*L := by
    change q*(30*(d+2*n+1)*3) ≤ _
    calc
      _ = 90*q*(d+2*n+1) := by ring
      _ ≤ 90*q*(4*L) := Nat.mul_le_mul_left _ hdeep
      _ = _ := by ring
  have hsort : Nat.clog 2 (seeds+k*E) ≤ Nat.clog 2 (bins+1)+L := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have hcap : seeds+k*E ≤ (bins+1)*(T+vol+2) := by rw [hs]; nlinarith only [hr]
    exact hcap.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) ((Nat.le_pow_clog (by decide) _).trans
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ _))))
  have hbank := Nat.le_mul_of_pos_right (Nat.clog 2 bins) hL
  have hterms := Nat.le_mul_of_pos_right (Nat.clog 2 (terms+1)) hL
  have hsort' := Nat.le_mul_of_pos_right (Nat.clog 2 (bins+1)) hL
  let l := B*L
  have hbackend :
      d+1 ≤ l ∧ Nat.clog 2 (seeds+k*E)+(Nat.clog 2 bins+keyWidth q (d+2*n))+w+1 ≤ l ∧
        w+Nat.clog 2 (terms+1)+1 ≤ l := by
    simp only [l,B,Nat.add_mul]
    omega
  refine ⟨l,hbackend.1,hbackend.2.1,hbackend.2.2,?_⟩
  have hreader := lane C hrows hL hd hp
  have hbin := Nat.mul_le_mul_right (Nat.clog 2 bins*(2*bins+1)) (hrows.trans hRU)
  have hseed := Nat.mul_le_mul_right bank (hseeds.trans hRU)
  have hcoord := lane (90*q) hseeds hL hdeep h1
  have hbe : k*V+k*E+seeds+1 ≤ R := by dsimp [R]; omega
  have htable := lane F hbe hL (show l ≤ B*L from le_rfl) hs'
  have hwords := lane terms hseeds hL (show w ≤ 1*L by simpa using hbits) h1
  simp only [pow_one, Nat.mul_one] at hcoord hwords
  change _ ≤ U*_ at hreader hcoord htable hwords
  have hflags := hk.trans hRU
  have hunit := hR.trans hRU
  calc
    _ ≤ U*A := by
      unfold backend
      dsimp only [A]
      nlinarith only [hfront',hreader,hbin,hseed,hcoord,htable,hwords,hflags,hunit]
    _ = _ := by dsimp only [U,R,L]; ring

universe u

variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)

set_option maxHeartbeats 2100000 in
/-- An actual selected frame with its gate, validity-flag and count-input
budget. Its full receipt for the physical successor is retained. The choice
of the frame precedes the expanded bound `T`, so one can use any such bound,
including an exponential of the word length. -/
theorem selectedReceipt_envelope (hm : 0 < m) (G g : ℕ) :
    ∃ P₀ cut A p : ℕ, 0 < P₀ ∧
      ∀ {P : Type} {bits : P → ℕ} (lev d k : ℕ) (_ : src.floor ≤ lev) (_ : 1 ≤ d)
        (level : lev+1 = d+2*src.word) (hk : 0 < k) (_ : cut ≤ lev+1+2*src.word)
        {Data : Type} [Fintype Data] (V E seeds W w : ℕ)
        (field : FieldBit (↥S) (Cube D) (lev+2*src.word+1) → Data)
        (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds),
        let vol := Fintype.card (Cube D → Deck (lev+1))
        P₀ < 2^w → W < 2^w → packRunWidth vol P₀ k W ≤ w →
        k*V ≤ 2^w → seeds ≤ 2^w → siteCapacity e (k*V) seeds ≤ 2^w →
        edgeCapacity e (k*E) seeds ≤ 2^w → Nat.clog 2 (widthMultiplier e*(k*W)+1) ≤ w →
        ∃ f : Frame ((Fin k × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (Seed src.bins lev) e.count w)
          (Result src.bins e d src.word k V E seeds w),
          (∀ T : ℕ, k*V ≤ T → k*E ≤ T → w ≤ Nat.clog 2 (T+1) →
            Fintype.card Data ≤ G*(lev+1+2*src.word+1)^g →
            f.size + (2*k+4) + Fintype.card (Words (Seed src.bins lev) e.count w) ≤
              (k*V+2*(k*E)+k*(vol+1)+seeds+1)*A*(Nat.clog 2 (T+vol+2)+1)^p) ∧
          ∀ (child : Fin k → PlacedPack D P bits K (Cube D) (lev+2*src.word))
            (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
            (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
            (x : Fin k × (Fin E ⊕ Raw Data V E w w) → Bool),
            (∀ i, Catalog.PlacedAt S h (child i)) →
            (∀ i j, x (i,.inl j) = true ↔ j ∈ Set.range (row i)) →
            (∀ i, SegmentReady S (child i).pack.layout (site i) (row i) (dummy i) (child i).site field
              (child i).charged (fun j => x (i,.inr j))) →
            (∀ i, (∑ c, (child i).pack.layout.width c) ≤ W) →
            NodeReads src level hk seed child site row dummy x f := by
  obtain ⟨P₀,cut,a,C,b,F,s,hP,build⟩ := selectedReceipt_frames src hm
  let q := Fintype.card (Cube D)
  let bins := Fintype.card src.bins.Bin
  let bank := (sitePattern (n := src.word) src.bins).bins
  obtain ⟨A,p,cost⟩ := bound_le a (Fintype.card src.bins.types) bins bank e.count q src.word G g C b F s
  refine ⟨P₀,cut,A,p,hP,?_⟩
  intro P bits lev d k hd hpos level hk hcut Data instData V E seeds W w field seed vol den fits run hv hn hs he hw
  obtain ⟨f,gate,read⟩ := build (P := P) (bits := bits) lev d k hd hpos level hk hcut V E seeds W w
    field seed den fits run hv hn hs he hw
  refine ⟨f,?_,read⟩
  intro T hV hE width data
  have hdepth := depth_le_clog_tiles (Cube D) (lev+1)
  have hseed : Fintype.card (Seed src.bins lev) = seeds := by
    simpa only [Fintype.card_fin] using Fintype.card_congr ((seedLevel level).trans seed)
  have hvol : seeds = vol*bins := by simpa only [Seed,Fintype.card_prod] using hseed.symm
  have words : Fintype.card (Words (Seed src.bins lev) e.count w) = seeds*e.count*w := by
    simp only [Words,Fintype.card_prod,Fintype.card_fin,hseed,Nat.mul_assoc]
  obtain ⟨l,hd',hkey,hterms,ineq⟩ := cost k V E w (Fintype.card Data) lev d vol T seeds hV hE width
    hdepth level data hvol
  have hg := gate T l hE width hd' hkey hterms
  rw [words]
  exact (Nat.add_le_add_right (Nat.add_le_add_right hg (2*k+4)) _).trans ineq

end Packing.SelectedNodeCost

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryBoundaryBudget

/-! # Public costs at the actual input and output rectangles of a site epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.PublicCapacity Crossing Cover Packing TeamScales
open scoped Classical

/-- The logarithmic factors in both boundary compilers are bounded in the same
processor range. The constant includes the fixed multiplier of the machine word. -/
theorem boundary_rowWork (I : Type*) [Fintype I] [Nonempty I] {n r z d w : ℕ}
    (s : Shape) (factor C e : ℕ) (hr : 1 ≤ r) (hn : 1 ≤ n)
    (volume : s.volume (Fintype.card (I → Deck z)) ≤ r*n) (depth : d≤z)
    (word : w≤factor*logWidth r n) :
    C*(s.sites+s.edges+1)*(d+w+Nat.clog 2 (s.sites+2*s.edges+1)+3)^e ≤
      rowWork (C*(factor+7)^e) (Fintype.card (I → Deck z)) (logWidth r n) e s := by
  have h := boundary_width I (r:=r) (n:=n) (z:=z) (d:=d) (w:=w) s 0 factor hr hn volume (by simpa using depth) word
  have h' : d+w+Nat.clog 2 (s.sites+2*s.edges+1)+3 ≤ (factor+7)*logWidth r n := by simpa using h
  have hx : s.sites+s.edges+1 ≤ s.volume (Fintype.card (I → Deck z)) := by dsimp [Shape.volume]; omega
  calc
    _ ≤ C*s.volume (Fintype.card (I → Deck z))*((factor+7)*logWidth r n)^e :=
      Nat.mul_le_mul (Nat.mul_le_mul_left C hx) (Nat.pow_le_pow_left h' e)
    _ = _ := by unfold rowWork; rw [mul_pow]; ring

/-- Upper bounds on the costs emitted by the two boundary compiler theorems.
These numeric functions refer to the incoming and outgoing site/cable shapes,
so the size proof applies to the same gate lists used for semantic execution. -/
def startCost (q interiors A a copies depth w : ℕ) (s : Shape) : ℕ :=
  1+copies*(300*(s.sites+2*s.edges+1)*
    (Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (Cover.AddressCircuit.ProductSlots q (depth+1))+1)^3 +
    1+(s.subdivide interiors).sites*A*(depth+2)^a+(s.subdivide interiors).edges*(2+3*w)*8)

/-- Cost of the finite minimizing motion circuit and its output route rows. -/
def finishCost (B b depth w : ℕ) (s : Shape) : ℕ :=
  (s.sites+s.edges+1)*B*(depth+w+Nat.clog 2 (s.sites+2*s.edges+1)+3)^b

/-- Uniform rate for the exact bounds of the two compiled boundary gate lists. -/
theorem boundary_costs (I : Type*) [Fintype I] [Nonempty I] (factor q interiors A a B b copies : ℕ) :
    ∃ C e, ∀ {n r z d w : ℕ} (s : Shape), 1 ≤ r → 1 ≤ n →
      s.volume (Fintype.card (I → Deck z)) ≤ r*n → d≤z → w≤factor*logWidth r n →
      startCost q interiors A a copies d w s ≤ rowWork C (Fintype.card (I → Deck z)) (logWidth r n) e s ∧
      finishCost B b d w s ≤ rowWork C (Fintype.card (I → Deck z)) (logWidth r n) e s := by
  obtain ⟨J,j,pre⟩ := RouteRows.subdivision_work_le q interiors A a copies
  refine ⟨J*(factor+7)^j+B*(factor+7)^b,max j b,?_⟩
  intro n r z d w s hr hn vol hd hw
  have hL : 1 ≤ logWidth r n := by
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr] : 2 ≤ 2*n*r)).trans' (by decide)
  have lift {u U C' C : ℕ} (hu : u≤U) (hC : C'≤C) : rowWork C' (Fintype.card (I → Deck z)) (logWidth r n) u s ≤
      rowWork C (Fintype.card (I → Deck z)) (logWidth r n) U s :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) (Nat.pow_le_pow_right hL hu)
  refine ⟨(pre d w s).trans ?_,?_⟩
  · exact (boundary_rowWork I s factor J j hr hn vol hd hw).trans (lift (le_max_left ..) (Nat.le_add_right ..))
  · unfold finishCost
    rw [Nat.mul_comm (s.sites+s.edges+1) B]
    exact (boundary_rowWork I s factor B b hr hn vol hd hw).trans (lift (le_max_right ..) (Nat.le_add_left ..))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
