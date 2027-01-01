module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0406
public import OAI.Computability.BorderVNP.PlaneProof.S0279
public import OAI.Computability.BorderVNP.PlaneProof.S0375
public import OAI.Computability.BorderVNP.PlaneProof.S0214
public import OAI.Computability.BorderVNP.PlaneProof.S0084
public import OAI.Computability.BorderVNP.PlaneProof.S0406B
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part01
public import OAI.Computability.BorderVNP.PlaneProof.S0398

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportBatchCost

/-! # Sparse total native charge over the owning team's true cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA DiagonalResidueRAM

/-- Actual original-site header and one-copy weighted metadata volume. -/
def teamOriginal {l : ReportLayout} (cs : List (ReportCell l)) :=
  (cs.map fun c => originalFields c.bundles).sum

/-- Actual number of expanded marked occurrences among this owner's cells. -/
def teamWeighted {l : ReportLayout} (cs : List (ReportCell l)) :=
  (cs.map fun c => weightedCopies c.bundles).sum

/-- All loop guards, header decoding, supplemental rows, and sampled bits are
charged to the owned cells and genuine metadata. The multiplicity term charges
only the physically listed marked positions. -/
theorem cellTicks_sparse {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    cellTicks cs q ≤ 1+(79+105*l.gadgets+16*(l.gadgets*l.countWidth))*cs.length+
      129*teamOriginal cs*(l.fieldWidth+1)+131*teamWeighted cs := by
  induction cs generalizing q with
  | nil => simp [cellTicks,teamOriginal,teamWeighted]
  | cons c cs ih =>
    have step := c.sparse_cost q
    have tail := ih (c.after q)
    change 1+(c.prefixCost q+publishCell.slots+(6*c.bits.length+6))+cellTicks cs (c.after q) ≤ _
    simp only [teamOriginal,teamWeighted,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    unfold teamOriginal teamWeighted at tail
    nlinarith

/-- Uniform ordinary-tick bound for the complete native owner program, with no
work on unused staging capacity and no per-cell scan of the parameter vector. -/
theorem prepare_sparse_charge {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    prepareSetup.slots+cellTicks cs q+(writeFrame 32 60 61 35).slots ≤
      54+(79+105*l.gadgets+16*(l.gadgets*l.countWidth))*cs.length+
      129*teamOriginal cs*(l.fieldWidth+1)+131*teamWeighted cs := by
  have h := cellTicks_sparse cs q
  change 49+cellTicks cs q+4 ≤ _
  omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeTimedArena

/-! # Installed broadcast operands from the physical timed startup arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator TeamSite TeamScales
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

/-- The addresses consumed by the unit branch and the common header reader in a
contiguous physical arena. The live and substituted index each have a full pin region. -/
def StartupArena.unitAddresses {w d : ℕ} (A : StartupArena) (off : ℕ) (p : ReferencePacket w d) : UnitAddresses :=
  ⟨A.header,A.broadcastBase,A.ibase,A.hbase,A.dense+p.offset,⟨off,A.copied,A.dense⟩⟩

/-- The physical input precedes all scratch regions. The literal length includes
the executable prefix of the actual timed machine and its whole free suffix. -/
noncomputable def programArena (physical : UniversalMachine.Program)
    (R r w n free link header copied : ℕ) : StartupArena :=
  ⟨R+1,r,entryLiteral physical (w+1) n (prefixCapacity r 32 64 w n+1+free),link,header,copied⟩

/-- The true allocated public word bank satisfies all eight readout conditions on
the actual wiring. This includes the advised reference offset and disjoint copies. -/
theorem fitted_programArena {pc routines R r w a d link n e : ℕ}
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
    (S : SiteData R r 64 32 w a) (fit : fitsWith physical 64 32 r w a R link n e)
    (header copied : ℕ) (u : Fin (R+1)) (p : ReferencePacket w d) (extra : Arg → Word w)
    (three : 2 < R+1) (hdr : 0 < header) (cap : header ≤ r*link)
    (length : p.bits.length ≤ copied) (copies : copied ≤ r) :
    let A := programArena physical R r w n a link header copied
    let off := adviceOffsetWith physical r 32 64 w n
    let B := A.operands u off p
    let G := wiringWith physical P S d link n e fit
    A.next < 2^w → (A.unitAddresses off p).Fitted G u p (B.bank extra) off := by
  intro A off B G ceiling
  have pos := hdr.trans_le cap
  have slot : off < A.literal := by
    dsimp [A,off,programArena,adviceOffsetWith,entryLiteral]
    omega
  have all := A.fits u off p three (Nat.pos_of_mul_pos_right pos) ((Nat.zero_le _).trans_lt slot)
    (Nat.pos_of_mul_pos_left pos) hdr (Nat.mul_comm r link ▸ cap) slot length copies ceiling
  have frame : ((B.bank extra) 0).val = A.frame := B.frameBase_word extra all.1
  constructor
  · exact B.packetFrame extra all.1
  · rw [frame]; exact all.2.1
  · rw [frame]; exact all.2.2.1
  · rw [frame]; exact all.2.2.2.1
  · rfl
  · exact length
  · rfl
  · left
    change A.dense+p.offset+d ≤ A.dense+copied
    rw [p.bits_length] at length
    omega

variable {Q Γ : Type} [Fintype Q] {m g r n R w e d : ℕ} {α ξ : ℝ}
variable (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
variable (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark)
  ((withStartup eval).slots+1) 64 32 α ξ r n R w e)

/-- The exact wired native decomposition on allocated scalar operands, for
arbitrary evaluator fields, private data literals, initial registers and live pins. -/
def AllocatedPacketModes (header copied : ℕ) (pack : Fin (R+1) → ReferencePacket w d) : Prop :=
  let P := (withStartup eval).program
  let physical := TimedProcessor.machine P lib mark
  let free := freeWidth physical α 32 64 r w n
  let A := programArena physical R r w n free (link ξ (R+1) n) header copied
  let off := adviceOffsetWith physical r 32 64 w n
  let args := fun u => A.unitAddresses off (pack u)
  ∀ (extra : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (fields : Fin (R+1) → Fin r → Fin free → Bool) (pin : Fin d → Bool),
    let pub := fun u => (A.operands u off (pack u)).bank (extra u)
    let S := TimedProcessor.scaleData P lib mark geo pub reg (fun _ _ => false) fields
    let G := wiringWith physical P (S.withPacket pack) d (link ξ (R+1) n) n e geo.fits
    Diagonal.signedContraction G.slot pin =
      (if pin=(pack 0).reference then 1 else 0) +
      ∑ ext, ∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib (n^25+1))
        pub reg args pin (ticks ξ r n) (width n (1/2)) (n^25) ext u

/-- Instantiate the true bank and disjoint addressed ranges on the timed scale. -/
theorem PacketModesAtScale.allocated (modes : PacketModesAtScale eval lib mark geo)
    (header copied : ℕ) (pack : Fin (R+1) → ReferencePacket w d)
    (three : 2 < R+1) (hdr : 0 < header) (cap : header ≤ r*link ξ (R+1) n)
    (length : ∀ u, (pack u).bits.length ≤ copied) (copies : copied ≤ r) :
    let physical := TimedProcessor.machine (withStartup eval).program lib mark
    let free := freeWidth physical α 32 64 r w n
    let A := programArena physical R r w n free (link ξ (R+1) n) header copied
    A.next < 2^w → AllocatedPacketModes eval lib mark geo header copied pack := by
  intro physical free A ceiling extra reg fields pin pub S G
  let off := adviceOffsetWith physical r 32 64 w n
  let args := fun u => A.unitAddresses off (pack u)
  apply modes pub reg (fun _ _ => false) fields pack args pin
  intro u
  exact fitted_programArena physical (withStartup eval).program (S.withPacket pack) geo.fits
    header copied u (pack u) (extra u) three hdr cap (length u) copies ceiling

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPhysicalSchedule

/-! # The fixed cube, calibrated epochs and physical program on one stretch schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing PackedHistoryCircuit.Normalized TeamScales VPVNP.BurstRAM

universe u v

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}

/-- Fix the prime-field cube, calibrated shortening and rational exponents.
The later integer overheads may depend on that calibration. All processor and
circuit exponents are fixed before any length, finite branch field or program
input is supplied. The selected schedule uses word power at least two. -/
theorem exists_physical_schedule (K : Type*) [Field K] (e : PaidIdentity F D m)
    (hm : 0 < m) (minimum : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule e, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{v} z) ∧
    ∀ extra : ℕ, ∃ s : EpochScales S (cube.pred+1) extra,
    ∀ E d Q A T B j H R k : ℕ, ∀ limit : ℝ, 0 < limit →
    ∃ b : JointSchedule.{u} s (E+1) d Q A B j, b.ω ≤ limit ∧
      AdmissibleRange b.ω (PrivateCellBudgetAt A T B j H R k) ∧
      ∀ cut : ℕ, ∀ᶠ n : ℕ in atTop,
        LengthBudget b cut n ∧ PrivateCellBudgetAt A T B j H R k n (stretch b.ρ n) := by
  obtain ⟨cube,hc⟩ := exists_fixedCube K minimum
  obtain ⟨S,run⟩ := exists_enriched_executions.{v} e hm
  refine ⟨cube,hc,S,run,?_⟩
  intro extra
  obtain ⟨s⟩ := exists_epochScales S (cube.pred+1) extra (by omega)
  refine ⟨s,?_⟩
  intro E d Q A T B j H R k limit hlimit
  obtain ⟨v,hv,_,cell⟩ := exists_machineBudget_with_private.{u}
    (by exact_mod_cast s.alpha_pos) s.alpha_small (by exact_mod_cast s.tau_pos) s.tau_small
    (E+1) d A T B j H R k
  obtain ⟨b,hb⟩ := exists_jointSchedule.{u} s (by omega) (E+1) d Q A B j (lt_min hlimit hv)
  have fit := cell.shrink (hb.trans (min_le_right ..))
  exact ⟨b,hb.trans (min_le_left ..),fit,fun cut => (b.eventually_lengths cut).and (fit.stretched b.rho_omega.le)⟩

variable {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- The actual frame, record caps, program's complete routing clock, serialized
geometry, sorter lanes and validator fit at one length. The program and costs
precede the common threshold. The tested descriptor, private input and the
counts of its execution may vary afterward. -/
theorem JointSchedule.eventually_runs (b : JointSchedule.{u} s E d Q A B j) (cut c : ℕ)
    (P₁ P₂ : ℝ) (h₁ : 0 ≤ P₁) (h₂ : 0 ≤ P₂)
    {pc μ g : ℕ} {Qstate Γ : Type} [Fintype Qstate]
    (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Qstate Γ μ g) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let w := b.physical.word n
      LengthBudget b cut n ∧
      historyWorkAt S.fanIn S.rounds d Q s.α s.τ (epochGrowth S extra) P₁ n r ∧
      sewnWorkAt s.α s.τ (epochGrowth S extra) P₁ d n r ∧
      evaluatorWorkAt a d (epochCopies S) s.α s.τ P₁ P₂ n r ∧
      jointGeometryAt P lib E d (epochCopies S) s.α s.τ P₁ P₂ n r ∧
      c*TeamContraction.Wires.innerWidth r 64 w
        (TeamContraction.Wires.sortExponent (block ((s.τ:ℝ)/5) n)) (w+1) ≤ n :=
  (b.eventually_lengths cut).and (((b.publicWork.history P₁ h₁).stretched b.rho_omega.le).and
    (((b.publicWork.sewn P₁ h₁).stretched b.rho_omega.le).and
      (((b.publicWork.evaluator P₁ P₂ h₁ h₂).stretched b.rho_omega.le).and
        (((b.geometry P₁ P₂ h₁ h₂ P lib).stretched b.rho_omega.le).and
          ((b.machine.ports c).stretched b.rho_omega.le)))))

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointPlacement

/-! # Simultaneous cell, cube-group and exterior budgets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing PackedHistoryCircuit.Normalized TeamScales Packing Epoch
open VPVNP BurstRAM TeamContraction

universe u

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {G : PaidIdentity F D m}
variable {S : SiteSchedule G} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- The same rational parameters meet the slack and traffic conditions used
for native label selection and cube-group enumeration. -/
theorem EpochScales.label_slack (s : EpochScales S a extra) :
    (s.τ:ℝ)/5 < (s.α:ℝ)/3 ∧
    24*(s.α:ℝ)*a+1/4 < 1-(s.τ:ℝ)/5 ∧ 8*(s.α:ℝ)*a < 1-(s.τ:ℝ)/5 := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have bounds := s.alpha_cube
  have hτ := s.tau_small
  have hs := s.alpha_small
  refine ⟨?_,?_,?_⟩ <;> nlinarith only [α0,bounds,hτ,hs]

/-- Word blocks at the exact input-cover volume fit the literal and exterior
links. Packet padding and loads fit for the actual cube block size. -/
theorem JointSchedule.eventually_placement {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s E d Q A B j) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let V := CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) r n)
      let ξ := (s.τ:ℝ)/5
      let l := Cube.alphabet s.α n
      let X := exterior ξ r n*R
      (∀ slots : ℕ, 0 < slots → slots ≤ r*n → let g := Packing.blockWidth slots V
        0 < g ∧ slots ≤ V*g ∧ g ≤ literal s.α n ∧ g ≤ b.physical.link n) ∧
      ((cube.pred+1:ℕ):ℝ)/l ≤ 1/10^6 ∧ 1024*(10*(M+1)+4)*R ≤ l ∧
      Cube.Physical.blocksFor X (cube.h*cube.b) (l^(cube.pred+1)) *
        (cube.h*cube.b)*(l^(cube.pred+1))^2 ≤ 5*X ∧
      ∀ z : ℕ, z ≤ 3*R*r*literal s.α n → 4096*z ≤ X := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have cap := ExternalSew.eventually_block_fields (Cube D) α0 s.alpha_small τ0.le s.tau_small
    (epochCopies_pos S) s.copy_rate
  have cub := Cube.Physical.eventually_group_charge_room α0 s.label_slack.1 (cube.pred+1)
    (cube.h*cube.b) M cube.block_pos s.label_slack.2.2
  filter_upwards [cap,cub,b.eventually_lengths 0,eventually_ge_atTop 1] with n hb hc fits hn
  let r := stretch b.ρ n
  have hr := stretch_one b.ρ n
  have gr := hc r _ hr (by have := fits.teams.1; omega) fits.teams.2
  exact ⟨hb r hr,gr⟩

/-- A trusted timed or field-valued processor has the correct sorter geometry
and complete literal stream, while the final nonlocal width fits the budget.
All three conclusions refer to the same processor and team parameters. -/
theorem JointSchedule.eventually_program (b : JointSchedule.{u} s E d Q A B j)
    {pc μ g : ℕ} {Qstate Γ : Type} [Fintype Qstate]
    (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Qstate Γ μ g)
    (physical : UniversalMachine.Program) (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      FieldProcessor.Scale physical pc 64 32 s.α ((s.τ:ℝ)/5) r n (b.physical.teamsPred n)
        (b.physical.word n) (Wires.sortExponent (block ((s.τ:ℝ)/5) n)) ∧
      programStreamAt physical E d s.α C n r ∧
      nonlocalWidthAt s.τ d C S.error ε n r := by
  filter_upwards [(b.program.table P lib physical).stretched b.rho_omega.le,
    (b.program.stream C hC physical).stretched b.rho_omega.le,
    (b.program.nonlocalWidth C S.error ε hC S.error_pos.le hε).stretched b.rho_omega.le]
    with n geom stream nonlocalWidth
  exact ⟨geom _,stream,nonlocalWidth⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSelectedHistoryWork

/-! # Verified gates and guessed bits of all selected combining stages

The same Boolean frames carry the measured source receipts, check their
physical histogram words and meet the per-rectangle budget. Each of their
occurrences in the entire rooted history is charged at its actual level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening Shortening.Adaptive Packing Diagonal Filter TeamScales
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Actual source node family at one level of the outer copy tree. -/
noncomputable abbrev Nodes (start t w : ℕ) :=
  let high := S.high (EnrichedOuter.offset S start t)
  ∀ i : Fin S.rounds, S.source.Node S.last high (fun j => (before S start t j).sites)
    (fun j => (before S start t j).edges) w S.fanIn i

/-- Cost of a physical combining kernel using the very pins read by the
normalized execution, including all child conjunctions and guessed bits. -/
noncomputable def kernelWork {start t w : ℕ} (nodes : Nodes S start t w) (i : Fin S.rounds) :=
  let high := S.high (EnrichedOuter.offset S start t)
  let steps := S.source.namedKernels S.last high (fun j => (before S start t j).sites)
    (fun j => (before S start t j).edges) w nodes
  (steps i.val i.isLt).size + (2*S.fanIn+4) + Fintype.card (EnrichedOuter.Count S start t (fun _ => w) i.val)

/-- Express the charged gates and input bits on the source path's native pins. -/
theorem kernelWork_native {start t w : ℕ} (nodes : Nodes S start t w) (i : Fin S.rounds) :
    kernelWork S nodes i = (nodes i).size + (2*S.fanIn+4) + Fintype.card (PublicDenseReceipt.Words
      (PublicDenseReceipt.Seed (S.source.pattern i).bins (S.level (EnrichedOuter.offset S start t) (i.val+1))) e.count w) := by
  dsimp only [kernelWork]
  rw [SourcePath.namedKernels_size]
  congr 1
  exact (Fintype.card_congr (Physical.pinEquiv (I := Cube D) (e := e)
    (B := fun i => (S.source.pattern i).bins.Bin) (depth := S.level (EnrichedOuter.offset S start t)) (fun _ => w) i)).symm

/-- The source-correct family is compiled at every actual epoch and kept
unchanged when its gate, guard and guess costs are charged. Uniformly in
processor count, its complete tree of combining nodes uses strictly fewer
than r times n to the power 0.915 operations and guess pins. -/
theorem eventually_selected_receipt_work (hm : 0 < m) {a x : ℕ} (s : EpochScales S a x) :
    ∃ C p : ℕ, ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let T := epochs s.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      let w := 60*logWidth r n
      ∀ (P : Fin T → Type) (bits : ∀ t, P t → ℕ),
        ∃ nodes : ∀ t : Fin T, Nodes S start t w,
          (∀ (t : Fin T) (i : Fin S.rounds),
            let high := S.high (EnrichedOuter.offset S start t)
            SourceTemplate.NodeRun.{u,v} (P := Port S.fanIn (P t) i.val) (bits := width (bits t) S.fanIn i.val)
              (S.source.pattern i) (S.source.stepDepth S.last high i) S.positiveFanIn (S.source.catalog (i.val+1))
              ((2*n*r)^2) (nodes t i)) ∧
          (∀ t i, kernelWork S (nodes t) i ≤ rowWork C (CoverScale.sites (Cube D) start)
            (logWidth r n) p ((before S start t i).parallel S.fanIn)) ∧
          (treeWork S.fanIn S.rounds T (fun t i => kernelWork S (nodes t) i):ℝ) < r*(n:ℝ)^(915/1000:ℝ) := by
  obtain ⟨C,p,compile⟩ := eventually_epoch_nodes.{u,v} S hm s
  obtain ⟨ω,hω,budget⟩ := eventually_treeWork S s C p
  refine ⟨C,p,ω,hω,?_⟩
  filter_upwards [compile,budget,eventually_ranges S s (fun _ => 0) (fun _ => 0)] with n frames charge ranges
  intro r hr hrmax T start w P bits
  choose nodes sem cost using fun t : Fin T => frames r hr t t.isLt (P := P t) (bits := bits t)
  have measured (t : Fin T) (i : Fin S.rounds) : kernelWork S (nodes t) i ≤ rowWork C
      (CoverScale.sites (Cube D) start) (logWidth r n) p ((before S start t i).parallel S.fanIn) :=
    (kernelWork_native S (nodes t) i).le.trans (cost t i)
  exact ⟨nodes,sem,measured,charge r hr hrmax (ranges r hr).1 _ measured⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryNormalizedSelected

/-! # Realizing the physical processor on every sufficiently large input length -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing PublicCapacity
open Diagonal TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}

private theorem transfer_width {X : Type} {f g : Fintype X} {n m : ℕ}
    (h : @Fintype.card X f*n ≤ m) : @Fintype.card X g*n ≤ m :=
  (Subsingleton.elim f g) ▸ h

set_option maxHeartbeats 1500000 in
/-- On the physical processor ranges, every epoch is compiled from its actual
receipts. The global record, word and row bounds are discharged at the
calibrated cover depths, uniformly for every processor count and free port list. -/
theorem eventually_compiled (S : SiteSchedule e) (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{max 1 u,u} d) :
    ∃ A a₀ B b C p : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      ∀ base : ℕ, 1+base ≤ TeamScales.width n (1/2:ℝ) →
      ∀ (P : Type) [Fintype P] (bits : P → ℕ),
        let T := epochs scales.τ n
        let start := CoverScale.initialDepth (Cube D) r n
        let w := 60*logWidth r n
        ∃ deep : S.floor+1+S.drop*T ≤ start,
        ∃ R : Compiled bits deep (boundaryBudget S base) (innerCap S base) w, ∀ t (ht : t<T),
          let d := offset S start t
          (R.machine t ht).pre.size ≤ startCost (Fintype.card (Cube D)) (interiors S) A a₀ (fan S)
            (S.high d) w (boundaryShape S start t) ∧
          (R.machine t ht).post.size ≤ finishCost B b d w (boundaryShape S start (t+1)) ∧
          ∀ i : Fin S.rounds, ((R.machine t ht).step i.val i.isLt).size+(2*S.fanIn+4)+
            Fintype.card (Shortening.PublicDenseReceipt.Words
              (Shortening.PublicDenseReceipt.Seed (S.source.pattern i).bins (S.level d (i.val+1))) e.count w) ≤
            rowWork C (CoverScale.sites (Cube D) start) (logWidth r n) p ((before S start t i).parallel S.fanIn) := by
  obtain ⟨A,a₀,B,b,assemble⟩ := Boundary.epoch_of_nodes S
  obtain ⟨C,p,make⟩ := eventually_epoch_nodes.{u,0} S hm scales
  refine ⟨A,a₀,B,b,C,p,?_⟩
  filter_upwards [make,eventually_offsets S scales,eventually_record_words S scales,
    eventually_ranges S scales (fun _ => 0) (fun _ => 0)] with n compile room records ranges
  intro r hr base hbase P fp bits T start w
  have deep : S.floor+1+S.drop*T ≤ start := (room r hr).1
  choose node nodeRun nodeCost using fun (t : ℕ) (ht : t<T) =>
    compile r hr t ht (P := Port (fan S) P t) (bits := Adaptive.width bits (fan S) t)
  have build (t : ℕ) (ht : t<T) := by
    let d := offset S start t
    let v := fun j => (before S start t j).sites
    let edges := fun j => (before S start t j).edges
    obtain ⟨level,leaves,runs⟩ := physical d (levels S deep ht).1
    obtain ⟨startFits,endFits⟩ := boundary_fits S ((ranges r hr).2 t ht)
    exact assemble deep ht level leaves runs (boundaryShape S start) (boundaryBudget S base)
      v edges (innerCap S base t) w rfl rfl rfl startFits endFits (inner_zero S base t).symm.le
      (boundary_next S base t).le P bits (node t ht) (fun _ => (2*n*r)^2) (nodeRun t ht)
      (fun i => transfer_width (X := Cube D → Deck (S.level d i.val+1))
        (records r hr base hbase t ht i.val i.isLt.le)) (inner_next S base t)
  choose atLevel costs using build
  let R : Compiled bits deep (boundaryBudget S base) (innerCap S base) w := ⟨node,atLevel⟩
  refine ⟨deep,R,fun t ht => ⟨(costs t ht).1,(costs t ht).2,?_⟩⟩
  intro i
  rw [R.node_size]
  exact nodeCost t ht i

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end
