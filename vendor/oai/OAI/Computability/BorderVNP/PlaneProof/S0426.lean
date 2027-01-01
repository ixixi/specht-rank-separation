module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0420
public import OAI.Computability.BorderVNP.PlaneProof.S0239
public import OAI.Computability.BorderVNP.PlaneProof.S0339
public import OAI.Computability.BorderVNP.PlaneProof.S0319
public import OAI.Computability.BorderVNP.PlaneProof.S0252
public import OAI.Computability.BorderVNP.PlaneProof.S0406
public import OAI.Computability.BorderVNP.PlaneProof.S0269
public import OAI.Computability.BorderVNP.PlaneProof.S0148
public import OAI.Computability.BorderVNP.PlaneProof.S0413

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellTeamOperandClock

/-! # Exact input size of the true physically emitted tally descriptors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA DiagonalTallyMaterialize DiagonalTallyOperandArray Cube.TeamRowClock

private theorem bundle_digits (bs : List ReportBundle) (q : ReportCursor) (ext : ℕ) :
    ((bundleOperands bs q ext).map (fun o => o.digits.length)).sum = weightedCopies bs := by
  induction bs generalizing q ext with
  | nil => simp [bundleOperands,weightedCopies]
  | cons b bs ih =>
    simp [bundleOperands,weightedCopies,List.map_ofFn,Function.comp_def,ReportBundle.operand,unaryOperand,ih]

/-- Each actual unary descriptor reads exactly one bit, and each count descriptor
reads its own complete width. This counts the materializer's dereferences. -/
theorem actual_operand_sizes {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    (cellOperands cs q).length = cs.length*l.gadgets+teamWeighted cs ∧
    ((cellOperands cs q).map (fun o => o.digits.length)).sum = cs.length*(l.gadgets*l.countWidth)+teamWeighted cs := by
  induction cs generalizing q with
  | nil => simp [cellOperands,teamWeighted]
  | cons c cs ih =>
    obtain ⟨rows,digits⟩ := ih (c.after q)
    simp only [cellOperands,List.length_append,ReportCell.operands,List.map_append,List.sum_append,rows,digits,
      List.length_ofFn,bundleOperands_length,bundle_digits,List.map_ofFn,Function.comp_def,Frame.countRow,
      Frame.countDigits,List.length_reverse,ReportCell.countFrame,List.length_cons,teamWeighted,
      List.map_cons,List.sum_cons]
    simp only [List.ofFn_const,List.sum_replicate,nsmul_eq_mul,Nat.cast_id,Nat.succ_mul]
    unfold teamWeighted at rows digits
    constructor <;> omega

/-- One true physical cube record adds one descriptor and one bit dereference to
the preceding owned-cell data. Relocating its data pointers does not alter these lengths. -/
theorem materialize_charge {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (vertices : ℕ) (record : Fin vertices → Operand) (cube : ∀ j, (record j).digits.length=1)
    (pub powers : ℕ) (countFields : cs.length*(l.gadgets+l.gadgets*l.countWidth) ≤ pub)
    (use : teamWeighted cs ≤ powers) :
    let os := cellOperands cs q ++ List.ofFn record
    DiagonalTallyMaterialize.setup.slots+21*os.length+8*(os.map (fun o => o.digits.length)).sum+1 ≤
      DiagonalTallyMaterialize.setup.slots+1+21*pub+29*(powers+vertices) := by
  intro os
  obtain ⟨rows,digits⟩ := actual_operand_sizes cs q
  have one : ((List.ofFn record).map (fun o => o.digits.length)).sum = vertices := by
    simp [List.map_ofFn,Function.comp_def,cube]
  dsimp only [os]
  rw [List.length_append,rows,List.length_ofFn,List.map_append,List.sum_append,digits,one]
  rw [Nat.mul_add] at countFields
  omega

/-- Exact common constants for the ordinary global control and task-row producers.
Both scan the global cell array once. -/
theorem header_task_charge (cells : ℕ) :
    CellControlRows.setup.slots+cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots+
      (TypedTaskBuilder.setup.slots+cells*(TypedTaskBuilder.body.slots+1)+2) ≤ 512*(cells+1) := by
  have a : CellControlRows.setup.slots+1+CellControlRows.finish.slots+TypedTaskBuilder.setup.slots+2 ≤ 512 := by decide
  have b : CellControlRows.body.slots+1+(TypedTaskBuilder.body.slots+1) ≤ 512 := by decide
  have h := Nat.mul_le_mul_left cells b
  rw [Nat.mul_add] at h
  omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyAlign

/-! # Aligning the sparse records before the fixed-address residue query -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyMaterialize

/-- Frame word 34 initially names the length-only local subtotal bank. Move the record
start back by two words per actual operand. Subsequent allocation restores the fixed
subtotal pointer by adding exactly this runtime record length. -/
def alignTallies : Code := .block [readFrame 48 60 61 34,readFrame 49 60 61 35,
  .binary .add 49 49 49,.binary .sub 48 48 49,writeFrame 48 60 61 34]

/-- Native address alignment before materialization. All earlier input words apart from
the destination pointer remain available to the subsequent indirect reads. -/
theorem alignTallies_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base count : ℕ) (hb : (m ((pub 0).val+34)).val=base)
    (hc : (m ((pub 0).val+35)).val=count) (room : (pub 0).val+35<2^w) (fit : 2*count ≤ base) :
    ∃ es t mt, Runs pub mac alignTallies s m es t mt ∧ traceCost es ≤ alignTallies.slots ∧
      readings mt=Function.update (readings m) ((pub 0).val+34) (base-2*count) ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) := by
  let z := NatState.ofWords s m
  have bl : base<2^w := hb ▸ (m ((pub 0).val+34)).isLt
  have safe : alignTallies.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [alignTallies,readFrame,writeFrame,Code.block,Code.fixedSafe,
      Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,Function.update,
      NatState.ofWords,z,readings,hb,hc]; omega
  obtain ⟨es,t,mt,r,cost,eq⟩ := alignTallies.runFixed pub mac s m safe
  have e := congrArg NatState.mem eq
  refine ⟨es,t,mt,r,cost,?_,ordinary_run (by decide) r⟩
  simpa (config := {decide := true}) [alignTallies,readFrame,writeFrame,Code.block,Code.fixedEval,
    Code.evalNat,addressOp,Function.update,NatState.ofWords,z,readings,hb,hc,two_mul] using e

/-- The length-only local-bank endpoint replaces just the initial records pointer
of the same ordinary source frame. -/
def Arena.alignedSeed {w : ℕ} (a : Arena) (pub : Arg → Word w) (m : Memory w) (p : ℕ) : Prop :=
  ({a with fresh := a.fresh+2*a.count} : Arena).seed pub m p

/-- The single native pointer update supplies exactly the ordinary allocator's expected input. -/
theorem Arena.seed_after_align {w : ℕ} (a : Arena) (pub : Arg → Word w) (m mt : Memory w)
    (p : ℕ) (before : a.alignedSeed pub m p)
    (image : readings mt=Function.update (readings m) ((pub 0).val+34) a.fresh) : a.seed pub mt p := by
  obtain ⟨dim,_,count,raw,teams,team,width,ptr,hw⟩ := before
  have read (j : ℕ) : (mt ((pub 0).val+j)).val=(Function.update (readings m) ((pub 0).val+34) a.fresh)
      ((pub 0).val+j) := congrFun image _
  simp [Arena.seed,read,Function.update,readings,dim,count,raw,teams,team,width,ptr,hw]

end DiagonalTallyRAM

namespace DiagonalTallyAllocation

open DiagonalTallyRAM

/-- The true scatter-record interval ends at the fixed subtotal address on every history. -/
def AfterTasks.arenaFor (a : AfterTasks) (count raw dim teams team width : ℕ) : Arena :=
  ⟨a.localBase-2*count,raw,dim,count,teams,team,width⟩

/-- Every prior physically emitted descriptor precedes the dynamically aligned record array. -/
theorem AfterTasks.arena_lower (a : AfterTasks) {count : ℕ} (bound : count ≤ a.bound.operands)
    (raw dim teams team width : ℕ) :
    a.fresh ≤ (a.arenaFor count raw dim teams team width).fresh := by
  change a.fresh ≤ a.fresh+2*a.bound.operands-2*count
  omega

/-- The local subtotal and entry-reader addresses depend only on the public length parameters.
In particular every legal history with the same dimensions uses the identical Fourier query bank. -/
theorem AfterTasks.fixed_outputs (a : AfterTasks) {count : ℕ} (bound : count ≤ a.bound.operands)
    (raw dim teams team width w : ℕ) :
    let ar := a.arenaFor count raw dim teams team width
    ar.frame.localBase=a.localBase ∧ ar.frame.claims=a.localBase+dim ∧
      ar.frame.totals=a.localBase+dim+teams*dim+dim ∧
      (ar.bitFrame w).dst=a.localBase+dim+teams*dim+dim+dim+1 := by
  have hb : 2*count ≤ a.localBase := by unfold localBase; omega
  simp [arenaFor,Arena.frame,Arena.bitFrame,Nat.sub_add_cancel hb]

/-- The length-only upper endpoint supplies the complete arithmetic arena bound. -/
theorem AfterTasks.arena_fits (a : AfterTasks) {count raw dim teams team width w frame : ℕ}
    (countBound : count ≤ a.bound.operands) (dir : frame+45 ≤ a.fresh)
    (rawBefore : raw+teams*dim*width ≤ a.fresh)
    (endFit : a.localBase+dim+teams*dim+dim+dim+1+dim*w<2^w)
    (teamFit : team<teams) (teamsFit : teams<2^w) (widthFit : width ≤ w) (wpos : 0<w) :
    (a.arenaFor count raw dim teams team width).Fits w frame := by
  have lo := a.arena_lower countBound raw dim teams team width
  have out := (a.fixed_outputs countBound raw dim teams team width w).2.2.2
  exact ⟨dir.trans lo,rawBefore.trans lo,by rw [out]; exact endFit,teamFit,teamsFit,widthFit,wpos⟩

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellTeamSignedScales

/-! # Absorbing true cell preparation and original unary occurrences into the team clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open TeamScales VPVNP ParseTable CellPacketGeometry

/-- In the actual degree-`n` coefficient chart the number of batch/parameter pairs
fits the replication budget of the stretched sequence. -/
theorem chart_pairs_le (k s r R : ℕ) (teams : R ≤ k+1) (rep : (k+1+s+2)^24 ≤ r) :
    R*Branch.parameterCount (2*(k+1)) k s ≤ r := by
  let n := k+1
  let M := n+s+2
  have two : 2 ≤ M := by dsimp [M]; omega
  have small : n ≤ M := by dsimp [M]; omega
  have vars : 2*n+s+1 ≤ 2*M := by dsimp [M]; omega
  have par : Branch.parameterCount (2*n) k s ≤ (2*n+s+1)*(2*n) + n^2*(2*n+s+1)^3 := by
    simpa only [Branch.parameterCount,Fintype.card_fin] using parameter_count_le (Fin (2*n)) k s
  have deg : M^2 ≤ M^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have factor : 12 ≤ M^4 := (by decide : 12 ≤ 2^4).trans (Nat.pow_le_pow_left two 4)
  have coeff : Branch.parameterCount (2*n) k s ≤ 12*M^5 := calc
    _ ≤ (2*M)*(2*M)+M^2*(2*M)^3 := par.trans (by gcongr)
    _ ≤ _ := by nlinarith only [deg]
  calc
    R*Branch.parameterCount (2*(k+1)) k s ≤ M*(12*M^5) := Nat.mul_le_mul (teams.trans small) coeff
    _ ≤ M*(M^4*M^5) := Nat.mul_le_mul_left M (Nat.mul_le_mul_right _ factor)
    _ = M^10 := by ring
    _ ≤ M^24 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ r := rep

/-- The request-count bit width in Section 11 fits the true logarithmic address
scale. This includes the final `+1` inside the binary ceiling. -/
theorem request_bits_le {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    Nat.clog 2 (r*(2*n-1)+1) ≤ logWidth r n := by
  have h : (2*n-1)+1=2*n := by omega
  have step : r*((2*n-1)+1)=r*(2*n-1)+r := by ring
  rw [h] at step
  have rep : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  rw [rep]
  apply Nat.clog_mono_right
  rw [Nat.mul_comm (2*n)]
  omega

/-- The global number of potential expanded power positions is paid by one
logarithmic factor times the true batch length. -/
theorem chart_power_le (k s r R : ℕ) (hr : 1 ≤ r) (teams : R ≤ k+1) (rep : (k+1+s+2)^24 ≤ r) :
    R*(Branch.parameterCount (2*(k+1)) k s*Nat.clog 2 (r*(2*(k+1)-1)+1)) ≤ r*logWidth r (k+1) := by
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul (chart_pairs_le k s r R teams rep) (request_bits_le (by omega) hr)

/-- Summing the native prepared-call and report allowances from the physical
geometry, ownership, incoming bits and power-slot bounds. -/
theorem signed_cell_charge {p d w X R H B global localCount U prep reports : ℕ}
    (fit : global ≤ 2^p) (localFit : localCount ≤ global)
    (units : U ≤ 2*(w+1)*(2^p+2^d)+18*(w+1)*X+3*X+2*(1000000*X/256)+R*(H*B))
    (prepared : prep ≤ 64+11*global+100*localCount+308*U)
    (occurrence : reports ≤ 54+79*localCount+105*2^p+516*X+131*(R*(H*B))) :
    prep+reports ≤ 1200*((w+1)*(2^p+2^d)) + 700000000*((w+1)*X) + 439*(R*(H*B)) := by
  have big := Nat.div_le_self (1000000*X) 256
  have pub : 2^p ≤ (w+1)*(2^p+2^d) := (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ (by omega))
  have one := Nat.one_le_two_pow (n:=p)
  have live : X ≤ (w+1)*X := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.mul_assoc 2] at units
  rw [Nat.mul_assoc 18] at units
  omega

/-- Charge fixed multiples of the public geometry work, the live exterior bits and
the original parameter positions to the true logarithmic team scale. -/
theorem cell_scale (publicFactor liveFactor useFactor : ℕ) (p d k u b w a D n r R : ℕ) (α ξ A L : ℝ)
    (hL : 0 ≤ L) (hn : 1 ≤ n) (hr : 1 ≤ r) (hξ : ξ ≤ 1) (hD : 1 ≤ D)
    (bw : 1 ≤ b) (ww : 1 ≤ w)
    (geo : (GeometryAdviceRate.ticks k u (Total p d) b w : ℝ) ≤ A*publicWork a α r n R)
    (words : (w:ℝ)+1 ≤ L*(logWidth r n:ℝ)^D)
    (positions : ℕ) (origin : positions ≤ r*logWidth r n) (cost : ℕ)
    (physical : cost ≤ publicFactor*((w+1)*(2^p+2^d)) + liveFactor*((w+1)*exterior ξ r n) + useFactor*positions) :
    (cost : ℝ) ≤ publicFactor*A*publicWork a α r n R+(liveFactor*L+useFactor)*localWork a D α ξ r n R := by
  let X : ℝ := exterior ξ r n
  let scale : ℝ := (logWidth r n:ℝ)^D
  have geot := TypedBatch.geometry_words_le_ticks p d k u b w bw ww
  have g : (((w+1)*(2^p+2^d):ℕ):ℝ) ≤ A*publicWork a α r n R :=
    (by exact_mod_cast geot : (((w+1)*(2^p+2^d):ℕ):ℝ) ≤ (GeometryAdviceRate.ticks k u (Total p d) b w:ℝ)).trans geo
  have xp : 0 ≤ X := by dsimp [X]; positivity
  have npos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have oneWidth : 1 ≤ width n (1-ξ) :=
    Nat.le_floor (by simpa using Real.one_le_rpow npos (sub_nonneg.mpr hξ))
  have rx : (r:ℝ) ≤ X := by
    dsimp only [X]
    exact_mod_cast (Nat.le_mul_of_pos_right r oneWidth : r ≤ exterior ξ r n)
  have logs : 1 ≤ (logWidth r n:ℝ) := by exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1
  have pow : (logWidth r n:ℝ) ≤ scale := by simpa only [pow_one] using pow_le_pow_right₀ logs hD
  have locBound : X*scale ≤ localWork a D α ξ r n R := by
    unfold localWork
    change X*scale ≤ (X+((Routing.labelCount a α n:ℝ)+R)^10)*scale
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by dsimp [scale]; positivity)
  have charged : ((w:ℝ)+1)*X ≤ L*localWork a D α ξ r n R := calc
    _ ≤ (L*scale)*X := mul_le_mul_of_nonneg_right words xp
    _ = L*(X*scale) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left locBound hL
  have use : (positions:ℝ) ≤ localWork a D α ξ r n R := calc
    _ ≤ (r:ℝ)*(logWidth r n:ℝ) := by exact_mod_cast origin
    _ ≤ X*scale := mul_le_mul rx pow (by positivity) xp
    _ ≤ _ := locBound
  have h : (cost:ℝ) ≤ publicFactor*(((w+1)*(2^p+2^d):ℕ):ℝ)+liveFactor*(((w:ℝ)+1)*X)+useFactor*positions := by
    dsimp only [X]; exact_mod_cast physical
  have pbound := mul_le_mul_of_nonneg_left g (show 0 ≤ (publicFactor:ℝ) by positivity)
  have lbound := mul_le_mul_of_nonneg_left charged (show 0 ≤ (liveFactor:ℝ) by positivity)
  have ubound := mul_le_mul_of_nonneg_left use (show 0 ≤ (useFactor:ℝ) by positivity)
  linarith only [h,pbound,lbound,ubound]

/-- Applying the public geometry allowance and the logarithmic word-width bound to
the signed native cell clocks at the rounded exterior scale. -/
theorem signed_cell_scale (p d k u b w a D n r R : ℕ) (α ξ A L : ℝ)
    (hL : 0 ≤ L) (hn : 1 ≤ n) (hr : 1 ≤ r) (hξ : ξ ≤ 1) (hD : 1 ≤ D)
    (bw : 1 ≤ b) (ww : 1 ≤ w)
    (geo : (GeometryAdviceRate.ticks k u (Total p d) b w : ℝ) ≤ A*publicWork a α r n R)
    (words : (w:ℝ)+1 ≤ L*(logWidth r n:ℝ)^D)
    (positions : ℕ) (origin : positions ≤ r*logWidth r n) (cost : ℕ)
    (physical : cost ≤ 1200*((w+1)*(2^p+2^d)) + 700000000*((w+1)*exterior ξ r n) + 439*positions) :
    (cost : ℝ) ≤ 1200*A*publicWork a α r n R+(700000000*L+439)*localWork a D α ξ r n R := by
  simpa using cell_scale 1200 700000000 439 p d k u b w a D n r R α ξ A L hL hn hr hξ hD bw ww
    geo words positions origin cost physical
end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeTimedArenaSchedule

/-! # The selected residue reader's two native modes on the calibrated schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM TeamScales TeamContraction TeamContraction.ProcessorSlots
open Branch Crossing MvPolynomial RoutingISA RoutingISA.Evaluator TeamSite Filter
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {G : PaidIdentity F D m}
variable {S : PackedHistoryCircuit.Normalized.SiteSchedule G}
variable {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}
variable {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

set_option maxRecDepth 4500 in
/-- On the true joint length sequence, the selected residue reader's packet and
the ordinary scalar bank fit on every team. Its sewn contraction therefore has
exactly the reference and positive evaluator terms, simultaneously for every chart,
placement of the remaining evaluator fields, private site descriptions and live pin. -/
theorem JointSchedule.eventually_chosen_packet_modes (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ)
    {Qstate Γ : Type} [Fintype Qstate] {μ g : ℕ} (eval : Code) (he : eval.withoutAccept = true)
    (lib : Fin 8 → Macro Qstate Γ μ g) (mark : Fin 8 → Γ) (distinct : ∀ i, (lib i).alphabet.blank ≠ mark i) :
    let P := (withStartup eval).program
    let physical := TimedProcessor.machine P lib mark
    let ξ := (s.τ:ℝ)/5
    ∀ᶠ t : ℕ in atTop, let n := t+1
      let r := stretch b.ρ n
      let H := b.physical
      let W := H.word n
      let R := H.teamsPred n
      let T := f (adviceScale b.σ b.ρ n)
      let e := Wires.sortExponent (block ξ n)
      ∃ geo : Scale physical ((withStartup eval).slots+1) 64 32 s.α ξ r n R W e,
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r (H.multBits n) (H.tally n) W (T+6)),
        reader.charge ≤ c*(T+1)^k → ∀ (L : Routing.WireLayout (R+1) r (H.link n)), 0 < L.header →
        let free := freeWidth physical s.α 32 64 r W n
        let arena := programArena physical R r W n free (link ξ (R+1) n) L.header reader.packetBitCount
        ∀ (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word W),
          AllocatedPacketModes eval lib mark geo L.header reader.packetBitCount
            (fun u => reader.packetAt (ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u))) := by
  intro P physical ξ
  have τpos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have positive : 0 < ξ := by dsimp [ξ]; positivity
  have small : ξ ≤ 1 := by dsimp [ξ]; linarith [s.tau_small,s.alpha_small]
  have eta : 2*(s.α:ℝ) ≤ 1-ξ := by dsimp [ξ]; linarith [s.tau_small,s.alpha_small]
  filter_upwards [eventually_modes_of_geometry positive small eta eval he lib mark distinct,
    (tendsto_add_atTop_nat 1).eventually ((b.program.table P lib physical).stretched b.rho_omega.le),
    (tendsto_add_atTop_nat 1).eventually (b.eventually_lengths 0),
    (tendsto_add_atTop_nat 1).eventually (b.eventually_physical_arena (G:=G) (aux:=aux) (q:=q) f hf c k P lib physical)]
    with t modes tables sizes room
  intro n r H W R T e
  have hn : 1 ≤ n := Nat.succ_pos t
  have teamBound : R+1 ≤ width n (2*(s.α:ℝ)) := Nat.le_floor sizes.teams.2
  have linkEq : H.link n = link ξ (R+1) n := by
    dsimp only [H,R,ξ]
    rw [(b.sizes hn).1]
    rfl
  have geo : Scale physical ((withStartup eval).slots+1) 64 32 s.α ξ r n R W e := tables R
  have identity := modes s.α R r W e (stretch_one ..) teamBound geo
  refine ⟨geo,?_⟩
  intro l size ord common chart prime alg reader charge L hdr free arena valuation entry totals extension
  have three := L.three
  let edge : Routing.Block (R+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have hcap : L.header ≤ r*H.link n := by have := L.fits edge; omega
  obtain ⟨copies,_,ceiling⟩ := room chart reader charge L.header hcap
  have allocated : arena.next+r*n < 2^W := by
    dsimp only [arena,programArena]
    rw [←linkEq]
    exact ceiling
  exact identity.allocated eval lib mark geo L.header reader.packetBitCount _
    three hdr (linkEq ▸ hcap) (fun u => (reader.packetAt_length _).le) copies
    ((Nat.le_add_right arena.next (r*n)).trans_lt allocated)

end Diagonal

end BorderVNP
end Computability
end OAI

end
