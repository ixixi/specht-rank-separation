module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0480
public import OAI.Computability.BorderVNP.PlaneProof.S0434B
public import OAI.Computability.BorderVNP.PlaneProof.S0467B
public import OAI.Computability.BorderVNP.PlaneProof.S0480B
public import OAI.Computability.BorderVNP.PlaneProof.S0321
public import OAI.Computability.BorderVNP.PlaneProof.S0370
public import OAI.Computability.BorderVNP.PlaneProof.S0474
public import OAI.Computability.BorderVNP.PlaneProof.S0426B
public import OAI.Computability.BorderVNP.PlaneProof.S0474B
public import OAI.Computability.BorderVNP.PlaneProof.S0481
public import OAI.Computability.BorderVNP.PlaneProof.S0194

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FragmentRowsPublishedRoom

/-! # Native fragment allocation from the genuine routing and cell publications

The raw delivery scan uses the compacted rows at the reserved base. The
geometry supplies the cable endpoint ordinals and all cell lengths. The
cube's cell-bank writer supplies the physical pointers. Every output then
fits under the one signed-task word bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open BorderVNP.Cube Packing Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open DiagonalTallyAllocation DiagonalResidueRAM GeometryAdvice

/-- The final signed high-water word bounds the whole sparse fragment arena. -/
theorem fragment_limit_le (a : SignedTaskArena.Layout) (w u v k : ℕ) :
    a.fragments.limit ≤ a.endAddress w u v k := by
  have pre : a.fragments.limit ≤ a.before.limit := by
    rw [a.before.footprint]; change a.before.start ≤ _; omega
  have middle : a.before.limit ≤ a.after.start := by
    change a.before.limit ≤ a.before.limit+3*a.cube.cells+7*a.cube.cells+
      a.p.scratchStride*a.cube.cells+a.p.burstStride*a.cube.cells
    omega
  have upper : a.after.start ≤ a.after.localBase := by
    rw [AfterTasks.localBase,a.after.footprint]; omega
  exact (pre.trans (middle.trans upper)).trans (by
    dsimp only [SignedTaskArena.Layout.endAddress,SignedTaskArena.Layout.entry,gateBase,
      SignedTaskArena.Layout.valuation,SignedTaskArena.Layout.tallyBits]; omega)

variable {w head J A s n d k D : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (a : SignedTaskArena.Layout) (N : Network D P bits) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cube.cables) (portID : P ↪ Fin n)
    (F : Fields s a.cube.cables n a.cube.cells d k w σ) {x : σ → Bool}
    {old : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val = c.val)
    (fits : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (stride : ∀ c, suppliedSize N cell c ≤ a.cube.cellStride)
    (dir : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (raw profile gates words width W tail : ℕ)

local notation "firstFree" => raw+7*dir.candidates
local notation "origin" => Allocation.dest firstFree profile gates words width
local notation "geoEnd" => Allocation.stop firstFree profile gates words width W
local notation "control" => controlsBase origin a.cube.cables a.cube.cells J A

include rep codes fits stride
set_option maxHeartbeats 700000 in
/-- The actual preserved native routing and bank images discharge all
range and data-dependent source conditions for the fragment ISA program. -/
theorem fits_of_publication {geo input scheduled written mem : ℕ → ℕ} {readerIn readerGuess readerGates teams : ℕ}
    (word : a.endAddress W readerIn readerGuess readerGates < 2^W) (cube : a.cube.header.header = geoEnd)
    (complete : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells J A+
      ((a.cube.cells+(J+a.cube.cells))+(37+tail))) ≤ words)
    (header : RoutingOutputs.Header head origin a.cube.cables a.cube.cells J mem)
    (ctrl : mem (head+92)=control) (ctrl28 : mem (control+28)=a.controls 28)
    (base : head+112 ≤ raw) (rawAt : mem (head+8)=raw)
    (count : mem (head+9)=(dir.directory pp lp).length) (capacity : (dir.directory pp lp).length ≤ a.cube.maxRows)
    (host : mem (head+72)=a.cube.hostDirectory)
    (image : RoutingOutputs.Image F old ports x origin geo)
    (keep : ∀ z, origin ≤ z → z<origin+5*a.cube.cables+a.cube.cells → mem z=geo z)
    (axis : Fin (a.cube.n+1)) (assigned : CubeArena.DirectoryImage a.cube head control axis teams input scheduled written)
    (banks : ∀ c<a.cube.cells, mem (a.cube.hostDirectory+c*2+1) = written (a.cube.hostDirectory+c*2+1))
    (endpoints : LabelIndex.Endpoints (LabelIndex.layout head mem) mem) :
    (Layout.fromFrame head mem).Fits W mem := by
  have dataRoom := dir.directory_length_le pp lp
  have rawOrigin : firstFree ≤ origin := by dsimp only [Allocation.dest,Allocation.temp]; omega
  have limit := (fragment_limit_le a W readerIn readerGuess readerGates).trans_lt word
  have geometry := controls_before_header (fresh:=firstFree) (u:=profile) (k:=gates) (b:=width) (w:=W) complete
  have cable := FiniteEvaluator.CubeAllocation.host_ends_positive a.cube head mem N cell aux siteID edgeID portID F
    rep codes fits stride header image (fun z h₁ h₂ => keep z h₁ (by omega))
  apply fits_in_arena a mem header ctrl (ctrl ▸ ctrl28) host (by omega) (by rw [rawAt,count]; omega)
    (cube ▸ geometry) limit (count ▸ capacity) cable endpoints
  · intro i hi
    let j : Fin a.cube.cells := ⟨i,hi⟩
    have rel := header.ends
    have ctr := header.edges
    change mem (mem (head+87)+2*mem (head+7)+i) ≤ a.cube.cellStride
    rw [rel,ctr]
    have addr : (bases origin a.cube.cables a.cube.cells J).ends+2*a.cube.cables+i =
      (bases origin a.cube.cables a.cube.cells J).supplied+i := by dsimp only [bases]; omega
    rw [addr,keep _ (by dsimp only [bases]; omega) (by dsimp only [bases]; omega)]
    exact ((image.suppliedAt j).trans (SuppliedOffsets.cell_size N cell aux siteID edgeID portID F rep fits j)).le.trans (stride j)
  · intro c hc
    rw [Nat.mul_comm 2 c,banks c hc]
    exact (assigned.hostRows c hc).2

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedReaderRoom

/-! # Uniform startup and continuation addresses for the actual lead reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open TeamContraction.ProcessorSlots

/-- All four startup sources lie below the true serialized totals bank
whenever the true geometric workspace follows startup. -/
theorem Layout.reader_room (l : Layout) (A : StartupArena) {w u v gates pins : ℕ}
    (geometry : A.next ≤ l.cube.header.header) (indices : pins ≤ A.count)
    (packet : (6+3*gates+u)*w ≤ A.copied) (endFit : l.endAddress w u v gates < 2^w) :
    A.frame+30<2^w ∧ A.ibase+pins ≤ l.tallyBits ∧ A.hbase+pins ≤ l.tallyBits ∧
      A.dense+(6+3*gates+u)*w ≤ l.tallyBits := by
  have H : A.next ≤ l.cube.packetEnd := by
    unfold CubeArena.Layout.packetEnd CubeHeaderInstall.bankStop CubeHeaderInstall.Inputs.packetBase
    omega
  have start : A.next ≤ l.before.start := by
    have sep := l.cube.separated
    have upto : A.next ≤ l.cube.stop := by
      have pb : l.cube.pairBase ≤ l.cube.cellBank := by unfold CubeArena.Layout.cellBank; omega
      omega
    apply (upto.trans _).trans l.constants_le_before
    unfold CubeConstants.arenaEnd CubeConstants.idBase
    omega
  have free : l.before.start ≤ l.after.fresh := by
    have before : l.before.start ≤ l.before.limit := by rw [l.before.footprint]; omega
    have between : l.before.limit ≤ l.after.start := by
      change l.before.limit ≤ l.before.limit+3*l.cube.cells+7*l.cube.cells+
        l.p.scratchStride*l.cube.cells+l.p.burstStride*l.cube.cells
      omega
    have after : l.after.start ≤ l.after.fresh := by rw [l.after.footprint]; omega
    exact before.trans (between.trans after)
  have next : A.next ≤ l.tallyBits := (start.trans free).trans (by
    unfold tallyBits DiagonalTallyAllocation.AfterTasks.localBase
    omega)
  have last : l.tallyBits < 2^w := by
    unfold endAddress entry valuation DiagonalResidueRAM.gateBase at endFit
    omega
  have dense : A.dense+A.copied ≤ A.next := by
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase StartupArena.broadcastBase
    omega
  have hI : A.ibase+pins ≤ A.next := by unfold StartupArena.next StartupArena.hbase; omega
  have hH : A.hbase+pins ≤ A.next := by unfold StartupArena.next; omega
  have f : A.frame+30 ≤ A.dense := by unfold StartupArena.dense; omega
  exact ⟨f.trans_lt ((Nat.le_add_right A.dense A.copied).trans dense |>.trans next |>.trans_lt last),
    hI.trans next,hH.trans next,((Nat.add_le_add_left packet A.dense).trans dense).trans next⟩

end RoutingISA.SignedTaskArena

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM CompactMachine CellMacro.Generator BorderVNP.Cube

variable {dim b h K s n w : ℕ} {id : TableEntry dim b h K s → ℕ} {gen : Fragment IO}

/-- A positive team's actual selected completion reaches the same bank as
the chronological natural-column computation on its prepared input. -/
theorem finish_matches (S : PositiveTeam id gen n w) (p : S.Prefix) (ok : S.tallyReturns p)
    {es t mt} (run : Runs S.pub (install gen n S.routines) (finishExpansion signedOccurrences)
      (cellBank S.pub (install gen n S.routines) p.2.val.2.1 p.2.val.2.2) p.2.val.2.2 es t mt) :
    (S.finish p ok).val.1=es ∧ (S.finish p ok).val.2.1=t ∧ (S.finish p ok).val.2.2=mt :=
  (S.finish p ok).property.unique_of_deterministic (by decide) run

end RoutingISA.Evaluator.PositiveTeam

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalStagedHistorySource

/-! # The real post-sewing chronological source on the final staging bus -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.CellAddressCircuit VPVNP.VerifierNetwork
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0434B (oldWire staged_old)

variable {Z H Out Γ : Type} [Fintype Z] [Fintype H] [Fintype Out] [Fintype Γ]
    {s w : ℕ} (history : Frame ((Z ⊕ Bool) ⊕ H) Out)

/-- Read the original geometry and the retained history while the same input
also exposes the newly computed post-sewing site extent. -/
noncomputable def stagedHistory : Frame (StagedWires Z s w ⊕ H) Out :=
  history.subst (Frame.initial (Sum.map oldWire id))

@[simp] theorem stagedHistory_size :
    (stagedHistory (s:=s) (w:=w) history).size = history.size := by
  simp [stagedHistory]

/-- The projected chronological bank reads exactly its original shared
inputs on every execution of the actual new-extent computation. -/
theorem stagedHistory_eval {m n C d k : ℕ} (F : Fields s m n C d k w (Z ⊕ Bool))
    (source : Frame Γ (Z ⊕ Bool)) (x : Γ → Bool) (h : H → Bool) :
    (stagedHistory history).eval (Sum.elim ((stagedSource F source).eval x) h) =
      history.eval (Sum.elim (source.eval x) h) := by
  funext o
  simp only [stagedHistory,Frame.subst_eval]
  congr 1
  funext z
  rcases z with z | z
  · exact (Frame.initial_eval ..).trans (staged_old F source x z)
  · exact Frame.initial_eval ..

end PackedHistoryCircuit.TerminalCells

namespace Packing.SewnField.Grid

open Crossing Inherited FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open CellAddressCircuit VPVNP.VerifierNetwork Shortening.PublicCapacity PackedHistoryCircuit.Normalized.SelectedSchedule
open PackedHistoryCircuit.TerminalCells

variable {R r t pins link inner n V groups copies : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
    {σ Geo : Type} [Fintype σ] [Fintype Geo] (shape : Shape) {C k w W : ℕ}
    (F : Fields shape.sites shape.edges (groups*V) C w k w σ) (name : ℕ → ℕ → ℕ)
    (present : Fin shape.edges → σ) (previous : Format) (original : ℕ)

/-- The actual history input for the signed packet on the staged bus. Both
the old-cable and team/tile operands have already been included in this bound. -/
theorem staged_physical_history_cubic (hw : w≤W)
    (logs : Nat.clog 2 (routingRows shape C original ((R+1)*V)) ≤ W) :
    let raw := physicalOperands G hV count hg small F name present
    let old := Sewn.terminalHistory (Geo:=Geo) previous F.sites raw
    (stagedHistory (s:=shape.sites) (w:=w) old).size ≤
      1463400*routingRows shape C original ((R+1)*V)*(W+1)^3 := by
  simpa only [stagedHistory_size] using
    terminal_physical_history_cubic (Geo:=Geo) G hV count hg small shape F name present previous original hw logs

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedPublishedSections

/-! # Sizes and absolute source intervals for the emitted history packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Packing.Inherited.FrozenTape CellSparse.Packet CellPacketGeometry.SiteWords
open scoped BigOperators Classical

/-- The source charge includes the padded roster (with its unused marker),
the complete lengths of both row banks, and both words of every typed
report length. The actual segmented count scan consequently fits its native
word for every receiver and for the spare. -/
theorem terminal_source_counts {R B U V E Orig : Type} [Fintype E] {a C w : ℕ}
    (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (rep : Fin (C+1) → List (List E))
    (room : sourceVolume S L boxes rep < 2^w) :
    (roster a S L).length < 2^w ∧ S.rows.length+L.rows.length < 2^w ∧
      (∑ i, (boxes i).length) < 2^w ∧
      (∀ c, (rep c).length < 2^w) ∧ (∀ c v, v ∈ rep c → v.length < 2^w) := by
  have rowLength (rs : List (List E)) : rs.length ≤ (rs.map (fun r => 1+r.length)).sum := by
    induction rs with
    | nil => rfl
    | cons s ss ih => simp only [List.map_cons,List.length_cons,List.sum_cons]; omega
  have vectorLength (rs : List (List E)) (r : List E) (mem : r ∈ rs) : r.length ≤ (rs.map (fun v => 1+v.length)).sum := by
    induction rs with
    | nil => cases mem
    | cons s ss ih =>
      rcases List.mem_cons.mp mem with rfl | h
      · simp only [List.map_cons,List.sum_cons]; omega
      · exact (ih h).trans (Nat.le_add_left _ _)
  have forCell (c : Fin (C+1)) : (1+((rep c).map (fun r => 1+r.length)).sum) ≤
      ∑ j, (1+((rep j).map (fun r => 1+r.length)).sum) :=
    Finset.single_le_sum (f:=fun j => 1+((rep j).map (fun r => 1+r.length)).sum)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
  unfold sourceVolume at room
  simp only [roster,List.length_append,List.length_map,List.length_finRange,List.length_cons,List.length_nil]
  exact ⟨by omega,by omega,by omega,fun c => by have := forCell c; have := rowLength (rep c); omega,
    fun c v hv => by have := forCell c; have := vectorLength (rep c) v hv; omega⟩

end CellPacketGeometry.History

namespace CellPacketGeometry.History.Native

open CellSparse Packet Packet.Source RoutingISA RoutingISA.Evaluator RoutingISA.CellPacket GeometryFrameEncoding
open scoped Classical

/-- On the actual public permutation the source words of the real cell have
the advertised contiguous RAM interval. Every location the compactor reads
is above both changed frame/control words and below the descriptor sort. -/
theorem Published.ordinary_region {S Orig E : Type} {C p d ctl H frame : ℕ}
    {G : SiteWords.Directory S Orig (C+1)} {ptr : Orig → E} {arg : E → ℕ} {mem : ℕ → ℕ}
    (out : Published G p d (ctl+37) H ptr arg mem) (order : frame+112 ≤ ctl) (c : Fin C) :
    let words := (plan (G.privateWires c.castSucc) (G.cellBoxes c.castSucc) (G.cellRecords c.castSucc)
      (G.reports c.castSucc)).flatMap Part.publicBuffer
    ∃ hf : C+1+G.words.length+(C+1) ≤ 2^p,
      let reg := sectionRange mem (ctl+37) (Markers.start hf c.castSucc) (Markers.stop hf c.castSucc)
      reg.2=words.length ∧ WordsAt mem reg.1 words ∧ reg.1+words.length ≤ descriptorBank (ctl+37) p ∧
        ∀ addr ≥ reg.1, addr ≠ frame+90 ∧ addr ≠ ctl+29 := by
  intro words
  obtain ⟨hf,hs,π,buf⟩ := out
  refine ⟨hf,?_⟩
  intro reg
  have raw := buf.publicWords c.castSucc
  exact ⟨raw.1,raw.2,ScheduleClock.publicSection_end buf c.castSucc,fun addr bound => by
    change ctl+37+_+1 ≤ addr at bound
    omega⟩

end CellPacketGeometry.History.Native

namespace PackedHistoryCircuit.Retained

open CellPacketGeometry Packing.RoutingOutputs GeometryAdvice

/-- Word representability of the actual two packet sorts from the charged
native allocation. The extent used here includes the routing rows, private
views, and every real scalar control before the packet. -/
theorem packet_allocation_room (fresh reserve gates edges cells original live controls p d field w : ℕ) :
    let outputs := edges*3+(count edges cells original live+((cells+(original+cells))+(controls+Total p d)))
    let dest := Allocation.dest fresh reserve gates outputs field
    let start := packetBase dest edges cells original live controls
    Allocation.stop fresh reserve gates outputs field w < 2^w →
      start+2^p < 2^w ∧ 2^d ≤ 2^w ∧ start+Total p d < 2^w := by
  intro outputs dest start stop
  have limit : dest+outputs < 2^w := by
    change dest+outputs+_+_ < _ at stop
    omega
  have span : start + Total p d = dest+outputs := by
    dsimp only [start,outputs,packetBase,controlsBase,bases,count]
    omega
  change start+2^p < _ ∧ 2^d ≤ _ ∧ start+((2^p+2^p)+(2^d+2^d)) < _
  change start+((2^p+2^p)+(2^d+2^d))=dest+outputs at span
  have publicPositive : 0 < (2:ℕ)^p := by positivity
  have descriptorPositive : 0 < (2:ℕ)^d := by positivity
  omega

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalGridReportRoom

/-! # Length bounds for every marked report on the chosen signed grid -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace Diagonal

open Filter Crossing Branch TeamScales PackedHistoryCircuit.Normalized
open scoped Classical

universe u

section
variable {F : Type*} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}

/-- One cutoff fits all numbered grammar marks and all their binary places.
It depends only on the chosen schedule, before the chart, its reader or a route
has been selected. -/
theorem JointSchedule.eventually_gridMarkWidths (b : JointSchedule.{u} s (E+1) d Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let w := b.physical.word n
      pairedTableParameters n (stretch b.σ n) ≤ 2^w ∧ 1 ≤ r ∧ logWidth r n ≤ w := by
  filter_upwards [b.eventually_lengths 0,b.eventually_word_capacity 288 7,eventually_ge_atTop 1] with n lengths words hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let r := stretch b.ρ (k+1)
  let size := stretch b.σ (k+1)
  let h := pairedTableParameters (k+1) size
  have hr : 1 ≤ r := stretch_one ..
  have sizeLe : size ≤ r := by
    have power := Nat.le_self_pow (by decide : (24:ℕ) ≠ 0) (k+1+size+2)
    exact (show size ≤ k+1+size+2 by omega).trans (power.trans lengths.replication)
  have degree := assigned_degree_polynomial 1 r k size hr (by omega)
    (sizeLe.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos k)).trans (Nat.le_succ _)))
  have bits : 0 < 2^Nat.clog 2 (r*(2*k+1)+1)-1 := by
    have cap := Nat.le_pow_clog (by decide : 1 < 2) (r*(2*k+1)+1)
    have pos : 0 < r*(2*k+1) := Nat.mul_pos hr (Nat.succ_pos (2*k))
    omega
  have capped : h ≤ batchDegree 1 h r k := by
    simpa only [batchDegree,one_mul] using Nat.le_mul_of_pos_right h bits
  exact ⟨(capped.trans (degree.trans_lt words.2.2.1).le),hr,words.1⟩

end

open Cover Epoch Packing Packing.DeckGrid Packing.Inherited
open PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E d Q A B j : ℕ}
    (cube : FixedCube K) {scales : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scales (E+1) d Q A B j) (header n : ℕ)

/-- Space and digit widths of the actual receipt directory on the selected
batch, with its original deck depth, copies and chronological compiler mass. -/
abbrev GridReportScaleAt : Prop :=
  let r := stretch b.ρ n
  let depth := CoverScale.initialDepth (Epoch.Cube D) r n-1
  let axes := Fintype.card (Epoch.Cube D)
  let capacity := seedBoxCapacity n r axes depth (Fintype.card (Direction axes))
  let copies := TeamScales.width n scales.α
  let mass := S.publicProgramFactor^epochs scales.τ n*initialMass (D:=D) n r depth copies header
  let coefficient := (birthWordCoefficient G+8)*(BankCharges.bound G+1)*(S.populationFactor+2)
  let gadgets := Fintype.card (G.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
  SignedReceivedScale (TeamScales.width n (1/5)) (TeamScales.width n (1/4)) (b.physical.word n) gadgets mass
    (max (tableLimit G) (max 8 capacity)) (signedMarkedLimit copies capacity coefficient mass)
    ((logWidth r n+1)^(E+2))

/-- On the same scheduled lengths, the enlarged phase degree bounds the true
received reports before any reader, table, route or assignment is chosen. -/
theorem JointSchedule.eventually_gridReportScale :
    ∀ᶠ n : ℕ in atTop, E+2 ≤ d → GridReportScaleAt cube b header n := by
  by_cases h : E+2 ≤ d
  · filter_upwards [b.eventually_signed_received_scale header
      (Fintype.card (G.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)) h] with n fits
    exact fun _ => fits
  · exact Filter.Eventually.of_forall (fun _ good => (h good).elim)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveExteriorPin

/-! # Moving the single native substituted-index guess outside the exterior route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator CompactMachine
open CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (ib hb sb : Fin (R+1) → ℕ)
variable {axes b h K sym : ℕ} {id : TableEntry axes b h K sym → ℕ} {gen : Fragment IO}

/-- Interpret the same bits on a real positive team whose startup measured the
specified physical pin bank. The cast changes only the dependent index proof. -/
def teamGuessEquiv (u : Fin (R+1)) (T : PositiveTeam id gen n w)
    (width : T.guessWidth = (G.pinLayout u (ib u) (hb u) (sb u)).guessWidth) :
    TeamGuess G ib hb sb u ≃ (Fin T.guessWidth → Bool) :=
  Equiv.arrowCongr (finCongr width.symm) (Equiv.refl Bool)

/-- Native positive team preparations on all real pin guesses. The only free
guess among the teams is the one true raw substituted-index word at team zero. -/
noncomputable def positiveJointPrefixes (T : Fin (R+1) → PositiveTeam id gen n w)
    (width : ∀ u, (T u).guessWidth = (G.pinLayout u (ib u) (hb u) (sb u)).guessWidth) :
    let pin := fun (bits : Fin d → Bool) u => teamGuessEquiv G ib hb sb u (T u) (width u) ((G.jointGuess ib hb sb).symm bits u)
    (∀ u : Fin (R+1), (T u).Prefix) ≃
      Σ bits : Fin d → Bool, ∀ u, SignedPreps id (T u).pub (T u).routines gen n (T u).bank (T u).memory (T u).pins (pin bits u) := by
  intro pin
  let prep (u : Fin (R+1)) := SignedPreps id (T u).pub (T u).routines gen n (T u).bank (T u).memory (T u).pins
  let cast (u : Fin (R+1)) := teamGuessEquiv G ib hb sb u (T u) (width u)
  let adapted := Equiv.piCongrRight fun u => (Equiv.sigmaCongrLeft (β:=prep u) (cast u)).symm
  exact adapted.trans (G.jointPrefixes ib hb sb (fun u bits => prep u (cast u bits)))

variable {X : Type} (T : X → Fin (R+1) → PositiveTeam id gen n w)
    (width : ∀ x u, (T x u).guessWidth = (G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)

/-- An exterior may alter every team's actual boot bank, pin return and
prepared memory. Its physical index width is fixed, so the independent raw pin
can nevertheless be chosen before that exterior, with no loss of paths. -/
noncomputable def exteriorPinPrefixes :
    let pin := fun (x : X) (bits : Fin d → Bool) u => teamGuessEquiv G ib hb sb u (T x u) (width x u)
      ((G.jointGuess ib hb sb).symm bits u)
    (Σ x : X, ∀ u, (T x u).Prefix) ≃
      Σ bits : Fin d → Bool, (x : X) × ∀ u, SignedPreps id (T x u).pub (T x u).routines gen n
        (T x u).bank (T x u).memory (T x u).pins (pin x bits u) := by
  intro pin
  let prepare x bits := ∀ u, SignedPreps id (T x u).pub (T x u).routines gen n
    (T x u).bank (T x u).memory (T x u).pins (pin x bits u)
  let swap : (Σ x : X, Σ bits : Fin d → Bool, prepare x bits) ≃ (Σ bits : Fin d → Bool, Σ x : X, prepare x bits) :=
    { toFun := fun ⟨x,bits,q⟩ => ⟨bits,x,q⟩
      invFun := fun ⟨bits,x,q⟩ => ⟨x,bits,q⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.sigmaCongrRight fun x => positiveJointPrefixes G ib hb sb (T x) (width x)).trans swap

/-- The original accepting cell, tally and private-bit fibers may be carried
unchanged through the pin/exterior reindexing by evaluating them on the recovered
original preparations. -/
noncomputable def exteriorPinAssignments (fiber : (x : X) → ((u : Fin (R+1)) → (T x u).Prefix) → Type*) :
    let E := exteriorPinPrefixes G ib hb sb T width
    (Σ x : X, (p : (u : Fin (R+1)) → (T x u).Prefix) × fiber x p) ≃
      Σ z, fiber (E.symm z).1 (E.symm z).2 := by
  intro E
  exact (Equiv.sigmaAssoc fiber).symm.trans (Equiv.sigmaCongrLeft' E)

/-- The literal passing private-cell and subtotal witnesses are retained under
the actual pin/exterior permutation. The codomain's first coordinate is the one
raw substituted pin and its exterior is the original complete shared assignment. -/
noncomputable def acceptedExteriorPinEquiv (joined : ∀ x (p : (u : Fin (R+1)) → (T x u).Prefix),
    JoinedCells (fun u => (T x u).pub) (fun u => (T x u).postMemory) (fun u => (T x u).generated) p) :
    let E := exteriorPinPrefixes G ib hb sb T width
    ProcessorSlots.AcceptedExterior T joined ≃ Σ z, let original := E.symm z
      {a : (joined original.1 original.2).Private // positivePass (T original.1) (joined original.1) ⟨original.2,a⟩} := by
  intro E
  let fiber (x : X) (p : (u : Fin (R+1)) → (T x u).Prefix) :=
    {a : (joined x p).Private // positivePass (T x) (joined x) ⟨p,a⟩}
  let grouped : ProcessorSlots.AcceptedExterior T joined ≃ Σ x : X, (p : (u : Fin (R+1)) → (T x u).Prefix) × fiber x p :=
    { toFun := fun z => ⟨z.1,z.2.val.1,⟨z.2.val.2,z.2.property⟩⟩
      invFun := fun z => ⟨z.1,⟨⟨z.2.1,z.2.2.val⟩,z.2.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact grouped.trans (exteriorPinAssignments G ib hb sb T width fiber)

end TeamContraction

end BorderVNP
end Computability
end OAI

end
