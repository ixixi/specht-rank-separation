module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0362
public import OAI.Computability.BorderVNP.PlaneProof.S0465B
public import OAI.Computability.BorderVNP.PlaneProof.S0407B
public import OAI.Computability.BorderVNP.PlaneProof.S0315
public import OAI.Computability.BorderVNP.PlaneProof.S0467
public import OAI.Computability.BorderVNP.PlaneProof.S0467B
public import OAI.Computability.BorderVNP.PlaneProof.S0378
public import OAI.Computability.BorderVNP.PlaneProof.S0459B
public import OAI.Computability.BorderVNP.PlaneProof.S0324
public import OAI.Computability.BorderVNP.PlaneProof.S0335
public import OAI.Computability.BorderVNP.PlaneProof.S0466B
public import OAI.Computability.BorderVNP.PlaneProof.S0434B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedSewnRecordCost

/-! # Gate budget of the complete authentic exterior sewing record compiler

The compiler charges the given physical raw-fragment frame once. The remaining
terms account for sorting and merging the raw rectangle, two actual site
lookups, and writing both candidate opcodes on their shared scalar bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField Shortening.PublicCapacity PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork

variable {s n w R W : ℕ} {σ : Type*} [Fintype σ] (code : Fin s ↪ Fin (2^w))
    (raw : Frame σ (Fragment.Pin n w)) (col : Amounts s w → σ)

/-- Cost of the actual frame, uniformly bounded in the public word width and the
logarithm of the physical site-plus-fragment rectangle. -/
theorem tape_cubic (room : s+n+1 ≤ R) (logs : Nat.clog 2 R ≤ W) (bits : w ≤ W) :
    (tape code raw col).size ≤ raw.size + 27000*R*(W+1)^3 := by
  have hl := (Nat.clog_mono_right 2 (show s+n ≤ R by omega)).trans logs
  have small := (Nat.clog_mono_right 2 (show n ≤ R by omega)).trans logs
  have lookup := lookupCost_cubic s n w w W hl bits bits
  let unit := R*(W+1)^3
  have sort : 3000*(n+1)*(w+Nat.clog 2 n+1)^3 ≤ 24000*unit := by
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 3000 (show n+1 ≤ R by omega))
      (Nat.pow_le_pow_left (show w+Nat.clog 2 n+1 ≤ 2*(W+1) by omega) 3)).trans_eq (by dsimp [unit]; ring)
  have locations : 2*lookupCost s n w w ≤ 2000*unit :=
    (Nat.mul_le_mul_left 2 (lookup.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ room)))).trans_eq
      (by dsimp [unit]; ring)
  have fields : 2*n*(1+w)+9*n*w ≤ 11*R*(W+1) := by
    have h := (show n ≤ R by omega)
    apply (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) (show 1+w ≤ W+1 by omega))
      (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h) (show w ≤ W+1 by omega))).trans_eq
    ring
  have emit : (2*n*(1+w)+9*n*w)*(16*w+22) ≤ 242*unit := by
    have two : (W+1)^2 ≤ (W+1)^3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
    exact (Nat.mul_le_mul fields (show 16*w+22 ≤ 22*(W+1) by omega)).trans
      ((by ring : 11*R*(W+1)*(22*(W+1))=242*(R*(W+1)^2)).trans_le
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left R two)))
  apply (tape_size code raw col).trans
  rw [Nat.mul_assoc 27000]
  change _ ≤ raw.size+27000*unit
  omega

/-- Charge the two concrete fragment input rectangles and the complete sewing
compiler at the terminal schedule's actual lookup capacity. -/
theorem joined_tape_cubic {τ : Type} [Fintype τ] (shape : Shape) (cells original replicas tiles : ℕ)
    (sites : Fin shape.sites ↪ Fin (2^w))
    (wires : Frame τ (Fragment.Pin (2*shape.edges) w))
    (ports : Frame τ (Fragment.Pin (6*(replicas+1)*tiles) w)) (fields : Amounts shape.sites w → τ)
    (logs : Nat.clog 2 (routingRows shape cells original ((replicas+1)*tiles)) ≤ W) (bits : w≤W) :
    (tape sites (Fragment.joinFrame wires ports) fields).size ≤
      wires.size + ports.size + 27000*routingRows shape cells original ((replicas+1)*tiles)*(W+1)^3 := by
  simpa only [Fragment.joinFrame_size] using tape_cubic sites (Fragment.joinFrame wires ports) fields
    (fragment_slots_le shape cells original replicas tiles) logs bits

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalSignedEmitterCost

/-! # Full gate and output-bit count for the signed terminal packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Crossing Packing Packing.CellAddressCircuit Packing.RoutingOutputs
open VPVNP.VerifierNetwork GeometryFrameEncoding CellPacketGeometry CellPacketGeometry.LiveWords
open CellPacketGeometry.History CellPacketGeometry.History.Native Packing.Inherited.FrozenTape CellSparse.Packet
open Shortening.PublicCapacity Packing.Inherited

variable {Γ Z H Row Payload : Type} [Fintype Γ] [Fintype Z] [Fintype H] [Fintype Row] [Fintype Payload]
  {s m n C d k w L J v cap dh qa : ℕ}
  (F : Fields s m n C d k w (Z ⊕ Bool)) (hk : k ≤ w) (old : Fin J → Fin s)
  (source : Frame Γ (Z ⊕ Bool)) (keep : Frame Γ H) (controls : Fin v → Fin (2^w))
  (S : Schema Row Payload) (boxes : Fin s → List (Source.Box (Fin J))) (arena stride gap desc g digits : ℕ)
  (occupied : Fin m → Z ⊕ Bool) (portUsed : Fin n → Bool)
  (historyTape : Frame ((Z ⊕ Bool) ⊕ H) (Pins Row Payload dh)) (valid : Z ⊕ Bool)
local notation "rows" => 1+CellAddressCircuit.count s m n C+J+n
local notation3 (prettyPrint := false) "feed₀" => Terminal.feeds (s:=⟨s,m⟩) F occupied portUsed boxes historyTape
  (SignedFields.liveFrame F boxes old arena stride gap desc g digits) valid
local notation3 (prettyPrint := false) "lastTape" => FinalTies.tieSchema m n w
local notation3 (prettyPrint := false) "rep₀" => FinalReports.Spare.reports (C:=C) (g:=g) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "priv₀" => FinalReports.Spare.priv (C:=C) (g:=g) (digits:=digits) (E:=Fin J)
variable (sh : ∀ r, (S.tags r).length ≤ cap) (th : ∀ r, ((FinalTies.tieSchema m n w).tags r).length ≤ cap)
  (hd : dh ≤ qa) (ht : d ≤ qa) (room : s<2^qa) (croom : C<2^k) (hs : ∀ r, S.width r ≤ w)
  (hl : ∀ r, (FinalTies.tieSchema m n w).width r ≤ w)
local notation3 (prettyPrint := false) "tpl" => template S lastTape boxes sh th priv₀ rep₀
variable (base : Fin (roster s S (FinalTies.tieSchema m n w)).length → Fin (C+1))
  (pointer : Fin J → (template S (FinalTies.tieSchema m n w) boxes sh th
    (FinalReports.Spare.priv (C:=C) (g:=g) (digits:=digits) (E:=Fin J)) FinalReports.Spare.reports).Fields)
  (pad : (roster s S (FinalTies.tieSchema m n w)).length < 2^qa) (dest header : ℕ)
local notation3 (prettyPrint := false) "packet" => (feed₀).ordered S lastTape boxes sh th priv₀ rep₀ hd ht room croom hs hl base pointer pad dest header

variable (fieldSource : Frame ((Z ⊕ Bool) ⊕ H) (FinalReports.Spare.Field C g digits (Fin J) × Fin w))
local notation3 (prettyPrint := false) "feedAny" => Terminal.feeds (s:=⟨s,m⟩) F occupied portUsed boxes historyTape fieldSource valid
local notation3 (prettyPrint := false) "packetAny" => (feedAny).ordered S lastTape boxes sh th priv₀ rep₀ hd ht room croom hs hl base pointer pad dest header

/-- Retaining the tape charges its gates once for any physical report field
frame satisfying the shared scalar bound. -/
theorem retainedReport_bits (bound : Terminal.ReportFieldBound ⟨s,m⟩ n C J d k w g digits fieldSource.size)
    (widths : d ≤ L ∧ k ≤ L ∧ w ≤ L ∧ Nat.clog 2 rows ≤ L)
    (wa : qa ≤ L) (wp : (tpl).publicDepth ≤ L) (wd : (tpl).chunkDepth ≤ L) (wb : (tpl).recordDepth ≤ L)
    (wh : Nat.clog 2 ((roster s S lastTape).length+(C+1)) ≤ L)
    (wl : Nat.clog 2 ((s+1)+(roster s S lastTape).length) ≤ L) :
    let o := Total (tpl).publicDepth (tpl).chunkDepth
    let out := m*3+(RoutingOutputs.count m C J n+((C+(J+C))+(v+o)))
    let emit := Retained.emitter F hk old id (Retained.privateControls F old controls packetAny) source keep
    emit.size+out*w ≤ source.size+keep.size+historyTape.size+
      (10020000*rows+16008100*sourceVolume S lastTape boxes rep₀+v)*(L+1)^3 := by
  let vol := sourceVolume S lastTape boxes rep₀
  intro o out emit
  let view := (packetAny).subst (Frame.initial (Sum.elim id (fun _ : H => Sum.inr false)))
  have routing := full_size_le F hk old (id : Fin n → Fin n) view (R:=rows) le_rfl widths
  have shares : emit.size = source.size+keep.size+(full F hk old id (withPrivateViews F old view)).size := by
    dsimp only [emit]
    rw [Retained.emitter_size,Retained.privateControls_size]
    simp [RoutingOutputs.full,withPrivateViews,view]
    omega
  have viewSize : view.size=(packetAny).size := by simp [view]
  have ordered := (feedAny).ordered_cubic S lastTape boxes sh th priv₀ rep₀ hd ht room croom hs hl base pointer pad dest header
    L widths.2.1 widths.2.2.1 wa wp wd wb wh wl
  have produce := Terminal.reportFeeds_size (s:=⟨s,m⟩) F occupied portUsed boxes historyTape valid S g digits fieldSource bound L widths
  have volume : o ≤ 1280*vol := (tpl).output_linear.trans
    ((Nat.mul_le_mul_left 20 (publicVolume_le_source S lastTape boxes sh th priv₀ rep₀)).trans_eq (by ring))
  have arity : out ≤ 3*rows+v+o := by
    dsimp only [out]
    rw [Nat.mul_comm m 3]
    exact output_count (v:=v) (o:=o) (R:=rows) le_rfl
  have hcube : w ≤ (L+1)^3 := by nlinarith only [widths.2.2.1,Nat.zero_le (L^3),Nat.zero_le (L^2)]
  have bits : out*w ≤ (3*rows+v+1280*vol)*(L+1)^3 :=
    Nat.mul_le_mul (arity.trans (Nat.add_le_add_left volume _)) hcube
  have gateSum : 15000*rows*(L+1)^3+16006010*vol*(L+1)^3+(10000000*rows+100*vol)*(L+1)^3+
      (3*rows+v+1280*vol)*(L+1)^3 ≤ (10020000*rows+16008100*vol+v)*(L+1)^3 := by
    calc
      _ = (10015003*rows+16007390*vol+v)*(L+1)^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  change (feedAny).history.size+(feedAny).binding.size+(feedAny).table.size+(feedAny).field.size ≤
    historyTape.size+(10000000*rows+100*vol)*(L+1)^3 at produce
  change (packetAny).size ≤ (feedAny).history.size+(feedAny).binding.size+(feedAny).table.size+(feedAny).field.size+
    16006010*vol*(L+1)^3 at ordered
  change emit.size+out*w ≤ source.size+keep.size+historyTape.size+(10020000*rows+16008100*vol+v)*(L+1)^3
  omega

set_option maxHeartbeats 1400000 in
/-- The actual signed emitter pays for the chronological source, prior
field computation, retained pins, and every physical output bit. It uses the
routing, pointer, binding and report frames on the supplied physical fields,
including when the staged fields have been widened to the terminal word. -/
theorem retainedSigned_bits (widths : d ≤ L ∧ k ≤ L ∧ w ≤ L ∧ Nat.clog 2 rows ≤ L)
    (wa : qa ≤ L) (wp : (tpl).publicDepth ≤ L) (wd : (tpl).chunkDepth ≤ L) (wb : (tpl).recordDepth ≤ L)
    (wh : Nat.clog 2 ((roster s S lastTape).length+(C+1)) ≤ L)
    (wl : Nat.clog 2 ((s+1)+(roster s S lastTape).length) ≤ L) :
    let o := Total (tpl).publicDepth (tpl).chunkDepth
    let out := m*3+(RoutingOutputs.count m C J n+((C+(J+C))+(v+o)))
    let emit := Retained.emitter F hk old id (Retained.privateControls F old controls packet) source keep
    emit.size+out*w ≤ source.size+keep.size+historyTape.size+
      (10020000*rows+16008100*sourceVolume S lastTape boxes rep₀+v)*(L+1)^3 := by
  exact retainedReport_bits F hk old source keep controls S boxes g digits occupied portUsed historyTape valid
    sh th hd ht room croom hs hl base pointer pad dest header
    (SignedFields.liveFrame (H:=H) F boxes old arena stride gap desc g digits)
    (Terminal.signedReportFieldBound (s:=⟨s,m⟩) (H:=H) F boxes old arena stride gap desc g digits) widths wa wp wd wb wh wl

end PackedHistoryCircuit.TerminalCells

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

/-- Convert the actual measured signed packet bound to a single rectangular
polylogarithmic charge. The output word may have the processor's larger power
of the logarithm, while the chronological input retains its compact width. -/
theorem signedEmitter_charge {emit out w hist mult shared R H vol v L : ℕ}
    (A B K v₀ d j t : ℕ) (rpos : 1 ≤ R) (hpos : 1 ≤ H)
    (measured : emit+out*w ≤ shared+(10020000*R+16008100*vol+v)*(L+1)^3)
    (source : shared ≤ (mult-1)*hist+B*R*H^t) (hm : 1 ≤ mult)
    (volume : vol ≤ A*R*H^d) (control : v ≤ v₀) (width : L ≤ K*H^j) :
    hist+emit+out*w ≤ mult*hist+((10020000+16008100*A+v₀)*(K+1)^3+B)*R*H^(max (d+3*j) t) := by
  have hp (i : ℕ) : 1 ≤ H^i := Nat.one_le_pow _ _ hpos
  have rle : R ≤ R*H^d := Nat.le_mul_of_pos_right _ (hp _)
  have c : v ≤ v₀*(R*H^d) := control.trans (Nat.le_mul_of_pos_right _ (rpos.trans rle))
  have lhs : 10020000*R+16008100*vol+v ≤ (10020000+16008100*A+v₀)*R*H^d := by
    calc
      _ ≤ 10020000*(R*H^d)+16008100*(A*R*H^d)+v₀*(R*H^d) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ rle) (Nat.mul_le_mul_left _ volume)) c
      _ = _ := by ring
  have hi : L+1 ≤ (K+1)*H^j := by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_le_add width (hp _)
  let coeff := (10020000+16008100*A+v₀)*(K+1)^3
  have rhs : (10020000*R+16008100*vol+v)*(L+1)^3 ≤ coeff*R*H^(d+3*j) := by
    apply (Nat.mul_le_mul lhs (Nat.pow_le_pow_left hi 3)).trans_eq
    dsimp only [coeff]
    rw [pow_add,mul_pow,←pow_mul,Nat.mul_comm j 3]
    ring
  have total := rhs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (le_max_left (d+3*j) t)))
  have rest := Nat.mul_le_mul_left (B*R) (Nat.pow_le_pow_right hpos (le_max_right (d+3*j) t))
  have counts : hist+(mult-1)*hist=mult*hist := by
    rw [Nat.add_comm,←Nat.succ_mul]
    exact congrArg (·*hist) (by omega)
  change hist+emit+out*w ≤ mult*hist+(coeff+B)*R*H^(max (d+3*j) t)
  rw [Nat.add_mul,Nat.add_mul]
  omega

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentTaskPublishedRanks

/-! # Physical inverse descriptor ranks at the two task markers

The second sort writes a permutation of the descriptor rows. A task reads
the inverse permutation at its two raw marker ordinals, including for an
empty cell. The report tape can change the data in the receiving banks and
the number in the frame, while these inverse words lie in the earlier
geometry output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena.GeometryDirectories

/-- The ordinal and readback conditions for the two marker columns used by
the actual task builder. -/
structure MarkerBounds (g : GeometryDirectories) (cells : ℕ) (mem : ℕ → ℕ) : Prop where
  markers : cells ≤ g.stops ∧ g.stops+cells ≤ g.padded
  ranks : ∀ c < cells, mem (g.sorted+g.padded+c) < g.padded ∧
    mem (g.sorted+g.padded+(g.stops+c)) < g.padded

/-- Readback of just the inverse array transports the physical bounds.
The consuming bank may use a prefix of the geometry's cells. -/
theorem MarkerBounds.retained {g : GeometryDirectories} {cells count : ℕ} {src dst : ℕ → ℕ}
    (b : g.MarkerBounds cells src) (size : count ≤ cells)
    (keep : ∀ a, g.sorted+g.padded ≤ a → a < g.sorted+2*g.padded → dst a=src a) :
    g.MarkerBounds count dst := by
  obtain ⟨lo,hi⟩ := b.markers
  refine ⟨⟨by omega,by omega⟩,fun c hc => ?_⟩
  rw [keep _ (by omega) (by omega),keep _ (by omega) (by omega)]
  exact b.ranks c (hc.trans_le size)

end RoutingISA.SignedTaskArena.GeometryDirectories

namespace CellPacketGeometry

open ParseBatchSort VPVNP.VerifierNetwork RoutingISA.SignedTaskArena
variable {σ E : Type} [Fintype σ] [Fintype E] {k w : ℕ}

namespace LiveWords

variable {s C q : ℕ} {I Orig : Type} [Fintype I]

/-- The canonical site-major template supplies the marker caps and both
inverse rank bounds of the published physical directory. -/
theorem Template.publishedTaskRanks (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (pad : s < 2^q) (dest H control preceding bundleBits : ℕ) (x : σ → Bool)
    (wide : 2^T.chunkDepth ≤ 2^w) (mem : ℕ → ℕ)
    (output : ∀ i : Fin (Total T.publicDepth T.chunkDepth), mem (dest+i.val) =
      value (fun j => (T.orderedFrame up anchors baseOwner pin pad dest H).eval x (.inl (i,j)))) :
    (GeometryDirectories.published dest T.publicDepth T.chunkDepth C T.chunkLabels.length
      control preceding bundleBits).MarkerBounds C mem := by
  obtain ⟨caps,ranks⟩ := T.descriptorMarkerRanks up anchors baseOwner pin pad dest H x wide mem output
  exact ⟨caps,ranks⟩

end LiveWords
end CellPacketGeometry

namespace DiagonalTallyCellReports

open RoutingISA RoutingISA.SignedTaskArena DiagonalTallyAllocation VPVNP.BurstRAM

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {l : ReportLayout}
    {cs : List (ReportCell l)} {q : ReportCursor}

/-- Every word in the inverse descriptor range below the receiving arena
survives the literal list of report writes. -/
theorem ReportAllocation.prepare_geometry_word (alloc : ReportAllocation pre post banks l cs q)
    (mem : ℕ → ℕ) (a : ℕ) (low : a < banks.bankStart) (frame : a ≠ l.frame+35) :
    applyWrites mem (prepareWrites cs q) a = mem a := by
  rw [←prepareWrites_image,Function.update_of_ne frame,cellWrites_image]
  exact writes_outside _ _ _ fun z hz => .inl (low.trans_le (alloc.aboveBankStart z hz))

/-- Every actual report return, with its own decoded tape and initial RAM,
keeps the two geometry marker bounds for all cells visited by the task builder. -/
theorem ReportAllocation.reportReturn_markerBounds {w description cells count : ℕ}
    {pub : Arg → Word w} {mem : Memory w} (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub mem cs q description) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (tape : ReportTape cs) (g : GeometryDirectories)
    (ranks : g.MarkerBounds cells (readings mem)) (size : count ≤ cells)
    (frame : l.frame+35 < g.sorted+g.padded) (below : g.sorted+2*g.padded ≤ banks.bankStart) :
    g.MarkerBounds count (readings (reportReturnEquiv seed mac s tape).val.2.2) := by
  have out := (reportReturnEquiv_spec seed mac s tape).2.2
  rw [prepareWrites_image] at out
  apply ranks.retained size
  intro a lo hi
  rw [out]
  exact (alloc.tape _ _).prepare_geometry_word _ a (hi.trans_le below) (by omega)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockMergeRanges

/-! # Source protection for the native supplemental patches

Each compact task rewrites the final four descriptor triples of its own sorted
section and one merged count indexed by its global cell. The earlier public
words, opaque private boxes, report output, and seven-word task table occupy
separate ranges of the signed allocation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellPacket CellSparse CellSparse.Packet CellPacket.Supplement CellPacket.Supplement.Batch
open DiagonalTallyAllocation TypedTaskBuilder

/-- The addresses reserved by the pre-task arena for the supplemental records,
counters and four-word rows used by the descriptor patcher. -/
structure MergeArena (l : CellControlRows.Layout) : Prop where
  sorted : l.sorted+l.padded ≤ l.supplemental
  supplement : l.supplemental+l.stride*l.cells ≤ l.counters
  counters : l.counters+2*l.cells ≤ l.merged
  four : l.merged+l.cells ≤ l.four
  tasks : l.merged+l.cells ≤ l.tasks

/-- The allocated pre-task partition supplies these bounds even when an
owned cell uses its entire supplemental stride. -/
theorem MergeArena.of_before (l : CellControlRows.Layout) (pre : BeforeTasks)
    (cells : l.cells≤pre.bound.cells) (supplement : l.supplemental=pre.supplement)
    (stride : l.stride=pre.bound.supplementStride) (counts : l.counters=pre.counters)
    (merged : l.merged=pre.merged) (four : l.four=pre.four)
    (sort : l.sorted+l.padded ≤ pre.start) (tasks : pre.limit ≤ l.tasks) : MergeArena l := by
  obtain ⟨_,sup,cnt,mrg,fourEnd,sixEnd,rangesEnd,bundlesEnd⟩ := pre.ordered
  have start : pre.start ≤ pre.supplement := by simp [BeforeTasks.supplement,BeforeTasks.tailWidths]
  have prod := Nat.mul_le_mul_right pre.bound.supplementStride cells
  constructor <;> simp only [supplement,stride,counts,merged,four,Nat.mul_comm pre.bound.supplementStride]
  · exact sort.trans start
  · omega
  · omega
  · omega
  · omega

variable {Site : Type} {w : ℕ} (l : CellControlRows.Layout) (raw : ℕ → ℕ) (p : ℕ → Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List Record)

set_option quotPrecheck false

local notation "os" => produced l raw p geom extra
local notation "count" => l.before raw l.cells
local notation "global" => globalCell l.toLayout raw

/-- Per-cell geometry and original private boxes occupy the public word bank or
the private input banks between the sorted descriptors and the report output.
The supplemental list consumes at most its allocated per-cell stride. -/
structure MergeSections (l : CellControlRows.Layout) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record) : Prop where
  chunks : ∀ c < l.cells, ∀ u ∈ prefixChunks (p c), u.endSource ≤ l.sorted ∨
    l.sorted+l.padded ≤ u.base ∧ u.endSource ≤ l.supplemental
  geometry : ∀ c < l.cells, geom c+1+((p c).rows.flatMap record).length+(fieldList vector (p c).reports).length ≤ l.sorted
  supplement : ∀ c < l.cells, ((extra c).flatMap record).length ≤ l.stride

/-- Native owner order, stable inverse marker ranks, and the actual arena
intervals protect every address read before and after a supplemental patch. -/
theorem MergeRanges.of_sections (arena : MergeArena l) (sections : MergeSections l p geom extra)
    (room : l.toLayout.Room raw w)
    (span : ∀ c < l.cells, raw (l.sorted+l.padded+(l.stops+c))-raw (l.sorted+l.padded+c)-1 = 3*((p c).parts.length+3))
    (rankOrder : ∀ c c' : Fin l.cells, c<c' →
      raw (l.sorted+l.padded+(l.stops+c.val)) < raw (l.sorted+l.padded+c'.val))
    (ends : ∀ i < count, (os i).placed.descriptorBase+(CellPacket.descriptors (prefixChunks (os i).placed)).length=(os i).layout.tail) :
    MergeRanges os count l.tasks l.four := by
  have bounds (i : ℕ) (hi : i<count) := SignedTaskArena.produced_addresses l raw p geom extra room hi span
  have valid (i : ℕ) (hi : i<count) : global i<l.cells := (global_spec l.toLayout raw hi).1
  have sortedMerge : l.sorted+l.padded ≤ l.merged :=
    arena.sorted.trans ((Nat.le_add_right l.supplemental _).trans (arena.supplement.trans
      ((Nat.le_add_right l.counters _).trans arena.counters)))
  have low (k : ℕ) (hk : k<count) (a : ℕ) (ha : a<l.sorted) : (os k).cell.Outside a := by
    obtain ⟨mrg,_,_,lo⟩ := bounds k hk
    change a≠(os k).layout.merged ∧ (a<(os k).layout.tail ∨ (os k).layout.tail+12≤a)
    omega
  have gap (k : ℕ) (hk : k<count) (a : ℕ) (lo : l.sorted+l.padded≤a) (hi : a<l.merged) : (os k).cell.Outside a := by
    obtain ⟨mrg,_,stop,_⟩ := bounds k hk
    change a≠(os k).layout.merged ∧ (a<(os k).layout.tail ∨ (os k).layout.tail+12≤a)
    omega
  have high (k : ℕ) (hk : k<count) (a : ℕ) (ha : l.merged+l.cells≤a) : (os k).cell.Outside a := by
    obtain ⟨mrg,_,stop,_⟩ := bounds k hk
    have ck := valid k hk
    change a≠(os k).layout.merged ∧ (a<(os k).layout.tail ∨ (os k).layout.tail+12≤a)
    omega
  have separate {i k : ℕ} (ik : i<k) (hk : k<count) : (os i).layout.tail+12 ≤ (os k).placed.descriptorBase := by
    have hi := ik.trans hk
    have order := rankOrder ⟨global i,valid i hi⟩ ⟨global k,valid k hk⟩ (global_strict l.toLayout raw ik hk)
    change raw (l.sorted+l.padded+(l.stops+global i)) < raw (l.sorted+l.padded+global k) at order
    rw [(bounds i hi).2.1]
    change l.sorted+raw (l.sorted+l.padded+(l.stops+global i)) ≤ l.sorted+raw (l.sorted+l.padded+global k)+1
    omega
  have chunk {i k : ℕ} (hi : i<count) (hk : k<count) (u : Chunk) (hu : u ∈ prefixChunks (os i).placed)
      {a : ℕ} (ha : u.base≤a) (hb : a<u.endSource) : (os k).cell.Outside a := by
    obtain left | ⟨right,cap⟩ := sections.chunks (global i) (valid i hi) u hu
    · exact low k hk a (hb.trans_le left)
    · exact gap k hk a (right.trans ha) (hb.trans_le (cap.trans ((Nat.le_add_right _ _).trans
        (arena.supplement.trans ((Nat.le_add_right _ _).trans arena.counters)))))
  have supp {i k : ℕ} (hi : i<count) (hk : k<count) {a : ℕ} (ha : (os i).layout.supplement ≤ a)
      (hb : a < (os i).layout.supplement+((os i).extra.flatMap record).length) : (os k).cell.Outside a := by
    change l.supplemental+l.stride*global i ≤ a at ha
    change a<l.supplemental+l.stride*global i+((extra (global i)).flatMap record).length at hb
    have cap := sections.supplement (global i) (valid i hi)
    have room := Nat.mul_le_mul_left l.stride (valid i hi)
    rw [Nat.mul_succ] at room
    have start := arena.sorted
    have stop := arena.supplement
    have last := arena.counters
    apply gap k hk a <;> omega
  have geomEnd (i : ℕ) (hi : i<count) :
      (os i).geometry+1+((os i).placed.rows.flatMap record).length+(fieldList vector (os i).placed.reports).length ≤ l.sorted :=
    sections.geometry (global i) (valid i hi)
  have table (k : ℕ) (hk : k<count) (a : ℕ) (ha : l.tasks≤a) := high k hk a (arena.tasks.trans ha)
  constructor
  · intro i hi k hki a member
    have hk := hki.trans hi
    have sel := valid i hi
    have sep := separate hki hi
    have first := ends i hi
    have stop := (bounds i hi).2.2.1
    have mrg := (bounds k hk).1
    have g := geomEnd i hi
    have four := arena.four
    have cn := arena.counters
    have sp := arena.supplement
    have so := arena.sorted
    change a ∈ [l.tasks+7*i+1,l.four+4*i,l.four+4*i+1,l.four+4*i+2,l.four+4*i+3,
      (os i).layout.tail+1,(os i).layout.tail+2,(os i).geometry,l.counters+2*global i,l.counters+2*global i+1] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact table k hk _ (by omega)
    · exact high k hk _ (by omega)
    · exact high k hk _ (by omega)
    · exact high k hk _ (by omega)
    · exact high k hk _ (by omega)
    · change _ ≠ (os k).layout.merged ∧ (_ < (os k).layout.tail ∨ (os k).layout.tail+12 ≤ _)
      omega
    · change _ ≠ (os k).layout.merged ∧ (_ < (os k).layout.tail ∨ (os k).layout.tail+12 ≤ _)
      omega
    · exact low k hk _ (by omega)
    · exact gap k hk _ (by omega) (by omega)
    · exact gap k hk _ (by omega) (by omega)
  · intro i hi k hki a source
    have hk := hki.trans_lt hi
    obtain ⟨start,ha⟩ | ⟨u,member,lo,hi'⟩ | ⟨_,hg⟩ | ⟨lo,hs⟩ | ⟨lo,he⟩ := source
    · change a < (os i).placed.descriptorBase+(CellPacket.descriptors (prefixChunks (os i).placed)).length at ha
      rw [ends i hi] at ha
      have stop := (bounds i hi).2.2.1
      have mrg := (bounds k hk).1
      change a≠(os k).layout.merged ∧ (a<(os k).layout.tail ∨ (os k).layout.tail+12≤a)
      rcases hki.eq_or_lt with rfl|lt
      · omega
      · have between := separate lt hi
        change (os i).placed.descriptorBase ≤ a at start
        omega
    · exact chunk hi hk u member lo hi'
    · change a < (os i).geometry+(fieldList record (os i).placed.rows++fieldList vector (os i).placed.reports).length at hg
      simp only [fieldList,List.length_append,List.length_cons] at hg
      have h := geomEnd i hi
      simp only [fieldList,List.length_cons] at h
      exact low k hk a (by omega)
    · exact supp hi hk lo hs
    · change a < (os i).placed.externalBase+([] : List Bool).length at he
      change (os i).placed.externalBase ≤ a at lo
      simp only [List.length_nil,Nat.add_zero] at he
      omega
  · intro i hi k hik hk a source
    obtain ⟨lo,_⟩ | ⟨_,hd⟩ | ⟨lo,he⟩ | ⟨u,member,lo,hu⟩ := source
    · exact table k hk a (by omega)
    · have prefixEnd := ends i hi
      rw [CellPacket.descriptors_length] at prefixEnd
      change a < (os i).placed.descriptorBase+3*(prefixChunks (os i).placed++tailChunks (os i).layout
        (chunkPlacement (os i).placed) (os i).geometry (os i).extra).length at hd
      rw [List.length_append,show (tailChunks (os i).layout (chunkPlacement (os i).placed) (os i).geometry (os i).extra).length=4 from rfl,
        Nat.mul_add] at hd
      have next := separate hik hk
      have nextPrefix := ends k hk
      have stop := (bounds i hi).2.2.1
      have mrg := (bounds k hk).1
      change a≠(os k).layout.merged ∧ (a<(os k).layout.tail ∨ (os k).layout.tail+12≤a)
      omega
    · change a<(os i).placed.externalBase+([] : List Bool).length at he
      change (os i).placed.externalBase≤a at lo
      simp only [List.length_nil,Nat.add_zero] at he
      omega
    · change u ∈ prefixChunks (os i).placed++tailChunks (os i).layout (chunkPlacement (os i).placed) (os i).geometry (os i).extra at member
      obtain before | after := List.mem_append.mp member
      · exact chunk hi hk u before lo hu
      · simp only [tailChunks,List.mem_cons,List.not_mem_nil,or_false] at after
        rcases after with rfl|rfl|rfl|rfl <;> simp only [Chunk.base,Chunk.endSource,List.length_cons,List.length_nil] at lo hu
        · have first := (bounds i hi).1
          have last := (bounds k hk).1
          have separated := global_strict l.toLayout raw hik hk
          have stop := (bounds k hk).2.2.1
          change a≠(os k).layout.merged ∧ (a<(os k).layout.tail ∨ (os k).layout.tail+12≤a)
          omega
        · have h := geomEnd i hi
          change a < (os i).geometry+1+((os i).placed.rows.flatMap record).length at hu
          exact low k hk a (by omega)
        · exact supp hi hk lo hu
        · exact low k hk a (hu.trans_le (geomEnd i hi))
  · intro i _ k hk j _
    exact table k hk _ (by omega)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end
