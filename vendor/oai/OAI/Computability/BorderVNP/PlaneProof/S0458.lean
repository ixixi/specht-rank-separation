module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0452
public import OAI.Computability.BorderVNP.PlaneProof.S0360
public import OAI.Computability.BorderVNP.PlaneProof.S0445
public import OAI.Computability.BorderVNP.PlaneProof.S0439B
public import OAI.Computability.BorderVNP.PlaneProof.S0333
public import OAI.Computability.BorderVNP.PlaneProof.S0415B
public import OAI.Computability.BorderVNP.PlaneProof.S0452B
public import OAI.Computability.BorderVNP.PlaneProof.S0386
public import OAI.Computability.BorderVNP.PlaneProof.S0140
public import OAI.Computability.BorderVNP.PlaneProof.S0310

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomParameters

/-! # Length-only parameters for the physical signed-task allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube.Tally DiagonalTallyAllocation
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0330 (small_width)

/-- Addresses and lengths supplied by the public geometry compiler for its
primary descriptor sort and marked bottom-bundle sort. -/
structure GeometryDirectories where
  /-- Absolute start of the physically sorted primary descriptor words. -/
  sorted : ℕ
  /-- Padded length preceding the primary inverse-ordinal directory. -/
  padded : ℕ
  /-- First raw ordinal of the exclusive cell stop markers. -/
  stops : ℕ
  /-- Absolute word bank of the secondary marked-bundle sort. -/
  bundlePayload : ℕ
  /-- Absolute bank of the secondary inverse row ordinals. -/
  bundleInverse : ℕ

/-- Report arrays are sized from the global original bundle roster, its
single-copy site bound, the exact source power-slot count and the actual
candidate vertex directory. -/
noncomputable def reportBounds (cube : CubeArena.Layout) (bundles marked params expBits gadgets w : ℕ) : Bounds :=
  ⟨cube.cells,bundles,marked,cube.teams*(params*expBits),gadgets,w,cube.vertexCap,
    argumentWidth cube.n cube.b cube.h cube.K cube.s,bundles*(9*marked+6)⟩

/-- Control values for the real fixed descriptor layout. The reserved
quadratic gap precedes the opaque descriptions in each supplied bank. -/
noncomputable def physicalParameters (cube : CubeArena.Layout) (g : GeometryDirectories)
    (n bundles marked params expBits gadgets w header body : ℕ) : Parameters where
  report := reportBounds cube bundles marked params expBits gadgets w
  sorted := g.sorted
  padded := g.padded
  stops := g.stops
  bundlePayload := g.bundlePayload
  bundleInverse := g.bundleInverse
  privateGap := n^2
  scratchStride := scratchWindow n
  burstStride := burstWindow n
  siteWidth := header
  bodyCap := body
  parameters := params

/-- The directory bound covers all real supplemental records of an assigned
cell, including the length-six base record for each retained bundle. -/
theorem report_supplement (cube : CubeArena.Layout) (bundles marked params expBits gadgets w : ℕ)
    {C : ℕ} (owner : Fin bundles → Fin C) (cell : Fin C) (source : Fin bundles → DiagonalTallyCellReports.ReportBundle)
    (room : ∀ i, (source i).positions.length ≤ marked) :
    DiagonalTallyCellReports.supplementWords ((Packing.BundleDirectory.sourceRows owner cell.val).map source) ≤
      (reportBounds cube bundles marked params expBits gadgets w).supplementStride := by
  apply (DiagonalTallyCellReports.supplementWords_le _ marked ?_).trans
  · apply Nat.mul_le_mul_right
    simpa only [List.length_map,List.length_finRange,Packing.BundleDirectory.sourceRows] using
      (List.length_filter_le (l:=List.finRange bundles) (p:=fun i => decide ((owner i).val=cell.val)))
  · intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact room i

/-- Genuine per-cell exterior extent certified by the private parser fits
the allocated gap for its report and use tail. -/
theorem report_tail_in_gap {n ext : ℕ} (f : SparseExterior.Field) (hn : 1≤n)
    (room : f.width+f.tail.length≤ext) (small : ext≤TeamScales.width n (1/4)) : f.tail.length ≤ n^2 := by
  exact ((Nat.le_add_left ..).trans (room.trans (small.trans (small_width hn (1/4) (by norm_num))))).trans
    (Nat.le_self_pow (by decide) _)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteJointPacket

/-! # One extended literal for signed geometry, routing, cube and tally

The chosen reader supplies one 81-word reference-packet extension. Its geometry
words and demand-directory pointers occupy positions disjoint from the cube,
lookup and tally operands. The two representations below give the same packet
word for word, so both native startup proofs apply to one physical execution.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA CubeHeaderInstall Packing RoutingOutputs GeometryAdvice

variable {w : ℕ}

/-- The nine words that belong to routing geometry and the positive-width delivery
directory within the complete reference extension. -/
private def routingFields : List ℕ := [64,65,66,67,68,69,70,87,92]

/-- The complete placement and demand operands on an otherwise supplied reference. -/
def routingExtension (old : Fin 81 → Word w) (D : Directory.Layout) (origin edges cells : ℕ) : Fin 81 → Word w :=
  controlsExtension (directoryFields old D) origin edges cells D.entries (D.teams*D.sites)

private theorem routingExtension_other (old : Fin 81 → Word w) (D : Directory.Layout)
    (origin edges cells : ℕ) (i : Fin 81) (h : i.val+31 ∉ routingFields) :
    routingExtension old D origin edges cells i = old i := by
  simp only [routingFields,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  rw [routingExtension,controlsExtension_other _ _ _ _ _ _ _ (by tauto),
    extension_other _ _ _ _ _ _ (by simp only [List.mem_cons,List.not_mem_nil,or_false]; tauto)]
  unfold directoryFields
  split <;> simp_all

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
/-- The natural-valued tally frame already contains each original cube operand.
A second cube overlay recovers the same stored machine word, including its residue. -/
theorem cube_over_signed (task : SignedTaskArena.Layout) (raw team subtotalWidth : ℕ) (old : Fin 81 → Word w) :
    task.cube.extension (task.extension raw team subtotalWidth old) = task.extension raw team subtotalWidth old := by
  have repack (x : Word w) : TeamTapeInputEmit.word w x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  funext i
  fin_cases i <;> first | rfl | exact (repack (TeamTapeInputEmit.word w _)).symm

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
/-- Geometry/placement and static cube/header overlays commute on every one of
the 81 positions. This calculation depends only on the published address layout. -/
private theorem commute (ar : CubeArena.Layout) (old : Fin 81 → Word w) (D : Directory.Layout)
    (origin edges cells header d a bc blocks profile cap : ℕ) :
    pinFields (ar.extension (routingExtension old D origin edges cells)) header d a bc blocks profile cap =
      routingExtension (pinFields (ar.extension old) header d a bc blocks profile cap) D origin edges cells := by
  funext i
  fin_cases i <;> rfl

/-- The one literal vector used by the chosen reader in the signed profile, cube
and sparse report. The initial length-dependent values include the task windows,
report arena, host and pair directories, and the originally supplied fields. -/
noncomputable def signedProfileExtension (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ) :
    Fin 81 → Word w :=
  jointFields (task.cube.extension (routingExtension (task.extension raw team subtotalWidth old) D origin edges cells))
    fresh profile gates outputs width off ell task.cube.header.d task.cube.n task.cube.header.blocks
    task.cube.b task.cube.h task.cube.s

/-- The chosen packet is exactly the extension required by the profile's geometry,
private placement, and populated directory. Its remaining words are the same
tally/cube packet with the secondary cube bootstrap operands installed. -/
theorem signedProfileExtension_geometry (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ) :
    signedProfileExtension task old D origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell =
      Allocation.fields (controlsExtension (directoryFields
        (pinFields (task.extension raw team subtotalWidth old) (Allocation.stop fresh profile gates outputs width w)
          task.cube.header.d (task.cube.n+1) (task.cube.h*task.cube.b) task.cube.header.blocks profile
          (Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)) D)
        origin edges cells D.entries (D.teams*D.sites)) fresh profile gates outputs width off ell := by
  unfold signedProfileExtension jointFields
  rw [commute,cube_over_signed]
  rfl

/-- Every lookup, fixed task and tally word outside the geometry, directory and
secondary-header writes has exactly the stored signed-task value in the same vector. -/
theorem signedProfileExtension_taskWord (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ)
    (i : Fin 81) (unused : i.val+31 ∉ [59,60,61,63,64,65,66,67,68,69,70,87,92,96,97,98,99,100,101,104,105,106,107,108,109,110,111]) :
    signedProfileExtension task old D origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell i =
      task.extension raw team subtotalWidth old i := by
  rw [signedProfileExtension_geometry,Allocation.fields_other _ _ _ _ _ _ _ _ i (by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; tauto)]
  change routingExtension _ D origin edges cells i = _
  rw [routingExtension_other _ _ _ _ _ _ (by
    simp only [routingFields,List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; tauto)]
  exact pinFields_other _ _ _ _ _ _ _ _ i (by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; tauto)

/-- The physical group budget (frame 31) stays in the caller's first
reference-extension word, including in the baseline passed to the native
cube scheduler. -/
theorem routingExtension_budgetWord (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth : ℕ) :
    routingExtension (task.extension raw team subtotalWidth old) D origin edges cells 0 = old 0 := by
  rw [routingExtension_other _ _ _ _ _ _ (by decide)]
  apply Fin.ext
  exact Nat.mod_eq_of_lt (old 0).isLt

/-- The selected routing extension sets the indirect control pointer used by the
cell writer; the geometry overlay does not replace this routing slot. -/
theorem signedProfileExtension_controlPointer (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ)
    (fit : controlsBase origin edges cells D.entries (D.teams*D.sites) < 2^w) :
    (signedProfileExtension task old D origin edges cells raw team subtotalWidth fresh profile gates outputs
      width off ell (61 : Fin 81)).val = controlsBase origin edges cells D.entries (D.teams*D.sites) := by
  rw [signedProfileExtension_geometry,Allocation.fields_other _ _ _ _ _ _ _ _ 61 (by decide)]
  exact Nat.mod_eq_of_lt fit

/-- The five lookup operands and the four native deck operands all survive as the
same signed-task words in the selected reference packet. Indices count from zero
inside the 81-word literal, whose first word goes to frame position 31. -/
theorem signedProfileExtension_lookupWord (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ)
    (i : Fin 81) (field : i.val ∈ [14,40,49,52,53,16,48,50,51]) :
    signedProfileExtension task old D origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell i =
      task.extension raw team subtotalWidth old i := by
  apply signedProfileExtension_taskWord
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at field ⊢
  omega

/-- Each signed report operand at its specified position is the allocator's
actual unsigned value when it fits in the selected reader word. -/
theorem signedProfileExtension_report (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ)
    (i : Fin 81) (report : i.val+31 ∈ [33,34,35,36,38,39,40,44,45,46,71,80,89,90,95]) :
    let previous := fun k => (task.cube.extension old ⟨min (k-31) 80,by omega⟩).val
    let value := task.reportFields raw team subtotalWidth previous (31+i.val)
    value < 2^w → (signedProfileExtension task old D origin edges cells raw team subtotalWidth fresh profile
      gates outputs width off ell i).val = value := by
  intro previous value fit
  rw [signedProfileExtension_taskWord]
  · exact Nat.mod_eq_of_lt fit
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at report ⊢
    omega

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyPrivateCallSource

/-! # Actual report operands survive the typed cell program and selected cube lookups -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyAllocation DiagonalTallyRAM DiagonalTallyMaterialize
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0252 (supplied_unchanged)

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

/-- The actual task-builder, four-word patch prepass, packet initializer and signed private
cell calls preserve the whole indirect input stream. The arithmetic checks use the physical
public descriptor tail, the merged-count allocation and the true per-cell task arena strides. -/
theorem ReportAllocation.supplied_after_calls {w : ℕ} {Site : Type}
    (h : ReportAllocation pre post banks l cs q) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (m m₁ : Memory w) (task : TypedTaskBuilder.Layout) (owned : ℕ → CellPacket.Supplement.Batch.Owned Site)
    (zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr) (zeroHi : l.zeroAddr<pre.start)
    (old : DiagonalTallyMaterialize.supplied m (cellEnd cs q) q.descriptors (cellOperands cs q))
    (published : readings m₁=task.published (readings m))
    (ar : task.Arenas (readings m) w fun i => (owned i).typed)
    (calls : pre.merged ≤ task.calls) (table : pre.merged ≤ task.tasks)
    (end_ : task.bursts+task.burstStride*task.cells ≤ post.start)
    (taskFrame : task.frame=l.frame)
    (supp : ∀ i < task.before (readings m) task.cells,
      pre.merged ≤ (owned i).layout.merged ∧ (owned i).layout.merged<post.start ∧ (owned i).layout.tail+12 ≤ banks.bankStart) :
    let count := task.before (readings m) task.cells
    let patched := CellPacket.Supplement.Batch.written m₁ (fun i => (owned i).cell) count
    let mt := TypedBatch.written patched (fun i => (owned i).typed) count
    (pub 0).val+15<2^w → (CellDispatch.Frame.ofMemory pub mt).base+3*(CellDispatch.Frame.ofMemory pub mt).count ≤ 2^w →
    ∀ {s es t mf}, Runs pub mac callOwnedCells s mt es t mf →
      DiagonalTallyMaterialize.supplied mf (cellEnd cs q) q.descriptors (cellOperands cs q) := by
  intro count patched mt fp room s es t mf run
  apply supplied_unchanged _ _ _ _ _ old
  intro a read
  obtain ⟨lo,middle,_⟩ := h.read_extent zeroLo zeroHi read
  have fpast := h.frameBefore
  have beforePacked : post.start ≤ post.packed := by
    simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
  have rc := ar.calls
  have rt := ar.table
  have rs := ar.scratch
  have clear : ¬task.outputAt a := by
    rintro (tasks|⟨c,hc,e⟩|e)
    · omega
    · change a=task.calls+3*c at e
      omega
    · rw [taskFrame] at e
      omega
  apply CellPacket.Supplement.Batch.preserved_after_calls task m m₁ owned published a clear _ fp room run
  intro i hi
  obtain ⟨mergedLo,mergedHi,tail⟩ := supp i hi
  have v := (TypedTaskBuilder.global_spec task (readings m) hi).1
  obtain ⟨c,sr,br⟩ := ar.starts i hi
  obtain ⟨ps,bs⟩ := ar.widths i hi
  have scratch := Nat.mul_le_mul_left task.scratchStride v
  have burst := Nat.mul_le_mul_left task.burstStride v
  rw [Nat.mul_succ] at scratch burst
  refine ⟨⟨by change a≠(owned i).layout.merged; omega,.inr (tail.trans lo)⟩,?_⟩
  simp only [TypedBatch.Task.Outside,sr,br,c,TypedTaskBuilder.Layout.call]
  omega

/-- The actual two-window preservation returned by the native selected-ID lookup keeps
all cell operands in place, even though they lie on both sides of its write region. -/
theorem ReportAllocation.supplied_after_lookup {w : ℕ}
    (h : ReportAllocation pre post banks l cs q) (m mt : Memory w) (count : ℕ)
    (zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr) (zeroHi : l.zeroAddr<pre.start)
    (old : DiagonalTallyMaterialize.supplied m (cellEnd cs q) q.descriptors (cellOperands cs q))
    (vertices : count ≤ post.bound.vertices)
    (preserved : ∀ a, a<post.lookupRows ∨ post.ids+count ≤ a → mt a=m a) :
    DiagonalTallyMaterialize.supplied mt (cellEnd cs q) q.descriptors (cellOperands cs q) := by
  apply supplied_unchanged _ _ _ _ _ old
  intro a read
  obtain ⟨_,middle,_⟩ := h.read_extent zeroLo zeroHi read
  have limit : pre.merged ≤ pre.limit := by
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four]; omega
  have gap := h.preBefore
  have ids := (post.lookup_separated vertices).2.2.1
  apply preserved
  change a<post.start ∨ post.ids+count ≤ a
  omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACubeArenaGuardFrame

/-! # Protected primary, secondary and powers words of the real padding invocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM Transmission Evaluator BorderVNP.Cube BorderVNP.Cube.Tally
open BorderVNP.Cube.Padding BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources

/-- Every literal header word below the substitution and live scratch arrays survives
pin preparation, the actual geometric reconstruction, private-slot placement and
the native publication of the raw delivery directory. -/
theorem epoch_word {w o : ℕ} (pins : Pins.Layout) (guess : ℕ → Bool) (before : Memory w)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s t : Bank w} {fresh dest clock : ℕ}
    {out : Fin o → ℕ} {es geom slotted}
    (geometry : PackedHistoryCircuit.GeometryReturn pub mac s (Pins.preparedMemory pins guess before pins.count)
      fresh dest clock out es t geom)
    (l : PrivatePlacement.Layout) (image : l.Image (readings geom) l.entries (readings slotted))
    (base : ℕ) (rows : List Packing.Directory.Row) {x : ℕ}
    (inputs : x < pins.ibase ∧ x < pins.hbase) (hg : x < fresh)
    (privateSlot : x < l.raw ∧ x < l.scratch) (raw : x < base) (cnt : x ≠ (pub 0).val+9) :
    Packing.Directory.ISA.publish slotted (pub 0).val base rows x = before x := by
  rw [Packing.Directory.ISA.publish,Function.update_of_ne cnt,
    Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl raw)]
  apply (Fin.ext (image.outside x (fun _ _ => by omega) (Or.inl privateSlot.2))).trans
  exact (geometry.preserved x hg).trans
    (Pins.preparedMemory_other pins guess before pins.count x (fun _ _ => by omega) (fun _ _ _ => by omega))

/-- The initial packet bank and all decoder writes end before the public group tables. -/
theorem Layout.packet_before_public (L : Layout) : L.header.packetBase ≤ L.publicBase := by
  dsimp only [Layout.publicBase,Layout.vertexBase,Layout.singleBank,Layout.packetEnd,CubeHeaderInstall.bankStop]
  omega

/-- A word in the installed power table is still its true power after both stages
of declaration preparation and the complete greedy and directory passes. -/
theorem Layout.power_after_group (L : Layout) (input : ℕ → ℕ) (bits broadcast : ℕ)
    {g : GroupWeights.Layout} {team : TeamNative.Layout} {c : CellBanks.Layout} {p : PairDirectory.Layout}
    {scheduled final : ℕ → ℕ}
    (weights : GroupWeights.ScheduleResult g team ((L.header.decoder broadcast).finalImage
      (L.header.image L.n bits (CubePowers.image L.header.d L.powerBase (L.n+1) input))) scheduled)
    (pairs : PairDirectory.Image p (c.written scheduled c.cells) p.count final)
    (fields : g.weights=L.groupWeights ∧ team.totals=L.teamTotals ∧ team.owners=L.ownerBase ∧
      c.dest=L.hostDirectory ∧ p.table=L.pairDirectory) (i : Fin (L.n+1)) :
    final (L.powerBase+i.val) = CubePowers.image L.header.d L.powerBase (L.n+1) input (L.powerBase+i.val) := by
  obtain ⟨_,_,_,_,_,_,power,group,_⟩ := L.group_order
  have high := L.packet_before_public.trans power
  unfold CubeHeaderInstall.Inputs.packetBase at high
  rw [scheduled_before L weights pairs fields (by have := i.isLt; omega),(L.header.decoder broadcast).finalOutside]
  · simp only [CubeHeaderInstall.Inputs.image,ite_eq_right (show ¬(L.header.header ≤ L.powerBase+i.val ∧
      L.powerBase+i.val < L.header.header+13) by omega)]
  · change L.powerBase+i.val ≠ L.header.header+5; omega
  · right; change L.header.header+13+L.header.entries+L.header.entries ≤ L.powerBase+i.val; omega
  · right; change L.header.header+13+2*L.header.entries+L.header.a ≤ L.powerBase+i.val; omega

/-- All consumed primary literals and selected secondary/power words survive the
row writers, complete routing, immutable table installation and the physical owned
traversal. The resulting `Published` can be passed directly to `Published.decode`. -/
theorem Layout.padding_published {w : ℕ} (L : Layout) (pub : Arg → Word w) (emit : DataWriter.Layout)
    {g : SharedRows.Layout} {m preRoute postRoute installed final : Memory w}
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) (readings preRoute))
    (primaryFrame : g.frame=(pub 0).val) (records : g.records=emit.output) (arena : emit.output=L.records)
    (routed : ∀ x < L.records, postRoute x=preRoute x)
    (f : DiagonalTallyPacketEmit.Frame) (id : TableEntry L.n L.b L.h L.K L.s → ℕ)
    (written : readings installed = CubeConstants.image (CubeConstants.inArena f L.stop L.n L.b L.h L.K L.s)
      (CubeConstants.idBase L.stop L.n L.b L.h L.K L.s) id (readings postRoute))
    (team : ℕ) (axis : Fin (L.n+1)) (selectors : ℕ)
    {A : Data L.n L.header.d L.header.blocks L.b L.h L.K L.s} {owner : Fin L.header.d → ℕ}
    (returned : FiniteEvaluator.CubeTriple.Readback (l := L.scanner (pub 0).val team axis.val selectors)
      A owner L.powerBase L.vertexBase L.publicBase installed final)
    (B : Bootstrap w)
    (header : B.stat L.header.d L.n L.header.blocks L.b L.h L.s = L.header)
    (pre : Published (arenaPointers L) B pub m team axis L.header.d L.header.blocks L.b L.h L.K L.s)
    (low : (pub 0).val+112 ≤ L.header.header) :
    Published (arenaPointers L) B pub final team axis L.header.d L.header.blocks L.b L.h L.K L.s := by
  let scanner := L.scanner (pub 0).val team axis.val selectors
  obtain ⟨_,_,_,_,_,_,pw,gw,gt,tot,od,ph,hr⟩ := L.group_order
  have headLo := L.packet_before_public
  unfold CubeHeaderInstall.Inputs.packetBase at headLo
  have keep (x : ℕ) (below : x < L.records) (ct : x ≠ (pub 0).val+13)
      (src : x ∈ source scanner L.powerBase L.n) (pubCt : x ≠ (pub 0).val+46) :
      final x = m x :=
    L.padding_word pub emit shared primaryFrame records arena routed f id written returned below ct (Or.inl ⟨src,pubCt⟩)
  have fixed (k : ℕ) (hk : k=0 ∨ k∈fixedFields) : final ((pub 0).val+k) = m ((pub 0).val+k) := by
    obtain ⟨src,ct46,ct13⟩ := primary_padding_read (scanner:=scanner) (power:=L.powerBase) (n:=L.n) hk
    have under : k < 112 := by rcases hk with rfl | h; decide; simp [fixedFields] at h; omega
    exact keep _ (by omega) ct13 src ct46
  have secondary (j : ℕ) (hj : j < 13) : final (L.header.header+j) = m (L.header.header+j) := by
    apply keep _ (by omega) (by omega) _ (by omega)
    exact Or.inr (Or.inl (Or.inl (Or.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩)))
  have power : final (L.powerBase+axis.val) = m (L.powerBase+axis.val) := by
    have ix := axis.isLt
    apply keep _ (by omega) (by omega) _ (by omega)
    exact Or.inr (Or.inl (Or.inr ⟨Nat.le_add_right ..,by change L.powerBase+axis.val < L.powerBase+L.n+1; omega⟩))
  constructor
  · have h : final ((pub 0).val) = m ((pub 0).val) := by simpa only [Nat.add_zero] using fixed 0 (Or.inl rfl)
    exact (congrArg Fin.val h).trans pre.core
  · intro j hj
    have h : final ((pub 0).val+31+j.val) = m ((pub 0).val+31+j.val) := by
      simpa only [Nat.add_assoc] using fixed (31+j.val) (Or.inr hj)
    exact h.trans (pre.extended j hj)
  · exact pre.literal
  · have h := secondary 5 (by decide)
    rw [← header] at h
    exact (congrArg Fin.val h).trans pre.axisWord
  · obtain ⟨dst,old,hs⟩ := pre.secondary
    refine ⟨dst,old,fun j hj => ?_⟩
    have read := hs j hj
    have keepH := secondary j (by simp at hj; omega)
    rw [← header] at keepH
    exact (congrArg Fin.val keepH).trans read
  · obtain ⟨input,h⟩ := pre.power
    exact ⟨input,(congrArg Fin.val power).trans h⟩

end RoutingISA.CubeArena

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator Routing

/-- Each genuine complete native return preserves the original public prefix.
All safety and capacity premises come from the common prepared table. -/
theorem SharedRoutePrepared.before_records {R r t d link inner n w : ℕ} {Edge : Type}
    {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool} {ext : Exterior R r link → Bool}
    {L : WireLayout (R+1) r link} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {owner : ℕ → Fin (R+1)} {origin stride : ℕ} {tab : TableLayout} {row : ℕ → TableRow}
    {pub : Fin (R+1) → Arg → Word w} {before : Fin (R+1) → Memory w} {dst ib hb sb : Fin (R+1) → ℕ}
    {guess : Fin (R+1) → ℕ → Bool}
    (h : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (u : Fin (R+1)) {mac : TeamOpcode.Macros w 8} {s : Bank w}
    (z : Returns route (pub u) mac s (before u)) (a : ℕ) (ha : a < tab.records) :
    z.val.2.2 a = before u a :=
  CubeArena.route_before_records tab row (pub u) mac s (before u) h.allocated h.ordered h.rowFit
    (h.base u) (h.fields u) (h.records u) _ (h.frame u) (h.fit u) h.teams (h.capacity u) (h.written u).route z ha

end TeamContraction

end BorderVNP
end Computability
end OAI

end
