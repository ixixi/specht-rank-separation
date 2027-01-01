module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0498
public import OAI.Computability.BorderVNP.PlaneProof.S0498B
public import OAI.Computability.BorderVNP.PlaneProof.S0458
public import OAI.Computability.BorderVNP.PlaneProof.S0447B
public import OAI.Computability.BorderVNP.PlaneProof.S0483B
public import OAI.Computability.BorderVNP.PlaneProof.S0381
public import OAI.Computability.BorderVNP.PlaneProof.S0474B
public import OAI.Computability.BorderVNP.PlaneProof.S0453B
public import OAI.Computability.BorderVNP.PlaneProof.S0496
public import OAI.Computability.BorderVNP.PlaneProof.S0485B
public import OAI.Computability.BorderVNP.PlaneProof.S0441
public import OAI.Computability.BorderVNP.PlaneProof.S0431B
public import OAI.Computability.BorderVNP.PlaneProof.S0487

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFragmentOwnedWords

/-! # Actual delivered cell-bank words across the cube installer and owned-group scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0347 (detOfUnsigned)

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

/-- Preserve the word delivered by the returning transmission, at any high
cell-bank address outside the entire fixed cube-constant deck. -/
theorem SharedWriters.owned_delivery_word (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (x : ℕ) (high : ar.publicBase ≤ x)
    (outside : x < ar.stop ∨ CubeConstants.arenaEnd ar.stop id ≤ x) :
    F.output u x = (H u).history.val.2.2 x := by
  refine ((writer.owned_readback symbols handoff receipt u).above x high).trans ?_
  obtain ⟨_,installed⟩ := handoff.install u
  let deck := CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
  let base := CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s
  rcases outside with low | beyond
  · exact TeamHistory.install_before (H u) deck base id (handoff.fits u) (handoff.fields u) installed x low
  · have run := CubeConstants.install_run (H u).pub (H u).macros (H u).history.val.2.1 (H u).history.val.2.2
      deck base id (handoff.fits u) (handoff.fields u)
    have hit := (run.asTest (detOfUnsigned _ (CubeConstants.install_unsigned id).1)).sound installed
    have endIDs : base+(CubeConstants.ids id).length ≤ x := beyond
    have endRecipe : deck.recipes+(CubeConstants.recipes ar.n ar.b ar.h ar.K ar.s).length ≤ x :=
      (Nat.le_add_right base _).trans endIDs
    have after : ar.stop+2 ≤ x := (Nat.le_add_right _ _).trans endRecipe
    exact Fin.ext ((congrFun hit.2 x).trans (CubeConstants.image_outside deck base id _ x
      (by change x ≠ ar.stop; omega) (by change x ≠ ar.stop+1; omega) (.inr endRecipe) (.inr endIDs)))

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteProfilePinnedHeaders

/-! # The finite candidate's common routing, geometry and cube frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open PackedHistoryCircuit Packing RoutingOutputs GeometryAdvice DiagonalResidueRAM CubeHeaderInstall

variable {R r lit link inner n w o nt ng : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (L : Routing.WireLayout (R+1) r link) (u : Fin (R+1))
variable (ext : Exterior R r link → Bool) (bank : Bank w)
variable (lib : Fin 8 → TeamSite.Macro Q Γ nt ng) (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)

set_option maxRecDepth 4500 in
/-- One concrete wide extension supplies both the geometry output schema and
the true native cube-table pointers, including the host bank at word 72. -/
theorem FrontReceipt.routing_headers (task : SignedTaskArena.Layout) (D : Directory.Layout)
    (other : Arg → Word w) (old : Fin 81 → Word w)
    (raw subt start clock fresh origin profile gates outputs width off ell : ℕ)
    (hdr : List Bool) (words : Fin o → ℕ) :
    let A := ProfileArena.arena G L ([] : List (Word w))
    let extra := signedProfileExtension task old D origin task.cube.cables task.cube.cells raw u.val subt
      fresh profile gates outputs width off ell
    let B := ProfileArena.operands G L ([] : List (Word w)) extra Fin.elim0 start u
    let other' := withDemandBase (task.routeBank A.frame other) A.next
    let pub := B.bank (core other' origin task.cube.cables task.cube.cells)
    let F := G.processorFields u Fin.elim0 ext A.ibase A.hbase A.dense
    B.Fits w → A.next ≤ fresh → A.next < 2^w → task.cube.stop < 2^w →
    controlsBase origin task.cube.cables task.cube.cells D.entries (D.teams*D.sites)+8 < 2^w →
    ∀ z : Returns profileFront pub (TeamSiteEvents.macros lib fuel) bank (processorMemory F w),
    FrontReceipt G u ext A.ibase A.hbase A.dense L.header A.broadcastBase pub bank lib ret fuel z A.copied extra
      hdr clock fresh origin words →
      (pub 0).val=A.frame ∧ (extra 41).val=task.cube.hostDirectory ∧
      Header A.frame origin task.cube.cables task.cube.cells D.entries (readings z.val.2.2) ∧
      readings z.val.2.2 (A.frame+92)=controlsBase origin task.cube.cables task.cube.cells D.entries (D.teams*D.sites) ∧
      readings z.val.2.2 (A.frame+8)=A.next := by
  intro A extra B other' pub F fitted reserve small room control z receipt
  have frame : (pub 0).val=A.frame := B.frameBase_word _ fitted
  have fr : A.frame+112 ≤ A.broadcastBase := by change A.frame+112 ≤ A.frame+112+A.copied; omega
  have ib : A.broadcastBase+L.header=A.ibase := rfl
  have hb : A.ibase+A.count=A.hbase := rfl
  have nx : A.hbase+A.count=A.next := rfl
  obtain ⟨_,ordinary,extended⟩ := receipt.route_sources G u ext A.ibase A.hbase A.dense L.header
    A.broadcastBase pub bank lib ret fuel (frame ▸ fr) (by omega) (by omega) (by change A.ibase+A.count ≤ fresh; omega)
  let prev := pinFields (task.extension raw u.val subt old) (Allocation.stop fresh profile gates outputs width w)
    task.cube.header.d (task.cube.n+1) (task.cube.h*task.cube.b) task.cube.header.blocks profile
    (Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
  have before := routing_frame_of_words B other' (directoryFields prev D) origin task.cube.cables task.cube.cells D.entries
    (D.teams*D.sites) fresh profile gates outputs width off ell z.val.2.2 (by omega) ordinary (fun i => by
      rw [extended i]; exact congrFun (signedProfileExtension_geometry ..) i)
  have hostFit : task.cube.hostDirectory<2^w := by
    have ord := task.cube.writer_order
    omega
  have get : (extra 41).val=task.cube.hostDirectory := by
    rw [show extra 41=task.extension raw u.val subt old 41 from signedProfileExtension_taskWord task old D origin task.cube.cables task.cube.cells raw u.val subt fresh profile gates outputs width off ell 41 (by decide)]
    rw [task.extension_cube raw u.val subt old 41 (by decide)]
    exact Nat.mod_eq_of_lt hostFit
  have rawAt := congrArg Fin.val (ordinary (8 : Fin 31))
  have arg : (pub 9).val=A.next := Nat.mod_eq_of_lt small
  exact ⟨frame,get,frame ▸ before.header,frame ▸ before.control,frame ▸ rawAt.trans arg⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostPointers

/-! # The host scatter's original and returned public operands

The static host table pointers and packet strides are words of the selected
signed reference packet. The packet base and number of blocks are loaded
indirectly through the installed secondary header. The native directory,
transmission, and owned-group returns preserve these particular reads.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open VPVNP.BurstRAM BorderVNP.Cube RoutingISA RoutingISA.Transmission LocalRow PackedHistoryCircuit

/-- Primary-frame positions of the fixed host addresses and packet shape. -/
def hostPointerFields : List ℕ := [48,56,58,72,88,91,93,94]

/-- All eight length-only operands have their allocated values in this actual memory. -/
def HostPointers (a : CubeArena.Layout) (frame : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ k ∈ hostPointerFields, ∀ value, a.operand k = some value → mem (frame+k) = value

private theorem pointer_fit {w : ℕ} (a : CubeArena.Layout)
    (room : a.stop < 2^w) (fixed : templateLimit a.n a.b a.h a.K a.s < 2^w)
    {k v : ℕ} (field : k ∈ hostPointerFields) (operand : a.operand k = some v) : v < 2^w := by
  obtain ⟨_,labels,group,pair,host,records,reserved,endRoom⟩ := a.writer_order
  have ordPower : a.ordinalBase+a.cables=a.powerBase := rfl
  have powerGroup : a.powerBase+(a.n+1)≤a.groupWeights := a.group_order.2.2.2.2.2.2.2.1
  have alpha : a.dataMean+a.alphabet=a.widthBase := rfl
  have widthOrd : a.widthBase≤a.ordinalBase := Nat.le_add_right ..
  have single := a.separated.2.1
  have vertex : a.vertexBase ≤ a.publicBase := Nat.le_add_right ..
  have selector := selector_room a.n a.b a.h a.K a.s
  unfold templateLimit at fixed
  simp only [hostPointerFields,List.mem_cons,List.not_mem_nil,or_false] at field
  rcases field with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [CubeArena.Layout.operand,Option.some.injEq] at operand <;> subst v <;> omega

variable {w : ℕ} (task : SignedTaskArena.Layout) (old : Fin 81 → Word w) (D : Packing.Directory.Layout)
variable (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ)

local notation "selected" => signedProfileExtension task old D origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell

/-- Each of the host words keeps its exact unsigned spelling through the signed
report, geometry, directory and header overlays of the one physical literal. -/
theorem signed_host_pointer (i : Fin 81) (field : 31+i.val ∈ hostPointerFields) (v : ℕ)
    (operand : task.cube.operand (31+i.val)=some v)
    (room : task.cube.stop < 2^w) (fixed : templateLimit task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s < 2^w) :
    (selected i).val = v := by
  have range := pointer_fit task.cube room fixed field operand
  rw [signedProfileExtension_taskWord,task.extension_cube,CubeArena.Layout.extension,operand,Option.elim_some]
  · exact Nat.mod_eq_of_lt range
  all_goals
    simp only [hostPointerFields,List.mem_cons,List.not_mem_nil,or_false,not_or] at field ⊢
    omega

/-- Any genuine boot of this selected reference packet has all the static host
words. Only those eight addresses will be transported to the physical scatter. -/
theorem host_pointers_boot {pub : Arg → Word w} {f : BroadcastFrame} {bits : List Bool} {m : Memory w}
    (pins : BootPins pub f selected bits m) (room : task.cube.stop < 2^w)
    (fixed : templateLimit task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s < 2^w) :
    HostPointers task.cube (pub 0).val (readings m) := by
  intro k field v operand
  have limits : 31 ≤ k ∧ k ≤ 111 := by
    simp only [hostPointerFields,List.mem_cons,List.not_mem_nil,or_false] at field
    omega
  let i : Fin 81 := ⟨k-31,by omega⟩
  have index : 31+i.val=k := by dsimp [i]; omega
  have ext := pins.extension i
  rw [Nat.add_assoc,index] at ext
  exact (congrArg Fin.val ext).trans (signed_host_pointer task old D origin edges cells raw team subtotalWidth
    fresh profile gates outputs width off ell i (index ▸ field) v (index ▸ operand) room fixed)

variable {a : CubeArena.Layout} {frame : ℕ} {before after : ℕ → ℕ}

/-- The eight host operands survive any memory pass preserving their actual addresses. -/
theorem HostPointers.transfer (p : HostPointers a frame before)
    (keep : ∀ k ∈ hostPointerFields, after (frame+k) = before (frame+k)) : HostPointers a frame after :=
  fun k hk v operand => (keep k hk).trans (p k hk v operand)

/-- The original signed pointers survive both actual public directory writers. -/
theorem HostPointers.after_directory (p : HostPointers a frame before)
    {controls R : ℕ} {axis : Fin (a.n+1)} {input : ℕ → ℕ}
    (entry : Evaluator.NativeEntry a frame controls axis R input before after)
    (low : frame+112 ≤ a.header.header) : HostPointers a frame after := by
  apply p.transfer
  intro k field
  simp only [hostPointerFields,List.mem_cons,List.not_mem_nil,or_false] at field
  exact entry.low _ (by omega)

/-- The native data writer changes the record count and output rows. Its real
shared-writer entry still contains the original signed host words. -/
theorem HostPointers.after_data {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {width R controls : ℕ} {axis : Fin (a.n+1)} {rr rt : Bank w} {initial last : Memory w}
    {es : List (TeamRAM.Event w)} {input : ℕ → ℕ}
    (p : HostPointers a (pub 0).val (readings initial))
    (W : Evaluator.WriterHistory a.n width pub mac rr initial es rt last)
    (entry : Evaluator.NativeEntry a (pub 0).val controls axis R input (readings initial) (readings W.dataInput))
    (ready : Evaluator.DataReady pub W.dataInput)
    (records : (DataWriter.layout (readings pub) (readings W.dataInput)).output = a.records)
    (low : (pub 0).val+112 ≤ a.header.header) : HostPointers a (pub 0).val (readings W.sharedInput) := by
  apply (p.after_directory entry low).transfer
  intro k field
  simp only [hostPointerFields,List.mem_cons,List.not_mem_nil,or_false] at field
  have before : (pub 0).val+k < a.records := by have := Evaluator.secondary_le_records a; omega
  apply congrArg Fin.val
  rw [W.dataImage ready,DataWriter.publish,Function.update_of_ne (by omega : (pub 0).val+k ≠ (pub 0).val+13),
    Packing.Directory.ISA.putWords_outside _ _ _ _ (.inl (records ▸ before))]

/-- The stored primary header pointer supplies both indirect operands at the native
host scatter, including the packet address at offset eight. -/
theorem host_header_reads {src final : ℕ → ℕ} {team axis : ℕ} {owner : Fin a.header.d → ℕ}
    {pub : Arg → ℕ} {rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ}
    (scanner : a.ScannerWords frame team axis owner pub src rows)
    (primary : ∀ k ∈ [61,63], final (frame+k)=src (frame+k))
    (secondary : ∀ k ∈ [7,8], final (a.header.header+k)=src (a.header.header+k)) :
    let l := HostScatter.Layout.fromFrame frame final
    l.packets = a.header.packetBase ∧ l.blocks = a.header.blocks ∧ l.bc = a.h*a.b := by
  have header := scanner.setup.header
  change src (pub 0+63)=a.header.header at header
  rw [scanner.frameBase] at header
  have width := scanner.setup.bc
  change src (pub 0+61)=a.h*a.b at width
  rw [scanner.frameBase] at width
  change final (final (frame+63)+8)=_ ∧ final (final (frame+63)+7)=_ ∧ final (frame+61)=_
  rw [primary 63 (by decide),header,secondary 8 (by decide),secondary 7 (by decide),primary 61 (by decide)]
  exact ⟨scanner.setup.bank,scanner.setup.blocks,width⟩

/-- The complete host metadata and both source bases, assembled from actual
static pointer words and indirect secondary-header readback. -/
theorem HostPointers.host_words (p : HostPointers a frame after)
    (dynamic : let l := HostScatter.Layout.fromFrame frame after
      l.packets = a.header.packetBase ∧ l.blocks = a.header.blocks ∧ l.bc = a.h*a.b) :
    HostWords a frame after ∧ (HostScatter.Layout.fromFrame frame after).packets = a.header.packetBase ∧
      (HostScatter.Layout.fromFrame frame after).singles = a.singleBank ∧
      (HostScatter.Layout.fromFrame frame after).selectorWidth = Tally.selectorWidth a.n a.K a.h :=
  ⟨⟨p 48 (by decide) _ rfl,p 56 (by decide) _ rfl,p 58 (by decide) _ rfl,p 72 (by decide) _ rfl,
      p 91 (by decide) _ rfl,dynamic.2.1,dynamic.2.2,p 93 (by decide) _ rfl⟩,
    dynamic.1,p 88 (by decide) _ rfl,p 94 (by decide) _ rfl⟩

end FiniteEvaluator.CubeAllocation

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator.CubeAllocation

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

/-- The actual returned owned-group memory has every static and indirect host
scatter operand. The native writes to the event and vertex counters lie outside
each required primary or secondary frame word. -/
theorem SharedWriters.owned_host_words (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (static : HostPointers ar g.frame (src u)) :
    let frame := readings (F.pub u) 0
    let mem := readings (F.output u)
    let l := HostScatter.Layout.fromFrame frame mem
    HostWords ar frame mem ∧ l.packets = ar.header.packetBase ∧ l.singles = ar.singleBank ∧
      l.selectorWidth = Tally.selectorWidth ar.n ar.K ar.h := by
  intro frame mem l
  have actual : frame = readings (H u).pub 0 := by dsimp only [frame]; rw [handoff.pub u]
  have base : g.frame = frame := (handoff.frame u).trans actual.symm
  have low := (handoff.room u).primary
  rw [←actual] at low
  have bounds := ar.writer_order
  have below : ar.header.header+13 ≤ ar.records := by omega
  have primary (k : ℕ) (endFrame : k < 112) (emit : k ≠ 13) (vertex : k ≠ 46) :
      mem (frame+k) = src u (frame+k) :=
    writer.owned_output_static symbols handoff receipt u _ (by omega) (.inl (by omega))
      (by rw [base]; omega) (by change frame+k ≠ frame+46; omega)
  rw [base] at static
  apply HostPointers.host_words
  · apply static.transfer
    intro k field
    simp only [hostPointerFields,List.mem_cons,List.not_mem_nil,or_false] at field
    exact primary k (by omega) (by omega) (by omega)
  · have scanner := handoff.source u
    rw [←actual] at scanner
    apply host_header_reads scanner
    · intro k field
      simp only [List.mem_cons,List.not_mem_nil,or_false] at field
      exact primary k (by omega) (by omega) (by omega)
    · intro k field
      simp only [List.mem_cons,List.not_mem_nil,or_false] at field
      exact writer.owned_output_static symbols handoff receipt u _ (by omega) (.inl (by omega))
        (by rw [base]; omega) (by change ar.header.header+k ≠ frame+46; omega)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteCanonicalSchedule

/-! # The actual schedule return on the canonical declaration of a packet assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open LocalRow CubeArena CubeHeaderInstall TeamContraction.JointHeader Transmission
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0445B (canonicalRead)

variable {w R : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {widths : I → ℕ}
local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base (D.directory pp lp)
local notation "num" => List.length (D.directory pp lp)

private theorem actualMinimum {n d blocks b h K s cap : ℕ} (sel : Packet n d blocks → Selector n K h)
    (raw : Broadcast n d cap) (size : cap = declarationCap n d blocks b h s)
    (spells : (size ▸ raw) = broadcast b s sel) : declarationInRange raw ∧ declaredMinimum raw := by
  subst cap
  change raw = broadcast b s sel at spells
  subst raw
  exact broadcast_passes_minimum b s sel

/-- For the true packet declaration the reached histogram passes every capacity guard.
The returned prefix records both physical directory images, and the full eleven native passes
yield the two writer receipts and their exact clock. -/
theorem SlottedWriter.canonical_schedule (P : SlottedWriter a D pp lp pins pub slotted base cell id widths)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (select : Packet a.n a.header.d a.header.blocks → Selector a.n a.K a.h) (rawDecl : Broadcast a.n a.header.d a.header.cap)
    (R X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let i := chosen a.b a.s select
    let decl : LengthDeclaration a.n a.header.d := (i,subtotals itemRow (crossCount a.b a.s select) i)
    let wl := weightLayout a frame i.val
    let tl := teamLayout a R
    let labelTicks := labelPrefixCost frame (readings initialRAM)
    let ticks := ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
        (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame
    CanonicalInput pub mac f a ext raw R X i.val reg initialRAM → ∀ shape : a.header = physical,
      (show a.header.cap = declarationCap a.n a.header.d a.header.blocks a.b a.h a.s by rw [shape]; rfl) ▸ rawDecl = broadcast a.b a.s select →
      frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header → 2 ≤ a.header.d → 0 < a.header.blocks →
      0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w → f.teams=R+1 → a.teams=R+1 → (old 0).val=X →
      1000000 < 2^w → 1000000*X*(R+1) < 2^w → controls+10 < a.header.header →
      readings initialRAM (frame+92)=controls ∧ readings initialRAM (controls+9)=a.cellBank ∧
        readings initialRAM (controls+10)=a.cellStride → num+a.header.d.choose 2 ≤ a.maxRows →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg initialRAM tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ (∀ x < a.publicBase, readings selected x=readings initialRAM x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let group := fun j : Fin a.header.d => TeamNative.owner R (wl.weight input) j.val
        let owner := a.receivingOwner frame i R input
        TestRun pub mac (.block (beforeWriters a.n (selectorWidth a.n a.K a.h))) reg initialRAM ticks True
          (fun z => WriterSources a frame controls f.team R decl group (readings pub) input (readings initialRAM) z.mem w) ∧
        PublicSchedule a D pp lp owner decl group pins pub mac reg initialRAM (ticks+writerTicks num a.header.d) True := by
  intro frame raw physical ext i decl wl tl labelTicks ticks canonical shape spells low copied two blocks bank fit teams reserved
    budget million scaled control pointers rows
  have size : a.header.cap = declarationCap a.n a.header.d a.header.blocks a.b a.h a.s := by rw [shape]; rfl
  obtain ⟨ix,vals⟩ := canonicalRead select rawDecl size spells
  have actual := actualMinimum select rawDecl size spells
  obtain ⟨tr,mid,selected,run,cost,kept,full⟩ := P.pinned_schedule_with_sources f old fresh gates outputs width off ell controls
    mac reg G claims pad rawDecl R X canonical.boot shape low copied two blocks bank fit canonical.fit canonical.cells
    teams reserved budget million scaled control pointers rows
  have eqFin : Fin.ofNat (a.n+1) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  change readCode (a.n+1) rawDecl.1 = i.val at ix
  simp only [ix,eqFin,vals] at full
  have valid := canonical.guard run
  obtain ⟨before,complete⟩ := full (fun _ => valid.1)
  have admitted := And.intro actual.1 (And.intro actual.2 valid.2)
  refine ⟨tr,mid,selected,run,cost,kept,before.mono le_rfl ⟨fun _ => trivial,fun _ => admitted⟩ (fun _ h => h),
    fun _ => complete.1 admitted,?_⟩
  intro es t mt ret
  exact ⟨trivial,(complete.2 ret).2⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalRegisteredHostScan

/-! # The original host reader on its registered routed assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open BorderVNP.Cube Cube.Physical Cube.Physical.NativeAssignments

/-- Apply a registered reader to the matching physical transmission and its same native
observation. The requested output keeps both endpoint payloads of the original route. -/
theorem registeredHostScan {R w : Nat} {ar : CubeArena.Layout}
    {registered resident : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) →
      Fin ar.header.d → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {raw : Symbols ar.header.d → List Bool}
    {group : Fin ar.header.d → Fin (R+1)} {owned : TeamRows.Returns (Fin (R+1)) ar w}
    (names : registered=resident) (matched : Matching ar resident decl raw)
    (seen : ObservedOwned ar decl group owned resident raw matched.val)
    {claim : Routed (b:=ar.b) (s:=ar.s) registered → Prop}
    (read : ∀ mat : Matching ar registered decl raw, ObservedOwned ar decl group owned registered raw mat.val →
      claim mat.val) :
    claim (matched.val.atRegisteredOwner names) := by
  cases names
  exact read matched seen

end TeamContraction

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.Inherited

/-- Padding outside the live slots reads the same complete payload after recovering the registered owner. -/
theorem Routed.pins_atRegisteredOwner {D C n d blocks K h b s : Nat} {P Team : Type}
    {bits : P → Nat} (N : Network D P bits) (cell : N.Site → Fin C)
    {registered resident : (Packet n d blocks → Selector n K h) → Fin d → Team}
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (physical : Routed (b:=b) (s:=s) resident) (names : registered=resident) :
    RoutedPins N cell registered slot (physical.atRegisteredOwner names) ↔ RoutedPins N cell resident slot physical := by
  cases names
  rfl

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end
