module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0370
public import OAI.Computability.BorderVNP.PlaneProof.S0444B
public import OAI.Computability.BorderVNP.PlaneProof.S0446
public import OAI.Computability.BorderVNP.PlaneProof.S0422B
public import OAI.Computability.BorderVNP.PlaneProof.S0360
public import OAI.Computability.BorderVNP.PlaneProof.S0416B
public import OAI.Computability.BorderVNP.PlaneProof.S0446B
public import OAI.Computability.BorderVNP.PlaneProof.S0423
public import OAI.Computability.BorderVNP.PlaneProof.S0315

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalAugmentedPins

/-! # Zero-gate terminal geometry, private extent and chronology on the actual augmented history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained.Terminal

open Packing.Inherited FrozenTape VPVNP.VerifierNetwork

variable {X G Geo : Type} [Fintype X] [Fintype G] [Fintype Geo] {a w d active reserve : ℕ}
variable (S : Format)

local notation "allInputs" => ((X ⊕ Fin reserve) ⊕ S.Output Geo a w d)

/-- Retain the full terminal state for post-sewing work and history adapters. -/
noncomputable def saved : Frame allInputs (S.Output Geo a w d) := Frame.initial Sum.inr

@[simp] theorem saved_size : (saved (X := X) (Geo := Geo) (a := a) (w := w) (d := d) (reserve := reserve) S).size=0 := rfl

/-- Select a terminal route or geometry bit from the saved full outer program. -/
noncomputable def route : Frame allInputs Geo := Frame.initial fun i => .inr (.inl (.inl i))

/-- The width used by the address/export stage. The false column is the true
private work width and the true column is the installed full site extent. -/
noncomputable def width (extent : Bool) : Frame allInputs (Fin a × Fin w) := Frame.initial fun z => .inr (.inl (.inr (z.1,extent,z.2)))

/-- Every frozen enable, owner and scalar field comes from the very same saved
terminal history. No additional evaluation of the chronological tree is needed. -/
noncomputable def history : Frame allInputs (Pins S.Rows S.Payload d) := Frame.initial fun z => .inr (.inr z)

@[simp] theorem route_size : (route (X := X) (a := a) (w := w) (d := d) (reserve := reserve) S (Geo := Geo)).size = 0 := rfl
@[simp] theorem width_size (b : Bool) : (width (X := X) (Geo := Geo) (d := d) (reserve := reserve) (a := a) (w := w) S b).size = 0 := rfl
@[simp] theorem history_size : (history (X := X) (Geo := Geo) (a := a) (w := w) (d := d) (reserve := reserve) S).size = 0 := rfl

variable (aug : Frame (X ⊕ G) ((S.Output Geo a w d) ⊕ Unit)) (ord : G ≃ Fin active) (fit : active≤reserve)
variable (x : X → Bool) (raw : Fin reserve → Bool)
local notation3 "out₀" => fun j : S.Output Geo a w d => aug.eval (Sum.elim x (readProfile ord fit raw)) (.inl j)
local notation3 "branch₀" => Retained.branch aug ord fit x raw

/-- The complete numerical and chronological saved state, at the actual native
profile literal, is exposed directly on these three input selections. -/
theorem read :
    (route S).eval branch₀ = (fun i => out₀ (.inl (.inl i))) ∧
    (∀ b, (width S b).eval branch₀ = fun z => out₀ (.inl (.inr (z.1,b,z.2)))) ∧
    (history S).eval branch₀ = fun j => out₀ (.inr j) := by
  refine ⟨funext fun j => ?_,fun b => funext fun j => ?_,funext fun j => ?_⟩
  · simp [route,Retained.branch]
  · simp [width,Retained.branch]
  · simp [history,Retained.branch]

/-- The input bank for post-sewing transformations and original tape projection
is exactly the augmented history output evaluated on the active broadcast. -/
theorem saved_read : (saved S).eval branch₀ = out₀ := by
  funext j; simp [saved,Retained.branch]

/-- Transport the selected schedule's actual semantic image onto the history
pins consumed by the joined terminal packet. -/
theorem image {A : Type} (siteID : A ↪ Fin a) (program : A → Site) (g : G → Bool)
    (code : readProfile ord fit raw=g)
    (selected : S.schema.Image (fun j => aug.eval (Sum.elim x g) (.inl (.inr j)))
      (siteID.trans Fin.valEmbedding) program) :
    S.schema.Image ((history S).eval branch₀) (siteID.trans Fin.valEmbedding) program := by
  rw [(read S aug ord fit x raw).2.2,code]
  exact selected

end PackedHistoryCircuit.Retained.Terminal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryTerminalFeeds

/-! # The terminal packet from the installed site program and genuine physical address fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening Shortening.PublicCapacity Packing Packing.Inherited FrozenTape
open CellSparse Packet CellAddressCircuit CellAddressPhysical CellAddresses VPVNP.VerifierNetwork ParseBatchSort
open PackedHistoryCircuit.Retained

variable {s : Shape} {n C d k w t : ℕ} {Z H R B E Orig : Type}
variable [Fintype Z] [Fintype H] [Fintype R] [Fintype B] [Fintype E]
variable (F : Fields s.sites s.edges n C d k w Z) (occupied : Fin s.edges → Z) (portUsed : Fin n → Bool)
variable (boxes : Fin s.sites → List (Source.Box Orig))
variable (old : Frame (Z ⊕ H) (Pins R B t)) (fields : Frame (Z ⊕ H) (E × Fin w)) (valid : Z)

/-- Use the chronological, already post-sewn program together with the
absolute final bindings and the physical cell, bit, and box prefix scans. -/
noncomputable def feeds : Feeds (Z ⊕ H) R B (FinalTies.Row s.edges n)
    (FinalTies.Row s.edges n × Fin 9 × Fin w) E s.sites t d k w where
  history := old
  binding := lift (FinalTies.terminalTape F occupied portUsed)
  table := lift ((TerminalTable.bank F boxes).select fun z => TerminalTable.pin z.1 z.2)
  field := fields
  valid := .inl valid

local notation3 "f₀" => feeds F occupied portUsed boxes old fields valid
variable (z : Z → Bool) (h : H → Bool) (cp : 0<C)
local notation3 "x₀" => Sum.elim z h

/-- The three per-site numerical table assumptions of the packet reducer are
actual physical cell, bit and stable box scans. -/
theorem table_values (room : ∀ c, (BankBoxOrdinal.table (fun j => (TerminalTable.cell F cp z j).val) boxes c).length < 2^w) :
    (∀ i, value (fun j => (f₀).table.eval x₀ (i,.inl j)) = (TerminalTable.cell F cp z i).val) ∧
    (∀ i b, value (fun j => (f₀).table.eval x₀ (i,.inr (b,j))) =
      (if b then TerminalTable.boxStart F boxes cp z else TerminalTable.bitStart F z) i) := by
  constructor
  · intro i
    simp only [feeds,lift_eval,Frame.select_eval]
    exact TerminalTable.bank_cell F boxes cp z i
  · intro i b
    cases b
    · simp only [feeds,lift_eval,Frame.select_eval,Bool.false_eq_true,ite_false]
      exact TerminalTable.bank_bits F boxes z i
    · simp only [feeds,lift_eval,Frame.select_eval,ite_true]
      exact TerminalTable.bank_boxes F boxes cp z room i

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (rows : Rows s N) (ports : P ↪ Fin n) (cell : N.Site → Fin C) (state : N.Site → Site)
variable (rep : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z)
variable (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)

include rep sizeFit in
/-- The true, emitted absolute final incidence tape realizes the entire
site-local binding list of the same sorted network directory. -/
theorem bindings (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (one : 1<2^w)
    (live : ∀ i, z (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports) (ordinal : ∀ i, (F.sites i).val=i.val) :
    (FinalTies.tieSchema s.edges n w).Section ((f₀).binding.eval x₀) (rows.site.trans Fin.valEmbedding)
      (FinalCell.binding N (fun v => (cell v).val) rows.site rows.edge ports state) := by
  have eqn : (f₀).binding.eval x₀ = (FinalTies.terminalTape F occupied portUsed).eval z :=
    funext fun j => lift_eval _ _ _ j
  rw [eqn]
  exact FinalTies.terminal_bindings F occupied portUsed N rows ports cell state z rep sizeFit incoming one live used ordinal

include rep sizeFit in
/-- On every actual host the computed two offsets are precisely those used by
the semantic final directory, including the relabeling of inherited box IDs. -/
theorem starts (fs : Orig → List Factor)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    :
    (∀ v, TerminalTable.bitStart F z (rows.site v) =
      siteBase N (fun v => (cell v).val) (cell v).val rows.site (fun v => (state v).size) ⟨v,rfl⟩) ∧
    (∀ v, TerminalTable.boxStart F boxes cp z (rows.site v) =
      FinalCell.firstBox rows.site (fun j => (TerminalTable.cell F cp z j).val) state v) := by
  have same i : (boxes i).length = (FinalCell.slots rows.site (fun v => (state v).boxes) i).length :=
    (List.length_map ..).symm.trans (congrArg List.length (resolved i))
  exact ⟨TerminalTable.bitStart_live F N cell rows.site rows.edge ports state rep sizeFit,fun v => by
    simp only [TerminalTable.boxStart,FinalCell.firstBox,same]⟩

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputsTape

/-! # The original received and allocated inputs support every possible report tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open DiagonalTallyAllocation RoutingISA

private theorem tape_map {l : ReportLayout} {α : Type*} (a : ℕ → Bool) (f : ReportCell l → α)
    (same : ∀ c j, f (c.withTape a j)=f c) (cs : List (ReportCell l)) (j : ℕ) :
    (tapeCells a j cs).map f=cs.map f := by
  induction cs generalizing j <;> simp [tapeCells, *]

private theorem from_cells {l : ReportLayout} (a : ℕ → Bool) (cs : List (ReportCell l)) (p : ℕ)
    {d : ReportCell l} (h : d ∈ tapeCells a p cs) : ∃ c∈cs, ∃ j, d=c.withTape a j := by
  induction cs generalizing p with
  | nil => simp [tapeCells] at h
  | cons c cs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨c,List.mem_cons_self,p,rfl⟩
    · obtain ⟨b,hb,j,rfl⟩ := ih _ h
      exact ⟨b,.tail _ hb,j,rfl⟩

private theorem from_bundles (a : ℕ → Bool) (bs : List ReportBundle) (p : ℕ) {s : ReportBundle}
    (h : s ∈ tapeBundles a p bs) : ∃ b∈bs, ∃ j, s=b.withTape a j := by
  induction bs generalizing p with
  | nil => simp [tapeBundles] at h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨b,List.mem_cons_self,p,rfl⟩
    · obtain ⟨d,hd,j,rfl⟩ := ih _ h
      exact ⟨d,.tail _ hd,j,rfl⟩

private theorem tape_supplement (a : ℕ → Bool) (bs : List ReportBundle) (p : ℕ) :
    supplementWords (tapeBundles a p bs)=supplementWords bs := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    simp only [tapeBundles,supplementWords,List.map_cons,List.sum_cons]
    exact congrArg (fun n => 9*b.positions.length+6+n) (ih _)

private theorem tape_headers (a : ℕ → Bool) (bs : List ReportBundle) (p : ℕ) :
    (tapeBundles a p bs).flatMap (fun b => b.header.words)=bs.flatMap (fun b => b.header.words) := by
  induction bs generalizing p <;> simp [tapeBundles,ReportBundle.withTape, *]

private theorem tape_Received {l : ReportLayout} {c : ReportCell l} {w description : ℕ} {m : ℕ → ℕ}
    (h : c.Received w description m) (a : ℕ → Bool) (p : ℕ) : (c.withTape a p).Received w description m := by
  refine ⟨?_,?_⟩
  · simpa only [ReportCell.withTape,tape_headers] using h.headers
  · intro b hb
    obtain ⟨d,hd,j,rfl⟩ := from_bundles a c.bundles _ hb
    obtain ⟨del,room⟩ := h.sites d hd
    exact ⟨del,⟨room.body,room.descriptionRoom,room.values,room.marked,room.padding,room.translated⟩⟩

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

/-- Replacing guessed bits changes none of the finite-index assignments, actual bank
volumes or original placement fields used by the physical allocation. -/
theorem ReportAllocation.tape (h : ReportAllocation pre post banks l cs q) (a : ℕ → Bool) (p : ℕ) :
    ReportAllocation pre post banks l (tapeCells a p cs) q := by
  refine ⟨h.bankCells,h.postCells,h.frameBefore,h.bankBefore,h.preBefore,h.headers,h.table,h.widths,
    h.supplement,h.stride,h.counters,h.gadgets,h.countWidth,h.initial,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨ix,number⟩ := h.owned
    let eqLen := tapeCells_length a p cs
    let ord := finCongr eqLen
    refine ⟨ord.toEmbedding.trans ix,?_⟩
    intro i
    have same := tape_map a ReportCell.number (fun _ _ => rfl) cs p
    have hn := congrArg (fun xs : List ℕ => xs[i.val]?) same
    have left : i.val < (tapeCells a p cs).length := i.isLt
    have right : i.val < cs.length := (ord i).isLt
    simp only [List.getElem?_map,List.getElem?_eq_getElem left,List.getElem?_eq_getElem right,
      Option.map_some,Option.some.injEq] at hn
    exact hn.trans (number (ord i))
  · intro d hd
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    change c.external=banks.bank c.number ∧ c.supplied+(c.withTape a j).tailWidth ≤ banks.stride
    rw [ReportCell.withTape_tailWidth]
    exact h.receiving c hc
  · intro d hd
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    simpa only [ReportCell.withTape,tape_supplement] using h.supplements c hc
  · rw [tape_map a _ (by intro c j; simp [ReportCell.withTape])]
    exact h.bundleCount
  · intro d hd b hb
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    obtain ⟨s,hs,k,rfl⟩ := from_bundles a c.bundles _ hb
    exact h.marked c hc s hs
  · unfold teamWeighted
    rw [tape_map a _ (by intro c j; simp [ReportCell.withTape,weightedCopies])]
    exact h.uses

/-- The native traversal's original-memory precondition is valid for every report tape,
with precisely the same control words, private receipts and reserved capacities. -/
theorem ReportAllocation.cellInputs_tape (h : ReportAllocation pre post banks l cs q) (w description : ℕ)
    (m : ℕ → ℕ) (data : ReportDirectory.InputData cs w description pre.bound.bundles m)
    (site : SiteIntervals cs description banks.stride) (controlBefore : l.control+28 ≤ banks.bankStart)
    (privateEnd : ∀ c ∈ cs, c.privateWires+c.supplied+c.tailWidth<2^w)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets<2^w) (room : post.fresh<2^w)
    (a : ℕ → Bool) (p : ℕ) : DiagonalTallyCellReports.cellInputs w description (tapeCells a p cs) q l.headers m := by
  refine (h.tape a p).cellInputs w description m data.controls ?_ ?_ ?_ controlBefore ?_ ?_ width coords room
  · have eqn := congrArg List.flatten (tape_map a ReportCell.headerWords (fun c j => c.withTape_headerWords a j) cs p)
    change (tapeCells a p cs).flatMap ReportCell.headerWords=cs.flatMap ReportCell.headerWords at eqn
    rw [eqn]
    exact data.headers
  · intro d hd
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    exact tape_Received (data.received c hc) a j
  · intro d hd b hb
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    obtain ⟨s,hs,k,rfl⟩ := from_bundles a c.bundles _ hb
    rw [ReportCell.withTape_tailWidth]
    exact site c hc s hs
  · intro d hd
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    simpa only [ReportCell.withTape,tapeBundles_length] using data.ranges c hc
  · intro d hd
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    rw [ReportCell.withTape_tailWidth]
    exact privateEnd c hc

namespace ReportDirectory

/-- Every choice tape is executable against the true published memory and the same
fixed allocation of the stable original bundle directory. -/
theorem cellInputs_tape (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout) (l : ReportLayout)
    (owner : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {q : ReportCursor}
    (bind : Bindings pre d rows l) (w description : ℕ) (m : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (rowRoom : rows.Room w) (ctl : l.ScannerControls m) (controlBefore : l.control+28 ≤ banks.bankStart)
    (ctlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (receipt : ∀ j, (source j).delivered l description m ∧ (source j).SiteRoom l w description)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets < 2^w) (space : post.fresh < 2^w) :
    let mem := grouped d owner source m
    let cs := directoryCells d rows l owner source mem counts
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
      (∀ c ∈ cs, c.privateWires+c.supplied+c.tailWidth < 2^w) →
      ∀ a : ℕ → Bool, DiagonalTallyCellReports.cellInputs w description (tapeCells a 0 cs) q l.headers
        (rows.published mem) := by
  intro mem cs alloc slots privateEnd a
  have data := physicalInput d rows l owner source bind w description m counts rowRoom ctl controlBefore
    ctlFrame receipt alloc slots
  exact alloc.cellInputs_tape w description (rows.published mem) data slots controlBefore privateEnd width coords space a 0

end ReportDirectory

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryPublishedCell

/-! # The native supplemental reader's inputs in every physically published sparse cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open CellSparse CellSparse.Packet CellSparse.Packet.Source SiteWords RoutingISA.CellPacket
open VPVNP.BurstRAM RoutingISA

variable {a C p d dest H : ℕ} {O E : Type}
variable {G : SiteWords.Directory (Fin a) O C} {ptr : O → E} {arg : E → ℕ} {mem : ℕ → ℕ}

/-- Concrete prepass inputs. The merged descriptors occupy the prefix of the
cell range, followed by its four reserved triples. -/
structure CellMemory (P : Placed O) (geom exclusive : ℕ) (mem : ℕ → ℕ) : Prop where
  prefixDescriptors : WordsAt mem P.descriptorBase (descriptors (Supplement.prefixChunks P))
  prefixWords : WordsAt mem P.publicBase ((Supplement.prefixParts P).flatMap Part.publicBuffer)
  geometry : WordsAt mem geom (fieldList record P.rows++fieldList vector P.reports)
  count : mem geom = P.rows.length
  tail : WordsAt mem (P.descriptorBase+(descriptors (Supplement.prefixChunks P)).length)
    ([0,geom,1+(P.rows.flatMap record).length+(fieldList vector P.reports).length] ++ List.replicate 9 0)
  endAddress : exclusive = P.descriptorBase+(descriptors (Supplement.prefixChunks P)).length+12

private theorem chunkCount (slot : O → ℕ) (fs : O → List Factor) (xs : List (Source.Part O)) (base : ℕ) :
    (chunks slot H fs base xs).length=xs.length := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [chunks,ih]

/-- All cells share the same reconstructed source/descriptor buffers. Their
absolute addresses are the ranks loaded from the two real native marker columns. -/
theorem Published.cells (h : Published G p d dest H ptr arg mem) (slot : O → ℕ) (fs : O → List Factor)
    (address : ∀ i, arg (ptr i)=slot i) :
    ∃ hf : C+G.words.length+C≤2^p, ∃ hs : C+(Schema.coords (G.referenceRows ptr).length).length+C≤2^d,
    ∀ c : Fin C, ∀ ext scratch burst external,
      let words := sectionRange mem dest (Markers.start hf c) (Markers.stop hf c)
      let table := sectionRange mem (descriptorBank dest p) (Markers.start hs c) (Markers.stop hs c)
      let placed := G.placed c H slot fs words.1 table.1 ext scratch burst external
      let geom := words.1+((Supplement.prefixParts placed).flatMap Part.publicBuffer).length
      CellMemory placed geom (descriptorBank dest p+mem (descriptorBank dest p+(2^d+(Markers.stop hs c).val))) mem := by
  obtain ⟨hf,hs,π,buf⟩ := h
  refine ⟨hf,hs,fun c ext scratch burst external => ?_⟩
  intro words table placed geom
  have r := buf.reserved_split address fs c
  have packed := r.1
  rw [List.append_assoc] at packed
  have prefixRows := packed.left
  have tail := packed.right
  have source := (buf.publicWords c).2
  have parts : plan (G.privateWires c) (G.cellBoxes c) (G.cellRecords c) (G.reports c) =
      Schema.prefixParts G c ++ [.publicWords (fieldList record (G.cellRecords c)++fieldList vector (G.reports c))] := rfl
  rw [parts] at source
  simp only [List.flatMap_append,List.flatMap_singleton,Part.publicBuffer] at source
  refine ⟨prefixRows,source.left,source.right,r.2.1,tail,?_⟩
  have stop := (buf.descriptor_end c).2
  have len := (buf.reserved address fs c).1
  rw [parts,List.length_append,List.length_singleton] at len
  have prefixLen : (descriptors (Supplement.prefixChunks placed)).length=3*(Schema.prefixParts G c).length := by
    rw [descriptors_length,Supplement.prefixChunks,chunkCount]
    rfl
  change table.1+table.2 = _ at stop
  change table.2 = _ at len
  change _ = table.1+(descriptors (Supplement.prefixChunks placed)).length+12
  rw [←stop,prefixLen]; omega

/-- A bounded read of the retained geometry survives the subsequent input and
task initialization stores whenever those addresses have been preserved. -/
private theorem keep_words {m n : ℕ → ℕ} {a : ℕ} {xs : List ℕ} (h : WordsAt m a xs)
    (kept : ∀ i : Fin xs.length, n (a+i.val)=m (a+i.val)) : WordsAt n a xs :=
  fun i => (kept i).trans (h i)

/-- The whole reserved descriptor range, including its final twelve words,
survives the task-row writer. The caller's interval condition also protects
the prefix passed to the sparse private reader. -/
theorem CellMemory.tail_scalars {O : Type} {P : Placed O} {geom exclusive : ℕ} {m : ℕ → ℕ}
    (h : CellMemory P geom exclusive m) (next : ℕ → ℕ)
    (kept : ∀ a, P.descriptorBase ≤ a → a < exclusive → next a=m a) :
    let t := P.descriptorBase+(descriptors (Supplement.prefixChunks P)).length
    next (t+1)=geom ∧ next (t+2)=1+(P.rows.flatMap record).length+(fieldList vector P.reports).length := by
  intro t
  have endEq : exclusive=t+12 := h.endAddress
  have first := h.tail ⟨1,by simp⟩
  have second := h.tail ⟨2,by simp⟩
  have start : P.descriptorBase ≤ t := Nat.le_add_right ..
  exact ⟨(kept (t+1) (by omega) (by omega)).trans first,(kept (t+2) (by omega) (by omega)).trans second⟩

/-- Actual delivered one-copy bodies supply the private chunks of the native
reader after the transmission phase. The geometry preservation assumptions
concern only its two public subintervals and the original descriptor prefix. -/
theorem CellMemory.metadata {O : Type} {exclusive description : ℕ} {origin : ℕ → ℕ}
    (owned : Supplement.Batch.Owned O) (h : CellMemory owned.placed owned.geometry exclusive origin)
    {w : ℕ} (m : Memory w)
    (descKept : ∀ i : Fin (descriptors (Supplement.prefixChunks owned.placed)).length,
      readings m (owned.placed.descriptorBase+i.val)=origin (owned.placed.descriptorBase+i.val))
    (pubKept : ∀ i : Fin ((Supplement.prefixParts owned.placed).flatMap Part.publicBuffer).length,
      readings m (owned.placed.publicBase+i.val)=origin (owned.placed.publicBase+i.val))
    (geomKept : ∀ i : Fin (fieldList record owned.placed.rows++fieldList vector owned.placed.reports).length,
      readings m (owned.geometry+i.val)=origin (owned.geometry+i.val))
    (delivered : ∀ j, Part.original j∈Supplement.prefixParts owned.placed →
      Delivered (description := description) (readings m) (owned.placed.slot j) owned.placed.headerWidth (owned.placed.factors j))
    (room : ∀ j, owned.placed.headerWidth+(boxBody (owned.placed.factors j)).length ≤ description)
    (fits : ∀ j, (boxBody (owned.placed.factors j)).length<2^owned.placed.headerWidth)
    (newRows : WordsAt (readings m) owned.layout.supplement (owned.extra.flatMap record)) :
    Supplement.Batch.Original owned.metadata owned.layout owned.geometry owned.extra m := by
  apply Supplement.Batch.metadataOriginal
  · exact keep_words h.prefixDescriptors descKept
  · exact chunks_stored _ _ _ _ _ _ delivered room fits (keep_words h.prefixWords pubKept)
  · exact keep_words h.geometry geomKept
  · exact newRows

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end
