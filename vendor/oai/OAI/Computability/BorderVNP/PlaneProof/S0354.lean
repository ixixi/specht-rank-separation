module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0340
public import OAI.Computability.BorderVNP.PlaneProof.S0305
public import OAI.Computability.BorderVNP.PlaneProof.S0325
public import OAI.Computability.BorderVNP.PlaneProof.S0289
public import OAI.Computability.BorderVNP.PlaneProof.S0339
public import OAI.Computability.BorderVNP.PlaneProof.S0335
public import OAI.Computability.BorderVNP.PlaneProof.S0259
public import OAI.Computability.BorderVNP.PlaneProof.S0085
public import OAI.Computability.BorderVNP.PlaneProof.S0250
public import OAI.Computability.BorderVNP.PlaneProof.S0345
public import OAI.Computability.BorderVNP.PlaneProof.S0336
public import OAI.Computability.BorderVNP.PlaneProof.S0344

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedGridSourceInventory

/-! # Exact inventory and distinct native tags of the prewired bottom grid

The actual routed original vertex is retained for each parameter and exponent
position. Copies of a bottom bundle consume one bit for each such original
position; subdivision and grouping do not create additional uses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse BottomReports GridBoxes GridPlacement Cover TeamContraction TallySidecar
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0340 (keyProperties labelKey)
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p)
local notation "V" => Fin q → Deck (depth+2)
local notation "rules₀" => W.routedRules position (sidecarReport code)
/-- True original one-copy factors at this routed cell, with the published
parameter and bit-position source names. -/
noncomputable abbrev nativeFactors (c : V) :=
  factors (W.routedFine position) (cell position W.route) c siteID edgeID portID
    (fun v => (rules₀) v.val)
local notation "rows₀" => W.nativeFactors position code siteID edgeID portID

/-- Both immutable scalar labels are retained by the three-field native source tag. -/
theorem sidecarReport_injective : Function.Injective (sidecarReport code (r := r) (d := d)) := by
  intro j k h
  exact Prod.ext (code.injective (congrArg Port.base h)) (Fin.ext (congrArg Port.copyStride h))

/-- One-copy source tags in the original factor order are distinct as typed
ports, before conversion to the private three-field positions. -/
theorem sidecar_tags_nodup (c : V) (next : ℕ) :
    ((sidecar next (rows₀ c)).map Prod.fst).Nodup := by
  apply List.Nodup.of_map (fun p : Port => (p.base,p.copyStride))
  have h := (keyProperties W position code siteID edgeID portID c next).1
  simpa only [sidecarPositions,positions,List.map_map,Function.comp_def,labelKey] using h

set_option maxHeartbeats 1000000 in
/-- The complete native tag at a physical row decodes to the real owned
parameter and exponent index; its remaining field is the fixed zero. -/
theorem sidecar_tag_at (c : V) (next : ℕ) (i : Fin (sidecar next (rows₀ c)).length) :
    ((sidecar next (rows₀ c)).get i).1 = sidecarReport code
      (W.sidecarEquiv position code siteID edgeID portID c next ⟨i.val,by simpa [sidecarPositions,positions] using i.isLt⟩).val := by
  let pos : Fin (W.sidecarPositions position code siteID edgeID portID c next).length :=
    ⟨i.val,by simpa [sidecarPositions,positions] using i.isLt⟩
  let j := W.sidecarEquiv position code siteID edgeID portID c next pos
  let tag := ((sidecar next (rows₀ c)).get i).1
  have hm : tag ∈ (sidecar next (rows₀ c)).map Prod.fst := List.mem_map.mpr ⟨_,List.get_mem _ i,rfl⟩
  rw [sidecar_tags] at hm
  obtain ⟨f,hf,htag⟩ := List.mem_filterMap.mp hm
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
  rw [factorTag_rule] at htag
  obtain ⟨k,_,hk⟩ := (W.routed_ruleTag_iff position (sidecarReport code) u.val tag).mp htag
  have prop := W.sidecarEquiv_fields position code siteID edgeID portID c next pos
  have hfield : tag.base = code j.val.1 ∧ tag.copyStride = j.val.2.val := by
    simpa only [tag,j,sidecarPositions,positions,pos,List.get_eq_getElem,List.getElem_map] using
      And.intro prop.1 prop.2.1
  have hj : k = j.val := Prod.ext (code.injective ((congrArg Port.base hk).trans hfield.1))
    (Fin.ext ((congrArg Port.copyStride hk).trans hfield.2))
  exact hk.symm.trans (congrArg (sidecarReport code) hj)

/-- The exact one-copy use count over all cells is the number of parameter and
exponent pairs in the prewired query. -/
theorem sidecar_total_count :
    (∑ c : V, count (rows₀ c)) = Fintype.card (WeightSites n g r d) := by
  let w : WeightSites n g r d ↪ (W.routedFine position).Site :=
    (BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d)).trans Function.Embedding.inl
  apply total_grid_count (W.routedFine position) (cell position W.route) siteID edgeID portID
    (rules₀) w
  intro v
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨tag,ht⟩
    obtain ⟨j,hj,_⟩ := (W.routed_ruleTag_iff position (sidecarReport code) v tag).mp ht
    exact ⟨j,hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨_,(W.routed_ruleTag_iff position (sidecarReport code) v _).mpr ⟨j,hj,rfl⟩⟩

/-- Across any number of bottom bundles with the prescribed copy count, the
native weighted-use entries are exactly one per parameter, bit place and copy. -/
theorem sidecar_total_copies (bundles copies : ℕ) (next : Fin bundles → V → ℕ) :
    (∑ z : Fin bundles, ∑ c : V,
      (W.sidecarPositions position code siteID edgeID portID c (next z c)).length*copies) =
      bundles*Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n)*Nat.clog 2 (r*(2*d.val+1)+1)*copies := by
  change (∑ z : Fin bundles, ∑ c : V, (positions (next z c) (rows₀ c)).length*copies) = _
  simp only [positions_length,← Finset.sum_mul]
  rw [W.sidecar_total_count position code siteID edgeID portID]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    WeightSites,Fintype.card_prod,Nat.mul_assoc]

/-- Independent private placement choices in distinct bottom bundles have the
same exact source count. The native rows may have different names and orders. -/
theorem sidecar_total_witnesses (bundles copies : ℕ) (wits : Fin bundles → WiredWitness G d D q depth order state)
    (sites : ∀ b, ((wits b).routedFine position).Site ↪ Fin s)
    (edges : ∀ b, ((wits b).routedFine position).Edge ↪ Fin m) (next : Fin bundles → V → ℕ) :
    (∑ b : Fin bundles, ∑ c : V,
      ((wits b).sidecarPositions position code (sites b) (edges b) portID c (next b c)).length*copies) =
      bundles*Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n)*Nat.clog 2 (r*(2*d.val+1)+1)*copies := by
  have hb (b : Fin bundles) : (∑ c : V,
      ((wits b).sidecarPositions position code (sites b) (edges b) portID c (next b c)).length*copies) =
      Fintype.card (WeightSites n g r d)*copies := by
    change (∑ c : V, (positions (next b c) ((wits b).nativeFactors position code (sites b) (edges b) portID c)).length*copies) = _
    simp only [positions_length,← Finset.sum_mul]
    rw [(wits b).sidecar_total_count position code (sites b) (edges b) portID]
  simp only [hb,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    WeightSites,Fintype.card_prod,Nat.mul_assoc]

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomReportBundle

/-! # The scanner's actual immutable payload and weighted-copy choices

The report-side source list is extracted before private wiring and padding
are added. The opaque payload still contains the complete staged and padded
one-copy box. The scanner's bit at each row-major occurrence is the actual
original selected wire in its physical copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse DiagonalTallyCellReports

/-- The true typed report bundle for a one-copy payload and its original marked
sources. Its use function reads only the selected fine lane of each actual copy. -/
def physicalBundle (h : BundleHeader) (body original : List Factor) (bank : ℕ → Bool) : ReportBundle where
  header := h
  factors := body
  positions := positions h.orig original
  uses i :=
    let rc := finProdFinEquiv.symm i
    bank (h.boxBase+rc.2.val*h.stride+(selectedWires original)[rc.1.val]'(by
      have bound := rc.1.isLt
      simpa only [selectedWires_length,positions_length] using bound))

/-- Resolving the physical copy index returns the selected original wire and the
two immutable source labels written in the decoded private metadata. -/
theorem physicalBundle_use (h : BundleHeader) (body original : List Factor) (bank : ℕ → Bool)
    (r : Fin (positions h.orig original).length) (i : Fin h.copies) :
    (physicalBundle h body original bank).uses (finProdFinEquiv (r,i)) =
      bank (h.boxBase+i.val*h.stride+(selectedWires original)[r.val]'(by
        simpa only [positions_length,selectedWires_length] using r.isLt)) := by
  let get (p : Fin (positions h.orig original).length × Fin h.copies) :=
    bank (h.boxBase+p.2.val*h.stride+(selectedWires original)[p.1.val]'(by
      simpa only [selectedWires_length,positions_length] using p.1.isLt))
  exact congrArg get (finProdFinEquiv.symm_apply_apply (r,i))

/-- Every listed position/copy pair denotes precisely its own native operand row. -/
theorem physicalBundle_source (h : BundleHeader) (body original : List Factor) (bank : ℕ → Bool)
    (r : Fin (positions h.orig original).length) (i : Fin h.copies) :
    (physicalBundle h body original bank).source (finProdFinEquiv (r,i)) = (positions h.orig original)[r.val] := by
  have hp : 0 < h.copies := i.pos
  have hv : (finProdFinEquiv (r,i)).val / h.copies = r.val := by
    change (i.val+h.copies*r.val)/h.copies = r.val
    rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt i.isLt,Nat.zero_add]
  let j : Fin (positions h.orig original).length := ⟨(finProdFinEquiv (r,i)).val/h.copies,hv ▸ r.isLt⟩
  change (positions h.orig original)[j.val] = (positions h.orig original)[r.val]
  exact congrArg (fun a : Fin (positions h.orig original).length => (positions h.orig original)[a.val])
    (show j = r from Fin.ext hv)

/-- With a passing one-copy table and the actual supplemental records, the outer
guessed bit at the compact cursor is precisely the corresponding original wire
choice used by the native report operand. -/
theorem physicalBundle_use_forced (h : BundleHeader) (body original : List Factor) (bank : ℕ → Bool)
    (boxes : List (List Factor)) (cursor : ℕ) (r : Fin (positions h.orig original).length) (i : Fin h.copies)
    (hs : h.stride = bottomStride h.orig h.cap) (hc : count original ≤ h.cap)
    (reportPass : ∀ row ∈ reportRows h.boxBase h.orig h.cap h.copies cursor original, row.Valid boxes bank)
    (boxPass : ∀ f ∈ stage h.orig original, (f.observe bank (h.boxBase+i.val*h.stride) i.val).isSome = true) :
    (physicalBundle h body original bank).uses (finProdFinEquiv (r,i)) =
      bank (cursor+r.val*h.copies+i.val) := by
  have bound : r.val < count original := by simpa only [positions_length] using r.isLt
  have selected := ((stage_pass bank _ i.val h.orig original).mp boxPass).2 ⟨r.val,bound⟩
  have bound' := (reportRows_valid bank boxes h.boxBase h.orig h.cap h.copies cursor original hc).mp reportPass
    i.val i.isLt r.val (lt_of_lt_of_le bound hc)
  rw [physicalBundle_use]
  exact selected.symm.trans (by simpa only [hs,stageValue,ite_eq_left bound] using bound')

end Packing.BottomReports

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited DiagonalTallyCellReports
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (sites : N.Site ↪ Fin ns) (edges : N.Edge ↪ Fin ne)
variable (ports : P ↪ Fin np) (channels : Q ↪ Fin qe) (groups : A ↪ Fin qa) (v : C)
variable (rules : ∀ w : {u : N.Site // cell u = v}, Rule N w.val)

local notation "G" => grouped (H := H) (src := src) (dst := dst) N cell position width owner
local notation "fs" => GridBoxes.factors N cell v sites edges ports rules

/-- The actual report bundle handed to the cell scanner. Its opaque body includes
private fine ties, both padding checks and all staged original factors; the sidecar
lists only the original weighted sources. -/
noncomputable def reportBundle (slot base copies capFine capReport : ℕ) (bank : ℕ → Bool) : ReportBundle :=
  let orig := capFine+incoming G v
  let hdr : BundleHeader := ⟨slot,copies,base,bottomStride orig capReport,capReport,orig⟩
  physicalBundle hdr (stored N cell position pack width owner lane aligned sites edges ports channels groups v
    rules capFine capReport) fs bank

/-- The physical private box is read with its full original one-copy body and the
weighted-only metadata is decoded at its fixed public displacement. -/
theorem delivered_bundle {description w : ℕ} (mem : VPVNP.BurstRAM.Memory w)
    (Hbit bodyCap slot base copies capFine capReport : ℕ) (bank : ℕ → Bool) :
    let b := reportBundle N cell position pack width owner lane aligned sites edges ports channels groups v rules
      slot base copies capFine capReport bank
    (Packet.Source.boxBody b.factors).length ≤ bodyCap →
    Hbit+bodyCap+(TallySidecar.bits Hbit b.positions).length ≤ description →
    (∀ j : Fin description, (mem (slot+j.val)).val =
      (Packet.Source.siteWithTally Hbit bodyCap b.factors (TallySidecar.bits Hbit b.positions) j).toNat) →
    DiagonalTallyBits.WordsAt mem (slot+Hbit+bodyCap) (TallySidecar.words Hbit b.positions) := by
  intro b hbody hfit arrived
  exact TallySidecar.delivered_words mem slot Hbit bodyCap b.factors b.positions hbody hfit arrived

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeSparseContinuation

/-! # The positive native continuation with physical sparse exterior packets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM CellSparse CellDispatch

/-- Build the true typed source used by the positive branch from stored seven-word
tasks and the private sparse-exterior routine. Each physical burst contains the
supplied intervals and reports. The semantic cell reads the restored zero-filled
logical coordinates throughout its original signed instruction stream. -/
noncomputable def TypedRowsAt.ofSparseRows {w n table count : ℕ} (pub : Arg → Word w) (m : Memory w)
    (tasks : ℕ → TypedBatch.Task) (D : ℕ → Directory) (privateWires : ℕ → ℕ) (external : ℕ → SparseExterior.Field)
    (frame : (pub 0).val+90 < 2^w) (width : (m ((pub 0).val+30)).val=w)
    (base : (m ((pub 0).val+89)).val=table) (len : (m ((pub 0).val+90)).val=count) (space : table+7*count ≤ 2^w)
    (allocated : TypedBatch.Allocated w table count tasks)
    (stored : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m)
    (taskRoom : ∀ i < count, (tasks i).callRow+2 < 2^w ∧ (tasks i).cell.Room w)
    (control : TypedBatch.ControlLayout pub m tasks count)
    (directory : let f := Frame.ofMemory pub m
      f.base+3*f.count ≤ 2^w)
    (placed : TypedBatch.PlacedRows pub m tasks count n (fun i => ⟨D i,privateWires i,(external i).bytes⟩))
    (valid : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      (D i).ProfileWidths ∧ SparseExterior.clock w (D i) (privateWires i) (external i) ≤ n^25) :
    TypedRowsAt SparseExterior.driver n pub m where
  table := table
  count := count
  tasks := tasks
  cells i := ⟨D i,privateWires i,(external i).values⟩
  payload i := Packet.input (D i) (privateWires i) (external i).bytes
  frame := frame
  width := width
  base := base
  len := len
  space := space
  allocated := allocated
  stored := stored
  taskRoom := taskRoom
  control := control
  directory := directory
  packed := SparseExterior.packedRows D privateWires external (by
    by_contra! z
    have wz : w=0 := by omega
    have top : 90 < 2^w := by omega
    rw [wz,pow_zero] at top
    omega) placed allocated (fun i hi => (taskRoom i hi).2) control valid

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorUnique

/-! # Uniqueness of the logical signed input on an occupied physical call row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellSparse CellMacro CellDispatch CompactMachine Evaluator
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0085 (record_unique)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0189 (value value_bits)

private theorem natBits_inj {x y : ℕ} (h : x.bits=y.bits) : x=y :=
  (value_bits x).1.symm.trans ((congrArg (fun ds : List Bool => value 0 ds.reverse) h).trans (value_bits y).1)

private theorem words_inj {xs ys : List ℕ}
    (same : Generator.records (xs.map Nat.bits) = Generator.records (ys.map Nat.bits)) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Generator.records]
  | cons x xs ih =>
    cases ys with
    | nil => simp [Generator.records] at same
    | cons y ys =>
      simp only [List.map_cons,Generator.records,List.cons.injEq,true_and] at same
      obtain ⟨front,tail⟩ := record_unique _ _ _ _ same
      exact congrArg₂ List.cons (natBits_inj front) (ih tail)

/-- Two encodings read by the private sparse expander can differ in their
physical source addresses. Equal transmitted bytes recover the same
dense logical wires and the same trailing report. -/
theorem expand_of_encode {width width' p p' : ℕ} {tail tail' : List Bool} (xs ys : List Span)
    (same : encode width tail p xs = encode width' tail' p' ys) :
    expand width tail p xs = expand width' tail' p' ys := by
  induction xs generalizing width width' p p' tail tail' ys with
  | nil =>
    cases ys with
    | cons y ys => simp [encode] at same
    | nil =>
      obtain ⟨size,last⟩ := record_unique _ _ _ _ (List.cons.inj same).2
      exact congrArg₂ List.append (congrArg (fun k => List.replicate k false) (natBits_inj size)) last
  | cons x xs ih =>
    cases ys with
    | nil => simp [encode] at same
    | cons y ys =>
      simp only [encode,List.append_assoc,List.cons.injEq,true_and] at same
      obtain ⟨size,more⟩ := record_unique _ _ _ _ same
      obtain ⟨values,endOfRun⟩ := record_unique _ _ _ _ more
      simp only [expand,natBits_inj size,values,ih ys endOfRun]

private theorem unique_frame (xs ys a b : List Bool)
    (h : FieldDecoder.frame xs++a=FieldDecoder.frame ys++b) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [FieldDecoder.frame]
  | cons x xs ih =>
    cases ys with
    | nil => simp [FieldDecoder.frame] at h
    | cons y ys =>
      simp only [FieldDecoder.frame,List.cons_append,List.cons.injEq,true_and] at h
      exact congrArg₂ List.cons h.1 (ih ys h.2)

private theorem unpack_eq {w : ℕ} (hw : 0<w) {xs ys : List Bool} (h : CompactFrame.pack w xs = CompactFrame.pack w ys) :
    xs=ys := by
  have bits := congrArg TeamPrivateCall.inputBits h
  rw [CompactFrame.inputBits_pack hw,CompactFrame.inputBits_pack hw] at bits
  exact unique_frame xs ys _ _ bits

/-- The self-delimiting packet recovers the true private-wire count, every
original directory operand, and every decoded external bit. -/
theorem logical_input_unique {D D' : Directory} {p p' : ℕ} {u v : Field}
    (same : Packet.input D p u.bytes = Packet.input D' p' v.bytes) :
    (⟨D,p,u.values⟩ : CellInput) = ⟨D',p',v.values⟩ := by
  obtain ⟨front,ext⟩ := record_unique _ _ _ _ same
  have words := words_inj front
  have decoded := congrArg Packet.parse words
  rw [Packet.parse_words,Packet.parse_words] at decoded
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj decoded)
  exact congrArg (fun data => CellInput.mk D p data) (expand_of_encode u.spans v.spans ext)

/-- Choosing a different completing joint tuple for the same local native
prefix leaves the input of each owned cell uniquely determined by the
burst actually fetched from its row. This includes rejected private assignments. -/
theorem owned_input_unique {w n : ℕ} {pub : Arg → Word w} {m : Memory w}
    (A B : Evaluator.GeneratedCells driver n pub m) (i : ℕ)
    (fit : i<(Frame.ofMemory pub m).count) (mine : readings m ((Frame.ofMemory pub m).address i)=(Frame.ofMemory pub m).team)
    {D D' : Directory} {p p' : ℕ} {u v : Field}
    (left : A.payload i = Packet.input D p u.bytes) (right : B.payload i = Packet.input D' p' v.bytes)
    (first : A.cell i = ⟨D,p,u.values⟩) (next : B.cell i = ⟨D',p',v.values⟩) : A.cell i=B.cell i := by
  have h := (A.packed.words i fit mine).symm.trans (B.packed.words i fit mine)
  rw [left,right] at h
  exact first.trans ((logical_input_unique (unpack_eq A.packed.width h)).trans next.symm)

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteReportPermutation

/-! # Guessing bit-major field claims with the native count-bit loop

The native report loop guesses a flat word of fresh bits. The ordinary
gadget-major row decoder and the finite-field bit-major row decoder index
that same word in different rectangular shapes. Their bijection is exact
for every field cardinality and every subtotal width, including width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteScalarRounds

open DiagonalTallyCellReports

/-- Rectangular index change that preserves the actual flat ordinal. -/
def reorder (m n : ℕ) : (Fin m × Fin n) ≃ (Fin n × Fin m) :=
  finProdFinEquiv.trans ((finCongr (Nat.mul_comm m n)).trans finProdFinEquiv.symm)

/-- Interpret a bit-major count table in the indices expected by the native report
guess loop. The map permutes coordinates, preserving every possible choice word. -/
def nativeCounts (m n : ℕ) : (Fin m → Fin n → Bool) ≃ (Fin m → Fin n → Bool) where
  toFun f := fun i j => let a := reorder m n (i,j); f a.2 a.1
  invFun f := fun i j => let a := (reorder m n).symm (j,i); f a.1 a.2
  left_inv f := by funext i j; simp
  right_inv f := by funext i j; simp

private theorem ordinal {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i,j)).val = i.val*n+j.val := by change _+_*_=_; ring

/-- Chronological row-major reading of the permuted counts gives exactly the
bit-major physical field payload accepted by the scalar tape table. -/
theorem nativeCounts_flatten (F : Type*) [Fintype F] {d : ℕ} (c : Index F → Fin d → Bool) :
    (List.ofFn fun v : Index F => List.ofFn ((nativeCounts (Fintype.card F) d c) v)).flatten = stream F c := by
  let q := Fintype.card F
  let read (k : Fin (q*d)) := let z : Fin d × Fin q := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm q d) k); c z.2 z.1
  have first : (List.ofFn fun v : Fin q => List.ofFn ((nativeCounts q d c) v)).flatten = List.ofFn read := by
    rw [List.ofFn_mul]
    congr 2
    funext v
    apply congrArg List.ofFn
    funext j
    change read (finProdFinEquiv (v,j)) = read ⟨v.val*d+j.val,_⟩
    exact congrArg read (Fin.ext (ordinal v j))
  rw [first,List.ofFn_mul',stream]
  congr 2
  funext j
  apply congrArg List.ofFn
  funext v
  have fits : q*j.val+v.val < q*d := by
    simpa only [ordinal,Nat.mul_comm j.val q,Nat.mul_comm d q] using (finProdFinEquiv (j,v)).isLt
  have same : Fin.cast (Nat.mul_comm q d) (⟨q*j.val+v.val,fits⟩ : Fin (q*d)) = finProdFinEquiv (j,v) := by
    apply Fin.ext
    change q*j.val+v.val = _
    rw [ordinal,Nat.mul_comm q j.val]
  simp only [read,same,Equiv.symm_apply_apply]

/-- In the finite-field branch, all the native count guesses give the one canonical
bit-major exterior suffix. Empty weighted-use fields contribute no extra bits. -/
theorem report_bits {F : Type*} [Fintype F] (l : ReportLayout) (r : ReportCell l) (g : l.gadgets=Fintype.card F)
    (c : Index F → Fin l.countWidth → Bool)
    (counts : ∀ v j, r.counts v j=nativeCounts (Fintype.card F) l.countWidth c (Fin.cast g v) j)
    (use : ∀ b ∈ r.bundles, b.useCount=0) : r.bits = stream F c := by
  have empty : (r.bundles.flatMap (fun b => List.ofFn b.uses)) = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [List.length_flatMap]
    apply List.sum_eq_zero_iff.mpr
    intro k hk
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hk
    rw [List.length_ofFn]; exact use _ hb
  rw [ReportCell.bits,empty,List.append_nil,←nativeCounts_flatten F c]
  apply congrArg List.flatten
  simpa only [List.ofFn_congr g,Fin.cast_cast,Fin.cast_refl,id] using congrArg List.ofFn (show
    (fun v : Fin l.gadgets => List.ofFn (r.counts v)) =
      (fun v : Fin l.gadgets => List.ofFn ((nativeCounts (Fintype.card F) l.countWidth c) (Fin.cast g v))) from
    funext fun v => congrArg List.ofFn (funext (counts v)))

end FiniteScalarRounds

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedMergedPacket

/-! # Field read of the fully merged site packet at its actual physical assignment

Sites are sorted by sparse public site ID. Their one-copy lists are concatenated
in that order; each site's first box is exactly the length of the preceding
lists. The packet contains the physical records and compressed incidence ties.
A finite-field power scan against its genuine reported bits therefore reads the
product of the true local field factors for this assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open CellSparse CellAddresses Crossing
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
    (portID : P ↪ Fin np) (state : N.Site → Site)

private abbrev Owned := {v : N.Site // cell v = c}

/-- Owned fine sites in ascending sparse row-ID order. -/
noncomputable def orderedSites : List (Owned N cell c) :=
  let id : Owned N cell c ↪ Fin ns := (Function.Embedding.subtype _).trans siteID
  let _ := LinearOrder.lift' id id.injective
  Finset.univ.sort

private theorem allSites (v : Owned N cell c) : v ∈ orderedSites N cell c siteID := by
  simp [orderedSites]

/-- The box table actually stored for this cell. -/
noncomputable def cellBoxes := (orderedSites N cell c siteID).flatMap (fun u => (state u.val).boxes)

/-- First box ordinal of a fine site in the merged cell. -/
noncomputable def boxBase (v : N.Site) : ℕ :=
  let sites := orderedSites N cell c siteID
  if h : cell v = c then ((sites.take (sites.idxOf ⟨v,h⟩)).flatMap (fun u => (state u.val).boxes)).length else 0

private theorem boxes_split (v : Owned N cell c) :
    ∃ pre post : List (List Factor), pre.length = boxBase N cell c siteID state v.val ∧
      cellBoxes N cell c siteID state = pre ++ (state v.val).boxes ++ post := by
  let vs := orderedSites N cell c siteID
  let j := vs.idxOf v
  have hj : j < vs.length := List.idxOf_lt_length_iff.mpr (allSites N cell c siteID v)
  let fs := fun u : Owned N cell c => (state u.val).boxes
  refine ⟨(vs.take j).flatMap fs,(vs.drop (j+1)).flatMap fs,?_,?_⟩
  · rw [boxBase,dite_eq_left v.property]
  · have eq := List.take_append_drop j vs
    rw [List.drop_eq_getElem_cons hj,show vs[j] = v from List.getElem_idxOf hj] at eq
    change vs.flatMap fs = (vs.take j).flatMap fs ++ fs v ++ (vs.drop (j+1)).flatMap fs
    simpa only [List.flatMap_append,List.flatMap_cons,List.append_assoc] using (congrArg (List.flatMap fs) eq.symm)

/-- Every locally stored box ordinal lies inside the physical cell table. -/
theorem boxBase_fits (v : Owned N cell c) :
    boxBase N cell c siteID state v.val + (state v.val).boxes.length ≤ (cellBoxes N cell c siteID state).length := by
  obtain ⟨pre,post,h,eq⟩ := boxes_split N cell c siteID state v
  rw [←h,eq,List.length_append,List.length_append]
  omega

/-- Reading an actual rebased ordinal retrieves its original private table bytes. -/
theorem boxBase_read (v : Owned N cell c) (j : ℕ) (hj : j < (state v.val).boxes.length) :
    (cellBoxes N cell c siteID state).getD (boxBase N cell c siteID state v.val+j) [] = (state v.val).boxes.getD j [] := by
  obtain ⟨pre,post,h,eq⟩ := boxes_split N cell c siteID state v
  rw [←h,eq,List.append_assoc,List.getD_append_right _ _ _ _ (Nat.le_add_right ..),Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ hj]

variable [Fintype P]

/-- The concrete per-cell directory containing all live site rows, one-copy boxes and report addresses. -/
noncomputable def packet (reports : List (List ℕ)) : Directory :=
  Directory.mergeSites (orderedSites N cell c siteID) (fun v => (state v.val).boxes)
    (siteRows N cell c siteID edgeID portID state (boxBase N cell c siteID state)) reports

variable (hs : ∀ v, (state v).incoming = incoming N v) (loc : ∀ v, (state v).Local)
    (schema : ∀ v, (state v).Schema) (relative : ∀ v, (state v).RelativeBoxes)
    {K : Type*} [Field K] [Fintype K]
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c (fun v => (state v).size)) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool)

private noncomputable abbrev full (tail : List Bool) := lookup (bank N cell c (fun v => (state v).size) g a x ++ tail)

include hs loc schema relative in
/-- The emitted packet, with arbitrary trailing report operands, reads the true product
of physical site contributions exactly when the aggregate count bits match. -/
theorem checked_packet (reports : List (List ℕ)) (values : Fin reports.length → K) (tail : List Bool) :
    let D := packet N cell c siteID edgeID portID state reports
    let b := full N cell c state g a x tail
    MergeField.checked D b values = if MergeField.Matches D b then
      ∏ v : Owned N cell c, siteFactor N cell c siteID edgeID portID state (fun _ => fieldWeight (FieldPowers.entry values))
        (cellBoxes N cell c siteID state) (boxBase N cell c siteID state) g x v a else 0 := by
  dsimp only
  let sites := orderedSites N cell c siteID
  let base := boxBase N cell c siteID state
  let merged := cellBoxes N cell c siteID state
  let val := FieldPowers.entry values
  let fac := fun v : Owned N cell c => siteFactor N cell c siteID edgeID portID state (fun _ => fieldWeight val) merged base g x v a
  have eq := MergeField.checked_merge sites (fun v => (state v.val).boxes)
    (siteRows N cell c siteID edgeID portID state base) reports (full N cell c state g a x tail) values
  refine eq.trans (if_congr Iff.rfl ?_ rfl)
  have parts : (sites.map (fun v => MergeField.guarded val
        ⟨merged,siteRows N cell c siteID edgeID portID state base v,[]⟩ (full N cell c state g a x tail))).prod =
      (sites.map fac).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro v _
    exact guarded_siteRows N cell c siteID edgeID portID state hs g a x val merged base loc
      (fun u r hr => (schema u r hr).1) (boxBase_fits N cell c siteID state) (boxBase_read N cell c siteID state)
      (fun u => (relative u.val).reachable _) v tail
  refine parts.trans ?_
  have nodup : sites.Nodup := by apply Finset.sort_nodup
  have whole : sites.toFinset = Finset.univ := by apply Finset.sort_toFinset
  exact (List.prod_toFinset fac nodup).symm.trans (congrArg (Finset.prod · fac) whole)

include hs loc schema relative in
/-- At the uniquely installed physical staging tape, the actual packet reads all earlier
private choices, preserving each rejection, sign and paid-entry value in the merged product. -/
theorem checked_install (reports : List (List ℕ)) (values : Fin reports.length → K) (tail : List Bool)
    (work : Work N cell c state) :
    let D := packet N cell c siteID edgeID portID state reports
    let a := install N cell c siteID edgeID portID state hs g x work
    let b := full N cell c state g a x tail
    MergeField.checked D b values = if MergeField.Matches D b then
      ∏ v : Owned N cell c, ((state v.val).observe (Inherited.bits (work v)
        (canonical N cell c edgeID portID v g x ∘ Fin.cast (hs v.val)))).elim 0 (fieldWeight (FieldPowers.entry values))
      else 0 := by
  dsimp only
  let a := install N cell c siteID edgeID portID state hs g x work
  let val := FieldPowers.entry values
  refine (checked_packet N cell c siteID edgeID portID state hs loc schema relative g a x reports values tail).trans
    (if_congr Iff.rfl (Finset.prod_congr rfl (fun v _ => ?_)) rfl)
  exact siteFactor_install N cell c siteID edgeID portID state hs g x (fun _ => fieldWeight val)
    (cellBoxes N cell c siteID state) (boxBase N cell c siteID state) loc (fun u r hr => (schema u r hr).1)
    (boxBase_fits N cell c siteID state) (boxBase_read N cell c siteID state)
    (fun u => (relative u.val).reachable _) work v

include hs loc schema relative in
/-- Every full slab tape outside the unique installed image contributes zero, for
arbitrary declared count words and even when its private factor reads succeed. -/
theorem checked_uninstalled (reports : List (List ℕ)) (values : Fin reports.length → K) (tail : List Bool)
    (bad : install N cell c siteID edgeID portID state hs g x (extract N cell c siteID state a) ≠ a) :
    MergeField.checked (packet N cell c siteID edgeID portID state reports) (full N cell c state g a x tail) values = 0 := by
  have missing := mt (install_iff N cell c siteID edgeID portID state hs g x (cellBoxes N cell c siteID state) a).mp bad
  obtain ⟨v,hv⟩ := not_forall.mp missing
  rw [checked_packet N cell c siteID edgeID portID state hs loc schema relative g a x reports values tail]
  split
  · apply Finset.prod_eq_zero (Finset.mem_univ v)
    unfold siteFactor
    rw [ite_eq_right hv]
  · rfl

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedNativeDemandBundleHeader

/-! # Header addresses at an original's attained native private placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Diagonal.ExternalSew CellAddresses CellAddressPhysical CellAddressCircuit BottomReports RoutingISA
open VPVNP.VerifierNetwork
open scoped Classical

variable {D C m n s d k w J : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (sid : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : P ↪ Fin n) (dir : Directory.Layout)
    (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
    {σ : Type} [Fintype σ] (F : Fields s m n C d k w σ) (x : σ → Bool)
    (net : Represents N cell aux sid edge port F x) (code : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)

include net code fit in
/-- The public geometry header uses the very receiving-bank and local work
offset of the original that occurs in the native demand directory. -/
theorem placed_bundle_header (head origin recv bank stride logicalWord : ℕ)
    (before placed after : ℕ → ℕ) (shape : Fin dir.entries → BundleSort.Shape)
    (width : ∀ p, bits (live p) = dir.block)
    (image : Image F (sid ∘ old) (port ∘ live ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout head origin m C dir.entries dir.description gap).Image before dir.entries placed)
    (room : (privateLayout head origin m C dir.entries dir.description gap).Fits logicalWord before)
    (keep : ∀ i : Fin dir.entries, let raw := (bases origin m C dir.entries).privatePairs
      after (raw+2*i.val)=placed (raw+2*i.val) ∧ after (raw+2*i.val+1)=placed (raw+2*i.val+1))
    (banks : ∀ c : Fin C, after (recv+2*c.val+1)=bank+c.val*stride) (j : Fin dir.entries) :
    let l := privateLayout head origin m C dir.entries dir.description gap
    let sh := shape j
    let slot := bank+(cell (old j)).val*stride+(destination N cell edge port dir old live gap (.inl j)).2
    let base := siteBase N cell (cell (old j)) sid aux ⟨old j,rfl⟩
    geometryHeader (Retains.id N) sid F (x:=x) l after recv old j sh.copies sh.fine sh.incoming sh.cap =
      sh.header slot base := by
  intro l sh slot base
  have placement := placed_destination N cell edge port dir old live gap aux sid F x head origin before placed
    net code fit width image run room (.inl j)
  let raw := (bases origin m C dir.entries).privatePairs
  have coords : (placed (raw+j.val*2),placed (raw+j.val*2+1))=
      ((cell (old j)).val,(destination N cell edge port dir old live gap (.inl j)).2) := placement
  rw [Nat.mul_comm j.val 2] at coords
  have hi : after (raw+2*j.val)=(cell (old j)).val := (keep j).1.trans (congrArg Prod.fst coords)
  have lo : after (raw+2*j.val+1)=(destination N cell edge port dir old live gap (.inl j)).2 :=
    (keep j).2.trans (congrArg Prod.snd coords)
  have address : (geometryHeader (Retains.id N) sid F (x:=x) l after recv old j sh.copies sh.fine sh.incoming sh.cap).siteSlot=slot := by
    change after (recv+2*after (raw+2*j.val)+1)+after (raw+2*j.val+1)=_
    rw [hi,lo,banks]
  have offset := geometry_base (Retains.id N) cell aux sid edge port F net fit l after recv old j
    sh.copies sh.fine sh.incoming sh.cap
  exact congrArg₂ sh.header address offset

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomDynamicGuess

/-! # Reindexing original boxes whose report bits depend on their fine wires

A report in an unlinked original site is forced by its selected fine bit.
Thus the complete work-bank bijection must allow the vector of prescribed
report bits to depend on the tuple of free fine guesses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Inherited BottomRepeat
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0248 (bits_left)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0345 (work_bit)

/-- Extract all independent fine guesses from their actual copies of a flat work bank. -/
def Slab.decodeWork (s : Slab) (b : ℕ) (work : Fin (b*s.stride) → Bool) (i : Fin b) : Fin s.guessed → Bool :=
  s.extractGuess (fun j => work (finProdFinEquiv (i,j)))

variable (s : Slab) (b : ℕ) (u : Fin b → Fin s.supplied → Bool) (x : Fin b → Fin s.incoming → Bool)
variable (uses : (Fin b → Fin s.guessed → Bool) → Fin b → Fin s.used → Bool)

/-- The physical checks with each report taken from the tuple of original wire
guesses decoded at the front of the corresponding private work slabs. -/
def Slab.DynamicChecks (work : Fin (b*s.stride) → Bool) : Prop :=
  WorkChecks s b u x (uses (s.decodeWork b work)) work

/-- Reading the guessed prefixes of a canonical completion recovers exactly its
original fine choices regardless of the prescribed reports. -/
theorem Slab.decode_checked (r : Fin b → Fin s.used → Bool) (g : Fin b → Fin s.guessed → Bool) :
    s.decodeWork b ((s.checkedGuessEquiv b u x r g).val) = g :=
  (s.checkedGuessEquiv b u x r).symm_apply_apply g

/-- Original fine choices biject with the physical work assignments satisfying
all the dependent copy reports, even when some selected bits are false. -/
noncomputable def Slab.dynamicGuessEquiv :
    (Fin b → Fin s.guessed → Bool) ≃ {work : Fin (b*s.stride) → Bool // s.DynamicChecks b u x uses work} where
  toFun g := ⟨(s.checkedGuessEquiv b u x (uses g) g).val,by
    rw [Slab.DynamicChecks,s.decode_checked]
    exact (s.checkedGuessEquiv b u x (uses g) g).property⟩
  invFun w := s.decodeWork b w.val
  left_inv g := s.decode_checked b u x (uses g) g
  right_inv w := by
    apply Subtype.ext
    let r := uses (s.decodeWork b w.val)
    let w' : {work // WorkChecks s b u x r work} := ⟨w.val,w.property⟩
    have eq := congrArg (fun w : {work // WorkChecks s b u x r work} => w.val)
      ((s.checkedGuessEquiv b u x r).apply_symm_apply w')
    exact eq

/-- On the exact fine-wire prefix, the private bank reads its decoded guess or
the corresponding supplied value. This needs only the supplied-lane part of
the copy checks and holds before determining any report bit. -/
theorem Slab.readFine {d : ℕ} (work : Fin (b*s.stride) → Bool) (input : Fin d → Bool) (i : Fin b)
    (supplied : Fin s.supplied → Bool)
    (hs : ∀ j : Fin s.supplied, bits work input (i.val*s.stride+(s.guessed+j.val)) = supplied j)
    (k : Fin (s.guessed+s.supplied)) :
    bits work input (i.val*s.stride+k.val) =
      (finSumFinEquiv.symm k).elim (s.decodeWork b work i) supplied := by
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective k
  rcases z with a | j
  · simp only [finSumFinEquiv_symm_apply_castAdd,Sum.elim_inl,finSumFinEquiv_apply_left,Fin.val_castAdd]
    have hk : a.val < s.stride := by
      have hf := s.fineFits
      have ha := a.isLt
      change a.val < s.capFine+s.incoming+s.capReport
      omega
    exact work_bit work input i ⟨a.val,hk⟩
  · simp only [finSumFinEquiv_symm_apply_natAdd,Sum.elim_inr,finSumFinEquiv_apply_right,Fin.val_natAdd]
    exact hs j

/-- The bounded work-bank criteria in the bijection coincide with the original
natural addresses of the private interpreter. -/
theorem Slab.workChecks_bits {d : ℕ} (work : Fin (b*s.stride) → Bool) (input : Fin d → Bool)
    (r : Fin b → Fin s.used → Bool) :
    WorkChecks s b u x r work ↔
      ∀ i : Fin b, s.Checks (fun j => bits work input (i.val*s.stride+j)) (u i) (x i) (r i) := by
  apply forall_congr'
  intro i
  rw [s.checks_iff,s.checks_iff]
  have he : (fun k : Fin s.stride => bits work input (i.val*s.stride+k.val)) =
      fun k : Fin s.stride => if hk : k.val < s.stride then work (finProdFinEquiv (i,⟨k.val,hk⟩)) else false := by
    funext k
    simp only [k.isLt,dite_true,Fin.eta]
    exact work_bit work input i k
  rw [he]

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteBottomGridModel

/-! # Concrete finite-field bottom cells model the grouped physical grid

The initial immutable scalar directory represents the contraction of the
actual fine tables, including every original hidden wire and every field
element. Copies use independent hidden wire choices. Channel padding and
the selected external group lanes are taken from the public wide network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing CellAddresses Inherited BottomGridBank
open scoped BigOperators Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable {F : Type*} [Field F] [Fintype F]

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "grid" => Network.uniformGrid (Network.cellNetwork N cell position) src dst H
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "pad" => publicPad N cell position pack width owner channelID groupID v
local notation "slab₀" => scalarSlab (src := src) (dst := dst) (H := H) N cell position width owner v
local notation "slice₀" => scalarSlice (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
local notation "fine₀" => scalarFine N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "fs" => scalarFactors N cell v siteID edgeID portID
local notation "W" => wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v

/-- The actual immutable bottom site with one scalar gadget factor per fine
site, followed by its fine ties and both physical padding checks. -/
noncomputable def finiteBorn (T : N.Tables F) (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine) :
    Site :=
  BottomRepeat.bornWith G channelID groupID v copies capFine (slab₀ capFine fit).stride (fs T ++ W capFine)

local notation "birth" => finiteBorn N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v

omit [Fintype P] in
private theorem slice_words (copies : ℕ) (z : Incident (BottomRepeat.wide G copies) v → Fin (copies*H) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide G copies) v, Fin (copies*width p.val) → Bool) (i : Fin copies) :
    slice₀ copies (inputWords (BottomRepeat.wide G copies) channelID groupID v z x) i =
      inputWords G channelID groupID v (fun e k => z e (finProdFinEquiv (i,k))) (fun p k => x p (finProdFinEquiv (i,k))) := by
  funext k
  obtain ⟨u,rfl⟩ := (sourceOrder G channelID groupID v).surjective k
  rcases u with ⟨e,k⟩ | ⟨p,k⟩ <;>
    simp only [scalarSlice,Equiv.symm_apply_apply,BottomRepeat.repeatInput,inputWords_wire,inputWords_port]

/-- The true repeated packed grid table, with the copies sharing each
physical incidence word and the original fine bits occupying their named group slots. -/
noncomputable abbrev repeatedTable (T : N.Tables F) (copies : ℕ) : (BottomRepeat.wide G copies).Tables F :=
  ((grid).repeatGrid copies).externalTables _ (Network.repeatLane width lane copies) owner
    (fun p => aligned p.2) ((grid).repeatTables copies (pack.tables (N.cellTables cell position T)))

local notation "table₀" => repeatedTable N cell position pack width owner lane aligned

/-- A field dictionary can contain other gadget values as long as its
allocated fine scalar codes denote the original elements. -/
theorem finiteBorn_models_of_dictionary (T : N.Tables F) (copies capFine : ℕ)
    (fit : GridBoxes.stride N cell v ≤ capFine) (values : ℕ → F)
    (lookup : ∀ a : F, values (Fintype.equivFin F a).val = a) :
    (birth T copies capFine fit).Models (BottomRepeat.wide G copies) channelID groupID v rfl
      (fieldWeight values) (table₀ T copies) := by
  intro z x
  let input := inputWords (BottomRepeat.wide G copies) channelID groupID v z x
  let t (i : Fin copies) := (grid).externalTables width lane owner aligned (pack.tables (N.cellTables cell position T))
    v (fun e k => z e (finProdFinEquiv (i,k))) (fun p k => x p (finProdFinEquiv (i,k)))
  let s := slab₀ capFine fit
  let u := fine₀ copies input
  let b (g : Fin copies → Fin (guessedSize N cell v) → Bool) := bits
    (scalarWork N cell position pack width owner lane aligned edgeID portID channelID groupID v copies capFine fit input g) input
  have hw : fieldWeight values = fun os => (os.map (fieldEntry values)).prod := funext (fieldWeight_eq_prod values)
  have hs := scalarBox_value N cell position pack width owner lane aligned edgeID portID channelID groupID v
    copies capFine fit (fs T) (fieldEntry values) (by simp [fieldEntry]) input
  have factor_eq (g : Fin copies → Fin (guessedSize N cell v) → Bool) (i : Fin copies) :
      BottomRepeat.boxProduct (fieldEntry values) (fs T) (b g) s.stride i.val =
        factor N cell v edgeID portID T (g i) (u i) :=
    scalarFactors_product N cell v siteID edgeID portID T (b g) (i.val*s.stride) i.val (g i) (u i)
      (scalarWork_fine N cell position pack width owner lane aligned edgeID portID channelID groupID v copies capFine fit input g i)
      values lookup
  have hc (i : Fin copies) : (if pad (slice₀ copies input i) then
      ∑ g, factor N cell v edgeID portID T g (u i) else 0) = t i := by
    change (if pad (slice₀ copies input i) then ∑ g, factor N cell v edgeID portID T g
      (fun k => slice₀ copies input i (fineIndex k)) else 0) = t i
    simp only [input,slice_words,t]
    exact oneCopy_entry N cell position pack width owner lane aligned edgeID portID channelID groupID v T _ _
  change (birth T copies capFine fit).value (fieldWeight values) input = _
  rw [hw]
  refine hs.trans (Eq.trans ?_ (repeated_entry N cell position pack width owner lane aligned v copies T z x))
  change (if ∀ i, pad (slice₀ copies input i) then
    ∑ g, ∏ c : Fin copies, BottomRepeat.boxProduct (fieldEntry values) (fs T) (b g) s.stride c.val else 0) = ∏ i, t i
  simp only [factor_eq]
  by_cases hp : ∀ i, pad (slice₀ copies input i)
  · rw [ite_eq_left hp,← Fintype.prod_sum (fun (i : Fin copies) g => factor N cell v edgeID portID T g (u i))]
    exact Finset.prod_congr rfl fun i _ => (ite_eq_left (hp i)).symm.trans (hc i)
  · rw [ite_eq_right hp]
    obtain ⟨i,hi⟩ := not_forall.mp hp
    exact (Finset.prod_eq_zero (Finset.mem_univ i) ((hc i).symm.trans (ite_eq_right hi))).symm

/-- Every concrete finite-field bottom site realizes its actual grid table
under the canonical finite scalar dictionary. -/
theorem finiteBorn_models (T : N.Tables F) (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine) :
    (birth T copies capFine fit).Models (BottomRepeat.wide G copies) channelID groupID v rfl
      (fieldWeight (scalarValue F)) (table₀ T copies) :=
  finiteBorn_models_of_dictionary N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
    v T copies capFine fit (scalarValue F) scalarValue_code

end Packing.FiniteBottom

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTaggedProgramModels

/-! # Original work predicates along the actual embeddings of retained sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Programs

open Crossing Diagonal.CellEntries

/-- A birth work vector in common numerical coordinates, zero after
its physical end. This permits the same original predicate to follow
an old site through changes of its incident-word type. -/
def extendWork {n : ℕ} (bits : Fin n → Bool) (j : ℕ) : Bool := if h : j<n then bits ⟨j,h⟩ else false

/-- A retained site checks the predicate of its own original source.
Sites freshly inserted outside the injection have no original private
choice to compare. -/
def carryPred {A B : Type*} (host : A ↪ B) (p : A → (ℕ → Bool) → Prop) (v : B) (bits : ℕ → Bool) : Prop :=
  ∀ u, host u = v → p u bits

theorem carryPred_old {A B : Type*} (host : A ↪ B) (p : A → (ℕ → Bool) → Prop) (v : A) (bits : ℕ → Bool) :
    carryPred host p (host v) bits ↔ p v bits :=
  ⟨fun h => h v rfl,fun h _ eq => host.injective eq ▸ h⟩

theorem carryPred_new {A B : Type*} (host : A ↪ B) (p : A → (ℕ → Bool) → Prop) {v : B}
    (fresh : ∀ u, host u ≠ v) (bits : ℕ → Bool) : carryPred host p v bits := fun u hu => (fresh u hu).elim

/-- Composing two real site injections carries exactly the same
independent birth choices as the two stages in sequence. -/
theorem carryPred_trans {A B C : Type*} (f : A ↪ B) (g : B ↪ C) (p : A → (ℕ → Bool) → Prop) :
    carryPred g (carryPred f p) = carryPred (f.trans g) p := by
  funext c b
  apply propext
  exact ⟨fun h u e => h (f u) e u rfl,fun h v eq u e => h u ((congrArg g e).trans eq)⟩

variable {D M np : ℕ} {P : Type} [Fintype P] {width : P → ℕ} {Param Gadget : Type*}

/-- The program installed at every site models the full tagged fiber at
all local inputs. The supplied predicates fix precisely the original
bottom-grid private bits. -/
def TagModels (N : Network D P width) (rows : N.Edge ↪ Fin M) (ports : P ↪ Fin np)
    (progs : Site.Programs N) (tags : N.Tables (Entry Param Gadget)) (number : Gadget ↪ ℕ)
    (pred : N.Site → (ℕ → Bool) → Prop) : Prop :=
  ∀ v, Site.Lineage.TagModel N rows ports v (progs v) (fun g => pred v (extendWork g)) tags number

end Packing.Inherited.Site.Programs

end BorderVNP
end Computability
end OAI

end
