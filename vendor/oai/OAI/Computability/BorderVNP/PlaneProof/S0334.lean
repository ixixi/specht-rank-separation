module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0323
public import OAI.Computability.BorderVNP.PlaneProof.S0265
public import OAI.Computability.BorderVNP.PlaneProof.S0252
public import OAI.Computability.BorderVNP.PlaneProof.S0320
public import OAI.Computability.BorderVNP.PlaneProof.S0297
public import OAI.Computability.BorderVNP.PlaneProof.S0140
public import OAI.Computability.BorderVNP.PlaneProof.S0282
public import OAI.Computability.BorderVNP.PlaneProof.S0293
public import OAI.Computability.BorderVNP.PlaneProof.S0181
public import OAI.Computability.BorderVNP.PlaneProof.S0319
public import OAI.Computability.BorderVNP.PlaneProof.S0318
public import OAI.Computability.BorderVNP.PlaneProof.S0324
public import OAI.Computability.BorderVNP.PlaneProof.S0130
public import OAI.Computability.BorderVNP.PlaneProof.S0105
public import OAI.Computability.BorderVNP.PlaneProof.S0058
public import OAI.Computability.BorderVNP.PlaneProof.S0321
public import OAI.Computability.BorderVNP.PlaneProof.S0237
public import OAI.Computability.BorderVNP.PlaneProof.S0159
public import OAI.Computability.BorderVNP.PlaneProof.S0315
public import OAI.Computability.BorderVNP.PlaneProof.S0294
public import OAI.Computability.BorderVNP.PlaneProof.S0305

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TransmissionRouteFactory

/-! # Pre-scheduler layout certificates from the two native descriptor writers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Transmission Packing.Directory Function
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0224 (index_covered)

variable {w : ℕ}

/-- The incoming data and shared descriptors provide fitted routes and final-writer
facts at every genuine scheduler image and returning history. -/
structure WrittenPlacement (tab : TableLayout) (row : ℕ → TableRow) (before : Memory w)
    (pub : Arg → Word w) (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → ℕ)
    (origin stride : ℕ) (pins : Pins.Layout) : Prop where
  /-- Positive native word width. -/
  word : 0 < w
  /-- The populated data prefix precedes the end of the combined scheduler table. -/
  count : (d.directory pp lp).length ≤ tab.count
  /-- At least one processor supplies a data field. -/
  positive : 0 < d.processors
  /-- Physical input dimensions read by the data writer. -/
  dimensions : d.processors = pins.processors ∧ d.literal = pins.literal
  /-- Both arrays of actual data sources precede the cell banks. -/
  sourceRoom : pins.processors*pins.stride ≤ origin ∧ pins.ibase+pins.count ≤ origin
  /-- The final scheduler interval precedes all destination banks. -/
  after : tab.ordinals+tab.count ≤ origin
  /-- Full word room for all reached stores and sender reads. -/
  route : ∀ mt, tab.Image row (readings before) (readings mt) → RouteRanges tab pub mt
  /-- Actual raw source, destination, and width columns before the first transfer. -/
  columns : ∀ mt : Memory w, tab.Image row (readings before) (readings mt) →
    DataColumns (tableRange tab mt) d pp lp owner origin stride ∧ SourceColumns (tableRange tab mt) d pp lp pins
  /-- Appended symbol-pair rows have the native shared tag. -/
  sharedTag : ∀ mt : Memory w, tab.Image row (readings before) (readings mt) → ∀ i,
    (d.directory pp lp).length ≤ i → i < tab.count → (tableRange tab mt i).kind = 0
  /-- Every reached store of the installed table avoids the complete lower region. -/
  protects : ∀ mt : Memory w, tab.Image row (readings before) (readings mt) → ∀ i < tab.count, ∀ self a,
    a < tab.readExtent pins → (tableRange tab mt i).protectsCell self a
  /-- Data columns and actual final destinations at every native return. -/
  placed : ∀ h : TeamHistory w, h.rows = tableRange tab h.initial → h.count = tab.count →
    tab.Image row (readings before) (readings h.initial) → PlacedImage h d pp lp owner origin stride pins (tab.readExtent pins)

/-- Build the complete pre-scheduler certificate from the memory written by the
data lowering and the shared appender, together with the canonical cell slab placement.
The raw rows can be read directly using `DataWriter.demandAt_published`. -/
theorem WrittenPlacement.of_disjoint_writers {tab : TableLayout} {row : ℕ → TableRow} {before m : Memory w}
    (pub : Arg → Word w) (al : tab.Allocated w) (emit : DataWriter.Layout) (g : Cube.SharedRows.Layout)
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) (readings before))
    (fit : g.Fits w (readings (DataWriter.publish emit pub m)))
    (frame : g.frame = (pub 0).val) (output : g.records = emit.output)
    (sched : tab.records = emit.output) (count : g.dataCount = emit.count)
    (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → ℕ) (origin stride : ℕ)
    (data : (d.directory pp lp).length = emit.count) (total : tab.count = g.dataCount+g.groups.choose 2)
    (sep : (pub 0).val+13 < emit.output ∨ emit.output+emit.count*7 ≤ (pub 0).val+13)
    (raw : ∀ i : Fin (d.directory pp lp).length,
      DataWriter.demandAt (readings m) (emit.input+i.val*7) = (d.directory pp lp)[i.val])
    (fitted : ∀ i : Fin (d.directory pp lp).length,
      ∀ x ∈ DataWriter.record emit (readings m) (d.directory pp lp)[i.val], x < 2^w)
    (owners : ∀ i : Fin (d.directory pp lp).length,
      let cell := (d.directory pp lp)[i.val].cell
      readings m (emit.owners+cell*2) = owner cell ∧ readings m (emit.owners+cell*2+1) = origin+cell*stride)
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (room : ∀ c, DataSlabs.size cell width c ≤ stride) (hw : 0 < w)
    (processors : d.processors = emit.pins.processors) (literal : d.literal = emit.pins.literal)
    (input : emit.pins.processors*emit.pins.stride ≤ origin) (substitute : emit.pins.ibase+emit.pins.count ≤ origin)
    (after : tab.ordinals+tab.count ≤ origin)
    (disjoint : origin+cells*stride ≤ g.banks ∨ g.banks+g.stride*g.groups^2 ≤ origin)
    (dataRoom : origin+cells*stride ≤ 2^w) (readRoom : tab.readExtent emit.pins ≤ g.banks) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w) :
    WrittenPlacement tab row before pub d pp lp owner origin stride emit.pins := by
  have cut : tab.readExtent emit.pins ≤ min origin g.banks := by
    exact le_min (by unfold TableLayout.readExtent; omega) readRoom
  have sharedAfter := (tab.readExtent_bounds emit.pins).1.trans readRoom
  have full : emit.count ≤ tab.count := by omega
  have columns {mt : Memory w} (image : tab.Image row (readings before) (readings mt)) :=
    DataColumns.of_writers image al d pp lp owner origin stride emit pub m g shared frame output sched count
      data full sep raw fitted owners
  have sources {mt : Memory w} (image : tab.Image row (readings before) (readings mt)) :=
    SourceColumns.of_writers image al d pp lp emit pub m g shared frame output sched count data full sep raw fitted
  have recBase := sched.trans output.symm
  have cnt := data.trans count.symm
  refine ⟨hw,data.trans_le full,bound.processors,⟨processors,literal⟩,⟨input,substitute⟩,after,?_,?_,?_,?_,?_⟩
  · intro mt image
    exact RouteRanges.of_banks pub image al placement bound origin stride room hw (columns image) (sources image)
      processors literal input substitute shared fit recBase cnt total after sharedAfter dataRoom capacity
  · exact fun _ image => ⟨columns image,sources image⟩
  · intro mt image i lo hi
    obtain ⟨t,ht,s,hs,rfl⟩ := index_covered g (cnt ▸ lo) (total ▸ hi)
    exact Fin.ext (g.shared_range_fields image al recBase total shared.rows hs ht).1
  · intro mt image i hi self a ha
    have pairs := Cube.SharedRows.Layout.LastWriteFields.of_scheduled image al fit recBase total shared.rows
    exact placed_protects_below_banks placement bound origin stride room hw (columns image) pairs cnt dataRoom capacity
      (total ▸ hi) self (ha.trans_le cut)
  · intro h rows returned image
    have pairs := Cube.SharedRows.Layout.LastWriteFields.of_scheduled image al fit recBase total shared.rows
    apply PlacedImage.of_disjoint_layout placement bound origin stride room hw (rows ▸ columns image) (rows ▸ sources image)
      (rows ▸ pairs) cnt (returned.trans total) disjoint dataRoom cut capacity

/-- The layout with data cells first and pair banks last remains a special case. -/
theorem WrittenPlacement.of_writers {tab : TableLayout} {row : ℕ → TableRow} {before m : Memory w}
    (pub : Arg → Word w) (al : tab.Allocated w) (emit : DataWriter.Layout) (g : Cube.SharedRows.Layout)
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) (readings before))
    (fit : g.Fits w (readings (DataWriter.publish emit pub m)))
    (frame : g.frame = (pub 0).val) (output : g.records = emit.output)
    (sched : tab.records = emit.output) (count : g.dataCount = emit.count)
    (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → ℕ) (origin stride : ℕ)
    (data : (d.directory pp lp).length = emit.count) (total : tab.count = g.dataCount+g.groups.choose 2)
    (sep : (pub 0).val+13 < emit.output ∨ emit.output+emit.count*7 ≤ (pub 0).val+13)
    (raw : ∀ i : Fin (d.directory pp lp).length,
      DataWriter.demandAt (readings m) (emit.input+i.val*7) = (d.directory pp lp)[i.val])
    (fitted : ∀ i : Fin (d.directory pp lp).length,
      ∀ x ∈ DataWriter.record emit (readings m) (d.directory pp lp)[i.val], x < 2^w)
    (owners : ∀ i : Fin (d.directory pp lp).length,
      let cell := (d.directory pp lp)[i.val].cell
      readings m (emit.owners+cell*2) = owner cell ∧ readings m (emit.owners+cell*2+1) = origin+cell*stride)
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (room : ∀ c, DataSlabs.size cell width c ≤ stride) (hw : 0 < w)
    (processors : d.processors = emit.pins.processors) (literal : d.literal = emit.pins.literal)
    (input : emit.pins.processors*emit.pins.stride ≤ origin) (substitute : emit.pins.ibase+emit.pins.count ≤ origin)
    (after : tab.ordinals+tab.count ≤ origin)
    (disjoint : origin+cells*stride ≤ g.banks) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w) :
    WrittenPlacement tab row before pub d pp lp owner origin stride emit.pins :=
  of_disjoint_writers pub al emit g shared fit frame output sched count d pp lp owner origin stride data total sep
    raw fitted owners placement bound room hw processors literal input substitute after (Or.inl disjoint)
    (by omega) (by unfold TableLayout.readExtent; omega) capacity

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPaddingOperands

/-! # The padding verifier's operands in the actual primary and secondary headers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA RoutingISA.CubeHeaderInstall VPVNP.BurstRAM DiagonalResidueRAM Tally

/-- Native allocations whose pointers are read from the literal primary extension. -/
structure Pointers where
  /-- The base-d powers array. -/
  powers : ℕ
  /-- One owner number per grouping symbol. -/
  owners : ℕ
  /-- One occupied width per directed pair. -/
  widths : ℕ
  /-- Three native address fields per directed pair. -/
  triples : ℕ
  /-- First word of the complete singleton reservation. -/
  singles : ℕ

/-- Padding and host-scatter extension fields shared by the actual 81-word decoder. -/
def Pointers.operand (P : Pointers) (n d b h K s : ℕ) : ℕ → Option ℕ
  | 56 => some (d^(n+1)) | 57 => some P.widths | 62 => some P.powers | 77 => some P.owners
  | 88 => some P.singles | 91 => some P.triples | 93 => some (bankWidth n b h K s)
  | 94 => some (selectorWidth n K h) | _ => none

/-- Decode any of these eight real scalar words through both overlays in the supplied
literal stream. This lemma also applies when another frame builder spells the same words. -/
theorem Pointers.resident_at {w : ℕ} (P : Pointers) (pub : Arg → Word w) (m : Memory w)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h K s : ℕ)
    {field v : ℕ}
    (installed : ∀ j : Fin 81, 31+j.val=field → m ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j)
    (literal : ∀ j : Fin 81, ∀ v, P.operand n d b h K s (31+j.val) = some v → (old j).val = v)
    (chosen : P.operand n d b h K s field = some v) :
    readings m ((pub 0).val+field) = v := by
  have active : field ∈ [56,57,62,77,88,91,93,94] := by unfold operand at chosen; split at chosen <;> simp_all
  have bounds : 31 ≤ field ∧ field ≤ 111 := by simp at active; omega
  let j : Fin 81 := ⟨field-31,by omega⟩
  have e : j.val+31 = field := by dsimp [j]; omega
  have raw := installed j (by omega)
  unfold jointFields at raw
  rw [GeometryAdvice.Allocation.fields_other _ _ _ _ _ _ _ _ j (by simp [e] at active ⊢; omega),
    pinFields_other _ _ _ _ _ _ _ _ j (by simp [e] at active ⊢; omega)] at raw
  have addr : (pub 0).val+31+j.val = (pub 0).val+field := by omega
  rw [addr] at raw
  exact (congrArg Fin.val raw).trans (literal j v (by simpa only [Nat.add_comm 31,e] using chosen))

/-- Read from a complete freshly installed extension. -/
theorem Pointers.resident {w : ℕ} (P : Pointers) (pub : Arg → Word w) (m : Memory w)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h K s : ℕ)
    (installed : ∀ j : Fin 81, m ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j)
    (literal : ∀ j : Fin 81, ∀ v, P.operand n d b h K s (31+j.val) = some v → (old j).val = v)
    {field v : ℕ} (chosen : P.operand n d b h K s field = some v) :
    readings m ((pub 0).val+field) = v :=
  Pointers.resident_at P pub m old fresh profile gates outputs width off ell d n blocks b h K s (fun j _ => installed j) literal chosen

/-- The dynamic declaration decoder preserves its static block-count and packet pointer,
including when either packet rectangle is empty. -/
theorem secondary_banks (stat : CubeHeaderInstall.Inputs) (n bits broadcast : ℕ) (old : ℕ → ℕ) :
    let final := (stat.decoder broadcast).finalImage (stat.image n bits old)
    final (stat.header+7) = stat.blocks ∧ final (stat.header+8) = stat.packetBase := by
  intro final
  have preserve (j : ℕ) (lo : 7 ≤ j) (hi : j ≤ 8) :
      final (stat.header+j) = stat.value n bits j := by
    change (stat.decoder broadcast).finalImage _ _ = _
    rw [HeaderDecode.Layout.finalOutside _ _ (by change _ ≠ stat.header+5; omega)
      (Or.inl (by change _ < stat.header+13+stat.entries; omega))
      (Or.inl (by change _ < stat.header+13+2*stat.entries; omega))]
    simp [Inputs.image,show stat.header+j < stat.header+13 by omega]
  exact ⟨preserve 7 le_rfl (by decide),preserve 8 (by decide) le_rfl⟩

/-- Read the selected coordinate divisor from the actual image of the native powers install. -/
theorem installed_power {n d base : ℕ} (old : ℕ → ℕ) (i : Fin (n+1)) :
    CubePowers.image d base (n+1) old (base+i.val) = d^i.val := by simp [CubePowers.image,i.isLt]

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCellWeight

/-! # Actual signed-cell and field-scalar weights in the emitted team program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamRAM FieldProcessor FiniteScalarLibrary

variable {w p r k a m g : ℕ} {Q Γ : Type} {F : Type*} [Field F] [Fintype F]

/-- A real private mark was admitted at that exact identifier with the stated old
words, complete private choices and the sign recorded by the RAM. -/
theorem trace_valid {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w} {mac : TeamOpcode.Macros w a}
    {s mem es z mz} (h : NativePrefix (P.fetch pub mac) s mem es z mz) :
    ∀ j e, (some j,e) ∈ trace P pub mac s es → mac j e.old e.choices = some e.sign := by
  induction h with
  | nil => simp [trace]
  | @cons s mem act bs next sg rest z mz action step _ ih =>
    rw [trace,step]
    intro j e he
    rcases List.mem_cons.mp he with he | he
    · obtain ⟨id,rfl⟩ := Prod.mk.inj he
      rw [← TeamOpcode.prepare_action] at step
      cases tag : (TeamOpcode.prepare P pub s).1 with
      | native | sign => rw [tag] at id; contradiction
      | call i addr len pc =>
        rw [tag] at id step
        have e : j=i := Option.some.inj id
        subst j
        simp only [TeamOpcode.Exit.action,Instr.advance] at step
        split at step <;> try contradiction
        obtain ⟨z,hz,heq⟩ := Option.map_eq_some_iff.mp step
        exact hz.trans (congrArg some (congrArg Prod.snd heq))
    · exact ih j e he

/-- On a stage that never fetches the new scalar opcode, the actual combined
processor returns the original signed history interpreted in the finite field. -/
theorem old_weight (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth)
    (fuel : ℕ) {c s mem es z mz} (run : Runs pub (TeamSiteEvents.macros (combine F lib) fuel) c s mem es z mz)
    (old : uses 1 c = false) :
    weight pub (combine F lib) (returns F lib (fun _ => signedReturn)) fuel c s es = (TeamContraction.pathWeight es : F) := by
  obtain ⟨xs,hx⟩ := spelling run
  have own := hx.linked c (label c) 0 c.slots (selfContains c)
  rw [show label c 0 = 0 by ext; simp [label]] at own
  have prefixRun := DiagonalResidueRAM.at_last run
  have good := trace_valid prefixRun
  have events := trace_events prefixRun
  rw [own] at good events
  rw [weight,trace_value _ _ _ prefixRun,own,← events,TeamContraction.pathWeight,Int.cast_list_prod,List.map_map,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  rintro ⟨id,e⟩ he
  cases id with
  | none => rfl
  | some j =>
    have hj : j≠1 := by rintro rfl; have := hx.ids 1 e he; rw [old] at this; contradiction
    exact combined_signed lib fuel j hj e (good j e he)

/-- All scalar-stage bursts really fetch slot one and multiply precisely the
reported field return list. The comparison of marked lists includes length-zero
private reads and the deterministic packing and address instructions. -/
theorem scalar_weight (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth)
    (old : Returns Q (Option Bool) F m 8) (fuel : ℕ) {s mem es z mz}
    (run : Runs pub (TeamSiteEvents.macros (combine F lib) fuel) FiniteScalarBatch.code s mem es z mz)
    (reported : List F)
    (reads : (FiniteScalarBatch.bursts es).map (returned (combine F lib 1) (returns F lib old 1) fuel) = reported.map some)
    (clean : ∀ e ∈ es, e.sign=.plus) :
    weight pub (combine F lib) (returns F lib old) fuel FiniteScalarBatch.code s es = reported.prod := by
  have id : ∀ i, uses i FiniteScalarBatch.code=true → i=1 := by decide
  rw [positive_weight 1 pub _ _ fuel run id clean]
  have flags : (burst (w := w)) = FiniteScalarBatch.isBurst := by
    funext e; rcases e with ⟨act,old,bits,sg⟩; cases act <;> rfl
  rw [flags]
  have factors := congrArg (List.map (fun x : Option F => x.getD 0)) reads
  apply congrArg List.prod
  simp only [FiniteScalarBatch.bursts,List.map_map,Function.comp_def,Option.getD_some] at factors
  exact factors.trans (List.map_id reported)

/-- The concrete validator and scalar stage coexist in the actual literal library.
Every compiled native path has exactly the original signed validator weight
multiplied by the genuine field returns of its own scalar suffix. -/
theorem cells_weight (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth)
    (fuel : ℕ) {s mem es t mt fs z mz}
    (validator : Runs pub (TeamSiteEvents.macros (combine F lib) fuel) TypedBatch.runCells s mem es t mt)
    (scalar : Runs pub (TeamSiteEvents.macros (combine F lib) fuel) FiniteScalarBatch.code t mt fs z mz)
    (reported : List F)
    (reads : (FiniteScalarBatch.bursts fs).map (returned (combine F lib 1) (returns F lib (fun _ => signedReturn) 1) fuel) = reported.map some)
    (clean : ∀ e ∈ fs, e.sign=.plus) :
    weight pub (combine F lib) (returns F lib (fun _ => signedReturn)) fuel (.seq TypedBatch.runCells FiniteScalarBatch.code) s (es++fs) =
      (TeamContraction.pathWeight es : F) * reported.prod := by
  rw [weight_seq pub _ _ fuel validator scalar,old_weight pub lib fuel validator (by decide),
    scalar_weight pub lib _ fuel scalar reported reads clean]

/-- Installing the concrete sparse validator in its literal slot zero still
agrees with the combined field library at every runtime identifier. -/
theorem install_combined (F : Type*) [Field F] [Fintype F] (gen : CellMacro.Generator.Fragment CellMacro.Generator.IO) (n : ℕ) :
    let lib := combine F (CompactMachine.siteLibrary gen)
    let mac := TeamSiteEvents.macros (w := w) lib (CompactMachine.nativeClock n)
    CompactMachine.install gen n mac = mac := by
  intro lib mac
  funext j
  by_cases hj : j=0
  · subst j
    rw [CompactMachine.install,Function.update_self]
    funext vs bs
    change _ = (combine F (CompactMachine.siteLibrary gen) 0).eval (CompactMachine.nativeClock n) vs bs
    rw [original_eval _ _ _ (by decide)]
    exact (CompactMachine.siteMacro_eval gen n vs bs).symm
  · rw [CompactMachine.install,Function.update_of_ne hj]

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAHeaderGeometryRun

/-! # Building the physical cube declaration after geometry reconstruction

The preceding geometry return preserves the copied physical prefix and the
reference-packet extension. Static installation writes the secondary cube
header. Dynamic decoding reads the actual transmitted coordinate and compact
row words, writing the dense table and its column sums.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.DeclarationBits PackedHistoryCircuit
open TeamContraction.JointHeader TeamContraction.ProcessorSlots

/-- The two consecutive native stages that materialize the public declaration
before any group loads or team assignments are computed. -/
def prepare (n selectorWidth : ℕ) : RoutingISA.Code := .seq (install n selectorWidth) HeaderDecode.program

/-- Starting from a true geometry return, the actual saved common-header bits
and pinned length metadata supply both phases of the declaration preparation. -/
theorem prepare_after_geometry {w D o : ℕ} {L : Pins.Layout} {P : Pins.ProcessorFields L}
    {f : BroadcastFrame} {A : AdviceLayout} {rp : ReferencePacket w D}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {original result : Memory w}
    {r after : Bank w} {fresh dest clock : ℕ} {out : Fin o → ℕ} {trace : List (TeamRAM.Event w)}
    (geometry : GeometryReturn pub mac r original fresh dest clock out trace after result)
    (old : Fin 81 → Word w) (gates outputs width off ell d n blocks B h s selectorWidth : ℕ)
    (G : List Bool) (fields : List (List Bool)) (pad : ℕ)
    (decl : Broadcast n d (declarationCap n d blocks B h s)) :
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) fields) pad
    let stat := geometryInputs fresh G.length gates outputs width w d n blocks B h s
    let dyn := stat.decoder f.dst
    ProfileOperands P f A rp pub raw original →
      rp.extension = jointFields old fresh G.length gates outputs width off ell d n blocks B h s →
      (pub 0).val+112 ≤ fresh → f.dst+raw.length ≤ fresh → G.length < 2^w → h*B < 2^w →
      stat.Fits w n selectorWidth (pub 0).val → HeaderDecode.Fits dyn w → d*d*stat.cap < 2^w →
      TestRun pub mac (prepare n selectorWidth) after result
        (stat.cost n selectorWidth+(HeaderDecode.cost dyn + HeaderTotals.cost (n+1) (d*d)))
        (readCode (n+1) decl.1 < n+1 ∧ ∀ pair j, readCode (stat.cap+1) (decl.2 pair j) < stat.cap+1)
        (fun z => z.mem = dyn.finalImage (stat.image n selectorWidth (readings result)) ∧
          z.mem (stat.header+5) = readCode (n+1) decl.1 ∧
          CubeLengths.StoredRows z.mem dyn.dense (fun pair j => readCode _ (decl.2 pair j)) ∧
          ∀ j : Fin (n+1), z.mem (dyn.totals+j.val) = ∑ pair, readCode _ (decl.2 pair j)) := by
  intro raw stat dyn data pins prim before prof bit fit room sumRoom
  have hin := install_after_geometry data geometry old G.length gates outputs width off ell d n blocks B h s
    pins prim prof bit selectorWidth fit
  have low : fresh ≤ stat.header := by
    dsimp [stat,geometryInputs,GeometryAdvice.Allocation.stop,GeometryAdvice.Allocation.packed,
      GeometryAdvice.Allocation.dense,GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp]
    omega
  have hHead : stat.header+12 < 2^w := by
    have hf := fit.bank
    change stat.header+13+2*stat.entries+stat.a < 2^w at hf
    omega
  have roomTotals : dyn.totals+dyn.a ≤ 2^w := fit.bank.le
  have disjoint : dyn.dense+dyn.entries ≤ dyn.totals := by
    change stat.header+13+stat.entries+stat.entries ≤ stat.header+13+2*stat.entries
    omega
  have dhead : dyn.header+5 < dyn.totals := by
    change stat.header+5 < stat.header+13+2*stat.entries
    omega
  apply ((hin.asTest (install_deterministic ..)).seq (fun u mu hi => ?_)).mono le_rfl
    (by simp only [true_and]; exact Iff.rfl) (fun _ hh => hh)
  have hmem : readings mu = stat.image n selectorWidth (readings result) := hi.1
  have hf : FlatAt mu f.dst raw := by
    intro j
    apply Fin.ext
    change readings mu (f.dst+j.val) = _
    rw [hmem]
    have below : f.dst+j.val < fresh := by have := j.isLt; omega
    have same : stat.image n selectorWidth (readings result) (f.dst+j.val) = readings result (f.dst+j.val) := by
      simp [Inputs.image,show ¬(stat.header ≤ f.dst+j.val ∧ f.dst+j.val < stat.header+13) by omega]
    rw [same]
    exact congrArg Fin.val ((geometry.preserved _ below).trans (data.header j))
  have hw : 0 < w := by by_contra! hz; have hsmall := room.small; simp [Nat.eq_zero_of_le_zero hz] at hsmall
  have hd := program_from_copy decl G fields pad stat.header f.dst dyn.dense dyn.totals pub mac u mu hf hw room
    hi.2 (by omega) hHead roomTotals (.inl disjoint) (.inl dhead) sumRoom
  apply hd.mono le_rfl Iff.rfl
  intro z hz
  exact ⟨hz.1.trans (congrArg dyn.finalImage hmem), hz.2⟩

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentRowsBucketInput

/-! # The native fragment producer supplies the counting sort's tagged input

The bucket pass reads the cell tag and three payload scalars directly from
the published quadruple array. Each accepted tag names a genuine cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Diagonal.ExternalSew.Fragments

private theorem cable_cell_lt {l : Layout} {w : ℕ} {m : ℕ → ℕ} (fit : l.Fits w m)
    {i : ℕ} (hi : i<l.host.count) (side : Bool) {q : Quad} (eq : cable l.host m side i=some q) :
    q.cell<l.cells := by
  unfold cable at eq
  split at eq
  · contradiction
  · rename_i h
    obtain ⟨cross,wide⟩ := not_or.mp h
    cases eq
    exact fit.cableCell i hi side wide cross

/-- Every accepted source row carries an in-range destination cell. -/
theorem Layout.stream_cell {l : Layout} {w : ℕ} {m : ℕ → ℕ} (fit : l.Fits w m)
    {q : Quad} (mem : q ∈ l.stream m) : q.cell<l.cells := by
  simp only [Layout.stream,Diagonal.ExternalSew.Fragments.stream,List.mem_append,List.mem_filterMap] at mem
  rcases mem with (⟨i,hi,eq⟩|⟨i,hi,eq⟩)|⟨r,hr,eq⟩
  · exact cable_cell_lt fit (List.mem_range.mp hi) false eq
  · exact cable_cell_lt fit (List.mem_range.mp hi) true eq
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    unfold live at eq
    split at eq
    · cases eq
      exact fit.dataCell i (List.mem_range.mp hi)
    · contradiction

/-- Address a whole quadruple by its row ordinal in the flat scalar array. -/
theorem quad_at (m : ℕ → ℕ) (base : ℕ) (qs : List Quad)
    (rows : CellPacket.WordsAt m base (qs.flatMap Quad.words)) (i : Fin qs.length) :
    CellPacket.WordsAt m (base+4*i.val) qs[i.val].words := by
  induction qs generalizing base with
  | nil => exact i.elim0
  | cons q qs ih =>
    change CellPacket.WordsAt m base (q.words++qs.flatMap Quad.words) at rows
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa using rows.left
    · have tail := ih (base+q.words.length) rows.right k
      simpa [Quad.words,Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using tail

/-- Exact payload consumed by the native bucketer in its three field positions. -/
def fieldValue (q : Quad) (j : Fin 3) : ℕ := q.words[1+j.val]'(by simp [Quad.words]; omega)

/-- The source row of the stream at an ordinal of the published bucket array. -/
def Layout.bucketRow (l : Layout) (m : ℕ → ℕ) (b : FragmentBucket.Layout)
    (count : b.rows=(l.stream m).length) (i : Fin b.rows) : Quad := (l.stream m)[(i.cast count).val]

/-- In-range tagged cell of the actual stream row used in the bucket scan. -/
def Layout.bucketTag {l : Layout} {m : ℕ → ℕ} {w : ℕ} (fit : l.Fits w m)
    (b : FragmentBucket.Layout) (count : b.rows=(l.stream m).length) (cells : b.cells=l.cells)
    (i : Fin b.rows) : Fin b.cells :=
  ⟨(l.bucketRow m b count i).cell,cells ▸ Layout.stream_cell fit (List.getElem_mem _)⟩

/-- After the fragment producer, the actual quadruple bank satisfies the typed bucket
program's complete input contract, including when no row survived the scans. -/
theorem Layout.bucket_input {l : Layout} {m : ℕ → ℕ} {w : ℕ} (fit : l.Fits w m)
    (b : FragmentBucket.Layout) (base : b.quads=l.quads) (count : b.rows=(l.stream m).length)
    (cells : b.cells=l.cells) :
    b.Input (l.bucketTag fit b count cells) (fun i => fieldValue (l.bucketRow m b count i)) (l.image m) := by
  have row (i : Fin b.rows) : CellPacket.WordsAt (l.image m) (b.quads+4*i.val) (l.bucketRow m b count i).words :=
    base ▸ quad_at _ _ _ (l.image_quads m fit) (i.cast count)
  constructor
  · intro i
    simpa [Layout.bucketTag,Quad.words] using row i ⟨0,by simp [Quad.words]⟩
  · intro i j
    simpa only [fieldValue,Nat.add_assoc] using row i ⟨1+j.val,by simp [Quad.words]; omega⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRoutingWideFields

/-! # Publishing narrow history widths alongside wider geometry controls

The original route and private-program widths remain on the history's own
word wires. The geometry emitter can use a larger word for cell addresses,
task controls and packet offsets by connecting high-order bits to its
already available false input. Cell and site IDs keep their original keys.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressCircuit

open Crossing CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork Diagonal.ExternalSew.FieldExport
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0058 (extend extend_value extend_map)

variable {σ : Type*} {s m n C d k w b : ℕ} (F : Fields s m n C d k w σ)

/-- Zero-extend an unsigned MSB-first word by connecting existing pins. -/
def widthPins (h : w≤b) (zero : σ) (a : Fin w → σ) (j : Fin b) : σ :=
  extend zero a (b-w) (Fin.cast (by omega) j)

/-- The integer on the extended pins equals the original integer. -/
theorem widthPins_value (h : w≤b) (zero : σ) (a : Fin w → σ) (x : σ → Bool) (hz : x zero=false) :
    value (x ∘ widthPins h zero a) = value (x ∘ a) := by
  have atWidth (v : ℕ) (eq : b=w+v) :
      value (x ∘ fun j : Fin b => extend zero a v (Fin.cast eq j)) = value (x ∘ a) := by
    subst b
    change value (x ∘ extend zero a v) = _
    rw [extend_map,hz,extend_value]
  exact atWidth (b-w) (by omega)

/-- Width extension does not add gates to the public source. Site and cell
keys, pointers, and all attachment maps are forwarded directly. -/
def Fields.widenWidths (h : w≤b) (zero : σ) : Fields s m n C d k b σ :=
  { F with edgeWidth := fun e => widthPins h zero (F.edgeWidth e)
           auxWidth := fun v => widthPins h zero (F.auxWidth v)
           portWidth := fun p => widthPins h zero (F.portWidth p) }

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (aux : N.Site → ℕ) (site : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : P ↪ Fin n)
    [Fintype σ]

omit [Fintype σ] in
/-- The same true network, staging sizes and sparse holes are represented
at the chosen external geometry width, including every unused pointer row. -/
theorem widened_represents (h : w≤b) (zero : σ) (x : σ → Bool) (hz : x zero=false)
    (rep : Represents N cell aux site edge port F x) :
    Represents N cell aux site edge port (F.widenWidths h zero) x := by
  refine ⟨rep.owner,rep.src,rep.dst,rep.attach,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [Fields.widenWidths,widthPins_value h zero _ x hz]
  exacts [rep.edge,rep.stage,rep.port,rep.edgeHole,rep.stageHole,rep.portHole]

/-- The shared sewn source supplies the required false input automatically. -/
theorem sewn_widened_represents {γ : Type*} [Fintype γ] (B : Fields s m n C d k w (σ ⊕ Bool))
    (source : Frame γ σ) (y : γ → Bool) (h : w≤b)
    (rep : Represents N cell aux site edge port B ((withSewnFields source).eval y)) :
    Represents N cell aux site edge port (B.widenWidths h (.inr false)) ((withSewnFields source).eval y) := by
  apply widened_represents B N cell aux site edge port h (.inr false) _ _ rep
  simp only [withSewnFields,Frame.subst_eval,constants_eval,Sum.elim_inr,id_eq]

end Packing.CellAddressCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryReservedExecute

/-! # Executing a concretely supplied table at its reserved geometry addresses

The profile directory stores the supplied AND/NOT program. The public decoder
reads its actual guard and all its output references. This formulation accepts
a table padded to a fixed gate ceiling without recomputing any addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader GeometryAdvice GeometryFrameEncoding
open VerifierNetwork DiagonalResidueRAM

variable {reserve o b w : ℕ}

/-- The values of all the gate references actually gathered after executing a
native multi-output table on its public profile. -/
def nativeTableWords (t : Table (Fin reserve ⊕ Fin 0) o b) (word : Fin reserve → Bool) (i : Fin o) : ℕ :=
  let x := Sum.elim word Fin.elim0
  ParseBatchSort.value fun j => (t.bit i j).read id x (t.program.run x)

set_option maxRecDepth 4000 in
/-- Read the true jointly installed table, return exactly its rows, and preserve
all lower input banks. Rejected profiles have no returning path. -/
theorem checked_profile_table_runs {d teams tallyDim : ℕ} {L : Pins.Layout}
    (t : Table (Fin reserve ⊕ Fin 0) o b) (P : Pins.ProcessorFields L)
    (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w)
    (alloc : ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old) :
    let ok := GeometryOutput.validBit t (Sum.elim word Fin.elim0)=true
    ((∃ es guesses, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,bank⟩ m guesses = some es) ↔ ok) ∧
      (ok → ∃ es after result, GeometryReturn pub mac bank m fresh (Allocation.dest fresh reserve t.size o b)
        (GeometryAdviceRate.ticks t.size reserve o b w) (nativeTableWords t word) es after result) := by
  let st := Allocation.stripe fresh reserve t.size o b off ell
  let l := Allocation.output fresh reserve t.size o b w
  let packed := Allocation.packed fresh reserve t.size o b w
  let src := profileSources (reserve := reserve) f
  obtain ⟨space,place,input⟩ := profile_geometry_input P f A rp pub m word declarations tally extra claims post
    D head free team boot bootBits strings t fresh off ell old alloc.broadcast alloc.image alloc.extension
    alloc.headerAfter alloc.profileEnd alloc.width alloc.positive alloc.literal alloc.capacity alloc.stop
  have valid := reconstruct_runs pub mac bank m f st L P l fresh packed src t word alloc.broadcast space place input
  have bad := @reconstruct_invalid _ _ _ _ pub mac bank m f st L P l fresh packed src t word alloc.broadcast space place input
  intro ok
  constructor
  · constructor
    · rintro ⟨es,bs,h⟩
      by_contra invalid
      have no : GeometryOutput.validBit t (Sum.elim word Fin.elim0)=false := Bool.eq_false_iff.mpr invalid
      obtain ⟨⟨z,mz,r⟩,_⟩ := (Code.execute_iff_runs (by decide : reconstruct.withoutAccept=true)).mp h
      exact bad no r
    · intro good
      obtain ⟨es,z,mz,run,_,_,_⟩ := valid good
      exact ⟨es,_,run.execute⟩
  · intro good
    obtain ⟨es,z,mz,run,time,choices,image⟩ := valid good
    have plain := plain_return reconstruct (by decide) run
    refine ⟨es,z,mz,run,?_,?_,?_,⟨plain.1,plain.2,choices⟩,?_⟩
    · simpa only [cost,GeometryOutput.stagedTicks,GeometryOutput.packetCount,
        GeometryAdviceRate.ticks,GeometryAdviceRate.packetWords,Nat.add_assoc] using time
    · intro i
      exact (congrArg Fin.val (image.words i)).trans (word_val w _ ((ParseBatchSort.value_lt _).trans_le
        (Nat.pow_le_pow_right (by decide) alloc.width)))
    · intro a below
      have low : a<l.temp ∧ a<l.dest ∧ a<packed ∧ a<st.dense := by
        dsimp [l,packed,st,Allocation.output,Allocation.packed,Allocation.dense,Allocation.dest,Allocation.temp,Allocation.stripe]
        omega
      exact (image.outside a (Or.inl below) (Or.inl low.2.2.1) (Or.inl low.1) (Or.inl low.2.1)).trans
        (st.image_outside m (Or.inl low.2.2.2))
    · intro bs fs
      rw [Code.execute_iff_runs (by decide : reconstruct.withoutAccept=true)]
      constructor
      · rintro ⟨⟨_,_,other⟩,order⟩
        obtain ⟨rfl,_,_⟩ := unique_returns (c:=reconstruct) (by decide) run other
          (tail:=fs.flatMap TeamRAM.Event.choices) (tail':=[]) (by rw [choices]; simp)
        exact ⟨rfl,order.symm⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨⟨z,mz,run⟩,rfl⟩

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active : ℕ}
    (hist : Frame (σ ⊕ S) (V ⊕ Unit)) (ord : S ≃ Fin active) (fit : active≤reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)

/-- Fixed-address table used by the physical profile evaluator. -/
noncomputable def reservedGeometryTable (ceiling : ℕ) := (geometryTable hist ord fit emit x).reserve ceiling

/-- The original lowered table has the recursive guard and the emitter's
actual numerical outputs on the given broadcast. -/
theorem geometry_semantics (word : Fin reserve → Bool) :
    let t := geometryTable hist ord fit emit x
    (GeometryOutput.validBit t (Sum.elim word Fin.elim0)=true ↔ validProfile ord fit
      (fun g => hist.eval (Sum.elim x g) (.inr ())=true) word) ∧
      nativeTableWords t word=emittedWords hist ord fit emit x word := by
  intro t
  constructor
  · change GeometryOutput.validBit (GeometryFrameEncoding.compile _ _) _=true ↔ _
    rw [GeometryOutput.compiled_valid,profilePins_eval]
    exact exportRows_valid hist ord fit emit x word
  · funext i
    unfold nativeTableWords
    apply congrArg ParseBatchSort.value
    funext j
    exact (bit_eval (exportRows hist ord fit emit) (profilePins x) i j (Sum.elim word Fin.elim0)).trans
      ((profilePins_eval x word).symm ▸ exportRows_bit hist ord fit emit x word (i,j))

/-- The reserved table retains the actual geometry guard and the true original
emitter words for every possible physical broadcast. -/
theorem reserved_semantics (ceiling : ℕ) (word : Fin reserve → Bool) :
    let t := reservedGeometryTable hist ord fit emit x ceiling
    (GeometryOutput.validBit t (Sum.elim word Fin.elim0)=true ↔ validProfile ord fit
      (fun g => hist.eval (Sum.elim x g) (.inr ())=true) word) ∧
      nativeTableWords t word=emittedWords hist ord fit emit x word := by
  intro t
  obtain ⟨guard,rows⟩ := geometry_semantics hist ord fit emit x word
  constructor
  · rw [show GeometryOutput.validBit t (Sum.elim word Fin.elim0)=_ from (geometryTable hist ord fit emit x).reserve_valid ..]
    exact guard
  · apply Eq.trans _ rows
    funext i
    unfold nativeTableWords
    apply congrArg ParseBatchSort.value
    exact funext fun j => (geometryTable hist ord fit emit x).reserve_bit ceiling _ i j

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBundleGeometryOperands

/-! # Public header operands computed before the private placement pass

The receive directory contributes one public base per cell, including its reserved gap.
The cell address circuit supplies the true size of each incoming bank and the retained
site's staging address. A single exclusive scan supplies the displacement of each private
description within its owner. These additions compute the same absolute address later
obtained from the native placement table, even when the history changes the owner.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open CellAddressCircuit CellAddressPhysical Crossing ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0050 (formula formula_size eval_formula)

/-- Receive-bank base plus the reserved public report gap for every cell, and validity. -/
abbrev Config (C w : ℕ) := (Fin C × Fin w) ⊕ Unit

variable {J s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

private abbrev Work (σ : Type*) (J s m n C w : ℕ) :=
  σ ⊕ (((Fin J × Fin w) ⊕ Config C w) ⊕
    ((CellAddressViews.View s m n C × Fin w) ⊕ (SuppliedOffsets.Result m n C × Fin w)))

private noncomputable def work (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w)) :
    Frame σ (Work σ J s m n C w) :=
  let scan := (descriptionPrefix J k w desc).subst (Frame.initial (fun q => F.owner (old q.1) q.2))
  (parallelFrame (parallelFrame scan cfg) (parallelFrame (CellAddressViews.frame F) (SuppliedOffsets.frame F))).withInput

private def supplyArg (c : Fin C) : Fin w ⊕ Fin w → Expr (Work σ J s m n C w)
  | .inl j => .input (.inr (.inl (.inr (.inl (c,j)))))
  | .inr j => .input (.inr (.inr (.inr (.inr c,j))))

private def emitGeometry (old : Fin J → Fin s) : Operands J C k w → Expr (Work σ J s m n C w)
  | .inl (i,.inl j) => .input (.inl (F.owner (old i) j))
  | .inl (i,.inr (false,j)) => .input (.inr (.inl (.inl (i,j))))
  | .inl (i,.inr (true,j)) => .input (.inr (.inr (.inl (.inr (.inl (old i)),j))))
  | .inr (.inl (c,j)) => plugExpr (supplyArg c) (formula w Word.Op.add j)
  | .inr (.inr _) => .input (.inr (.inl (.inr (.inr ()))))

/-- Sparse public geometry program for all dynamic operands of the bundle sort. -/
noncomputable def geometryOperands (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w)) :
    Frame σ (Operands J C k w) := (work F old desc cfg).step (emitGeometry F old)

private theorem retained (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w))
    (x : σ → Bool) (i : Fin J) (j : Fin w) :
    (geometryOperands F old desc cfg).eval x (.inl (i,.inr (true,j))) =
      (CellAddressViews.frame F).eval x (.inr (.inl (old i)),j) := by
  simp [geometryOperands,emitGeometry,work,StatementCircuit.Expr.eval]

/-- Each row carries its own final owner, without reading the native placement output. -/
theorem geometryOperands_owner (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w))
    (x : σ → Bool) (i : Fin J) (j : Fin k) :
    (geometryOperands F old desc cfg).eval x (.inl (i,.inl j)) = x (F.owner (old i) j) := by
  simp [geometryOperands,emitGeometry,work,StatementCircuit.Expr.eval]

/-- Validity is inherited from the public geometry configuration. -/
theorem geometryOperands_valid (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w)) (x : σ → Bool) :
    (geometryOperands F old desc cfg).eval x (.inr (.inr ())) = cfg.eval x (.inr ()) := by
  simp [geometryOperands,emitGeometry,work,StatementCircuit.Expr.eval]

/-- Private metadata displacement is computed by the exact original-row prefix. -/
theorem geometryOperands_prefix (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w))
    (x : σ → Bool) (owners : ℕ → ℕ) (correct : ∀ i : Fin J, value (x ∘ F.owner (old i)) = owners i.val)
    (hd : desc < 2^w) (room : 2^(Nat.clog 2 J)*desc < 2^w) (i : Fin J) :
    value (fun j => (geometryOperands F old desc cfg).eval x (.inl (i,.inr (false,j)))) =
      RoutingISA.PrivatePlacement.prefixCounts owners desc i.val (owners i.val) := by
  simp only [geometryOperands,Frame.step_eval,emitGeometry,StatementCircuit.Expr.eval,work,Frame.withInput_eval_inr,
    parallelFrame_eval_inl,Frame.subst_eval]
  apply descriptionPrefix_value desc hd room _ owners _ i
  intro u
  simpa only [Frame.initial_eval,Function.comp_def] using correct u

/-- Combine the receive-bank base and reserved gap with the exact computed supplied width. -/
theorem geometryOperands_receive (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w))
    (x : σ → Bool) (c : Fin C) (base size : ℕ)
    (fixedBase : value (fun j => cfg.eval x (.inl (c,j))) = base)
    (total : value (fun j => (SuppliedOffsets.frame F).eval x (.inr c,j)) = size) (fits : base+size < 2^w) :
    value (fun j => (geometryOperands F old desc cfg).eval x (.inr (.inl (c,j)))) = base+size := by
  let z := (work F old desc cfg).eval x
  let v := fun q => (supplyArg c q).eval z
  have a : value (v ∘ Sum.inl) = base := by
    simpa only [v,z,supplyArg,Function.comp_def,StatementCircuit.Expr.eval,work,Frame.withInput_eval_inr,
      parallelFrame_eval_inl,parallelFrame_eval_inr] using fixedBase
  have b : value (v ∘ Sum.inr) = size := by
    simpa only [v,z,supplyArg,Function.comp_def,StatementCircuit.Expr.eval,work,Frame.withInput_eval_inr,
      parallelFrame_eval_inr] using total
  simp only [geometryOperands,Frame.step_eval,emitGeometry,plugExpr_eval]
  change value (fun j => (formula w Word.Op.add j).eval v) = _
  rw [eval_formula _ _ v (by simpa only [Word.Op.apply,a,b] using fits),Word.Op.apply,a,b]

/-- The implementation charges the current cell address and width frames once each,
one segmented prefix scan, and fixed-width arithmetic at every output lane. -/
theorem geometryOperands_size (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w)) :
    (geometryOperands F old desc cfg).size ≤
      ((descriptionPrefix J k w desc).size+cfg.size + ((CellAddressViews.frame F).size+(SuppliedOffsets.frame F).size)) +
      (J*(k+2*w)+(C*w+1))*(100*(w+1)) := by
  have h (q : Operands J C k w) : (emitGeometry F old q).size ≤ 100*(w+1) := by
    rcases q with ⟨i,j|⟨u,j⟩⟩ | ⟨c,j⟩ | u
    · change 1 ≤ _; omega
    · cases u <;> change 1 ≤ _ <;> omega
    · have he := plugExpr_size (supplyArg (σ:=σ) (J:=J) (s:=s) (m:=m) (n:=n) c)
          (formula w Word.Op.add j) (D:=1) le_rfl (fun a => by cases a <;> rfl)
      exact he.trans (by simpa only [mul_one] using formula_size w Word.Op.add j)
    · change 1 ≤ _; omega
  simpa only [geometryOperands,work,Frame.withInput_size,parallelFrame_size,Frame.subst_size,Frame.initial_size,zero_add,
    Operands,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_unit] using
    Frame.step_size_le (work F old desc cfg) (emitGeometry F old) (100*(w+1)) h

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnFragmentMaximal

/-! # Public sparse circuit for the maximal exterior sewing intervals

Starting with unordered physical fragments, the circuit removes empty rows,
sorts by site and old start, combines every continuing translation or zero
clamp, and canonicalizes the absent-source word. All fields of a maximal row
are carried in its first physical slot in the sorted order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork

variable {n w old next : ℕ}

/-- Complete sparse maximal-run compiler, including physical sorting and clamp formatting. -/
noncomputable def maximal (n w : ℕ) : Frame (Pin n w) (Pin n w) :=
  ((canonical n w).subst (scan (pair w) n)).subst (sortedFrame n w)

/-- The raw gate count is linear in the number of physical fragment slots and cubic
in the public word width plus the logarithm of the sparse rectangle. -/
theorem maximal_size (n w : ℕ) : (maximal n w).size ≤
    3000*(n+1)*(w + Nat.clog 2 n + 1)^3 := by
  let W := w + Nat.clog 2 n + 1
  have pos : 1 ≤ W := by dsimp [W]; omega
  have hw : w+1 ≤ W := by dsimp [W]; omega
  have hlog : Nat.clog 2 n ≤ W := by dsimp [W]; omega
  have q : W^2 ≤ W^3 := Nat.pow_le_pow_right pos (by decide)
  have l : W ≤ W^3 := by simpa using Nat.pow_le_pow_right pos (by decide : 1≤3)
  have a : n*(2+4*w)*(30*w+6) ≤ 120*(n+1)*W^3 := by
    have row : 2+4*w ≤ 4*W := by omega
    have flag : 30*w+6 ≤ 30*W := by omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) row) flag).trans
      ((by ring : (n+1)*(4*W)*(30*W) = 120*(n+1)*W^2).trans_le (Nat.mul_le_mul_left _ q))
  have b : 2*(n+1)*(6*w+4)*2 ≤ 24*(n+1)*W^3 := by
    have row : 6*w+4 ≤ 6*W := by omega
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2*(n+1)) row)).trans
      ((by ring : 2*(n+1)*(6*W)*2 = 24*(n+1)*W).trans_le (Nat.mul_le_mul_left _ l))
  have c : (Nat.clog 2 n)^2 * (2*(n+1)*(24*(6*w+4)+1)) ≤ 290*(n+1)*W^3 := by
    have row : 24*(6*w+4)+1 ≤ 145*W := by omega
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left hlog 2) (Nat.mul_le_mul_left _ row)).trans_eq (by ring)
  have d : n*(pair w).size ≤ 2000*(n+1)*W^3 := by
    exact (Nat.mul_le_mul (Nat.le_succ _) ((pair_size_quadratic w).trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left hw 2).trans q)))).trans_eq (by simp only [Nat.succ_eq_add_one]; ring)
  have f : n*(2+4*w)*3 ≤ 12*(n+1)*W^3 := by
    have row : 2+4*w ≤ 4*W := by omega
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ _) row)).trans
      ((by ring : (n+1)*(4*W)*3 = 12*(n+1)*W).trans_le (Nat.mul_le_mul_left _ l))
  unfold maximal
  rw [Frame.subst_size,Frame.subst_size]
  apply (Nat.add_le_add (sortedFrame_size n w) (Nat.add_le_add (scan_size _ n) canonical_size)).trans
  change _ ≤ 3000*(n+1)*W^3
  calc _ ≤ 120*(n+1)*W^3 + 24*(n+1)*W^3 + 290*(n+1)*W^3 + (2000*(n+1)*W^3 + 12*(n+1)*W^3) :=
             Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b) c) (Nat.add_le_add d f)
       _ ≤ _ := by rw [show 3000*(n+1)*W^3 = 3000*((n+1)*W^3) by ring]; simp only [Nat.mul_assoc]; omega

/-- A clamped row has a zero source word on its actual public output wires. -/
theorem maximal_clamp (x : Pin n w → Bool) (i : Fin n) (off : (maximal n w).eval x (i,.inl true)=false) :
    word (fun j => (maximal n w).eval x (i,j)) 3 = 0 := by
  simp only [maximal,Frame.subst_eval] at off ⊢
  exact canonical_clamp _ i off

/-- The physical output has exactly the sparse, chronologically coalesced list. -/
theorem maximal_list (x : Pin n w → Bool) (fit : ∀ a ∈ list x, 0 < a.run.width → a.Fits w) :
    list ((maximal n w).eval x) = coalesce (list ((sortedFrame n w).eval x)) := by
  let y := (sortedFrame n w).eval x
  have correct := sortedFrame_values x
  have compact : Compact y := fun i j hij live => (correct.compact i).mpr (Nat.lt_of_le_of_lt hij ((correct.compact j).mp live))
  have hfit (a) (ha : a ∈ list y) := List.mem_filter.mp (correct.perm.subset ha)
  have allFit (a) (ha : a ∈ list y) := fit a (hfit a ha).1 (of_decide_eq_true (hfit a ha).2)
  have output : (maximal n w).eval x = (canonical n w).eval ((scan (pair w) n).eval y) := by
    funext i
    simp [maximal,Frame.subst_eval,y]
  rw [output,canonical_list]
  exact (scan_state _ (pair_spec w) n y compact allFit).1

/-- Each actual site sees precisely its mathematical maximal partial translations.
The raw rectangle may interleave arbitrary owners, and empty fragments are ignored. -/
theorem maximal_siteRuns (x : Pin n w → Bool) (fit : ∀ a ∈ list x, 0 < a.run.width → a.Fits w)
    (v : ℕ) (read : Fin old → Option (Fin next)) (roster : List Interval)
    (rows : (siteRuns v (list x)).Perm roster) (tiles : Partition old 0 roster)
    (good : ∀ p ∈ roster, Good read p) :
    siteRuns v (list ((maximal n w).eval x)) = intervals read := by
  rw [maximal_list x fit]
  exact (sortedFrame_values x).coalesced_siteRuns v read roster rows tiles good

/-- The true input may be supplied solely as an unordered, uniquely covering physical
roster. No predecessor bit is an input pin to the coalescing circuit. -/
theorem maximal_siteRuns_of_cover (x : Pin n w → Bool) (fit : ∀ a ∈ list x, 0 < a.run.width → a.Fits w)
    (v : ℕ) (read : Fin old → Option (Fin next)) (cover : Covers (siteRuns v (list x)) read)
    (one : UniqueCover old (siteRuns v (list x))) :
    siteRuns v (list ((maximal n w).eval x)) = intervals read := by
  rw [maximal_list x fit]
  exact (sortedFrame_values x).coalesced_siteRuns_of_cover v read cover.oldFit one
    (fun p hp j hj k hk => cover.agrees p hp j hj k hk)

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end
