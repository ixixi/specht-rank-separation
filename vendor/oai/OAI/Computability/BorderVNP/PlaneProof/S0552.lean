module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0544B
public import OAI.Computability.BorderVNP.PlaneProof.S0545
public import OAI.Computability.BorderVNP.PlaneProof.S0539B
public import OAI.Computability.BorderVNP.PlaneProof.S0497B
public import OAI.Computability.BorderVNP.PlaneProof.S0544
public import OAI.Computability.BorderVNP.PlaneProof.S0506
public import OAI.Computability.BorderVNP.PlaneProof.S0369
public import OAI.Computability.BorderVNP.PlaneProof.S0507
public import OAI.Computability.BorderVNP.PlaneProof.S0543B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalReceivedScalarReaders

/-! # Complete scalar readers on the decoded physical path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries CellSparse
open DiagonalTallyCellReports
open scoped Classical

variable {D ns ne np C T : ℕ} {P J Param Gadget Team : Type} [Fintype P]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (shape : ∀ j,(state (host j)).birth.work=mult j*(slabs j).stride)
    {n d blocks b h K s : ℕ} (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (owner : Fin ns → ℕ) (ho : ∀ v, owner (siteID v)=(cell v).val)
    (birthLocal : ∀ v, (state v).birth.Local) (schema : ∀ v, (state v).program.Schema)
    (relative : ∀ v, (state v).program.RelativeBoxes)
    (bottom : Fin C → List Bundle) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    {l : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)

    (param : Param ≃ Fin l.parameters) (scalar : Gadget ≃ Fin l.gadgets)
    (ok : ∀ z,TagModels N edgeID portID state (tags z) (scalar.toEmbedding.trans Fin.valEmbedding)
      (carryPred host (birthPredicate slabs mult z)))
    (tape : Fin T → ℕ → Bool) (start : Fin T → ℕ)
local notation3 (prettyPrint := false) "src" j => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw (j).1 (j).2
local notation3 (prettyPrint := false) "steps" => (t : Fin T) × Fin (R.cells t).length
local notation3 (prettyPrint := false) "typed" => R.reportedWithTape tape start
local notation3 (prettyPrint := false) "z₀" => extractBottom N cell siteID (placedSize N state) owners slabs mult
  (fun _ j => retainedLocation N state host slabs mult shape j) q raw
local notation3 (prettyPrint := false) "path" => rawPath N cell edgeID state owners q raw

include ho birthLocal schema relative ok in
/-- At every public cell number use its actual per-team count cursor and the
scalar words checked on that same returned private path. -/
noncomputable def ReceivedRows.scalarReaders {w order : ℕ} (first : Fin T → ReportCursor)
    (pass : ∀ j : steps,(src j).Passing w order)
    (returns : ∀ j : steps,∃ ret,(src j).Returns w order (typed (R.order j)) ret)
    (size : ∀ j : steps, ((R.cells j.1).get j.2).privateWires+((R.cells j.1).get j.2).supplied =
      (src j).privateWires+(src j).boundary.length) :
    NativeLedger.ReportCellReaders slot (numberTables param scalar (tags z₀)) ports path typed := by
  classical
  let refs (c : Fin C) (g : Fin l.gadgets) :=
    let j := R.order.symm c
    let cs := tapeCells (tape j.1) (start j.1) (R.cells j.1)
    let prior := (cs.take j.2.val).foldl (fun q r => r.after q) (first j.1)
    prior.refs+g.val*l.countWidth
  have rests (c : Fin C) : ∃ read : NativeLedger.CellRead {v : N.Site // cell v=c} l.gadgets,
      read.directory.reportedCounts = countFields ((typed c).privateWires+(typed c).supplied) l.gadgets l.countWidth ∧
      (∀ g j,(typed c).counts g j=read.bank ((typed c).privateWires+(typed c).supplied+g.val*l.countWidth+j.val)) ∧
      ∀ v g,((read.observed v).filterMap Prod.snd).count g.val =
        (counters (numberTables param scalar (tags z₀) v.val (pathEdges slot path v.val) (fun i => ports i.val))).2 g := by
    obtain ⟨j,rfl⟩ := R.order.surjective c
    obtain ⟨ret,run⟩ := returns j
    let offset := start j.1+(((R.cells j.1).take j.2.val).map ReportCell.tailWidth).sum
    have eq : typed (R.order j)=((R.cells j.1).get j.2).withTape (tape j.1) offset :=
      R.reportedWithTape_at tape start j.1 j.2
    rw [eq] at run ⊢
    obtain ⟨read,_,_,fields,digits,observed⟩ := R.scalar_operands_of_return N cell siteID edgeID portID state host
      slabs mult shape owners slot ports tags owner ho birthLocal schema relative bottom q raw j.1 j.2
      param scalar ok (pass j) (tape j.1) offset ret run (refs (R.order j)) (size j)
    exact ⟨read,fields,digits,observed⟩
  exact ⟨fun c => (rests c).choose,fun c => (rests c).choose_spec.2.2,fun c => (rests c).choose_spec.1,
    fun c => (rests c).choose_spec.2.1⟩

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedDecodedPath

/-! # The canonical assigned term and native row of the selected signed core -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments BorderVNP.Cube
open Branch ResidueBox ResidueIndex ResiduePins
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K F : Type} [Field K] [Field F] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pin link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F) (φ : F →+* K)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {qchar : ℕ}
    {common : CommonField e (φ ∘ cube.table) qchar k s ord} (chart : AdvisedBranch common)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation3 (prettyPrint := false) "pins" => (pairedTableParameters (k+1) s+2)*pin
local notation3 (prettyPrint := false) "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "num" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "tiles" => GridHosts.tileCount axes d
local notation3 (prettyPrint := false) "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "mass" => initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := 60*logWidth r (k+1)) (boundaryBudget S mass)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
local notation3 (prettyPrint := false) "Y" => chart.gadgets ∘ Sum.inl
local notation3 (prettyPrint := false) "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring p fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ)

attribute [local instance] selectedBatchFinite

local notation3 (prettyPrint := false) "packets" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap
local notation3 (prettyPrint := false) "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local notation3 (prettyPrint := false) "tags" => EnrichedTape.tags (Gadget := scalarIDs) p fit W position free count M leaf rfl
  Y chart.preserves_paid Sum.inl hp.block
local notation3 (prettyPrint := false) "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp
local notation3 (prettyPrint := false) "rawWidth" => Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool
local notation3 (prettyPrint := false) "put" => (Sum.inr : TableEntry cube.pred cube.b cube.h cube.copies cube.width → scalarIDs)

local notation3 (prettyPrint := false) "Term" => selectedSignedTerms plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap

local notation3 (prettyPrint := false) "decode" => selectedSignedDecode plan cube φ ord chart p fit W position sites edges ports table
  words good seeds free count hp α ξ calibrated lit hd number gap

/-- Retain the public history and decode precisely its guarded original
witness and routed cube term on the canonical substitution bank. -/
noncomputable def signedDecodedPath (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) (q : Hist) :
    let B := dir q cube α ξ calibrated lit hd number gap
    {v : B.Route cube.width × B.Bank // B.Guard (banks raw) v} → Σ h : Hist, Term raw h :=
  fun v => ⟨q,decode raw q v⟩

/-- Native per-receiver counts of one canonical signed term. These include
every binary parameter position and each numbered paid or cube scalar. -/
noncomputable def signedTermCounts (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (path : Σ h : Hist, Term raw h) : Fin (R+1) → Fin (pairedTableParameters (k+1) s + Fintype.card (scalarIDs)) → ℕ :=
  EnrichedTape.nativeRow (Gadget := scalarIDs) p fit W position free count M leaf rfl Y chart.preserves_paid
    Sum.inl hp.block packets put banks ord (Fintype.equivFin (scalarIDs)) raw path

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSourceLookupWords

/-! # Signed table pointers on the actual reference-writer source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally PackedHistoryCircuit
open BorderVNP.Cube.Physical TeamContraction DiagonalTallyPacketEmit LocalRow Transmission

variable {w R : ℕ} (task : SignedTaskArena.Layout)
    {D : Packing.Directory.Layout} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}
    {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration task.cube.n task.cube.header.d} {group : Fin task.cube.header.d → Fin (R+1)}
    {pins : Pins.Layout}
    (H : WriterHistory task.cube.n (selectorWidth task.cube.n task.cube.K task.cube.h) pub mac s m es t mt)
    (writer : ReturnedWriters task.cube D pp lp owner decl group pins H)

include writer

/-- Every lookup control is below the secondary arena and distinct from the
data-count word changed by the publishing writer. Its real shared input
therefore still contains the lookup controls of its actual starting memory. -/
theorem ReturnedWriters.shared_lookup {visits : ℕ}
    (primary : (pub 0).val+112 ≤ task.cube.header.header)
    (initial : LookupPointers (task.lookupFrame visits) task.after.ids (pub 0).val (readings m)) :
    LookupPointers (task.lookupFrame visits) task.after.ids (pub 0).val (readings H.sharedInput) := by
  apply initial.transfer
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  have low : (pub 0).val+j < task.cube.header.header := by omega
  have dest : (pub 0).val+j < (DataWriter.layout (readings pub) (readings H.dataInput)).output :=
    writer.emission.demand.records ▸ low.trans_le (secondary_le_records task.cube)
  have other : (pub 0).val+j ≠ (pub 0).val+13 := by omega
  apply congrArg Fin.val
  rw [H.dataImage writer.emission.demand.ready,DataWriter.publish,Function.update_of_ne other,
    Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl dest)]
  exact writer.low _ low

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0507 (joint_operand)

/-- Decode the five lookup controls from the signed extension of the
published packet. No new run of the routing prefix is needed. -/
theorem ReturnedWriters.signed_lookup (old : Fin 81 → Word w)
    (origin edges cells raw team subtotal fresh profile gates outputs bits off ell visits : ℕ)
    {f : BroadcastFrame} {copy : List Bool}
    (signed : BootPins pub f (signedProfileExtension task old D origin edges cells raw team subtotal
      fresh profile gates outputs bits off ell) copy m)
    (room : task.after.packed ≤ 2^w) (primary : (pub 0).val+112 ≤ task.cube.header.header) :
    LookupPointers (task.lookupFrame visits) task.after.ids (pub 0).val (readings H.sharedInput) := by
  apply writer.shared_lookup task H primary
  apply (task.lookupPointers_at_boot visits (pub 0).val raw team subtotal m old room).transfer
  intro j hj
  apply joint_operand task old D origin edges cells raw team subtotal fresh profile gates outputs bits off ell signed j
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj ⊢
  tauto

end RoutingISA.Evaluator

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Tally SharedRows PackedHistoryCircuit DiagonalTallyPacketEmit RoutingISA.LocalRow

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {wire : WireLayout (R+1) r link} (task : SignedTaskArena.Layout) {D : Packing.Directory.Layout}
    {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (R+1)} {frame : ℕ} {header : List Bool}
    {pin : Fin d → Bool} {guess : Fin (R+1) → ℕ → Bool} {dst ib hb sb : Fin (R+1) → ℕ}

variable {pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w} {mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior wire header → Fin (R+1) → Bank w} {mem : HeaderExterior wire header → Fin (R+1) → Memory w}
    {epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u)}
    {published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2}
    {endReg : HeaderExterior wire header → Fin (R+1) → Bank w} {out : HeaderExterior wire header → Fin (R+1) → Memory w}
    {events : HeaderExterior wire header → Fin (R+1) → List (TeamRAM.Event w)}
    {W : ∀ x u, WriterHistory task.cube.n (selectorWidth task.cube.n task.cube.K task.cube.h) (pub x u) (mac x u)
      (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u)}
    {F : PreparationFrame G wire task.cube decl header pin pub mac reg mem}
    (chosen : PreparationFrame.WriterProjection G wire task.cube D pp lp owner decl group frame header pin guess dst ib hb sb
      pub mac reg mem epoch published endReg out events W F)

include chosen in
/-- The table descriptor base, ID destination, reference base, width and
vertex count of a signed packet are read at the reference frame's actual
source for this exterior and this team. -/
theorem PreparationFrame.WriterProjection.sourceLookup (x : HeaderExterior wire header) (u : Fin (R+1))
    (writer : ReturnedWriters task.cube D pp lp owner decl group (G.pinLayout u (ib u) (hb u) (sb u)) (W x u)) (old : Fin 81 → Word w)
    (origin edges cells raw team subtotal fresh profile gates outputs bits off ell visits : ℕ)
    {f : BroadcastFrame} {copy : List Bool}
    (signed : BootPins (pub x u) f (signedProfileExtension task old D origin edges cells raw team subtotal
      fresh profile gates outputs bits off ell) copy (published x u).val.2.2)
    (room : task.after.packed ≤ 2^w) (primary : (pub x u 0).val+112 ≤ task.cube.header.header) :
    LookupPointers (task.lookupFrame visits) task.after.ids (pub x u 0).val (F.source x u) := by
  rw [chosen.image]
  exact writer.signed_lookup task (W x u) old origin edges cells raw team subtotal fresh profile gates outputs
    bits off ell visits signed room primary

open ProcessorSlots CellMacro.Generator

/-- The original boot snapshot of a deployed signed packet supplies every
lookup and table-deck entry through its actual packet extension. -/
theorem JointHeader.BootHeaderState.lookupFields
    {w d : ℕ} {L : Pins.Layout} {input : Pins.ProcessorFields L} {f : BroadcastFrame}
    {adv : AdviceLayout} {ref : ReferencePacket w d} {p : Arg → Word w} {hdr : List Bool}
    {bank : Bank w} {bootMem : Memory w}
    (boot : JointHeader.BootHeaderState input f adv ref p hdr bank bootMem)
    (l : SignedTaskArena.Layout) (base : Fin 81 → Word w) (dir : Packing.Directory.Layout)
    (origin edges cells raw owner subtotal fresh reserve gates outputs width off ell : ℕ)
    (literal : ref.extension=signedProfileExtension l base dir origin edges cells raw owner subtotal
      fresh reserve gates outputs width off ell) (j : Fin 81) (hj : j.val ∈ [14,40,49,52,53,16,48,50,51]) :
    bootMem ((p 0).val+31+j.val)=l.extension raw owner subtotal base j := by
  rw [boot.extension,literal]
  exact signedProfileExtension_lookupWord l base dir origin edges cells raw owner subtotal fresh reserve gates
    outputs width off ell j hj

include chosen

set_option maxRecDepth 6500 in
set_option maxHeartbeats 950000 in
/-- At the frozen positive startup the complete signed extension is known
before any pin guess. The very pin, geometry execution, private placement and
publication keep the five lookup slots until the shared writer reads them. -/
theorem PreparationFrame.WriterProjection.sourceBootLookup (x : HeaderExterior wire header)
    (u : Fin (R+1)) (A : StartupArena)
    (writer : ReturnedWriters task.cube D pp lp owner decl group (G.pinLayout u (ib u) (hb u) (sb u)) (W x u))
    {gen : Fragment IO} (hardware : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (B : BootedPinStart gen G (pub x) hardware args pin x.val u)
    (sub : Fin (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase).guessWidth → Bool)
    (memAt : mem x u=(B.pins sub).val.2.2)
    (head : (pub x u 0).val=A.frame) (row : (args u).ibase=A.ibase) (col : (args u).hbase=A.hbase)
    (old : Fin 81 → Word w) (raw team subtotal visits : ℕ)
    (stored : ∀ j : Fin 81, j.val ∈ [14,40,49,52,53,16,48,50,51] →
      B.memory ((pub x u 0).val+31+j.val)=task.extension raw team subtotal old j)
    {o clock fresh dest : ℕ} {output : Fin o → ℕ} {trace : List (TeamRAM.Event w)} {after : Bank w} {geo : Memory w}
    (geometry : GeometryReturn (pub x u) (mac x u) (reg x u) (mem x u) fresh dest clock output trace after geo)
    (sourceRoom : A.next ≤ fresh) (outputRoom : A.next ≤ dest)
    {edgeCap cellCap gap : ℕ}
    (placement : (Packing.RoutingOutputs.privateLayout A.frame dest edgeCap cellCap D.entries D.description gap).Image
      (readings geo) D.entries (readings (epoch x u).val.2.2))
    (publishedAt : (published x u).val.2.2=Packing.Directory.ISA.publish (epoch x u).val.2.2 A.frame A.next
      (D.directory pp lp))
    (room : task.after.packed ≤ 2^w) (secondary : A.next ≤ task.cube.header.header) :
    LookupPointers (task.lookupFrame visits) task.after.ids (pub x u 0).val (F.source x u) := by
  have lowI : A.frame+112≤A.ibase := by
    dsimp only [StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]; omega
  have lowH : A.ibase≤A.hbase := Nat.le_add_right ..
  have lowN : A.hbase≤A.next := Nat.le_add_right ..
  rw [chosen.image]
  apply writer.shared_lookup task (W x u) (by rw [head]; omega)
  apply (task.lookupPointers_at_boot visits (pub x u 0).val raw team subtotal B.memory old room).transfer
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  let i : Fin 81 := ⟨j-31,by omega⟩
  have addr : (pub x u 0).val+31+i.val = (pub x u 0).val+j := by dsimp only [i]; omega
  have lo : (pub x u 0).val+j < A.ibase := by omega
  have core : (published x u).val.2.2 ((pub x u 0).val+j)=B.memory ((pub x u 0).val+j) := by
    rw [publishedAt,directoryPublished_low (D.directory pp lp) placement outputRoom _ (by omega) (by omega),
      geometry.preserved _ (by omega),memAt,(B.outputs sub).2.2.2.2]
    apply Pins.preparedMemory_other
    · intro k _
      change _ ≠ (args u).ibase+k
      omega
    · intro k _ _
      change _ ≠ (args u).hbase+k
      omega
  apply congrArg Fin.val
  rw [core,←addr,ExtendedFrame.installed_at]
  apply stored
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  dsimp only [i]
  omega

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedFragmentPublication

/-! # Retained fragment tables on the signed report return

The assigned cell reports can change primary word 35. The host pointers and
all the fields used by the fragment emitter survive every report choice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM BorderVNP.Cube FiniteEvaluator Evaluator Evaluator.ScheduleClock
open DiagonalTallyAllocation DiagonalTallyCellReports

variable {w team offsets ctl live ports bundles b description : ℕ} (a : Layout)
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w} {entry : Memory w}
    {initial written : ℕ → ℕ}
local notation3 (prettyPrint := false) "frame" => (pub 0).val
local notation3 (prettyPrint := false) "H" => a.openInputs team (pub 0).val offsets ctl live ports bundles b owner header

/-- The signed reporter preserves the four read tables and physical host-bank
pointers of the fragment program even when every sampled report bit is arbitrary. -/
theorem Layout.signed_report_words {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {banks : CellBanks.Layout} (opened : Returns Evaluator.SignedPrep.controls pub mac bank entry)
    (reported : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (seed : PreparedReportInput pub opened.val.2.2 cs q description)
    (keep : CubeAllocation.HostRetention a.cube frame initial written (readings entry))
    (ready : OpenSuffix.Ready H frame (readings entry) w)
    (position : OpenSuffix.Placement H a.cube a.before frame (readings entry))
    (allocation : ReportAllocation a.before a.after banks l cs q) (start : banks.bankStart=a.cube.cellBank) :
    ReportWords a frame initial written (readings reported.val.2.2) true := by
  have openedImage := ((OpenSuffix.run H ready).sound opened.property).2
  have low (x : ℕ) (before : x<a.cube.cellBank) (n35 : x≠frame+35) (n90 : x≠frame+90) :
      readings reported.val.2.2 x=readings entry x := by
    have stayed := report_return_before_cells seed allocation reported (x:=x) (start ▸ before)
      (seed.framePointer ▸ n35)
    exact (congrArg Fin.val stayed).trans ((congrFun openedImage x).trans (a.open_image_low owner header position x before n90))
  refine ⟨keep.primary,?_,?_⟩
  · intro x hx n13 n46 n90 n35
    exact (low x (hx.trans_le a.open_table_order.1) (n35 rfl) n90).trans (keep.lower x hx n13 n46)
  · intro c hc
    obtain ⟨first,pubEnd,link,ownerEnd,pairEnd,hostEnd,_,_⟩ := a.cube.writer_order
    have below := a.open_table_order
    have primary := keep.primary
    have whole : a.cube.publicBase ≤ a.cube.hostDirectory+c*2+1 ∧ a.cube.hostDirectory+c*2+1 < a.cube.records := by omega
    exact (low _ (by omega) (by omega) (by omega)).trans (keep.tables _ whole.1 whole.2)

/-- The emitter's raw row count is the length of the compacted public
directory, including on a signed report that overwrites primary word 35. -/
theorem ReportWords.compacted_count {a : Layout} {wordBase raw : ℕ} {placed : Memory w}
    {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {result written : ℕ → ℕ} {signed : Bool}
    (h : ReportWords a wordBase (readings (Packing.Directory.ISA.publish placed wordBase raw (dir.directory pp lp))) written result signed)
    (fit : (dir.directory pp lp).length < 2^w) :
    (FragmentRows.Layout.fromFrame wordBase result).count=(dir.directory pp lp).length := by
  change result (wordBase+9)=_
  rw [h.frame_word 9 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)]
  change (Packing.Directory.ISA.publish placed wordBase raw (dir.directory pp lp) (wordBase+9)).val=_
  rw [Packing.Directory.ISA.publish,Function.update_self]
  exact Nat.mod_eq_of_lt fit

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end
