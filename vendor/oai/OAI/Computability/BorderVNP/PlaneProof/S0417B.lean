module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0410
public import OAI.Computability.BorderVNP.PlaneProof.S0407B
public import OAI.Computability.BorderVNP.PlaneProof.S0375
public import OAI.Computability.BorderVNP.PlaneProof.S0408
public import OAI.Computability.BorderVNP.PlaneProof.S0381
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part01
public import OAI.Computability.BorderVNP.PlaneProof.S0410B
public import OAI.Computability.BorderVNP.PlaneProof.S0407
public import OAI.Computability.BorderVNP.PlaneProof.S0406B
public import OAI.Computability.BorderVNP.PlaneProof.S0315
public import OAI.Computability.BorderVNP.PlaneProof.S0333
public import OAI.Computability.BorderVNP.PlaneProof.S0272
public import OAI.Computability.BorderVNP.PlaneProof.S0256
public import OAI.Computability.BorderVNP.PlaneProof.S0395
public import OAI.Computability.BorderVNP.PlaneProof.S0364
public import OAI.Computability.BorderVNP.PlaneProof.S0411
public import OAI.Computability.BorderVNP.PlaneProof.S0277
public import OAI.Computability.BorderVNP.PlaneProof.S0271

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalTaggedPrivateCells

/-! # The unique physical site staging for prescribed bottom and cube choices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries
open scoped Classical

variable {D ns ne np : ℕ} {P Cell J Param Gadget : Type} [Fintype P] [DecidableEq Cell]
    {bits' : P → ℕ} (N : Network D P bits') (cell : N.Site → Cell)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    {n d blocks b h K s : ℕ} {Team : Type}
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (supply : Routed (b:=b) (s:=s) owners → ∀ c, Fin (suppliedSize N cell c) → Bool)
    (number : Gadget ↪ ℕ) (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N edgeID portID state (tags z) number (carryPred host (birthPredicate slabs mult z)))

local notation3 "size" => placedSize N state
local notation3 "whereAt" => (fun (_ : Routed (b:=b) (s:=s) owners) j => retainedLocation N state host slabs mult birthWidth j)

section Fixed

variable (z : BottomChoices slabs mult) (q : Routed (b:=b) (s:=s) owners) (c : Cell)
    (g : Fin (guessedSize N cell c) → Bool) (v : {v : N.Site // cell v=c})

/-- The physically addressed cable word in the true compact call's core. -/
noncomputable abbrev localWire := fun (e : Incident N v.val) (i : Fin (N.width e.val)) =>
  (wire N cell c edgeID portID v e i).elim g (supply q c)

/-- The physically addressed free input to this original local factor. -/
noncomputable abbrev localPort := fun (p : Attached N v.val) (i : Fin (bits' p.val)) =>
  supply q c (port N cell c edgeID portID v p i)

/-- The prescribed birth work and ordered scalar observations at this
actual incoming cable word and this independent original assignment. -/
noncomputable def tagReadAt :
    let L := state v.val
    let input := Placement.canonical N cell c edgeID portID v g (supply q c) ∘ Fin.cast L.size
    Site.TagRead L.birth (L.retention.readInput input)
      (fun a => carryPred host (birthPredicate slabs mult z) v.val (extendWork a))
      (tags z v.val (localWire N cell edgeID portID owners supply q c g v)
        (localPort N cell edgeID portID owners supply q c v)) number :=
  (model z v.val (localWire N cell edgeID portID owners supply q c g v)
    (localPort N cell edgeID portID owners supply q c v)).some

end Fixed

/-- All true site lanes, including the independent birth work, forced
retained suffixes and the complete physically addressed incidence vector. -/
noncomputable def taggedExpected (z : BottomChoices slabs mult) (q : Routed (b:=b) (s:=s) owners) :
    Expected N cell (placedSize N state) := fun c g v =>
  let L := state v.val
  let x := Placement.canonical N cell c edgeID portID v g (supply q c) ∘ Fin.cast L.size
  let h := tagReadAt N cell edgeID portID state host slabs mult owners supply number tags model z q c g v
  Fin.append (L.retention.complete x h.work) x

local notation3 "expected" => taggedExpected N cell edgeID portID state host slabs mult owners supply number tags model

omit [DecidableEq Cell] in
/-- Reading arbitrary staged words that agree with the complete local
tag models recovers the specified original private choices bit for bit.
Only the actual original digits are used in this inverse. -/
theorem taggedExpected_recovers (z : BottomChoices slabs mult) (q : Routed (b:=b) (s:=s) owners)
    (raw : Staged N cell siteID size (expected z q)) :
    extractBottom N cell siteID size owners slabs mult whereAt q raw.val = z := by
  funext j i k
  let v := host j
  let c := cell v
  let g := privateWires N cell size c (raw.val c)
  let u : {v : N.Site // cell v=c} := ⟨v,rfl⟩
  let read := tagReadAt N cell edgeID portID state host slabs mult owners supply number tags model z q c g u
  let input := Placement.canonical N cell c edgeID portID u g (supply q c) ∘ Fin.cast (state v).size
  have placed := congrFun (raw.property c) u
  have recovered : rawBirth N cell siteID state raw.val v = read.work :=
    (congrArg (state v).originalWord placed).trans ((state v).originalWord_complete input read.work)
  have actual := extracted_compatible slabs mult N cell siteID state host birthWidth owners q raw.val v j rfl i k
  have canonical := read.chosen j rfl i k
  exact actual.symm.trans ((congrArg (fun bits => extendWork bits (i.val*(slabs j).stride+k.val)) recovered).trans canonical)

/-- With the true tagged site observations, every staged routed assignment
is in bijection with independent bottom choices and one complete cube path. -/
noncomputable def taggedCellsEquiv :
    CheckedCells N cell siteID size owners expected (extractBottom N cell siteID size owners slabs mult whereAt) ≃
      (BottomChoices slabs mult × Physical.Path N cell n d blocks b h K s) :=
  checkedPathEquiv N cell edgeID siteID size owners expected (extractBottom N cell siteID size owners slabs mult whereAt)
    (fun q z raw => taggedExpected_recovers N cell siteID edgeID portID state host slabs mult birthWidth owners supply
      number tags model z q raw)

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkSave

/-! # Private bank budget and static port headers at the second dense save -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Cover Epoch Epoch.Round PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D lev V E np : ℕ} {P K : Type} {bits : P → ℕ} (p saved : PlacedPack D P bits K (Cube D) lev)
variable (dir : Directory p V E) (names : Directory saved V E) (eq : saved = p.dense dir.cables)

include eq in
/-- Each represented static exterior port still has the same numeric row
and width on the actual saved named state. -/
theorem Ports.Reads.stored (ports : Ports np) (port : P ↪ Fin np) (hn : HEq names dir.dense)
    (h : ports.Reads p.pack.layout dir.sites port) : ports.Reads saved.pack.layout names.sites port := by
  subst saved
  cases eq_of_heq hn
  exact ⟨h.attach,h.size,h.hole⟩

/-- The same tile cap covers the transported true private programs. It
uses the public descriptors and separately charged private work in the
precise finite-port instance of the saved state. -/
theorem bankWithin_stored {fin fin' : Fintype P}
    (programs : @Site.Programs D P fin bits p.pack.layout) (ex : Bool) (bound : ℕ)
    (h : @RecordsWithin D lev P (Cube D) fin _ bits K p (@Site.Programs.bankFields D P fin bits _ programs) ex bound) :
    let installed := carryPrivatePrograms p saved dir.cables eq (fin' := fin') programs
    @RecordsWithin D lev P (Cube D) fin' _ bits K saved (@Site.Programs.bankFields D P fin' bits _ installed) ex bound := by
  cases Subsingleton.elim fin fin'
  subst saved
  intro installed t
  have sorted := @Names.localRecords_denseLayout D E P bits p.pack.layout dir.cables fin ex
    programs.bankFields.prior programs.bankFields.payload (fun v => productAddress lev (p.site v) = t)
  exact (congrArg (1+·) sorted).le.trans (h t)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkCompiledTree

/-! # The complete width-augmented tree on the selected machine's native histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords EnrichedOuter
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}

local notation "bounds" => boundaryShape S start
local notation "outer" => Boundary.Pins S start bounds w
local notation "aug" => (fun t => WithWidths (outer t) (Shape.sites (bounds t)) w)
local notation "sites" => (fun t j => Shape.sites (before S start t j))
local notation "edges" => (fun t j => Shape.edges (before S start t j))
local notation "inner" => (fun t j => WithWidths
  (S.source.StatePins S.last (S.high (offset S start t)) (sites t) (edges t) w j) (sites t j) w)
local notation "guesses" => Machine.Guess S start (fun _ _ => w)
local notation "admitted" => Admissible (Boundary.Good (S := S) (start := start) (bits := bits) (shape := bounds) (w := w) budget)

variable (C : Compiled bits deep budget cap w)

/-- The fixed batched subdivision and width-augmented source nodes on every active processor
rectangle. The outer return uses the minimizing frame of the same compilation. -/
structure WidthFrames (C : Compiled bits deep budget cap w) where
  /-- Subdivision frame that converts the width-augmented outer children to the inner leaf inputs. -/
  pre : ∀ t, t<T → Frame (Fin (fan S) × aug t) (Fin (fan S) × inner t 0)
  /-- Crossing-round circuits on the width-augmented inner states and their count pins. -/
  innerStep : ∀ t, t<T → Steps S.fanIn S.rounds (inner t) (Count S start t (fun _ => w))

variable {C} (frames : WidthFrames C)

/-- The native width-bearing outer circuit steps. Each step is one wrapped physical epoch. -/
noncomputable def WidthFrames.steps : Steps (fan S) T aug guesses :=
  fun t ht => (C.atLevel t ht).widthStep (frames.pre t ht) (frames.innerStep t ht)

variable (rows : ∀ t ht, (C.machine t ht).F.SiteRows) (number : e.Entry → ℕ)
    (invariant : ∀ t (a : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t), Site.Programs a.val.pack.layout → Prop)

/-- Local inner readback on the actual canonical word, and the numerical or placement
invariants needed by the succeeding subdivision. -/
def WidthFrames.InnerReads : Prop :=
  ∀ t (ht : t<T) (c : Fin (fan S) → admitted t) (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (y : Fin (fan S) → aug t → Bool),
    (∀ i, invariant t (c i) (old i) ∧ Boundary.WidthReads (c i).val (old i) (y i)) →
    ∀ q : (C.machine t ht).F.Hist ((C.machine t ht).run c).flat,
    let A := C.atLevel t ht
    let x := fun z : Fin (fan S) × aug t => y z.1 z.2
    invariant (t+1) (A.epoch.term c q) (A.epoch.privatePrograms (rows t ht) c old number q) ∧
    A.RootWidthReads (rows t ht) number c old q (A.widthRoot (frames.pre t ht) (frames.innerStep t ht) c q x)

private theorem transferChoice {α I : Type*} (program : α → Type*) (test : ∀ a : α, program a → I → Prop)
    {a b : ProfileSum α} (h : a=b) (p : ∀ q : b.Index, program (b.term q)) (z : b.Index → I)
    (ok : ∀ q, test (b.term q) (p q) (z q)) :
    ∀ q : a.Index, test (a.term q)
      ((Eq.mpr (congrArg (fun r : ProfileSum α => ∀ q : r.Index, program (r.term q)) h) p) q)
      (z (Equiv.cast (congrArg ProfileSum.Index h) q)) := by
  subst b; exact ok

variable {σ : Type} [Fintype σ] (base : Frame σ (Boundary.OuterWidthPins S start (boundaryShape S start) w 0)) (x : σ → Bool)
    (seed : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) 0) (old : Site.Programs seed.val.pack.layout)

/-- The output of the complete augmented circuit on each native packed histogram has
exact geometry and both named widths of its actual recursively installed programs. -/
theorem WidthFrames.pack_read (startRead : invariant 0 seed old ∧ Boundary.WidthReads seed.val old (base.eval x))
    (ok : frames.InnerReads rows number invariant) (n : ℕ) (hn : n ≤ T)
    (q : (packHistory seed C.machine.epoch n).Index) :
    Boundary.WidthReads ((packHistory seed C.machine.epoch n).term q).val
      (C.machine.historyPrivatePrograms rows number seed old n hn q)
      (output frames.steps n hn (repeatLeaf (fan S) base n) x (C.machine.packBits seed n hn q)) := by
  let read t (a : admitted t) (p : Site.Programs a.val.pack.layout) (y : aug t → Bool) :=
    invariant t a p ∧ Boundary.WidthReads a.val p y
  apply (C.machine.private_pack_output seed frames.steps rows number read base x old startRead ?_ n hn q).2
  intro t ht c programs y childRead
  let E := C.machine t ht
  let test (a : admitted (t+1)) (p : Site.Programs a.val.pack.layout) (g : guesses t → Bool) :=
    read (t+1) a p (fun j => (frames.steps t ht).eval (Sum.elim (fun z => y z.1 z.2) g) (.inl j))
  have hlocal (j : E.F.Hist (E.run c).flat) :
      test (E.term c j) (E.privatePrograms (rows t ht) c programs number j) ((E.run c).word E.room j) := by
    obtain ⟨inv,root⟩ := ok t ht c programs y childRead j
    exact ⟨inv,(C.atLevel t ht).widthStep_read (frames.pre t ht) (frames.innerStep t ht) (rows t ht) number c
      programs j (fun z => y z.1 z.2) (fun i => (childRead i).2) root⟩
  have he : C.machine.epoch t c = E.choice c := dite_eq_left ht
  exact transferChoice (fun a : admitted (t+1) => Site.Programs a.val.pack.layout) test he
    (E.privatePrograms (rows t ht) c programs number) ((E.run c).word E.room) hlocal

/-- In the flattened terminal network the same site directory indexes the work and complete
extent of the true terminal program at each host, and every vacant word is zero. -/
theorem WidthFrames.terminal_read
    (startRead : invariant 0 seed old ∧ Boundary.WidthReads seed.val old (base.eval x))
    (ok : frames.InnerReads rows number invariant) (q : (packHistory seed C.machine.epoch T).Index) :
    let a := ((packHistory seed C.machine.epoch T).term q).val
    let y := output frames.steps T le_rfl (repeatLeaf (fan S) base T) x (C.machine.packBits seed T le_rfl q)
    y ∘ Sum.inl = a.words ∧ ∀ b, WorkWords.Covers a.rows.flatten.site
      (fun v => let p := (C.machine.terminalPrivatePrograms rows number seed old q v).program
                if b then p.size else p.work) (assignedColumn b) y := by
  let h := frames.pack_read rows number invariant base x seed old startRead ok T le_rfl q
  exact ⟨h.geometry,h.covers⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnFragmentFields

/-! # Physical input shared by the two terminal interval directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open Crossing Inherited CellAddressCircuit Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport

/-- Cable and port pointers on both sides of exterior sewing, evaluated on one actual
Boolean assignment. The incidence counts bound every singleton prefix sum. -/
structure FieldReads {D s m n C d k w : ℕ} {A P σ : Type} [Fintype A] {bits : A → ℕ}
    (L : Network D A bits) (p : Params) (hp : p.Valid) (lane : P ↪ Σ a, Fin (bits a))
    {physical : PublicPort p.R p.processors p.literal p.link ≃ P} (hosts : BlockHosts (FineView.layout L lane) physical p.g)
    (siteID : L.Site ↪ Fin s) (edgeID : L.Edge ↪ Fin m) (portID : A ↪ Fin n)
    (F : Fields s m n C d k w σ) (name : ℕ → ℕ → ℕ) (present : Fin m → σ) (word : σ ⊕ Bool → Bool)
    (extent : L.Site → ℕ) : Prop where
  /-- The constant false input of the combined source. -/
  zero : word (.inr false) = false
  /-- Genuine physical pointers and widths before sewing. -/
  before : Views.EndpointData L F siteID edgeID portID (word ∘ Sum.inl)
  /-- Genuine physical pointers and widths after sewing. -/
  after : Views.EndpointData (finalLayout p hosts) (FieldExport.fields F p name) siteID (mergedEdges p hp edgeID)
    finProdFinEquiv.toEmbedding word
  /-- All original incidence ranges fit in the selected word width. -/
  oldRoom : ∀ v, incoming L v < 2^w
  /-- All final incidence ranges fit in the selected word width. -/
  newRoom : ∀ v, incoming (finalLayout p hosts) v < 2^w
  /-- The whole old private site extent occupies the retained prefix of its new staging bank. -/
  retained : ∀ v, ParseBatchSort.value ((word ∘ Sum.inl) ∘ F.auxWidth (siteID v)) = extent v
  /-- The full post-sewing extent fits the same word width. -/
  stagedRoom : ∀ v, extent v + incoming (finalLayout p hosts) v < 2^w
  /-- A retained physical cable occupies exactly its original stable row. -/
  occupied : ∀ i, word (.inl (present i)) = true ↔ i ∈ Set.range edgeID

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalCompiledNames

/-! # Original site selectors on the actual selected machine above the wired grid

The bottom input is the physical grouped seed. The selected geometry
compiler's own rectangular strides determine all retained port addresses.
The immutable private-site selectors and the numeric names of both ends
of each exterior cable are therefore fixed before the profile is supplied.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicCapacity
open BorderVNP.Epoch BorderVNP.Epoch.Round Packing Packing.DeckGrid TeamContraction
open Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts Diagonal.ExternalSew.RowTrace
open EnrichedOuter EnrichedOuter.Boundary TerminalCells
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n d copies w T : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (compiled : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) =>
      copies*inputBlockWidth r n (Fintype.card (Cube D)) d) deep budget cap w)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
    (words : Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Good budget 0 (seedState S G d order position copies table words))

local notation "tiles" => tileCount (Fintype.card (Cube D)) d
local notation "leaf" => (Subtype.mk (seedState S G d order position copies table words) good :
  Admissible (Good (S:=S) (start:=d+1) (shape:=boundaryShape S (d+1)) (w:=w)
    (bits:=fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => copies*inputBlockWidth r n (Fintype.card (Cube D)) d) budget) 0)
local notation "leaves" => repeatLeaf (fan S) leaf T
local notation "off" => flatOffset (compiledOffset S (d+1)) T

/-- On every true complete native histogram, the old-port pointer, original
private selector and sewn endpoint name are simultaneously the same physical
row. The immutable selectors only use public schedule data. -/
theorem compiled_grid_names (count : (fan S)^T*copies = R+1)
    (positive : 0<(boundaryShape S (d+1) T).sites)
    (q : (compiled.machine.system.histories T le_rfl leaves).Index) :
    let s := (state (S:=compiled.machine.system) T le_rfl leaves q).val
    let L := (flattenPack T s.pack).layout
    let h := attachedHosts G Fintype.card_pos count L
    (∀ z : Fin ((fan S)^T) × Fin tiles, off z.1+z.2.val = (s.rows.site (L.attach z)).val) ∧
    (∀ z : Fin ((fan S)^T) × Fin tiles, originalPins positive off (finProdFinEquiv z) = s.rows.site (L.attach z)) ∧
    ∀ (u : Fin (R+1)) i, i<tiles → attachedName off copies u.val i = (s.rows.site (h.host (u,i))).val := by
  intro s L h
  have ids (z : Fin ((fan S)^T) × Fin tiles) :
      (s.rows.site (L.attach z)).val = off z.1+z.2.val :=
    compiledRepeated_gridRow compiled leaf (seedState_rows S G d order position copies table words).1 T le_rfl q z
  exact ⟨fun z => (ids z).symm,fun z => originalPin_value positive off z _ (ids z).symm,
    attached_name G Fintype.card_pos count L s.rows.site off ids⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnProgramCharges

/-! # Charges of the actual private program after exterior wiring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Inherited InheritedBank CellSparse Crossing Shortening Diagonal.ExternalSew
open scoped Classical BigOperators

private theorem stage_blocks (s : Site) (n : ℕ) (runs : List Interval) :
    (stage s n runs).directory.blocks = s.directory.blocks := by
  change Directory.resolvedRows s.boxes (stage s n runs).rows = Directory.resolvedRows s.boxes s.rows
  have none : Directory.resolvedRows s.boxes (runs.map (Interval.record s)) = [] := by
    apply Directory.resolvedRows_wires
    intro r hr id base count step
    obtain ⟨run,_,rfl⟩ := List.mem_map.mp hr
    cases h : run.source <;> simp [Interval.record,h]
  rw [stage_rows,Directory.resolvedRows_append,none,List.append_nil]

private theorem recordWords (s : Site) (runs : List Interval) :
    ((runs.map (Interval.record s)).flatMap Packet.record).length ≤ 9*runs.length := by
  induction runs with
  | nil => simp
  | cons run tail ih =>
    simp only [List.map_cons,List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have n : (Packet.record (Interval.record s run)).length ≤ 9 := by
      cases h : run.source with
      | none => rw [Interval.record,h]; exact (by decide : 6 ≤ 9)
      | some j => rw [Interval.record,h]; exact le_rfl
    omega

private theorem recordGuards (s : Site) (runs : List Interval) :
    ((runs.map (Interval.record s)).map Record.guardMassBound).sum = 1024*runs.length := by
  induction runs with
  | nil => rfl
  | cons run tail ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,ih]
    cases h : run.source <;> simp [Interval.record,h,Record.guardMassBound,Nat.add_comm]

/-- Sewing adds only a bounded-size zero or equality guard per actual run;
the repeated tables and the number of factor observations stay on their original site. -/
theorem stage_charges (s : Site) (n : ℕ) (runs : List Interval) :
    (stage s n runs).staticNodes ≤ s.staticNodes+1034*runs.length ∧
      (stage s n runs).expandedLoad=s.expandedLoad+s.incoming := by
  constructor
  · have words := recordWords s runs
    simp only [Site.staticNodes,stage_blocks,stage_rows,Directory.recordNodes,Packet.fieldList,
      List.length_cons,List.flatMap_append,List.length_append,List.length_map,List.map_append,List.sum_append,
      recordGuards]
    change _ ≤ _ at words
    change _+_+_+_+_ ≤ _+1034*_
    simp only [stage]
    omega
  · simp only [Site.expandedLoad,Directory.visitCount,stage_blocks]
    change s.work+s.incoming+_=_
    omega

/-- Every emitted original-to-sewn interval owns a distinct final source lane. -/
theorem intervals_count_le {old new : ℕ} (read : Fin old → Option (Fin new)) :
    (intervals read).length ≤ old := by
  unfold intervals
  simp only [List.length_map,Finset.length_sort]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

variable {D ae ap be bp : ℕ} {A P U Free Cable : Type}
    [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (progs : Site.Programs N)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "read₀" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port

/-- The private program charges that arrive on this network's real sewn
vertex, including the zero-clamped exterior intervals. -/
theorem sewnPrograms_charges (v : N.Site) :
    let result := sewnPrograms N lane B gw freeLane owner aligned oldEdge oldPort edge port progs v
    result.program.staticNodes ≤ (progs v).program.staticNodes+1034*(incoming N v) ∧
      result.program.expandedLoad=(progs v).program.expandedLoad+incoming N v := by
  intro result
  let s := progs v
  let read := read₀ v ∘ Fin.cast s.size
  have bounds := stage_charges s.program (incoming out v) (intervals read)
  have count := intervals_count_le read
  refine ⟨bounds.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (count.trans_eq s.size)) _),?_⟩
  exact bounds.2.trans (congrArg (s.program.expandedLoad+·) s.size)

open Finset


/-- Count all the public row words and the private visits of the full staged
directory in a region, using the predecessor's true incidence widths. -/
theorem sewnPrograms_region (test : N.Site → Prop) :
    let result := sewnPrograms N lane B gw freeLane owner aligned oldEdge oldPort edge port progs
    localRecords out true result.fullFields.prior result.fullFields.payload test ≤
      localRecords out true progs.fullFields.prior progs.fullFields.payload test +
        1035*testedWidth (incoming N) test := by
  intro result
  have hs : testedWidth (fun v => boxCost true (result v).program.staticNodes (result v).program.expandedLoad) test ≤
      testedWidth (fun v => boxCost true (progs v).program.staticNodes (progs v).program.expandedLoad) test +
      1035*testedWidth (incoming N) test := by
    unfold testedWidth
    rw [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro v _
    by_cases hv : test v
    · simp only [ite_eq_left hv,boxCost,recordCost,ite_true]
      have b := sewnPrograms_charges N lane B gw freeLane owner aligned oldEdge oldPort edge port progs v
      change (result v).program.staticNodes ≤ _ ∧ (result v).program.expandedLoad = _ at b
      omega
    · simp [hv]
  unfold localRecords
  rw [show ∀ a b c d extra : ℕ, a+b+c+d+extra = a+extra+b+c+d by intros; omega]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hs _) _) _

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalBottomBundlePowerRead

/-! # The individual power flag in a surviving bottom bundle

Each retained tile can have its own reconstructed endpoint words. The selected
copy reads its own cable slice and its numbered grouped exterior lane. A
passing product has all its constituent copies present.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Packing
open scoped Classical

variable {D exp copies : ℕ} {Team Param Gadget P A H : Type}
  [Fintype Team] [Fintype Param]
  {N : Network D P (fun _ => 1)} (width : A → ℕ) (lane : P ↪ Σ a, Fin (width a)) (owner : A → N.Site)

/-- The actual local copy slice, including the grouped port bit at its concrete address. -/
def PowerInput.groupedCopy (i : Fin copies) (x : PowerInput (N.groupedRepeat width owner copies)) : PowerInput N :=
  ⟨fun e => Profile.blocks (x.edges e) i,fun p _ => let a := Network.repeatLane width lane copies (i,p); x.ports a.1 a.2⟩

variable (aligned : ∀ p, owner (lane p).1 = N.attach p) (t : H → Tracked Team Param Gadget exp N)
  (z : Fin copies → H) (w : PowerSlot (Fin copies × Team) Param exp)
  (x : PowerInput (N.groupedRepeat width owner copies))

/-- The grouped product uses the chosen copy's power word exactly when every copy
in this retained site passes. -/
theorem Tracked.groupedCopies_power_read (live : ∀ i, N.read (t (z i)).tags (x.groupedCopy width lane owner i).edges
    (x.groupedCopy width lane owner i).ports ((t (z w.1.1)).words.site (w.1.2,w.2)) ≠ 0) :
    (Tracked.groupedCopies width lane owner aligned t z).powerRead w x =
    (t (z w.1.1)).powerRead (w.1.2,w.2) (x.groupedCopy width lane owner w.1.1) := by
  let v := (t (z w.1.1)).words.site (w.1.2,w.2)
  let parts := fun i : Fin copies => N.read (t (z i)).tags (x.groupedCopy width lane owner i).edges
    (x.groupedCopy width lane owner i).ports v
  have pass : (∏ i, parts i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => live i
  change (if (∏ i, parts i) = 0 then false else _) = _
  rw [ite_eq_right pass]
  rfl

/-- Read the original hidden table through the equality identifying its routed
fine network with the fixed public bottom directory. -/
theorem Tracked.castLayout_power_read {bits : P → ℕ} {L M : Network D P bits} (h : L = M)
    (s : Tracked Team Param Gadget exp L) (slot : PowerSlot Team Param exp) (a : PowerInput M) :
    (s.castLayout h).powerRead slot a = s.powerRead slot (Eq.mpr (congrArg PowerInput h) a) := by
  subst M
  rfl

/-- Arbitrary other copies read their tag at the chosen copy's site across
the same genuine layout equality. -/
theorem Tracked.castLayout_copy_tag {bits : P → ℕ} {L M : Network D P bits} (h : L = M)
    (s other : Tracked Team Param Gadget exp L) (slot : PowerSlot Team Param exp) (a : PowerInput M) :
    M.read (other.castLayout h).tags a.edges a.ports ((s.castLayout h).words.site slot) =
      L.read other.tags (Eq.mpr (congrArg PowerInput h) a).edges (Eq.mpr (congrArg PowerInput h) a).ports (s.words.site slot) := by
  subst M
  rfl

end Diagonal.CellEntries

namespace Packing.DeckGrid.WiredWitness

set_option maxHeartbeats 1600000

open Crossing Diagonal.CellEntries Cover TeamContraction ParseBatch ParseBatchVerifier
open Prewire Diagonal.ExternalSew.GridHosts VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g D q depth : ℕ} {Edge Gadget : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {state : Fin g}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {copies : ℕ} (z : Fin copies → W.Hidden position)

private abbrev width (g : ℕ) := fun _ : Fin g => blockWidth (r*n) g
private noncomputable abbrev top :=
  (wiredGrid G q depth order position).groupedRepeat (width (r := r) (n := n) (Fintype.card (Fin q → Deck (depth+2)))) order copies

/-- Slice one retained public tile and transport its true wires/ports back
onto the routed fine network of this witness. -/
noncomputable def seedCopyInput (a : PowerInput (top (G := G) position (copies := copies) (order := order))) (i : Fin copies) :
    PowerInput (W.seedGrid position) :=
  Eq.mpr (congrArg PowerInput (W.seedGrid_eq position)) (a.groupedCopy _ (wiredLane G _ Fintype.card_pos) order i)

/-- At a passing original tile, its actual grouped copy's power slot is exactly
the fine verifier's selected bit on the reconstructed cable and exterior lanes. -/
theorem bundle_power_read (w : PowerSlot (Fin copies × Unit) (GrammarLabel (Fin n × Bool) (Fin g) n)
      (Nat.clog 2 (r*(2*d.val+1)+1))) (a : PowerInput (top (G := G) position (copies := copies) (order := order)))
    (live : ∀ i, (W.seedGrid position).read (W.seedTags (Gadget := Gadget) position (z i))
      (W.seedCopyInput position a i).edges (W.seedCopyInput position a i).ports
      ((W.seedWords (Gadget := Gadget) position (z w.1.1)).site (w.1.2,w.2)) ≠ 0) :
    (W.bundle (Gadget := Gadget) position copies z).powerRead w a =
      (W.seedGrid position).read (W.seedWords (Gadget := Gadget) position (z w.1.1)).selected
        (W.seedCopyInput position a w.1.1).edges (W.seedCopyInput position a w.1.1).ports
        ((W.seedWords (Gadget := Gadget) position (z w.1.1)).site (w.1.2,w.2)) (w.1.2,w.2) := by
  let base (i : Fin copies) := (⟨W.seedTags (Gadget := Gadget) position (z i),W.seedWords position (z i)⟩ :
    Tracked Unit _ Gadget _ (W.seedGrid position))
  let read (i : Fin copies) : PowerInput (wiredGrid G q depth order position) :=
    PowerInput.groupedCopy (N := wiredGrid G q depth order position) _ (wiredLane G (Fintype.card (Fin q → Deck (depth+2))) Fintype.card_pos) order i a
  let original := W.seedGrid_eq position
  have alive (i : Fin copies) : (wiredGrid G q depth order position).read (W.seed (Gadget := Gadget) position (z i)).tags
      (read i).edges (read i).ports ((W.seed (Gadget := Gadget) position (z w.1.1)).words.site (w.1.2,w.2)) ≠ 0 := by
    intro fail
    exact live i ((Tracked.castLayout_copy_tag original (base w.1.1) (base i) (w.1.2,w.2) (read i)).symm.trans fail)
  let l := wiredLane G (Fintype.card (Fin q → Deck (depth+2))) Fintype.card_pos
  have h := Tracked.groupedCopies_power_read (N := wiredGrid G q depth order position)
    (width (r := r) (n := n) (Fintype.card (Fin q → Deck (depth+2)))) l order (wired_aligned G q depth order position)
    (W.seed (Gadget := Gadget) position) z w a alive
  exact h.trans (Tracked.castLayout_power_read original (base w.1.1) (w.1.2,w.2) (read w.1.1))


end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end
