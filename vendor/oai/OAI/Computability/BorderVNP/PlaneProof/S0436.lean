module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0429B
public import OAI.Computability.BorderVNP.PlaneProof.S0415B
public import OAI.Computability.BorderVNP.PlaneProof.S0426B
public import OAI.Computability.BorderVNP.PlaneProof.S0407
public import OAI.Computability.BorderVNP.PlaneProof.S0359
public import OAI.Computability.BorderVNP.PlaneProof.S0392
public import OAI.Computability.BorderVNP.PlaneProof.S0429
public import OAI.Computability.BorderVNP.PlaneProof.S0410B
public import OAI.Computability.BorderVNP.PlaneProof.S0430B
public import OAI.Computability.BorderVNP.PlaneProof.S0381

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsSources

/-! # Physical sources of finite cell packets after report guessing and task placement

The supplied boundary bits arrive before the report pass. The report code appends
its guesses at the canonical offset. The typed task builder publishes the argument
row and preserves the combined bank, original geometry and zero supplement counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket RoutingISA.CellPacket.Supplement
open CellSparse CellSparse.Packet TeamRAM

variable {Site : Type} {w : ℕ}

/-- Physical readback of the whole argument's supplied bank, including the
boundary delivered before the guess pass and the subsequently appended bits. -/
theorem source_after_tasks (l : Layout) (b : TypedTaskBuilder.Layout) (early late : List Row)
    (r : Row) (supplied : List Bool) (initial after : Memory w)
    (published : readings after=b.published (image l (early++r::late) (readings initial)))
    (width : r.canonical=supplied.length) (incoming : CompactWrite.Source initial r.base supplied)
    (sep : r.Separated l) (apart : ∀ z ∈ late, ∀ a, ¬ r.Outside l a → z.Outside l a)
    (incomingApart : ∀ i < supplied.length, ∀ z ∈ early++r::late, z.Outside l (r.base+i))
    (taskApart : ∀ i < (supplied++r.bits).length, ¬ b.outputAt (r.base+i)) :
    CompactWrite.Source after r.base (supplied++r.bits) := by
  intro i hi
  change readings after (r.base+i)=_
  rw [published,Batch.task_published_outside _ _ _ (taskApart i hi)]
  by_cases left : i < supplied.length
  · rw [List.getElem_append_left left,image_outside _ _ _ (incomingApart i left)]
    exact incoming i left
  · have len : i-supplied.length < r.bits.length := by rw [List.length_append] at hi; omega
    have right : supplied.length ≤ i := by omega
    rw [List.getElem_append_right right]
    have get := (final_readback l early late r (readings initial) sep apart).2.2.2 ⟨i-supplied.length,len⟩
    simpa only [Row.start,width,Fin.getElem_fin,show r.base+supplied.length+(i-supplied.length)=r.base+i by omega] using get

/-- The true bit width and the two zero private sidecar counters survive
publication of the compact seven-word task directory. -/
theorem counters_after_tasks (l : Layout) (b : TypedTaskBuilder.Layout) (early late : List Row)
    (r : Row) (initial after : Memory w)
    (published : readings after=b.published (image l (early++r::late) (readings initial)))
    (sep : r.Separated l) (apart : ∀ z ∈ late, ∀ a, ¬ r.Outside l a → z.Outside l a)
    (taskApart : ∀ a ∈ [l.tails+r.number,l.counters+2*r.number,l.counters+2*r.number+1], ¬ b.outputAt a) :
    readings after (l.tails+r.number)=r.bits.length ∧ readings after (l.counters+2*r.number)=0 ∧
      readings after (l.counters+2*r.number+1)=0 := by
  have eq (a : ℕ) (h : a ∈ [l.tails+r.number,l.counters+2*r.number,l.counters+2*r.number+1]) :
      readings after a=image l (early++r::late) (readings initial) a := by
    rw [published,Batch.task_published_outside _ _ _ (taskApart _ h)]
  have h := final_readback l early late r (readings initial) sep apart
  exact ⟨(eq _ (by simp)).trans h.1,(eq _ (by simp)).trans h.2.1,(eq _ (by simp)).trans h.2.2.1⟩

/-- Static source words of this owned cell, excluding its subsequently guessed
bits, the runtime counter words, and the task builder's output row. -/
def staticAt (o : Batch.Owned Site) (controls i a : ℕ) : Prop :=
  (controls+4*i ≤ a ∧ a < controls+4*i+4) ∨ a=o.layout.tail+1 ∨ a=o.layout.tail+2 ∨
  (o.placed.descriptorBase ≤ a ∧ a < o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length) ∨
  (∃ c ∈ prefixChunks o.placed, c.base ≤ a ∧ a < c.endSource) ∨
  (o.geometry ≤ a ∧ a < o.geometry+(fieldList record o.placed.rows++fieldList vector o.placed.reports).length)

/-- Geometry controls, public record list and previously delivered private boxes
present before the report pass and the seven-word task producer. -/
structure Static (o : Batch.Owned Site) (controls i : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Four words selecting supplemental source, counter, merged count and report field count. -/
  controlsAt : WordsAt m (controls+4*i) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords]
  /-- Geometry word addressed by the initial tail descriptor. -/
  tailBase : m (o.layout.tail+1)=o.geometry
  /-- Word count of the public rows and field-report metadata. -/
  tailLength : m (o.layout.tail+2)=1+(o.placed.rows.flatMap record).length+o.layout.reportWords
  /-- Public descriptors for the original private and public source chunks. -/
  descriptors : WordsAt m o.placed.descriptorBase (CellPacket.descriptors (prefixChunks o.placed))
  /-- Actual length-delimited box and natural-word contents referenced by the descriptors. -/
  boxes : ∀ c ∈ prefixChunks o.placed, c.Stored m
  /-- Public immutable sparse record and bit-major report-address lists. -/
  geometry : WordsAt m o.geometry (fieldList record o.placed.rows++fieldList vector o.placed.reports)

/-- The preparer establishes the complete pre-splice source certificate for
one genuinely owned finite cell. The old geometry supplies only immutable
fields. The seven-word task row, zero counts and scalar bits are obtained
from the two native stages' physical memory images. -/
theorem initial_after_tasks (l : Layout) (b : TypedTaskBuilder.Layout) (early late : List Row)
    (r : Row) (o : Batch.Owned Site) (controls i : ℕ) (supplied : List Bool) (initial after : Memory w)
    (published : readings after=b.published (image l (early++r::late) (readings initial)))
    (room : b.Room (image l (early++r::late) (readings initial)) w)
    (rank : i < b.before (image l (early++r::late) (readings initial)) b.cells)
    (task : let mem := image l (early++r::late) (readings initial)
      b.row mem (TypedTaskBuilder.globalCell b mem i)=TypedTaskBuilder.parameters o.typed)
    (old : Static o controls i (readings initial)) (clear : ∀ a, staticAt o controls i a →
      (∀ z ∈ early++r::late, z.Outside l a) ∧ ¬ b.outputAt a)
    (empty : o.extra=[]) (counter : o.layout.counters=l.counters+2*r.number)
    (report : o.layout.reportWords=(fieldList vector o.placed.reports).length)
    (prefixEnd : o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length=o.layout.tail)
    (mergeRoom : Batch.Room o.cell w) (typedRoom : o.typed.callRow+2 < 2^w ∧ o.typed.cell.Room w)
    (separateCount : o.layout.merged < o.layout.tail ∨ o.layout.tail+12 ≤ o.layout.merged)
    (start : o.placed.externalBase=r.base) (external : o.placed.external=supplied++r.bits)
    (width : r.canonical=supplied.length) (incoming : CompactWrite.Source initial r.base supplied)
    (sep : r.Separated l) (apart : ∀ z ∈ late, ∀ a, ¬ r.Outside l a → z.Outside l a)
    (incomingApart : ∀ j < supplied.length, ∀ z ∈ early++r::late, z.Outside l (r.base+j))
    (bank : ∀ j < (supplied++r.bits).length, ¬ b.outputAt (r.base+j))
    (countersApart : ∀ a ∈ [l.tails+r.number,l.counters+2*r.number,l.counters+2*r.number+1], ¬ b.outputAt a) :
    Batch.Initial o b.tasks controls i after := by
  have keep (a : ℕ) (ha : staticAt o controls i a) : readings after a=readings initial a := by
    rw [published,Batch.task_published_outside _ _ _ (clear a ha).2,image_outside _ _ _ (clear a ha).1]
  have counts := counters_after_tasks l b early late r initial after published sep apart countersApart
  refine ⟨TypedTaskBuilder.stored_parameters b _ room after published rank o.typed task,?_,
    (keep _ (.inr (.inl rfl))).trans old.tailBase,(keep _ (.inr (.inr (.inl rfl)))).trans old.tailLength,
    by simpa [empty,counter] using counts.2.1,by simpa [empty,counter] using counts.2.2,
    report,prefixEnd,?_,mergeRoom,typedRoom,separateCount⟩
  · intro j
    rw [keep _ (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left j.isLt _⟩)]
    exact old.controlsAt j
  · refine ⟨?_,?_,?_,?_,?_⟩
    · intro j
      rw [keep _ (.inr (.inr (.inr (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left j.isLt _⟩))))]
      exact old.descriptors j
    · intro c hc
      exact (old.boxes c hc).congr (fun a lo hi => keep a (.inr (.inr (.inr (.inr (.inl ⟨c,hc,lo,hi⟩))))))
    · intro j
      rw [keep _ (.inr (.inr (.inr (.inr (.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left j.isLt _⟩)))))]
      exact old.geometry j
    · rw [empty]; intro j; exact Fin.elim0 j
    · rw [start,external]
      exact source_after_tasks l b early late r supplied initial after published width incoming sep apart incomingApart bank

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNodeEnumeration

/-! # Changing the enumeration used by the physical frozen writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Node

open Crossing Shortening Shortening.SeedIntervals StaticRows DirectoryCircuit CellAddressCircuit VPVNP.VerifierNetwork
open scoped Classical

variable {D m n s old np C C' d d' k k' w : ℕ} [NeZero D] {K : Type*} [Field K]
    {e : PaidIdentity K D m} {first : Fin D × Bool} {hm : 0 < m}
    {A : Type} {left right : Fintype A} {seed : A ↪ Fin n}
    {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] {S : Schema R B}
    {carried : Frame σ (Pins R B d')} {oldF : Fields s old np C d k w σ}
    {newF : Fields (siteCapacity e s n) (edgeCapacity e old n) np C' d' k' w σ}
    {cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)}
    {work extent : Fin s → Fin w → σ} {before : Fin old → σ} {used : Fin np → Bool}
    {after : Fin (edgeCapacity e old n) → σ} {x : σ → Bool} {V : Type*} {key : V ↪ ℕ} {states : V → Site}

/-- A count frame at the specified seed enumeration. Its wires keep their original names. -/
abbrev CountFrame {A σ : Type*} [Fintype σ] (f : Fintype A) (j w : ℕ) : Type _ := by
  letI := f
  exact Frame σ (A × Option (Fin j) × Fin w)

/-- The numerical rows and chronological order of the native node agree
when the same count gates are viewed with either seed enumeration. -/
theorem image_enumeration {l : CountFrame (σ := σ) left e.count w} {r : CountFrame (σ := σ) right e.count w}
    (counts : HEq l r)
    (image : letI := left
      (schema e first (A := A) S old np w).Image
        ((frame e first hm seed carried oldF newF cut l work extent before used after).eval x) key states) :
    letI := right
    (schema e first (A := A) S old np w).Image
      ((frame e first hm seed carried oldF newF cut r work extent before used after).eval x) key states := by
  have same : left = right := Subsingleton.elim _ _
  subst right
  cases counts
  exact image

end Packing.Inherited.FrozenTape.Node

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNamedInstall

/-! # Installing the emitted shortening-node tape on the exact saved site programs

The site and cable assignments come from one seed enumeration on the actual
named program. The second dense cable sort carries the complete row image
to that program's attained successor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows DirectoryCircuit
open Shortening.CombiningStep PackedHistoryCircuit.Normalized
open scoped Classical

variable {D m : ℕ} [NeZero D] {K P A : Type} [Field K] [Fintype P] [Fintype A]
    {bits : P → ℕ} (e : PaidIdentity K D m) (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {s s' n n' old np d : ℕ} (site : (output e p bin perm positive first q).layout.Site ↪ Fin s)
    (site' : (output e p bin perm positive first q).layout.Site ↪ Fin s')
    (edge : (output e p bin perm positive first q).layout.Edge ↪ Fin n)
    (edge' : (output e p bin perm positive first q).layout.Edge ↪ Fin n')
    (original : p.layout.Edge ↪ Fin old) (port : P ↪ Fin np) (seedName : A → ℕ) (position : e.Entry → ℕ)
    (state : p.layout.Site → Site) {R B : Type*} (S : Schema R B) (x : Pins R B d → Bool)

/-- Equality of numeric names and of their public capacities transports every
row and each site's program across the two physical rectangle casts. -/
theorem round_image_cast (hs : s = s') (hn : n = n') (vs : ∀ v,(site v).val=(site' v).val)
    (ve : ∀ z,(edge z).val=(edge' z).val)
    (h : S.Image x (site.trans Fin.valEmbedding)
      (roundSites e p bin perm positive first q seedName position site edge port state
        (fun v => Layer.orderedCuts p original port v e bin perm seedName positive first q edge))) :
    S.Image x (site'.trans Fin.valEmbedding)
      (roundSites e p bin perm positive first q seedName position site' edge' port state
        (fun v => Layer.orderedCuts p original port v e bin perm seedName positive first q edge')) := by
  subst s'; subst n'
  have siteEq : site = site' := DFunLike.ext _ _ fun v => Fin.ext (vs v)
  have edgeEq : edge = edge' := DFunLike.ext _ _ fun z => Fin.ext (ve z)
  simpa only [siteEq,edgeEq] using h

end Packing.Inherited.FrozenTape

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.StaticRows
open Epoch Epoch.Round Shortening.CombiningStep Packing.DirectoryCircuit Packing Packing.Inherited Packing.Inherited.FrozenTape
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (port : P ↪ Fin np)
    (names : ∀ i : Fin b, Shortening.PublicDenseReceipt.Seed (path.pattern i).bins (path.asPath.depth last high (i.val+1)) → ℕ)
    (position : e.Entry → ℕ) (old : ∀ j, Site.Programs (c j).val.placed.pack.layout)
    {R B : Type*} (S : Schema R B) {d : ℕ} (out : FrozenTape.Pins R B d → Bool)

local notation3 "st" => r.program.stage i c
local notation3 "dir" => r.directory i c q
local notation3 "seed" => (r.directorySeed i).toEmbedding
local notation3 "source" => raw (fun j => (c j).val.placed)
local notation3 "priorID" => CutCircuit.denseRows (source).layout (st).slot
local notation3 "port₁" => Parallel.nestedPorts k port (i.val+1)
local notation3 "site₁" => siteRows e (st).input (parallelName fun j => (c j).val.names.sites) seed
local notation3 (prettyPrint := false) "edge₁" => outputRows e (st).input (st).label (st).perm (st).orient (0,false) q priorID seed

set_option backward.isDefEq.respectTransparency false in
/-- On the attained histogram, the concrete node image is the full image of the
actual saved private programs. This uses both real directory-number equations
from the same seed choice, and the named run's exact second dense sort. -/
theorem installed_tape
    (sRect : V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card (Shortening.PublicDenseReceipt.Seed
      (path.pattern i).bins (path.asPath.depth last high (i.val+1)))))
    (eRect : E (i.val+1) = edgeCapacity e (k*E i.val) (Fintype.card (Shortening.PublicDenseReceipt.Seed
      (path.pattern i).bins (path.asPath.depth last high (i.val+1)))))
    (himg : S.Image out ((site₁).trans Fin.valEmbedding)
      (roundSites e (st).input (st).label (st).perm (st).orient (0,false) q (names i) position site₁ edge₁ port₁
        (fun z => (old z.1 z.2).program)
        (fun v => Layer.orderedCuts (st).input priorID port₁ v e (st).label (st).perm (names i) (st).orient (0,false) q edge₁))) :
    S.Image out ((r.program.advance i c q).val.names.sites.trans Fin.valEmbedding)
      (fun v => (r.program.savePrivatePrograms r.saveNames (r.privateSiteRows port names) position i c q old v).program) := by
  have physical := r.directorySeed_spec i c q
  have rowCount : (st).rowCount = k*E i.val := (r.installed i c).capacity
  have he : edgeCapacity e (st).rowCount (Fintype.card (Shortening.PublicDenseReceipt.Seed
      (path.pattern i).bins (path.asPath.depth last high (i.val+1)))) = E (i.val+1) := by rw [rowCount]; exact eRect.symm
  have saved := FrozenTape.round_image_cast e (st).input (st).label (st).perm (st).orient (0,false) q site₁
    (dir).sites edge₁ (dir).cables priorID port₁ (names i) position (fun z => (old z.1 z.2).program) S out
    sRect.symm he (fun v => (physical.1 v).symm) (fun z => (physical.2 z).symm) himg
  let programs := (st).privatePrograms e q old (dir).sites (dir).cables port₁ (names i) position
  have actual : S.Image out ((dir).sites.trans Fin.valEmbedding) (fun v => (programs v).program) := by
    have same := funext ((st).privatePrograms_program e q old (dir).sites (dir).cables port₁ (names i) position)
    rw [show (fun v => (programs v).program) = _ from same]
    exact saved
  exact FrozenTape.dense_image S ((st).result e q) (r.program.advance i c q).val.placed dir
    (r.program.advance i c q).val.names (r.stored i c q) (r.saved_names i c q) programs out actual

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkOuterPorts

/-! # Preserving a grouped exterior-port directory through the minimizing return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000

variable {D m np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (q : A.epoch.F.Hist (A.epoch.run c).flat)
    (p : WorkWords.Ports np) (ports : Port S.fanIn (Port (fan S) P t) S.rounds ↪ Fin np)

local notation3 (prettyPrint := false) "R" => A.returned c
local notation3 (prettyPrint := false) "root" => (R).run.root q

/-- The grouped width and attachment directory of the final named inner state is the
directory of the flattened outer state, with the ports enumerated by their original leaves. -/
theorem widthReturn_ports
    (read : p.Reads (root).val.placed.pack.layout (root).val.names.sites ports) :
    p.Reads (A.epoch.term c q).val.pack.layout (A.epoch.term c q).val.rows.site (Flat.portRows S.rounds ports) := by
  have flat := p.flatten (root).val.placed.pack (root).val.names.sites ports read
  refine ⟨fun z => ?_,flat.size,flat.hole⟩
  exact (flat.attach z).trans ((R).rows_attach q z).symm

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankTerminalSiteCaps

/-! # The three terminal compiler bounds from a selected machine's bottom programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing Inherited PhysicalEpochs EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : SiteSchedule e} {start T : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {w np : ℕ} (C : Compiled bits deep budget cap w) (leaf : P ↪ Fin np)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ) (bottom : Admissible
      (Boundary.Good (S := S) (start := start) (bits := bits) (shape := boundaryShape S start) (w := w) budget) 0)
    (base : Site.Programs bottom.val.pack.layout)

/-- The selected terminal compiler has a small public load, a separate full stored
load and a local scalar limit on every actual site. -/
theorem Compiled.terminalCompilerCaps (hm : 0 < m) (Bpub Bfull U₀ : ℕ)
    (pub : SiteCap bottom.val.route base.bankFields false Bpub)
    (full : SiteCap bottom.val.route base.fullFields true Bfull)
    (scalar : ∀ v, let s := (base v).program
      s.ScalarBound (max U₀ (max 1 s.size))) (q : (packHistory bottom C.machine.epoch T).Index)
    (code : (Cube D → Deck (depth S start T+1)) ↪ ℕ) (c : ℕ) :
    let state := ((packHistory bottom C.machine.epoch T).term q).val
    let N := (flattenPack T state.pack).layout
    let pr := C.machine.terminalPrivatePrograms (C.privateSiteRows leaf seeds) number bottom base q
    let owner := fun v => code (reduceMove (depth S start T) (state.route.origin v))
    let L := S.publicProgramFactor^T*Bfull
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    1+FinalCell.publicLoad N owner (fun v => (pr v).program) c ≤ S.publicProgramFactor^T*Bpub ∧
    (∀ ex, 1+localRecords N ex (fun v => (pr v).program.staticNodes) (fun v => (pr v).program.expandedLoad)
      (fun v => owner v=c) ≤ L) ∧
    ∀ v, (pr v).program.ScalarBound (max U₀ (coeff*(L+1))) := by
  intro state N pr owner L coeff
  have expanded : SiteCap bottom.val.route base.bankFields true Bfull := by
    intro tile
    have fit := bankRecords_le bottom.val.pack.layout base base.fullFields true (fun v => ⟨(base v).program.publicNodes_le_staticNodes,le_rfl⟩)
      (fun v => reduceMove (depth S start 0) (bottom.val.route.origin v) = tile)
    exact (Nat.add_le_add_left fit 1).trans (full tile)
  exact ⟨C.machine.terminalPrivatePrograms_publicLoad (C.privateSiteRows leaf seeds) number bottom base Bpub pub q code c,
    fun ex => C.machine.terminalPrivatePrograms_fullLoad (C.privateSiteRows leaf seeds) number bottom base Bfull full q code c ex,
    C.terminalPrivatePrograms_localScalars_of_extent leaf seeds number bottom base hm Bfull U₀ expanded scalar q⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedScheduledSparseCell

/-! # A scheduled physical private call at a genuine owner-sorted cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Filter Crossing Shortening CellSparse CellAddresses InheritedBank TeamScales BottomReports
open RoutingISA RoutingISA.CompactMachine RoutingISA.TypedBatch VPVNP.BurstRAM
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0343 (load)

/-- The private budget in the common selected stretch schedule applies to the
actual supplemented cell. Its inputs are the inherited loads, physical sparse
field, and genuine original bundle rows at that length. -/
theorem scheduled_sparse_cell {order r M E w Z high T H B j R k : ℕ}
    (scheduled : Diagonal.SparseCellBudgetAt 3076 T (B+10) (j+1) H R k order r)
    (hn : 1 ≤ order) (hr : 1 ≤ r) (hH : 9 ≤ H) (hM : M ≤ TeamScales.width order (1/5))
    (hE : E ≤ TeamScales.width order (1/4)) (hw : 0<w) (hwn : w≤order)
    (hhigh : high.size+1 ≤ B*(logWidth r order+1)^j) (hz : 3*M+Z ≤ 4*(M+E+1)^3)
    {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
    (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ)
    (field : SparseExterior.Field)
    (howner : ∀ v, owner (siteID v)=cell v) (hin : ∀ v, (state v).incoming=incoming N v)
    (hschema : ∀ v, (state v).Schema) (hpub : load N cell state c false ≤ M) (hexp : load N cell state c true ≤ M)
    (hg : gadgets ≤ M+1) (hd : digits ≤ M+1) (hdigits : digits ≤ R*(logWidth r order+1)^k)
    (hord : SparseExterior.Ordered field.width 0 field.spans) (hpos : ∀ span ∈ field.spans, 0 < span.bits.length)
    (hscalar : ∀ v ∈ sites siteID owner c, (state v).ScalarBound Z)
    (hrows : ∀ v ∈ sites siteID owner c, (state v).RowBound H) (htables : ∀ v, (state v).TableBound T)
    (hfactors : ∀ v, (state v).SplitFields (4*(M+E+1)^3) high)
    (bundles : List Bundle) (hsum : (bundles.map (fun x => count x.factors)).sum+bundles.length ≤ 2*(M+1))
    (supplied : field.width = suppliedSize N cell c) (tail : field.tail.length = gadgets*digits+(bundles.map Bundle.useBits).sum)
    (extent : field.width+field.tail.length ≤ E) (hboxes : ∀ x ∈ bundles,
      count x.factors ≤ x.header.cap ∧ x.header.copies ≤ 4*(M+E+1)^3 ∧ x.header.boxBase+x.header.orig+x.header.cap ≤ 4*(M+E+1)^3) :
    let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits field.values)
      (supplements (countBase N cell state c+gadgets*digits) bundles)
    let words := CompactFrame.pack w (Packet.input input.directory input.privateWires field.bytes)
    words.length ≤ TeamScales.width order (1/2) ∧ SparseExterior.clock w input.directory input.privateWires field ≤ order^25 ∧
      ∑ o ∈ choices SparseExterior.driver order words, o.2.value = input.weight := by
  let extra := supplements (countBase N cell state c+gadgets*digits) bundles
  let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits field.values) extra
  have total : suppliedSize N cell c + gadgets*digits + (bundles.map Bundle.useBits).sum ≤ E := by omega
  have checks := supplement_resources N state cell hin hexp bundles hsum total hboxes
  have cert := wiring_clock_format hn hr hH hM hE hhigh hz N cell siteID edgeID portID owner state c gadgets digits
    field.values howner hin hschema hpub hexp hg hd hdigits hscalar hrows htables hfactors extra checks.1 checks.2.1 checks.2.2
  exact scheduled M E w input.privateWires _ hM hE hw hwn input.directory field extent hord hpos
    cert.static cert.compact cert.records cert.reports cert.mass cert.raw cert.rawDigits cert.format cert.tables cert.digits cert.widths

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end
