module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0438
public import OAI.Computability.BorderVNP.PlaneProof.S0421
public import OAI.Computability.BorderVNP.PlaneProof.S0413B
public import OAI.Computability.BorderVNP.PlaneProof.S0417B
public import OAI.Computability.BorderVNP.PlaneProof.S0440
public import OAI.Computability.BorderVNP.PlaneProof.S0416B
public import OAI.Computability.BorderVNP.PlaneProof.S0364
public import OAI.Computability.BorderVNP.PlaneProof.S0430B
public import OAI.Computability.BorderVNP.PlaneProof.S0442B
public import OAI.Computability.BorderVNP.PlaneProof.S0373

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkSelectedFrames

/-! # The actual width-bearing gate families at every selected processor level -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.PhysicalEpochs EnrichedOuter
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

variable {D m np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
variable (C : Compiled bits deep budget cap w) (p : WorkWords.Ports np) (port : P ↪ Fin np)
variable (ranges : WidthRanges S start T w)
/-- The single sequence of gates used by every history. The site rectangles and static
exterior-port columns depend on the schedule, before any histogram is supplied. -/
noncomputable def widthFrames : WidthFrames C where
  pre t ht := (C.atLevel t ht).widthPre rfl (p.outer S start t) (ranges.initial t ht)
  innerStep t ht := (C.atLevel t ht).program.widthSteps (p.outer S start t)
    (width_rectangle S deep ht) (ranges.successor t ht)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnGridTerminal

/-! # The public terminal tape of the genuinely sewn grid

Both physical operand passes, sorting and coalescing, work/extent lookups,
and the saved chronological tape are evaluated on the two actual terminal
banks. The old evaluator may index its grouped ports by an equivalent finite
capacity. Numeric port names determine exactly the same lane order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies=R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "lane" => groupedLane G V hV groups copies count
local notation "params" => (⟨R,r,G.program.length+t,link,g,V⟩ : FieldExport.Params)
local notation "room" => gridRoom G hV
local notation "out" => FieldExport.finalLayout params h
local notation "rowPort" => (finProdFinEquiv : Fin groups × Fin V ≃ Fin (groups*V)).toEmbedding
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {σ Geo : Type} [Fintype σ] [Fintype Geo] {s C k w : ℕ}
    (F : Fields s old (groups*V) C w k w σ) (name : ℕ → ℕ → ℕ) (present : Fin old → σ)
    (S : Format) (siteID : N.Site ↪ Fin s) (oldEdge : N.Edge ↪ Fin old)
    {a : ℕ} (oldPort : (Fin groups × Fin V) ↪ Fin a) (progs : Site.Programs N)
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "B" => FieldExport.fields F params name
local notation "raw" => physicalOperands G hV count hg small F name present
local notation "key" => (siteID.trans F.sites).trans Fin.valEmbedding
local notation "restored" => sewnPrograms N lane h.bundle (fun _ : FreeBlock R V => g) (freeLane hg room)
    h.groupOwner (h.groupAligned hg room) oldEdge oldPort edge port progs

/-- The physically compiled chronological history on the exact field names and the
actual private old input order, after restoration of all closed, live and padding lanes. -/
theorem terminal_joint_image (x : σ ⊕ Bool → Bool) (y : S.Output Geo s w w → Bool)
    (zero : x (.inr false)=false) (capacity : groups*V=a) (same : ∀ p, (finProdFinEquiv p).val=(oldPort p).val)
    (previous : Views.EndpointData N F siteID oldEdge rowPort (x ∘ Sum.inl))
    (post : Views.EndpointData out B siteID edge port x)
    (occupied : ∀ i, x (.inl (present i)) = true ↔ i ∈ Set.range oldEdge)
    (history : S.schema.Image (fun z => y (.inr z)) key (fun v => (progs v).program))
    (widths : ∀ v b, value (fun j => y (.inl (.inr (siteID v,b,j)))) =
      if b then (progs v).program.size else (progs v).program.work)
    (fit : ∀ v, (progs v).program.size + incoming out v < 2^w) (one : 1 < 2^w) :
    (S.schema.append (Sewn.schema (2*old+6*(R+1)*V) w)).Image
      ((Sewn.terminalHistory S F.sites raw).eval (Sum.elim x y)) key (fun v => ((restored) v).program) := by
  have oldFit (v) : incoming N v < 2^w := by
    have b := fit v
    change (progs v).program.work + (progs v).program.incoming + incoming out v < 2^w at b
    rw [(progs v).size] at b
    omega
  have newFit (v) : incoming out v < 2^w := (Nat.le_add_left _ _).trans_lt (fit v)
  have real := physicalOperands_image G hV count N h hg small oldEdge rowPort F name present siteID x zero
    (fun _ => rfl) previous post occupied oldFit newFit
  let source := sewnRead N lane h.bundle (fun _ : FreeBlock R V => g) (freeLane hg room) h.groupOwner
    (h.groupAligned hg room) oldEdge oldPort edge port
  have castRead (v) := sewnRead_ports N lane h.bundle (fun _ : FreeBlock R V => g) (freeLane hg room) h.groupOwner
    (h.groupAligned hg room) oldEdge rowPort oldPort edge port capacity same v
  let readOld := fun v => source v ∘ Fin.cast (progs v).size
  apply Sewn.terminalHistory_image S F.sites raw siteID (fun v => (progs v).program) (incoming out)
    readOld x y history real.1 _ _ widths fit one
  · intro v
    have cov := (real.2 v).1
    rw [castRead v] at cov
    let actual := Fragment.siteRuns ((F.sites (siteID v)).val) (Fragment.list ((raw).eval x))
    have lift {a b : ℕ} (h : a=b) (f : Fin b → Option (Fin (incoming out v))) (ok : Covers actual f) :
        Covers actual (f ∘ Fin.cast h) := by subst b; exact ok
    exact lift (progs v).size (source v) cov
  · intro v
    rw [(progs v).size]
    exact (real.2 v).2

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNumberedSeedReports

/-! # Numbered native operand reports on the exterior-sewn public history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance numberedSeedReportTeams {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j


open Inherited BorderVNP.Cube.Physical DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open GridPlacement CellSparse GridBoxes BottomReports
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

variable (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position)
    {cn cd blocks cb ch ck cs : ℕ} {C : ℕ}
    {cell : (network p fit position free count M bottom installed q).Site → Fin C}
    (slot : LiveBit (network p fit position free count M bottom installed q) cell ↪ Slot cn cd blocks (ch*cb))
    (path : Physical.Path (network p fit position free count M bottom installed q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))


variable {N : ℕ} (origin : Fin N ≃ Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2)))
    (label : Fin C → Label (cn+1) cd) (owners : Fin cd → Fin (R+1))
    {l : ReportLayout} (param : PairedParameters k s ≃ Fin l.parameters) (scalar : Gadget ≃ Fin l.gadgets)

local notation "fan₀" => EnrichedOuter.fan S
local notation "tag₀" => tags p fit W position free count M bottom installed y hy pos hg q z
local notation "batch₀" => SewnTape.teamNumber fan₀ T copies R count

open NativeLedger

set_option quotPrecheck false
attribute [local instance] WiredWitness.reportDeckEq

local notation "ntags" => numberTables param scalar (tag₀).tags
local notation "nwords" => (tag₀).words.number batch₀ param scalar
local notation "powner" => pathCellOwner label owners path
local notation "host" => originalReportCell (cell := cell) p fit position free count M bottom installed q origin
local notation "weightOwner" => fun u => powner (host (W.weightRow position origin u))
local notation "readOwner" => routedPowerOwner ntags nwords label owners path
local notation "code" => param.toEmbedding.trans Fin.valEmbedding
local notation "Weight" => WeightSites (k+1) _ r (Fin.last k)

variable {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : (Fin r × Fin (publicWidth (tapeTemplate p fit pins))) ↪ Fin np)
    (channels : ((Fin axes → Deck (gridDepth+2)) × Direction axes) ↪ Fin qe)
    (groups : Fin (tileCount axes gridDepth) ↪ Fin qa)
    (boxSlot offset : Fin N → ℕ) (physical : Fin N → ℕ → Bool)
local notation "start₀" => W.retainedReportStart position origin
local notation "bundle₀" => W.retainedBundle (copies := copies) position origin code sites edges ports channels groups boxSlot offset physical
variable (current : Fin (R+1)) (o : Orders
      (numberTables param scalar (tags p fit W position free count M bottom installed y hy pos hg q z).tags)
      ((tags p fit W position free count M bottom installed y hy pos hg q z).words.number
        (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) param scalar) label owners path current) (reports : Fin C → ReportCell l)
    (grouped : ∀ c,(reports c).bundles=(BundleDirectory.sourceRows
      (originalReportCell (cell := cell) p fit position free count M bottom installed q origin) c.val).map
      (W.retainedBundle (copies := copies) position origin (param.toEmbedding.trans Fin.valEmbedding)
        sites edges ports channels groups boxSlot offset physical))
local notation "cs₀" => teamReports ntags nwords label owners path current o reports

/-- The native cell writer uses natural processor identifiers. Every owned cell
has the same ordinal as in the finite ordering of the physical path. -/
private noncomputable def enumeratedCells {T n : ℕ} {Cell : Type} (owner : Cell → Fin T) (t : Fin T)
    (order : Fin n ≃ {c // owner c=t}) (row : Cell → ReportCell l) :
    Fin (List.ofFn fun j => row (order j).val).length ≃ {c // (owner c).val=t.val} :=
  ((finCongr List.length_ofFn).trans order).trans (Equiv.subtypeEquivRight fun _ => Fin.ext_iff)

local notation "enum₀" => enumeratedCells powner current o.cells reports

include grouped in
private theorem groupedRows (i : Fin (cs₀).length) :
    cs₀[i].bundles=(BundleDirectory.sourceRows host (enum₀ i).val.val).map bundle₀ := by
  change (List.ofFn fun j => reports (o.cells j).val)[i.val].bundles=_
  rw [List.getElem_ofFn]
  exact grouped _

local notation "groups₀" => groupedRows p fit W position free count M bottom installed y hy pos hg q z
  (cell := cell) path origin label owners param scalar sites edges ports channels groups boxSlot offset physical current o reports grouped
local notation "source₀" => W.reportUseEquiv position origin code sites edges ports start₀ bundle₀ (fun _ => rfl)
  host (fun c => (powner c).val) current.val cs₀ enum₀ groups₀ (fun _ => rfl)
local notation "owned₀" => (source₀).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun _ => Fin.val_inj))
local notation "same₀" => numbered_report_owner p fit W position free count M bottom installed y hy pos hg q z
  (cell := cell) path origin label owners param scalar

/-- Every use in this team's actual ordered report cells corresponds to exactly
one numbered parameter-place slot processed by this team on this path. -/
noncomputable def numberedSeedReportSource :
    UseOccurrence cs₀ ≃ {i // readOwner i=current} :=
  numberedReportSource count param cs₀ weightOwner current readOwner owned₀ same₀

local notation "reportSource" => numberedSeedReportSource p fit W position free count M bottom installed y hy pos hg q z
  (cell := cell) path origin label owners param scalar sites edges ports channels groups boxSlot offset physical current o reports grouped

/-- The assignment in a passing original birth interval recovers the exact
ordered input lanes for this occurrence. -/
abbrev SeedReportObserved : Prop :=
  ∀ (j : Fin N) (h : Fin (bundle₀ j).positions.length) (i : Fin copies),
    ∃ source : W.PassingSeedSource position code sites edges ports channels groups (origin j).2
      (physical j) (boxSlot j) (offset j) (z (origin j).1) l,
      SourceBirthSuffix p fit W position free count M bottom installed y hy pos hg q z slot path bank
        origin code sites edges ports channels groups boxSlot offset physical j h i source
local notation "observed₀" => SeedReportObserved p fit W position free count M bottom installed y hy pos hg q z slot path bank
  origin param sites edges ports channels groups boxSlot offset physical
local notation "selected" => fun i => (nwords).localUse (pathEdges slot path) (fun _ f => bank f.val) i.1 i.2.1 i.2.2

/-- The actual emitted parameter and increment in numbered coordinates, on the
same exterior-sewn path and bank as the mathematical exponent. -/
theorem numberedSeedReport_pair (observed : observed₀) (u : UseOccurrence cs₀) :
    let i := (reportSource u).val
    occurrencePair cs₀ u=(i.2.1.val,if selected i then 2^i.2.2.val else 0) := by
  refine numberedReportSource_pair count param scalar (tag₀).words (pathEdges slot path) (fun _ f => bank f.val)
    cs₀ weightOwner current readOwner owned₀ same₀ ?_ u
  intro v
  exact occurrencePair_pathUse p fit W position free count M bottom installed y hy pos hg q z slot path bank origin
    code sites edges ports channels groups boxSlot offset physical host (fun c => (powner c).val) current.val cs₀ enum₀
    groups₀ observed v

variable (orders : ∀ t : Fin (R+1), Orders
    (numberTables param scalar (tags p fit W position free count M bottom installed y hy pos hg q z).tags)
    ((tags p fit W position free count M bottom installed y hy pos hg q z).words.number
      (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) param scalar) label owners path t)
    (cursor : Fin (R+1) → ReportCursor)

local notation3 (prettyPrint := false) "allReports" => fun t => teamReports ntags nwords label owners path t (orders t) reports
local notation3 (prettyPrint := false) "allSources" => fun t => numberedSeedReportSource p fit W position free count M bottom
  installed y hy pos hg q z (cell := cell) path origin label owners param scalar sites edges ports channels groups
  boxSlot offset physical t (orders t) reports grouped

/-- The four source addresses of every numbered power slot, taken from its
actual occurrence in the current owner's chronological report. -/
noncomputable def numberedPathUseRead := ownedOccurrenceRead readOwner allReports cursor allSources

local notation3 (prettyPrint := false) "allReads" => numberedPathUseRead p fit W position free count M bottom installed
  y hy pos hg q z (cell := cell) path origin label owners param scalar sites edges ports channels groups boxSlot offset
  physical reports grouped orders cursor

/-- Reading from these native operand addresses gives each individual selected
use bit, including zero bits, on this numbered path. -/
theorem numberedPathUseRead_bit (observed : observed₀) (i : PowerSlot (Fin (R+1)) (Fin l.parameters) (Nat.clog 2 (r*(2*k+1)+1))) :
    (allReads i).bit = selected i := by
  apply ownedOccurrenceRead_bit readOwner allReports cursor allSources (fun j => j.2.1.val) (fun j => j.2.2.val)
    (fun j => selected j) _ i
  intro t u
  exact numberedSeedReport_pair p fit W position free count M bottom installed y hy pos hg q z slot path bank
    origin label owners param scalar sites edges ports channels groups boxSlot offset physical t (orders t) reports grouped observed u

/-- Every operand produced by the current team uses the very bit obtained by
decoding its row in the owner's actual report cursor. -/
theorem numberedPathUseRead_pair (observed : observed₀) (t : Fin (R+1)) (u : UseOccurrence (allReports t)) :
    let i := (allSources t u).val
    occurrencePair (allReports t) u = (i.2.1.val, if (allReads i).bit then 2^i.2.2.val else 0) := by
  intro i
  rw [numberedPathUseRead_bit p fit W position free count M bottom installed y hy pos hg q z slot path bank
    origin label owners param scalar sites edges ports channels groups boxSlot offset physical reports grouped orders cursor observed i]
  exact numberedSeedReport_pair p fit W position free count M bottom installed y hy pos hg q z slot path bank
    origin label owners param scalar sites edges ports channels groups boxSlot offset physical t (orders t) reports grouped observed u

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end
