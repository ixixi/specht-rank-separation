module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0455
public import OAI.Computability.BorderVNP.PlaneProof.S0462B
public import OAI.Computability.BorderVNP.PlaneProof.S0436
public import OAI.Computability.BorderVNP.PlaneProof.S0461B
public import OAI.Computability.BorderVNP.PlaneProof.S0395
public import OAI.Computability.BorderVNP.PlaneProof.S0442B
public import OAI.Computability.BorderVNP.PlaneProof.S0463
public import OAI.Computability.BorderVNP.PlaneProof.S0458
public import OAI.Computability.BorderVNP.PlaneProof.S0373

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedSewnSourceNumbers

/-! # Compiled signed cell loads and marked operand bounds on one concrete seed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter Boundary GridHosts
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n g d copies T w : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order pos copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) =>
      copies*inputBlockWidth r n (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Good budget 0 (seedState S G d order pos copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    {nc : ℕ} (ids : Fin (tileCount (Fintype.card (Cube D)) d) ↪ Fin nc)
    (number : e.Entry → ℕ)
    (real : Wiring R r t pins link inner n Edge)
    (count : (fan S)^T*copies = R+1)
    (hp : (fieldSewParams real (Fintype.card (Cube D)) d).Valid)
local notation "axes" => Fintype.card (Cube D)
local notation "adm" => Good (S := S) (start := d+1) (P := Fin (tileCount axes d))
  (bits := fun _ => copies*inputBlockWidth r n axes d) (shape := boundary S (d+1)) (w := w) budget
local notation "leaf" => (Subtype.mk (seedState S G d order pos copies table words) good : Admissible adm 0)
local notation "src" => wiredSeedStatePrograms S W pos tag sites edges ports copies table words
local notation "dir" => C.privateSiteRows ids seeds
local notation "lastPorts" => Flat.portRows T (privatePorts S ids T)

variable (placed : (seedState S G d order pos copies table words).pack.layout =
      (wiredGrid real (Fintype.card (Cube D)) d order pos).groupedRepeat
        (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => inputBlockWidth r n (Fintype.card (Cube D)) d) order copies)

open InheritedBank

/-- Use the original verifier's own two site accounts. The same installed
program supplies both load bounds, and one global numeric limit bounds every
marked operand without charging an unoccupied private interval. -/
theorem signedSewn_sourceNumbers (hm : 0 < m) (dB : ℕ) (q : (packHistory
    (Subtype.mk (seedState S G d order pos copies table words) good) C.machine.epoch T).Index)
    {Cells : Type} (cellID : (Cube D → Deck (depth S (d+1) T+1)) ≃ Cells)
    (short : inputBlockWidth r n axes d ≤ link) :
    let degree := Fintype.card (Direction axes)
    let cap₀ := seedBoxCapacity n r axes d degree
    let mass := baseMass degree cap₀ (seedChannelWidth n r axes d) copies dB
    let L := S.publicProgramFactor^T*mass
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    let Z := max (max 2 (max copies cap₀)) (max (coeff*(L+1)) (max 1 (15*L)))
    let state := ((packHistory leaf C.machine.epoch T).term q).val
    let cell := fun v => cellID (reduceMove (depth S (d+1) T) (state.route.origin v))
    let N := enrichedSewnLayout real axes d order pos count C.machine leaf placed q
    let pr := enrichedSewnPrograms real axes d order pos count C.machine leaf placed lastPorts hp q
      (C.machine.terminalPrivatePrograms dir number leaf src q)
    (∀ c ex, localRecords N ex pr.fullFields.prior pr.fullFields.payload (fun v => cell v=c) ≤ 1042*L) ∧
      (∀ v, (pr v).program.ScalarBound Z) := by
  intro degree cap₀ mass L coeff Z state cell N pr
  have full := (wiredSeedStatePrograms_bounds S W pos tag sites edges ports copies table words dB).2.1
  have bank : SiteCap (leaf).val.route (src).bankFields true mass := by
    intro tile
    have cap' := bankRecords_le (leaf).val.pack.layout src (src).fullFields true
      (fun v => ⟨(src v).program.publicNodes_le_staticNodes,le_rfl⟩)
      (fun v => reduceMove (depth S (d+1) 0) ((leaf).val.route.origin v) = tile)
    exact (Nat.add_le_add_left cap' 1).trans (full tile)
  constructor
  · exact enrichedSewn_programTile real axes d order pos count C.machine leaf placed lastPorts hp q cellID
      dir number src mass full short
  · have sizes := enrichedSewn_address_capacity real axes d order pos count C.machine leaf placed lastPorts hp q
      dir number src cellID mass bank
    intro v tagWord inSet
    have num := signedSewn_markedWords W pos tag sites edges ports table C words good seeds ids number real count hp placed
      hm mass bank q v tagWord inSet
    have size : (pr v).program.size ≤ 15*L := sizes.2 v
    change tagWord.2 ≤ max (max (max 2 (max copies cap₀)) (coeff*(L+1))) (max 1 (pr v).program.size) at num
    change tagWord.2 ≤ max (max 2 (max copies cap₀)) (max (coeff*(L+1)) (max 1 (15*L)))
    omega

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFinalAssignedRetained

/-! # Authentic private report fibers for all sufficiently large orders -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Filter Crossing Shortening CellSparse CellAddresses TeamScales BottomReports DiagonalTallyCellReports
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0343 (load)

set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

/-- A native report row uses the actual marked positions of the same original
bundles. Arbitrary choices of their use bits preserve this length. -/
theorem physical_use_counts {J : Type*} (origins : List J) (bundle : J → Bundle) (body : J → List Factor)
    (bank : J → ℕ → Bool) (tape : ℕ → Bool) (offset : ℕ) :
    ((tapeBundles tape offset (origins.map fun j => physicalBundle (bundle j).header (body j)
      (bundle j).factors (bank j))).map ReportBundle.useCount).sum =
    ((origins.map bundle).map Bundle.useBits).sum := by
  simp only [tapeBundles_useCount,List.map_map,Function.comp_def,physicalBundle,ReportBundle.useCount,
    positions_length,Bundle.useBits]

/-- For each large order the true sparse evaluator has sufficient time on
every candidate report spelling. A successful original tagged assignment
therefore determines a passing native report fiber on the full actual cell. -/
theorem eventually_retained_passing (T H B j R k : ℕ) (hH : 9 ≤ H) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ order : ℕ in atTop, ∀ r M E w Z high : ℕ,
      1 ≤ r → (r:ℝ) ≤ 2^((order:ℝ)^ω) → M ≤ TeamScales.width order (1/5) → E ≤ TeamScales.width order (1/4) →
      0 < w → w ≤ order → high.size+1 ≤ B*(logWidth r order+1)^j → 3*M+Z ≤ 4*(M+E+1)^3 →
      ∀ {D s m p : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ}
        (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
        (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c : ℕ) {l : ReportLayout}
        (report : ReportCell l) (host : J ↪ N.Site) (bundle : J → Bundle) (origins : List J),
      (∀ v, owner (siteID v) = cell v) → (∀ v, (state v).incoming = incoming N v) →
      (∀ v, (state v).Schema) → (∀ v, (state v).Local) → (∀ v, (state v).RelativeBoxes) →
      load N cell state c false ≤ M → load N cell state c true ≤ M →
      l.gadgets ≤ M+1 → l.countWidth ≤ M+1 → l.countWidth ≤ R*(logWidth r order+1)^k →
      M < 2^l.countWidth → 3*M+l.gadgets*l.countWidth ≤ E →
      (∀ v ∈ sites siteID owner c, (state v).ScalarBound Z) →
      (∀ v ∈ sites siteID owner c, (state v).RowBound H) →
      (∀ v, (state v).TableBound T) → (∀ v, (state v).SplitFields (4*(M+E+1)^3) high) →
      (∀ v ∈ sites siteID owner c, ∀ fs ∈ (state v).boxes, ∀ f ∈ fs, f.IDRange l.gadgets) →
      RetainedBirths N cell state siteID host bundle → origins.Nodup →
      (∀ j ∈ origins, cell (host j)=c) →
      (∀ j ∈ origins, 0<(bundle j).header.copies ∧ 0<(bundle j).header.stride) →
      (report.bundles.map ReportBundle.useCount).sum=((origins.map bundle).map Bundle.useBits).sum →
      ∀ (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c (fun v => (state v).size)) → Bool)
        (x : Fin (suppliedSize N cell c) → Bool) (obs : List (Bool × Option ℕ)),
      let reps := countFields (countBase N cell state c) l.gadgets l.countWidth
      let init := directory owner N cell siteID edgeID portID state c reps
      let pre := CellAddresses.bank N cell c (fun v => (state v).size) g a x
      init.SignFree → init.guardedObservations (lookup pre)=some obs →
      (assignedReport N cell c siteID edgeID portID owner state report g a x (origins.map bundle) obs).Passing w order := by
  obtain ⟨ω,hω,hw⟩ := eventually_supplemented_cell T H B j R k hH
  refine ⟨ω,hω,?_⟩
  filter_upwards [hw] with order bound
  intro r M E w Z high hr hrω hM hE hw hwn hhigh hz D s m p P J instP instJ bits
    N cell siteID edgeID portID owner state c l report host bundle origins aligned incoming schema localSite relative
    hp he hg hd hdigits fits room scalar rows tables factors ids inventory nodup belongs positive counts
    g a x obs reps init pre unsigned seen
  let birth (j : J) := (inventory j).2.choose
  have cores := retained_use_cores N cell siteID edgeID portID owner aligned state c reps pre origins host bundle birth
    belongs (fun j _ => (inventory j).2.choose_spec.1) (fun j _ => (inventory j).2.choose_spec.2)
    (fun j _ => (inventory j).1) (by simp [pre,CellAddresses.bank]) seen
  obtain ⟨hrows,htail,hbundles⟩ := retained_call_bounds N cell state siteID host bundle inventory c M E
    l.gadgets l.countWidth origins nodup belongs positive incoming hp he room
  apply assigned_passing N cell c siteID edgeID portID owner state report g a x (origins.map bundle) obs
    w order M hw aligned incoming schema localSite relative unsigned seen ids he fits cores counts
  intro z
  have length : (List.ofFn x ++ List.ofFn z).length ≤ E := by
    rw [List.length_append,List.length_ofFn,List.length_ofFn]
    simpa only [ReportCell.tailWidth,counts,Nat.add_assoc] using htail
  exact (bound r M E w Z high hr hrω hM hE hw hwn hhigh hz N cell siteID edgeID portID owner state c
    l.gadgets l.countWidth _ aligned incoming schema hp he hg hd hdigits length scalar rows tables factors
    (origins.map bundle) hrows htail hbundles).2.1

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCompiledSeedPathUse

/-! # Chronological operand values of the compiled, exterior-sewn verifier

A passing original site's recorded operand is evaluated on its own cube-path
endpoint. Its authentic birth-bank interval supplies the ordered incidence lanes
at the original grouped grid, including the same row-major leaf and copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Shortening Shortening.Adaptive BorderVNP.Epoch BorderVNP.Epoch.Round
open Packing Packing.Inherited Packing.DeckGrid Diagonal Diagonal.ExternalSew Diagonal.CellEntries
open TeamContraction GridHosts ParseBatch ParseBatchVerifier Prewire VPVNP Site.Lineage
open Diagonal.ExternalSew.RowTrace EnrichedOuter EnrichedOuter.Boundary BorderVNP.Cube BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : SiteSchedule e} {R r pins link k d a regs rw ec width s copies T w : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => tileCount (Fintype.card (Cube D)) d
local notation "G₀" => tapeTemplate p fit pins
variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth (tapeTemplate p fit pins))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => copies*inputBlockWidth r (k+1) (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Good budget 0 (seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)
local notation3 (prettyPrint := false) "ok₀" => EnrichedOuter.Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*inputBlockWidth r (k+1) axes d) (shape := boundary S (d+1)) (w := w) budget
local notation "leaf₀" => seedMember (G := G₀) (order := order) (copies := copies) (budget := budget) S position table words good
local notation "group₀" => Equiv.toEmbedding (Equiv.refl (Fin (tileCount (Fintype.card (Cube D)) d)))
local notation "chan₀" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G₀ axes d order position copies)
local notation "grid₀" => seedBundle G₀ axes d order position copies
local notation "prog₀" => wiredSeedStatePrograms S W position code siteID edgeID portID copies table words
local notation "key₀" => Equiv.toEmbedding (finCongr (seedPortCount (D := D) d))
local notation "dir₀" => C.privateSiteRows key₀ seeds
local notation "port₀" => privatePorts S key₀
local notation "G₁" => SewnTape.wiring p fit free pins
local notation "src₀" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf₀ rfl
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (seedState S (tapeTemplate p fit pins) d order position copies table words) good) C.machine.epoch T).Index) (z : Fin ((fan S)^T) → Fin copies → W.Hidden position)
local notation3 (prettyPrint := false) "state₀" => ((packHistory (Pack := Admissible ok₀) (K := fan S) leaf₀ C.machine.epoch T).term q).val
local notation "last₀" => C.machine.terminalPrivatePrograms dir₀ number leaf₀ prog₀ q
local notation "net₀" => EnrichedTape.network p fit position free count C.machine leaf₀ rfl q
local notation "prog₁" => enrichedSewnPrograms G₁ axes d order position count C.machine leaf₀ rfl
  (Flat.portRows T (port₀ T)) hp q last₀
/-- Use the row-major nested team enumeration of the terminal tagged replay. -/
noncomputable local instance compiledSeedPowerTeams {j : ℕ} : Fintype (Port (fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (fan S) (Fin copies × Unit) j

local notation "terminal₀" => EnrichedOuterReplay.terminal C.machine y hy pos leaf₀ src₀ q z
local notation3 (prettyPrint := false) "edges₁" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (state₀).rows.edge
local notation "ports₁" => finProdFinEquiv.toEmbedding

variable {cn cd blocks cb ch ck cs : ℕ} {Cell : Type} [DecidableEq Cell] {cell : (EnrichedTape.network p fit position free count C.machine (seedMember (G := tapeTemplate p fit pins) (order := order) (copies := copies) (budget := budget) S position table words good) rfl q).Site → Cell}
    (slot : LiveBit (EnrichedTape.network p fit position free count C.machine (seedMember (G := tapeTemplate p fit pins) (order := order) (copies := copies) (budget := budget) S position table words good) rfl q) cell ↪ BorderVNP.Cube.Physical.Slot cn cd blocks (ch*cb))
    (path : Physical.Path (EnrichedTape.network p fit position free count C.machine (seedMember (G := tapeTemplate p fit pins) (order := order) (copies := copies) (budget := budget) S position table words good) rfl q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (tileCount (Fintype.card (Cube D)) d) => inputBlockWidth r (k+1) (Fintype.card (Cube D)) d))

open EnrichedTape DiagonalTallyCellReports Site.Programs
attribute [local instance] WiredWitness.reportDeckEq

variable {N : ℕ} (origin : Fin N ≃ Fin ((fan S)^T) × (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (boxSlot offset : Fin N → ℕ) (physical : Fin N → ℕ → Bool)
    {cellsN : ℕ} (owner : Fin N → Fin cellsN) (team : Fin cellsN → ℕ) (current : ℕ)
    {l : ReportLayout} (reports : List (ReportCell l)) (cells : Fin reports.length ≃ {c : Fin cellsN // team c = current})
local notation "start₀" => W.retainedReportStart position origin
local notation "bundle₀" => W.retainedBundle (copies := copies) position origin code siteID edgeID portID chan₀ group₀ boxSlot offset physical
variable (grouped : ∀ i : Fin reports.length, reports[i].bundles = (BundleDirectory.sourceRows owner (cells i).val.val).map
  (W.retainedBundle (copies := copies) position origin code siteID edgeID portID
    (groupedGridRows (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).edge
    (Equiv.refl (Fin (tileCount (Fintype.card (Cube D)) d))).toEmbedding boxSlot offset physical))
local notation3 (prettyPrint := false) "source₀" => W.reportUseEquiv position origin code siteID edgeID portID start₀ bundle₀ (fun _ => rfl)
  owner team current reports cells grouped (fun _ => rfl)
local notation "tag₀" => tags p fit W position free count C.machine leaf₀ rfl y hy pos hp.block q z

private theorem cast_power_owner {D exp : ℕ} {P Team Param Gadget : Type}
    [Fintype Team] [Fintype Param] {pb : P → ℕ} {N M : Network D P pb} (he : N=M)
    (t : Tracked Team Param Gadget exp N) (w0 : PowerSlot Team Param exp) :
    (t.castLayout he).words.site w0 = Eq.mp (congrArg Network.Site he) (t.words.site w0) := by
  subst M
  rfl

/-- The private receipt at a particular live vertex, in the native
directory's original sparse edge and grouped-port numbering. -/
def Compiled.sourceRecordAt (l : ReportLayout) (j : Fin N) (v : (net₀).Site) : Prop :=
  let pr := prog₁ v
  let x := atPathHost net₀ slot path bank v
  let seen := inputWords net₀ edges₁ ports₁ v (fun u => x.edges u.val) (fun u => x.ports u.val) ∘ Fin.cast pr.size
  ∃ work : Fin pr.birth.work → Bool, Nonempty (W.CheckedBirthData position code siteID edgeID portID chan₀ group₀
    (origin j).2 (physical j) (boxSlot j) (offset j) (z (origin j).1) l (bits work (pr.retention.readInput seen)))

local notation3 (prettyPrint := false) "record₀" => C.sourceRecordAt p fit W position code siteID edgeID portID table
  words good seeds number free count hp q z slot path bank origin boxSlot offset physical

/-- The chronological source carries real guard and report observations on the
original checker work followed by the input restored at its actual compiled host. -/
def Compiled.PassingSeedAt (l : ReportLayout) (j : Fin N) (h : Fin (bundle₀ j).positions.length) (i : Fin copies) : Prop :=
  let mark := W.sidecarEquiv position code siteID edgeID portID (origin j).2 (start₀ j) h
  let w0 := reportPathSlot (fan S) T (origin j).1 i mark.val
  let v := (terminal₀).words.site w0
  record₀ l j v

/-- A single observed original vertex suffices for every one of its marked
copies. The selected history preserves the mark's original owner. -/
theorem Compiled.passingSeedAt_of_source (j : Fin N) (atHost : record₀ l j ((enrichedOuterHosts C.machine leaf₀ q).site ⟨(origin j).1,(origin j).2⟩))
    (h : Fin (bundle₀ j).positions.length) (i : Fin copies) :
    C.PassingSeedAt p fit W position code siteID edgeID portID table words good seeds number free count
      y hy pos hp q z slot path bank origin boxSlot offset physical l j h i := by
  let mark := W.sidecarEquiv position code siteID edgeID portID (origin j).2 (start₀ j) h
  let w0 := reportPathSlot (fan S) T (origin j).1 i mark.val
  let idx := portEquiv (fan S) (Fin copies × Unit) T
  have hi : idx w0.1 = ((origin j).1,i,()) := idx.apply_symm_apply _
  let seed : Tracked Unit (PairedParameters k s) Gadget (Nat.clog 2 (r*(2*k+1)+1)) (W.seedGrid position) :=
    ⟨W.seedTags position (z (origin j).1 i),W.seedWords position (z (origin j).1 i)⟩
  have hc : (src₀ (z (idx w0.1).1)).words.site ((idx w0.1).2,w0.2) = (origin j).2 := by
    rw [hi]
    exact (cast_power_owner (W.seedGrid_eq position) seed ((),mark.val)).trans mark.property
  have dest := EnrichedOuterReplay.terminal_power_site y hy pos C.machine leaf₀ src₀ q z w0
  change (terminal₀).words.site w0 = (enrichedOuterHosts C.machine leaf₀ q).site
    ⟨(idx w0.1).1,(src₀ (z (idx w0.1).1)).words.site ((idx w0.1).2,w0.2)⟩ at dest
  rw [hc,hi] at dest
  exact (congrArg (record₀ l j) dest).mpr atHost

private theorem read_same_address {actual expected : ℕ → Bool} {a b : ℕ} (same : a=b) (j : ℕ)
    (read : actual (b+j)=expected (b+j)) : actual (a+j)=expected (a+j) := same.symm ▸ read

/-- The observed physical birth record at this current copy supplies all the
original incidence lanes on precisely the selected cube endpoint. -/
theorem Compiled.wiredSeed_sourceObserved (j : Fin N) (h : Fin (bundle₀ j).positions.length) (i : Fin copies)
    (passing : C.PassingSeedAt p fit W position code siteID edgeID portID table words good seeds number free count
      y hy pos hp q z slot path bank origin boxSlot offset physical l j h i) :
    ∃ source : W.PassingSeedSource position code siteID edgeID portID chan₀ group₀ (origin j).2
      (physical j) (boxSlot j) (offset j) (z (origin j).1) l,
      SourceBirthSuffix p fit W position free count C.machine leaf₀ rfl y hy pos hp.block q z slot path bank
        origin code siteID edgeID portID chan₀ group₀ boxSlot offset physical j h i source := by
  let tile := (origin j).2
  let mark := W.sidecarEquiv position code siteID edgeID portID tile (start₀ j) h
  let w0 := reportPathSlot (fan S) T (origin j).1 i mark.val
  let idx := portEquiv (fan S) (Fin copies × Unit) T
  have hi : idx w0.1 = ((origin j).1,i,()) := idx.apply_symm_apply _
  let seed : Tracked Unit (PairedParameters k s) Gadget (Nat.clog 2 (r*(2*k+1)+1)) (W.seedGrid position) :=
    ⟨W.seedTags position (z (origin j).1 i),W.seedWords position (z (origin j).1 i)⟩
  have hc : (src₀ (z (idx w0.1).1)).words.site ((idx w0.1).2,w0.2) = tile := by
    rw [hi]
    exact (cast_power_owner (W.seedGrid_eq position) seed ((),mark.val)).trans mark.property
  obtain ⟨work,⟨data⟩⟩ := passing
  refine ⟨data.passingSource,?_⟩
  have shape := C.wiredSeed_path_birthShape p fit W position code siteID edgeID portID table words good seeds number free
    count y hy pos hp q z w0
  have hw := shape.1.trans (congrArg (fun c => copies*(W.seedSlab position code siteID edgeID portID c).stride) hc)
  have hi' := shape.2.trans (congrArg (incoming grid₀) hc)
  have actual := C.wiredSeed_path_birthSuffix p fit W position code siteID edgeID portID table words good seeds number free
    count y hy pos hp q z slot path bank w0 work data.passingSource.birthBank
    (fun f => read_same_address hw f.val (data.passingSource_input (Fin.cast hi' f)))
  change ∀ f : Fin (incoming grid₀ ((src₀ (z (idx w0.1).1)).words.site ((idx w0.1).2,w0.2))), _ at actual
  rw [hc] at actual
  exact actual

include grouped in
/-- On genuine passing original sites, the emitted numerical operand uses
the exact parameter, place, and power bit of the terminal compiled cube path.
The real birth checks and cell report windows supply all input-lane equalities. -/
theorem Compiled.wiredSeed_occurrencePair (passing : ∀ j h i, C.PassingSeedAt p fit W position code siteID edgeID portID
    table words good seeds number free count y hy pos hp q z slot path bank origin boxSlot offset physical l j h i)
    (u : UseOccurrence reports) :
    let a := source₀ u
    let w0 := reportPathSlot (fan S) T a.2.val.1 a.1 a.2.val.2
    occurrencePair reports u = (code a.2.val.2.1, if (tag₀).words.localUse (pathEdges slot path)
      (fun _ f => bank f.val) w0.1 w0.2.1 w0.2.2 then 2^a.2.val.2.2.val else 0) := by
  refine occurrencePair_pathUse p fit W position free count C.machine leaf₀ rfl y hy pos hp.block q z slot path bank origin code
    siteID edgeID portID chan₀ group₀ boxSlot offset physical owner team current reports cells grouped ?_ u
  intro j h i
  exact C.wiredSeed_sourceObserved p fit W position code siteID edgeID portID table words good seeds number
    free count y hy pos hp q z slot path bank origin boxSlot offset physical j h i (passing j h i)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteAllTaskControls

/-! # All 37 signed-task control words in the actual published directory state

The real geometry output has 28 primary controls followed by nine sparse
argument controls. The reference-packet extension points to that output and
the directory reserves its compact demand stream below it.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA GeometryFrameEncoding ParseBatchSort
open Packing RoutingOutputs TeamContraction ProcessorSlots Diagonal.ExternalSew.FieldExport

variable {w d : ℕ}

/-- The native signed profile return retains the pointer encoded in its own reference
packet. The pointer addresses the same geometry controls as the literal circuit. -/
theorem BootResidence.selected_controlPointer (a : StartupArena) (u : Fin a.teams) (slot : ℕ)
    (packet : ReferencePacket w d) (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ)
    {F : Pins.ProcessorFields (a.operands u slot packet).layout} {f : BroadcastFrame} {A : AdviceLayout}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bits : List Bool} {bank : Bank w}
    {initial after : Memory w} {k : ℕ} {g : Fin k → Bool}
    (path : BootResidence (F := F) a u slot packet f A pub mac bits initial bank g after)
    (base : (pub 0).val = a.frame)
    (selected : packet.extension = signedProfileExtension task old D origin edges cells raw team subtotalWidth
      fresh profile gates outputs width off ell)
    (fit : controlsBase origin edges cells D.entries (D.teams*D.sites) < 2^w) :
    readings after (a.frame+92) = controlsBase origin edges cells D.entries (D.teams*D.sites) := by
  obtain ⟨_,_,_,_,boot,resident⟩ := path
  have ext := (resident_frames a u slot packet (Pins.extendGuess g) base boot resident).2 (61 : Fin 81)
  rw [base,Nat.add_assoc,show 31+(61 : Fin 81).val = 92 by decide,selected] at ext
  exact (congrArg Fin.val ext).trans (signedProfileExtension_controlPointer task old D _ _ _ _ _ _ _ _ _ _ _ _ _ fit)

/-- The entire 37-word control vector lies before the cube header placed at the
end of the signed geometry allocation. The output arity is the true cable prefix,
directory columns, private markers, controls and the remaining geometry words. -/
theorem taskControls_before_header (fresh profile gates width wordSize edges cells entries live remaining : ℕ) :
    let outputs := edges*3+(RoutingOutputs.count edges cells entries live+
      ((cells+(entries+cells))+(28+(9+remaining))))
    let origin := GeometryAdvice.Allocation.dest fresh profile gates outputs width
    controlsBase origin edges cells entries live+37 ≤
      GeometryAdvice.Allocation.stop fresh profile gates outputs width wordSize := by
  intro outputs origin
  have used : controlsBase origin edges cells entries live+37+remaining = origin+outputs := by
    dsimp [outputs,controlsBase,bases,RoutingOutputs.count]
    omega
  unfold GeometryAdvice.Allocation.stop GeometryAdvice.Allocation.packed GeometryAdvice.Allocation.dense
  change _ ≤ origin+outputs+_+_
  omega

/-- A common control vector at all absolute positions from zero through 36. -/
noncomputable def allTaskControls (task : SignedTaskArena.Layout) (bits : ℕ)
    (fits : ∀ i : Fin 37, task.controls i.val < 2^bits) (i : Fin 37) : Fin (2^bits) :=
  ⟨task.controls i.val,fits i⟩

/-- The literal circuit emits the caller's full allocated task geometry. Both contiguous
parts survive demand publication. This includes the two cell-bank words, the four
bundle ordinal operands, the sparse report bases and the fragment directory controls. -/
theorem profile_published_taskControls {S Z : Type*} [Fintype S] [Fintype Z]
    {s edges n cells e k b o origin frame next gap : ℕ} {profile placed : Memory w}
    (D : Directory.Layout) (task : SignedTaskArena.Layout) (fits : ∀ i : Fin 37, task.controls i.val < 2^b)
    (F : CellAddressCircuit.Fields s edges n cells e k b (S ⊕ Bool)) (hk : k ≤ b)
    (old : Fin D.entries → Fin s) (ports : Fin (D.teams*D.sites) → Fin n)
    (rest : VerifierNetwork.Frame (S ⊕ Bool) (Outputs o b)) (source : VerifierNetwork.Frame Z S) (input : Z → Bool)
    (width : b ≤ w) (lower : frame+112 ≤ next) (room : next+7*D.candidates ≤ origin)
    (place : (privateLayout frame origin edges cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (pointer : readings profile (frame+92) = controlsBase origin edges cells D.entries (D.teams*D.sites)) :
    let c := allTaskControls task b fits
    let head := fun i : Fin 28 => c (i.castAdd 9)
    let tail := fun i : Fin 9 => c (Fin.natAdd 28 i)
    let t := bases origin edges cells D.entries
    let rows := D.directory (Directory.ISA.placement (readings placed) t.privatePairs)
      (Directory.ISA.placement (readings placed) t.livePairs)
    let mem := readings (Directory.ISA.publish placed frame next rows)
    let addr := controlsBase origin edges cells D.entries (D.teams*D.sites)
    (∀ i, readings profile (origin+i.val) = value (fun j =>
      (controlEmitter F hk old ports (withControls tail rest) source head).eval input (i,j))) →
      mem (frame+92) = addr ∧ ∀ i : Fin 37, mem (addr+i.val) = task.controls i.val := by
  intro c head tail t rows mem addr out
  obtain ⟨primary,extra,_⟩ := sparse_argument_controls F hk old ports rest source head tail input origin profile width out
  obtain ⟨ptr,_⟩ := directoryPublished_controls D _ _ (fun i => task.controls i.val) lower room place pointer primary
  refine ⟨ptr,?_⟩
  have len : 7*rows.length ≤ 7*D.candidates := Nat.mul_le_mul_left 7 (D.directory_length_le _ _)
  have keep (i : Fin 37) : mem (addr+i.val) = readings profile (addr+i.val) :=
    congrArg Fin.val (directoryPublished_control (live := D.teams*D.sites) rows place lower (by omega) i.val)
  intro i
  rw [keep i]
  refine Fin.addCases (m := 28) (n := 9) (motive := fun j => readings profile (addr+j.val) = task.controls j.val)
    (fun j => primary j) (fun j => ?_) i
  have e : readings profile (addr+28+j.val) = task.controls (28+j.val) := extra j
  simpa only [Fin.val_natAdd,Nat.add_assoc] using e

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
