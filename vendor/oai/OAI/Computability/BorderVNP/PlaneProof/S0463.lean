module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0430B
public import OAI.Computability.BorderVNP.PlaneProof.S0456B
public import OAI.Computability.BorderVNP.PlaneProof.S0424B
public import OAI.Computability.BorderVNP.PlaneProof.S0423B
public import OAI.Computability.BorderVNP.PlaneProof.S0420B
public import OAI.Computability.BorderVNP.PlaneProof.S0438
public import OAI.Computability.BorderVNP.PlaneProof.S0435B
public import OAI.Computability.BorderVNP.PlaneProof.S0372
public import OAI.Computability.BorderVNP.PlaneProof.S0456
public import OAI.Computability.BorderVNP.PlaneProof.S0310
public import OAI.Computability.BorderVNP.PlaneProof.S0284
public import OAI.Computability.BorderVNP.PlaneProof.S0455
public import OAI.Computability.BorderVNP.PlaneProof.S0454B
public import OAI.Computability.BorderVNP.PlaneProof.S0418B
public import OAI.Computability.BorderVNP.PlaneProof.S0369

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeSeedBirthSuffix

/-! # The immutable seed-checker suffix on the actual sewn computation path

The same selected machine supplies every intermediate sparse row. At a chosen
tracked power occurrence, the input part of its immutable birth bank contains
precisely the original grouped grid words reconstructed from that path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Diagonal.CellEntries

/-- The stored birth input sees the occupied numerical port ordinals of
the native cover even when its capacity is stated as the original tile count. -/
theorem birthInput_portRows {D ne np nq : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (edge : N.Edge ↪ Fin ne) (old : P ↪ Fin np)
    (next : P ↪ Fin nq) (cap : nq=np) (same : ∀ i,(next i).val=(old i).val)
    (v : N.Site) (pr : Lineage (Inherited.incoming N v)) (a : PowerInput N) :
    birthInput N edge next v pr a=birthInput N edge old v pr a := by
  subst nq
  obtain rfl : next=old := DFunLike.ext _ _ fun z => Fin.ext (same z)
  rfl

end Packing.Inherited.Site.Lineage

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover Shortening Shortening.Adaptive BorderVNP.Epoch BorderVNP.Epoch.Round
open Packing Packing.Inherited Packing.DeckGrid Diagonal Diagonal.ExternalSew Diagonal.CellEntries
open TeamContraction GridHosts ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar Site.Lineage
open Diagonal.ExternalSew.RowTrace
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n g d copies w : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => tileCount (Fintype.card (Cube D)) d
variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
    (words : Pins S (d+1) (SelectedSchedule.boundary S (d+1)) w 0 → Bool)
local notation "state₀" => seedState S G d order position copies table words
local notation "grid₀" => seedBundle G (Fintype.card (Cube D)) d order position copies
local notation "group₀" => Equiv.toEmbedding (Equiv.refl (Fin (tileCount (Fintype.card (Cube D)) d)))
local notation "chan₀" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G (Fintype.card (Cube D)) d order position copies)
local notation "prog₀" => wiredSeedStatePrograms S W position code siteID edgeID portID copies table words

/-- Put the verified initialized grid state into the selected machine's state
type at level zero. -/
noncomputable abbrev seedMember {budget : ℕ → ℕ} (good : Good budget 0 (state₀)) :
    Admissible (Good (S := S) (start := d+1) (P := Fin tiles) (bits := fun _ => copies*inputBlockWidth r n axes d)
      (shape := SelectedSchedule.boundary S (d+1)) (w := w) budget) 0 :=
  ⟨state₀,good⟩

/-- At the selected seed the native birth input is the physical grouped-grid
incidence vector, including the true sparse cable numbering. -/
theorem wiredSeedState_birthInput (c : (grid₀).Site) (x : PowerInput grid₀) (j : Fin (incoming grid₀ c)) :
    birthInput (state₀).pack.layout (state₀).rows.edge group₀ c (prog₀ c) x j.val =
      inputWords grid₀ chan₀ group₀ c (fun u => x.edges u.val) (fun u => x.ports u.val) j := by
  let outer := portFintype (k := fan S) (P := Fin tiles) (b := 0)
  let old := wiredSeedPrograms W position code siteID edgeID portID copies
  have changed := birthInput_instance (Fin.fintype tiles) outer grid₀ chan₀ group₀ old c x
  have sparse := birthInput_numbered (state₀).pack.layout chan₀ group₀ c (prog₀ c)
    (state₀).rows.edge (congrArg Shortening.PublicCapacity.Shape.edges (gridShape_zero S d))
    (seedState_rows S G d order position copies table words).2 x
  exact (congrFun (sparse.trans changed) j.val).trans (dite_eq_left j.isLt)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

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
noncomputable local instance seedPowerTeams {j : ℕ} : Fintype (Port (fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (fan S) (Fin copies × Unit) j

local notation "terminal₀" => EnrichedOuterReplay.terminal C.machine y hy pos leaf₀ src₀ q z
local notation3 (prettyPrint := false) "edges₁" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (state₀).rows.edge
local notation "ports₁" => finProdFinEquiv.toEmbedding

variable {cn cd blocks cb ch ck cs : ℕ} {Cell : Type} [DecidableEq Cell] {cell : (EnrichedTape.network p fit position free count C.machine (seedMember (G := tapeTemplate p fit pins) (order := order) (copies := copies) (budget := budget) S position table words good) rfl q).Site → Cell}
    (slot : LiveBit (EnrichedTape.network p fit position free count C.machine (seedMember (G := tapeTemplate p fit pins) (order := order) (copies := copies) (budget := budget) S position table words good) rfl q) cell ↪ BorderVNP.Cube.Physical.Slot cn cd blocks (ch*cb))
    (path : Physical.Path (EnrichedTape.network p fit position free count C.machine (seedMember (G := tapeTemplate p fit pins) (order := order) (copies := copies) (budget := budget) S position table words good) rfl q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (tileCount (Fintype.card (Cube D)) d) => inputBlockWidth r (k+1) (Fintype.card (Cube D)) d))
    (w0 : PowerSlot (Port (fan S) (Fin copies × Unit) T) (PairedParameters k s) (Nat.clog 2 (r*(2*k+1)+1)))

/-- The immutable work length and input extent at the attained tracked owner
are the full repeated work and incidence widths of its original grid tile. -/
theorem Compiled.wiredSeed_path_birthShape :
    let idx := portEquiv (fan S) (Fin copies × Unit) T w0.1
    let c := (src₀ (z idx.1)).words.site (idx.2,w0.2)
    let pr := prog₁ ((terminal₀).words.site w0)
    pr.birth.work = copies*(W.seedSlab position code siteID edgeID portID c).stride ∧
      pr.birth.incoming = incoming grid₀ c := by
  intro idx c pr
  have host := EnrichedOuterReplay.terminal_power_site y hy pos C.machine leaf₀ src₀ q z w0
  have saved : pr.birth = (prog₀ c).birth := (congrArg (fun u => (last₀ u).birth) host).trans
    (C.machine.terminalPrivatePrograms_birth dir₀ number leaf₀ prog₀ q idx.1 c)
  have hw : pr.birth.work = copies*(W.seedSlab position code siteID edgeID portID c).stride :=
    congrArg Site.work saved
  have hi : pr.birth.incoming = incoming grid₀ c := congrArg Site.incoming saved
  exact ⟨hw,hi⟩

/-- Every suffix lane of the authentic retained seed checker reads the original
grouped input of this selected power occurrence on the very same sewn path. -/
theorem Compiled.wiredSeed_path_birthSuffix :
    let idx := portEquiv (fan S) (Fin copies × Unit) T w0.1
    let c := (src₀ (z idx.1)).words.site (idx.2,w0.2)
    let v := (terminal₀).words.site w0
    let pr := prog₁ v
    let x := atPathHost net₀ slot path bank v
    let current := inputWords net₀ edges₁ ports₁ v (fun u => x.edges u.val) (fun u => x.ports u.val) ∘ Fin.cast pr.size
    let original := EnrichedTape.pathBundleInput p fit W position free count C.machine leaf₀ rfl y hy pos hp.block q z slot path bank w0
    ∀ (work : Fin pr.birth.work → Bool) (birthBank : ℕ → Bool),
      (∀ u : Fin pr.birth.incoming, birthBank (pr.birth.work+u.val) =
        bits work (pr.retention.readInput current) (pr.birth.work+u.val)) →
      ∀ j : Fin (incoming grid₀ c), birthBank (copies*(W.seedSlab position code siteID edgeID portID c).stride+j.val) =
      inputWords grid₀ chan₀ group₀ c (fun u => original.edges u.val) (fun u => original.ports u.val) j := by
  intro idx c v pr x current original work birthBank authentic j
  let terminalInput := enrichedPathPowerInput G₁ axes d order position count C.machine leaf₀ rfl hp.block q slot path bank v
  have first := enrichedSewn_path_birthInput G₁ axes d order position count C.machine leaf₀ rfl dir₀ number prog₀
    (port₀ T) hp q slot path bank v
  have later := C.machine.historyPrivatePrograms_birthInput y hy pos dir₀ port₀ (C.privateFieldRows key₀ seeds)
    number leaf₀ prog₀ src₀ T le_rfl z q w0 terminalInput
  have old := wiredSeedState_birthInput S W position code siteID edgeID portID table words c original j
  have numeric := birthInput_portRows (leaf₀).val.pack.layout (leaf₀).val.rows.edge group₀ key₀
    (seedPortCount (D := D) d).symm (fun _ => rfl) c (prog₀ c) original
  obtain ⟨hw,hi⟩ := C.wiredSeed_path_birthShape p fit W position code siteID edgeID portID table words good
    seeds number free count y hy pos hp q z w0
  have read := birthBank_input net₀ edges₁ ports₁ v pr x work (Fin.cast hi.symm j)
  rw [←hw]
  exact (authentic (Fin.cast hi.symm j)).trans (read.trans ((congrFun (first.trans (later.trans numeric)) j.val).trans old))

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCheckedBirthWindow

/-! # Original work and observations inside a passing physical cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing CellAddresses BottomReports Inherited Site.Programs Diagonal.CellEntries CellSparse
open DiagonalTallyCellReports DeckGrid.WiredWitness
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0248 (bits_left)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0345 (read_prefix off_fits)

variable {D N₀ ns ne np n d blocks b h K s : ℕ} {P J Param Gadget Team : Type} [Fintype P]
    {widths : P → ℕ} (N : Network D P widths) (cell : N.Site → Fin N₀)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports widths)
    (number : Gadget ↪ ℕ) (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N edgeID portID state (tags z) number (carryPred host (birthPredicate slabs mult z)))
    (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin N₀) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    (ok : CorePassed N cell siteID edgeID portID state host slabs mult birthWidth owners slot ports number tags model q raw)

local notation3 (prettyPrint := false) "size" => placedSize N state
local notation3 (prettyPrint := false) "supply" => pathSupply N cell edgeID portID owners slot ports
local notation3 (prettyPrint := false) "z₀" => extractBottom N cell siteID size owners slabs mult
  (fun (_ : Routed (b:=b) (s:=s) owners) j => retainedLocation N state host slabs mult birthWidth j) q raw
local notation3 (prettyPrint := false) "g₀" c => privateWires N cell size c (raw c)
local notation3 (prettyPrint := false) "u₀" c => privateStaging N cell size c (raw c)
local notation3 (prettyPrint := false) "path₀" => rawPath N cell edgeID state owners q raw

include ok in
/-- Read the successful original observation on this precise recovered routed
path, using the original work in the raw physical cell before picking its report. -/
theorem CorePassed.raw_birth_observed (v : N.Site) :
    let L := state v
    let input := inputWords N edgeID portID v (pathEdges slot path₀ v) (fun f => ports f.val) ∘ Fin.cast L.size
    let work := rawBirth N cell siteID state raw v
    (L.birth.observe (bits work (L.retention.readInput input))).isSome = true := by
  intro L input work
  let c := cell v
  let u : {v : N.Site // cell v=c} := ⟨v,rfl⟩
  let read := tagReadAt N cell edgeID portID state host slabs mult owners supply number tags model z₀ q c (g₀ c) u
  let localInput := Placement.canonical N cell c edgeID portID u (g₀ c) (supply q c) ∘ Fin.cast L.size
  obtain ⟨alive,placed⟩ := ok.2 c u
  have same : work = read.work :=
    (congrArg L.originalWord placed).trans (L.originalWord_complete localInput read.work)
  have observed := (read.read read.work read.observations read.chosen).mpr ⟨alive,rfl,rfl⟩
  have localWords : localInput = input := by
    change (inputWords N edgeID portID v (localWire N cell edgeID portID owners supply q c (g₀ c) u)
      (localPort N cell edgeID portID owners supply q c u)) ∘ Fin.cast L.size = _
    rw [localWire_path,localPort_path]
  rw [same,←localWords,observed]
  rfl

/-- Every original work bit is read from its physical site interval in the
whole cell bank, including when the validator has appended the report tape. -/
theorem raw_birth_lookup (v : N.Site) (supplyBits : Fin (suppliedSize N cell (cell v)) → Bool)
    (tail : List Bool) (k : Fin (state v).birth.work) :
    let c := cell v
    let physical := bank N cell c size (g₀ c) (u₀ c) supplyBits ++ tail
    lookup physical (siteBase N cell c siteID size ⟨v,rfl⟩ + k.val) =
      rawBirth N cell siteID state raw v k := by
  intro c physical
  let u : {j : N.Site // cell j=c} := ⟨v,rfl⟩
  let L := state v
  let i := (k.castLE L.retention.work_le).castAdd L.program.incoming
  have bound := (Nat.add_lt_add_left i.isLt (siteBase N cell c siteID size u)).trans_le
    (off_fits N cell c siteID (fun j => (state j).program) u)
  exact (read_prefix N cell c (fun j => (state j).program) (g₀ c) (u₀ c) supplyBits tail _ bound).trans
    (site_at N cell c size siteID (g₀ c) (u₀ c) supplyBits u i)

include birthWidth in
/-- Each retained original verifier copy reads its actual physical private
region, including all staged uses, and its independent bottom digits. The
extra tape and the pulled-back incidence inputs may be arbitrary here. -/
theorem raw_birth_copy_window (j : J) (tail : List Bool)
    (input : Fin (state (host j)).birth.incoming → Bool) :
    let v := host j
    let c := cell v
    let base := siteBase N cell c siteID size ⟨v,rfl⟩
    let physical := lookup (bank N cell c size (g₀ c) (u₀ c) (supply q c) ++ tail)
    let original := bits (rawBirth N cell siteID state raw v) input
    (∀ (i : Fin (mult j)) (k : Fin (slabs j).stride),
      physical (base+i.val*(slabs j).stride+k.val) = original (i.val*(slabs j).stride+k.val)) ∧
    (∀ (i : Fin (mult j)) (k : Fin (slabs j).guessed),
      original (i.val*(slabs j).stride+k.val)=z₀ j i k) := by
  intro v c base physical original
  have digit {k : ℕ} (hk : k < (slabs j).stride) (i : Fin (mult j)) :
      i.val*(slabs j).stride+k < (state v).birth.work := by
    rw [birthWidth]
    exact (Nat.add_lt_add_left hk _).trans_le (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ i.isLt)
  constructor
  · intro i k
    let a : Fin (state v).birth.work := ⟨_,digit k.isLt i⟩
    rw [Nat.add_assoc]
    exact (raw_birth_lookup N cell siteID state raw v (supply q c) tail a).trans
      (bits_left (rawBirth N cell siteID state raw v) input a).symm
  · intro i k
    have hs : k.val < (slabs j).stride := by
      have fit := (slabs j).fineFits
      have hk := k.isLt
      simp only [Slab.stride,Slab.orig,bottomStride]
      omega
    let a : Fin (state v).birth.work := ⟨_,digit hs i⟩
    have eq := extracted_compatible slabs mult N cell siteID state host birthWidth owners q raw v j rfl i k
    rw [extendWork,dite_eq_left a.isLt] at eq
    exact (bits_left (rawBirth N cell siteID state raw v) input a).trans eq

include ok in
/-- A full returning private core and a physically passing checked report
supply the immutable observation and every rebased report row of this original
host on the decoded path. The original work is read from the actual raw bits. -/
noncomputable def CorePassed.retainedReport (j : J) (D₀ : Directory) (b₀ : Bundle)
    {l : ReportLayout} (out : ReportCell l) (preRows postRows : List Bundle)
    (record : ReportBundle) (before after : List ReportBundle) (parts : out.bundles=before++record::after)
    (prefixCount : (preRows.map Bundle.useBits).sum=(before.map ReportBundle.useCount).sum) :
    let v := host j
    let c := cell v
    let pre := bank N cell c size (g₀ c) (u₀ c) (supply q c)
    let base := siteBase N cell c siteID size ⟨v,rfl⟩
    let input := inputWords N edgeID portID v (pathEdges slot path₀ v) (fun f => ports f.val) ∘ Fin.cast (state v).size
    let original := bits (rawBirth N cell siteID state raw v) ((state v).retention.readInput input)
    pre.length=out.privateWires+out.supplied →
    b₀.header.boxBase=base ∧ b₀.header.orig=(slabs j).orig ∧ b₀.header.cap=(slabs j).capReport ∧
      b₀.header.copies=mult j →
    ∀ obs, (appendRows D₀ (supplements (pre.length+l.gadgets*l.countWidth) (preRows++b₀::postRows))).guardedObservations
      (lookup (pre++out.bits))=some obs →
    SeedBirthReceipt (mult j) base (slabs j) (state v).birth b₀.factors record (lookup (pre++out.bits)) (z₀ j) l original := by
  intro v c pre base input original extent header obs accepted
  obtain ⟨window,digits⟩ := raw_birth_copy_window N cell siteID edgeID portID state host slabs mult birthWidth owners slot ports
    q raw j out.bits ((state v).retention.readInput input)
  exact SeedBirthReceipt.ofDirectory record out before after parts pre extent D₀ preRows postRows b₀ header rfl prefixCount
    accepted (z₀ j) original window digits
    (CorePassed.raw_birth_observed N cell siteID edgeID portID state host slabs mult birthWidth owners slot ports
      number tags model q raw ok v)

include ok in
/-- Obtain the receipt at any original row of the decoded stable global
directory. Its chronological neighbors and cursor follow from the original
row enumeration, also when two bundles have identical contents. -/
theorem CorePassed.groupedSeedReport {M₀ : ℕ} (origin : Fin M₀ → J) (j : Fin M₀)
    (D₀ : Directory) (source : Fin M₀ → Bundle) (record : Fin M₀ → ReportBundle)
    {l : ReportLayout} (out : ReportCell l) (width : ∀ a,(record a).useCount=(source a).useBits) :
    let v := host (origin j)
    let c := cell v
    let pre := bank N cell c size (g₀ c) (u₀ c) (supply q c)
    let base := siteBase N cell c siteID size ⟨v,rfl⟩
    let sourceRows := BundleDirectory.sourceRows (fun a => cell (host (origin a))) c.val
    let input := inputWords N edgeID portID v (pathEdges slot path₀ v) (fun f => ports f.val) ∘ Fin.cast (state v).size
    let original := bits (rawBirth N cell siteID state raw v) ((state v).retention.readInput input)
    out.bundles=sourceRows.map record → pre.length=out.privateWires+out.supplied →
    (source j).header.boxBase=base ∧ (source j).header.orig=(slabs (origin j)).orig ∧
      (source j).header.cap=(slabs (origin j)).capReport ∧ (source j).header.copies=mult (origin j) →
    ∀ obs, (appendRows D₀ (supplements (pre.length+l.gadgets*l.countWidth) (sourceRows.map source))).guardedObservations
      (lookup (pre++out.bits))=some obs →
    Nonempty (SeedBirthReceipt (mult (origin j)) base (slabs (origin j)) (state v).birth (source j).factors (record j)
      (lookup (pre++out.bits)) (z₀ (origin j)) l original) := by
  intro v c pre base order input original grouped extent header obs accepted
  have member : j ∈ order := BundleDirectory.mem_sourceRows.mpr rfl
  obtain ⟨prior,later,split⟩ := List.append_of_mem member
  have parts : out.bundles=prior.map record++record j::later.map record := by
    rw [grouped,split,List.map_append,List.map_cons]
  have sizes : ((prior.map source).map Bundle.useBits).sum=((prior.map record).map ReportBundle.useCount).sum := by
    simp only [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun _ _ => (width _).symm)
  refine ⟨CorePassed.retainedReport N cell siteID edgeID portID state host slabs mult birthWidth owners slot ports number
    tags model q raw ok (origin j) D₀ (source j) out (prior.map source) (later.map source) (record j)
    (prior.map record) (later.map record) parts sizes extent header obs ?_⟩
  simpa only [split,List.map_append,List.map_cons] using accepted

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalNumberedReadback

/-! # Recovering a numbered packet subtotal from the routed path and its owners -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PacketPlacement

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical
open scoped Classical

variable {D n d b h K s B T H U : ℕ} {P Team Param Gadget : Type}
    {bits : P → ℕ} {N : Network D P bits} [Fintype Team] [Fintype Param]

/-- Reading the same path and the same team for each group suffices to
recover every entry of the numbered, current-owner subtotal. -/
theorem read_nativeRow (packet : PacketPlacement Team n d b h K N) (t : Tracked Team Param Gadget B N)
    (x : Ports bits) (pos : TableEntry n b h K s → Gadget) (u : packet.Passing t x pos)
    (team : Team ≃ Fin T) (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U)
    (a : Path N packet.cell n d packet.blocks b h K s) (owners : Fin d → Fin T)
    (path : u.val = a) (assigned : team ∘ packet.team a.2.2.2.1 = owners) :
    physicalRow packet.slot (numberTables param scalar t.tags) x (fun _ => scalar ∘ pos)
      (t.words.number team param scalar) packet.label owners a = packet.nativeRow t x pos u team param scalar := by
  rw [nativeRow, path, assigned]

end Diagonal.CellEntries.PacketPlacement


namespace Cube.Physical.NativeAssignments.CoreDirectory

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries
open scoped Classical

variable {D n d blocks b h K s r w H U : ℕ} {P J Team Param Gadget Hidden : Type}
    [Fintype P] [Fintype Team] [Fintype Param] {bits : P → ℕ} {N : Network D P bits}

/-- Counts computed from the independent work bits and cube path in the
receiver's original routed input, with the team assignment of that input. -/
noncomputable def recoveredRow (B : CoreDirectory N n d blocks b h K r)
    (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (widths : ∀ j, (B.programs (host j)).birth.work = mult j*(slabs j).stride)
    (hidden : BottomChoices slabs mult ≃ Hidden) (source : Hidden → Tracked Team Param Gadget w N)
    (x : Ports bits) (pos : TableEntry n b h K s → Gadget) (label : Fin B.cells → Label (n+1) d)
    (team : Team ≃ Fin (r+1)) (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U)
    (v : B.Route s × B.Bank) : Fin (r+1) → Fin (H+U) → ℕ :=
  let z := hidden (extractBottom N B.cell B.siteID (placedSize N B.programs) B.owners slabs mult
    (fun _ j => retainedLocation N B.programs host slabs mult widths j) v.1.val v.2)
  let path := rawPath N B.cell B.edgeID B.programs B.owners v.1.val v.2
  physicalRow B.slot (numberTables param scalar (source z).tags) x (fun _ => scalar ∘ pos)
    ((source z).words.number team param scalar) label (B.owners v.1.val.1) path

/-- The two coordinates recovered by the guard determine both the scalar
and the parameter subtotal of each individual receiver. -/
theorem recoveredRow_of_read (B : CoreDirectory N n d blocks b h K r)
    (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (widths : ∀ j, (B.programs (host j)).birth.work = mult j*(slabs j).stride)
    (hidden : BottomChoices slabs mult ≃ Hidden) (source : Hidden → Tracked Team Param Gadget w N)
    (x : Ports bits) (pos : TableEntry n b h K s → Gadget) (label : Fin B.cells → Label (n+1) d)
    (team : Team ≃ Fin (r+1)) (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U)
    (v : B.Route s × B.Bank)
    (z : Hidden) (a : Path N B.cell n d blocks b h K s)
    (read : B.Reads host slabs mult widths hidden v z a) :
    B.recoveredRow host slabs mult widths hidden source x pos label team param scalar v =
    physicalRow B.slot (numberTables param scalar (source z).tags) x (fun _ => scalar ∘ pos)
      ((source z).words.number team param scalar) label (B.owners a.2.2.2.1) a := by
  obtain ⟨hz, ha⟩ := read
  subst z a
  rfl

/-- The packet placement in original batch indices represented by a
native directory with this scalar-label table and team numbering. -/
noncomputable def packetView (B : CoreDirectory N n d blocks b h K r) (label : Fin B.cells → Label (n+1) d)
    (team : Team ≃ Fin (r+1)) : PacketPlacement Team n d b h K N where
  Cell := Fin B.cells
  cell := B.cell
  blocks := blocks
  slot := B.slot
  label := label
  team := fun sel g => team.symm (B.owners sel g)

/-- Transport a returned private read to the original packet's row. Taking
the equality of placements first keeps all dependent path coordinates on
the same cell set and occupied-slot embedding. -/
theorem recoveredRow_on_packet (B : CoreDirectory N n d blocks b h K r)
    (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (widths : ∀ j, (B.programs (host j)).birth.work = mult j*(slabs j).stride)
    (hidden : BottomChoices slabs mult ≃ Hidden) (source : Hidden → Tracked Team Param Gadget w N)
    (x : Ports bits) (pos : TableEntry n b h K s → Gadget) (label : Fin B.cells → Label (n+1) d)
    (team : Team ≃ Fin (r+1)) (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U)
    (v : B.Route s × B.Bank) (packet : PacketPlacement Team n d b h K N) (same : packet = B.packetView label team)
    (z : Hidden) (u : packet.Passing (source z) x pos)
    (presentation : B.Passing (source z).tags x pos = packet.Passing (source z) x pos)
    (read : B.Reads host slabs mult widths hidden v z ((Equiv.cast presentation).symm u).val) :
    B.recoveredRow host slabs mult widths hidden source x pos label team param scalar v =
      packet.nativeRow (source z) x pos u team param scalar := by
  subst packet
  let a := ((Equiv.cast presentation).symm u).val
  refine (B.recoveredRow_of_read host slabs mult widths hidden source x pos label team param scalar v z a read).trans ?_
  refine (B.packetView label team).read_nativeRow (source z) x pos u team param scalar a (B.owners a.2.2.2.1) rfl ?_
  exact funext fun g => team.apply_symm_apply _

end Cube.Physical.NativeAssignments.CoreDirectory

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Diagonal Diagonal.CellEntries BorderVNP.Cube Cube.Physical NativeAssignments Packing.Inherited
open scoped Classical

variable {D C sv ne np r : ℕ} {P K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (site : N.Site ↪ Fin sv)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (state : Site.Programs N)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (bounds : dir.DestinationBounds) (cube : FixedCube K)
    {d : ℕ} (hd : 0<d) {volume : ℝ} {cap : ℕ}

local notation "list" => rows N cell edge port dir old live gap
local notation "recv" => receiver N cell edge port dir old live gap bounds
local notation3 (prettyPrint := false) "cost" => fun i : Fin (list).length => (list)[i.val].width

/-- The layout used by the original tagged expansion is exactly the native
directory's occupied slots, scan labels, and transported greedy teams. -/
theorem packet_eq_directoryView {Team : Type}
    (budget : PackedLabelBudget N cell recv cost volume cap (d^(cube.pred+1)))
    (team : Team ≃ Fin (r+1)) :
    let placed := packet N cell edge port dir old live gap bounds cube team.symm hd budget
    placed = (checkedDirectory (r:=r) N cell site edge port state dir old live gap bounds cube hd budget).packetView
      placed.label team := rfl

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedPublishedInputs

/-! # All scheduler input banks on a physically published signed profile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs LocalRow

variable {w d : ℕ} (task : SignedTaskArena.Layout) (a : StartupArena) (u : Fin a.teams)
    (slot : ℕ) (p : ReferencePacket w d)

/-- Updating ordinary operand nine to the seven-word demand stream commutes
with installing the cube's allocator controls. -/
theorem withDemandBase_routeBank (other : Arg → Word w) (next : ℕ) :
    withDemandBase (task.routeBank a.frame other) next = task.routeBank a.frame (withDemandBase other next) := by
  funext j
  by_cases h : j=9
  · subst j
    simp [withDemandBase,SignedTaskArena.Layout.routeBank,SignedTaskArena.Layout.bootOperand,CubeArena.Layout.bootOperand]
  · simp only [withDemandBase,Function.update_of_ne h,SignedTaskArena.Layout.routeBank]

variable {k : ℕ} {f : BroadcastFrame} {advice : AdviceLayout} {mac : TeamOpcode.Macros w 8}
    {bits : List Bool} {bank : Bank w} {initial prof placed : Memory w} {g : Fin k → Bool}

set_option maxHeartbeats 1200000 in
/-- The actual writer's demand-base update and directory publication preserve
the copied pin source, reference packet, raw header and all five table pointers.
The pointer count can be chosen later from the real published descriptors. -/
theorem BootResidence.signedPublishedInputs (other : Arg → Word w) (origin edges cells gap : ℕ)
    (dir : Directory.Layout) (dst : f.dst=a.broadcastBase) (len : bits.length=a.header)
    (room : task.cube.stop<2^w) (reserve : a.next+7*dir.candidates≤origin) :
    let B := a.operands u slot p
    let pub := B.bank (core (withDemandBase (task.routeBank a.frame other) a.next) origin edges cells)
    let pl := privateLayout a.frame origin edges cells dir.entries dir.description gap
    let tabs := bases origin edges cells dir.entries
    let rows := dir.directory (Directory.ISA.placement (readings placed) tabs.privatePairs)
      (Directory.ISA.placement (readings placed) tabs.livePairs)
    let out := Directory.ISA.publish placed a.frame a.next rows
    B.Fits w → ∀ (F : Pins.ProcessorFields B.layout),
    BootResidence (F:=F) a u slot p f advice pub mac bits initial bank g prof →
    pl.Image (readings prof) dir.entries (readings placed) →
    ProfileRouteInputs F f pub (Pins.extendGuess g) out ∧ BootPins pub f p.extension bits out ∧
      F.header.length=(pub 0).val ∧ ∀ count, TablePointers (task.cube.table a.frame count) (readings out) := by
  intro B pub pl tabs rows out fits F path img
  have base : (pub 0).val=a.frame := B.frameBase_word _ fits
  refine ⟨path.demandInputs a u slot p base dir img reserve,
    path.publishedPins a u slot p base dst len dir img ((Nat.le_add_right ..).trans reserve),
    (routeInput_room a u slot p F).1.trans base.symm,?_⟩
  have same : pub = B.bank (core (task.routeBank a.frame (withDemandBase other a.next)) origin edges cells) :=
    congrArg (fun reg => B.bank (core reg origin edges cells)) (withDemandBase_routeBank task a other a.next)
  rw [same] at path
  intro count
  exact path.demandPointers task a u slot p count (withDemandBase other a.next) origin edges cells room fits img
    ((Nat.le_add_right ..).trans reserve) rows

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
