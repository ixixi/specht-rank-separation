module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0469B
public import OAI.Computability.BorderVNP.PlaneProof.S0463B
public import OAI.Computability.BorderVNP.PlaneProof.S0471B
public import OAI.Computability.BorderVNP.PlaneProof.S0336

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedCorePacketOwners

/-! # The greedy packet owner on a selected signed history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pins link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation3 (prettyPrint := false) "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation3 (prettyPrint := false) "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "C" => plan.compiled
local notation3 (prettyPrint := false) "mass" => initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "budget" => boundaryBudget S mass
local notation3 (prettyPrint := false) "word₀" => 60*logWidth r (k+1)
local notation3 (prettyPrint := false) "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local notation3 (prettyPrint := false) "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation3 (prettyPrint := false) "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "baseProg" => Boundary.wiredSeedStatePrograms S W position code sites edges ports copies table words
local notation3 (prettyPrint := false) "source" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf rfl
local notation3 (prettyPrint := false) "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "rows" => (C).privateSiteRows key seeds
local notation3 (prettyPrint := false) "oldPorts" => privatePorts S key
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
local notation3 (prettyPrint := false) "lastProgs" => (C).machine.terminalPrivatePrograms rows (num ∘ pos) leaf baseProg q
local notation3 (prettyPrint := false) "programs" => enrichedSewnPrograms G₁ axes d order position count M leaf rfl (Flat.portRows T (oldPorts T))
  hp q lastProgs
local notation3 (prettyPrint := false) "slabs" => fun j : Fin ((fan S)^T) × (Fin axes → Deck (d+2)) => W.seedSlab position code sites edges ports j.2
local notation3 (prettyPrint := false) "hidden" => W.bottomChoicesEquiv position edges slabs (fun _ => rfl)

open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ)

local notation3 (prettyPrint := false) "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local notation3 (prettyPrint := false) "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((lastState).route.origin v))
local notation3 (prettyPrint := false) "edge" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local notation3 (prettyPrint := false) "port" => (finProdFinEquiv.toEmbedding : FreeBlock R tiles ↪ Fin ((R+1)*tiles))
local notation3 (prettyPrint := false) "original" => originalDescriptionRows M leaf q deliveries rfl order
local notation3 (prettyPrint := false) "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local notation3 (prettyPrint := false) "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q
local notation3 (prettyPrint := false) "allRows" => calibrated G₀ lit order position W code sites edges ports table words good
local notation3 (prettyPrint := false) "rowBudget" => (allRows).choose_spec q number edge port gap
local notation3 (prettyPrint := false) "demandRows" => RoutingOutputs.NativeDemands.rows net cell edge port deliveries original live gap
local notation3 (prettyPrint := false) "recv" => RoutingOutputs.NativeDemands.receiver net cell edge port deliveries original live gap (allRows).choose
local notation3 (prettyPrint := false) "weight" => fun z : Fin (demandRows).length => (demandRows)[z.val].width

local notation3 (prettyPrint := false) "core" => plan.signedCoreDirectory (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

/-- At any signed history, the owner read from its semantic core directory is the actual
greedy owner computed from the same packet labels, native receivers and row widths. -/
theorem signedCore_packetOwners :
    (core).owners = BorderVNP.Cube.Physical.greedyOwner R cube.b cube.width (packed).label recv weight := by
  exact RoutingOutputs.NativeDemands.checkedDirectory_packetOwners net cell (lastState).rows.site edge port programs
    deliveries original live gap (allRows).choose cube hd
    (SewnTape.teamNumber (fan S) T copies R count).symm rowBudget

/-- The same semantic owner table reads the mean label from the complete original
native cell roster before applying the greedy team assignment. -/
theorem signedCore_meanOwner :
    (core).owners = BorderVNP.Cube.Physical.greedyOwner R cube.b cube.width
      (meanPackedLabel net cell recv weight (List.finRange cells) cube.pred (BorderVNP.Cube.alphabet α (k+1)) hd)
      recv weight := rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPublishedRowLocations

/-! # The original demand ordinals in the installed private-placement output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Directory Directory.PrivateBank
open scoped Classical

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
    {s d k w word : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (F : Fields s ne np C d k w σ) (x : σ → Bool) (head origin : ℕ) (before after : ℕ → ℕ)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (width : ∀ p, bits (live p)=dir.block)
    (img : Image F (siteID ∘ old) (portID ∘ live ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout head origin ne C dir.entries dir.description gap).Image before dir.entries after)
    (room : (privateLayout head origin ne C dir.entries dir.description gap).Fits word before)
    (bounds : dir.DestinationBounds)

local notation3 (prettyPrint := false) "native" => rows N cell edgeID portID dir old live gap
local notation3 (prettyPrint := false) "recv" => receiver N cell edgeID portID dir old live gap bounds
local notation3 (prettyPrint := false) "span" => fun i : Fin (native).length => (native)[i.val].width
local notation3 (prettyPrint := false) "base" => bases origin ne C dir.entries
local notation3 (prettyPrint := false) "pp" => ISA.placement after (base).privatePairs
local notation3 (prettyPrint := false) "lp" => ISA.placement after (base).livePairs

include net code fit width img run room in
/-- Recover the locations of the native operands in the directory emitted by this
geometry and private placement. Its compacted row numbers are the original demand
ordinals even when one opaque descriptor occupies several rows. -/
noncomputable def publishedRowLocations :
    RowLocations (dir.directory pp lp) Fin.val recv span := by
  let loc (emitted : List Row) := RowLocations emitted Fin.val recv span
  have same := rows_eq_native N cell edgeID portID dir old live gap aux siteID F x head origin before after
    net code fit bounds width img run room
  exact (congrArg loc same).mp (rowLocations N cell edgeID portID dir old live gap bounds)

private theorem sameOrdinal {source target : List Row} {receiver : Fin source.length → Fin C}
    {size : Fin source.length → ℕ} (same : source=target) (origin : RowLocations source Fin.val receiver size)
    (ordered : ∀ i, (origin.ordinal i).val=i.val) (i : Fin target.length) :
    (((congrArg (fun data => RowLocations data Fin.val receiver size) same).mp origin).ordinal i).val=i.val := by
  subst target
  exact ordered i

/-- The physical output uses the native order on the occupied delivery rows. -/
theorem publishedRowLocations_ordinal (i : Fin (dir.directory pp lp).length) :
    ((publishedRowLocations N cell edgeID portID dir old live gap aux siteID F x head origin before after
      net code fit width img run room bounds).ordinal i).val=i.val :=
  sameOrdinal (rows_eq_native N cell edgeID portID dir old live gap aux siteID F x head origin before after
    net code fit bounds width img run room) (rowLocations N cell edgeID portID dir old live gap bounds) (fun _ => rfl) i

include net code fit width img run room in
/-- The two words actually written for a private descriptor are its original
cell number and its bank-relative destination, including a zero-width descriptor
which contributes no occupied directory row. -/
theorem publishedPrivatePlacement (j : Fin dir.entries) :
    pp j.val = ((cell (old j)).val,(destination N cell edgeID portID dir old live gap (.inl j)).2) :=
  placed_destination N cell edgeID portID dir old live gap aux siteID F x head origin before after
    net code fit width img run room (.inl j)

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometrySignedSourceDestination

/-! # The numerical slot of a signed template reference at its native receiving cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses Directory Directory.PrivateBank RoutingISA
open scoped Classical

/-- Every native private destination consists of the supplied prefix, the report gap,
and the earlier original rows in this cell, even for an empty description. -/
theorem private_displacement {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (dir : Directory.Layout) (host : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (old : ℕ → ℕ) (names : ∀ i : Fin dir.entries, old i.val=(cell (host i)).val) (j : Fin dir.entries) :
    (destination N cell edge port dir host live gap (.inl j)).2 =
      suppliedSize N cell (cell (host j))+gap+PrivatePlacement.prefixCounts old dir.description j.val (cell (host j)).val := by
  let sc := Sum.elim (fun x : SuppliedWord N cell => x.1) (id : Fin C → Fin C)
  let sizes := Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap)
  let key := reserveID (C:=C) (suppliedID N cell edge port)
  have placed := base_private sc (cell ∘ host) key sizes dir.description old names j
  have volume : DataSlabs.size sc sizes (cell (host j))=suppliedSize N cell (cell (host j))+gap := by
    rw [show DataSlabs.size sc sizes _=_ from reservedSize (fun x : SuppliedWord N cell => x.1)
      (supplyWidth N cell) gap (cell (host j)),dataSlabs_size]
  exact placed.trans (congrArg (· + _) volume)

end Packing.RoutingOutputs.NativeDemands

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse CellSparse.Packet
open CellSparse.Packet.Source FinalReports SiteWords RoutingISA CellPacket
open Packing.CellAddresses Packing.CellAddressPhysical Packing.CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

/-- Reading an original reference through the genuine signed template gives the
absolute bank address computed from the named terminal network's native destination.
The address is independent of the saved history bus and scalar-reader payload. -/
theorem template_native_destination {s : Shape} {n C d k w t D a : ℕ} {Z H R B I P : Type}
    [Fintype Z] [Fintype H] [Fintype R] [Fintype B] [Fintype P] {bits : P → ℕ}
    (dir : Directory.Layout) (F : Fields s.sites s.edges n C d k w Z) (occupied : Fin s.edges → Z)
    (portUsed : Fin n → Bool) (boxes : Fin s.sites → List (Source.Box (Fin dir.entries)))
    (bus : Frame (Z ⊕ H) (FrozenTape.Pins R B t)) (entry : Fin dir.entries → Fin s.sites)
    (arena stride gap g digits : ℕ) (valid : Z) (z : Z → Bool) (saved : H → Bool)
    (T : LiveWords.Template (Spare.Field C g digits (Fin dir.entries)) I (Fin dir.entries) a (C+1))
    (read : Fin a → I → ℕ) (N : Network D P bits) (cell : N.Site → Fin C) (state : N.Site → Site)
    (sid : N.Site ↪ Fin s.sites) (eid : N.Edge ↪ Fin s.edges) (pid : P ↪ Fin n)
    (phys : Represents N cell (fun v => (state v).size) sid eid pid F z)
    (sizes : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^w)
    (host : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (names : ∀ j, entry j=sid (host j)) (fits : arena+C*stride<2^w)
    (extents : ∀ c : Fin C, Nat.le (suppliedSize N cell c+gap+dir.entries*dir.description) stride) (j : Fin dir.entries) :
    let packet := liveFrame F boxes entry arena stride gap dir.description g digits
    let args := (Terminal.feeds (s:=s) F occupied portUsed boxes bus packet valid).arguments (Sum.elim z saved)
    T.arguments args read (.inl (.inr j)) =
      arena+(cell (host j)).val*stride+(RoutingOutputs.NativeDemands.destination N cell eid pid dir host live gap (.inl j)).2 := by
  intro packet args
  let c := cell (host j)
  let old := fun i : ℕ => if h : i<dir.entries then (cell (host ⟨i,h⟩)).val else 0
  have owners (i : Fin dir.entries) : old i.val=(cell (host i)).val := dite_eq_left i.isLt
  have displacement := RoutingOutputs.NativeDemands.private_displacement N cell eid pid dir host live gap old owners j
  have interval := RoutingOutputs.NativeDemands.private_description_interval N cell eid pid dir host live gap j
  have offset : (RoutingOutputs.NativeDemands.destination N cell eid pid dir host live gap (.inl j)).2 ≤ stride :=
    (Nat.le_add_right ..).trans (interval.2.trans (extents c))
  have endWord := Nat.mul_le_mul_right stride (show c.val+1≤C from c.isLt)
  rw [Nat.succ_mul] at endWord
  have limit : arena+stride*c.val+suppliedSize N cell c+gap+PrivatePlacement.prefixCounts old dir.description j.val c.val<2^w := by
    rw [Nat.mul_comm stride c.val]
    change (RoutingOutputs.NativeDemands.destination N cell eid pid dir host live gap (.inl j)).2 =
      suppliedSize N cell c+gap+PrivatePlacement.prefixCounts old dir.description j.val c.val at displacement
    omega
  have strideBound : stride < 2^w := (Nat.le_mul_of_pos_left stride (Nat.zero_lt_of_lt c.isLt)).trans_lt
    ((Nat.le_add_left ..).trans_lt fits)
  have volume : dir.entries*dir.description<2^w :=
    ((Nat.le_add_left ..).trans (extents c)).trans_lt strideBound
  have len : dir.description≤dir.entries*dir.description := Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt j.isLt)
  have mask (u : Fin C) : (∑ i : Fin dir.entries, if cell (host i)=u then dir.description else 0)<2^w := by
    have bound : (∑ i : Fin dir.entries, if cell (host i)=u then dir.description else 0) ≤ dir.entries*dir.description := by
      calc
        _ ≤ ∑ _ : Fin dir.entries, dir.description := Finset.sum_le_sum fun i _ => by split <;> simp
        _ = _ := by simp
    exact bound.trans_lt volume
  have atSlot := pointer_read F boxes entry arena stride gap dir.description g digits N cell state sid eid pid z phys
    sizes host names old owners (len.trans_lt volume) mask j limit
  refine (sourcePointer F occupied portUsed boxes bus entry arena stride gap dir.description g digits valid z saved T read j).trans
    (atSlot.trans ?_)
  rw [displacement]
  simp only [Nat.mul_comm stride (cell (host j)).val,Nat.add_assoc]

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI

end
