module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0417
public import OAI.Computability.BorderVNP.PlaneProof.S0319
public import OAI.Computability.BorderVNP.PlaneProof.S0342
public import OAI.Computability.BorderVNP.PlaneProof.S0387
public import OAI.Computability.BorderVNP.PlaneProof.S0417B
public import OAI.Computability.BorderVNP.PlaneProof.S0372
public import OAI.Computability.BorderVNP.PlaneProof.S0410
public import OAI.Computability.BorderVNP.PlaneProof.S0362
public import OAI.Computability.BorderVNP.PlaneProof.S0416B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsMemory

/-! # Readback of real owned-cell scalar tails and zero supplement counters

The six-word producer fixes the physical supplied base and canonical prefix of
each globally owned cell. Distinct output words and intervals preserve every
earlier report, supplement counter, and subsequent public header read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM TeamRAM Packing.BottomReports

/-- An address outside all three public counters and the fresh bit region of this cell. -/
def Row.Outside (r : Row) (l : Layout) (a : ℕ) : Prop :=
  a ≠ l.tails+r.number ∧ a ≠ l.counters+2*r.number ∧ a ≠ l.counters+2*r.number+1 ∧
  (a < r.start ∨ r.start+r.bits.length ≤ a)

/-- The three bookkeeping cells are distinct from each other and from the guessed tail. -/
def Row.Separated (r : Row) (l : Layout) : Prop :=
  (l.tails+r.number ≠ l.counters+2*r.number ∧ l.tails+r.number ≠ l.counters+2*r.number+1) ∧
  ∀ a ∈ [l.tails+r.number,l.counters+2*r.number,l.counters+2*r.number+1],
    a < r.start ∨ r.start+r.bits.length ≤ a

/-- Every address outside the actual local writes keeps its incoming word. -/
theorem Row.image_outside (r : Row) (l : Layout) (m : ℕ → ℕ) {a : ℕ} (h : r.Outside l a) :
    r.image l m a=m a := by
  obtain ⟨ht,hc,hc',hb⟩ := h
  rw [Row.image,Writer.write_outside _ _ _ _ (by simpa using hb)]
  simp [Row.counters,Function.update,ht,hc,hc']

/-- The two zero counters, exact bit length, and every physical scalar bit
can be read back from the native row output. -/
theorem Row.readback (r : Row) (l : Layout) (m : ℕ → ℕ) (sep : r.Separated l) :
    let mt := r.image l m
    mt (l.tails+r.number)=r.bits.length ∧ mt (l.counters+2*r.number)=0 ∧
      mt (l.counters+2*r.number+1)=0 ∧ ∀ j : Fin r.bits.length, mt (r.start+j.val)=r.bits[j].toNat := by
  intro mt
  have atCounter (a : ℕ) (h : a ∈ [l.tails+r.number,l.counters+2*r.number,l.counters+2*r.number+1]) :
      mt a=r.counters l m a := Writer.write_outside _ _ _ _ (by simpa using sep.2 a h)
  refine ⟨?_,?_,?_,?_⟩
  · rw [atCounter _ (by simp)]
    simp [Row.counters,Function.update,sep.1.1,sep.1.2]
  · rw [atCounter _ (by simp)]
    simp [Row.counters,Function.update]
  · rw [atCounter _ (by simp)]
    simp [Row.counters]
  · intro j
    let k : Fin (r.bits.map Bool.toNat).length := ⟨j.val,by simp⟩
    have get := Writer.write_read (r.counters l m) r.start (r.bits.map Bool.toNat) k
    change Writer.write (r.counters l m) r.start (r.bits.map Bool.toNat) (r.start+j.val)=r.bits[j.val].toNat
    change Writer.write (r.counters l m) r.start (r.bits.map Bool.toNat) (r.start+j.val)=(r.bits.map Bool.toNat)[j.val] at get
    simpa only [List.getElem_map] using get

/-- Later disjoint writes preserve an earlier observed word through the full
chronological list. -/
theorem image_outside (l : Layout) (rows : List Row) (m : ℕ → ℕ) {a : ℕ} (h : ∀ r ∈ rows, r.Outside l a) :
    image l rows m a=m a := by
  induction rows generalizing m with
  | nil => rfl
  | cons r rs ih =>
    change image l rs (r.image l m) a=_
    rw [ih _ (fun s hs => h s (List.mem_cons_of_mem _ hs)),r.image_outside _ _ (h r List.mem_cons_self)]

/-- Final readback for any selected row in the real native traversal. -/
theorem final_readback (l : Layout) (early late : List Row) (r : Row) (m : ℕ → ℕ) (sep : r.Separated l)
    (apart : ∀ z ∈ late, ∀ a, ¬r.Outside l a → z.Outside l a) :
    let mt := image l (early++r::late) m
    mt (l.tails+r.number)=r.bits.length ∧ mt (l.counters+2*r.number)=0 ∧
      mt (l.counters+2*r.number+1)=0 ∧ ∀ j : Fin r.bits.length, mt (r.start+j.val)=r.bits[j].toNat := by
  let old := image l early m
  let mid := r.image l old
  intro mt
  have eq (a : ℕ) (h : ¬r.Outside l a) : mt a=mid a := by
    change List.foldl (fun mem row => row.image l mem) m (early++r::late) a=_
    rw [List.foldl_append]
    exact image_outside l late mid (fun z hz => apart z hz a h)
  have result := r.readback l old sep
  refine ⟨(eq _ (by simp [Row.Outside])).trans result.1,(eq _ (by simp [Row.Outside])).trans result.2.1,
    (eq _ (by simp [Row.Outside])).trans result.2.2.1,fun j => ?_⟩
  exact (eq _ (by have := j.isLt; unfold Row.Outside; omega)).trans (result.2.2.2 j)

/-- Native chronological input conditions follow from actual initial headers,
individual address bounds, and separation of earlier writes from later header words. -/
theorem inputs_from_stored (l : Layout) (w p : ℕ) (rows : List Row) (m : ℕ → ℕ)
    (headers : ∀ i : Fin rows.length, rows[i].Stored (p+6*i.val) m)
    (room : ∀ i : Fin rows.length, rows[i].Fits l w (p+6*i.val))
    (apart : ∀ i j : Fin rows.length, i < j → ∀ k : Fin 3, rows[i].Outside l (p+6*j.val+k.val)) :
    Inputs l w rows p m := by
  induction rows generalizing p m with
  | nil => trivial
  | cons r rs ih =>
    have h0 := headers 0
    have f0 := room 0
    refine ⟨by simpa using h0,by simpa using f0,ih (p+6) (r.image l m) ?_ ?_ ?_⟩
    · intro i
      have pos : p+6*i.succ.val=p+6+6*i.val := by simp; omega
      have h := headers i.succ
      change rs[i].Stored (p+6*i.succ.val) m at h
      rw [pos] at h
      have a (k : Fin 3) : r.image l m (p+6+6*i.val+k.val)=m (p+6+6*i.val+k.val) :=
        r.image_outside l m (by
          have hsep := apart 0 i.succ (Fin.succ_pos i) k
          change r.Outside l (p+6*i.succ.val+k.val) at hsep
          rwa [pos] at hsep)
      exact ⟨(a 0).trans h.1,(a 1).trans h.2.1,(a 2).trans h.2.2⟩
    · intro i
      simpa [Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using room i.succ
    · intro i j h k
      simpa [Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using apart i.succ j.succ (Fin.succ_lt_succ_iff.mpr h) k

/-- Field preparation reads the actual six-word controller's owned global cell
number, supplied base and canonical count. -/
theorem controller_header (l : CellControlRows.Layout) (mem : ℕ → ℕ) {w j : ℕ}
    (fit : l.Room w) (owned : j < l.before mem l.cells) (bs : List Bool) :
    let c := TypedTaskBuilder.globalCell l.toLayout mem j
    let row : Row := ⟨c,mem (l.banks+2*c+1),mem (l.offsets+2*l.cables+c),bs⟩
    row.Stored (l.six+6*j) (l.published mem) := by
  intro c r
  have get := (CellControlRows.published_rows l mem fit owned).1
  exact ⟨get ⟨0,by change 0 < 6; decide⟩,get ⟨1,by change 1 < 6; decide⟩,get ⟨2,by change 2 < 6; decide⟩⟩

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankWiredSeedState

/-! # The actual signed verifier birth programs on the named bottom state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Packing.DeckGrid Packing.PhysicalEpochs
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction GridPlacement Shortening.PreparedBins
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar Inherited BottomGridBank BottomReports DeckGrid.WiredWitness
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0417 (siteCap_instance)
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n g d : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np) (copies : ℕ)

/-- Use the routed grid's equality instance in the signed seed incidence directory. -/
noncomputable local instance wiredSeedDeckEq {q l : ℕ} : DecidableEq (Fin q → Deck (l+2)) := Classical.decEq _

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation "bw" => fun _ : Fin tiles => GridHosts.inputBlockWidth r n axes d
local notation "lane" => GridHosts.wiredLane G tiles Fintype.card_pos
local notation "pk" => routedPacking position W.route (fun _ => le_rfl)
local notation "degree" => Fintype.card (Direction axes)
local notation "H₀" => seedChannelWidth n r axes d
local notation "K₀" => seedBoxCapacity n r axes d degree
local notation "S₀" => seedSiteCapacity n r axes d
local notation "channels" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G axes d order position copies)
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation "L₀" => seedBundle G axes d order position copies
local notation3 (prettyPrint := false) "born" v => W.seedBorn position tag siteID edgeID portID channels groups v copies

/-- The signed fine program stores its staged verifier rules and native grammar
report suffix at the very beginning of each routed lineage. -/
noncomputable def wiredSeedPrograms : Site.Programs L₀ := fun v => Site.Lineage.start (born v) rfl

local notation "pr" => wiredSeedPrograms W position tag siteID edgeID portID copies

variable {w : ℕ} (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (words : Pins S (d+1) (SelectedSchedule.boundary S (d+1)) w 0 → Bool)
local notation "state₀" => seedState S G d order position copies table words

/-- Present the signed verifier's native lineages in the saved seed state's
layer-zero port enumeration. -/
noncomputable abbrev wiredSeedStatePrograms :
    Site.Programs (seedState S G d order position copies table words).pack.layout :=
  changePrivateInstance _ (wiredSeedPrograms W position tag siteID edgeID portID copies)

/-- Public and full compiler tile budgets and the scalar invariant for the
true signed seed, including its grammar sidecar and copied verifier work. -/
theorem wiredSeedStatePrograms_bounds (dB : ℕ) :
    let programs := wiredSeedStatePrograms S W position tag siteID edgeID portID copies table words
    SiteCap (state₀).route programs.bankFields false (seedPublicBase degree) ∧
    SiteCap (state₀).route programs.fullFields true (baseMass degree K₀ H₀ copies dB) ∧
    ∀ v, (programs v).program.ScalarBound (max (max 2 (max copies K₀)) (max 1 (programs v).program.size)) := by
  intro programs
  let route := seedRoutes S G d order position copies table
  let coord := GridShape.coordinate (d := d+1) (factorEnum D).symm
  let fields := W.seedFields position tag siteID edgeID portID channels groups copies dB
  obtain ⟨oldPub,oldFull⟩ := W.seedFields_siteCap position tag siteID edgeID portID channels groups copies dB table route coord
    (seed_origin S G d order position copies table)
  let outer := portFintype (P := Fin tiles) (k := fan S) (b := 0)
  refine ⟨?_,?_,?_⟩
  · apply siteCap_instance (f := Fin.fintype tiles) (g := outer) route pr false false (seedPublicBase degree)
    intro tile
    have fit := publicRecords_le L₀ pr (fields false) (fun _ => le_rfl) (fun v => reduceMove (d+1) (route.origin v) = tile)
    exact (Nat.add_le_add_left fit 1).trans (oldPub tile)
  · apply siteCap_instance (f := Fin.fintype tiles) (g := outer) route pr true true (baseMass degree K₀ H₀ copies dB)
    intro tile
    have fit := fullRecords_le L₀ pr (fields true) true (fun _ => ⟨le_rfl,Nat.le_add_right ..⟩)
      (fun v => reduceMove (d+1) (route.origin v) = tile)
    exact (Nat.add_le_add_left fit 1).trans (oldFull tile)
  · intro v
    let fine := W.routedFine position
    let N := W.seedGrouped position
    let rules := fun u : {u : fine.Site // cell position W.route u = v} => W.routedRules position (sidecarReport tag) u.val
    let stride := bottomStride (3*S₀+incoming N v) S₀
    have h : (born v).ScalarBound (max 2 (max copies (max stride (born v).size))) := born_scalarBound fine (cell position W.route) position pk bw order lane (W.seedLane_aligned position)
      siteID edgeID portID channels groups v rules copies (3*S₀) S₀
    have room := W.seedBorn_room position v
    have bound : stride ≤ K₀ := (Nat.le_add_left _ _).trans room
    intro a ha
    change a ∈ (born v).markedWords at ha
    have z := h a ha
    change a.2 ≤ max (max 2 (max copies K₀)) (max 1 (born v).size)
    omega

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPrivatePathRead

/-! # Reading a full mathematical cube path directly from physical private cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.Inherited Packing.Inherited.Placement Diagonal.CellEntries
open Scatter.Assignment
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0363 (wire_ends supplied_at)
open scoped Classical

variable {D ns ne np n d blocks b h K s : ℕ} {P Cell Team : Type} [Fintype P] [DecidableEq Cell]
    {bits' : P → ℕ} (N : Network D P bits') (cell : N.Site → Cell)
    (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (state : Site.Programs N)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (bank : Ports bits')
    (q : Routed (b:=b) (s:=s) owners)

local notation3 "size" => placedSize N state

/-- The physical cube path obtained before checking any staging or
reports. It reads exactly the real within-cell cables and routed bits. -/
noncomputable def rawPath (raw : (c : Cell) → Fin (externalBase N cell c (placedSize N state)) → Bool) :
    Path N cell n d blocks b h K s :=
  (adaptivePathEquiv N cell n d blocks b h K s owners).symm
    (fun c => guessedWords N cell c edgeID (privateWires N cell size c (raw c)),q)

/-- The independent two endpoint words provided by one distributed
assignment at the selected public packed slots. -/
def routedEnds (direction : Bool) (i : LiveBit N cell) : Bool :=
  let z := (payloadEquiv (D:=D) q.1).symm (lookup q.2)
  readEnd z.1 z.2.1 direction (slot i)

/-- The actual per-cell logical supply vector in sorted physical ordinal
order, including its independent source and destination ends. -/
noncomputable def pathSupply (c : Cell) : Fin (suppliedSize N cell c) → Bool :=
  endSupply N cell c edgeID portID bank (routedEnds N cell owners slot q)

/-- Every private or supplied cable digit in the candidate cell is the
corresponding factor input of the decoded full path, even when two
different ends of an opened wire carry different bits. -/
theorem localWire_path (raw : (c : Cell) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    (c : Cell) (v : {v : N.Site // cell v=c}) :
    localWire N cell edgeID portID owners (pathSupply N cell edgeID portID owners slot bank) q c
      (privateWires N cell size c (raw c)) v = pathEdges slot (rawPath N cell edgeID state owners q raw) v.val := by
  let old := fun v : N.Site => (state v).program
  let g := fun c => privateWires N cell size c (raw c)
  let prior : RawWork N cell old := fun c => Fin.append (g c) (fun _ => false)
  have prefixEq (c : Cell) : privateWires N cell (fun v => (old v).work) c (prior c) = g c := by
    funext i
    exact Fin.append_left _ _ i
  have interior : insideOfRaw N cell edgeID old prior = fun c => guessedWords N cell c edgeID (g c) := by
    funext c
    exact congrArg (guessedWords N cell c edgeID) (prefixEq c)
  funext e j
  have hw := wire_ends N cell c edgeID portID old bank (routedEnds N cell owners slot q) prior v e j
  change (wire N cell c edgeID portID v e j).elim (privateWires N cell (fun u => (old u).work) c (prior c))
      (pathSupply N cell edgeID portID owners slot bank q c) =
    siteWord N cell v.val e (insideOfRaw N cell edgeID old prior) (routedEnds N cell owners slot q) j at hw
  rw [prefixEq,interior] at hw
  exact hw

/-- Every supplied exterior bit of this site's sparse table agrees with
the separately delivered free-group word used in the tagged expansion. -/
theorem localPort_path (c : Cell) (v : {v : N.Site // cell v=c}) :
    localPort N cell edgeID portID owners (pathSupply N cell edgeID portID owners slot bank) q c v =
      fun (p : Attached N v.val) => bank p.val := by
  funext p j
  exact supplied_at N cell c edgeID portID bank (routedEnds N cell owners slot q)
    (.inr ⟨p.val,(congrArg cell p.property).trans v.property⟩) j

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTaggedNativeCellGuard

/-! # The native cell guard for arbitrary, initially unvalidated raw private bits

The source witness is extracted from the actual finite private vector. Its
carried birth predicate holds even if the vector fails a later wiring check.
The merged checked directory then recognizes exactly the physical nonzero
tags and the expected complete site words for that extracted witness.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries CellSparse
open scoped Classical

variable {D ns ne np C : ℕ} {P J Param Gadget : Type} [Fintype P]
    {bits' : P → ℕ} (N : Network D P bits') (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    {n d blocks b h K s : ℕ} {Team : Type}
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (supply : Routed (b:=b) (s:=s) owners → ∀ c, Fin (suppliedSize N cell c) → Bool)
    (number : Gadget ↪ ℕ) (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N edgeID portID state (tags z) number (carryPred host (birthPredicate slabs mult z)))
    (q : Routed (b:=b) (s:=s) owners) (c : Fin C)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

local notation3 "size" => placedSize N state
local notation3 "whereAt" => (fun (_ : Routed (b:=b) (s:=s) owners) j => retainedLocation N state host slabs mult birthWidth j)
local notation3 "z" => extractBottom N cell siteID size owners slabs mult whereAt q raw
local notation3 "g" => privateWires N cell size c (raw c)
local notation3 "a" => privateStaging N cell size c (raw c)
local notation3 "here" => tagReadAt N cell edgeID portID state host slabs mult owners supply number tags model z q c g
local notation3 "entry" => (fun v : {v : N.Site // cell v=c} =>
  tags z v.val (localWire N cell edgeID portID owners supply q c g v) (localPort N cell edgeID portID owners supply q c v))
local notation3 "expected" => taggedExpected N cell edgeID portID state host slabs mult owners supply number tags model

private def retag {s : Site} {x : Fin s.incoming → Bool} {ok : (Fin s.work → Bool) → Prop}
    {newTag oldTag : Entry Param Gadget} {number : Gadget ↪ ℕ} (eq : newTag=oldTag) (r : Site.TagRead s x ok oldTag number) : Site.TagRead s x ok newTag number where
  work := r.work
  observations := r.observations
  chosen := r.chosen
  read u os h := eq ▸ r.read u os h
  count := eq ▸ r.count

/-- For each finite cell, the authentic compact guard pins the unique complete
staging words of the extracted source and the exact true tag observations. -/
theorem tagged_native_cell_guard (owner : Fin ns → ℕ) (reports : List (List ℕ))
    (ho : ∀ v, owner (siteID v)=(cell v).val) (birthLocal : ∀ v, (state v).birth.Local)
    (schema : ∀ v, (state v).program.Schema) (relative : ∀ v, (state v).program.RelativeBoxes)
    (out : List (Bool × Option ℕ)) :
    let live := FinalCell.sites siteID owner c.val
    let chunks := fun v : N.Site => if hv : cell v=c then (here ⟨v,hv⟩).observations else []
    (FinalCell.directory owner N (fun v => (cell v).val) siteID edgeID portID (fun v => (state v).program)
      c.val reports).guardedObservations (lookup (bank N cell c size g a (supply q c))) = some out ↔
      live.flatMap chunks=out ∧ (∀ v : {v : N.Site // cell v=c}, entry v ≠ 0) ∧
        siteWords N cell c siteID size a = expected z q c g := by
  intro live chunks
  let tag := fun v : N.Site => if hv : cell v=c then entry ⟨v,hv⟩ else 0
  let ok := fun (v : N.Site) (w : Fin (state v).birth.work → Bool) =>
    carryPred host (birthPredicate slabs mult z) v (extendWork w)
  let read := fun v : {v : N.Site // cell v=c} =>
    retag (show tag v.val=entry v from dite_eq_left v.property) (here v)
  have sel (v : {v : N.Site // cell v=c}) : ok v.val ((state v.val).originalWord (siteWords N cell c siteID size a v)) := by
    obtain ⟨v,rfl⟩ := v
    exact extracted_compatible slabs mult N cell siteID state host birthWidth owners q raw v
  have native := FinalCell.guarded_finite_tagged_iff N cell c siteID edgeID portID state owner number tag ok g a (supply q c)
    read reports ho birthLocal schema relative sel out
  apply native.trans
  constructor
  · rintro ⟨flat,each⟩
    refine ⟨flat,?_,funext fun v => (each v).2⟩
    intro v
    have nz := (each v).1
    simpa only [tag,dite_eq_left v.property] using nz
  · rintro ⟨flat,nonzero,staging⟩
    refine ⟨flat,fun v => ⟨?_,congrFun staging v⟩⟩
    simpa only [tag,dite_eq_left v.property] using nonzero v

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomFixedUseTape

/-! # The unique passing compact-use suffix of a single fixed physical cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse DiagonalTallyCellReports
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0416B (slice_append)

private theorem copy_slot_lt (b : Bundle) {pre : List Bool} (hp : b.CorePass pre)
    (i : Fin b.header.copies) {r : ℕ} (hr : r < b.header.cap) :
    b.header.boxBase+i.val*b.header.stride+b.header.orig+r < pre.length := by
  have hi := Nat.mul_le_mul_right b.header.stride (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at hi
  have hs := hp.stride
  have hb := hp.extent
  unfold bottomStride at hs
  omega

private theorem pair_index (start : ℕ) {r c : ℕ} (j : Fin r) (i : Fin c) :
    start+(finProdFinEquiv (j,i)).val = start+j.val*c+i.val := by
  change start+(i.val+c*j.val) = _
  rw [Nat.mul_comm c j.val]
  omega

/-- A checked original box and its true zero padding make the supplemental
row list equivalent to the one compact block of original unary choices. -/
theorem Bundle.reportRows_iff_useChoice (b : Bundle) (pre : List Bool) (hp : b.CorePass pre)
    (bank : ℕ → Bool) (front : ∀ k < pre.length, bank k = lookup pre k)
    (boxes : List (List Factor)) (cursor : ℕ) :
    (∀ row ∈ reportRows b.header.boxBase b.header.orig b.header.cap b.header.copies cursor b.factors,
        row.Valid boxes bank) ↔
      reportSlice bank cursor b.useBits = List.ofFn (b.useChoice pre) := by
  have rows := reportRows_valid bank boxes b.header.boxBase b.header.orig b.header.cap b.header.copies cursor b.factors hp.capacity
  have selected (j : Fin (count b.factors)) (i : Fin b.header.copies) :
      bank (b.header.boxBase+i.val*b.header.stride+b.header.orig+j.val) = b.useChoice pre (finProdFinEquiv (j,i)) := by
    rw [front _ (copy_slot_lt b hp i (j.isLt.trans_le hp.capacity)),b.useChoice_pair]
    exact ((stage_pass (lookup pre) _ i.val b.header.orig b.factors).mp (hp.staged i)).2 j
  constructor
  · intro pass
    apply congrArg List.ofFn
    funext k
    obtain ⟨⟨j,i⟩,rfl⟩ := (finProdFinEquiv (m := count b.factors) (n := b.header.copies)).surjective k
    have h := rows.mp pass i.val i.isLt j.val (j.isLt.trans_le hp.capacity)
    rw [stageValue,ite_eq_left j.isLt,← hp.stride] at h
    exact (congrArg bank (pair_index cursor j i)).trans (h.symm.trans (selected j i))
  · intro same
    have reads := List.ofFn_injective same
    apply rows.mpr
    intro i hi t ht
    rw [← hp.stride]
    by_cases used : t < count b.factors
    · rw [stageValue,ite_eq_left used]
      let r : Fin (count b.factors) := ⟨t,used⟩
      let j : Fin b.header.copies := ⟨i,hi⟩
      have hr := congrFun reads (finProdFinEquiv (r,j))
      change bank (cursor+(finProdFinEquiv (r,j)).val) = _ at hr
      rw [pair_index] at hr
      exact (selected r j).trans hr.symm
    · rw [stageValue,ite_eq_right used,front _ (copy_slot_lt b hp ⟨i,hi⟩ ht)]
      have hz := hp.zero ⟨i,hi⟩ (t-count b.factors) (by omega)
      convert hz using 2
      omega

/-- The true stable list of owned bundles has one passing compact use slice.
The preceding count payload may be arbitrary when applying this equivalence. -/
theorem supplements_iff_useSlice (pre : List Bool) (bs : List Bundle)
    (core : ∀ b ∈ bs, b.CorePass pre) (bank : ℕ → Bool) (front : ∀ k < pre.length, bank k = lookup pre k)
    (boxes : List (List Factor)) (cursor : ℕ) :
    (∀ row ∈ supplements cursor bs, row.Valid boxes bank) ↔
      reportSlice bank cursor (bs.map Bundle.useBits).sum = useTape pre bs := by
  induction bs generalizing cursor with
  | nil => simp [supplements,useTape,reportSlice]
  | cons b bs ih =>
    rw [supplements,List.forall_mem_append,b.reportRows_iff_useChoice pre (core b List.mem_cons_self) bank front boxes cursor,
      ih (fun x hx => core x (.tail _ hx)) (cursor+b.useBits)]
    simp only [List.map_cons,List.sum_cons,← slice_append,useTape,List.flatMap_cons]
    exact ⟨fun h => congrArg₂ List.append h.1 h.2,fun h => List.append_inj h (by simp [reportSlice])⟩

private theorem slice_suffix (front suffix : List Bool) :
    reportSlice (lookup (front++suffix)) front.length suffix.length = suffix := by
  apply List.ext_getElem
  · simp [reportSlice]
  · intro i _ hi
    simp only [reportSlice,List.getElem_ofFn,lookup,List.head?_drop,
      List.getElem?_append_right (Nat.le_add_right front.length i),Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hi,Option.getD_some]

/-- For a fixed original physical assignment and a tail of the declared width,
supplemental validation is equivalent to equality with its canonical use list.
Count digits occupy the preceding block. -/
theorem supplements_iff_useTape (pre counts uses : List Bool) (bs : List Bundle) (boxes : List (List Factor))
    (core : ∀ b ∈ bs, b.CorePass pre) (width : uses.length = (bs.map Bundle.useBits).sum) :
    (∀ row ∈ supplements (pre.length+counts.length) bs, row.Valid boxes (lookup (pre++counts++uses))) ↔
      uses = useTape pre bs := by
  let bank := lookup (pre++counts++uses)
  have agree (k : ℕ) (hk : k < pre.length) : bank k = lookup pre k := by
    simp only [bank,List.append_assoc,lookup,List.head?_drop,List.getElem?_append_left hk]
  have h := supplements_iff_useSlice pre bs core bank agree boxes (pre.length+counts.length)
  rw [←width,←List.length_append] at h
  rw [show reportSlice bank (pre++counts).length uses.length = uses from slice_suffix _ _] at h
  simpa only [List.length_append,bank] using h

/-- Exactly one fixed-length local use guess passes every physical supplemental
equality and zero check. Its bits are read from the original selected wires. -/
theorem existsUnique_useTape (pre counts : List Bool) (bs : List Bundle) (boxes : List (List Factor))
    (core : ∀ b ∈ bs, b.CorePass pre) :
    ∃! uses : List Bool, uses.length=(bs.map Bundle.useBits).sum ∧
      ∀ row ∈ supplements (pre.length+counts.length) bs, row.Valid boxes (lookup (pre++counts++uses)) := by
  refine ⟨useTape pre bs,⟨useTape_length ..,(supplements_iff_useTape _ _ _ _ _ core (useTape_length ..)).mpr rfl⟩,?_⟩
  intro uses h
  exact (supplements_iff_useTape pre counts uses bs boxes core h.1).mp h.2

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end
