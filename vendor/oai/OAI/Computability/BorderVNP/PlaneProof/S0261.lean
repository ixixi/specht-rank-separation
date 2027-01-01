module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0248
public import OAI.Computability.BorderVNP.PlaneProof.S0250
public import OAI.Computability.BorderVNP.PlaneProof.S0188
public import OAI.Computability.BorderVNP.PlaneProof.S0159
public import OAI.Computability.BorderVNP.PlaneProof.S0181
public import OAI.Computability.BorderVNP.PlaneProof.S0249
public import OAI.Computability.BorderVNP.PlaneProof.S0251
public import OAI.Computability.BorderVNP.PlaneProof.S0225
public import OAI.Computability.BorderVNP.PlaneProof.S0015
public import OAI.Computability.BorderVNP.PlaneProof.S0247
public import OAI.Computability.BorderVNP.PlaneProof.S0108

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedPlacement

/-! # Guard and observation semantics of final site relocation

The final directory points each reachable box reference into the common
one-copy list and adds the site's physical bit offset to each record. A
table whose factor wires are relative to its box keeps the same observation
at the new address. Both the guard and every accepted observation are
transported on arbitrary physical banks, before taking the private sum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical

/-- Records for one site in the cell packet, with its original box table represented by a subinterval. -/
def Site.placedDirectory (s : Site) (merged : List (List Factor)) (off base : ℕ) : Directory :=
  ⟨merged,s.placedRows off base,[]⟩

/-- The observations accepted by the site's physical records before the cell combines count reports. -/
noncomputable def Site.placedObserve (s : Site) (merged : List (List Factor)) (off base : ℕ) (bank : ℕ → Bool) :
    Option (List (Bool × Option ℕ)) :=
  let d := s.placedDirectory merged off base
  if ∀ r ∈ d.records, r.Valid d.boxes bank then d.observations bank else none

private def shifted (s : Site) (off : ℕ) : Directory := ⟨s.boxes,s.rows.map (Record.shift · off),[]⟩

private theorem placed_eq (s : Site) (merged : List (List Factor)) (off base : ℕ) :
    s.placedDirectory merged off base = (shifted s off).rebaseBoxes merged base := by
  simp [Site.placedDirectory,Site.placedRows,shifted,Directory.rebaseBoxes,List.map_map,Function.comp_def]

private theorem shifted_refs (s : Site) (off : ℕ) (fit : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length) :
    ∀ r ∈ (shifted s off).records, r.BoxRefFits (shifted s off).boxes.length := by
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  have ok := fit t ht
  cases t <;> exact ok

/-- Physical guards are exactly the old record checks on the subbank at the given offset. -/
theorem Site.placed_valid (s : Site) (merged : List (List Factor)) (off base : ℕ)
    (fit : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length) (span : base+s.boxes.length ≤ merged.length) (bank : ℕ → Bool) :
    (∀ r ∈ s.placedRows off base, r.Valid merged bank) ↔ ∀ r ∈ s.rows, r.Valid s.boxes (fun j => bank (off+j)) := by
  have hr := Directory.records_valid_rebaseBoxes (shifted s off) merged base bank (shifted_refs s off fit) span
  rw [←placed_eq] at hr
  exact hr.trans (by simp only [shifted,List.forall_mem_map,Record.valid_shift])

private def atOffset (off : ℕ) (o : Occurrence) : Occurrence := {o with offset := off+o.offset}

private theorem shifted_occurrences (s : Site) (off : ℕ) :
    (shifted s off).occurrences = s.directory.occurrences.map (atOffset off) := by
  simp only [shifted,Site.directory,Directory.occurrences,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro r _
  cases r with
  | box id base copies stride =>
    simp only [Record.shift,List.map_flatMap,List.map_map,Function.comp_def,atOffset,Nat.add_assoc]
  | _ => rfl

private theorem placed_occurrences (s : Site) (merged : List (List Factor)) (off base : ℕ)
    (fit : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length)
    (get : ∀ i < s.boxes.length, merged.getD (base+i) [] = s.boxes.getD i []) :
    (s.placedDirectory merged off base).occurrences = s.directory.occurrences.map (atOffset off) := by
  rw [placed_eq,←Directory.blocks_visits,Directory.blocks_rebaseBoxes_of_getD _ _ _ (shifted_refs s off fit) get,
    Directory.blocks_visits,shifted_occurrences]

/-- Every reachable immutable factor is evaluated on its original relative wire list.
Unreferenced boxes need no shift condition. -/
theorem Site.placed_observations (s : Site) (merged : List (List Factor)) (off base : ℕ)
    (fit : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length)
    (get : ∀ i < s.boxes.length, merged.getD (base+i) [] = s.boxes.getD i [])
    (fixed : ∀ o ∈ s.directory.occurrences, o.factor.shift off = o.factor) (bank : ℕ → Bool) :
    (s.placedDirectory merged off base).observations bank = s.directory.observations (fun j => bank (off+j)) := by
  unfold Directory.observations
  rw [placed_occurrences s merged off base fit get,List.mapM_map]
  have go (xs : List Occurrence) (h : ∀ o ∈ xs, o.factor.shift off = o.factor) :
      xs.mapM (fun o => o.factor.observe bank (off+o.offset) o.copy) =
      xs.mapM (fun o => o.factor.observe (fun j => bank (off+j)) o.offset o.copy) := by
    induction xs with
    | nil => rfl
    | cons o xs ih =>
      have hr := o.factor.observe_shift off o.offset o.copy bank
      rw [h o List.mem_cons_self] at hr
      simp only [List.mapM_cons,hr,ih (fun x hx => h x (List.mem_cons_of_mem o hx))]
      rfl
  exact go _ fixed

/-- Final relocation preserves rejection, signs, gadget IDs, and their order for every bank. -/
theorem Site.placed_observe (s : Site) (merged : List (List Factor)) (off base : ℕ)
    (fit : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length) (span : base+s.boxes.length ≤ merged.length)
    (get : ∀ i < s.boxes.length, merged.getD (base+i) [] = s.boxes.getD i [])
    (fixed : ∀ o ∈ s.directory.occurrences, o.factor.shift off = o.factor) (bank : ℕ → Bool) :
    s.placedObserve merged off base bank = s.observe (fun j => bank (off+j)) := by
  unfold Site.placedObserve Site.observe
  have guards := s.placed_valid merged off base fit span bank
  change (∀ r ∈ (s.placedDirectory merged off base).records, r.Valid (s.placedDirectory merged off base).boxes bank) ↔ _ at guards
  simp only [guards,s.placed_observations merged off base fit get fixed bank]

/-- If the site's finite physical extent contains its own work and input words, summing
the placed observations over its private work gives its intrinsic table value. -/
theorem Site.placed_value {R : Type*} [AddCommMonoid R] (s : Site) (locality : s.Local)
    (merged : List (List Factor)) (off base : ℕ) (fit : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length)
    (span : base+s.boxes.length ≤ merged.length) (get : ∀ i < s.boxes.length, merged.getD (base+i) [] = s.boxes.getD i [])
    (fixed : ∀ o ∈ s.directory.occurrences, o.factor.shift off = o.factor) (weight : List (Bool × Option ℕ) → R)
    (input : Fin s.incoming → Bool) (bank : (Fin s.work → Bool) → ℕ → Bool)
    (extent : ∀ work j, j < s.size → bank work (off+j) = bits work input j) :
    (∑ work, (s.placedObserve merged off base (bank work)).elim 0 weight) = s.value weight input := by
  unfold Site.value
  apply Finset.sum_congr rfl
  intro work _
  rw [s.placed_observe merged off base fit span get fixed]
  exact congrArg (Option.elim · 0 weight) (locality _ _ (extent work))

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryBankFields

/-! # A shared operand type for the sparse records of heterogeneous seed sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Word.WidthExpr

variable {I J : Type*}

/-- Connect a site's local operand name to the corresponding common field. -/
def rewire (f : I → J) : WidthExpr I → WidthExpr J
  | .const n => .const n
  | .field i => .field (f i)
  | .binary op a b => .binary op (a.rewire f) (b.rewire f)

/-- Rewiring evaluates the very same arithmetic expression on the selected fields. -/
theorem rewire_eval (f : I → J) (x : J → ℕ) (a : WidthExpr I) :
    (a.rewire f).eval x = a.eval (x ∘ f) := by induction a <;> simp [rewire,eval, *]

/-- Rewiring adds zero arithmetic nodes to the expression. -/
theorem rewire_nodes (f : I → J) (a : WidthExpr I) : (a.rewire f).nodes = a.nodes := by
  induction a <;> simp [rewire,nodes, *]

/-- Every intermediate word has the same fit condition after pin selection. -/
theorem rewire_fits (f : I → J) (x : J → ℕ) (w : ℕ) (a : WidthExpr I) :
    (a.rewire f).Fits w x ↔ a.Fits w (x ∘ f) := by induction a <;> simp [rewire,Fits,rewire_eval, *]

end Packing.Word.WidthExpr

namespace Packing.BankPacket

open Word Inherited CellSparse
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0163 (portWords routeWords)

variable {I J : Type*}

/-- Select the three common port fields of a local record. -/
def PortCode.rewire (f : I → J) (p : PortCode I) : PortCode J :=
  ⟨p.base.rewire f,p.copyStride.rewire f,p.laneStride.rewire f⟩

/-- Select the common field names of both sides of a compact profile route. -/
def RouteCode.rewire (f : I → J) (r : RouteCode I) : RouteCode J :=
  ⟨r.term.rewire f,r.lanes.rewire f,r.original.rewire f,r.compact.rewire f⟩

/-- All record constructors and packet lengths are preserved by the common wiring. -/
def RecordCode.rewire (f : I → J) : RecordCode I → RecordCode J
  | .zero n w p => .zero (n.rewire f) (w.rewire f) (p.rewire f)
  | .equal n w p q => .equal (n.rewire f) (w.rewire f) (p.rewire f) (q.rewire f)
  | .box i b n d => .box (i.rewire f) (b.rewire f) (n.rewire f) (d.rewire f)
  | .profile n p w h rs => .profile (n.rewire f) (p.rewire f) (w.rewire f)
      (h.map (WidthExpr.rewire f)) (rs.map (RouteCode.rewire f))

private theorem port_read (f : I → J) (x : J → ℕ) (p : PortCode I) :
    (p.rewire f).read x = p.read (x ∘ f) := by simp [PortCode.rewire,PortCode.read,WidthExpr.rewire_eval]

private theorem route_read (f : I → J) (x : J → ℕ) (r : RouteCode I) :
    (r.rewire f).read x = r.read (x ∘ f) := by simp [RouteCode.rewire,RouteCode.read,port_read,WidthExpr.rewire_eval]

/-- The site's typed record uses the same real numerical operands on every branch. -/
theorem RecordCode.rewire_read (f : I → J) (x : J → ℕ) (r : RecordCode I) :
    (r.rewire f).read x = r.read (x ∘ f) := by
  cases r <;> simp [RecordCode.rewire,RecordCode.read,WidthExpr.rewire_eval,port_read,route_read,
    List.map_map,Function.comp_def]

private theorem port_words (f : I → J) (p : PortCode I) :
    portWords (p.rewire f) = (portWords p).map (WidthExpr.rewire f) := rfl

private theorem route_words (f : I → J) (r : RouteCode I) :
    routeWords (r.rewire f) = (routeWords r).map (WidthExpr.rewire f) := rfl

/-- The tagged packet expressions use the same word ordinal before and after wiring. -/
theorem RecordCode.rewire_words (f : I → J) (r : RecordCode I) :
    (r.rewire f).words = r.words.map (WidthExpr.rewire f) := by
  cases r with
  | zero | equal | box => rfl
  | profile n p w h rs =>
    simp [RecordCode.rewire,RecordCode.words,List.flatMap_map,List.map_flatMap,port_words,route_words,WidthExpr.rewire]

/-- Counts and each indexed word of the entire physical record stream survive the wiring. -/
theorem tape_rewire (f : I → J) (rs : List (RecordCode I)) :
    tape (rs.map (RecordCode.rewire f)) = (tape rs).map (WidthExpr.rewire f) := by
  simp only [tape,List.length_map,List.map_cons,WidthExpr.rewire,List.flatMap_map,List.map_flatMap]
  congr 1
  exact List.flatMap_congr fun r _ => r.rewire_words f

end Packing.BankPacket

namespace Packing.BankJoint

open BankPacket Crossing Shortening.StaticRows CellSparse Word
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- Fixed record formats in a common operand type for all origin, terminal and
paid sites of a seed. The actual input pin map is the physical bank's own map. -/
noncomputable def commonRows (v : TemplateSite e) : List (RecordCode (Prepared e)) :=
  (rows e first v).map (RecordCode.rewire (pin e v))

/-- Reading common fields produces the real bank's origin, terminal, or paid records. -/
theorem commonRows_read (raw : Raw e → ℕ) (v : TemplateSite e) :
    (commonRows e first v).map (RecordCode.read (word e raw)) = emitted e first raw v := by
  simp [commonRows,emitted,List.map_map,Function.comp_def,RecordCode.rewire_read]

/-- The true bank output ordinal is also the ordinal in the common geometry format. -/
theorem commonRows_tape (v : TemplateSite e) :
    tape (commonRows e first v) = (tape (rows e first v)).map (WidthExpr.rewire (pin e v)) :=
  tape_rewire ..

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRoutingImage

/-! # Physical addressing of all compiled routing subarrays -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open ParseBatchSort CellAddressCircuit VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {s m n C d k w J A W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Starting addresses for the geometry result ABI at frame words 6, 87, 64 and 65. -/
structure Bases where
  /-- Cable triples. -/
  cables : ℕ
  /-- Source and destination relative offsets. -/
  ends : ℕ
  /-- Canonical supplied sizes. -/
  supplied : ℕ
  /-- Scratch counters initialized to zero. -/
  counters : ℕ
  /-- Private original-site placement pairs. -/
  privatePairs : ℕ
  /-- Live grouped-port placement pairs. -/
  livePairs : ℕ

/-- All addresses are public offsets from the output allocation. -/
def bases (origin m C J : ℕ) : Bases :=
  let ends := origin+m*3
  let sizes := ends+m*2
  let counters := sizes+C
  let pp := counters+C
  ⟨origin,ends,sizes,counters,pp,pp+J*2⟩

/-- Values exported by the complete public geometry program at its actual native addresses. -/
structure Image (old : Fin J → Fin s) (ports : Fin A → Fin n) (x : σ → Bool) (origin : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Original cable order and normalized columns. -/
  cable : ∀ (i : Fin m) (c : Fin 3), mem (origin+i.val*3+c.val) = CableTriples.get (CableTriples.row F x i) c
  /-- The routing suffix's explicit physical word addressing. -/
  columns : ∀ (i : Column m C J A), mem ((bases origin m C J).ends+(order i).val) = entry F old ports x i

variable {F} {old : Fin J → Fin s} {ports : Fin A → Fin n} {x : σ → Bool} {origin : ℕ} {mem : ℕ → ℕ}
    (h : Image F old ports x origin mem)

private def endColumn (i : Fin m) (c : Fin 2) : Column m C J A := .inl (.inl (.inl (.inl (i,c))))
private def sizeColumn (c : Fin C) : Column m C J A := .inl (.inl (.inl (.inr c)))
private def countColumn (c : Fin C) : Column m C J A := .inl (.inl (.inr c))
private def privateColumn (j : Fin J) (c : Fin 2) : Column m C J A := .inl (.inr (j,c))
private def liveColumn (j : Fin A) (c : Fin 2) : Column m C J A := .inr (j,c)

include h

/-- The two source/destination slots for the cell-host scatter are in frame 87. -/
theorem Image.endAt (i : Fin m) (c : Fin 2) :
    mem ((bases origin m C J).ends+i.val*2+c.val) = value fun j =>
      (SuppliedOffsets.frame F).eval x (.inl (endpoint i c),j) := by
  have h' := h.columns (endColumn i c)
  change mem ((bases origin m C J).ends+(c.val+2*i.val)) = _ at h'
  simpa only [endColumn,entry,Nat.add_assoc,Nat.mul_comm i.val 2,Nat.add_comm c.val] using h'

/-- The total words immediately after the endpoint array provide the canonical supplied sizes. -/
theorem Image.suppliedAt (c : Fin C) :
    mem ((bases origin m C J).supplied+c.val) = value fun j => (SuppliedOffsets.frame F).eval x (.inr c,j) := by
  have h' := h.columns (sizeColumn c)
  change mem (origin+m*3+(m*2+c.val)) = _ at h'
  simpa only [sizeColumn,entry,bases,Nat.add_assoc] using h'

/-- The real prefix pass starts with a zero counter in every cell. -/
theorem Image.counterAt (c : Fin C) : mem ((bases origin m C J).counters+c.val) = 0 := by
  have h' := h.columns (countColumn c)
  change mem (origin+m*3+(m*2+C+c.val)) = 0 at h'
  simpa only [bases,Nat.add_assoc] using h'

/-- Initial private rows contain the current owner of each retained original site. -/
theorem Image.privateAt (i : Fin J) :
    Directory.ISA.placement mem (bases origin m C J).privatePairs i = ((data F x).owner (old i),0) := by
  have a := h.columns (privateColumn i 0)
  have b := h.columns (privateColumn i 1)
  change mem (origin+m*3+(m*2+C+C+(0+2*i.val))) = (data F x).owner (old i) at a
  change mem (origin+m*3+(m*2+C+C+(1+2*i.val))) = 0 at b
  exact Prod.ext (by simpa only [bases,Directory.ISA.placement,Nat.zero_add,Nat.mul_comm i.val 2,Nat.add_assoc] using a)
    (by simpa only [bases,Directory.ISA.placement,Nat.mul_comm i.val 2,Nat.add_comm 1,Nat.add_assoc] using b)

/-- A live pair directly addresses its surviving named grouped port in the final cell. -/
theorem Image.liveAt (i : Fin A) :
    Directory.ISA.placement mem (bases origin m C J).livePairs i =
      ((data F x).loc (.inr (ports i)),value fun j => (SuppliedOffsets.frame F).eval x (.inl (.inr (ports i)),j)) := by
  have a := h.columns (liveColumn i 0)
  have b := h.columns (liveColumn i 1)
  change mem (origin+m*3+(m*2+C+C+J*2+(0+2*i.val))) = (data F x).loc (.inr (ports i)) at a
  change mem (origin+m*3+(m*2+C+C+J*2+(1+2*i.val))) = value (fun j => (SuppliedOffsets.frame F).eval x (.inl (.inr (ports i)),j)) at b
  exact Prod.ext (by simpa only [bases,Directory.ISA.placement,Nat.zero_add,Nat.mul_comm i.val 2,Nat.add_assoc] using a)
    (by simpa only [bases,Directory.ISA.placement,Nat.mul_comm i.val 2,Nat.add_comm 1,Nat.add_assoc] using b)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCableMeans

/-! # Packing labels computed from the produced native arrays

The router's complete traffic array consists of one original edge ordinal per
sparse cable and exactly the positive delivery intervals. Native publication
preserves the geometry words. Hence the chooser on the resulting memory uses
the directed cable and data loads of the actual final network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing BorderVNP.Cube Cube.Physical Cube.LabelIndex CellAddressCircuit CellAddressPhysical
open ParseBatchSort RoutingISA VPVNP.BurstRAM DiagonalResidueRAM Function

variable {D s n d k w b W : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (l : LabelIndex.Layout) (cell : N.Site → Fin l.cells) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin l.cableCount) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s l.cableCount n l.cells d k w σ) {x : σ → Bool}

/-- For the real geometry and compact directory outputs, the native sparse arrays
supply legal endpoints and the exact row placement for the physical chooser. -/
theorem published_placement (hk : k ≤ b) (hw : w ≤ b) (wordFit : b ≤ W)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (cells : 0 < l.cells) (mz : Memory W) (head : ℕ)
    (geom : ∀ i : Fin (l.cableCount*3), mz (l.cables+i.val) = word W (value fun j => (frame F hk hw).eval x (i,j)))
    (dir : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (bound : dir.DestinationBounds)
    (legal : ∀ key, (dir.keyPlacement pp lp key).1 < l.cells) (count : (dir.directory pp lp).length = l.deliveryCount)
    (header : head+9 < l.cables) (before : head+9 < l.deliveries)
    (separate : l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*l.deliveryCount ≤ l.cables)
    (fits : ∀ i : Fin (dir.directory pp lp).length, ∀ a ∈ (dir.directory pp lp)[i.val].words, a < 2^W) :
    let rows := dir.directory pp lp
    let mem := readings (Directory.ISA.publish mz head l.deliveries rows)
    let recv (i : Fin rows.length) := (⟨rows[i.val].cell,delivery_cell_lt dir pp lp bound legal i⟩ : Fin l.cells)
    let size (i : Fin rows.length) := rows[i.val].width
    ∃ ep : Endpoints l mem,
      MeanChoice.RowPlacement (networkRows N cell recv size) (fromTables l mem ep) (Equiv.refl _)
        ((wireOrd N cell edgeID).sumMap (finCongr count).toEmbedding) := by
  intro rows mem recv size
  have hc (i : Fin l.cableCount) : cableAt l mem i = row F x i :=
    (cableAt_publish mz head l rows header (by simpa only [rows,count] using separate) i).trans
      (cableAt_outputs F hk hw wordFit x l mz geom i)
  have hd (i : Fin rows.length) : deliveryAt l mem i = (rows[i.val].cell,rows[i.val].width) :=
    deliveryAt_publish mz head l rows before i (fits i)
  have ep : Endpoints l mem := by
    constructor
    · intro i hi
      rw [hc ⟨i,hi⟩]
      exact row_endpoints N cell aux siteID edgeID portID F net code cells _
    · intro i hi
      let j : Fin rows.length := ⟨i,by simpa only [rows,count] using hi⟩
      rw [hd j]
      exact delivery_cell_lt dir pp lp bound legal j
  refine ⟨ep,placement_of_columns N cell recv size l mem ep (Equiv.refl _) (wireOrd N cell edgeID)
    (finCongr count).toEmbedding ?_ ?_ ?_ ?_⟩
  · intro e
    dsimp only
    rw [hc,row_crossing N cell aux siteID edgeID portID F net code]
    split
    · exact Or.inr ⟨rfl,by assumption⟩
    · exact Or.inl ⟨rfl,rfl,rfl⟩
  · intro i
    exact Or.inl ⟨congrArg Prod.fst (hd i),congrArg Prod.snd (hd i)⟩
  · intro i hi
    rw [hc,row_unused N cell aux siteID edgeID portID F net code i hi]
    rfl
  · intro i hi
    exact (hi ((finCongr count).surjective i)).elim

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteScalarLibrary

/-! # A common native library for the signed cell and its field output

The ordinary cell interpreter and the finite-field scalar scanner both use
blank/zero/one symbols. Their controls embed disjointly in one finite state
type. The scalar routine scans one of the cell interpreter's tapes and leaves
every other tape stationary, preserving its bounded running time and original
choice strings.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteScalarLibrary

open TeamPrivateTape TeamPrivateValue TeamSite VPVNP.BurstRAM
open scoped Classical

variable {Q R Γ : Type} {m g : ℕ} {F : Type*} [Field F] [Fintype F]

private def changeControl (f : Q → R) (c : TapeCommand Q Γ m) : TapeCommand R Γ m :=
  ⟨f c.next,c.write,c.direction⟩

private theorem changed_next (f : Q → R) (c : TapeCommand Q Γ m) : (changeControl f c).next = f c.next := rfl

private theorem changed_apply (f : Q → R) (c : TapeCommand Q Γ m) (blank : Γ) (ts : Fin m → SymbolTape Γ) :
    (changeControl f c).apply blank ts = c.apply blank ts := rfl

private def changeChoice (f : Q → R) : TapeChoice Q Γ m → TapeChoice R Γ m
  | .halt a b => .halt a b
  | .one c => .one (changeControl f c)
  | .two l r => .two (changeControl f l) (changeControl f r)

/-- Install the original native cell table on the left summand. -/
def leftTable (P : TapeTable Q Γ m) : TapeTable (Q ⊕ R) Γ m
  | .inl q, x => changeChoice Sum.inl (P q x)
  | .inr _, _ => .halt false false

/-- The original private routine uses the same symbols, input, head arrangement,
and signed halt convention on the common control. -/
def leftMacro (M : Macro Q Γ m g) : Macro (Q ⊕ R) Γ m g :=
  ⟨M.alphabet,M.digit,M.inputTape,leftTable M.table,.inl M.start⟩

/-- Include an original field-return convention on the corresponding control summand. -/
def leftReturn (w : FieldSelect.Return Q Γ F m) : FieldSelect.Return (Q ⊕ R) Γ F m
  | .inl q, x, b => w q x b
  | .inr _, _, _ => 0

omit [Fintype F] in
/-- All original field-returning paths survive the embedding with identical
terminal outputs, cutoff and private bits. -/
theorem left_value (P : TapeTable Q Γ m) (blank : Γ) (w : FieldSelect.Return Q Γ F m)
    (f : ℕ) (q : Q) (ts : Fin m → SymbolTape Γ) (bs : List Bool) :
    FieldSelect.nativeReturn (leftTable (R := R) P) blank (leftReturn w) f (.inl q) ts bs =
      FieldSelect.nativeReturn P blank w f q ts bs := by
  induction f generalizing q ts bs with
  | zero => rfl
  | succ f ih =>
    cases h : P q (fun i => (ts i).head) with
    | halt a b => simp [FieldSelect.nativeReturn,leftTable,changeChoice,leftReturn,h]
    | one c => simpa only [FieldSelect.nativeReturn,leftTable,changeChoice,h,changed_next,changed_apply] using ih c.next (c.apply blank ts) bs
    | two l r => cases bs with
      | nil => simp [FieldSelect.nativeReturn,leftTable,changeChoice,h]
      | cons b bs => cases b <;> simp [FieldSelect.nativeReturn,leftTable,changeChoice,h,changed_next,changed_apply,ih]

/-- The unchanged signed cell routine satisfies exactly the same native bound. -/
theorem left_bounded (P : TapeTable Q Γ m) (blank : Γ) (f : ℕ) (q : Q) (ts : Fin m → SymbolTape Γ) :
    TapeStops (leftTable (R := R) P) blank f (.inl q) ts ↔ TapeStops P blank f q ts := by
  induction f generalizing q ts with
  | zero => rfl
  | succ f ih =>
    cases h : P q (fun i => (ts i).head) <;> simp only [TapeStops,leftTable,changeChoice,h,changed_next,changed_apply,ih]

private def trackControl (f : Q → R) (c : Command Q m) : Command R m := ⟨f c.next,c.write,c.direction⟩

private theorem track_left (a : Alphabet Γ g) (P : TapeTable Q Γ m) (q : Q) (bs : Fin (m*g) → Bool) :
    trackTable a (leftTable (R := R) P) (.inl q) bs =
      match trackTable a P q bs with
      | .halt x y => .halt x y
      | .one c => .one (trackControl Sum.inl c)
      | .two l r => .two (trackControl Sum.inl l) (trackControl Sum.inl r) := by
  simp only [trackTable,leftTable]
  cases P q (fun i => a.read (fun j => bs (finProdFinEquiv (i,j)))) <;> rfl

private theorem left_eval (M : Macro Q Γ m g) (f : ℕ) (q : Q) (ts : Fin (m*g) → Track) (bs : List Bool) :
    TeamPrivateCall.evaluate (trackTable M.alphabet (leftTable (R := R) M.table)) f (.inl q) ts bs =
      TeamPrivateCall.evaluate (trackTable M.alphabet M.table) f q ts bs := by
  induction f generalizing q ts bs with
  | zero => rfl
  | succ f ih =>
    rw [TeamPrivateCall.evaluate,TeamPrivateCall.evaluate,track_left]
    cases op : trackTable M.alphabet M.table q (heads ts) with
    | halt x y => rfl
    | one c => exact ih c.next (c.apply ts) bs
    | two l r => cases bs with
      | nil => rfl
      | cons b bs => cases b <;> apply ih

/-- The originally issued signed RAM call returns its same sign, including zero
and invalid or timed-out arguments, after embedding in the combined library. -/
theorem left_eval_eq {w : ℕ} (M : Macro Q Γ m g) (f : ℕ) (vs : List (Word w)) (bs : List Bool) :
    (leftMacro (R := R) M).eval f vs bs = M.eval f vs bs := by
  unfold Macro.eval
  exact congrArg (Option.map _) (left_eval (R := R) M f M.start (M.initial vs) bs)

/-- Widen a command of the one-tape field routine to the fixed caller
architecture. The other scanned symbols and head positions are preserved. -/
def rightCommand (tape : Fin m) (sym : Fin m → Γ) (c : TapeCommand R Γ 1) : TapeCommand (Q ⊕ R) Γ m :=
  ⟨.inr c.next,Function.update sym tape (c.write 0),fun i => if i=tape then c.direction 0 else none⟩

private theorem right_next (tape : Fin m) (sym : Fin m → Γ) (c : TapeCommand R Γ 1) :
    (rightCommand (Q := Q) tape sym c).next = Sum.inr c.next := rfl

/-- Use one designated tape for all native field-input symbols. -/
def rightTable (tape : Fin m) (P : TapeTable R Γ 1) : TapeTable (Q ⊕ R) Γ m
  | .inl _, _ => .halt false false
  | .inr q, sym => match P q (fun _ => sym tape) with
    | .halt a b => .halt a b
    | .one c => .one (rightCommand tape sym c)
    | .two l r => .two (rightCommand tape sym l) (rightCommand tape sym r)

/-- Recover the scalar return from the one active symbol tape and right control. -/
def rightReturn (tape : Fin m) (out : FieldSelect.Return R Γ F 1) : FieldSelect.Return (Q ⊕ R) Γ F m
  | .inr q, sym, b => out q (fun _ => sym tape) b
  | .inl _, _, _ => 0

private theorem active_move (tape : Fin m) (blank : Γ) (ts : Fin m → SymbolTape Γ) (c : TapeCommand R Γ 1) :
    (fun _ : Fin 1 => ((rightCommand (Q := Q) tape (fun i => (ts i).head) c).apply blank ts) tape) =
      c.apply blank (fun _ => ts tape) := by
  funext i
  have hi : i=0 := Subsingleton.elim ..
  simp [rightCommand,TapeCommand.apply,hi]

omit [Fintype F] in
/-- Widening the scalar routine preserves its field result on all choice strings. -/
theorem right_value (tape : Fin m) (P : TapeTable R Γ 1) (blank : Γ) (out : FieldSelect.Return R Γ F 1)
    (fuel : ℕ) (q : R) (ts : Fin m → SymbolTape Γ) (choices : List Bool) :
    FieldSelect.nativeReturn (rightTable (Q := Q) tape P) blank (rightReturn tape out) fuel (.inr q) ts choices =
      FieldSelect.nativeReturn P blank out fuel q (fun _ => ts tape) choices := by
  induction fuel generalizing q ts choices with
  | zero => rfl
  | succ f ih =>
    cases op : P q (fun _ => (ts tape).head) with
    | halt a b => simp [FieldSelect.nativeReturn,rightTable,rightReturn,op]
    | one c => simp only [FieldSelect.nativeReturn,rightTable,op,right_next,ih,active_move]
    | two l r =>
      cases choices with
      | nil => simp [FieldSelect.nativeReturn,rightTable,op]
      | cons b bs => cases b <;> simp only [FieldSelect.nativeReturn,rightTable,op,Bool.false_eq_true,
          ite_false,ite_true,right_next,ih,active_move]

/-- All branches of the widened routine still halt at the same native cutoff. -/
theorem right_bounded (tape : Fin m) (P : TapeTable R Γ 1) (blank : Γ) (f : ℕ) (q : R) (ts : Fin m → SymbolTape Γ) :
    TapeStops (rightTable (Q := Q) tape P) blank f (.inr q) ts ↔ TapeStops P blank f q (fun _ => ts tape) := by
  induction f generalizing q ts with
  | zero => rfl
  | succ f ih =>
    cases op : P q (fun _ => (ts tape).head) <;> simp only [TapeStops,rightTable,op,right_next,ih,active_move]

end FiniteScalarLibrary

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAFiniteScalarRow

/-! # Recovering the true finite-field subtotal suffix from a prepared task

The seven-word task identifies its cell by the stored call-row address. The team
loads this cell's actual report width and packs the last bits of the external bank
into its reusable scratch region.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FiniteScalarBatch

open VPVNP.BurstRAM Packing.Directory.ISA CellDispatch

/-- Address computation after loading the existing seven-word task. Registers 50,
51, and 52 contain the call-directory base, the actual-tail table base, and three. -/
def suffix : Code := .block [.binary .sub 15 46 50,.binary .div 15 15 52,.binary .add 15 51 15,
  .load 12 15,.binary .sub 13 5 12,.binary .add 3 4 13,.copy 4 12,.copy 5 6,.copy 2 40]

/-- The row preparation is a deterministic native read of the compact directory and
the actual tail-length column. -/
def locate : Code := .seq TypedBatch.fetch suffix

/-- Counted cursor advance after returning from fixed field macro one. -/
def advance : Code := .binary .add 43 43 47

/-- Complete instructions of one scalar row of the team. -/
def body : Code := .seq locate (.seq FiniteScalarCall.code advance)

/-- Retained task-table and tail-table registers at each row. -/
def Ready {w : ℕ} (table count calls tails i : ℕ) (s : Bank w) : Prop :=
  TypedBatch.Ready table count i s ∧ (s 50).val=calls ∧ (s 51).val=tails ∧ (s 52).val=3

/-- The source task has this global cell number and these bit-major claim values.
The preceding bits in the exterior bank are the canonical supplied ports. -/
structure Row where
  /-- Decoded seven-word task specifying the cell buffers and its call-directory address. -/
  task : TypedBatch.Task
  /-- Global cell index recovered from the call-row address to look up the report length. -/
  cell : ℕ
  /-- Supplied port bits that precede the report in the external bank. -/
  supplied : List Bool
  /-- Bit-major subtotal claims packed into scratch words for the scalar routine. -/
  claims : List Bool

/-- The actual report-bit source address. -/
def Row.src (r : Row) := r.task.cell.externalBase+r.supplied.length

/-- The packed report words delivered to the scalar routine. -/
def Row.words (r : Row) (w : ℕ) := CompactFrame.pack w r.claims

/-- The new memory consists of the original bank with the packed claims stored
in the task's existing reusable scratch interval. -/
def Row.image {w : ℕ} (r : Row) (m : Memory w) := putWords m r.task.cell.scratchBase (r.words w)

/-- Exact addressing and contents in the shared bank on entry to this scalar row. -/
structure Stored {w : ℕ} (r : Row) (m : Memory w) (table calls tails i : ℕ) : Prop where
  task : r.task.Stored m table i
  call : r.task.callRow=calls+3*r.cell
  tail : (m (tails+r.cell)).val=r.claims.length
  bank : r.task.cell.external=r.supplied++r.claims
  bits : CompactWrite.Source m r.src r.claims

/-- Word-range and disjointness conditions for the public tail read and packed scratch output. -/
structure Fits (r : Row) (w tails : ℕ) : Prop where
  index : tails+r.cell < 2^w
  start : r.src < 2^w
  source : r.src+r.claims.length ≤ 2^w
  dest : r.task.cell.scratchBase+(r.words w).length ≤ 2^w
  count : (r.words w).length < 2^w
  apart : CompactWrite.Disjoint r.src r.claims.length r.task.cell.scratchBase (r.words w).length

variable {w table count calls tails i : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem locate_run (r : Row) (s : Bank w) (m : Memory w) (ready : Ready table count calls tails i s)
    (stored : Stored r m table calls tails i) (fit : Fits r w tails) (hi : i < count) (space : table+7*count ≤ 2^w) :
    ∃ es t, Runs pub mac locate s m es t m ∧ traceCost es ≤ locate.slots ∧
      readings t 2=w ∧ readings t 3=r.src ∧ readings t 4=r.claims.length ∧ readings t 5=r.task.cell.scratchBase := by
  obtain ⟨fs,u,fetch,hf,kept,reg,cr⟩ := TypedBatch.fetch_run (pub:=pub) (macros:=mac) r.task s m ready.1 stored.task hi space
  have c0 : readings u 50 = calls := (congrArg Fin.val (fetch.keepsReg (by decide : TypedBatch.fetch.keeps 50=true))).trans ready.2.1
  have t0 : readings u 51 = tails := (congrArg Fin.val (fetch.keepsReg (by decide : TypedBatch.fetch.keeps 51=true))).trans ready.2.2.1
  have three : readings u 52 = 3 := (congrArg Fin.val (fetch.keepsReg (by decide : TypedBatch.fetch.keeps 52=true))).trans ready.2.2.2
  have addr : readings u 46 = calls+3*r.cell := cr.trans stored.call
  have width : readings u 40=w := kept.1
  have ext : readings u 5 = r.supplied.length+r.claims.length := reg.externalLength.trans (by rw [stored.bank,List.length_append])
  have tail : readings m (tails+r.cell) = r.claims.length := stored.tail
  have safe : suffix.safeReadOnly w (readings pub) (readings m) (readings u) := by
    simp (config := {decide := true}) [suffix,Code.block,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,
      c0,t0,three,addr,ext,reg.externalBase,tail]
    exact ⟨fit.index,fit.start⟩
  obtain ⟨gs,t,run,hg,hreg⟩ := suffix.runReadOnly pub mac m u safe
  refine ⟨_,t,fetch.seq run,?_,?_⟩
  · rw [show traceCost (fs++gs) = traceCost fs + traceCost gs from VPVNP.RAMBuckets.cost_append ..]
    exact Nat.add_le_add hf hg
  · rw [hreg]
    simp (config := {decide := true}) [suffix,Code.block,Code.evalNat,addressOp,
      c0,t0,three,addr,ext,reg.externalBase,reg.scratch,tail,width,Row.src]

/-- Native tick allowance for this one local task, including its scalar burst read.
The outer loop guard is charged separately. -/
def Row.cost (r : Row) (w : ℕ) := locate.slots + CompactWrite.setup.slots + (CompactWrite.step.slots+1)*r.claims.length +
  2+FiniteScalarCall.count.slots+1+(r.words w).length+1

/-- Every returning path of this row has the same positive outer trace and scalar
burst. The exposed deterministic prefix and exact event support field reweighting. -/
theorem body_run (r : Row) (s : Bank w) (m : Memory w) (hw : 0 < w) (ready : Ready table count calls tails i s)
    (stored : Stored r m table calls tails i) (fit : Fits r w tails) (hi : i < count) (space : table+7*count ≤ 2^w)
    (scalar : ∀ bs, mac 1 (r.words w) bs = if bs.isEmpty then some .plus else none) :
    ∃ pre u t, Runs pub mac (.seq locate FiniteScalarCall.prepare) s m pre u (r.image m) ∧
      let es := pre ++ [FiniteScalarCall.event r.task.cell.scratchBase (r.words w),tick w]
      Runs pub mac body s m es t (r.image m) ∧ traceCost es ≤ r.cost w ∧ Ready table count calls tails (i+1) t ∧
      ∀ gs v mv, Runs pub mac body s m gs v mv → gs=es ∧ v=t ∧ mv=r.image m := by
  obtain ⟨fs,a,loc,hf,width,src,num,dest⟩ := locate_run (pub:=pub) (mac:=mac) r s m ready stored fit hi space
  obtain ⟨gs,u,prep,call,cost,unique⟩ := FiniteScalarCall.run (pub:=pub) (macros:=mac) a m r.claims hw
    width src num dest stored.bits fit.apart fit.source fit.dest fit.count scalar
  have prior := loc.seq call
  have live : Ready table count calls tails i u := by
    simp only [Ready,TypedBatch.Ready,prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 40=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 41=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 42=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 43=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 44=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 47=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 50=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 51=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 52=true)]
    exact ready
  let v := Function.update u (43 : Reg) (VPVNP.BurstRAM.PrivateRAM.BinaryOp.add.eval (u 43) (u 47))
  have incr : Runs pub mac advance u (r.image m) [tick w] v (r.image m) := .localStep _ rfl rfl
  have eq : (fs++gs)++[FiniteScalarCall.event r.task.cell.scratchBase (r.words w),tick w] =
      fs++((gs++[FiniteScalarCall.event r.task.cell.scratchBase (r.words w)])++[tick w]) := by simp
  refine ⟨_,u,v,loc.seq prep,?_,?_,?_,?_⟩
  · rw [eq]; exact loc.seq (call.seq incr)
  · rw [eq]
    rw [show traceCost (fs++((gs++[_])++[_])) = traceCost fs+(traceCost (gs++[FiniteScalarCall.event r.task.cell.scratchBase (r.words w)])+1) by
      rw [traceCost,VPVNP.RAMBuckets.cost_append,VPVNP.RAMBuckets.cost_append]; rfl]
    dsimp only [Row.cost,Row.words]
    omega
  · obtain ⟨⟨hw0,hb,hn,hix,hs,h1⟩,hc,ht,h3⟩ := live
    have hlim := hn ▸ (u 42).isLt
    simp (config := {decide := true}) [Ready,TypedBatch.Ready,v,VPVNP.BurstRAM.PrivateRAM.BinaryOp.eval,
      Fin.val_add,hw0,hb,hn,hix,hs,h1,hc,ht,h3,Nat.mod_eq_of_lt (by omega : i+1 < 2^w)]
  · intro es z mz hr
    obtain ⟨a',m',ts,ys,rfl,first,rest⟩ := Runs.seq_iff.mp hr
    obtain ⟨rfl,rfl,rfl⟩ := loc.unique_of_deterministic (by decide) first
    obtain ⟨b',mb,hs,ks,rfl,second,last⟩ := Runs.seq_iff.mp rest
    obtain ⟨rfl,rfl,rfl⟩ := unique _ _ _ second
    obtain ⟨rfl,rfl,rfl⟩ := incr.unique_of_deterministic (by decide) last
    exact ⟨eq.symm,rfl,rfl⟩

end RoutingISA.FiniteScalarBatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeSenderAssignments

/-! # Removing the sender predicate from the local choice domain

The true source and routed word are independent of the team's locally guessed wires
when those words lie outside every earlier write. Thus a failed sender check rejects
all guesses, and otherwise every fixed-width local word has its own complete return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ} {f : BroadcastFrame} (rows : ℕ → Range w) (pub : Arg → Word w) (m : Memory w)
    (frame : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (sep : ∀ i < (directoryFrame pub m 13).val, (rows i).scheduleSeparated (directoryFrame pub m 0) pub m f.teams)
    (peer : ∀ i < (directoryFrame pub m 13).val, (rows i).teamB.val < f.teams)
    (kept : ∀ k < (directoryFrame pub m 13).val, (rows k).selected (directoryFrame pub m 0) = some (some .sendData) →
      ∀ j < (rows k).width.val, ∀ i < k, (rows i).protectsCell (directoryFrame pub m 0) ((rows k).source.val+j) ∧
        (rows i).protectsCell (directoryFrame pub m 0) ((rows k).senderAddress pub m j))

/-- The single chronological Boolean string naming the local shared-wire choices. -/
abbrev LocalSlots := Fin (choiceOffset rows (directoryFrame pub m 0) (directoryFrame pub m 13).val) → Bool

/-- The physical sender check before any destination is written. -/
def SendersMatch : Prop :=
  ∀ i < (directoryFrame pub m 13).val, (rows i).senderMatches (directoryFrame pub m 0) pub m

include frame fit sep peer kept in
/-- The typed sender predicate on each actual guessed word is precisely the original
read-only comparison. Both addresses are preserved through all preceding writes. -/
theorem localSlots_check (b : LocalSlots rows pub m) :
    (∀ i < (directoryFrame pub m 13).val, (rows i).senderMatches (directoryFrame pub m 0) pub
      (tableMemory rows (directoryFrame pub m 0) pub m (decodeChoices rows (directoryFrame pub m 0) (List.ofFn b)) i)) ↔
      SendersMatch rows pub m := by
  have ht : (directoryFrame pub m 0).val = f.team := by simpa [directoryFrame,frameField,readings] using frame.1
  exact forall_congr' fun i => forall_congr' fun hi =>
    table_senderMatches_stable rows _ pub m _ i frame fit ht (fun j hj => sep j (hj.trans hi)) (peer i hi) (kept i hi)

/-- On true sender words the reindexing changes only the proofs carried by the subtype. -/
def localSlotsEquiv (yes : SendersMatch rows pub m) :
    LocalSlots rows pub m ≃ SenderWords rows pub m where
  toFun b := ⟨b,(localSlots_check rows pub m frame fit sep peer kept b).mpr yes⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

include frame fit sep peer kept in
/-- An incorrect physical sender word rejects the entire local choice domain. -/
theorem noSenderWords (bad : ¬ SendersMatch rows pub m) : IsEmpty (SenderWords rows pub m) :=
  ⟨fun b => bad ((localSlots_check rows pub m frame fit sep peer kept b.val).mp b.property)⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FinitePrewireGeometry

/-! # Sewing two trivalent one-bit networks at their matching ports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FinitePrewire

open Crossing
open scoped BigOperators Classical

variable {D : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    (O : Network D (Y ⊕ X) (fun _ => 1)) (N : Network D X (fun _ => 1))

/-- The free and the glued terminals are both single-bit ports. -/
private abbrev joinBits : Y ⊕ X → ℕ := Sum.elim (fun _ => 1) (fun _ => 1)

/-- Identical sites, edges, widths and attachments, with the port family
expressed in the two cases consumed by the sewing constructor. -/
abbrev splitOuter : Network D (Y ⊕ X) (joinBits (X := X) (Y := Y)) where
  Site := O.Site
  Edge := O.Edge
  finiteSite := O.finiteSite
  finiteEdge := O.finiteEdge
  src := O.src
  dst := O.dst
  width := O.width
  attach := O.attach
  position := O.position
  in_ball := O.in_ball

omit [Fintype X] [Fintype Y] in
private theorem joinWidth (p : Y ⊕ X) : joinBits p = 1 := by cases p <;> rfl

/-- The outer factors consume the same bit at each public and joining terminal. -/
def splitTables {A : Type*} (table : O.Tables A) : (splitOuter O).Tables A :=
  fun v a y => table v a (fun p i => y p (i.cast (joinWidth p.val).symm))

/-- The network on the remaining free field slots. Each joining cable
replaces one port on either side. -/
abbrev sewn := (splitOuter O).sew N

/-- The actual local factor attached to each old site after sewing. -/
def sewnTables {A : Type*} (ot : O.Tables A) (nt : N.Tables A) : (sewn O N).Tables A :=
  (splitOuter O).sewTables N (splitTables O ot) nt

omit [Fintype Y] in
/-- Matching old and new ports gives the exact pointwise tensor contraction
over one shared choice of each join bit. -/
theorem value_sewn {A : Type*} [CommSemiring A] (ot : O.Tables A) (nt : N.Tables A)
    (y : Y → Bool) :
    (sewn O N).value (sewnTables O N ot nt) (fun p _ => y p) =
    ∑ x : X → Bool, O.value ot (fun p _ => p.elim y x) * N.value nt (fun p _ => x p) := by
  rw [sewnTables, Network.value_sew]
  let eqv : Ports (fun _ : X => 1) ≃ (X → Bool) :=
    Equiv.piCongrRight fun _ => Equiv.funUnique (Fin 1) Bool
  apply Finset.sum_equiv eqv (fun _ => by simp)
  intro z _
  have hz (i : X) (j : Fin 1) : z i j = eqv z i := congrArg (z i) (Subsingleton.elim _ _)
  apply congrArg₂ (· * ·)
  · unfold Network.value
    apply Finset.sum_congr (Finset.ext fun _ => by simp)
    intro a _
    apply Finset.prod_congr (Finset.ext fun _ => by simp)
    intro v _
    apply congrArg (ot v (fun e => a e.val))
    funext p j
    rcases p with ⟨q | i,hp⟩
    · rfl
    · exact hz i _
  · apply congrArg (N.value nt)
    funext i j
    exact hz i j

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0247 (degree_eq)

omit [Fintype Y] in
private theorem sewn_edges_sum (f : (sewn O N).Edge → ℕ) :
    (∑ e, f e) = (∑ i : X, f (.inl i)) + (∑ o : O.Edge, f (.inr (.inl o))) +
      (∑ n : N.Edge, f (.inr (.inr n))) := by
  rw [Nat.add_assoc]
  exact (Fintype.sum_sum_type f).trans (congrArg _ (Fintype.sum_sum_type (fun e => f (.inr e))))

private theorem sewn_degree (v : (sewn O N).Site) :
    (sewn O N).bitDegree v = v.elim O.bitDegree N.bitDegree := by
  rcases v with o | n
  · change (sewn O N).bitDegree (.inl o) = O.bitDegree o
    rw [degree_eq (sewn O N) (.inl o), degree_eq O o]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [sewn_edges_sum O N, sewn_edges_sum O N]
    dsimp only [sewn, Network.sew, splitOuter]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq,
      Sum.inr_ne_inl, ite_false, Finset.sum_const_zero, Nat.zero_add, Nat.add_zero]
    omega
  · change (sewn O N).bitDegree (.inr n) = N.bitDegree n
    rw [degree_eq (sewn O N) (.inr n), degree_eq N n]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [sewn_edges_sum O N, sewn_edges_sum O N]
    dsimp only [sewn, Network.sew, splitOuter]
    simp only [Sum.elim_inl, Sum.elim_inr, Sum.inr.injEq, Sum.inl_ne_inr,
      ite_false, Finset.sum_const_zero, Nat.zero_add, Nat.add_zero]
    omega

/-- Trivalence is preserved at every site, including sites with several joining ports. -/
theorem trivalent_sewn (ho : O.Trivalent) (hn : N.Trivalent) : (sewn O N).Trivalent := by
  refine ⟨?_,?_⟩
  · rintro (i | e | e)
    · rfl
    · exact ho.1 e
    · exact hn.1 e
  · intro v
    rw [sewn_degree]
    cases v with
    | inl o => exact ho.2 o
    | inr n => exact hn.2 n

omit [Fintype Y] in
/-- Joining preserves distinct free input leaves when the outer leaves are distinct. -/
theorem sewn_attach_injective (h : Function.Injective O.attach) : Function.Injective (sewn O N).attach :=
  fun _ _ he => Sum.inl.inj (h (Sum.inl.inj he))

/-- Each join becomes one cable and the two consumed ports disappear from the count. -/
theorem sewn_volume : (sewn O N).bitVolume + Fintype.card X = O.bitVolume + N.bitVolume := by
  change Fintype.card (O.Site ⊕ N.Site) + Fintype.card (X ⊕ O.Edge ⊕ N.Edge) +
    Fintype.card Y + Fintype.card X = (Fintype.card O.Site + Fintype.card O.Edge +
    Fintype.card (Y ⊕ X)) + (Fintype.card N.Site + Fintype.card N.Edge + Fintype.card X)
  simp only [Fintype.card_sum]
  omega

end FinitePrewire

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorNativeRun

/-! # Complete execution of the sparse exterior writer on a real cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM CellPacketEncode RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Cost for the loop and its terminal case. No term is proportional to the
logical width of an omitted interval. -/
def ticks (w : ℕ) (ss : List Span) (tail : List Bool) :=
  (20+11*w)*(ss.length+1)+7*(ss.map fun r => r.bits.length).sum+7*tail.length

private theorem scan_run (s : Bank w) (m : Memory w) (table width pos tb : ℕ) (ss : List Span) (tail : List Bool)
    (const : Constants (readings s)) (ptr : readings s 21=table) (past : readings s 22=table+3*ss.length)
    (logical : readings s 26=pos) (dense : readings s 23=width)
    (base : readings s 24=tb) (len : readings s 25=tail.length) (ordered : Ordered width pos ss)
    (stored : Stored m table tb ss tail)
    (room : Room w table tb (readings s 20) (encode width tail pos ss).length ss tail) :
    BoundedRun pub mac (.seq (.whileLt 21 22 span) finish) s m (ticks w ss tail)
      (Output (.ofWords s m) (encode width tail pos ss)) := by
  have bound : width<2^w := dense ▸ (s 23).isLt
  induction ss generalizing s m table pos with
  | nil =>
    have sep : CompactWrite.Disjoint tb tail.length (readings s 20)
        (1+(codeWord (width-pos).bits).length+tail.length) := by
      simpa [encode,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using room.reportApart
    have fit := room.outputFits
    simp only [encode,List.length_cons,List.length_append] at fit
    obtain ⟨es,t,mt,g,hg,effect⟩ := finish_run (pub:=pub) (mac:=mac) s m width pos tb tail
      const dense logical base len ordered room.reportFits stored.reports sep (by omega)
    have guard : ¬s 21 < s 22 := by change ¬readings s 21 < readings s 22; simp [ptr,past]
    refine ⟨_,t,mt,(Runs.whileDone guard).seq g,?_,effect⟩
    change 1+traceCost es ≤ ticks w [] tail
    have bits : (width-pos).bits.length ≤ w := Nat.size_eq_bits_len _ ▸
      Nat.size_le.mpr ((Nat.sub_le width pos).trans_lt bound)
    simp only [ticks,List.length_nil,Nat.zero_add,Nat.mul_one,List.map_nil,List.sum_nil,Nat.mul_zero,Nat.add_zero]
    omega
  | cons r rs ih =>
    let first := recordBits pos r
    let rest := encode width tail r.stop rs
    have split : encode width tail pos (r::rs)=first++rest := encode_cons ..
    rw [split,List.length_append] at room
    have tab := room.tableFits
    have source := stored.sources r List.mem_cons_self
    have after := ordered_bound ordered.2
    have row : Row m table r := by simpa using stored.rows ⟨0,by simp⟩
    have sep := (split_apart (room.sourcesApart r List.mem_cons_self)).1
    have fit := room.outputFits
    have hfirst : first.length=1+(codeWord (r.start-pos).bits).length+(codeWord r.bits).length := record_length ..
    rw [hfirst] at sep fit
    simp only [List.length_cons,Nat.mul_succ] at tab past
    obtain ⟨es,t,mt,g,hg,pointer,position,effect⟩ := span_run (pub:=pub) (mac:=mac) s m r table pos
      const ptr logical row ordered.1 source (by omega) (room.sourcesFit r List.mem_cons_self)
      (after.trans_lt bound) sep (by omega)
    have output : Output (.ofWords s m) first (.ofWords t mt) := effect
    have cursor : readings t 20=readings s 20+first.length := output.cursor
    have carry (j : Reg) (hj : span.keeps j=true) : readings t j=readings s j := congrArg Fin.val (g.keepsReg hj)
    have room' : Room w (table+3) tb (readings t 20) rest.length rs tail := cursor ▸ room.next
    have past' : readings t 22=table+3+3*rs.length := by rw [carry 22 (by decide),past]; omega
    obtain ⟨fs,u,mu,remaining,hr,more⟩ := ih t mt (table+3) r.stop
      (keeps_constants g (by decide) (by decide) (by decide) const) pointer past' position
      ((carry 23 (by decide)).trans dense) ((carry 24 (by decide)).trans base)
      ((carry 25 (by decide)).trans len) ordered.2 (stored.next room output) room'
    have bits : (r.start-pos).bits.length ≤ w := Nat.size_eq_bits_len _ ▸ Nat.size_le.mpr
      ((Nat.sub_le ..).trans_lt ((Nat.le_add_right r.start r.bits.length).trans_lt (after.trans_lt bound)))
    have guard : s 21<s 22 := show readings s 21<readings s 22 by omega
    cases remaining with
    | atom hc _ _ => contradiction
    | @seq _ _ _ _ vs _ _ ws _ _ before last =>
      refine ⟨_,_,_,(Runs.whileStep guard g before).seq last,?_,split ▸ output.append more⟩
      rw [show traceCost (_++ws)=traceCost _+traceCost ws from VPVNP.RAMBuckets.cost_append ..]
      change 1+traceCost (es++vs)+traceCost ws ≤ _
      rw [show traceCost (es++vs)=traceCost es+traceCost vs from VPVNP.RAMBuckets.cost_append ..]
      rw [show traceCost (vs++ws)=traceCost vs+traceCost ws from VPVNP.RAMBuckets.cost_append ..] at hr
      simp only [ticks,List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ,Nat.mul_add] at hr ⊢
      omega

/-- The full program reads the actual sorted three-word table, serializes only
its live bits, and appends the raw report suffix. The output cursor is exactly
the exclusive end of the encoded exterior. -/
theorem write_run (s : Bank w) (m : Memory w) (table width tb : ℕ) (ss : List Span) (tail : List Bool)
    (wide : 2<2^w) (ptr : readings s 21=table) (past : readings s 22=table+3*ss.length)
    (dense : readings s 23=width) (base : readings s 24=tb) (len : readings s 25=tail.length)
    (ordered : Ordered width 0 ss) (stored : Stored m table tb ss tail)
    (room : Room w table tb (readings s 20) (encode width tail 0 ss).length ss tail) :
    BoundedRun pub mac write s m (4+ticks w ss tail)
      (Output (.ofWords s m) (encode width tail 0 ss)) := by
  have safe : initRegs.safeReadOnly w (readings pub) (readings m) (readings s) := by
    change (0 < 2^w ∧ 1 < 2^w ∧ 2 < 2^w ∧ 0 < 2^w)
    omega
  obtain ⟨es,t,g,hg,regs⟩ := initRegs.runReadOnly pub mac m s safe
  have carry (j : Reg) (hj : initRegs.keeps j=true) : readings t j=readings s j := congrArg Fin.val (g.keepsReg hj)
  have state : Constants (readings t) ∧ readings t 26=0 := by
    simp (config:={decide:=true}) [Constants,regs,initRegs,Code.block,Code.evalNat]
  have dst := carry 20 (by decide)
  obtain ⟨fs,z,mz,q,hq,out⟩ := scan_run (pub:=pub) (mac:=mac) t m table width 0 tb ss tail state.1
    ((carry 21 (by decide)).trans ptr) ((carry 22 (by decide)).trans past) state.2
    ((carry 23 (by decide)).trans dense) ((carry 24 (by decide)).trans base)
    ((carry 25 (by decide)).trans len) ordered stored (dst ▸ room)
  exact ⟨_,z,mz,g.seq q,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hg hq),
    ⟨out.cursor.trans (congrArg (·+_) dst),out.memory.trans (congrArg (fun d => putDigits _ d _) dst)⟩⟩

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI

end
