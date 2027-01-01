module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0394
public import OAI.Computability.BorderVNP.PlaneProof.S0423B
public import OAI.Computability.BorderVNP.PlaneProof.S0395
public import OAI.Computability.BorderVNP.PlaneProof.S0421B
public import OAI.Computability.BorderVNP.PlaneProof.S0416B
public import OAI.Computability.BorderVNP.PlaneProof.S0243
public import OAI.Computability.BorderVNP.PlaneProof.S0421

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedWiredSeedTagModels

/-! # The initial grouped seed models every tagged term in the selected history

The finite-port enumeration changes at the initial epoch. The same native
work predicate and tagged observations are read at the actual returned edge
rows and the original tile ordinals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Packing.DeckGrid Packing.PhysicalEpochs
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction GridPlacement Shortening.PreparedBins
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar Inherited BottomGridBank BottomReports DeckGrid.WiredWitness
open Diagonal.CellEntries Inherited.Site.Programs
open scoped Classical
set_option maxHeartbeats 2200000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n g d : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np) (copies : ℕ)

/-- Use the same deck-site equality as the original sparse seed checker. -/
noncomputable local instance tagModelsDeckEq {q l : ℕ} : DecidableEq (Fin q → Deck (l+2)) := Classical.decEq _

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation "channels" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G axes d order position copies)
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation "L₀" => seedBundle G axes d order position copies

variable {Gadget : Type} (number : Gadget ↪ ℕ) (z : Fin copies → W.Hidden position)
local notation3 "tags" => (W.bundle (Gadget := Gadget) position copies z).tags
local notation3 "pred" => fun c => W.seedBirthPredicate position tag siteID edgeID portID c z

omit [NeZero D] in
/-- All the sparse programs installed on the grouped source grid model the
true bundled tags on the original row-major cable and port order. -/
theorem wiredSeedPrograms_tagModels :
    TagModels L₀ channels groups (wiredSeedPrograms W position tag siteID edgeID portID copies)
      tags number pred := by
  intro c a x
  exact ⟨W.seedTagRead position tag siteID edgeID portID channels groups c number z a x⟩

open BorderVNP.Epoch.Round
attribute [local instance] portFintype

variable {w : ℕ} (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
    (words : Pins S (d+1) (SelectedSchedule.boundary S (d+1)) w 0 → Bool)

local notation3 (prettyPrint := false) "a₀" => seedState S G d order position copies table words
local notation3 "states" => wiredSeedStatePrograms S W position tag siteID edgeID portID copies table words

/-- The saved initial machine, including its actual returned row names and
layer-zero finite-port enumeration, reads every hidden tuple correctly. -/
theorem wiredSeedStatePrograms_tagModels :
    TagModels (a₀).pack.layout (a₀).rows.edge groups states tags number pred := by
  let outer := portFintype (k := fan S) (b := 0) (P := Fin tiles)
  have actual := wiredSeedPrograms_tagModels W position tag siteID edgeID portID copies number z
  have changed := TagModels.changePrivate (Fin.fintype tiles) outer L₀ channels groups
    (wiredSeedPrograms W position tag siteID edgeID portID copies) tags number pred actual
  exact @TagModels.renumber _ _ _ _ outer _ _ _ L₀ channels groups states tags number pred _ _ changed (a₀).rows.edge groups
    (congrArg Shortening.PublicCapacity.Shape.edges (gridShape_zero S d)) rfl
    (seedState_rows S G d order position copies table words).2 (fun _ => rfl)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPrivateCoreEquiv

/-! # Recovering one fully tagged mathematical assignment from the checked private banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries
open scoped Classical

variable {D ns ne np n d blocks b h K s : ℕ} {P Cell J Param Gadget Team : Type} [Fintype P] [Fintype Cell]
    [DecidableEq Cell] {bits' : P → ℕ} (N : Network D P bits') (cell : N.Site → Cell)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (state : Site.Programs N)
    (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (bank : Ports bits')
    (number : Gadget ↪ ℕ) (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N edgeID portID state (tags z) number (carryPred host (birthPredicate slabs mult z)))

local notation3 "size" => placedSize N state
local notation3 "supply" => pathSupply N cell edgeID portID owners slot bank
local notation3 "whereAt" => (fun (_ : Routed (b:=b) (s:=s) owners) j => retainedLocation N state host slabs mult birthWidth j)
local notation3 "expected" => taggedExpected N cell edgeID portID state host slabs mult owners supply number tags model
local notation3 "extract" => extractBottom N cell siteID size owners slabs mult whereAt
local notation3 "Bank" => (c : Cell) → Fin (externalBase N cell c size) → Bool
local notation3 "full" => taggedCellsEquiv N cell siteID edgeID portID state host slabs mult birthWidth owners supply number tags model

/-- The physical prefix supplied both endpoint zero pins and a successful
original site table with its uniquely completed staging bank in every cell. -/
def CorePassed (q : Routed (b:=b) (s:=s) owners) (raw : (c : Cell) → Fin (externalBase N cell c (placedSize N state)) → Bool) :
    Prop :=
  let z := extract q raw
  let g := fun c => privateWires N cell size c (raw c)
  Path.Pins N cell slot (rawPath N cell edgeID state owners q raw) ∧
    ∀ c (v : {v : N.Site // cell v=c}), (tags z) v.val (localWire N cell edgeID portID owners supply q c (g c) v)
      (localPort N cell edgeID portID owners supply q c v) ≠ 0 ∧
      siteWords N cell c siteID size (privateStaging N cell size c (raw c)) v = expected z q c (g c) v

local notation3 "passes" => CorePassed N cell siteID edgeID portID state host slabs mult birthWidth owners slot bank number tags model

variable (pos : Packet n d blocks → TableEntry n b h K s → Gadget)

/-- The physical predicate splits into its stage-image condition and
the very tag guard used in the polynomial expansion. -/
theorem corePassed_iff (q : Routed (b:=b) (s:=s) owners) (raw : Bank) :
    passes q raw ↔
      (∀ c, siteWords N cell c siteID size (privateStaging N cell size c (raw c)) =
        expected (extract q raw) q c (privateWires N cell size c (raw c))) ∧
      pathTag N cell slot (tags (extract q raw)) bank pos (rawPath N cell edgeID state owners q raw) ≠ 0 := by
  let z := extract q raw
  let path := rawPath N cell edgeID state owners q raw
  rw [pathTag_nonzero_iff]
  constructor
  · rintro ⟨pad,good⟩
    refine ⟨fun c => funext fun v => (good c v).2,pad,?_⟩
    intro v
    have live := (good (cell v) ⟨v,rfl⟩).1
    rw [localWire_path,localPort_path] at live
    exact live
  · rintro ⟨staging,pad,alive⟩
    refine ⟨pad,fun c v => ⟨?_,congrFun (staging c) v⟩⟩
    rw [localWire_path,localPort_path]
    exact alive v.val

/-- Every true physical core with all pads, cells and staged words checked
has exactly one bottom witness and one passing cube path, and conversely.
No field evaluation or total-count hypothesis is used by this bijection. -/
noncomputable def coreEquiv :
    {a : Routed (b:=b) (s:=s) owners × Bank // passes a.1 a.2} ≃
      (Σ z : BottomChoices slabs mult, {p : Path N cell n d blocks b h K s // pathTag N cell slot (tags z) bank pos p ≠ 0}) := by
  let Native := CheckedCells N cell siteID size owners expected extract
  let good := fun p : BottomChoices slabs mult × Path N cell n d blocks b h K s =>
    pathTag N cell slot (tags p.1) bank pos p.2 ≠ 0
  let e : {a : Routed (b:=b) (s:=s) owners × Bank // passes a.1 a.2} ≃ {u : Native // good (full u)} :=
    { toFun a := by
        have ok := (corePassed_iff N cell siteID edgeID portID state host slabs mult birthWidth owners slot bank number tags
          model pos a.val.1 a.val.2).mp a.property
        exact ⟨⟨a.val.1,a.val.2,ok.1⟩,ok.2⟩
      invFun u := ⟨(u.val.1,u.val.2.val),(corePassed_iff N cell siteID edgeID portID state host slabs mult birthWidth
        owners slot bank number tags model pos u.val.1 u.val.2.val).mpr ⟨u.val.2.property,u.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let rest : {p // good p} ≃ (Σ z : BottomChoices slabs mult, {p : Path N cell n d blocks b h K s //
      pathTag N cell slot (tags z) bank pos p ≠ 0}) :=
    ⟨fun p => ⟨p.val.1,p.val.2,p.property⟩,fun p => ⟨(p.1,p.2.val),p.2.property⟩,fun _ => rfl,fun _ => rfl⟩
  exact (e.trans (Equiv.subtypeEquivOfSubtype (p:=good) full)).trans rest

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCellReportCountChoice

/-! # The unique native little-endian count spelling in each physical report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse VPVNP.TapeWord VPVNP.BurstRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0421B (count_bits use_bits)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0317 (word_eq_value)
open scoped Classical

private theorem bank_words (pre tail : List Bool) :
    literalBitsAt (fun i => (lookup (pre++tail) i).toNat) pre.length tail := by
  intro i
  have hi : i.val < tail.length := by simpa using i.isLt
  simp [lookup,List.head?_drop,hi]

/-- Actual bit-bank readback of the supplemental count and use choices,
separating the RAM array address from the index in the private assignment. -/
theorem ReportCell.bankRead {l : ReportLayout} (c : ReportCell l) (pre : List Bool) :
    (∀ g j, lookup (pre++c.bits) (pre.length+g.val*l.countWidth+j.val) = c.counts g j) ∧
      useBitsAt (fun i => (lookup (pre++c.bits) i).toNat) (pre.length+l.gadgets*l.countWidth) c.bundles := by
  let m := fun i => (lookup (pre++c.bits) i).toNat
  have hh : literalBitsAt m pre.length c.bits := bank_words pre c.bits
  rw [literalBitsAt,ReportCell.bits,List.map_append] at hh
  refine ⟨fun g j => ?_,use_bits m _ _ ?_⟩
  · have b := count_bits m pre.length c.counts hh.left g j
    change (lookup (pre++c.bits) (pre.length+g.val*l.countWidth+j.val)).toNat = (c.counts g j).toNat at b
    cases hv : lookup (pre++c.bits) (pre.length+g.val*l.countWidth+j.val) <;>
      cases hf : c.counts g j <;> simp [hv,hf] at b ⊢
  · simpa [literalBitsAt,List.length_flatten,List.map_ofFn,Function.comp_def,List.ofFn_const] using hh.right

/-- The unique count spelling for every ID, including IDs occurring zero times. -/
noncomputable def observationCounts (obs : List (Bool × Option ℕ)) (g d : ℕ) : Fin g → Fin d → Bool :=
  fun i => VPVNP.RAMSerialization.wordBits d ⟨(obs.filterMap Prod.snd).count i.val % 2^d,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

private theorem count_value (obs : List (Bool × Option ℕ)) (g d : ℕ)
    (hfit : ∀ i : Fin g, (obs.filterMap Prod.snd).count i.val < 2^d) (i : Fin g) :
    value (List.ofFn (observationCounts obs g d i)) = (obs.filterMap Prod.snd).count i.val :=
  (value_wordBits ⟨_,Nat.mod_lt _ (Nat.two_pow_pos _)⟩).trans (Nat.mod_eq_of_lt (hfit i))

/-- At a fixed local observation the actual native count check passes exactly
on its canonical finite-width spelling. Range-checking includes zero-valued
gadget rows. -/
theorem ReportCell.checkedCounts {l : ReportLayout} (c : ReportCell l) (pre : List Bool)
    (obs : List (Bool × Option ℕ)) (range : ∀ i ∈ obs.filterMap Prod.snd, i < l.gadgets)
    (fit : ∀ i : Fin l.gadgets, (obs.filterMap Prod.snd).count i.val < 2^l.countWidth) :
    countsValid (lookup (pre++c.bits)) (countFields pre.length l.gadgets l.countWidth) obs ↔
      c.counts = observationCounts obs l.gadgets l.countWidth := by
  let fields := countFields pre.length l.gadgets l.countWidth
  have hlen : fields.length = l.gadgets := countFields_length ..
  have hd (i : Fin fields.length) : word (lookup (pre++c.bits)) fields[i] =
      value (List.ofFn (c.counts (Fin.cast hlen i))) := by
    have r : fields[i] = List.ofFn (fun j : Fin l.countWidth => pre.length+i.val*l.countWidth+j.val) := by
      change (List.ofFn (fun k : Fin l.gadgets => List.ofFn (fun j : Fin l.countWidth =>
        pre.length+k.val*l.countWidth+j.val)))[i.val] = _
      rw [List.getElem_ofFn]
    rw [r,word_eq_value,List.map_ofFn]
    exact congrArg value (congrArg List.ofFn (funext fun j => (c.bankRead pre).1 (Fin.cast hlen i) j))
  constructor
  · intro h
    funext i
    apply countBits_unique
    rw [count_value _ _ _ fit i]
    let z := Fin.cast hlen.symm i
    have eq := (hd z).symm.trans (h.2 z).symm
    have cast : Fin.cast hlen z = i := Fin.ext rfl
    rw [cast] at eq
    exact eq
  · intro h
    refine ⟨fun i hi => (range i hi).trans_eq hlen.symm,fun z => ?_⟩
    rw [hd z,h,count_value _ _ _ fit]
    rfl

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomFixedReportCell

/-! # The native report cell's count block and canonical physical use suffix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse DiagonalTallyCellReports

/-- Reading the actual native bundles in stable site order gives the use tape
of their original selected wires, with the full private bodies in place. -/
theorem nativeBundles_useTape {J : Type*} (pre : List Bool) (sites : List J)
    (source : J → Bundle) (body : J → List Factor) :
    ((sites.map fun j => physicalBundle (source j).header (body j) (source j).factors (lookup pre)).flatMap
      (fun b => List.ofFn b.uses)) = useTape pre (sites.map source) := by
  induction sites with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons,List.flatMap_cons,useTape] at ih ⊢
    exact congrArg₂ List.append ((source j).useChoice_native pre (body j)).symm ih

private theorem count_length {l : ReportLayout} (c : ReportCell l) :
    (List.ofFn fun g => List.ofFn (c.counts g)).flatten.length=l.gadgets*l.countWidth := by
  simp [List.length_flatten,List.map_ofFn,List.ofFn_const,Function.comp_def]

private theorem use_length (bs : List ReportBundle) :
    (bs.flatMap fun b => List.ofFn b.uses).length = (bs.map ReportBundle.useCount).sum := by
  simp only [List.length_flatMap,List.length_ofFn]
  rfl

/-- A candidate native report cell passes the physical supplemental rows
precisely when its guessed use suffix is the canonical list of the fixed
original assignment. Its checked count digits come before that suffix. -/
theorem reportCell_supplements_iff {l : ReportLayout} (c : ReportCell l)
    (pre : List Bool) (bs : List Bundle) (boxes : List (List Factor))
    (core : ∀ b ∈ bs, b.CorePass pre) (shape : (c.bundles.map ReportBundle.useCount).sum=(bs.map Bundle.useBits).sum) :
    (∀ row ∈ supplements (pre.length+l.gadgets*l.countWidth) bs, row.Valid boxes (lookup (pre++c.bits))) ↔
      c.bundles.flatMap (fun b => List.ofFn b.uses) = useTape pre bs := by
  have h := supplements_iff_useTape pre (List.ofFn fun g => List.ofFn (c.counts g)).flatten
    (c.bundles.flatMap fun b => List.ofFn b.uses) bs boxes core ((use_length _).trans shape)
  simpa only [count_length,ReportCell.bits,List.append_assoc] using h

/-- The checked native cell reads every little-endian count digit and every
physically forced use at its own absolute RAM address. The formal checker
indexes the same bits relative to the cell's original physical prefix. -/
theorem reportCell_read_fixed {l : ReportLayout} (c : ReportCell l) (pre : List Bool) (bs : List Bundle)
    (boxes : List (List Factor)) (core : ∀ b ∈ bs, b.CorePass pre)
    (shape : (c.bundles.map ReportBundle.useCount).sum=(bs.map Bundle.useBits).sum)
    (m : ℕ → ℕ) (words : literalBitsAt m (c.external+c.supplied) c.bits)
    (pass : ∀ row ∈ supplements (pre.length+l.gadgets*l.countWidth) bs, row.Valid boxes (lookup (pre++c.bits))) :
    (∀ g j, m (c.external+c.supplied+g.val*l.countWidth+j.val)=(c.counts g j).toNat) ∧
      literalBitsAt m (c.external+c.supplied+l.gadgets*l.countWidth) (useTape pre bs) := by
  refine ⟨(c.readBits m words).1,?_⟩
  rw [← (reportCell_supplements_iff c pre bs boxes core shape).mp pass]
  rw [literalBitsAt,ReportCell.bits,List.map_append] at words
  simpa only [literalBitsAt,List.length_map,count_length] using words.right

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenPrepRoom

/-! # Width of the actual subdivision banks at a compiled epoch input

A retained bank stores the old site's entire program followed by the new incoming words.
At a relay the new incoming words are also part of the installed bank. The tracked
child capacity therefore pays for all three numerical guards of the frozen prep writer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Diagonal.ExternalSew Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.PhysicalEpochs Packing.Inherited Shortening.PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem raw_room {D d j np w : ℕ} {P K : Type} [Field K] [fin : Fintype P]
    {bits : P → ℕ} (outFin : Fintype P) {L δ : ℝ} {hδ : 0 < δ} {s : Shape}
    (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hδ)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L)
    (hl : j = d) (hp : init.pack = p) (hr : HEq init.routes r)
    (row : Rows s p.layout) (old : @Site.Programs D P fin bits p.layout) (ports : P ↪ Fin np)
    (fit : let orig := congrArg Pack.layout hp.symm
      let saved := congrArg (fun q => q.pack.layout) init.realizes.symm
      let raw := RowTrace.sameRows orig row
      let new := raw.siteRoutes init.routes δ
      let prior := @samePrivatePrograms D P fin bits _ _ orig old
      let sub := @Subdivision.subdividePrivatePrograms D _ _ np P outFin bits init.pack.layout
        (init.routes.routes δ) raw.edge new.edge ports (changePrivateInstance (fin := fin) (fin' := outFin) _ prior)
      let actual := @samePrivatePrograms D P outFin bits _ _ saved sub
      ∀ v, (actual v).program.size < 2^w) :
    (∀ v, @incoming D P fin bits p.layout v < 2^w) ∧ (∀ v, @incoming D P fin bits (r.subdivided δ).layout v < 2^w) ∧
      ∀ v, (old v).program.size + @incoming D P fin bits (r.subdivided δ).layout (.inl v) < 2^w := by
  obtain rfl : outFin = fin := Subsingleton.elim _ _
  subst d; subst p
  obtain rfl := eq_of_heq hr
  rcases init with ⟨p,r,rfl⟩
  let new := row.siteRoutes r δ
  let sub := Subdivision.subdividePrivatePrograms p.layout (r.routes δ) row.edge new.edge ports old
  have bound (v) : (sub v).program.size < 2^w := fit v
  have retained (v) : (old v).program.size + incoming (r.subdivided δ).layout (.inl v) < 2^w :=
    bound (.inl v)
  refine ⟨?_,?_,retained⟩
  · intro v
    calc incoming p.layout v = (old v).program.incoming := (old v).size.symm
         _ ≤ (old v).program.size := Nat.le_add_left _ _
         _ < 2^w := (Nat.le_add_right _ _).trans_lt (retained v)
  · intro v
    calc incoming (r.subdivided δ).layout v = (sub v).program.incoming := (sub v).size.symm
         _ ≤ (sub v).program.size := Nat.le_add_left _ _
         _ < 2^w := bound v

variable {D m start T t w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

set_option maxHeartbeats 1600000 in
/-- The real child tile capacity and the actual leaf word bound imply all three guards on
the raw route consumed by the selected prep writer, before it is renamed to its saved layout. -/
theorem prep_room (rows : A.epoch.F.SiteRows)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout) {B : ℕ}
    (childCap : ∀ i, SiteCap (c i).val.route (Subdivision.publicProgramData (old i)) true B)
    (leafFit : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*B < 2^w) (i : Fin (fan S)) :
    (∀ v, incoming (c i).val.pack.layout v < 2^w) ∧
      (∀ v, incoming ((routes deep ht c i).subdivided S.radius).layout v < 2^w) ∧
      ∀ v, (old i v).program.size+incoming ((routes deep ht c i).subdivided S.radius).layout (.inl v) < 2^w := by
  let run := (A.returned c).run
  exact raw_room (P := Port (fan S) P t) (fin := portFintype (P := P) (k := fan S) (b := t))
    (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0))
    (run.flat i).val.placed (run.initialSites i) (c i).val.pack (routes deep ht c i)
    (S.start_level (offset S start t)) (run.originalPack i) (run.originalRoutes i)
    (c i).val.rows (old i) (rows.ports 0) (A.widthPre_room rows c old childCap leafFit i)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI

end
