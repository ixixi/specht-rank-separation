module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0273
public import OAI.Computability.BorderVNP.PlaneProof.S0204
public import OAI.Computability.BorderVNP.PlaneProof.S0218
public import OAI.Computability.BorderVNP.PlaneProof.S0087
public import OAI.Computability.BorderVNP.PlaneProof.S0177
public import OAI.Computability.BorderVNP.PlaneProof.S0242
public import OAI.Computability.BorderVNP.PlaneProof.S0270
public import OAI.Computability.BorderVNP.PlaneProof.S0208
public import OAI.Computability.BorderVNP.PlaneProof.S0266
public import OAI.Computability.BorderVNP.PlaneProof.S0205
public import OAI.Computability.BorderVNP.PlaneProof.S0186
public import OAI.Computability.BorderVNP.PlaneProof.S0256
public import Mathlib.Data.List.Chain
public import OAI.Computability.BorderVNP.PlaneProof.S0272
public import OAI.Computability.BorderVNP.PlaneProof.S0004
public import OAI.Computability.BorderVNP.PlaneProof.S0098

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FinitePrewireGrid

/-! # Public deck-grid placement of an arbitrary proposed finite-field batch

All interior assignments are summed by the fine network before its routes
are chosen. Its public leaves follow the live field ordering and the full
processor-word address stride. Each padded channel's table is the actual
local aggregation of the routed, subdivided input factors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FinitePrewire

open Crossing ParseBatch Prewire Packing Packing.GridPlacement Cover TeamContraction
open scoped BigOperators Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {G : Type} [Group G] [Fintype G] {J : Type} [Fintype J]
    {place : N.Site → G} {step : J → G} {invStep : ∀ j, ∃ j', step j' = (step j)⁻¹} {load h : ℕ}
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (route : Routed N place step invStep load h) (unit : ∀ e, N.width e ≤ 1)

/-- Concrete polynomial or field table formed by local equality subdivision,
private cell contraction and padded packing on the certified ordered routes. -/
noncomputable def routedTables {A : Type*} [CommSemiring A] (table : N.Tables A) :
    (N.cayleyGrid place position step (cableWidth G load h)).Tables A :=
  (routedPacking position route unit).tables ((N.subdivide (wireRoutes position route)).cellTables
    (GridPlacement.cell position route) position (N.subdivideTables (wireRoutes position route) table))

omit [Fintype P] in
/-- The concrete routed grid computes the fine tensor on every retained port assignment. -/
theorem routed_value {A : Type*} [CommSemiring A] (table : N.Tables A) (x : Ports bits) :
    (N.cayleyGrid place position step (cableWidth G load h)).value (routedTables position route unit table) x =
      N.value table x := by
  exact ((routedPacking position route unit).value_uniformGrid _ x).trans
    (((N.subdivide (wireRoutes position route)).value_cellNetwork (GridPlacement.cell position route) position
      (N.subdivideTables (wireRoutes position route) table) x).trans (N.value_subdivide _ _ x))

/-- Each public padded grid entry reads its private boundary slices, then
runs the finite-field scan of the *local* routed component. The assignment
type below contains only the cables wholly inside the named cell. -/
theorem routedTables_scan {F : Type*} [Field F] [Fintype F] (table : N.Tables F) :
    let B := N.subdivide (wireRoutes position route)
    let cell := GridPlacement.cell position route
    let T := N.subdivideTables (wireRoutes position route) table
    routedTables position route unit table = (routedPacking position route unit).tables (fun c a x =>
      let L := FiniteLocalCell.network B cell c
      let sites := FiniteLocalCell.siteList B cell c
      let w := Nat.clog 2 (sites.length+1)
      ∑ z : L.Assignment, ∑ report : Fin (Fintype.card F) → Fin w → Bool,
        FieldDirectory.scan L sites (FiniteLocalCell.tables B cell c T) w z
          (FiniteLocalCell.ports B cell c a x) report) := by
  intro B cell T
  apply congrArg (routedPacking position route unit).tables
  funext c a x
  exact (FiniteLocalCell.sum_scan_cellTables B cell c position T a x).symm

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0247 (degree_eq)

private theorem internal_degree_of_trivalent {S : Type} [Fintype S]
    (M : Network D S (fun _ => 1)) (hm : M.Trivalent) (v : M.Site) :
    (Finset.univ.filter fun e => M.src e = v).card +
      (Finset.univ.filter fun e => M.dst e = v).card ≤ 3 := by
  apply le_trans _ (hm.2 v)
  rw [degree_eq M v]
  exact Nat.le_add_right _ _

section Actual
variable {R r t d link inner n : ℕ} {Edge : Type} [Fintype Edge]
    (T : Wiring R r t d link inner n Edge)
    (B : Network D (Fin r × Fin n) (fun _ => 1))
    (q depth : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (pos : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The visible fields use their processor-major addresses in the full r*n
leaf capacity; the private tensor realization has at most the proposed
volume plus the linear sewing overhead. -/
noncomputable def fieldGrid (volume : ℕ) :
    Network D (Fin r × Fin (publicWidth T)) (fun _ => 1) :=
  publicGridSlots pos (DeckGrid.step q (depth+2)) finProdFinEquiv order (fun _ => 1)
    (r*n) (Nat.mul_le_mul_left r ((Nat.le_add_right (publicWidth T) inner).trans T.fits))
    (volume + 15*(r*n)) (q*(1+3*depth^3))

/-- The routed physical tables are chosen before all visible field values
and recover the interior-summed tensor on every possible public assignment. -/
theorem field_grid_queries {A : Type*} [CommSemiring A]
    (volume : ℕ) (hV : B.bitVolume ≤ volume) (tri : B.Trivalent)
    (hedge : Fintype.card Edge ≤ r*inner) (table : B.Tables A) :
    ∃ gridTable : (fieldGrid T q depth order pos volume).Tables A,
      ∀ y : (Fin r × Fin (publicWidth T)) → Bool,
        (fieldGrid T q depth order pos volume).value gridTable (fun p _ => y p) =
          ∑ int : Edge → Bool, B.value table
            (fun p _ => readInput (Function.uncurry (source T)) y int p) := by
  let f := Function.uncurry (source T)
  let M := wired f B
  have hm : M.Trivalent := wired_trivalent f B tri
  have hi := wired_attach_injective f B
  have hs : Fintype.card M.Site ≤ volume + 15*(r*n) := by
    have hv := wired_volume f B (card_public_private_le T hedge)
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hv
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (hv.trans (Nat.add_le_add_right hV _)))
  have fit := Nat.mul_le_mul_left r ((Nat.le_add_right (publicWidth T) inner).trans T.fits)
  obtain ⟨rt⟩ := routed_public_slots (DeckGrid.step q (depth+2)) finProdFinEquiv order M hi (r*n) fit
    (DeckGrid.inverse_letter q (depth+2)) hs (internal_degree_of_trivalent M hm) (DeckGrid.short_words q depth)
  unfold fieldGrid
  rw [← grid_eq_public_slots pos (DeckGrid.step q (depth+2)) finProdFinEquiv order M hi (r*n) fit]
  let unit : ∀ e, M.width e ≤ 1 := fun e => (hm.1 e).le
  refine ⟨routedTables pos rt unit (wiredTables f B table),?_⟩
  intro y
  exact (routed_value pos rt unit _ (fun p _ => y p)).trans (wired_value f B table y)

/-- The section's proposed arbitrary trivalent finite-field tensor is first
internally wired, then placed on the correct common grid. Every team reads
the same private tables, with its literal, exterior and pin values at the
actual public positions. -/
theorem field_grid_value {F : Type*} [Field F] [Fintype F]
    (volume : ℕ) (hV : B.bitVolume ≤ volume) (tri : B.Trivalent)
    (hedge : Fintype.card Edge ≤ r*inner) (table : B.Tables F)
    (computes : ∀ x, B.value table x = FiniteDiagonal.tensorPower F n r x) :
    ∃ gridTable : (fieldGrid T q depth order pos volume).Tables F,
      ∀ (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (team : Fin (R+1)),
      (fieldGrid T q depth order pos volume).value gridTable (fun p _ => publicBits T team pin ext p) =
        FieldTeam.fieldValue T F pin ext team := by
  obtain ⟨gridTable, hv⟩ := field_grid_queries T B q depth order pos volume hV tri hedge table
  refine ⟨gridTable,?_⟩
  intro pin ext team
  rw [hv]
  unfold FieldTeam.fieldValue
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro int _
  rw [computes, FiniteDiagonal.tensorPower]
  apply Finset.prod_congr (Finset.ext fun _ => by simp)
  intro j _
  exact congrArg (FPath.U F) (funext (source_read T team pin ext int j))

end Actual
end FinitePrewire

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeChosenEntry

/-! # The actual checked tally continuation gives the chosen Fourier matrix entry

The selected reader, the literal board program, the two independent pin arrays and
the serialized exponent arrays all refer to one concrete machine state. Invalid
binary pin encodings give zero under the same physical reader.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator
open scoped Classical BigOperators

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
variable {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
variable [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E] {teams r multBits tally W pin : ℕ}

local notation "h" => pairedTableParameters (k+1) s
local notation "query" => Board.Physical h pin tally (G.Entry ⊕ ι)
local notation "guess" reader => Guess (Fin h) (ChosenReader.gridRank reader) (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)

/-- On the lead team, a genuine completed occurrence and tally run contributes the
entry of the chosen reader at its substituted row, original live column and exact
parameter and gadget exponents. The board program is the one in the native literal. -/
theorem ChosenReader.tallyValue_entry (reader : ChosenReader chart teams r multBits tally W pin)
    (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (mem : Memory W)
    (occurrences : Code) (det : occurrences.deterministic = true) (unsgn : occurrences.unsigned = true)
    {es post out} (run : Runs pub mac (finishExpansion occurrences) bank mem es post out)
    (lead : out (pub 0).val = 0) (base entry dense row col totals : ℕ) (extension : Fin 81 → Word W)
    (layout : DiagonalResidueRAM.Layout base entry dense
      (sourceAddress row col totals ∘ (Fintype.equivFin query).symm) (Fintype.card (guess reader)) reader.gates W)
    (room : (pub 0).val+30 < 2^W)
    (control : packFrame pub out dense entry (6+3*reader.gates+Fintype.card query))
    (literal : DiagonalTallyBits.WordsAt out dense
      ((reader.nativePacket base entry row col totals extension).entry.map wordBits))
    (rowBits colBits : Fin ((h+2)*pin) → Bool) (μ : Fin h →₀ ℕ) (δ : G.Entry ⊕ ι → ℕ)
    (rowImage : ∀ j, out (row+j.val) = wordBit W (rowBits j)) (colImage : ∀ j, out (col+j.val) = wordBit W (colBits j))
    (powers : ∀ (i : Fin h) (j : Fin tally), out (totals+i.val*tally+j.val) = wordBit W ((μ i).testBit j.val))
    (gadgets : ∀ (i : G.Entry ⊕ ι) (j : Fin tally), out (totals+(h+(Fintype.equivFin (G.Entry ⊕ ι) i).val)*tally+j.val) =
      wordBit W ((δ i).testBit j.val))
    (range : ResidueIndex.Fits (chart.pinRadius teams r) (parameterShift μ))
    (widthP : ∀ i, μ i < 2^tally) (multiplicity : ∀ i, δ i < 2^multBits) (widthG : ∀ i, δ i < 2^tally) :
    let codec := boxPinCodec h reader.rankFits reader.boxFits
    (tallyValue pub mac bank mem occurrences det : ZMod R.p) =
      (codec.decode rowBits).elim 0 fun i => (codec.decode colBits).elim 0 fun j =>
        entryWeight R.p (Module.finBasis (ZMod R.p) chart.E) (chart.pinRadius teams r) (R.p^reader.power)
          (pow_pos R.prime.pos reader.power) (signedEquations chart.E k s ord chart.advice) μ i j
          (∏ l, chart.gadgets l ^ δ l) := by
  intro codec
  rw [tallyValue_of_return pub mac bank mem occurrences det unsgn run,leadMultiplicity,ite_eq_left lead]
  push_cast
  exact reader.counts W pub mac (leadBank pub post out) out base entry dense row col totals layout room control
    literal rowBits colBits μ δ rowImage colImage powers gadgets range widthP multiplicity widthG

/-- The same completed tally on every other team supplies the Boolean unit factor. -/
theorem tallyValue_otherTeam {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (mem : Memory w)
    (occurrences : Code) (det : occurrences.deterministic = true) (unsgn : occurrences.unsigned = true)
    {es post out} (run : Runs pub mac (finishExpansion occurrences) bank mem es post out) (other : out (pub 0).val ≠ 0) :
    tallyValue pub mac bank mem occurrences det = 1 := by
  rw [tallyValue_of_return pub mac bank mem occurrences det unsgn run,leadMultiplicity,ite_eq_right other]

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalTileLookup

/-! # Original fine input lane of a terminal team tile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.TileRuns

open scoped Classical

variable {R r w link g : ℕ}

/-- Fine inputs after sewing, with both ends of a cable distinguished. -/
abbrev Slot (R r w link g : ℕ) :=
  FreePort R r w ⊕ (Bool × Σ c : Cables R r w link g, Fin (cableWidth c))

/-- Decode the public port of a free bit or a physical cable bit. -/
noncomputable def port (R r w link g : ℕ) : Slot R r w link g ≃ PublicPort R r w link :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.refl Bool).prodCongr (cableBits R r w link g))).trans
    (publicPortEquiv R r w link)

/-- The slot at a lane of a tile, including the unoccupied suffix of the final tile. -/
noncomputable def lookup (u : Fin (R+1)) (tile : ℕ) (j : Fin g) : Option (Slot R r w link g) :=
  if h : tile*g+j.val < r*(2*w+R*link) then
    some ((port R r w link g).symm (u,finProdFinEquiv.symm ⟨tile*g+j.val,h⟩)) else none

/-- An occupied lane is identified uniquely by its original team and ordinal. -/
theorem lookup_some (u : Fin (R+1)) (tile : ℕ) (j : Fin g) (a : Slot R r w link g) :
    lookup u tile j = some a ↔ (port R r w link g a).1 = u ∧
      (teamOrdinal (port R r w link g a)).val = tile*g+j.val := by
  unfold lookup
  split
  next h =>
    rw [Option.some.injEq,Equiv.symm_apply_eq]
    constructor
    · intro H
      rw [← H]
      exact ⟨rfl,congrArg Fin.val (finProdFinEquiv.apply_symm_apply _)⟩
    · rintro ⟨hu,hj⟩
      exact Prod.ext hu.symm (finProdFinEquiv.symm_apply_eq.mpr (Fin.ext hj.symm))
  next h =>
    constructor
    · intro H; cases H
    · rintro ⟨_,hj⟩
      exact (h (hj ▸ (teamOrdinal (port R r w link g a)).isLt)).elim

/-- Unoccupied lanes are exactly those after the processor array. -/
theorem lookup_none (u : Fin (R+1)) (tile : ℕ) (j : Fin g) :
    lookup (r := r) (w := w) (link := link) u tile j = none ↔ r*(2*w+R*link) ≤ tile*g+j.val := by
  unfold lookup
  split <;> simp_all

/-- A retained free lane has the same physical tile and within-tile offset. -/
theorem lookup_free_lane {V : ℕ} (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (u : Fin (R+1)) (tile : Fin V) (j : Fin g) (f : FreePort R r w)
    (h : lookup (link := link) u tile.val j = some (.inl f)) :
    freeLane hg room f = ⟨(u,tile),j⟩ := by
  obtain ⟨hu,hj⟩ := (lookup_some ..).mp h
  change (publicPortEquiv R r w link (.inl f)).1 = u at hu
  change (teamOrdinal (publicPortEquiv R r w link (.inl f))).val = tile.val*g+j.val at hj
  let p := publicPortEquiv R r w link (.inl f)
  have div : (teamOrdinal p).val/g = tile.val := (Nat.div_eq_iff hg).mpr (by dsimp [p]; rw [hj]; have := j.isLt; omega)
  have rem : (teamOrdinal p).val%g = j.val := by
    have H := Nat.div_add_mod' (teamOrdinal p).val g
    rw [div] at H
    dsimp only [p] at H ⊢
    omega
  exact Sigma.ext (Prod.ext hu (Fin.ext div)) (heq_of_eq (Fin.ext rem))

/-- Absolute processor-array position of the first lane of this directed cable end. -/
def cableStart (s : Bool) (c : Cables R r w link g) :=
  c.1.2.val*(2*w+R*link)+w+(fieldRank c.1.1 s).val*link + (pieceBounds (fieldStart w (2*w+R*link) link) g c).1

/-- Cable bit ordinals form an affine interval in the original physical input. -/
theorem cable_ordinal (hg : 0 < g) (s : Bool) (c : Cables R r w link g) (j : Fin (cableWidth c)) :
    (teamOrdinal (port R r w link g (.inr (s,⟨c,j⟩)))).val = cableStart s c+j.val := by
  change (teamOrdinal (publicPortEquiv R r w link (.inr (s,c.1.1,c.1.2,pieceOffset _ _ c j)))).val = _
  rw [publicPortEquiv_exterior,teamOrdinal_val]
  dsimp only
  rw [pieceOffset_eq_start_add _ _ hg c j]
  change c.1.2.val*(2*w+R*link)+(w+((fieldRank c.1.1 s).val*link+_)) =
    c.1.2.val*(2*w+R*link)+w+(fieldRank c.1.1 s).val*link+_+j.val
  omega

/-- The team at a sewn cable end is the same original team at each lane. -/
theorem cable_team (s : Bool) (c : Cables R r w link g) (j : Fin (cableWidth c)) :
    (port R r w link g (.inr (s,⟨c,j⟩))).1 = fieldTeam c.1.1 s := by
  change (publicPortEquiv R r w link (.inr (s,c.1.1,c.1.2,pieceOffset _ _ c j))).1 = _
  rw [publicPortEquiv_exterior]

/-- A positive lookup belongs to the physical endpoint's tile. -/
theorem lookup_fieldBlock (u : Fin (R+1)) (tile : ℕ) (k : Fin g) (s : Bool) (c : Cables R r w link g)
    (j : Fin (cableWidth c)) (h : lookup u tile k = some (.inr (s,⟨c,j⟩))) :
    fieldBlock w (2*w+R*link) link g c s = (u,tile) := by
  have hg : 0 < g := Nat.zero_lt_of_lt k.isLt
  obtain ⟨hu,hj⟩ := (lookup_some ..).mp h
  rw [cable_team] at hu
  change (teamOrdinal (publicPortEquiv R r w link (.inr (s,c.1.1,c.1.2,pieceOffset _ _ c j)))).val = _ at hj
  rw [publicPortEquiv_exterior,teamOrdinal_val] at hj
  rw [fieldBlock_bit w (2*w+R*link) link g c s j]
  apply Prod.ext hu
  apply (Nat.div_eq_iff hg).mpr
  dsimp only at hj ⊢
  have := k.isLt
  omega

end Diagonal.ExternalSew.TileRuns

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteSewnFieldLanes

/-! # The actual input lanes of a retained site after exterior sewing

A host keeps its old internal cables. A formerly supplied scalar bit is
read either at its grouped free slot or at the physical interval cable
for the corresponding exterior pair. An unoccupied old slot reads zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0187 (localSlot)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0186 (fill)

variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Free] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner

/-- A previously visible bit has become a grouped free lane or one endpoint of
a true external cable, possibly a loop at the same retained host. -/
def bundleLane (v : N.Site) :
    (t : Free ⊕ (Bool × (Σ c, Fin (cw c)))) → (FineView.layout N lane).attach (B.ports t) = v → InputLane out v
  | .inl f,h => .inr ⟨⟨(freeLane f).1,(aligned f).trans h⟩,(freeLane f).2⟩
  | .inr (false,⟨c,j⟩),h => .inl ⟨⟨.inr c,Or.inl ((B.atEnd c false j).symm.trans h)⟩,j⟩
  | .inr (true,⟨c,j⟩),h => .inl ⟨⟨.inr c,Or.inr ((B.atEnd c true j).symm.trans h)⟩,j⟩

local notation "slot" => bundleLane N lane B gw freeLane owner aligned

/-- Pull back each original incidence bit through the actual fine view,
exterior cable pairing, and grouping of the free literal and pin slots. -/
noncomputable def sewnLane (v : N.Site) : InputLane N v → Option (InputLane out v)
  | .inl ⟨e,j⟩ => some (.inl ⟨⟨.inl e.val,e.property⟩,j⟩)
  | .inr ⟨a,j⟩ =>
    if h : ∃ p, lane p = ⟨a.val,j⟩ then
      let p := h.choose
      have hp : (FineView.layout N lane).attach p = v :=
        (congrArg (fun k : Σ a, Fin (width a) => N.attach k.1) h.choose_spec).trans a.property
      some (slot v (B.ports.symm p) ((congrArg (FineView.layout N lane).attach (B.ports.apply_symm_apply p)).trans hp))
    else none

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp)

/-- Old and new physical site ordinals use their own current edge and port
directories. A missing fine lane has no new source ordinal. -/
noncomputable def sewnRead (v : N.Site) (i : Fin (incoming N v)) : Option (Fin (incoming out v)) :=
  Option.map (sourceOrder out edge port v)
    (sewnLane N lane B gw freeLane owner aligned v ((sourceOrder N oldEdge oldPort v).symm i))

local notation "read₀" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port

omit [Fintype Free] in
/-- All original incident fields are read at their true new source ordinals
when the exterior pairing and the free port groups supply the table input. -/
theorem sewnRead_table {K : Type*} (T : N.Tables K) (v : N.Site)
    (z : ∀ e : Incident out v, Fin ((out).width e.val) → Bool) (x : ∀ p : Attached out v, Fin (gw p.val) → Bool) :
    let oldZ := fun e : Incident N v => z ⟨.inl e.val,e.property⟩
    let free := fun f : Attached B.layout v => fun _ : Fin 1 => x ⟨(freeLane f.val).1,(aligned f.val).trans f.property⟩ (freeLane f.val).2
    let fine := fun p : Attached (FineView.layout N lane) v => localSlot B v z free (B.ports.symm p.val)
      ((congrArg (FineView.layout N lane).attach (B.ports.apply_symm_apply _)).trans p.property)
    let oldX := fun a : Attached N v => fun j : Fin (width a.val) => fill lane ⟨a.val,j⟩ fun p hp =>
      fine ⟨p,(congrArg (fun k : Σ a, Fin (width a) => N.attach k.1) hp).trans a.property⟩ 0
    (∀ k, (read₀ v k).elim false (inputWords out edge port v z x) = inputWords N oldEdge oldPort v oldZ oldX k) ∧
      (B.layout.externalTables gw freeLane owner aligned (B.tables (FineView.tables N lane T)) v z x = T v oldZ oldX) := by
  intro oldZ free fine oldX
  refine ⟨?_,rfl⟩
  intro k
  obtain ⟨l,rfl⟩ := (sourceOrder N oldEdge oldPort v).surjective k
  rcases l with ⟨e,j⟩ | ⟨a,j⟩
  · simp only [sewnRead,Equiv.symm_apply_apply,sewnLane,Option.map_some,Option.elim_some]
    exact (inputWords_wire out edge port v z x _ _).trans (inputWords_wire N oldEdge oldPort v oldZ oldX e j).symm
  · rw [inputWords_port N oldEdge oldPort v oldZ oldX a j]
    simp only [sewnRead,Equiv.symm_apply_apply,sewnLane,oldX,fill]
    split
    · rename_i h
      let p := h.choose
      let hp : (FineView.layout N lane).attach p = v :=
        (congrArg (fun k : Σ a, Fin (width a) => N.attach k.1) h.choose_spec).trans a.property
      have pull (t : Free ⊕ (Bool × (Σ c, Fin (cw c)))) (ht : (FineView.layout N lane).attach (B.ports t) = v) :
          inputWords out edge port v z x (sourceOrder out edge port v (slot v t ht)) = localSlot B v z free t ht 0 := by
        rcases t with f | ⟨side,c,j'⟩
        · exact inputWords_port out edge port v z x _ _
        · cases side <;> exact inputWords_wire out edge port v z x _ _
      exact pull (B.ports.symm p) ((congrArg (FineView.layout N lane).attach (B.ports.apply_symm_apply _)).trans hp)
    · rfl

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnFragmentRuns

/-! # Sparse endpoint characterization of the canonical exterior sewing runs

An ordered stream of contiguous fragments represents the partial predecessor-to-source
map. Its positive maximal blocks have exactly the endpoints of the canonical lane
definition. No lane-wise gate circuit is involved in the comparison.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0260 (start slope runStart interval start_le start_mono)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0273 (start_eq_of_constant)

/-- Chronological coverage of a suffix by contiguous intervals, with all starts and ends in bounds. -/
def Partition (limit : ℕ) : ℕ → List Interval → Prop
  | k, [] => k = limit
  | k, p::tail => p.oldStart = k ∧ p.oldStart+p.width ≤ limit ∧ Partition limit (p.oldStart+p.width) tail

/-- A fragment reads consecutive source lanes or clamps its entire predecessor interval to zero. -/
def Good {old next : ℕ} (read : Fin old → Option (Fin next)) (p : Interval) : Prop :=
  ∀ i < p.width, ∀ k : Fin old, k.val = p.oldStart+i →
    (read k).map Fin.val = p.source.map (·+i)

/-- The constant translation of an interval, or the unique zero-clamp label. -/
def label (p : Interval) := p.source.map (fun u => (u : ℤ)-p.oldStart)

/-- Consecutive nonempty fragments have the same label exactly when the latter starts at the
next source lane of the former, including two adjacent zero clamps. -/
theorem label_eq_iff (p q : Interval) (atNext : q.oldStart = p.oldStart+p.width) :
    label p = label q ↔ p.source.map (·+p.width) = q.source := by
  cases hp : p.source <;> cases hq : q.source <;> simp [label,hp,hq,atNext]
  omega

variable {old next : ℕ} (read : Fin old → Option (Fin next))

private theorem lane_label {p : Interval} (good : Good read p) (k : Fin old)
    (lo : p.oldStart ≤ k.val) (hi : k.val < p.oldStart+p.width) : slope read k.val = label p := by
  have h := good (k.val-p.oldStart) (by omega) k (Nat.add_sub_of_le lo).symm
  change (if h : k.val < old then (read ⟨k.val,h⟩).map (fun j => (j.val : ℤ)-k.val) else none) =
    p.source.map (fun j => (j : ℤ)-p.oldStart)
  rw [dite_eq_left k.isLt]
  cases a : read k <;> cases b : p.source <;> simp_all
  omega

/-- Canonical ends in the suffix beginning at the supplied predecessor lane. -/
private def endsFrom (atLane : ℕ) : Finset (Fin old) :=
  Finset.univ.filter fun k => atLane ≤ k.val ∧ ∀ j : Fin old, runStart read j = runStart read k → j ≤ k

private theorem ext_interval {p q : Interval} (a : p.oldStart=q.oldStart) (b : p.width=q.width)
    (c : p.source=q.source) : p=q := by
  cases p; cases q; simp_all

private theorem canon_suffix (runs : List Interval) (atLane : ℕ) (tiles : Partition old atLane runs)
    (positive : ∀ p ∈ runs, 0 < p.width) (good : ∀ p ∈ runs, Good read p)
    (separate : runs.IsChain (fun p q => label p ≠ label q))
    (first : atLane < old → start (slope read) atLane = atLane) :
    ((endsFrom read atLane).sort.map (interval read)) = runs := by
  induction runs generalizing atLane with
  | nil =>
    have h : endsFrom read atLane = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      have low := (Finset.mem_filter.mp hk).2.1
      change atLane=old at tiles
      omega
    simp [h]
  | cons p tail ih =>
    obtain ⟨hp,cap,tiled⟩ := tiles
    subst atLane
    have pw := positive p List.mem_cons_self
    let f : Fin old := ⟨p.oldStart,by omega⟩
    let z : Fin old := ⟨p.oldStart+p.width-1,by omega⟩
    have zlo : p.oldStart ≤ z.val := by dsimp [z]; omega
    have zhi : z.val < p.oldStart+p.width := by dsimp [z]; omega
    have zend : z.val+1 = p.oldStart+p.width := by dsimp [z]; omega
    have gp := good p List.mem_cons_self
    have key (k : Fin old) (lo : p.oldStart ≤ k.val) (hi : k.val < p.oldStart+p.width) :
        runStart read k = f := by
      apply Fin.ext
      change start (slope read) k.val = p.oldStart
      apply (start_eq_of_constant (slope read) p.oldStart k.val lo ?_).trans (first f.isLt)
      intro j low high
      let u : Fin old := ⟨j,high.trans_lt k.isLt⟩
      exact (lane_label read gp u low (high.trans_lt hi)).trans
        (lane_label read gp f le_rfl (by dsimp [f]; omega)).symm
    have zk := key z zlo zhi
    have fresh (h : p.oldStart+p.width < old) : start (slope read) (p.oldStart+p.width) = p.oldStart+p.width := by
      cases tail with
      | nil => change p.oldStart+p.width = old at tiled; omega
      | cons q rs =>
        obtain ⟨atNext,qcap,_⟩ := tiled
        have qw := positive q (List.mem_cons_of_mem p List.mem_cons_self)
        have distinct := (List.isChain_cons_cons.mp separate).1
        let j : Fin old := ⟨p.oldStart+p.width,h⟩
        have right := lane_label read (good q (List.mem_cons_of_mem p List.mem_cons_self)) j
          (by change q.oldStart ≤ p.oldStart+p.width; omega)
          (by change p.oldStart+p.width < q.oldStart+q.width; omega)
        have different : slope read (z.val+1) ≠ slope read z.val := by
          rw [zend,show slope read (p.oldStart+p.width)=label q from right,lane_label read gp z zlo zhi]
          exact Ne.symm distinct
        rw [←zend,start,ite_eq_right different]
    have last (j : Fin old) (hj : runStart read j = runStart read z) : j ≤ z := by
      by_contra hn
      have large : p.oldStart+p.width ≤ j.val := by change ¬ j.val ≤ z.val at hn; omega
      have past := start_mono (slope read) large
      rw [fresh (large.trans_lt j.isLt)] at past
      have hkey : start (slope read) j.val = p.oldStart := congrArg Fin.val (hj.trans zk)
      omega
    have union : endsFrom read p.oldStart = insert z (endsFrom read (p.oldStart+p.width)) := by
      ext k
      simp only [endsFrom,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
      constructor
      · rintro ⟨low,atEnd⟩
        by_cases high : p.oldStart+p.width ≤ k.val
        · exact .inr ⟨high,atEnd⟩
        · have stop := atEnd z (zk.trans (key k low (by omega)).symm)
          exact .inl (Fin.ext (by change z.val ≤ k.val at stop; omega))
      · rintro (rfl|⟨high,atEnd⟩)
        · exact ⟨zlo,last⟩
        · exact ⟨by omega,atEnd⟩
    have sorted : (endsFrom read p.oldStart).sort = z :: (endsFrom read (p.oldStart+p.width)).sort := by
      rw [union]
      apply Finset.sort_insert
      · intro k hk
        exact zhi.le.trans (Finset.mem_filter.mp hk).2.1
      · intro hz
        exact Nat.not_le_of_lt zhi (Finset.mem_filter.mp hz).2.1
    have desc : interval read z = p := by
      have src := gp 0 pw f (by simp [f])
      rw [interval,zk]
      apply ext_interval
      · rfl
      · change z.val+1-p.oldStart = p.width; omega
      · cases H : p.source <;> simpa [H] using src
    rw [sorted,List.map_cons,desc]
    exact congrArg (p :: ·) (ih _ tiled (fun u hu => positive u (List.mem_cons_of_mem p hu))
      (fun u hu => good u (List.mem_cons_of_mem p hu)) separate.tail fresh)

/-- A positive chronological partition with different adjacent translations is exactly the
canonical ordered interval list of the actual lane map. Empty predecessors yield the empty list. -/
theorem canonical_of_partition (runs : List Interval) (tiles : Partition old 0 runs)
    (positive : ∀ p ∈ runs, 0 < p.width) (good : ∀ p ∈ runs, Good read p)
    (separate : runs.IsChain (fun p q => label p ≠ label q)) :
    runs = intervals read := by
  have e : endsFrom read 0 = Finset.univ.filter
      (fun k : Fin old => ∀ j : Fin old, runStart read j = runStart read k → j ≤ k) := by
    ext k; simp [endsFrom]
  rw [←canon_suffix read runs 0 tiles positive good separate (fun _ => rfl),e,intervals]

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnFragmentPairSpec

/-! # Two-fragment boundary of the sparse coalescing circuit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork

/-- Decode a candidate slot when it is enabled. -/
def read {w : ℕ} (x : Column w → Bool) : Option Parsed := if x (.inl false) then some (parseRow x) else none

/-- The two exclusive ends of a true descriptor fit the public address width. -/
def Parsed.Fits (w : ℕ) (a : Parsed) : Prop :=
  a.run.oldStart+a.run.width < 2^w ∧ ∀ j, a.run.source = some j → j+a.run.width < 2^w

/-- The endpoints of a joined descriptor are those of its last fragment. -/
theorem Parsed.join_fits {a b : Parsed} (same : a.compatible b) {w : ℕ} (hb : b.Fits w) : (a.join b).Fits w := by
  obtain ⟨_,old,source⟩ := same
  constructor
  · change a.run.oldStart + (a.run.width+b.run.width) < _
    rw [←Nat.add_assoc,old]
    exact hb.1
  · intro j h
    change a.run.source = some j at h
    rw [h,Option.map_some] at source
    exact (Nat.add_assoc j a.run.width b.run.width).symm ▸ hb.2 _ source.symm

/-- The pair update moves a coalesced right-hand run to its true leftmost slot. -/
def absorb (a b : Option Parsed) : Option Parsed × Option Parsed :=
  match a,b with
  | some p,some q => if p.compatible q then (some (p.join q),none) else (a,b)
  | _,_ => (a,b)

/-- Correct observable rows of one pair frame, on every physical in-bounds input. -/
def PairSpec {w : ℕ} (p : Frame (Bool × Column w) (Bool × Column w)) : Prop :=
  ∀ x, (∀ b : Bool, ∀ a ∈ read (fun j => x (b,j)), a.Fits w) →
    let l := read (fun j => x (false,j))
    let r := read (fun j => x (true,j))
    (read (fun j => p.eval x (false,j)),read (fun j => p.eval x (true,j))) = absorb l r

/-- Every maximal run produced by the sparse fold fits when its original fragments fit. -/
theorem coalesce_fits {xs : List Parsed} {w : ℕ} (h : ∀ r ∈ xs, r.Fits w) : ∀ r ∈ coalesce xs, r.Fits w := by
  induction xs with
  | nil => simp [coalesce]
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    change ∀ r ∈ prepend a (coalesce xs), r.Fits w
    generalize eqn : coalesce xs = bs at ht ⊢
    cases bs with
    | nil => simpa only [prepend,List.mem_singleton,forall_eq] using ha
    | cons b bs =>
      by_cases e : a.compatible b
      · simp only [prepend,ite_eq_left e,List.mem_cons,forall_eq_or_imp]
        exact ⟨Parsed.join_fits e (ht b (List.mem_cons_self ..)),fun r hr => ht r (List.mem_cons_of_mem _ hr)⟩
      · simpa only [prepend,ite_eq_right e,List.mem_cons,forall_eq_or_imp] using And.intro ha ht

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnFragmentSort

/-! # Sorting sparse exterior fragments by site and predecessor offset

Each comparator moves a whole four-word record. The two leading bits distinguish padding
and disabled slots. Enabled zero-width records are disabled before sorting.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork ParseBatchSort ParseBatchCounts PackedHistogram
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0056 (eqWord eqWord_eval eqWord_size)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0098 (zero_value)

variable {n w : ℕ}

private abbrev bits (w : ℕ) := Fintype.card (Column w)
private abbrev rankBits (w : ℕ) := (w+w)+2
private abbrev totalBits (w : ℕ) := bits w + rankBits w
private abbrev level (n : ℕ) := Nat.clog 2 n

private def widthWord (i : Fin n) (j : Fin w) : Expr (Pin n w) := .input (i,.inr (2,j))

private def enable (i : Fin n) : Expr (Pin n w) :=
  .and (.input (i,.inl false)) (.not (eqWord (widthWord i) (fun _ => .const false)))

private def normBit : Pin n w → Expr (Pin n w)
  | (i,.inl false) => enable i
  | q => .input q

private noncomputable def normalize (n w : ℕ) : Frame (Pin n w) (Pin n w) :=
  (Frame.initial id).step normBit

private theorem norm_values (x : Pin n w → Bool) (i : Fin n) :
    let z := (normalize n w).eval x
    (active z i = true ↔ active x i = true ∧ 0 < (parse x i).run.width) ∧
      (∀ c : Column w, c ≠ .inl false → z (i,c) = x (i,c)) ∧ parse z i = parse x i := by
  intro z
  have init : (Frame.initial (id : Pin n w → _)).eval x = x := funext fun c => Frame.initial_eval id x c
  have field (c : Column w) (h : c ≠ .inl false) : z (i,c) = x (i,c) := by
    cases c with
    | inl b => cases b <;> simp_all [z,normalize,normBit,StatementCircuit.Expr.eval]
    | inr a => simp [z,normalize,normBit,init,StatementCircuit.Expr.eval]
  refine ⟨?_,field,?_⟩
  · have test := eqWord_eval (widthWord (w := w) i) (fun _ => .const false) x
    change _ ↔ (parse x i).run.width = value (fun _ : Fin w => false) at test
    rw [zero_value] at test
    simp only [active,z,normalize,Frame.step_eval,normBit,enable,init,StatementCircuit.Expr.eval,
      Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Nat.pos_iff_ne_zero]
    exact and_congr_right fun _ => not_congr test
  · simp [parse,parseRow,word,field]

private def keyBits {α : Type*} (pad dead : α) (site start : Fin w → α) : Fin (rankBits w) → α :=
  Fin.cons pad (Fin.cons dead (ParseBatchLookup.prepend site start))

private def raw (i : Fin (2^level n)) (c : Column w) : Expr (Pin n w) :=
  if h : i.val < n then .input (⟨i.val,h⟩,c) else .const false

private noncomputable def encode (i : Fin (2^level n)) : Fin (totalBits w) → Expr (Pin n w) :=
  ParseBatchLookup.prepend
    (keyBits (.const (decide (n ≤ i.val))) (.not (raw i (.inl false)))
      (fun j => raw i (.inr (0,j))) (fun j => raw i (.inr (1,j))))
    (fun j => raw i ((Fintype.equivFin (Column w)).symm j))

private noncomputable def loaded (n w : ℕ) : Frame (Pin n w) (Pins (level n) (totalBits w)) :=
  (normalize n w).step (fun q => encode q.1 q.2)

private def index (i : Fin n) : Fin (2^level n) := i.castLE (Nat.le_pow_clog (by decide) n)

/-- Sort the live sparse rectangle. All four numerical fields and the copy flag remain
attached to their original row. The enabled positive-width rows occupy its initial slots. -/
noncomputable def sortedFrame (n w : ℕ) : Frame (Pin n w) (Pin n w) :=
  (phases (level n) le_rfl (loaded n w)).select (fun q =>
    (index q.1,ParseBatchLookup.lowPin (rankBits w) (Fintype.equivFin (Column w) q.2)))

private theorem bound_prepend {α : Type*} {a l : ℕ} (P : α → Prop) (h : Fin a → α) (t : Fin l → α)
    (hh : ∀ i,P (h i)) (ht : ∀ i,P (t i)) (i : Fin (l+a)) : P (ParseBatchLookup.prepend h t i) := by
  induction a with
  | zero => exact ht i
  | succ a ih =>
    refine Fin.cases (hh 0) (fun j => ?_) i
    simpa only [ParseBatchLookup.prepend,Fin.cons_succ] using ih (fun k => h k.succ) (fun k => hh k.succ) j

private theorem encode_size (i : Fin (2^level n)) (j : Fin (totalBits w)) : (encode i j).size ≤ 2 := by
  have h (c : Column w) : (raw i c).size = 1 := by unfold raw; split <;> rfl
  apply bound_prepend (fun e : Expr (Pin n w) => e.size ≤ 2)
  · intro k
    refine Fin.cases (by decide : (1:ℕ) ≤ 2) (fun m => ?_) k
    refine Fin.cases (by change (raw i (.inl false : Column w)).size+1 ≤ 2; rw [h]) (fun a => ?_) m
    change (ParseBatchLookup.prepend (fun j => raw i (.inr (0,j))) (fun j => raw i (.inr (1,j))) a : Expr (Pin n w)).size ≤ 2
    exact bound_prepend (fun e : Expr (Pin n w) => e.size ≤ 2) _ _ (fun b => (h _).le.trans (by decide))
      (fun b => (h _).le.trans (by decide)) _
  · intro k; exact (h _).le.trans (by decide)

/-- The sort costs a linear number of rows times a polynomial in word width and
the ceiling of the binary logarithm of the number of rows, including an empty input. -/
theorem sortedFrame_size (n w : ℕ) : (sortedFrame n w).size ≤
    n*(2+4*w)*(30*w+6) + 2*(n+1)*(6*w+4)*(2) +
    (Nat.clog 2 n)^2*(2*(n+1)*(24*(6*w+4)+1)) := by
  have norms (q : Pin n w) : (normBit q).size ≤ 30*w+6 := by
    rcases q with ⟨i,b|c⟩
    · cases b
      · have h := eqWord_size (widthWord (w := w) i) (fun _ => .const false) (fun _ => le_rfl) (fun _ => le_rfl)
        simp only [normBit,enable,StatementCircuit.Expr.size]; omega
      · change 1 ≤ _; omega
    · change 1 ≤ _; omega
  have hn := Frame.step_size_le (Frame.initial (id : Pin n w → _)) normBit _ norms
  have hl := Frame.step_size_le (normalize n w) (fun q : Pins (level n) (totalBits w) => encode q.1 q.2) 2
    (fun q => encode_size q.1 q.2)
  have hs := phases_size (level n) le_rfl (loaded n w)
  have hbits : totalBits w = 6*w+4 := by simp [totalBits,bits,rankBits,Column]; omega
  have hpad : 2^level n ≤ 2*(n+1) := by
    cases n with
    | zero => decide
    | succ m => exact (TeamSorting.padding_lt_twice (Nat.succ_pos m)).le.trans (by omega)
  simp only [Pin,Column,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,Frame.initial_size,
    zero_add] at hn
  change (normalize n w).size ≤ _ at hn
  simp only [Pins,Fintype.card_prod,Fintype.card_fin,hbits] at hl
  change (loaded n w).size ≤ _ at hl
  simp only [sortedFrame,Frame.select_size]
  apply hs.trans
  apply Nat.add_le_add (hl.trans (Nat.add_le_add hn (by gcongr)))
  rw [hbits]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpad)

private def rowAt (x : Pin n w → Bool) (i : Fin (2^level n)) (c : Column w) : Bool :=
  if h : i.val < n then x (⟨i.val,h⟩,c) else false

private theorem encoded (x : Pin n w → Bool) (i : Fin (2^level n)) :
    let a := rowAt ((normalize n w).eval x) i
    (fun j => (loaded n w).eval x (i,j)) =
      ParseBatchLookup.prepend (keyBits (decide (n ≤ i.val)) (!a (.inl false))
        (fun j => a (.inr (0,j))) (fun j => a (.inr (1,j)))) (a ∘ (Fintype.equivFin (Column w)).symm) := by
  intro a
  let z := (normalize n w).eval x
  let ev (e : Expr (Pin n w)) := e.eval z
  have hr (c : Column w) : ev (raw i c) = a c := by
    by_cases h : i.val < n <;> simp [ev,raw,a,rowAt,z,h,StatementCircuit.Expr.eval]
  simp only [loaded,Frame.step_eval]
  change (ev ∘ encode i) = _
  unfold encode keyBits
  rw [prepend_map,Fin.comp_cons,Fin.comp_cons,prepend_map]
  have hd : ev (.not (raw i (.inl false))) = !a (.inl false) := congrArg Bool.not (hr _)
  simp only [Function.comp_def,hr,hd]
  rfl

private theorem head_le {m : ℕ} {a b : Bool} {s t : Fin m → Bool}
    (h : value (Fin.cons a s) ≤ value (Fin.cons b t)) : a.toNat ≤ b.toNat := by
  have ht := value_lt (fun i => t i)
  cases a <;> cases b <;> simp_all [value]
  omega

private theorem strip_head {m : ℕ} {a : Bool} {s t : Fin m → Bool}
    (h : value (Fin.cons a s) ≤ value (Fin.cons a t)) : value s ≤ value t := by
  simpa only [value,Fin.cons_zero,Fin.cons_succ,Nat.add_le_add_iff_left] using h

private theorem restrict_positions {N m : ℕ} (fit : m ≤ N) (π : Equiv.Perm (Fin N))
    (initial : ∀ i j : Fin N, i ≤ j → (π j).val < m → (π i).val < m) :
    ∀ i, (π i).val < m ↔ i.val < m := by
  intro i
  constructor
  · intro h
    let f (k : Fin (i.val+1)) : Fin m := ⟨(π ⟨k.val,by have := k.isLt; have := i.isLt; omega⟩).val,
      initial _ i (by change k.val ≤ i.val; omega) h⟩
    have inj : Function.Injective f := by
      intro a b eq
      have e : π (a.castLE (Nat.succ_le_of_lt i.isLt)) = π (b.castLE (Nat.succ_le_of_lt i.isLt)) :=
        Fin.ext (congrArg (@Fin.val m) eq)
      exact Fin.castLE_injective _ (π.injective e)
    have card := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin] at card
    omega
  · intro hi
    by_contra h
    have small (k : Fin m) : (π.symm (k.castLE fit)).val < i.val := by
      by_contra! hh
      apply h
      exact initial i (π.symm (k.castLE fit)) hh (by simp)
    let f (k : Fin m) : Fin i.val := ⟨_,small k⟩
    have inj : Function.Injective f := by
      intro a b eq
      have e : π.symm (a.castLE fit) = π.symm (b.castLE fit) := Fin.ext (congrArg (@Fin.val i.val) eq)
      exact Fin.castLE_injective _ (π.symm.injective e)
    have card := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin] at card
    omega


private theorem sorted_rows (x : Pin n w → Bool) :
    let z := (normalize n w).eval x
    let y := (sortedFrame n w).eval x
    ∃ π : Equiv.Perm (Fin n), (∀ i c, y (i,c) = z (π i,c)) ∧
      Monotone (fun i : Fin n => value (Fin.cons (!active y i) (ParseBatchLookup.prepend
        (fun j => y (i,.inr (0,j))) (fun j => y (i,.inr (1,j)))))) := by
  intro z y
  let f := loaded n w
  obtain ⟨ρ,rows⟩ := phases_order f x
  let a (i : Fin (2^level n)) := rowAt z (ρ i)
  let key (i : Fin (2^level n)) := keyBits (decide (n ≤ (ρ i).val)) (!(a i (.inl false)))
    (fun j => a i (.inr (0,j))) (fun j => a i (.inr (1,j)))
  have wordAt (i : Fin (2^level n)) :
      (fun j => (phases (level n) le_rfl f).eval x (i,j)) =
        ParseBatchLookup.prepend (key i) (a i ∘ (Fintype.equivFin (Column w)).symm) :=
    (funext (rows i)).trans (encoded x (ρ i))
  have keys : Monotone (fun i => value (key i)) := by
    intro i j hij
    have h := phases_monotone f x hij
    change value _ ≤ value _ at h
    rw [wordAt,wordAt] at h
    simpa only [ordinal_of_return] using (Nat.div_le_div_right (c := 2^bits w) h)
  have fit := Nat.le_pow_clog (by decide : 1 < 2) n
  have bounds := restrict_positions fit ρ (by
    intro i j hij hj
    have h := head_le (keys hij)
    by_contra! hi
    simp only [hi,decide_true,Bool.toNat_true,not_le_of_gt hj,decide_false,Bool.toNat_false] at h
    omega)
  let π : Equiv.Perm (Fin n) :=
    { toFun := fun i => ⟨(ρ (index i)).val,(bounds _).2 i.isLt⟩
      invFun := fun i => ⟨(ρ.symm (index i)).val,(bounds _).1 (by rw [ρ.apply_symm_apply]; exact i.isLt)⟩
      left_inv := fun i => by apply Fin.ext; change (ρ.symm (ρ (index i))).val = i.val; simp [index]
      right_inv := fun i => by apply Fin.ext; change (ρ (ρ.symm (index i))).val = i.val; simp [index] }
  have real (i : Fin n) : (ρ (index i)).val < n := (bounds _).2 i.isLt
  have a_real (i : Fin n) (c) : a (index i) c = z (π i,c) := by simp only [a,rowAt,real,dite_true]; rfl
  have copy (i : Fin n) (c) : y (i,c) = z (π i,c) := by
    simp only [y,sortedFrame,Frame.select_eval]
    have h := congrFun (wordAt (index i)) (ParseBatchLookup.lowPin (rankBits w) (Fintype.equivFin _ c))
    simpa only [prepend_low,Function.comp_apply,Equiv.symm_apply_apply,a_real,f] using h
  refine ⟨π,copy,?_⟩
  intro i j hij
  have h := keys (show index i ≤ index j from hij)
  simp only [key,keyBits,not_le_of_gt (real _),decide_false,a_real] at h
  simp only [active,copy]
  exact strip_head h

private theorem prefix_count {α : Type*} (p : Fin n → Bool) (f : Fin n → α)
    (closed : ∀ i j, i ≤ j → p j = true → p i = true) (i : Fin n) :
    p i = true ↔ i.val < ((List.finRange n).filterMap (fun j => if p j then some (f j) else none)).length := by
  induction n with
  | zero => exact i.elim0
  | succ m ih =>
    by_cases h : p 0 = true
    · rw [List.finRange_succ,List.filterMap_cons]
      simp only [h,ite_true,List.filterMap_map,List.length_cons]
      refine Fin.cases (by simpa only [Fin.val_zero,h,true_iff] using Nat.succ_pos _) (fun k => ?_) i
      exact (ih (fun j => p j.succ) (fun j => f j.succ) (fun a b ab => closed _ _ (Fin.succ_le_succ_iff.mpr ab)) k).trans
        Nat.succ_lt_succ_iff.symm
    · have hn (j : Fin (m+1)) : p j ≠ true := fun hj => h (closed 0 j (Fin.zero_le j) hj)
      have hempty : (List.finRange (m+1)).filterMap (fun j => if p j then some (f j) else none) = [] :=
        List.filterMap_eq_nil_iff.mpr (fun j _ => by simp [hn j])
      rw [hempty]
      simp [hn i]

/-- The order used by the exterior interval scan. -/
def Parsed.before (a b : Parsed) : Prop :=
  a.site < b.site ∨ (a.site = b.site ∧ a.run.oldStart ≤ b.run.oldStart)

/-- Output guarantees of the physical sparse sort. The single permutation preserves every
payload bit even in disabled slots. Its enable bit also checks the original width. -/
structure Sorted (x y : Pin n w → Bool) : Prop where
  rows : ∃ π : Equiv.Perm (Fin n), ∀ i,
    (active y i = true ↔ active x (π i) = true ∧ 0 < (parse x (π i)).run.width) ∧
      (∀ c : Column w, c ≠ .inl false → y (i,c) = x (π i,c)) ∧ parse y i = parse x (π i)
  perm : (list y).Perm ((list x).filter (fun p => decide (0 < p.run.width)))
  compact : ∀ i : Fin n, active y i = true ↔ i.val < (list y).length
  ordered : (list y).Pairwise Parsed.before

/-- Actual Batcher sorting gives the positive enabled fragments in lexicographic order,
followed by the disabled tail, for every physical input and every word width. -/
theorem sortedFrame_values (x : Pin n w → Bool) : Sorted x ((sortedFrame n w).eval x) := by
  let z := (normalize n w).eval x
  let y := (sortedFrame n w).eval x
  change Sorted x y
  obtain ⟨π,copy,mono⟩ := sorted_rows x
  have act (i : Fin n) : active y i = true ↔ active x (π i) = true ∧ 0 < (parse x (π i)).run.width := by
    have he : active y i = active z (π i) := copy i _
    rw [he]
    exact (norm_values x (π i)).1
  have parsed (i : Fin n) : parse y i = parse x (π i) := by
    have he : parse y i = parse z (π i) := congrArg parseRow (funext (copy i))
    exact he.trans (norm_values x (π i)).2.2
  have closed (i j : Fin n) (hij : i ≤ j) (hj : active y j = true) : active y i = true := by
    have h := head_le (mono hij)
    change (!active y i).toNat ≤ (!active y j).toNat at h
    cases hi : active y i with
    | false => simp [hi,hj] at h
    | true => rfl
  refine ⟨⟨π,fun i => ⟨act i,fun c hc => (copy i c).trans ((norm_values x (π i)).2.1 c hc),parsed i⟩⟩,?_,
    prefix_count (active y) (parse y) closed,?_⟩
  · let source (i : Fin n) := (if active x i then some (parse x i) else none).filter (fun p => decide (0<p.run.width))
    have hv (i : Fin n) : (if active y i then some (parse y i) else none) = source (π i) := by
      by_cases ha : active x (π i) = true <;> by_cases hp : 0 < (parse x (π i)).run.width <;>
        simp [source,act,ha,hp,parsed,Option.filter]
    have perm := π.map_finRange_perm.filterMap source
    simpa only [list,List.filter_filterMap,hv,source,List.filterMap_map,Function.comp_def] using perm
  · apply List.pairwise_filterMap.mpr
    apply (List.pairwise_lt_finRange n).imp
    intro i j hij u hu v hv
    by_cases hi : active y i = true
    · by_cases hj : active y j = true
      · simp only [hi,hj,ite_true,Option.some.injEq] at hu hv
        subst u; subst v
        have h := mono hij.le
        change value (Fin.cons (!active y i) _) ≤ value (Fin.cons (!active y j) _) at h
        simp only [hi,hj,Bool.not_true] at h
        have ht := strip_head h
        have site := Nat.div_le_div_right (c := 2^w) ht
        simp only [ordinal_of_return] at site
        change (parse y i).site ≤ (parse y j).site at site
        rcases site.lt_or_eq with lt | eq
        · exact Or.inl lt
        · refine Or.inr ⟨eq,?_⟩
          simp only [ParseBatchLookup.value_prepend] at ht
          change (parse y i).site*2^w + (parse y i).run.oldStart ≤
            (parse y j).site*2^w + (parse y j).run.oldStart at ht
          rw [eq] at ht
          exact Nat.le_of_add_le_add_left ht
      · simp [hj] at hv
    · simp [hi] at hu

/-- A uniquely keyed, ordered roster of the same physical fragments is exactly the
list emitted by the sort, including the associated widths and optional source starts. -/
theorem Sorted.list_eq {x y : Pin n w → Bool} (h : Sorted x y) (roster : List Parsed)
    (same : ((list x).filter (fun p => decide (0 < p.run.width))).Perm roster)
    (ordered : roster.Pairwise Parsed.before)
    (unique : ∀ a ∈ roster, ∀ b ∈ roster, a.site = b.site → a.run.oldStart = b.run.oldStart → a = b) :
    list y = roster := by
  have perm := h.perm.trans same
  apply perm.eq_of_pairwise _ h.ordered ordered
  intro a b ha hb hab hba
  apply unique a (perm.subset ha) b hb <;> unfold Parsed.before at hab hba <;> omega

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end
