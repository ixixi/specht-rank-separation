module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0394
public import OAI.Computability.BorderVNP.PlaneProof.S0314
public import OAI.Computability.BorderVNP.PlaneProof.S0393
public import OAI.Computability.BorderVNP.PlaneProof.S0371
public import OAI.Computability.BorderVNP.PlaneProof.S0374
public import OAI.Computability.BorderVNP.PlaneProof.S0253
public import OAI.Computability.BorderVNP.PlaneProof.S0372
public import OAI.Computability.BorderVNP.PlaneProof.S0378

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeScatterTransmissionFiber

/-! # Multiplicity one for the physical transmission of a cube term

The family of local tapes depends only on the original public record columns
and the prescribed cube words. Its complete physical exterior is constructed
from the forced data, the common header and those same cube words. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w}
variable {before : Fin (R+1) → Memory w} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}
variable {a q blocks K h : ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

/-- Exterior assignment of a term carrying the given full binary header and
the original compact data and shared rows of its public schedule. -/
noncomputable def cubeExterior (G : Wiring R r t d link inner n Edge) (L : WireLayout (R+1) r link)
    (tab : TableLayout) (row : ℕ → TableRow) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (guess : Fin (R+1) → ℕ → Bool) (g : SharedRows.Layout) (raw : Symbols q → List Bool)
    (header : List Bool) (length : header.length = L.header) : Exterior R r link → Bool :=
  JointHeader.exterior L header length (tab.recordPayload row (G.assignedRows guess D pp lp
    (fun i => assignedShared g raw i.val)))

/-- Exactly one family of full native route returns carries the term's prescribed
local tapes. This is a statement on genuine returning event histories from each
team's populated input RAM. It permits arbitrary co-ownership and zero-width
rows and imposes no additional exterior check on the given canonical input. -/
theorem unique_assigned_routes (header : List Bool) (len : header.length = L.header)
    (raw : Symbols q → List Bool) (lengths : ∀ p, (raw p).length = SharedRows.reserved blocks K h decl p)
    (input : SharedRoutePrepared G pin (cubeExterior G L tab row D pp lp guess g raw header len) L D pp lp
      owner origin stride tab row pub before dst ib hb sb guess)
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (regs : Fin (R+1) → Bank w)
    (emitted : ∀ u, g.Emitted (src u) (readings (before u))) (fitted : ∀ u, g.Fits w (src u))
    (records : tab.records = g.records) (count : tab.count = g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length = g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) (fixed : Block (R+1)) :
    ∃! z : ∀ u, Returns route (pub u) (mac u) (regs u) (before u),
      ∀ u, (z u).val.1.flatMap TeamRAM.Event.choices = coownedStream tab row u (assignedShared g raw) := by
  let pay := tab.recordPayload (N := R+1) row (G.assignedRows guess D pp lp fun i => assignedShared g raw i.val)
  let ext := cubeExterior G L tab row D pp lp guess g raw header len
  have checked := (JointHeader.exterior_unique L fixed header len (fun _ _ _ => false) pay ext).mpr rfl
  obtain ⟨z,H,f,ft,fr,_,_,all⟩ := input.realize mac regs emitted fitted records count dataCount room frame raw lengths checked
  have tape (u : Fin (R+1)) : (z u).val.1.flatMap TeamRAM.Event.choices = coownedStream tab row u (assignedShared g raw) :=
    (all u).2.1.trans ((f.tableChoiceBits_eq_coownedStream u _).trans (by rw [ft,fr]))
  refine ⟨z,tape,?_⟩
  intro alt same
  funext u
  exact (all u).2.2.1 (alt u) ((same u).trans (tape u).symm)

/-- Every family of actual returned header copies and routes yields precisely
its layout-defined local tapes and canonical exterior, so the two sides of the
multiplicity statement name exactly the same assignment. -/
theorem recovered_route_fiber {ext : Exterior R r link → Bool}
    (input : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (header : ReturnedHeaders G pin ext L w) (fixed : Block (R+1))
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (regs : Fin (R+1) → Bank w)
    (z : ∀ u, Returns route (pub u) (mac u) (regs u) (before u))
    (emitted : ∀ u, g.Emitted (src u) (readings (before u))) (fitted : ∀ u, g.Fits w (src u))
    (records : tab.records = g.records) (count : tab.count = g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length = g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) :
    ∃ (H : Fin (R+1) → TeamHistory w)
      (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H (fun u => G.pinLayout u (ib u) (hb u) (sb u))),
      f.table = tab ∧ f.row = row ∧ SharedWriters f g src ∧
      ext = cubeExterior G L tab row D pp lp guess g (f.receivedRows g group) (JointHeader.observed L ext fixed)
        (JointHeader.observed_length ..) ∧ ∀ u, (H u).history.val.2 = (z u).val.2 ∧
        JointHeader.FlatAt (header.returned u).val.2.2 (header.dest u) (JointHeader.observed L ext fixed) ∧
        (z u).val.1.flatMap TeamRAM.Event.choices = coownedStream tab row u (assignedShared g (f.receivedRows g group)) := by
  obtain ⟨H,f,ft,fr,writer,he,all⟩ := input.recover header fixed mac regs z emitted fitted records count dataCount room frame
  let raw := f.receivedRows g group
  have target : ext = cubeExterior G L f.table f.row D pp lp guess g raw (JointHeader.observed L ext fixed)
      (JointHeader.observed_length ..) := he
  rw [ft,fr] at target
  refine ⟨H,f,ft,fr,writer,target,?_⟩
  intro u
  exact ⟨(all u).1,(all u).2.1,(all u).2.2.trans ((f.tableChoiceBits_eq_coownedStream u _).trans (by rw [ft,fr]))⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterTransmissionRoutedValue

/-! # Field contraction over the full selector-bearing transmission and private tapes

The native row words replace the routed component of each actual cell layout.
The internal cable choices, private work slabs, exterior assignment and
profile index retain their original multiplicity. The bijection is applied
separately at each profile's true greedy team assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

set_option synthInstance.maxSize 2048

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter.Assignment
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S)

/-- Checked common transmissions and chronological team words paired with the
original complete private vectors of all cells. -/
abbrev Transmitted (R : ℕ) :=
  {z : Routed.Words L.dimension L.alphabet (Fin (R+1)) // Routed.Accepts L.bitWidth L.supply (V.owners R) z} ×
    S.FlatWork L

/-- Exact replacement of the first component of the actual routed raw cube evaluator. -/
noncomputable def transmissionEquiv (R : ℕ) : V.Raw R ≃ V.Transmitted R :=
  (Routed.wordsEquiv (V.owners R) L.bitWidth L.supply).prodCongr (Equiv.refl _)


/-- One host, at arbitrary supplied port values, contracts to the sum over
its full received words and flat cell choices. This applies directly to an
already-sewn exterior host before summing over its profile. -/
theorem value_eq_transmitted (R : ℕ) (bank : Ports bits) :
    let e := V.transmissionEquiv R
    letI := Fintype.ofEquiv _ e
    N.value T bank = ∑ z : V.Transmitted R,
      let a := V.read R (e.symm z)
      S.pathValue L bank a.2 a.1 := by
  intro e
  let : Fintype (V.Transmitted R) := Fintype.ofEquiv _ e
  rw [S.value_eq_raw_sum L V.siteID (V.owners R) bank]
  exact (e.symm.sum_comp (fun q => let a := V.read R q; S.pathValue L bank a.2 a.1)).symm

end FiniteDiagonal.FieldRawLayout

namespace FinitePrewire

open Crossing Packing ParseBatch.Prewire TeamContraction FieldTeam FiniteDiagonal
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048

variable {D R r t d link inner n b K h : ℕ} {Edge : Type} [Fintype Edge] {F : Type*} [Field F] [Fintype F]
variable (G : Wiring R r t d link inner n Edge) (teams : PackPorts Unit b K h ≃ Fin (R+1))
variable (H : ProfileSum (ValuedPack F D (packWidth (fun _ : Fin r × Fin (publicWidth G) => 1) b K h)))
variable (plans : ∀ i : H.Index, FieldPacketPlan (H.term i).1 F)
variable (dirs : ∀ i : H.Index, FieldSiteDirectory (H.term i).1 (H.term i).2)
variable (frames : ∀ i : H.Index, FieldRawLayout (plans i) (dirs i))

/-- Complete transmitted words on each profile of the physical exterior sum. -/
abbrev TransmittedTerm (R r link : ℕ) {P : Type} [Fintype P] {bits : P → ℕ}
    (H : ProfileSum (ValuedPack F D bits)) (plans : ∀ i : H.Index, FieldPacketPlan (H.term i).1 F)
    (dirs : ∀ i : H.Index, FieldSiteDirectory (H.term i).1 (H.term i).2)
    (frames : ∀ i : H.Index, FieldRawLayout (plans i) (dirs i)) :=
  (Exterior R r link → Bool) × (i : H.Index) × (frames i).Transmitted R

/-- The original raw grid term and every transmitted field remain in bijection, retaining exterior and profile. -/
noncomputable def transmittedTermEquiv :
    GridRawTerm R r link H plans dirs frames ≃ TransmittedTerm R r link H plans dirs frames :=
  (Equiv.refl _).prodCongr (Equiv.sigmaCongrRight fun i => (frames i).transmissionEquiv R)

/-- The original field contraction equals the sum over actual full shared
lists and independent native private tapes of the profile's greedy owners. -/
theorem field_contraction_eq_transmitted_words
    (B : ValuedPack F D (fun _ : Fin r × Fin (publicWidth G) => 1)) (pin : Fin d → Bool)
    (computes : ∀ ext team, B.tensor (fun p _ => publicBits G team pin ext p) = fieldValue G F pin ext team)
    (expand : ∀ ports, (unshortened B b K h).tensor ports = ∑ i, (H.term i).tensor ports) :
    let e := transmittedTermEquiv G H plans dirs frames
    letI := Fintype.ofEquiv _ e
    fieldContraction G F pin = ∑ z : TransmittedTerm R r link H plans dirs frames,
      rawValue G teams H plans dirs frames pin (e.symm z) := by
  intro e
  let : Fintype (TransmittedTerm R r link H plans dirs frames) := Fintype.ofEquiv _ e
  rw [field_contraction_eq_raw_values G teams H plans dirs frames B pin computes expand]
  exact (e.symm.sum_comp (rawValue G teams H plans dirs frames pin)).symm

end FinitePrewire

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorPaddingField

/-! # The native padding guard and the actual finite-field term

The completed group scans expose both physical end words of every unused
slot. The native padding caches use the same occupied intervals as the
selected sparse geometry. Their joint validity is therefore the exact pin
test in the field contraction term.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally Padding.Banks
open NativeIntervals RoutingISA VPVNP.BurstRAM
open scoped Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)
variable {interval : NativeIntervals.Layout} {before dir : ℕ → ℕ}
variable {row : Fin L.count ↪o Fin interval.count} {cells : L.Cell ↪ ℕ}
variable {hz : L.alphabet^(L.dimension+1)=interval.alphabet}
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "owner" => V.owners R (Sigma.fst (Prod.fst raw))

/-- On the actual routed assignment, all native padding passes return exactly
when both ends of every unused packed slot have the required zero bit. -/
theorem padding_valid_iff
    (physical : PhysicalRows N L.cell interval before L.order row cells L.label
      (productCode L.dimension L.alphabet interval.alphabet hz))
    (widths : interval.Image before interval.count dir) (pub : Fin (R+1) → Arg → Word w)
    (out : Fin (R+1) → Memory w) (hw : 0<w)
    (views : ∀ t (x : View L.dimension L.alphabet L.blocks (L.copies*L.bitWidth)),
      owner (x.row axis).1=t →
        let l := Padding.Layout.fromFrame (pub t 0).val (readings (out t))
        (V.bankData R raw l.packets l.singles).Holds (out t) x)
    (headers : ∀ t, Padding.TailHeader axis owner Fin.valEmbedding t
      (Padding.Layout.fromFrame (pub t 0).val (readings (out t))) (readings (out t))
      (fun j => dir (interval.widths+j)) L.blocks L.bitWidth L.copies L.alternatives L.supply) :
    (∀ t, (Padding.Layout.fromFrame (pub t 0).val (readings (out t))).Valid (readings (out t))) ↔
      FieldSiteDirectory.pinsPass L (V.owners R) raw.1 := by
  let l (t : Fin (R+1)) := Padding.Layout.fromFrame (pub t 0).val (readings (out t))
  let A := V.bankData R raw 0 0
  have endWords := A.endBanks_of_views hw owner (fun t => (l t).packets) (fun t => (l t).singles) out views
  have result := Padding.valid_iff_pins physical widths L.capacity endWords headers
  let z := FieldSiteDirectory.cubeInputs L (V.owners R) raw.1
  have singles : (fun q => A.value q.1.val q.2)=z.1 := funext (V.bank_single R raw 0 0)
  rw [singles] at result
  exact result

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRetainedNativeOperand

/-! # The selected power bit of a true native report occurrence

A physical report ordinal retains the original source site and copy through
the stable cell/bundle enumeration. Its value comes from the actual selected
wire of the surviving prewired term.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Packing.BundleDirectory
open scoped Classical

private theorem uses_congr {a b : ReportBundle} (eq : a = b) (r : Fin a.positions.length) (i : Fin a.header.copies) :
    a.uses (finProdFinEquiv (r,i)) = b.uses (finProdFinEquiv
      (Fin.cast (congrArg (fun z : ReportBundle => z.positions.length) eq) r,
        Fin.cast (congrArg (fun z : ReportBundle => z.header.copies) eq) i)) := by subst b; rfl

/-- Stable grouping carries the actual stored use bit through the same
source and clone equivalence that decodes its immutable parameter fields. -/
theorem ownedUse_bit {l : ReportLayout} {N C copies : ℕ} {Team Slots : Type*} (cs : List (ReportCell l))
    (owner : Fin N → Fin C) (team : Fin C → Team) (t : Team) (cells : Fin cs.length ≃ {c : Fin C // team c = t})
    (bundle : Fin N → ReportBundle) (grouped : ∀ i : Fin cs.length, cs[i].bundles =
      (sourceRows owner (cells i).val.val).map bundle) (slotRow : Slots → Fin N)
    (clone : ∀ j,(bundle j).header.copies = copies)
    (mark : ∀ j, Fin (bundle j).positions.length ≃ {v : Slots // slotRow v = j})
    (value : Fin copies → Slots → Bool)
    (source : ∀ j r (i : Fin (bundle j).header.copies), (bundle j).uses (finProdFinEquiv (r,i)) =
      value (i.cast (clone j)) (mark j r).val) (u : UseOccurrence cs) :
    let a := ownedUseEquiv cs owner team t cells bundle grouped slotRow clone mark u
    cs[u.1].bundles[u.2.1].uses u.2.2 = value a.1 a.2.val := by
  let b := cs[u.1].bundles[u.2.1]
  let j := (ownedBundleEquiv cs owner team t cells bundle grouped ⟨u.1,u.2.1⟩).val
  have hb : b = bundle j := ownedBundleEquiv_read cs owner team t cells bundle grouped ⟨u.1,u.2.1⟩
  let rc : Fin b.positions.length × Fin b.header.copies := finProdFinEquiv.symm u.2.2
  let rank := rc.1.cast (congrArg (fun z : ReportBundle => z.positions.length) hb)
  let copy := rc.2.cast (congrArg (fun z : ReportBundle => z.header.copies) hb)
  have read : b.uses u.2.2 = b.uses (finProdFinEquiv (rc.1,rc.2)) :=
    congrArg b.uses (finProdFinEquiv.apply_symm_apply u.2.2).symm
  apply read.trans ((uses_congr hb rc.1 rc.2).trans (source j rank copy))

end DiagonalTallyCellReports

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s) (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)

/-- Equality on the physical deck cells used to read the original hidden assignment. -/
noncomputable local instance selectedDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "rules₀" => W.routedRules position (sidecarReport code)

/-- For a surviving prewired term, its actual source-bit report reads exactly
the corresponding formal power slot at this fine vertex's routed owner. -/
theorem trueReport_selected {Gadget : Type} (z : W.Hidden position) (j : WeightSites n g r d)
    (c : Fin q → Deck (depth+2)) (here : cell position W.route (W.routedPowerSite position j) = c)
    (a x) (alive : W.seedTags (Gadget := Gadget) position z c a x ≠ 0) :
    trueReports rules₀ (cell position W.route) position z pack₀ c a x (sidecarReport code j) =
      (W.seedWords (Gadget := Gadget) position z).selected c a x ((),j) := by
  subst c
  apply W.seed_report position (sidecarReport code) z j _ a x alive
  have h := (W.seed_alive_trueReports (Gadget := Gadget) position (sidecarReport code) (sidecarReport_injective code)
    z _ a x).mp alive
  exact h.2 ⟨W.routedPowerSite position j,rfl⟩

variable (c : Fin q → Deck (depth+2)) (slot base copies : ℕ)
local notation "h₀" => W.seedUseHeader position c slot base copies
local notation "b₀" => W.seedUseBundle position code sites edges ports channels groups c slot base copies
local notation "orig₀" => 3*seedSiteCapacity n r q depth+Inherited.incoming (W.seedGrouped position) c

set_option maxHeartbeats 1000000 in
/-- A real sidecar row and physical clone give the actual selected bit of
the named original power slot, on every surviving grid term. -/
theorem seedUseBundle_selected {Gadget : Type} (z : W.Hidden position) (a x) (bank : ℕ → Bool)
    (i : Fin copies) (r : Fin (W.seedPositions position code sites edges ports c).length)
    (aligned : ∀ k,bank (base+i.val*(h₀).stride+k.val) = physicalBits (cell position W.route) position z
      pack₀ edges ports c a x k)
    (alive : W.seedTags (Gadget := Gadget) position z c a x ≠ 0) :
    let j := W.sidecarEquiv position code sites edges ports c orig₀ r
    (b₀ bank).uses (finProdFinEquiv (r,i)) = (W.seedWords (Gadget := Gadget) position z).selected c a x ((),j.val) := by
  intro j
  apply (W.seedUseBundle_at position code sites edges ports channels groups c slot base copies z a x bank i r aligned).trans
  exact W.trueReport_selected position code z j.val c j.property a x alive

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end
