module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0301
public import OAI.Computability.BorderVNP.PlaneProof.S0312
public import OAI.Computability.BorderVNP.PlaneProof.S0282
public import OAI.Computability.BorderVNP.PlaneProof.S0315
public import OAI.Computability.BorderVNP.PlaneProof.S0316
public import OAI.Computability.BorderVNP.PlaneProof.S0084
public import OAI.Computability.BorderVNP.PlaneProof.S0194
public import OAI.Computability.BorderVNP.PlaneProof.S0197
public import OAI.Computability.BorderVNP.PlaneProof.S0311
public import OAI.Computability.BorderVNP.PlaneProof.S0305
public import OAI.Computability.BorderVNP.PlaneProof.S0098
public import OAI.Computability.BorderVNP.PlaneProof.S0248
public import OAI.Computability.BorderVNP.PlaneProof.S0261
public import OAI.Computability.BorderVNP.PlaneProof.S0313
public import OAI.Computability.BorderVNP.PlaneProof.S0073
public import OAI.Computability.BorderVNP.PlaneProof.S0310
public import OAI.Computability.BorderVNP.PlaneProof.S0208
public import OAI.Computability.BorderVNP.PlaneProof.S0314
public import OAI.Computability.BorderVNP.PlaneProof.S0037

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedBottomSelectedReports

/-! # Forced use choices before the external use links are added

The private one-copy staging compares each original selected wire with its
private report lane. Consequently the staged uses already have one value for
a fixed fine assignment. This local fact is independent of later placement
or the addresses chosen for external tally operands.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing CellSparse GridBoxes
open scoped Classical

/-- The original relative wire selected by each listed weighted source. -/
def selectedWires : List Factor → List ℕ
  | [] => []
  | .unary wire _ :: fs => wire :: selectedWires fs
  | _ :: fs => selectedWires fs

/-- Every actual source contributes exactly one selected wire address. -/
@[simp] theorem selectedWires_length (fs : List Factor) : (selectedWires fs).length = count fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [selectedWires,count,ih]

/-- All original factors other than the weighted report comparisons succeed. -/
def ordinaryReads (bank : ℕ → Bool) (off copy : ℕ) : List Factor → Prop
  | [] => True
  | .unary _ _ :: fs => ordinaryReads bank off copy fs
  | f :: fs => (f.observe bank off copy).isSome = true ∧ ordinaryReads bank off copy fs

/-- The original-box pass fixes every private staged use to the corresponding
selected fine wire. Each unmarked factor retains its own pass condition. -/
theorem stage_pass (bank : ℕ → Bool) (off copy next : ℕ) (fs : List Factor) :
    (∀ f ∈ stage next fs, (f.observe bank off copy).isSome = true) ↔
      ordinaryReads bank off copy fs ∧ ∀ t : Fin (count fs),
        bank (off+next+t.val) = bank (off+(selectedWires fs)[t.val]'(by simp)) := by
  induction fs generalizing next with
  | nil => simp [stage,ordinaryReads,count]
  | cons f fs ih =>
    cases f with
    | truth | sign | gadget => simp only [stage,List.forall_mem_cons,ordinaryReads,count,selectedWires,ih,and_assoc]
    | unary wire tag =>
      simp only [stage,List.forall_mem_cons,compareUse_observe,ih,ordinaryReads,count,selectedWires]
      constructor
      · rintro ⟨h,ho,ht⟩
        refine ⟨ho,?_⟩
        intro t
        refine Fin.cases ?_ (fun j => ?_) t
        · by_cases he : bank (off+wire) = bank (off+next)
          · simpa using he.symm
          · simp [he] at h
        · simpa only [Fin.val_succ,List.getElem_cons_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ht j
      · rintro ⟨ho,ht⟩
        have h := ht 0
        simp only [Fin.val_zero,List.getElem_cons_zero,Nat.add_zero] at h
        refine ⟨by simp [h],ho,?_⟩
        intro j
        simpa only [Fin.val_succ,List.getElem_cons_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ht j.succ

private theorem selected_mem (fs : List Factor) (w : ℕ) (h : w ∈ selectedWires fs) :
    ∃ p, Factor.unary w p ∈ fs := by
  induction fs with
  | nil => simp [selectedWires] at h
  | cons f fs ih =>
    cases f with
    | truth | sign | gadget =>
      obtain ⟨p,hp⟩ := ih h
      exact ⟨p,List.mem_cons_of_mem _ hp⟩
    | unary wire tag =>
      rcases List.mem_cons.mp h with e | h
      · exact ⟨tag,e ▸ List.mem_cons_self⟩
      · obtain ⟨p,hp⟩ := ih h
        exact ⟨p,List.mem_cons_of_mem _ hp⟩

/-- The actual selected one-copy wire for the sidecar's named source rank. -/
noncomputable def selectedWire {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → C) (v : C) {ns ne np : ℕ} (sites : N.Site ↪ Fin ns) (edges : N.Edge ↪ Fin ne)
    (ports : P ↪ Fin np) (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)
    (i : Fin (count (factors N cell v sites edges ports rules))) : Fin (GridBoxes.stride N cell v) := by
  let fs := factors N cell v sites edges ports rules
  let j : Fin (selectedWires fs).length := ⟨i,by simpa only [selectedWires_length] using i.isLt⟩
  refine ⟨(selectedWires fs)[j.val],?_⟩
  obtain ⟨p,hp⟩ := selected_mem fs _ (List.getElem_mem j.isLt)
  obtain ⟨u,_,hu⟩ := List.mem_map.mp hp
  cases hr : rules u with
  | truth t => simp only [hr,ruleFactor,reduceCtorEq] at hu
  | unary l a =>
    simp only [hr,ruleFactor,Factor.unary.injEq] at hu
    exact hu.1 ▸ (lane N cell v edges ports u l).isLt

private def ordinary (f : Factor) (bank : ℕ → Bool) (off copy : ℕ) : Prop :=
  match f with
  | .unary _ _ => True
  | _ => (f.observe bank off copy).isSome = true

private theorem ordinary_iff (fs : List Factor) (bank : ℕ → Bool) (off copy : ℕ) :
    ordinaryReads bank off copy fs ↔ ∀ f ∈ fs, ordinary f bank off copy := by
  induction fs with
  | nil => simp [ordinaryReads]
  | cons f fs ih => cases f <;> simp [ordinaryReads,ordinary,ih]

/-- For genuine fine-site boxes the ordinary part consists of the source paper's
Boolean gate checks. Weighted vertices impose only the selected-use comparison. -/
theorem ordinary_grid {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → C) (c : C) {ne np ns : ℕ} (sites : N.Site ↪ Fin ns)
    (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np) (rules : ∀ w : {u : N.Site // cell u = c}, Rule N w.val)
    (bank : ℕ → Bool) (off copy : ℕ) :
    ordinaryReads bank off copy (factors N cell c sites edges ports rules) ↔
      ∀ w, (rules w).base (fun l => bank (off+(lane N cell c edges ports w l).val)) = true := by
  rw [ordinary_iff]
  simp only [factors,List.forall_mem_map,mem_siteList,forall_true_left]
  apply forall_congr'
  intro w
  cases h : rules w with
  | truth t =>
    change ((ruleFactor N cell c edges ports w (Fintype.equivFin _) (.truth t)).observe bank off copy).isSome = true ↔ _
    rw [observe_rule,accepts_passes]
    cases ht : t (fun l => bank (off+(lane N cell c edges ports w l).val)) <;> simp [Rule.base,Rule.passes,ht]
  | unary => simp [ruleFactor,ordinary,Rule.base]

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedNativeDemandRows

/-! # Native delivery rows determined by the sewn history before any team runs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Directory Directory.PrivateBank
open scoped Classical

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)

/-- The private descriptor prefix follows genuine supplied slots and the report gap.
Live destinations use the original supplied-port row ordinal. -/
noncomputable def destination (k : dir.DestinationKey) : Fin C × ℕ :=
  let sc := Sum.elim (fun x : SuppliedWord N cell => x.1) (id : Fin C → Fin C)
  let sw := Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap)
  let si := PrivateBank.reserveID (C:=C) (suppliedID N cell edgeID portID)
  let owner := Sum.elim sc (cell ∘ old)
  let widths := Sum.elim sw (fun _ : Fin dir.entries => dir.description)
  let key := Sum.elim Sum.inr (fun u => Sum.inl (Sum.inl (suppliedPort N cell (live u)))) k
  (owner key,DataSlabs.base owner (PrivateBank.numbered si) widths key)

private def pair {I : Type} (f : I → Fin C × ℕ) (i : I) := ((f i).1.val,(f i).2)

local notation "coords" => destination N cell edgeID portID dir old live gap
/-- Fully defined address table, with zero in inaccessible private slots. -/
noncomputable def privatePair (j : ℕ) : ℕ × ℕ := if h : j < dir.entries then pair coords (.inl ⟨j,h⟩) else (0,0)
/-- Fully defined team-major address table for live grouped words. -/
noncomputable def livePair (j : ℕ) : ℕ × ℕ :=
  if h : j < dir.teams*dir.sites then pair coords (.inr (finProdFinEquiv.symm ⟨j,h⟩)) else (0,0)

local notation "pp" => privatePair N cell edgeID portID dir old live gap
local notation "lp" => livePair N cell edgeID portID dir old live gap

theorem keyPair (k : dir.DestinationKey) : dir.keyPlacement pp lp k = pair coords k := by
  cases k with
  | inl j => exact dite_eq_left j.isLt
  | inr p =>
    have val : (finProdFinEquiv p).val = p.1.val*dir.sites+p.2.val := by
      simp only [finProdFinEquiv_apply_val]; ring
    change lp (p.1.val*dir.sites+p.2.val) = _
    rw [←val]
    simp only [livePair,dite_eq_left (finProdFinEquiv p).isLt,Fin.eta,Equiv.symm_apply_apply]

/-- The complete positive-length seven-word directory determined by the sewn network. -/
noncomputable def rows := dir.directory pp lp

/-- Any real invocation that returns on this history emits this very directory,
including the source offsets and the absolute destination slots. -/
theorem rows_eq_native {s d k w word : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (F : Fields s ne np C d k w σ) (x : σ → Bool) (head origin : ℕ) (before after : ℕ → ℕ)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (bounds : dir.DestinationBounds) (width : ∀ p, bits (live p) = dir.block)
    (img : Image F (siteID ∘ old) (portID ∘ live ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout head origin ne C dir.entries dir.description gap).Image before dir.entries after)
    (room : (privateLayout head origin ne C dir.entries dir.description gap).Fits word before) :
    rows N cell edgeID portID dir old live gap = dir.directory
      (ISA.placement after (bases origin ne C dir.entries).privatePairs)
      (ISA.placement after (bases origin ne C dir.entries).livePairs) := by
  let image := img.networkPlacement N cell aux siteID edgeID portID F net code fit dir old live width
    head origin gap before after run room
  apply dir.directory_congr_keys _ _ _ _ bounds
  intro k
  refine (keyPair N cell edgeID portID dir old live gap k).trans ?_
  cases k with
  | inl j => exact (image.entry (.inl j)).symm
  | inr p => exact (image.entry (.inr p)).symm

local notation "rows₀" => rows N cell edgeID portID dir old live gap

private theorem positive_width (i : Fin (rows₀).length) : 0 < rows₀[i.val].width := by
  have h : rows₀[i.val] ∈ rows₀ := List.getElem_mem i.isLt
  exact of_decide_eq_true (List.mem_filter.mp h).2

/-- The native cell ordinal for each occupied delivery. -/
noncomputable def receiver (bounds : dir.DestinationBounds) (i : Fin (rows₀).length) : Fin C :=
  let lane : dir.PopulatedBit pp lp := ⟨i,0,positive_width N cell edgeID portID dir old live gap i⟩
  (coords (dir.destinationKey pp lp bounds (dir.rawBit pp lp lane)).1).1

/-- Every typed receiver is precisely the cell on the published seven-word row. -/
theorem receiver_val (bounds : dir.DestinationBounds) (i : Fin (rows₀).length) :
    (receiver N cell edgeID portID dir old live gap bounds i).val = rows₀[i.val].cell := by
  let lane : dir.PopulatedBit pp lp := ⟨i,0,positive_width N cell edgeID portID dir old live gap i⟩
  let raw := dir.rawBit pp lp lane
  let dest := dir.destinationKey pp lp bounds raw
  have h := (dir.destinationKey_placement pp lp bounds raw).1
  exact (h.trans (congrArg Prod.fst (keyPair N cell edgeID portID dir old live gap dest.1))).symm.trans
    (congrArg Directory.Row.cell (dir.populatedRow pp lp i)).symm

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRoutingLabelBudget

/-! # The label-selection budget on the actual compact demand array

At the chosen paper scales both variance estimates hold for the cable and data rows
emitted by geometry. Cell incidences use the local expanded weight. The total data
volume uses the per-team processor tails, independent of the placement of their contents.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing Shortening CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Finset
open BorderVNP.Cube Cube.Physical Cube.Balancing TeamScales Filter
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0194 (list_get_sum)

private theorem live_volume {D C : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) :
    Fintype.card (LiveBit N cell) = Diagonal.ExternalSew.intercellWidth N cell := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, Diagonal.ExternalSew.intercellWidth,testedWidth]
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro e unused
    have h : ¬ cell (N.src e) ≠ cell (N.dst e) := fun live => unused ⟨⟨e,live⟩,rfl⟩
    simp [h]
  · intro e
    simp [e.property]

private theorem data_volume (rows : List Directory.Row) :
    Fintype.card (Bits (fun i : Fin rows.length => rows[i.val].width)) = (rows.map Directory.Row.width).sum := by
  rw [Fintype.card_sigma, list_get_sum]
  simp only [Fintype.card_fin]
  rfl

/-- The balancing scan receives a genuine `PackedLabelBudget` for every sufficiently
large processor size and for every realized native layout at that size. The length
threshold precedes the choice of the field-dependent local programs, number of teams,
compact row pointers, network, and receiving-cell map. -/
theorem eventually_native_labelBudget {α ξ : ℝ} (hα : 0 < α) (a : ℕ) (hξ : ξ < α/3)
    (hgap : 24*α*a+1/4 < 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ {D C s m t d k w W : ℕ} {P σ : Type} [Fintype P] [Fintype σ]
      {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
      (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin t)
      (F : Fields s m t C d k w σ) (x : σ → Bool)
      (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
      (head origin gap : ℕ) (before after : ℕ → ℕ) (prior payload : N.Site → ℕ),
      Represents N cell aux siteID edgeID portID F x → (∀ c, (F.cells c).val = c.val) →
      (∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w) →
      (∀ p, bits (live p) = dir.block) → dir.DestinationBounds → 0 < dir.teams → 0 < dir.fields →
      dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) →
      dir.literal = literal α n → (∀ j, dir.description ≤ payload (old j)) →
      Image F (siteID ∘ old) (portID ∘ live ∘ finProdFinEquiv.symm) x origin before →
      (privateLayout head origin m C dir.entries dir.description gap).Image before dir.entries after →
      (privateLayout head origin m C dir.entries dir.description gap).Fits W before →
      let X := exterior ξ dir.processors n
      let rows := dir.directory (Directory.ISA.placement after (bases origin m C dir.entries).privatePairs)
        (Directory.ISA.placement after (bases origin m C dir.entries).livePairs)
      Diagonal.ExternalSew.intercellWidth N cell ≤ 2*dir.teams*X →
      (∀ c, localRecords N true prior payload (fun v => cell v = c) ≤ TeamScales.width n (1/5)) →
      ∀ recv : Fin rows.length → Fin C, (∀ i, (recv i).val = rows[i.val].cell) →
        PackedLabelBudget N cell recv (fun i => rows[i.val].width) (dir.teams*X : ℕ)
          (TeamScales.width n (1/4)) (labelCount α a n) := by
  have he : 0 < 1-ξ := by nlinarith [Nat.cast_nonneg (α := ℝ) a]
  filter_upwards [eventually_balancing_slack hα a hgap, eventually_exterior_volume_lower he,
    eventually_literals_le hξ 3, eventually_ge_atTop 1] with n variance volume outgoing hn
  intro D C s m t d k w W P σ _ _ bits N cell aux siteID edgeID portID F x dir old live head origin gap
    before after prior payload net code fit widthEq bound teams fields tails literalEq desc img run room X rows wires localCap recv atCell
  have hM := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (1/4 : ℝ))
  change (TeamScales.width n (1/4) : ℝ) ≤ (n:ℝ)^(1/4 : ℝ) at hM
  have hw := volume dir.processors dir.teams bound.processors teams
  rw [Nat.mul_comm] at hw
  have hv := variance (dir.teams*X : ℕ) (TeamScales.width n (1/4)) hw (Nat.cast_nonneg _) hM
  have localRoom : TeamScales.width n (1/5) ≤ TeamScales.width n (1/4) :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))
  have arrivals := img.private_incoming N cell aux siteID edgeID portID F net code fit dir old live
    widthEq bound head origin gap before after run room prior payload desc recv atCell
  refine ⟨?_,?_,fun c => (cable_incidence_le_records N cell prior payload c).trans ((localCap c).trans localRoom),
    fun c => (arrivals c).trans ((localCap c).trans localRoom),hv⟩
  · rw [live_volume]
    exact_mod_cast (wires.trans_eq (by ring : 2*dir.teams*X = 2*(dir.teams*X)))
  · let pp := Directory.ISA.placement after (bases origin m C dir.entries).privatePairs
    let lp := Directory.ISA.placement after (bases origin m C dir.entries).livePairs
    have h := dir.populated_width pp lp bound.processors fields bound.block tails
    rw [literalEq] at h
    have nf : dir.fields+1 ≤ 3 := by have := bound.fields; omega
    have data : (rows.map Directory.Row.width).sum ≤ dir.teams*X := calc
      _ ≤ dir.teams*((dir.fields+1)*(dir.processors*literal α n)) := h
      _ ≤ dir.teams*(3*(dir.processors*literal α n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ nf)
      _ ≤ dir.teams*X := Nat.mul_le_mul_left _ (by simpa only [←Nat.mul_assoc] using outgoing dir.processors)
    rw [data_volume]
    exact_mod_cast data

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalUnitTraceDispatch

/-! # The unit path with the all-batch finite-field startup

After any deterministic unsigned prefix delivering the actual physical words, the
zero-tag selector enters the unit check. The trace bijection uses the full fetched
program with this prefix, so it also applies to the wide field-valued startup.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

variable {w m g : ℕ} {Q Γ : Type} {K : Type*} [Field K]

private theorem deterministic_branch_trace {L : Layout} (fields : ProcessorFields L)
    (pub : Arg → Word w) (bank : Bank w) (actual alt : Code)
    (fallsThrough : actual.withoutAccept = true) (det : alt.deterministic = true)
    (unsigned : alt.unsigned = true)
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ K m 8) (fuel : ℕ)
    {ct ticks burst clock : ℕ} (budget : ct ≤ ticks) {ok : Prop} {post : NatState → Prop}
    (test : TestRun pub (TeamSiteEvents.macros lib fuel) actual bank (processorMemory fields w) ct ok post)
    (mirror : ∀ {es t mt}, Runs pub (TeamSiteEvents.macros lib fuel) actual bank (processorMemory fields w) es t mt →
      Runs pub (TeamSiteEvents.macros lib fuel) alt bank (processorMemory fields w) es t mt) :
    let M := processorMachine actual pub (TeamSiteEvents.macros lib fuel) bank fields
    Nonempty (NativePath M ticks burst clock ≃ PLift ok) ∧
      ∀ p : NativePath M ticks burst clock,
        FieldProcessor.pathProduct actual.program pub lib ret fuel ⟨0,bank⟩ p.val = 1 := by
  intro M
  have runs (p : NativePath M ticks burst clock) : ∃ t mt, Runs pub (TeamSiteEvents.macros lib fuel)
      actual bank (processorMemory fields w) p.val t mt := ((Code.execute_iff_runs fallsThrough).mp p.property.1).1
  have yes (p : NativePath M ticks burst clock) : ok := by
    obtain ⟨_,_,h⟩ := runs p
    exact (test.sound h).1
  refine ⟨⟨Equiv.ofBijective (fun p => (⟨yes p⟩ : PLift ok)) ⟨?_,?_⟩⟩,?_⟩
  · intro p q _
    obtain ⟨_,_,hp⟩ := runs p
    obtain ⟨_,_,hq⟩ := runs q
    exact Subtype.ext ((mirror hp).unique_of_deterministic det (mirror hq)).1
  · intro h
    obtain ⟨es,t,mt,run,ct',_⟩ := test.complete h.down
    have hAlt := mirror run
    have extra (e) (he : e ∈ es) : e.action.extra = 0 := by
      obtain ⟨probe,hp⟩ := ordinary_of_deterministic hAlt det e he
      rw [hp]; rfl
    refine ⟨⟨es,run.execute,ct'.trans budget,fun e he => (extra e he).le.trans (Nat.zero_le _),?_⟩,Subsingleton.elim ..⟩
    intro e he
    rw [(hAlt.unsigned_events unsigned e he).1]
    exact Nat.zero_le _
  · intro p
    obtain ⟨_,_,run⟩ := runs p
    have hAlt := mirror run
    exact pathProduct_ordinary_positive _ _ _ _ _ _ _ (TeamRAM.execute_spec run.execute).1
      (ordinary_of_deterministic hAlt det) (fun e he => (hAlt.unsigned_events unsigned e he).2)

variable {R r t d link inner n : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {u : Fin (R+1)} {pin : Fin d → Bool} {ext : Exterior R r link → Bool}
  {ibase hbase starbase header dst : ℕ} {pub : Arg → Word w} {bank : Bank w}

/-- The local trace index for a full wide-boot field machine, at its zero header bit.
The numerical field outputs of all private routines are arbitrary. -/
theorem BootSnapshot.unitTrace (advised : Fin d → Bool)
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ K m 8) (fuel : ℕ)
    (b : BootSnapshot G u pin ext ibase hbase starbase header dst wideStartup pub (TeamSiteEvents.macros lib fuel) bank)
    (eval : Code) (fallsThrough : (dispatchTable wideStartup eval).withoutAccept = true)
    (ticks burst clock : ℕ) :
    let f := G.transferFrame u header dst
    let L := G.pinLayout u ibase hbase starbase
    let fields := G.processorFields u pin ext ibase hbase starbase
    (∀ i : Fin d, b.mem (starbase+i.val) = TeamTapeInputEmit.word w (advised i).toNat) →
    readings b.mem (f.addr f.partner 0) = 0 → Frame L (readings pub) (readings b.mem) →
    L.stride < 2^w → L.count < 2^w → L.width ≤ L.count →
    (L.starbase+L.width ≤ f.dst ∨ f.dst+f.header ≤ L.starbase) → (L.team = 0 → IdentityFits L w) →
    traceCost b.events + (f.readTicks+(2+unitBudget f L)) ≤ ticks →
    let M := processorMachine (dispatchTable wideStartup eval) pub (TeamSiteEvents.macros lib fuel) bank fields
    Nonempty (NativePath M ticks burst clock ≃ PLift (LocalUnit u pin advised ext)) ∧
      ∀ p : NativePath M ticks burst clock,
        FieldProcessor.pathProduct (dispatchTable wideStartup eval).program pub lib ret fuel ⟨0,bank⟩ p.val = 1 := by
  intro f L fields ref zero frame stride count room apart pins budget
  let mac : TeamOpcode.Macros w 8 := TeamSiteEvents.macros lib fuel
  have hw : 0 < w := by
    by_contra! hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    have := b.fit.frame; have := b.fit.out; simp at *; omega
  have bits := (G.broadcast_input u pin ext ibase hbase starbase header dst b.mem b.input b.fit).1
  have localTest := broadcast_unit f L eval pub mac b.registers b.mem b.frame b.fit bits zero frame
    stride count room apart pins
  have tailTest := localTest.mono le_rfl (G.unitTest_iff u pin advised ext header dst ibase hbase starbase b.mem
    b.input ref hw room) (fun _ h => h)
  have test : TestRun pub mac (dispatchTable wideStartup eval) bank (processorMemory fields w)
      (traceCost b.events+(f.readTicks+(2+unitBudget f L))) (LocalUnit u pin advised ext)
      (fun _ => True) := by
    constructor
    · intro ok
      obtain ⟨es,z,mz,go,cost,_⟩ := tailTest.complete ok
      exact ⟨b.events++es,z,mz,b.run.seq go,(Transmission.cost_append ..).trans_le
        (Nat.add_le_add_left cost _),trivial⟩
    · intro es z mz run
      obtain ⟨s,m,_,_,_,boot,tail⟩ := Runs.seq_iff.mp run
      obtain ⟨_,rfl,rfl⟩ := boot.unique_of_deterministic (by decide) b.run
      exact ⟨(tailTest.sound tail).1,trivial⟩
  apply deterministic_branch_trace fields pub bank _ (dispatchTable wideStartup unit) fallsThrough
    (by decide) (by decide) lib ret fuel budget test
  intro es z mz run
  obtain ⟨s,m,fs,gs,joined,pre,tail⟩ := Runs.seq_iff.mp run
  obtain ⟨_,rfl,rfl⟩ := pre.unique_of_deterministic (by decide) b.run
  obtain ⟨bb,mm,hs,qs,rfl,bc,branch⟩ := Runs.seq_iff.mp tail
  obtain ⟨_,stable,copy⟩ := (readBroadcast_test f pub mac _ _ b.frame b.fit bits).sound bc
  have at0 : (mm f.dst).val = 0 := by
    change readings mm f.dst = _
    change readings mm = f.copied (readings b.mem) f.header at copy
    rw [copy,←Nat.add_zero f.dst,f.copied_at _ b.fit.branch,zero]
  obtain ⟨body,eq,inside⟩ := (select_iff f eval bb mm stable).mp branch
  exact Runs.seq_iff.mpr ⟨_,_,fs,hs++qs,joined,pre,Runs.seq_iff.mpr ⟨_,_,hs,qs,rfl,bc,
    (select_iff f unit bb mm stable).mpr ⟨body,eq,by simpa only [at0,ite_true] using inside⟩⟩⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomBoxValue

/-! # Summing the checked private guesses of a repeated original box

A private scalar factor reads a sign and an optional gadget position. The other
private rows and public incidence ties enforce the physical work layout. Once
these wiring checks pass, the free guesses are exactly the original fine wire
choices, independently in each copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

/-- The scalar attached to a single successful observation of the sparse evaluator. -/
def fieldEntry {K : Type*} [Field K] (values : ℕ → K) (obs : Bool × Option ℕ) : K :=
  (if obs.1 then -1 else 1) * obs.2.elim 1 values

/-- Multiplication of the individual signed entries implements the evaluator's
joint parity and product of selected scalars, including zero-valued scalars. -/
theorem fieldWeight_eq_prod {K : Type*} [Field K] (values : ℕ → K) (obs : List (Bool × Option ℕ)) :
    fieldWeight values obs = (obs.map (fieldEntry values)).prod := by
  induction obs with
  | nil => simp [fieldWeight]
  | cons o os ih =>
    rw [List.map_cons,List.prod_cons,← ih]
    have shift (b : Bool) : (os.map Prod.fst).foldl Bool.xor b =
        (b ^^ (os.map Prod.fst).foldl Bool.xor false) := by
      simpa only [Bool.xor_false] using
        (List.foldl_assoc (op := Bool.xor) (l := os.map Prod.fst) (a₁ := b) (a₂ := false))
    rcases o with ⟨b,g⟩
    cases b <;> cases g <;>
      cases h : (os.map Prod.fst).foldl Bool.xor false <;>
      simp [fieldWeight,fieldEntry,shift true,h]

end Packing.Inherited

namespace Packing.BottomRepeat

open Crossing CellSparse Inherited BottomReports
open scoped Classical

variable {R : Type*} [CommSemiring R]

private theorem mapM_product {α β : Type*} (xs : List α) (read : α → Option β) (entry : β → R) :
    (xs.mapM read).elim 0 (fun os => (os.map entry).prod) =
      (xs.map (fun x => (read x).elim 0 entry)).prod := by
  induction xs with
  | nil => rfl
  | cons a «as» ih =>
    rw [List.map_cons,List.prod_cons,← ih]
    cases ha : read a <;> cases ht : «as».mapM read <;>
      simp [List.mapM_cons,ha,ht,Option.pure_def]

/-- The product of the privately interpreted scalar factors for a single copy.
An absent row contributes zero. -/
def boxProduct (entry : (Bool × Option ℕ) → R) (fs : List Factor)
    (bank : ℕ → Bool) (stride c : ℕ) : R :=
  (fs.map (fun f => (f.observe bank (c*stride) c).elim 0 entry)).prod

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)

/-- At any physical bank satisfying the public ties, the scalar read of the
actual private program is the product of the copy-local factor products. -/
theorem bornWith_product (copies capFine stride : ℕ) (box : List Factor)
    (bank : ℕ → Bool) (entry : (Bool × Option ℕ) → R)
    (ht : ∀ r ∈ ties N edges ports v copies capFine stride, r.Valid [box] bank) :
    ((bornWith N edges ports v copies capFine stride box).observe bank).elim 0
      (fun os => (os.map entry).prod) = ∏ c : Fin copies, boxProduct entry box bank stride c.val := by
  rw [Site.observe,ite_eq_left ((bornWith_rows_valid N edges ports v copies capFine stride box bank).mpr ht),
    Directory.observations,mapM_product,bornWith_occurrences]
  rw [List.map_flatMap,List.flatMap_def,List.prod_flatten]
  simp only [List.map_map,Function.comp_def]
  rw [Fin.prod_univ_def]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [boxProduct]

/-- Physical lane checks in all copies for a fixed choice of supplied inputs
and externally prescribed uses. -/
def WorkChecks (s : Slab) (copies : ℕ)
    (u : Fin copies → Fin s.supplied → Bool) (x : Fin copies → Fin s.incoming → Bool)
    (use : Fin copies → Fin s.used → Bool) (work : Fin (copies*s.stride) → Bool) : Prop :=
  ∀ c : Fin copies, s.Checks (fun j => if h : j < s.stride then work (finProdFinEquiv (c,⟨j,h⟩)) else false)
    (u c) (x c) (use c)

/-- The native bottom-site value reindexed by the original independent fine-wire
guesses. Public padding and the copy-local work checks come from the physical
wiring predicate. A wiring failure contributes zero even when all scalar factors
would otherwise have valid rows. -/
theorem bornWith_value_reindex (copies : ℕ) (s : Slab) (fs wiring : List Factor)
    (input : Fin (incoming (wide N copies) v) → Bool)
    (u : Fin copies → Fin s.supplied → Bool) (x : Fin copies → Fin s.incoming → Bool)
    (use : Fin copies → Fin s.used → Bool) (pad : Prop)
    (entry : (Bool × Option ℕ) → R)
    (neutral : ∀ f ∈ wiring, ∀ bank off copy o, f.observe bank off copy = some o → entry o = 1)
    (checked : ∀ work : Fin (copies*s.stride) → Bool,
      ((∀ r ∈ ties N edges ports v copies s.capFine s.stride,
        r.Valid [fs ++ wiring] (bits work input)) ∧ ∀ c : Fin copies, ∀ f ∈ wiring,
        (f.observe (bits work input) (c.val*s.stride) c.val).isSome = true) ↔
      WorkChecks s copies u x use work ∧ pad) :
    (bornWith N edges ports v copies s.capFine s.stride (fs ++ wiring)).value
      (fun os => (os.map entry).prod) input =
      if pad then ∑ g : Fin copies → Fin s.guessed → Bool,
        ∏ c : Fin copies, boxProduct entry fs
          (bits ((s.checkedGuessEquiv copies u x use g).val) input) s.stride c.val else 0 := by
  let site := bornWith N edges ports v copies s.capFine s.stride (fs ++ wiring)
  let P := WorkChecks s copies u x use
  let term := fun work : Fin (copies*s.stride) → Bool =>
    ∏ c : Fin copies, boxProduct entry fs (bits work input) s.stride c.val
  have point (work : Fin (copies*s.stride) → Bool) :
      (site.observe (bits work input)).elim 0 (fun os => (os.map entry).prod) =
      if P work ∧ pad then term work else 0 := by
    by_cases h : P work ∧ pad
    · obtain ⟨ht,hw⟩ := (checked work).mpr h
      rw [ite_eq_left h,bornWith_product N edges ports v copies s.capFine s.stride (fs ++ wiring)
        (bits work input) entry ht]
      apply Finset.prod_congr rfl
      intro c _
      simp only [boxProduct,List.map_append,List.prod_append]
      suffices h₁ : (wiring.map (fun f => (f.observe (bits work input) (c.val*s.stride) c.val).elim 0 entry)).prod = 1 by
        rw [h₁,mul_one]
      apply List.prod_eq_one
      intro y hy
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hy
      cases ho : f.observe (bits work input) (c.val*s.stride) c.val with
      | none => have bad := hw c f hf; simp [ho] at bad
      | some o => exact neutral f hf _ _ _ o ho
    · rw [ite_eq_right h]
      cases ho : site.observe (bits work input) with
      | none => rfl
      | some os =>
        have accepted : (site.observe (bits work input)).isSome = true := by rw [ho]; rfl
        have ha := (bornWith_accepts N edges ports v copies s.capFine s.stride
          (fs ++ wiring) (bits work input)).mp accepted
        exact (h ((checked work).mp ⟨ha.1,fun c f hf => ha.2 c.val c.isLt f (List.mem_append_right fs hf)⟩)).elim
  change (∑ work : Fin (copies*s.stride) → Bool,
    (site.observe (bits work input)).elim 0 (fun os => (os.map entry).prod)) = _
  simp_rw [point]
  by_cases hp : pad
  · simp only [hp,and_true,ite_true]
    rw [← Finset.sum_filter,Finset.sum_subtype (p := P) _ (fun _ => by simp) term]
    exact ((s.checkedGuessEquiv copies u x use).sum_comp (fun w => term w.val)).symm
  · simp [hp]

end Packing.BottomRepeat

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)

/-- Every successful private fine tie, fine padding check or physical grid padding
check returns the positive sign and no gadget position. -/
theorem wiring_neutral (capFine : ℕ) (f : Factor)
    (hf : f ∈ wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine)
    (bank : ℕ → Bool) (off copy : ℕ) (o : Bool × Option ℕ) (ho : f.observe bank off copy = some o) :
    o = (false,none) := by
  simp only [wiring,List.mem_append,fineTies,List.mem_ofFn,fineZeros,List.mem_map,GridPadding.factors] at hf
  rcases hf with ((⟨k,rfl⟩ | ⟨k,_,rfl⟩) | ⟨k,_,rfl⟩)
  · rw [compareUse_observe] at ho
    split at ho <;> simp_all
  all_goals
    rw [GridPadding.observe_zero] at ho
    split at ho <;> simp_all

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedPlacementBoxes

/-! # Relative one-copy factors in all physically generated site programs

Bottom staging replaces weighted unary tests by relative truth tables and
explicit incidence checks. Paid births use a gadget table, and selector
births have an empty one-copy list. Retention adds only compressed equalities.
These constructors justify leaving all private table bytes in place when
the actual site programs are relocated into the merged cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse Crossing Shortening Shortening.StaticRows Shortening.CombiningStep

/-- Every table in this persistent site uses only factor-relative addresses. -/
def Site.RelativeBoxes (s : Site) : Prop :=
  ∀ fs ∈ s.boxes, ∀ f ∈ fs, ∀ off, f.shift off = f

/-- Relative stored factors supply the relocation law for every visited copy and local entry. -/
theorem Site.RelativeBoxes.reachable {s : Site} (h : s.RelativeBoxes) (off : ℕ) :
    ∀ o ∈ s.directory.occurrences, o.factor.shift off = o.factor := by
  intro o ho
  obtain ⟨r,_,hread⟩ := List.mem_flatMap.mp ho
  cases r with
  | box id base copies stride =>
    change o ∈ (List.range copies).flatMap (fun i => (s.boxes.getD id []).map
      (fun f => (⟨f,base+i*stride,i⟩ : Occurrence))) at hread
    obtain ⟨_,_,hin⟩ := List.mem_flatMap.mp hread
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hin
    by_cases hi : id < s.boxes.length
    · rw [List.getD_eq_getElem s.boxes [] hi] at hf
      exact h _ (List.getElem_mem hi) f hf off
    · rw [List.getD_eq_default s.boxes [] (Nat.le_of_not_gt hi)] at hf
      cases hf
  | _ => cases hread

/-- Moving an existing site through another cut layer reuses its original relative factors. -/
theorem Site.RelativeBoxes.retain {s : Site} (h : s.RelativeBoxes) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).RelativeBoxes := h

/-- The sparse birth constructors preserve the relative-address property across each selected round. -/
theorem roundSites_relative {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm) (binName : S → ℕ) (position : e.Entry → ℕ)
    {ns ne np : ℕ} (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice) (rel : ∀ v, (old v).RelativeBoxes)
    (v : (output e p bin perm positive first q).layout.Site) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts v).RelativeBoxes := by
  change SiteShape e p S at v
  rcases v with v|⟨a,(_|t|⟨i,v⟩)⟩
  · exact rel v
  · intro fs hf; cases hf
  · intro fs hf; cases hf
  · intro fs hf f hmem off
    change fs ∈ [[PaidBox.tableFactor e position i v]] at hf
    obtain rfl := List.mem_singleton.mp hf
    obtain rfl := List.mem_singleton.mp hmem
    rfl

end Packing.Inherited

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

/-- Every bottom birth uses only relative factor tables after staging all weighted sources. -/
theorem born_relative (copies capFine capReport : ℕ) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport).RelativeBoxes := by
  intro fs hfs f hf off
  obtain rfl := List.mem_singleton.mp hfs
  exact stored_shift N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
    rules capFine capReport off f hf

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSiteTagRead

/-! # Pointwise sparse observations of a tagged site, with its original choices fixed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site

open Diagonal.CellEntries
open scoped Classical

variable {Param Gadget : Type*}

/-- The actual observation fiber for one fixed input and the original
private choices belonging to this site. A successful occurrence of a zero
field scalar remains a passing tag with its true matrix identifier. -/
structure TagRead (site : Site) (input : Fin site.incoming → Bool)
    (compatible : (Fin site.work → Bool) → Prop) (tag : Entry Param Gadget) (number : Gadget ↪ ℕ) where
  /-- Canonical original choices followed by all forced staging bits. -/
  work : Fin site.work → Bool
  /-- Actual ordered observations of the sparse private program. -/
  observations : List (Bool × Option ℕ)
  /-- The selected work contains the prescribed independent private choices. -/
  chosen : compatible work
  /-- Passing is exactly this work vector and the nonzero tagged entry. -/
  read : ∀ g os, compatible g → (site.observe (bits g input) = some os ↔
    tag ≠ 0 ∧ g = work ∧ os = observations)
  /-- Native scalar-ID counts agree at every position, before specialization. -/
  count : tag ≠ 0 → ∀ g, (observations.filterMap Prod.snd).count (number g) = (counters tag).2 g

variable {site current : Site} {tag : Entry Param Gadget} {number : Gadget ↪ ℕ}
    {compatible : (Fin site.work → Bool) → Prop}

/-- Compare original private choices in the offset-zero birth region of
a retained site. -/
def Retention.original (r : site.Retention current) (w : Fin current.work → Bool) : Fin site.work → Bool :=
  fun i => w (i.castLE r.work_le)

/-- Appending the actual forced inputs preserves the complete tagged
observation fiber, including its order and each selected scalar count. -/
def TagRead.retained (r : site.Retention current) (loc : site.Local) (input : Fin current.incoming → Bool)
    (h : TagRead site (r.readInput input) compatible tag number) :
    TagRead current input (fun g => compatible (r.original g)) tag number where
  work := r.complete input h.work
  observations := h.observations
  chosen := by
    have old : r.original (r.complete input h.work) = h.work :=
      funext fun j => r.complete_prefix input h.work j
    exact old.symm ▸ h.chosen
  read g os hg := by
    rw [r.observe_iff loc input os g]
    constructor
    · rintro ⟨v,seen,hv⟩
      have old : r.original g = v := by
        rw [←hv]
        exact funext fun j => r.complete_prefix input v j
      obtain ⟨pass,eq,report⟩ := (h.read v os (old ▸ hg)).mp seen
      exact ⟨pass,hv.symm.trans (congrArg (r.complete input) eq),report⟩
    · rintro ⟨pass,rfl,rfl⟩
      exact ⟨h.work,(h.read _ _ h.chosen).mpr ⟨pass,rfl,rfl⟩,rfl⟩
  count := h.count

/-- A passing prescribed birth tag has exactly one compatible successful
work vector, even if many other independent bottom witnesses pass. -/
theorem TagRead.unique {input : Fin site.incoming → Bool} (h : TagRead site input compatible tag number)
    (passed : tag ≠ 0) : ∃! g, compatible g ∧ ∃ os, site.observe (bits g input) = some os := by
  refine ⟨h.work,⟨h.chosen,h.observations,(h.read _ _ h.chosen).mpr ⟨passed,rfl,rfl⟩⟩,?_⟩
  rintro g ⟨hg,os,seen⟩
  exact ((h.read g os hg).mp seen).2.1

end Packing.Inherited.Site

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReportOrder

/-! # The native report row order is the filtered list of global cell numbers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

variable (l : Layout) (mem : ℕ → ℕ)

/-- At each global cursor the compact rows already filled are exactly the
owned cells below that cursor, in increasing order. -/
theorem globalCell_prefix (c : ℕ) (hc : c ≤ l.cells) :
    (List.ofFn fun i : Fin (l.before mem c) => globalCell l mem i.val) =
      (List.range c).filter fun a => decide (l.owner mem a=l.team) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    have before := ih (Nat.le_of_succ_le hc)
    rw [List.range_succ,List.filter_append]
    by_cases owned : l.owner mem c=l.team
    · have extend : l.before mem (c+1)=l.before mem c+1 := by simp only [Layout.before,ite_eq_left owned]
      simp only [extend,List.ofFn_succ',Fin.val_cast,Fin.val_castSucc,Fin.val_last,List.concat_eq_append]
      rw [before,global_at l mem hc owned]
      simp [owned]
    · simp [Layout.before,owned,before]

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFreeReceived

/-! # Used grouped inputs in the returning transmission memories

The directory supplies a cell and base for each original team and tile.
Reading that cell's final physical memory at the selected lane recovers
the programmed literal or the chosen substituted index of the route.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing TeamContraction RoutingISA RoutingISA.Transmission RoutingISA.Pins
open VPVNP.BurstRAM
open scoped Classical

variable {R r t pins link inner n w V g : ℕ} {Edge : Type} {G : Wiring R r t pins link inner n Edge}
    {inputPin : Fin pins → Bool} {ext : Exterior R r link → Bool} {wire : Routing.WireLayout (R+1) r link}
    {entries desc : ℕ} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {ib hb sb : Fin (R+1) → ℕ}

local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "D" => freeDirectory R r (G.program.length+t) link V g entries desc
local notation "Delivery" => ReturnedDelivery G inputPin ext wire D pp lp owner origin stride H PL

/-- The grouped input read from the actual receiver of this original team's
tile. Its base slot is the location populated by the live directory. -/
def receivedWord (lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (origin stride : ℕ)
    (H : Fin (R+1) → TeamHistory w) (a : FreeBlock R V) (j : Fin g) : Word w :=
  let dst := lp (a.1.val*V+a.2.val)
  (H (owner dst.1)).history.val.2.2 (origin+dst.1*stride+dst.2+j.val)

/-- Grouped Boolean ports as observed in the returned consumer memories.
Only the genuine literal and pin coordinates have prescribed contents. -/
def receivedBank (lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (origin stride : ℕ)
    (H : Fin (R+1) → TeamHistory w) : Ports (fun _ : FreeBlock R V => g) :=
  fun a j => decide ((receivedWord lp owner origin stride H a j).val = 1)

private theorem word_at_field (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)
    (u : Fin (R+1)) (p : Fin r) (f : Fin 2) (j : Fin (G.program.length+t)) :
    let a := freeLane hg room (fromField u p f j)
    let x := freeFieldOrdinal p f j R link
    let dst := lp (u.val*V+x/g)
    receivedWord lp owner origin stride H a.1 a.2 =
      (H (owner dst.1)).history.val.2.2 (origin+dst.1*stride+dst.2+x%g) := by
  obtain ⟨hu,hs,hl⟩ := freeLane_field hg room u p f j
  dsimp only
  unfold receivedWord
  rw [hu,hs,hl]

private theorem substitute_word (i : Fin pins → Bool) (u : Fin (R+1)) (x : ℕ) :
    (if (PL u).active x then Fin.ofNat (2^w) (extendGuess i x).toNat else 0) =
      Fin.ofNat _ (liveBit u i x).toNat := by
  by_cases h : u = 0
  · subst u
    by_cases hx : x < pins <;> simp [Layout.active,Wiring.pinLayout,extendGuess,liveBit,hx]
  · have hu : u.val ≠ 0 := fun hu => h (Fin.ext hu)
    simp [Layout.active,Wiring.pinLayout,hu,h,liveBit]

/-- A returning native route delivers every used group coordinate, in the
actual machine-word encoding, for both programmed literals and prepared
substitution bits. The external live pin of the calling team may differ
from the index being substituted into the parse family. -/
theorem received_free_word (delivery : Delivery) (hg : 0 < g)
    (room : r*(2*(G.program.length+t)+R*link) ≤ V*g) (i : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (PL u) (extendGuess i) (H u).initial)
    (z : FreePort R r (G.program.length+t)) :
    let a := freeLane hg room z
    receivedWord lp owner origin stride H a.1 a.2 = Fin.ofNat _ (freeBits G i z).toNat := by
  rcases z with ⟨u,p,j | j⟩
  · let observe (x : ℕ) : Word w :=
      let dst := lp (u.val*V+x/g)
      (H (owner dst.1)).history.val.2.2 (origin+dst.1*stride+dst.2+x%g)
    have obs := word_at_field (lp := lp) (H := H) (owner := owner) (origin := origin)
      (stride := stride) hg room u p 0 j
    have pos : freeFieldOrdinal p 0 j R link = p.val*(D).stride+j.val := by
      simp [freeFieldOrdinal,freeDirectory,Packing.Directory.Layout.stride]
    have result := delivery.live_literal hg (by change 0 < 2; decide) u u rfl p j
    exact (obs.trans (congrArg observe pos)).trans (result.trans (by
      change TeamTapeInputEmit.headerWord w (G.program ++ List.ofFn (G.literal u p)) j.val = _
      simp [TeamTapeInputEmit.headerWord,freeBits]))
  · let observe (x : ℕ) : Word w :=
      let dst := lp (u.val*V+x/g)
      (H (owner dst.1)).history.val.2.2 (origin+dst.1*stride+dst.2+x%g)
    have obs := word_at_field (lp := lp) (H := H) (owner := owner) (origin := origin)
      (stride := stride) hg room u p 1 j
    have pos : freeFieldOrdinal p 1 j R link =
        p.val*(D).stride+((D).literal+((D).teams-1)*(D).link)+j.val := by
      simp [freeFieldOrdinal,freeDirectory,Packing.Directory.Layout.stride]
    have result := delivery.live_substitute hg (by change 1 < 2; decide) u u rfl p j (extendGuess i) (subst u)
    have field : (finProdFinEquiv (p,j)).val = p.val*(D).literal+j.val := by
      change j.val+(G.program.length+t)*p.val = p.val*(G.program.length+t)+j.val
      ac_rfl
    refine (obs.trans (congrArg observe pos)).trans (result.trans ?_)
    simp only [freeBits,field]
    exact substitute_word (G := G) (ib := ib) (hb := hb) (sb := sb) i u _

/-- Reading a genuine used lane as a Boolean recovers the original raw
substitution, including inputs outside the residue box. -/
theorem received_raw_bank (delivery : Delivery) (hg : 0 < g)
    (room : r*(2*(G.program.length+t)+R*link) ≤ V*g) (bits : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (PL u) (extendGuess bits) (H u).initial)
    (z : FreePort R r (G.program.length+t)) :
    let a := freeLane hg room z
    receivedBank lp owner origin stride H a.1 a.2 = freeBits G bits z := by
  have read := received_free_word delivery hg room bits subst z
  change decide ((receivedWord lp owner origin stride H (freeLane hg room z).1 (freeLane hg room z).2).val = 1) = _
  rw [read]
  have lim : 1 < 2^w := Nat.one_lt_pow delivery.word.ne' (by decide)
  cases freeBits G bits z <;> simp [Nat.mod_eq_of_lt lim]

/-- The free-bank premise of the numbered tensor expansion follows from the
native transmission memories for any successfully decoded canonical pin. -/
theorem received_free_bank {I : Type*} (codec : PinCodec I pins) (delivery : Delivery)
    (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)
    {bits : Fin pins → Bool} {i : I} (decoded : codec.decode bits = some i)
    (subst : ∀ u, SubstitutionAt (PL u) (extendGuess bits) (H u).initial)
    (z : FreePort R r (G.program.length+t)) :
    let a := freeLane hg room z
    receivedBank lp owner origin stride H a.1 a.2 = freeBits G (codec.encode i) z := by
  rw [← (codec.decode_eq_some bits i).mp decoded]
  exact received_raw_bank delivery hg room bits subst z

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalLeadPacketPinBounds

/-! # The chosen reference packet and both real pin arrays on any substituted tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueIndex DiagonalResidueRAM VPVNP VPVNP.BurstRAM
open TeamContraction ProcessorSlots RoutingISA RoutingISA.Pins
open scoped Classical

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {e : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField e aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pin pc reg routines a link n ec : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally w pin)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
    (S : SiteData R r reg 32 w a) (fit : fitsWith physical reg 32 r w a R link n ec)
    (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word w)
    (L : Routing.WireLayout (R+1) r link)
local notation "bits" => (pairedTableParameters (k+1) s+2)*pin
local notation "query" => Board.Physical (pairedTableParameters (k+1) s) pin tally (e.Entry ⊕ ι)

/-- On the actual shared-header wiring the reader's physical stride, complete input
rectangle, two disjoint pin copies, and dense payload all fit the same startup
reservation. This holds after substituting arbitrary site literals and reader addresses. -/
theorem ChosenReader.chosen_packet_pin_bounds (u : Fin (R+1)) (header : 0 < L.header)
    (copies : reader.packetBitCount ≤ r) :
    let A := reader.startupArenaWith (n:=n) (reg:=reg) physical a link L.header
    let place := fun v : Fin (R+1) => ReaderPlacement.inArena A (valuation v) (entry v) (totals v) (extension v)
    let packet := reader.packetAt (place u)
    let G := wiringWith physical P S bits link n ec fit
    let pins := G.pinLayout u A.ibase A.hbase (A.dense+packet.offset)
    A.next < 2^w → pins.stride < 2^w ∧ pins.count < 2^w ∧ bits ≤ pins.count ∧
      LoopFits w pins ∧ Separated pins ∧ bits ≤ A.count ∧ (6+3*reader.gates+Fintype.card query)*w ≤ A.copied := by
  intro A place packet G pins room
  have ok := reader.arena_fitsWith physical P S fit valuation entry totals extension L u header copies room
  have op := reader.siteOperands_arenaWith physical P S fit valuation entry totals extension L u
  rw [op] at ok
  have loop : LoopFits w pins := ok.2.2.2.2.1
  have index : bits ≤ pins.count := ok.2.2.2.2.2.2
  have teamFit := L.three
  let pair : Routing.Block (R+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have block : L.header ≤ r*link := by have load := L.fits pair; omega
  have procs : 0 < r := Nat.pos_of_mul_pos_right (header.trans_le block)
  have stride : pins.stride = A.stride := by
    change A.literal+(A.teams-1)*A.link+A.literal=2*A.literal+(A.teams-1)*A.link
    omega
  have occupied : pins.processors*pins.stride=A.frame := by rw [stride]; rfl
  have before : A.frame ≤ A.ibase := by unfold StartupArena.ibase StartupArena.broadcastBase StartupArena.dense; omega
  have count : pins.count=A.count := rfl
  have tail : A.hbase=A.ibase+A.count := rfl
  have nextAddr : A.next=A.hbase+A.count := rfl
  have strFits : pins.stride ≤ A.frame := occupied ▸ Nat.le_mul_of_pos_left _ procs
  have diff := Separated.of_intervals pins
    (show pins.processors*pins.stride ≤ A.ibase from occupied ▸ before)
    (show pins.processors*pins.stride ≤ A.hbase from occupied ▸ before.trans (Nat.le_add_right _ _))
    (Or.inl (show A.ibase+pins.count ≤ A.hbase from count ▸ le_rfl))
  have len : packet.entry.length=6+3*reader.gates+Fintype.card query := payload_length ..
  have copy : packet.entry.length*w ≤ packet.bits.length := by
    calc
      packet.entry.length*w ≤ (packet.entry.length+81)*w := Nat.mul_le_mul_right w (Nat.le_add_right ..)
      _ = packet.offset := Nat.mul_comm ..
      _ ≤ packet.offset+bits := Nat.le_add_right ..
      _ = packet.bits.length := packet.bits_length.symm
  rw [reader.packetAt_length] at copy
  exact ⟨by omega,by omega,index,loop,diff,count ▸ index,len ▸ copy⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end
