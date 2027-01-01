module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0359
public import OAI.Computability.BorderVNP.PlaneProof.S0407B
public import OAI.Computability.BorderVNP.PlaneProof.S0368
public import OAI.Computability.BorderVNP.PlaneProof.S0375
public import OAI.Computability.BorderVNP.PlaneProof.S0376
public import OAI.Computability.BorderVNP.PlaneProof.S0342
public import OAI.Computability.BorderVNP.PlaneProof.S0293

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkPrepFrame

/-! # Compiling the subdivision's two width columns for a whole tuple of children -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords.Prep

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicEndpoints
open PackedHistoryCircuit Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork
open CellAddressCircuit CellAddressViews
open scoped Classical

variable {s : Shape} {V E w n : ℕ} (extra : ℕ) (hv : V = (s.subdivide extra).sites)
variable {σ B : Type} [Fintype σ]
variable (previous : Fin s.sites × Fin w → σ) (endpoint : Inputs B V E w w → σ)
variable (p : Ports n) (fit : V ≤ 2^w)

/-- Alias each original full extent, and introduce the shared zero for the inserted and
reserved sites. Transport the result to the stage's scheduled site rectangle. -/
noncomputable def workTable : Frame (σ ⊕ Bool) (Fin V × Fin w) :=
  (subdivision extra (Frame.initial (Sum.inl ∘ previous))).select fun z => (Fin.cast hv z.1,z.2)

private abbrev fields := TerminalCells.endpointFields fit endpoint p.host p.width

/-- One physical child's work and full extent. The width adder takes its incidence
area from the actual newly subdivided endpoint directory. -/
noncomputable def cell : Frame σ (Fin V × Bool × Fin w) :=
  (exists_directory (fields endpoint p fit) (workTable extra hv previous)).choose.subst (constants σ)

/-- Complete row cost, including the virtual endpoint sort and the row additions. -/
noncomputable def charge (V E n w : ℕ) :=
  6 + gateBound V E n V w w w + labelBound V E n w w +
    Fintype.card (View V E n V)*w*(60*w+16) + V*3*(100*(w+1)^2)

theorem cell_size : (cell extra hv previous endpoint p fit).size ≤ charge V E n w := by
  have hwork := subdivision_size extra (Frame.initial (Sum.inl ∘ previous : _ → σ ⊕ Bool))
  have hs := (exists_directory (fields endpoint p fit) (workTable extra hv previous)).choose_spec.1
  have hg := Views.frame_size (fields endpoint p fit)
  have hc := constants_size σ
  simp only [Frame.initial_size,zero_add] at hwork
  have h₀ : (workTable extra hv previous).size ≤ 1 := hwork
  simp only [cell,Frame.subst_size,charge]
  exact (Nat.add_le_add hc hs).trans (by omega)

variable {D : ℕ} {Q : Type} [Fintype Q] {bits : Q → ℕ} (N : Network D Q bits)
variable (sites : N.Site ↪ Fin V) (edges : N.Edge ↪ Fin E) (dummy : Fin E → N.Site) (ports : Q ↪ Fin n)
variable (x : σ → Bool) (programs : Site.Programs N)

/-- Reading the two generated rows at a named site gives the work or the full extent of
the actual installed program. Both words vanish on every vacant row. -/
theorem cell_covers
    (raw : Covers sites (fun v => (programs v).program.work) (workTable extra hv previous) ((constants σ).eval x))
    (ready : Represents N sites edges dummy (x ∘ endpoint)) (portOK : p.Reads N sites ports)
    (width : ∀ r, p.width r < 2^w) (room : ∀ v, (programs v).program.size < 2^w) (b : Bool) :
    Covers sites (fun v => if b then (programs v).program.size else (programs v).program.work)
      (column (cell extra hv previous endpoint p fit) b) x := by
  let fld := fields endpoint p fit
  let wrk := workTable extra hv previous
  let y := (constants σ).eval x
  have rep := TerminalCells.named_endpoints fit endpoint p.host p.width N sites edges dummy ports x ready
    portOK.attach portOK.size width portOK.hole
  have ⟨_,hw,he⟩ := (exists_directory fld wrk).choose_spec
  have res := directory_covers fld wrk N sites edges ports rep (fun v => (programs v).program)
    (fun v => (programs v).size) raw room (exists_directory fld wrk).choose (hw y) (he y)
  cases b
  · exact res.1.of_bits (fun _ _ => by simp only [cell,column,Frame.select_eval,Frame.subst_eval,fld,wrk])
  · exact res.2.of_bits (fun _ _ => by simp only [cell,column,Frame.select_eval,Frame.subst_eval,fld,wrk])

variable {k : ℕ} {Old : Type} [Fintype Old] [Fintype B]
local notation3 "old" => WithWidths Old s.sites w
local notation3 "geo" => SavedPins B V E w
local notation3 "allPins" => (Fin k × old) ⊕ (Fin k × geo)

variable (g : Frame (Fin k × Old) (Fin k × SavedPins B V E w))

/-- Read only the old extent of this child. Its geometric inputs are handled by the
common pass over the whole tuple. -/
def prevPin (i : Fin k) (z : Fin s.sites × Fin w) : allPins :=
  .inl (i,.inr (z.1,true,z.2))

/-- Newly computed cable pointer/width fields, selected from this child's geometric rows. -/
def endPin (i : Fin k) (z : Inputs B V E w w) : allPins := .inr (i,.inr (.inr z))

private noncomputable abbrev shapePass : Frame (Fin k × old) (Fin k × geo) :=
  g.subst (Frame.initial fun z => (z.1,.inl z.2))

private noncomputable abbrev children := fun i : Fin k => cell extra hv
  (prevPin (Old := Old) (B := B) (V := V) (E := E) i)
  (endPin (s := s) (Old := Old) i) p fit

/-- Evaluate the geometric subdivision just once, then compute both widths independently
on the endpoint table of each physical child. -/
noncomputable def batch : Frame (Fin k × WithWidths Old s.sites w)
    (Fin k × WithWidths (SavedPins B V E w) V w) :=
  let f := (exists_parallelFrames (children (Old := Old) (B := B) (E := E) (k := k) extra hv p fit)).choose
  (f.withInput.select (fun z => match z.2 with
    | .inl j => .inl (.inr (z.1,j))
    | .inr a => .inr ⟨z.1,a⟩)).subst (shapePass g).withInput

theorem batch_size : (batch extra hv p fit g).size ≤ g.size + 1 + k*charge V E n w := by
  let f := children (Old := Old) (B := B) (E := E) (k := k) extra hv p fit
  have h := (exists_parallelFrames f).choose_spec.1
  have each (i : Fin k) : (f i).size ≤ charge V E n w := cell_size ..
  have total : ∑ i, (f i).size ≤ k*charge V E n w := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  change ((exists_parallelFrames f).choose.withInput.select _ |>.subst (shapePass g).withInput).size ≤ _
  simp only [shapePass,Frame.subst_size,Frame.withInput_size,Frame.select_size,Frame.initial_size,zero_add]
  omega

variable (x' : Fin k × WithWidths Old s.sites w → Bool)

/-- The geometric assignment of each child in the augmented pre-frame. -/
theorem batch_geo (i : Fin k) (j : geo) : (batch extra hv p fit g).eval x' (i,.inl j) =
    g.eval (fun z => x' (z.1,.inl z.2)) (i,j) := by
  have eq : (Frame.initial (fun z : Fin k × Old => (z.1,Sum.inl z.2))).eval x' =
      fun z => x' (z.1,.inl z.2) := by funext z; exact Frame.initial_eval ..
  simp [batch,shapePass,Frame.subst_eval,eq]

/-- Each width pin belongs to the child whose incidence pass was evaluated on these
exact geometric outputs. -/
theorem batch_width (i : Fin k) (b : Bool) (r : Fin V) (j : Fin w) :
    (batch extra hv p fit g).eval x' (i,.inr (r,b,j)) =
      (cell extra hv (prevPin i) (endPin i) p fit).eval
        (Sum.elim x' (g.eval (fun z => x' (z.1,.inl z.2)))) (r,b,j) := by
  let f := children (Old := Old) (B := B) (E := E) (k := k) extra hv p fit
  let full := Sum.elim x' (g.eval (fun z => x' (z.1,.inl z.2)))
  have geom : (Frame.initial (fun z : Fin k × Old => (z.1,Sum.inl z.2))).eval x' =
      fun z => x' (z.1,.inl z.2) := by funext z; exact Frame.initial_eval ..
  have eq : (shapePass g).withInput.eval x' = full := by
    funext z
    cases z with
    | inl z => simp [full]
    | inr z => simp [full,shapePass,Frame.subst_eval,geom]
  have h := (exists_parallelFrames f).choose_spec.2 full i (r,b,j)
  simpa only [batch,Frame.subst_eval,Frame.select_eval,Frame.withInput_eval_inr,eq] using h

end Packing.Inherited.WorkWords.Prep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenLayerCost

/-! # Sparse gate budget of the retained interval tape

The two virtual incidence scans, two shared prefix reads, all interval commands and
the successor-key lookup have linear cost in the sewn rectangle times a cubic polynomial
in the largest word and sorting depth. The shared clip pass is charged separately.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.LayerRows

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals CellAddressCircuit CellAddressViews
open PackedHistogram VPVNP.VerifierNetwork
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0293 (sort_poly padded)

variable {s old np C d k w R W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s old np C d k w σ)

private theorem addressBound_cubic (rows : 1+CellAddressCircuit.count s old np C ≤ R)
    (widths : d ≤ W ∧ k ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    2+gateBound s old np C d k w+labelBound s old np d k+Fintype.card (View s old np C)*w*(60*k+16) ≤
      3200*R*(W+1)^3 := by
  obtain ⟨hd,hk,hw,hl⟩ := widths
  let unit := R*(W+1)^3
  have ar : 1+((old+C)+(s+C))+(((old+old)+np)+C) ≤ R := by simpa [CellAddressCircuit.count,Nat.add_assoc] using rows
  have hr : 0 < R := by omega
  have hu : 0 < unit := Nat.mul_pos hr (by positivity)
  have logBound (x : ℕ) (hx : x ≤ R) := (Nat.clog_mono_right 2 hx).trans hl
  have label : labelBound s old np d k ≤ 1000*unit := by
    change lookupCost s (old+old+np) d k ≤ _
    apply (lookupCost_cubic _ _ _ _ W (logBound _ (by omega)) hd hk).trans
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 (by omega : s+(old+old+np)+1 ≤ R))).trans_eq (by ring)
  have cap : CellAddressCircuit.count s old np C ≤ R := by omega
  have part := Nat.mul_le_mul (padded cap hr) (sort_poly hk hw (logBound _ cap))
  rw [show 2*R*(500*(W+1)^3) = 1000*unit by dsimp [unit]; ring] at part
  have gate : gateBound s old np C d k w ≤ 2001*unit := by dsimp only [gateBound]; omega
  have per : w*(60*k+16) ≤ 100*(W+1)^3 := by
    calc _ ≤ W*(60*W+16) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have tail := Nat.mul_le_mul (show old+old+np+(s+3*C) ≤ R by omega) per
  rw [show R*(100*(W+1)^3) = 100*unit by dsimp [unit]; ring] at tail
  simp only [View,End,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  rw [Nat.mul_assoc (old+old+np+(s+3*C)),Nat.mul_assoc 3200 R]
  omega

private theorem view_cubic (rows : 1+CellAddressCircuit.count s old np s ≤ R) (widths : d ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    (Views.frame F).size ≤ 3200*R*(W+1)^3 :=
  (Views.frame_size F).trans (addressBound_cubic rows ⟨widths.1,widths.1,widths.2⟩)

/-- A physical cell allocation scan fits the same cubic word budget as a virtual-site scan. -/
theorem cellView_cubic (rows : 1+CellAddressCircuit.count s old np C ≤ R)
    (widths : d ≤ W ∧ k ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    (CellAddressViews.frame F).size ≤ 3200*R*(W+1)^3 := by
  have bound := addressBound_cubic rows widths
  exact (CellAddressViews.frame_size F).trans (by omega)

private theorem prefix_size (col : Fin s → Fin w → σ) :
    (Layer.prefixFrame F col).size ≤ lookupCost s (old+old+np) d w := by
  have h := queries_size (layout (Fin s) (End old np)) (fun i => fixed (σ := σ) (F.sites i))
    (fun i j => .input (col i j)) (fun r j => .input (F.ptr r j))
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [Layer.prefixFrame,PackedLookup.lookup,lookupCost,End,Fintype.card_sum,Fintype.card_fin,Nat.mul_one] using h

variable {D m seeds C' d' k' : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable (newF : Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (work extent : Fin s → Fin w → σ)
local notation3 "V" => siteCapacity e s seeds
local notation3 "E" => edgeCapacity e old seeds
local notation3 "Q" => Fintype.card (Layer.Row old D np)

/-- Each of the sorting and lookup rectangles is bounded by the actual sewn sparse dimensions.
This includes every clipped interval row and every port even when its word width is zero. -/
theorem volume (ports : np ≤ s) :
    1+CellAddressCircuit.count s old np s+CellAddressCircuit.count V E np V+Q ≤ 12*(V+E+1) := by
  have hs : s ≤ V := Nat.le_add_right _ _
  have he : old ≤ E := by
    rw [edgeCapacity_eq]
    exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3*(2*D+1))).trans (Nat.le_add_right _ _)
  have band : 2*(2*D+1)*old ≤ E := by
    rw [edgeCapacity_eq]
    nlinarith only [Nat.zero_le ((2*D+1)*old),Nat.zero_le (Fintype.card (TemplateEdge e)*seeds)]
  have q : Q ≤ E+s := by
    simp only [Layer.Row,Band,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_bool,Fintype.card_fin]
    nlinarith only [band,ports]
  unfold CellAddressCircuit.count
  omega

/-- Complete gate bound for the physical retained commands, including translation to the
successor's actual keys, linear in the sparse sewn site and edge dimensions. -/
theorem budget_cubic (ports : np ≤ s)
    (widths : d ≤ W ∧ d' ≤ W ∧ w ≤ W ∧ Nat.clog 2 (12*(V+E+1)) ≤ W) :
    budget e F newF cut work extent + lookupCost s Q d d' ≤ cut.size + 20000*(12*(V+E+1))*(W+1)^3 := by
  let R := 12*(V+E+1)
  let unit := R*(W+1)^3
  have hr : 0 < R := by unfold R; positivity
  have hu : 0 < unit := Nat.mul_pos hr (by positivity)
  obtain ⟨hd,hd',hw,hl⟩ := widths
  have vol := volume (old := old) (seeds := seeds) e ports
  change 1+CellAddressCircuit.count s old np s+CellAddressCircuit.count V E np V+Q ≤ R at vol
  have vo := view_cubic F (by omega : 1+CellAddressCircuit.count s old np s ≤ R) ⟨hd,hw,hl⟩
  have vn := view_cubic newF (by omega : 1+CellAddressCircuit.count V E np V ≤ R) ⟨hd',hw,hl⟩
  have big : 1+((old+s)+(s+s))+(((old+old)+np)+s)+CellAddressCircuit.count V E np V+Q ≤ R := by
    simpa only [CellAddressCircuit.count,Nat.add_assoc] using vol
  have bound (a z : ℕ) (cap : s+a+1 ≤ R) (fit : z ≤ W) : lookupCost s a d z ≤ 1000*unit := by
    apply (lookupCost_cubic _ _ _ _ W ((Nat.clog_mono_right 2 (by omega : s+a ≤ R)).trans hl) hd fit).trans
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)).trans_eq (by dsimp [unit]; ring)
  have work' := (prefix_size F work).trans (bound _ _ (by omega) hw)
  have extent' := (prefix_size F extent).trans (bound _ _ (by omega) hw)
  have keys := bound Q d' (by omega) hd'
  have cost (a c : ℕ) (cap : a ≤ c*(W+1)^3) : Q*a ≤ c*unit :=
    (Nat.mul_le_mul (by omega : Q ≤ R) cap).trans_eq (by dsimp [unit]; ring)
  have coord : (1+d+6*w)*(30*d+16) ≤ 500*(W+1)^3 := by
    calc _ ≤ (1+W+6*W)*(30*W+16) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have words : 4500*(w+1)^2 ≤ 4500*(W+1)^3 := by
    apply Nat.mul_le_mul_left
    exact (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2≤3))
  have hc := cost _ _ coord
  have hw' := cost _ _ words
  unfold budget
  rw [Layer.table_size,Nat.mul_assoc Q (1+d+6*w)]
  change _ ≤ cut.size+20000*R*(W+1)^3
  simp only [Nat.mul_assoc 3200 R] at vo vn
  rw [Nat.mul_assoc 20000 R,←show unit = R*(W+1)^3 from rfl]
  omega

end Packing.Inherited.FrozenTape.LayerRows

end BorderVNP
end Computability
end OAI

end
