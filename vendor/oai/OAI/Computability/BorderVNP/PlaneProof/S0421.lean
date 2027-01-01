module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0414
public import OAI.Computability.BorderVNP.PlaneProof.S0400
public import OAI.Computability.BorderVNP.PlaneProof.S0376
public import OAI.Computability.BorderVNP.PlaneProof.S0272
public import OAI.Computability.BorderVNP.PlaneProof.S0359
public import OAI.Computability.BorderVNP.PlaneProof.S0293
public import OAI.Computability.BorderVNP.PlaneProof.S0384
public import OAI.Computability.BorderVNP.PlaneProof.S0341
public import OAI.Computability.BorderVNP.PlaneProof.S0350
public import OAI.Computability.BorderVNP.PlaneProof.S0358
public import OAI.Computability.BorderVNP.PlaneProof.S0132
public import OAI.Computability.BorderVNP.PlaneProof.S0414B
public import OAI.Computability.BorderVNP.PlaneProof.S0393
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part01
public import OAI.Computability.BorderVNP.PlaneProof.S0406B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkPrep

/-! # The work and extent computed at every true leaf of an outer compilation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.PhysicalEpochs Packing.Inherited Packing.Inherited.WorkWords Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

local notation "stagePins" => S.source.StatePins S.last (S.high (offset S start t)) V E w
local notation "outer" => Pins S start shape w
local notation "child" => WithWidths (outer t) (Shape.sites (shape t)) w
local notation "leafPins" => WithWidths (stagePins 0) (V 0) w
local notation3 "leafData" => Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (S.level (offset S start t) 0+1) ⊕ ↥(S.source.catalog 0)

variable (hv : V 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).sites) {n : ℕ} (p : WorkWords.Ports n) (fit : V 0 ≤ 2^w)

/-- The true batched subdivision, with the inherited work and its updated extent at each
scheduled site. The two static port arrays are shared by all children. -/
noncomputable def widthPre : Frame (Fin (fan S) × child) (Fin (fan S) × leafPins) :=
  Prep.batch (s := shape t) (V := V 0) (E := E 0) (w := w) (k := fan S) (Old := outer t)
    (B := leafData) ⌈S.budget/S.radius⌉₊ hv p fit A.pre

theorem widthPre_size : (A.widthPre hv p fit).size ≤ A.pre.size + 1 + fan S*Prep.charge (V 0) (E 0) n w :=
  Prep.batch_size (s := shape t) (V := V 0) (E := E 0) (w := w) (k := fan S) (Old := outer t)
    (B := leafData) ⌈S.budget/S.radius⌉₊ hv p fit A.pre

variable (y : Fin (fan S) → WithWidths (Pins S start shape w t) (shape t).sites w → Bool)

/-- Geometric pins from this common pass are the previously compiled subdivision pins. -/
theorem widthPre_geo (i : Fin (fan S)) (j : stagePins 0) :
    (A.widthPre hv p fit).eval (Function.uncurry y) (i,.inl j) = A.pre.eval (fun z => y z.1 (.inl z.2)) (i,j) :=
  Prep.batch_geo (s := shape t) (V := V 0) (E := E 0) (w := w) (k := fan S) (Old := outer t)
    (B := leafData) ⌈S.budget/S.radius⌉₊ hv p fit A.pre (Function.uncurry y) i j

variable (rows : A.epoch.F.SiteRows)
variable (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
variable (old : ∀ i, Site.Programs (c i).val.pack.layout)
variable (port : WorkWords.Ports (rows.nPort 0))
local notation3 (prettyPrint := false) "a" => (A.epoch.run c).flat

/-- Attached exterior arguments have the same integer site address after the actual
subdivision. Their constant widths and zero padding also carry into its named leaves. -/
theorem widthPre_ports
    (portOK : ∀ i, port.Reads (c i).val.pack.layout (c i).val.rows.site (rows.ports 0))
    (i : Fin (fan S)) :
    port.Reads (a i).val.placed.pack.layout (a i).val.names.sites (rows.ports 0) := by
  have loc (z : Port (fan S) P t) :
      ((a i).val.names.sites ((a i).val.placed.pack.layout.attach z)).val =
        ((c i).val.rows.site ((c i).val.pack.layout.attach z)).val := by
    let atRow (u : Inner S start t V E cap w P bits 0) := (u.val.names.sites (u.val.placed.pack.layout.attach z)).val
    exact (congrArg atRow (congrFun (A.returned c).leaves i)).trans ((A.input c).originalSiteRow i z)
  exact ⟨fun z => ((portOK i).attach z).trans (loc z).symm,(portOK i).size,(portOK i).hole⟩

/-- The complete geometric result on the real named child. -/
theorem widthPre_assigned (geo : ∀ i, y i ∘ Sum.inl = (c i).val.words) (i : Fin (fan S)) :
    (fun j => (A.widthPre hv p fit).eval (Function.uncurry y) (i,.inl j)) = (a i).val.words := by
  have hc : (fun z : Fin (fan S) × outer t => y z.1 (.inl z.2)) = childWords c := by
    funext z
    exact congrFun (geo z.1) z.2
  funext j
  rw [A.widthPre_geo hv p fit y i j,hc]
  exact congrFun (A.epoch.initial c i) j

/-- Physical readback of both augmented pre-frame columns on every child of the actual
compiled epoch. The same bound and same fixed gate program handle all admissible tuples. -/
theorem widthPre_covers (geo : ∀ i, y i ∘ Sum.inl = (c i).val.words)
    (previous : ∀ i, WorkWords.Covers (c i).val.rows.site (fun v => (old i v).program.size) (assignedColumn true) (y i))
    (portOK : ∀ i, port.Reads (c i).val.pack.layout (c i).val.rows.site (rows.ports 0))
    (width : ∀ j, port.width j < 2^w)
    (room : ∀ i v, (A.epoch.installedPrivatePrograms rows c old i v).program.size < 2^w)
    (i : Fin (fan S)) (b : Bool) :
    WorkWords.Covers (a i).val.names.sites
      (fun v => let s := (A.epoch.installedPrivatePrograms rows c old i v).program; if b then s.size else s.work)
      (assignedColumn b) (fun j => (A.widthPre hv port fit).eval (Function.uncurry y) (i,j)) := by
  let g := A.pre.eval (fun z => y z.1 (.inl z.2))
  let x := Sum.elim (Function.uncurry y) g
  let readOld := Prep.prevPin (Old := outer t) (s := shape t) (V := V 0) (E := E 0) (w := w)
    (B := leafData) i
  let ep := Prep.endPin (s := shape t) (Old := outer t) (V := V 0) (E := E 0) (w := w)
    (B := leafData) i
  let prev := Frame.initial (Sum.inl (β := Bool) ∘ readOld)
  let aug := (constants _).eval x
  have oldRead : WorkWords.Covers (c i).val.rows.site (fun v => (old i v).program.size) prev aug :=
    (previous i).of_bits (fun r j => by
      rw [show prev.eval aug (r,j) = aug (.inl (readOld (r,j))) from Frame.initial_eval ..]
      rw [show aug = Sum.elim x id from constants_eval x]
      exact (Frame.initial_eval (fun z : Fin (shape t).sites × Fin w => (Sum.inr (z.1,true,z.2) : child))
        (y i) (r,j)).symm)
  have sub := A.installedWork_covers rows c old i hv prev aug oldRead
  have hc : (fun z : Fin (fan S) × outer t => y z.1 (.inl z.2)) = childWords c := by
    funext z
    exact congrFun (geo z.1) z.2
  have saved : (fun j => g (i,j)) = (a i).val.words := by
    dsimp only [g]
    rw [hc]
    exact A.epoch.initial c i
  let placed := (a i).val.placed
  let dir := (a i).val.names
  have ready : Shortening.PublicEndpoints.Represents placed.pack.layout dir.sites dir.cables dir.dummy (x ∘ ep) := by
    have eq : x ∘ ep = ((a i).val.words ∘ Sum.inr) ∘ Sum.inr := by
      funext j
      exact congrFun saved (.inr (.inr j))
    rw [eq]
    exact (a i).property.reads.geometry.names
  have hp := A.widthPre_ports rows c port portOK i
  have out := Prep.cell_covers ⌈S.budget/S.radius⌉₊ hv readOld ep port fit placed.pack.layout dir.sites dir.cables dir.dummy
    (rows.ports 0) x (A.epoch.installedPrivatePrograms rows c old i) sub ready hp width (room i) b
  apply out.of_bits
  intro r j
  simp only [assignedColumn,Frame.initial_eval,column,Frame.select_eval]
  exact Prep.batch_width (s := shape t) (B := leafData) ⌈S.budget/S.radius⌉₊ hv port fit A.pre
    (Function.uncurry y) i b r j

/-- The actual per-tile bank budget before subdivision pays for the extent of every
new leaf, including the previous tape and all of its new incident wires. -/
theorem widthPre_room {B : ℕ}
    (within : ∀ i, SiteCap (c i).val.route (Subdivision.publicProgramData (old i)) true B)
    (bound : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*B < 2^w) (i : Fin (fan S)) (v) :
    (A.epoch.installedPrivatePrograms rows c old i v).program.size < 2^w := by
  let leaf := A.epoch.view 0 ((A.epoch.run c).flat i)
  let pr := A.epoch.installedPrivatePrograms rows c old i
  let data := Subdivision.publicProgramData pr
  let tile := fun u => productAddress (S.level (offset S start t) 0) (leaf.site u)
  have cap := A.epoch.installedPrivatePrograms_bank_within rows c old true B within i (tile v)
  have loaded := InheritedBank.payload_incoming_le leaf.pack.layout data.prior data.payload v (fun u => tile u = tile v) rfl
  have size : (pr v).program.size ≤ data.payload v+incoming leaf.pack.layout v :=
    Nat.add_le_add (Nat.le_add_right _ _) (pr v).size.le
  exact size.trans_lt ((loaded.trans ((Nat.le_add_left _ 1).trans cap)).trans_lt bound)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkBottomPrep

/-! # Initial work and extent from the grouped seed's emitted endpoints -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords.BottomPrep

open Crossing CellAddressCircuit CellAddressViews BottomRepeat BottomReports
open Shortening.PublicEndpoints PackedHistoryCircuit Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork
open scoped Classical

variable {V E n w : ℕ} {σ Geo Data : Type} [Fintype σ] [Fintype Geo]
    (geom : Frame σ Geo) (read : Inputs Data V E w w → Geo) (ports : Ports n)
    (fits : V ≤ 2^w) (occupied : Fin V → Bool) (copies fine report : ℕ)

private abbrev fields := TerminalCells.endpointFields fits read ports.host ports.width
private noncomputable abbrev work := (exists_extent (fields read ports fits)
  (bottomPad occupied w (copies*(fine+report)))).choose
private noncomputable abbrev widths := (exists_directory (fields read ports fits)
  (work read ports fits occupied copies fine report)).choose

/-- Run the shared geometric seed once, compute the private work slab, and add the current
incidences to obtain the full extent. The original geometric pins are retained in the output. -/
noncomputable def frame : Frame σ (WithWidths Geo V w) :=
  (((widths read ports fits occupied copies fine report).subst (constants Geo)).withInput).subst geom

/-- Cost of both incidence passes and word additions, in addition to the shared seed initializer. -/
theorem frame_size : (frame geom read ports fits occupied copies fine report).size ≤
    geom.size + 2*Prep.charge V E n w := by
  have hs := (exists_directory (fields read ports fits) (work read ports fits occupied copies fine report)).choose_spec.1
  have hw := (exists_extent (fields read ports fits) (bottomPad occupied w (copies*(fine+report)))).choose_spec.1
  have hp := bottomPad_size (σ := Geo ⊕ Bool) (w := w) occupied (copies*(fine+report))
  have he := Views.frame_size (fields read ports fits)
  have hc := constants_size Geo
  change (widths read ports fits occupied copies fine report).size ≤ _ at hs
  change (work read ports fits occupied copies fine report).size ≤ _ at hw
  simp only [frame,Frame.subst_size,Frame.withInput_size,Prep.charge]
  omega

/-- All unaugmented words come from the same original seed initializer. -/
theorem frame_geometry (x : σ → Bool) :
    (frame geom read ports fits occupied copies fine report).eval x ∘ Sum.inl = geom.eval x := by
  funext j
  simp [frame]

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (site : N.Site ↪ Fin V) (edge : N.Edge ↪ Fin E) (dummy : Fin E → N.Site) (port : P ↪ Fin n)
    (boxes : N.Site → List CellSparse.Factor)
local notation3 "birth" v => bornWith N edge port v copies fine (bottomStride (fine+incoming N v) report) (boxes v)

/-- At each occupied row the two actual gate words are the size fields of the executable
repeated box with its own private factors. Both columns evaluate to zero in every hole. -/
theorem frame_covers (x : σ → Bool)
    (ready : Represents (wide N copies) site edge dummy (geom.eval x ∘ read))
    (header : ports.Reads (wide N copies) site port) (width : ∀ j, ports.width j < 2^w)
    (mask : ∀ j, occupied j = true ↔ j ∈ Set.range site)
    (room : ∀ v, (birth v).size < 2^w) (b : Bool) :
    Covers site (fun v => if b then (birth v).size else (birth v).work) (assignedColumn b)
      ((frame geom read ports fits occupied copies fine report).eval x) := by
  let x₀ := geom.eval x
  let y := (constants Geo).eval x₀
  let fld := fields read ports fits
  let wrk := work read ports fits occupied copies fine report
  let both := widths read ports fits occupied copies fine report
  have rep := TerminalCells.named_endpoints fits read ports.host ports.width (wide N copies) site edge dummy port x₀
    ready header.attach header.size width header.hole
  have wr := bottom_covers N occupied fld site edge port copies fine report y rep mask boxes
    (fun v => (Nat.le_add_right _ _).trans_lt (room v))
  have ⟨_,hw,he⟩ := (exists_directory fld wrk).choose_spec
  have h := directory_covers fld wrk (wide N copies) site edge port rep (fun v => birth v)
    (fun _ => rfl) wr room both (hw y) (he y)
  have ev (c : Bool) (i : Fin V) (j : Fin w) :
      (assignedColumn c).eval ((frame geom read ports fits occupied copies fine report).eval x) (i,j) =
        (column both c).eval y (i,j) := by
    simp [assignedColumn,frame,column,both,y,x₀]
  cases b
  · exact h.1.of_bits (ev false)
  · exact h.2.of_bits (ev true)

end Packing.Inherited.WorkWords.BottomPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkPrepCost

/-! # Sparse gate cost of the subdivision's inherited width columns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords.Prep

open Crossing CellAddressCircuit CellAddressViews PackedHistogram
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0293 (sort_poly lookup_poly padded)
open scoped Classical

/-- The two width fields add a linear number of word operations in the sparse site, cable
and port rectangle. The sorter and row additions cost at most a cubic in the word budget. -/
theorem charge_cubic {V E n w R W : ℕ} (rows : 1+CellAddressCircuit.count V E n V ≤ R)
    (width : w ≤ W) (depth : Nat.clog 2 R ≤ W) :
    charge V E n w ≤ 4000*R*(W+1)^3 := by
  let unit := R*(W+1)^3
  have ar : 1+((E+V)+(V+V))+(((E+E)+n)+V) ≤ R := by
    simpa only [CellAddressCircuit.count,Nat.add_assoc] using rows
  have hr : 0<R := by omega
  have hu : 0<unit := Nat.mul_pos hr (by positivity)
  have logBound (x : ℕ) (hx : x ≤ R) := (Nat.clog_mono_right 2 hx).trans depth
  have label : labelBound V E n w w ≤ 1000*unit := by
    have lrows : V+(E+E+n) ≤ R := by omega
    unfold labelBound
    exact (Nat.mul_le_mul (padded lrows hr) (lookup_poly width width (logBound _ lrows))).trans
      (by dsimp [unit]; ring_nf; rfl)
  have cap : CellAddressCircuit.count V E n V ≤ R := by omega
  have sort := Nat.mul_le_mul (padded cap hr) (sort_poly width width (logBound _ cap))
  rw [show 2*R*(500*(W+1)^3) = 1000*unit by dsimp [unit]; ring] at sort
  have gate : gateBound V E n V w w w ≤ 2001*unit := by dsimp only [gateBound]; omega
  have per : w*(60*w+16) ≤ 100*(W+1)^3 := by
    calc _ ≤ W*(60*W+16) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have tail := Nat.mul_le_mul (show E+E+n+(V+3*V) ≤ R by omega) per
  rw [show R*(100*(W+1)^3) = 100*unit by dsimp [unit]; ring] at tail
  have square : (w+1)^2 ≤ (W+1)^3 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2≤3))
  have addition := Nat.mul_le_mul (by omega : V ≤ R) (Nat.mul_le_mul_left 300 square)
  rw [show R*(300*(W+1)^3) = 300*unit by dsimp [unit]; ring] at addition
  simp only [charge,View,End,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  rw [Nat.mul_assoc (E+E+n+(V+3*V)) w,show V*3*(100*(w+1)^2) = V*(300*(w+1)^2) by ring,
    Nat.mul_assoc 4000 R,←show unit = R*(W+1)^3 from rfl]
  omega

end Packing.Inherited.WorkWords.Prep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenFreshCost

/-! # Gate bound of all fresh frozen sections of one physical combining node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Node

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals CellAddressCircuit
open InheritedProfile BankJoint VPVNP.VerifierNetwork PackedDeckScore
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0414 (view_cubic)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0293 (padded)
open scoped Classical

variable {D m s old np n C C' d d' k k' w W : ℕ} [NeZero D] {K : Type*} [Field K]
  (e : PaidIdentity K D m) (first : Fin D × Bool) (hm : 0 < m)
  {A : Type} [Fintype A] (seed : A ↪ Fin n)
  {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (carried : Frame σ (Pins R B d'))
  (F : Fields s old np C d k w σ) (newF : Fields (siteCapacity e s n) (edgeCapacity e old n) np C' d' k' w σ)
  (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (counts : Frame σ (A × Option (Fin e.count) × Fin w))
  (work extent : Fin s → Fin w → σ) (occupied : Fin old → σ) (ports : Fin np → Bool)
  (successor : Fin (edgeCapacity e old n) → σ)

local notation3 "V" => siteCapacity e s n
local notation3 "E" => edgeCapacity e old n
local notation3 "hooks" => InheritedHook.Row old D
local notation3 "targets" => A × (Fin D × Bool)
local notation3 "ops" => adjustNodes e + BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first

omit [NeZero D] in
/-- The fixed coefficient of the fresh gate cost, independent of the
geometric arrays and the supplied histogram. -/
noncomputable def freshCoefficient := 400000+mainRows e first+100*(ops+InheritedHook.nodes e)

include seed in
/-- Both seed emitters, with every immutable owner bit, physical incidence scan and
terminal query. Their cost is linear in the true sewn row count times a cubic word cost. -/
theorem fresh_cubic (hp : np ≤ s)
    (widths : d' ≤ W ∧ w ≤ W ∧ Nat.clog 2 (12*(V+E+1)) ≤ W) :
    (Fintype.card (Birth.Row e first A)*(1+d') + (counts.size+(Views.frame newF).size+6+
      Fintype.card A*(ops*(100*(w+1)^2)))) +
      (counts.size+queryCost (batchBits targets hooks) d' w+
        cut.size+(Views.frame newF).size+1+Fintype.card hooks*(InheritedHook.nodes e*(100*(w+1)^2))) ≤
    2*counts.size+cut.size+freshCoefficient e first*(V+E+1)*(W+1)^3 := by
  let vol := V+E+1
  let unit := vol*(W+1)^3
  have uv : 0 < vol := Nat.succ_pos _
  have uu : 0 < unit := Nat.mul_pos uv (by positivity)
  have geom := LayerRows.volume (s := s) (old := old) (np := np) (seeds := n) e hp
  have view := view_cubic (R := 12*vol) (W := W) newF (by omega) ⟨widths.1,widths.2.1,widths.2.2⟩
  have nA : Fintype.card A ≤ n := by simpa using Fintype.card_le_of_injective seed seed.injective
  have nt : 1 ≤ Fintype.card (TemplateSite e) := Fintype.card_pos
  have ts : D*2 ≤ Fintype.card (TemplateSite e) := by simp only [TemplateSite,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; omega
  have seeds : Fintype.card A ≤ vol := nA.trans ((Nat.le_mul_of_pos_right n nt).trans (by dsimp [vol,siteCapacity]; omega))
  have target : Fintype.card targets ≤ V := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    exact (Nat.mul_le_mul nA ts).trans (Nat.le_add_left _ _)
  have hook : Fintype.card hooks ≤ E := by
    simp only [InheritedHook.Row,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,edgeCapacity_eq]
    nlinarith only [Nat.zero_le (D*old),Nat.zero_le old,Nat.zero_le (Fintype.card (TemplateEdge e)*n)]
  have qsum : Fintype.card targets + Fintype.card hooks ≤ vol := by dsimp [vol]; omega
  let b := batchBits targets hooks
  have hb : b ≤ W := (Nat.clog_mono_right 2 (qsum.trans (by omega : vol ≤ 12*vol))).trans widths.2.2
  have pow : 2^b ≤ 2*vol := padded qsum uv
  have range : b+d'+w+1 ≤ 3*(W+1) := by omega
  have query : queryCost b d' w ≤ 8100*unit := by
    apply (queryCost_le b d' w).trans
    exact (Nat.mul_le_mul pow (Nat.mul_le_mul_left 150 (Nat.pow_le_pow_left range 3))).trans_eq (by dsimp [unit]; ring)
  have cube : (w+1)^2 ≤ (W+1)^3 :=
    (Nat.pow_le_pow_left (Nat.succ_le_succ widths.2.1) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2≤3))
  have codeword : 1+d' ≤ (W+1)^3 :=
    (show 1+d' ≤ W+1 by omega).trans (by exact Nat.le_self_pow (by decide) _)
  have cap (N c : ℕ) (hN : N ≤ vol) : N*(c*(100*(w+1)^2)) ≤ (100*c)*unit := by
    exact (Nat.mul_le_mul hN (Nat.mul_le_mul_left c (Nat.mul_le_mul_left 100 cube))).trans_eq (by dsimp [unit]; ring)
  have owner : Fintype.card (Birth.Row e first A)*(1+d') ≤ mainRows e first*unit := by
    rw [main_card]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ seeds) codeword).trans_eq (by dsimp [unit]; ring)
  have hookCost := cap _ (InheritedHook.nodes e) (hook.trans (by dsimp [vol]; omega))
  have mainCost := cap _ ops seeds
  have hview : (Views.frame newF).size ≤ 38400*unit := view.trans_eq (by dsimp [unit]; ring)
  have scaled : freshCoefficient e first*vol*(W+1)^3 =
      400000*unit+mainRows e first*unit+(100*ops)*unit+(100*InheritedHook.nodes e)*unit := by
    unfold freshCoefficient
    dsimp only [unit]
    ring
  change _ ≤ 2*counts.size+cut.size+freshCoefficient e first*vol*(W+1)^3
  rw [scaled]
  change queryCost (batchBits targets hooks) d' w ≤ 8100*unit at query
  omega

end Packing.Inherited.FrozenTape.Node

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSelectedHistoryBoxRoster

/-! # The padded box roster on the selected schedule

Starting from the initial factor tables, each epoch extends the site array
with relay slots and appends the scheduled template rectangles. Every private
history of the selected machine realizes this array at its physical site rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited PublicCapacity EnrichedOuter CellSparse Diagonal.ExternalSew
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) (start : ℕ) (number : e.Entry → ℕ)
    (initialRoster : Fin (boundaryShape S start 0).sites → List (List Factor))

/-- Fixed table bodies on the full outer site rectangle, including every unused slot. -/
noncomputable def historyRoster : (t : ℕ) → Fin (boundaryShape S start t).sites → List (List Factor)
  | 0 => initialRoster
  | t+1 => BoxRoster.steps (b := S.rounds) (k := S.fanIn) (V := fun j => (before S start t j).sites)
      e number (fun i => seedCount S start t i.val) (fun _ => rfl)
      (BoxRoster.subdivided (s := boundaryShape S start t) (interiors S)
        (historyRoster t)) S.rounds

omit [NeZero D] in
private theorem steps_congr {b k : ℕ} {V : ℕ → ℕ} {n₁ n₂ : Fin b → ℕ} (h : n₁ = n₂)
    (r₁ : ∀ i, V (i.val+1) = StaticRows.siteCapacity e (k*V i.val) (n₁ i))
    (r₂ : ∀ i, V (i.val+1) = StaticRows.siteCapacity e (k*V i.val) (n₂ i))
    (base : Fin (V 0) → List (List Factor)) :
    BoxRoster.steps e number n₁ r₁ base = BoxRoster.steps e number n₂ r₂ base := by
  subst n₂
  rfl

variable {S start} {P : Type} [Fintype P] {bits : P → ℕ} {T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}

/-- Every attained history realizes the same scheduled table roster as the initial
tables propagate through the actual private programs and returned site directories. -/
theorem Compiled.historyBoxRoster (C : Compiled bits deep budget cap w)
    (rows : ∀ n hn, (C.machine n hn).F.SiteRows) (number : e.Entry → ℕ)
    (bottom : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) 0)
    (base : Site.Programs bottom.val.pack.layout)
    (initialRoster : Fin (boundaryShape S start 0).sites → List (List Factor))
    (initial : BoxRoster.Realizes bottom.val.rows.site (fun v => (base v).program.boxes) initialRoster)
    (t : ℕ) (ht : t ≤ T) (q : (packHistory bottom C.machine.epoch t).Index) :
    BoxRoster.Realizes ((packHistory bottom C.machine.epoch t).term q).val.rows.site
      (fun v => (C.machine.historyPrivatePrograms rows number bottom base t ht q v).program.boxes)
      (historyRoster S start number initialRoster t) := by
  refine C.machine.historyPrivatePrograms_roster rows number (historyRoster S start number initialRoster)
    bottom base initial ?_ t ht q
  intro n hn c old previous z
  let oldRoster := historyRoster S start number initialRoster n
  let extended := BoxRoster.subdivided (s := boundaryShape S start n) (interiors S) oldRoster
  let native := SourcePath.NamedRun.rosterSeeds S.source S.last (S.high (offset S start n))
  have counts : native = fun i => seedCount S start n i.val := funext (stageSeeds_offset S deep hn)
  have rect (i : Fin S.rounds) : (before S start n (i.val+1)).sites =
      StaticRows.siteCapacity e (S.fanIn*(before S start n i.val).sites) (native i) := by
    rw [congrFun counts i]
    rfl
  have step := (C.atLevel n hn).epochBoxRoster (rows n hn) number rect c old oldRoster previous z
  have agree := steps_congr (k := S.fanIn) (V := fun j => (before S start n j).sites)
    number counts rect (fun _ => rfl) extended
  change BoxRoster.Realizes _ _ (BoxRoster.steps (k := S.fanIn) (V := fun j => (before S start n j).sites)
    e number (fun i : Fin S.rounds => seedCount S start n i.val) (fun _ => rfl) extended S.rounds)
  rw [← agree]
  exact step

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end
