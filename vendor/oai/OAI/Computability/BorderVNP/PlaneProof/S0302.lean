module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0279
public import OAI.Computability.BorderVNP.PlaneProof.S0280
public import OAI.Computability.BorderVNP.PlaneProof.S0292
public import OAI.Computability.BorderVNP.PlaneProof.S0288
public import OAI.Computability.BorderVNP.PlaneProof.S0271
public import OAI.Computability.BorderVNP.PlaneProof.S0190
public import OAI.Computability.BorderVNP.PlaneProof.S0214
public import OAI.Computability.BorderVNP.PlaneProof.S0250
public import OAI.Computability.BorderVNP.PlaneProof.S0272
public import OAI.Computability.BorderVNP.PlaneProof.S0257
public import OAI.Computability.BorderVNP.PlaneProof.S0089
public import OAI.Computability.BorderVNP.PlaneProof.S0291
public import OAI.Computability.BorderVNP.PlaneProof.S0293
public import OAI.Computability.BorderVNP.PlaneProof.S0282
public import OAI.Computability.BorderVNP.PlaneProof.S0219

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicBottomFrame

/-!
# Initial public route rows of the repeated physical grid

All geometric coordinates, endpoint pointers, widths and integral neighbor
steps of the bottom public layout are fixed before the profile input. Two
shared Boolean constants supply the literal bits of this routed grid.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Packing Cover Cover.AddressCircuit Crossing Epoch Shortening Shortening.PublicCapacity
open Shortening.PublicEndpoints VPVNP.VerifierNetwork Diagonal.ExternalSew.FieldExport
open scoped Classical

variable {D q d w : ℕ} {P K I : Type*} {bits : P → ℕ} [Fintype I] {L : ℝ}
    (enum : Fin q ≃ I) (p : Pack D P bits K) (r : SiteRoutes p I d L)
    {s : Shape} (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)

/-- A routed public layout can be installed at the bottom of the history by
two shared constant gates. All vacant route names stay inactive. -/
theorem ready_constant_frames (σ : Type*) [Fintype σ]
    (fit : s.sites ≤ 2^w) (small : ∀ e, p.layout.width e < 2^w) :
    ∃ f : Frame σ (Pins (allowedMoves I L) q (d+1) s.sites s.edges w),
      f.size ≤ 2 ∧ ∀ x, Ready enum p r row dummy (f.eval x) := by
  let org (v : p.layout.Site) := productWires (d+1) (fun i => (r.origin v (enum i) : Deck (d+1)))
  let data := Function.extend row.site org (fun _ _ => false)
  let names := layoutInput p.layout row.site row.edge dummy w w data
  let act := Function.extend row.edge r.active (fun _ => false)
  let chosen (e : p.layout.Edge) (t : allowedMoves I L) :=
    if he : r.active e then decide (t = r.step e he) else false
  let move := Function.extend row.edge chosen (fun _ _ => false)
  let fixed : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool :=
    Sum.elim (fun j => Sum.elim (fun _ => decide (j.1 ∈ Set.range row.edge)) (move j.1) j.2)
      (Sum.elim act names)
  let f := (constants σ).select fun j => Sum.inr (fixed j)
  refine ⟨f,by simpa [f] using constants_size σ,?_⟩
  intro x
  have eq : f.eval x = fixed := by
    funext j
    rw [show f.eval x j = (constants σ).eval x (Sum.inr (fixed j)) from Frame.select_eval _ _ _ _,constants_eval]
    rfl
  rw [eq]
  refine ⟨represents_layoutInput p.layout row.site row.edge dummy data fit small,?_,?_,?_,?_,?_⟩
  · intro v j
    change data (row.site v) j = org v j
    exact congrFun (row.site.injective.extend_apply org (fun _ _ => false) v) j
  · intro i
    change decide (i ∈ Set.range row.edge) = true ↔ i ∈ Set.range row.edge
    simp
  · intro e
    change act (row.edge e) = r.active e
    exact row.edge.injective.extend_apply r.active (fun _ => false) e
  · intro i hi
    change act i = false
    exact Function.extend_apply' r.active (fun _ => false) i hi
  · intro e he t
    change move (row.edge e) t = decide (t = r.step e he)
    exact (congrFun (row.edge.injective.extend_apply chosen (fun _ _ => false) e) t).trans (by simp only [chosen,dite_eq_left he])

variable {J : Type} [Fintype J] (coords : Fin q ≃ J)
variable {z leaves copies lanes hops : ℕ} {Port : Type} {width : Port → ℕ}
    (position : (Fin q → Deck (z+1)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (input : Port ≃ Fin leaves) (order : Fin (Fintype.card (Fin q → Deck (z+1))) ≃ (Fin q → Deck (z+1)))

/-- Bottom of the actual repeated product-cover grid, with its explicit
generator lifts, stable tile/direction names and arbitrary private factors. -/
theorem grid_constant_frames (σ : Type*) [Fintype σ] (table :
    (grid position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)).Tables K)
    (allows : ∀ a : J → gamma 1, a ≠ 1 → (∀ i, a i=1 ∨ (a i).val ∈ routingGenerators) → a ∈ allowedMoves J L)
    (fit : Fintype.card (Fin q → Deck (z+1)) ≤ 2^w)
    (small : ∀ e, (grid position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)).width e < 2^w) :
    let N := grid position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)
    let shape := gridShape (Fintype.card (Fin q → Deck (z+1))) (Fintype.card (DeckGrid.Direction q))
    let names := gridRows position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)
    let route := gridRoutes position input order coords table allows
    ∃ f : Frame σ (Pins (allowedMoves J L) q (z+1) shape.sites shape.edges w),
      f.size ≤ 2 ∧ ∀ x, Ready coords (Pack.mk N table) route names (fun _ => (1 : Fin q → Deck (z+1))) (f.eval x) := by
  intro N shape names route
  exact ready_constant_frames coords (Pack.mk N table) route names (fun _ => (1 : Fin q → Deck (z+1))) σ fit small


/-- The same two-gate initializer works simultaneously for every coefficient
type and private assignment on the given public bottom grid. -/
theorem uniform_grid_constant_frames (σ : Type*) [Fintype σ]
    (allows : ∀ a : J → gamma 1, a ≠ 1 → (∀ i, a i=1 ∨ (a i).val ∈ routingGenerators) → a ∈ allowedMoves J L)
    (fit : Fintype.card (Fin q → Deck (z+1)) ≤ 2^w)
    (small : ∀ e, (grid position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)).width e < 2^w) :
    let N := grid position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)
    let shape := gridShape (Fintype.card (Fin q → Deck (z+1))) (Fintype.card (DeckGrid.Direction q))
    let names := gridRows position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)
    ∃ f : Frame σ (Pins (allowedMoves J L) q (z+1) shape.sites shape.edges w),
      f.size ≤ 2 ∧ ∀ (R : Type*) (table : N.Tables R) x,
        Ready coords (Pack.mk N table) (gridRoutes position input order coords table allows)
          names (fun _ => (1 : Fin q → Deck (z+1))) (f.eval x) := by
  intro N shape names
  let zero : N.Tables Unit := default
  obtain ⟨f,cost,ready⟩ := grid_constant_frames coords position input order σ zero allows fit small
  refine ⟨f,cost,?_⟩
  intro R table x
  obtain ⟨ports,orig,present,active,hole,move⟩ := ready x
  exact ⟨ports,orig,present,active,hole,move⟩

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalRowExecution

/-! # Sparse row transport through a real site epoch

The initial equality subdivision, every selected shortening histogram and
the final flattening carry the exact rows of the padded public serializer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Cover Crossing Shortening Adaptive Packing Epoch Epoch.Round CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube

variable {D : ℕ} {P : Type} {bits : P → ℕ} {s : Shape}

/-- Change only the recorded presentation of an identical layout. -/
def sameRows {N M : Network D P bits} (h : N = M) (old : Rows s N) : Rows s M := h ▸ old

/-- The row of every external attachment agrees across this identity. -/
theorem sameRows_attach {N M : Network D P bits} (h : N = M) (old : Rows s N) (p : P) :
    (sameRows h old).site (M.attach p) = old.site (N.attach p) := by subst M; rfl

variable {m rounds k : ℕ} [NeZero D] {E : Type} [Field E] [Fintype P] {e : PaidIdentity E D m}
    {h H ν : ℝ} {path : StagePath rounds e (Cube D) h H ν} {C : Fin rounds → ℕ}
    {last high : ℕ} {hk : 0 < k} {machine : SiteMachine path C last high hk P bits}
    {low : ℕ} {L weight error A Cout : ℝ} {cap : ℕ} {hh : 0 < h}
    {input : Fin (k^rounds) → Pack D P bits E} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
    (run : SiteExecution (low := low) machine hh input route weight error A Cout cap)

/-- Install the actual sparse rows at the machine's starting states after
reserving the full equality-subdivision stripe for each original cable. -/
noncomputable def installedRows (i : Fin (k^rounds)) (old : Rows s (input i).layout) :
    Rows (s.subdivide ⌈L/h⌉₊) (run.flat i).val.pack.layout := by
  let a := run.initialSites i
  let original := sameRows (congrArg Pack.layout (run.originalPack i).symm) old
  let subdivided := original.siteRoutes a.routes h
  exact sameRows (congrArg (fun p => p.pack.layout) a.realizes.symm) subdivided

/-- Even an original tile with many attached port bits keeps its same public
site number through the true equality subdivision. -/
theorem installedRows_attach (i : Fin (k^rounds)) (old : Rows s (input i).layout) (p : P) :
    ((installedRows run i old).site ((run.flat i).val.pack.layout.attach p)).val =
      (old.site ((input i).layout.attach p)).val := by
  let a := run.initialSites i
  let original := sameRows (congrArg Pack.layout (run.originalPack i).symm) old
  let sub := original.siteRoutes a.routes h
  refine (congrArg Fin.val (sameRows_attach (congrArg (fun p => p.pack.layout) a.realizes.symm) sub p)).trans ?_
  exact congrArg Fin.val (sameRows_attach (congrArg Pack.layout (run.originalPack i).symm) old p)

section ProgramRows

variable {b : ℕ} {I : Type} [Fintype I] {State : ℕ → Type*}
    {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {view : ∀ n, State n → PlacedPack D (Port k P n) (width bits k n) E I (depth n)}
    (F : Adaptive.Program (B := B) e view)
    (stored : ∀ i c q, (view (i.val+1) (F.advance i c q)).pack.layout = ((F.step i c).result e q).pack.layout)
    (base : Shape) (seeds : ℕ → ℕ)
    (seed : ∀ i : Fin b, ((I → Deck (depth (i.val+1)+1)) × B i) ↪ Fin (seeds i.val))

/-- Generate both row arrays by the real parallel and sewn operations at
each attained histogram. These include the old-band, hook and bank edge IDs. -/
noncomputable def executedRows :
    (n : ℕ) → (hn : n ≤ b) → (flat : Fin (k^n) → State 0) →
    (∀ i, Rows base (view 0 (flat i)).pack.layout) →
    (q : (F.system.histories n hn (leavesEquiv k (State 0) n flat)).Index) →
    Rows (combineRows e k seeds base n) (view n (state F.system n hn (leavesEquiv k (State 0) n flat) q)).pack.layout
  | 0, _, _, bottom, _ => bottom 0
  | n+1, hn, flat, bottom, q => by
    let hl := Nat.lt_of_succ_le hn
    let i : Fin b := ⟨n,hl⟩
    let f := fun j : Fin k => fun x => flat (copyIndex k n (j,x))
    let c := fun j : Fin k => state F.system n hl.le (leavesEquiv k (State 0) n (f j)) (q.1 j)
    let old := Rows.parallel (p := fun j => (view n (c j)).pack)
      (fun j => executedRows n hl.le (f j) (fun x => bottom (copyIndex k n (j,x))) (q.1 j))
    let node := F.step i c
    let out := Rows.sew e _ node.bin node.perm node.positive q.2 (0,false) old (seed i)
    exact sameRows (stored i c q.2).symm out

omit [Fintype P] in
/-- The original port's row in these specific directories is a function only
of its fixed bottom row, the flat leaf ordinal and the public capacities. -/
theorem executedRows_attach (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → State 0)
    (bottom : ∀ i, Rows base (view 0 (flat i)).pack.layout)
    (q : (F.system.histories n hn (leavesEquiv k (State 0) n flat)).Index) (p : Port k P n) :
    let z := portEquiv k P n p
    ((executedRows F stored base seeds seed n hn flat bottom q).site
      ((view n (state F.system n hn (leavesEquiv k (State 0) n flat) q)).pack.layout.attach p)).val =
      flatOffset (fun level j => j.val*(combineRows e k seeds base level).sites) n z.1 +
        ((bottom z.1).site ((view 0 (flat z.1)).pack.layout.attach z.2)).val := by
  induction n with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    rcases p with ⟨j,p⟩
    let hl := Nat.lt_of_succ_le hn
    let i : Fin b := ⟨n,hl⟩
    let f := fun u : Fin k => fun x => flat (copyIndex k n (u,x))
    let c := fun u : Fin k => state F.system n hl.le (leavesEquiv k (State 0) n (f u)) (q.1 u)
    let child := fun u : Fin k => executedRows F stored base seeds seed n hl.le (f u)
      (fun x => bottom (copyIndex k n (u,x))) (q.1 u)
    let old := Rows.parallel (p := fun u => (view n (c u)).pack) child
    let node := F.step i c
    let out := Rows.sew e _ node.bin node.perm node.positive q.2 (0,false) old (seed i)
    refine (congrArg Fin.val (sameRows_attach (stored i c q.2).symm out (j,p))).trans ?_
    let rows := (combineRows e k seeds base n).sites
    change ((child j).site ((view n (c j)).pack.layout.attach p)).val + rows*j.val = _
    rw [portEquiv_succ,flatOffset_succ]
    have hc := ih hl.le (f j) (fun x => bottom (copyIndex k n (j,x))) (q.1 j) p
    change ((child j).site ((view n (c j)).pack.layout.attach p)).val = _ at hc
    rw [hc]
    ac_rfl

end ProgramRows
end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewFieldRows

/-! # Semantic exterior rows in the Boolean fields of the final pack -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit Packing.CellAddressPhysical ParseBatchSort
open scoped Classical

/-- Positive block width, the two-probe property, and capacity of the initial site directory. -/
structure Params.Valid (p : Params) : Prop where
  /-- The site block is nonempty. -/
  block : 0 < p.g
  /-- A site block meets at most two exterior fields. -/
  small : p.g ≤ p.link
  /-- All processor slots fit the initial site blocks. -/
  room : p.processors*(2*p.literal+p.R*p.link) ≤ p.sites*p.g

/-- The physical nonempty exterior wires. -/
abbrev Params.Wires (p : Params) := Cables p.R p.processors p.literal p.link p.g

/-- Stable injection of true physical wires into the entire four-slot rectangle. -/
def Params.ordinal (p : Params) (h : p.Valid) : p.Wires ↪ Fin p.slots :=
  (⟨FourSlot.index p.sites h.block (by omega) h.room,
    FourSlot.index_injective p.sites h.block h.small (by omega) h.room⟩ :
    p.Wires ↪ Fin (p.R+1) × Fin p.sites × (Bool×Bool)).trans (FourSlot.slotOrdinal _ _).toEmbedding

/-- The three exterior fields at the true wire's stable sparse ordinal are
its low and high host names and its complete field interval width. -/
theorem Params.ordinal_fields (p : Params) (h : p.Valid) (name : ℕ → ℕ → ℕ) (c : p.Wires) :
    let i := p.ordinal h c
    p.pointer name i false = name c.1.1.val.1.val c.2.val.1 ∧
      p.pointer name i true = name c.1.1.val.2.val c.2.val.2 ∧ p.width i = cableWidth c := by
  have fit : p.literal+p.R*p.link ≤ 2*p.literal+p.R*p.link := by omega
  have key : p.key (p.ordinal h c) = FourSlot.index p.sites h.block fit h.room c :=
    (FourSlot.slotOrdinal _ _).symm_apply_apply _
  dsimp only
  simp only [Params.pointer,Params.width,Params.record,key,FourSlot.index,
    FourSlot.row_index c h.block h.small fit,Bool.false_eq_true,ite_false,ite_true]
  exact ⟨trivial,trivial,trivial⟩

/-- A reserved ordinal outside the physical wire image has zero width in the
actual Boolean columns, independently of its natural clipped arithmetic. -/
theorem Params.width_unused (p : Params) (h : p.Valid) (j : Fin p.slots)
    (unused : j ∉ Set.range (p.ordinal h)) : p.width j = 0 := by
  have live : (p.record j).live ≠ true := by
    intro isLive
    obtain ⟨c,he⟩ := (FourSlot.row_live_iff h.block h.small (by omega) h.room (p.key j)).mp isLive
    apply unused
    refine ⟨c,?_⟩
    apply (FourSlot.slotOrdinal _ _).symm.injective
    exact ((FourSlot.slotOrdinal _ _).symm_apply_apply _).trans he
  simp [Params.width,live]

/-- Physical embedding of the union of old cables and sewn exterior cables. -/
def mergedEdges {old : ℕ} {E : Type*} (p : Params) (h : p.Valid) (prev : E ↪ Fin old) :
    (E ⊕ p.Wires) ↪ Fin (old+p.slots) :=
  (prev.sumMap (p.ordinal h)).trans finSumFinEquiv.toEmbedding

/-- Every old or new slot not hit by the combined embedding is a hole on its own side. -/
theorem merged_hole {old : ℕ} {E : Type*} (p : Params) (h : p.Valid) (prev : E ↪ Fin old)
    (i : Fin (old+p.slots)) (hi : i ∉ Set.range (mergedEdges p h prev)) :
    match finSumFinEquiv.symm i with
    | .inl j => j ∉ Set.range prev
    | .inr j => j ∉ Set.range (p.ordinal h) := by
  rcases eq : finSumFinEquiv.symm i with j|j
  · rintro ⟨e,rfl⟩
    exact hi ⟨.inl e,finSumFinEquiv.symm_apply_eq.mp eq |>.symm⟩
  · rintro ⟨e,rfl⟩
    exact hi ⟨.inr e,finSumFinEquiv.symm_apply_eq.mp eq |>.symm⟩

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedProfileRoom

/-! # Address bounds for the intrinsic profile birth packets

All occupied source ports are canonical virtual-cell incidence words, and the
site slab begins at zero. Terminal hook comparisons use one contiguous wire
and one clipped interval of the original terminal row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell Inherited BankSite BankJoint BankCircuit BankPacket CellSparse CellAddresses
open scoped Classical

private theorem end_room {D ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (v : N.Site) (aux : N.Site → ℕ) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (noloop : ∀ z : Incident N v, N.src z.val ≠ N.dst z.val) (z : N.Edge) (src : Bool)
    (hv : incidentSite N z src = v) (k : Fin (N.width z)) :
    cableBase N id aux edgeID portID z src+k.val < aux v + incoming N v := by
  subst v
  let u := incidentWire N z src
  change wireBase N id (incidentSite N z src) edgeID portID aux ⟨incidentSite N z src,rfl⟩ u + k.val < _
  rw [singleton_wire N _ aux edgeID portID noloop u,Nat.add_assoc]
  exact Nat.add_lt_add_left ((wireOrdinal N edgeID portID _ u k).symm.trans_lt
    (sourceOrder N edgeID portID _ (.inl ⟨u,k⟩)).isLt) _

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (a : S)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation3 "G₀" => G e p bin perm positive first q
local notation3 "j₀" => blocks p.layout bin perm m a
local notation3 "v₀" => seedSite e p bin perm positive first q a
local notation3 "work₀" => workAt e p bin perm positive first q
local notation3 "raw₀" => raw e p bin perm positive first q a siteID edgeID portID
local notation3 "orig₀" => originSite e p bin perm positive first q a siteID edgeID portID
local notation3 "tape₀" => terminalWords e raw₀

omit [Fintype P] in
/-- The work prefix begins at zero for every true profile origin or terminal. -/
theorem profile_start (r : Unit ⊕ (Fin D × Bool)) :
    let v := v₀ (profileNode e r)
    siteBase G₀ id v siteID work₀ ⟨v,rfl⟩ = 0 :=
  singleton_start G₀ _ work₀ siteID (profile_empty e p bin perm positive first q a r)

/-- The origin spoke lies in the complete intrinsic bank at the origin. -/
theorem origin_room (t : Fin D × Bool) (i : Fin j₀) (k : Fin (Nat.clog 2 e.count)) :
    (physicalPort m (originWords e raw₀) (.inl t)).atBit i k < (orig₀).size := by
  let v := v₀ (.inl ())
  let z : (G₀).Edge := .inr (.inr ⟨a,.inl t⟩)
  change (⟨cableBase G₀ id work₀ edgeID portID z true,Nat.clog 2 e.count,1⟩ : Port).atBit i k < _
  rw [lane_add]
  exact end_room G₀ v work₀ edgeID portID (profile_noLoop e p bin perm positive first q a (.inl ())) z true
    rfl (finProdFinEquiv (i,k))

variable (binName : S → ℕ)
local notation3 "term₀" => terminalSite e p bin perm positive first q a siteID edgeID portID binName

/-- The terminal's canonical selector lies in the intrinsic bank. -/
theorem terminal_spoke_room (t : Fin D × Bool) (i : Fin j₀) (k : Fin (Nat.clog 2 e.count)) :
    (physicalPort m (tape₀ t) (.inr (.inl ()))).atBit i k < (term₀ t).size := by
  let v := v₀ (.inr (.inl t))
  let z : (G₀).Edge := .inr (.inr ⟨a,.inl t⟩)
  change (⟨cableBase G₀ id work₀ edgeID portID z false,Nat.clog 2 e.count,1⟩ : Port).atBit i k < _
  rw [lane_add]
  exact end_room G₀ v work₀ edgeID portID (profile_noLoop e p bin perm positive first q a (.inr t)) z false
    rfl (finProdFinEquiv (i,k))

/-- Every compact feeder bit of this terminal lies in its intrinsic bank. -/
theorem terminal_feeder_room (t : Fin D × Bool) (f : Fin e.count) (i : Fin ((q a).val f)) (k : Fin m) :
    (physicalPort m (tape₀ t) (.inr (.inr (.inr f)))).atBit i k < (term₀ t).size := by
  let v := v₀ (.inr (.inl t))
  let z : (G₀).Edge := .inr (.inr ⟨a,.inr (.inl (f,t))⟩)
  change (⟨cableBase G₀ id work₀ edgeID portID z true,m,1⟩ : Port).atBit i k < _
  rw [lane_add]
  exact end_room G₀ v work₀ edgeID portID (profile_noLoop e p bin perm positive first q a (.inr t)) z true
    rfl (finProdFinEquiv (i,k))

/-- At one terminal's selected old cable the clipped input comparisons access
only the finite original staging row and the true cable in the incoming array. -/
theorem hook_local (t : Fin D × Bool) (z : {z : p.layout.Edge // bin z = some (perm t.1 a)})
    (f g : ℕ → Bool) (same : ∀ i < (term₀ t).size, f i = g i) :
    let src := decide (positive z.val = t.2)
    let r := terminalHook e p bin perm positive first q a id work₀ siteID edgeID portID binName t.1 z src
    r.Valid [] f ↔ r.Valid [] g := by
  intro src r
  let v := v₀ (.inr (.inl t))
  let u := seedHook e p bin perm a t.1 z src
  let desc := descriptor p.layout bin perm m binName z (some (t.1,true))
  let L := terminalLayout j₀ m (q a).val
  let original := L.port (.inr (.inl ()))
  let dest := incidentSite G₀ u false
  let off := siteBase G₀ id dest siteID work₀ ⟨dest,rfl⟩
  let wire := cableBase G₀ id work₀ edgeID portID u false
  have hside : (if src then positive z.val else !(positive z.val)) = t.2 := by
    have pick (b s : Bool) : (if decide (b = s) then b else !b) = s := by cases b <;> cases s <;> decide
    exact pick _ _
  have hd : dest = v := (hook_fields e p bin perm positive first q binName a t.1 z src).2.1.trans <|
    congrArg (fun side => v₀ (.inr (.inl (t.1,side)))) hside
  have hzero : off = 0 := by
    have h := congrArg (fun w => siteBase G₀ id w siteID work₀ ⟨w,rfl⟩) hd
    exact h.trans (profile_start e p bin perm positive first q a siteID (.inr t))
  change (∀ copy < 1, ∀ k < desc.span,
    f ((desc.terminalPort ⟨off+original.base,0,1⟩).atBit copy k) = f ((⟨wire,0,1⟩ : Port).atBit copy k)) ↔
    ∀ copy < 1, ∀ k < desc.span,
    g ((desc.terminalPort ⟨off+original.base,0,1⟩).atBit copy k) = g ((⟨wire,0,1⟩ : Port).atBit copy k)
  apply forall_congr'; intro i
  apply imp_congr_right; intro hi
  obtain rfl : i = 0 := by omega
  apply forall_congr'; intro k
  apply imp_congr_right; intro hk
  let idx : Fin ((layout p.layout bin perm m).width (z.val,some (t.1,true))) :=
    ⟨k,hk.trans_eq (descriptor_width p.layout bin perm m binName z _).symm⟩
  let B := bundle p.layout bin perm m positive a
  let ord := B.order t.1 ⟨prefixEdge p.layout bin perm m a t.1 z,idx⟩
  have ord_eq := terminalPort_atBit p.layout bin perm m binName positive a t.1 z original 0 idx
  have stage_eq : (desc.terminalPort ⟨off+original.base,0,1⟩).atBit 0 k = original.atBit 0 ord := by
    rw [hzero,zero_add]
    simpa only [original,BankLayout.port,CutDescriptor.terminalPort,CutDescriptor.slice,Port.atBit,zero_mul,add_zero] using (show (desc.terminalPort original).atBit 0 k = original.atBit 0 ord from ord_eq)
  rw [stage_eq]
  have left := inputBit_lt m j₀ (q a).val ord
  have right := end_room G₀ v work₀ edgeID portID (profile_noLoop e p bin perm positive first q a (.inr t))
    u false hd (⟨k,hk.trans_eq (hook_fields e p bin perm positive first q binName a t.1 z src).2.2.symm⟩)
  have hs := same (original.atBit 0 ord) (left.trans_le (Nat.le_add_right (term₀ t).work _))
  have hw := same (wire+k) right
  simpa only [Port.atBit,zero_mul,add_zero,mul_one] using (congrArg₂ Eq hs hw).to_iff

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedPaidPins

/-! # Intrinsic seed-packet pins of each paid site

Each bundle's static reference selects its own endpoint in the sewn layout.
The virtual endpoint prefix is measured with zero auxiliary storage, so adding
the site's work places the complete incoming cable in intrinsic coordinates.
The frozen packet expressions then give precisely the site's birth rows and
their relocation marks, for internal edges, self-loops and terminal feeders.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.PaidSite

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open BankJoint BankPacket
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0188 (paidReference)

private theorem atOwner {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (v : N.Site) (z : Incident N v) (edge : N.Edge) (hz : z.val = edge) (side : Bool)
    (hs : (if side then N.src edge else N.dst edge) = v) :
    (if side then wireStart N edgeID portID (N.src edge) ⟨edge,.inl rfl⟩
     else wireStart N edgeID portID (N.dst edge) ⟨edge,.inr rfl⟩) = wireStart N edgeID portID v z := by
  subst edge
  rcases z with ⟨z,hz⟩
  cases side <;> dsimp only [Bool.false_eq_true,ite_false,ite_true] at hs ⊢ <;> subst v <;> rfl

variable {D m ne np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (s : S) (a : Fin e.count) (v : (e.net a).Site)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)

local notation3 "G₀" => (output e p bin perm positive first q).layout
local notation3 "tag₀" => (Sum.inr (Sum.inr ⟨a,v⟩) : TemplateSite e)
local notation3 "ws" => PaidBox.widths (e.net a) v
local notation3 "cp₀" => Subtype.val (q s) a
local notation3 "start₀" => starts e p bin perm positive first q s a v edgeID portID

/-- The selected end of every paid template bundle is the actual incident cable
used by the local sparse program. The source is selected at a paid self-loop. -/
theorem referenced_start (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v))) :
    ∃ u side, reference e tag₀ r = some (u,side) ∧
      let edge : (G₀).Edge := .inr (.inr ⟨s,u⟩)
      (if side then wireStart G₀ edgeID portID ((G₀).src edge) ⟨edge,.inl rfl⟩
       else wireStart G₀ edgeID portID ((G₀).dst edge) ⟨edge,.inr rfl⟩) = start₀ r := by
  let B := PaidBox.Bundle (e.net a) v
  let code (z : B) : TemplateEdge e × Bool := match z with
    | .inl z => (.inr (.inr ⟨a,z.val⟩),decide ((e.net a).src z.val = v))
    | .inr z => (.inr (.inl (a,z.val)),false)
  let z := (Fintype.equivFin B).symm r
  let cable := PaidPhysical.cable e p bin perm positive first q s a v z
  have href : reference e tag₀ r = some (code z) := by
    change paidReference e a v z = some (code z)
    cases z <;> rfl
  have hz : cable.val = .inr (.inr ⟨s,(code z).1⟩) := by
    change (PaidPhysical.cable e p bin perm positive first q s a v z).val = _
    cases z <;> rfl
  have hs := reference_site e p bin perm positive first q s tag₀ r (code z).1 (code z).2 href
  exact ⟨(code z).1,(code z).2,href,atOwner G₀ edgeID portID _ cable _ hz _ hs⟩

variable (position : e.Entry → ℕ)
local notation3 "state₀" => physical e p bin perm positive first q s a v edgeID portID position

/-- The common seed-packet emitter returns exactly the private persistent rows
when fed the site's zero offsets, physical histogram and intrinsic cable bases. -/
theorem emitted_rows (raw : Raw e → ℕ) (hc : raw (.inl (some a)) = cp₀)
    (ho : raw (.inr ⟨tag₀,none⟩) = 0) (hi : raw (.inr ⟨tag₀,some none⟩) = 0)
    (hb : ∀ r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v)),
      raw (.inr ⟨tag₀,some (some r)⟩) = work ws cp₀ + start₀ r) :
    emitted e first raw tag₀ = (state₀).rows := by
  let f := PaidBox.tableFactor e position a v
  have fields : (fun i : Operands e tag₀ => word e raw (pin e tag₀ i)) =
      PaidBinding.fields ws cp₀ 0 0 (source ws cp₀ start₀) := by
    funext i
    rcases i with _ | _ | h | r
    · exact ho
    · exact hi
    · exact congrArg (fun c => PaidBox.header ws c h) hc
    · exact hb r
  have hrows : (state₀).rows = (PaidBinding.fragment ws cp₀ 0 0 (source ws cp₀ start₀) [[f]]).records := by
    exact congrArg CellSparse.Directory.records (directory ws cp₀ (incoming G₀ (PaidPhysical.site e p bin perm positive first q s a v)) start₀ f)
  rw [hrows]
  change (BankPacket.Paid.rows ws).map (RecordCode.read (fun i : Operands e tag₀ => word e raw (pin e tag₀ i))) = _
  rw [fields]
  rfl

/-- The relocation marks belong to precisely the words of those same stored rows. -/
theorem emitted_marks (raw : Raw e → ℕ) (h : emitted e first raw tag₀ = (state₀).rows) :
    ((rows e first tag₀).flatMap markedCode).map
      (fun z => (z.1,z.2.eval (fun i => word e raw (pin e tag₀ i)))) = (state₀).markedWords := by
  rw [Site.markedWords,← h]
  simp only [emitted,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro r _
  exact markedCode_eval r _

end Packing.Inherited.PaidSite

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRetainedSewingFiber

/-! # Complete observation fibers of the sparse zero-or-copy exterior sewing stage

The physical interval tests set absent old lanes to false and copy every live old
lane from its true sewn input. The same old independent choices occur once in
each successful observation fiber, at exactly their original addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Inherited
open scoped Classical

variable (s : Site) (loc : s.Local) {n : ℕ} (read : Fin s.incoming → Option (Fin n))
    (x : Fin n → Bool) (obs : List (Bool × Option ℕ))

/-- Original input reconstructed from the current sparse cable and free-port words. -/
def oldInput (i : Fin s.incoming) : Bool := (read i).elim false x

/-- Write the old work and its uniquely restored old incidence array. -/
def extendObservation (g : s.Fiber (oldInput s read x) obs) :
    (stage s n (intervals read)).Fiber x obs :=
  ⟨Fin.append g.val (oldInput s read x),by
    exact (stage_observe_bits s loc _ read (intervals_cover read) g.val (oldInput s read x) x).trans
      ((ite_eq_left rfl).trans g.property)⟩

/-- Invert the complete physical stage tape on the exact list of observed signs and
IDs. The absent lanes have a single legal zero filling. -/
noncomputable def stageFiberEquiv :
    s.Fiber (oldInput s read x) obs ≃ (stage s n (intervals read)).Fiber x obs :=
  Equiv.ofBijective (extendObservation s loc read x obs) <| by
    constructor
    · intro a b eq
      apply Subtype.ext
      funext i
      have h := congrArg (fun u : (stage s n (intervals read)).Fiber x obs => u.val (i.castAdd s.incoming)) eq
      exact (Fin.append_left a.val _ i).symm.trans (h.trans (Fin.append_left b.val _ i))
    · intro u
      obtain ⟨⟨g,o⟩,he⟩ := (Fin.appendEquiv (α := Bool) s.work s.incoming).surjective u.val
      change Fin.append g o = u.val at he
      have hu := (stage_observe_bits s loc (intervals read) read (intervals_cover read) g o x).symm.trans
        ((congrArg (fun w => (stage s n (intervals read)).observe (bits w x)) he).trans u.property)
      by_cases hh : o = oldInput s read x
      · subst o
        have pass : s.observe (bits g (oldInput s read x)) = some obs :=
          (ite_eq_left (show oldInput s read x = (fun k => (read k).elim false x) from rfl)).symm.trans hu
        exact ⟨⟨g,pass⟩,Subtype.ext he⟩
      · have hn : o ≠ fun k => (read k).elim false x := hh
        have bad : (none : Option (List (Bool × Option ℕ))) = some obs := (ite_eq_right hn).symm.trans hu
        contradiction

/-- The fiber map acts on actual private bits by appending the restored incidence array. -/
theorem stageFiberEquiv_val (g : s.Fiber (oldInput s read x) obs) :
    (stageFiberEquiv s loc read x obs g).val = Fin.append g.val (oldInput s read x) := rfl

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenTapeCarry

/-! # Carrying immutable public record fields across a parallel child merge

Only the owner key of a live frozen row changes when its child is placed in the
larger public site rectangle. One batched lookup per child translates these
keys. Every enable, tag and payload bit is forwarded without an arithmetic
gate, regardless of its field width or the private factor table behind it.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Shortening.PublicParallel PackedHistogram ParseBatchSort VPVNP.VerifierNetwork Crossing
open scoped Classical

/-- One enable and one owner word per row, with independently named immutable payload pins. -/
abbrev Pins (Row Payload : Type*) (d : ℕ) := (Row × (Unit ⊕ Fin d)) ⊕ Payload

variable {Row Payload : Type*} [Fintype Row] [Fintype Payload] {copies V d d' : ℕ}
variable (oldCode : Fin V ↪ Fin (2^d)) (newCode : Fin (copies*V) ↪ Fin (2^d'))
private abbrev Source := Fin copies × Pins Row Payload d

private noncomputable def lookup (i : Fin copies) :
    Frame (Source (Row := Row) (Payload := Payload) (copies := copies) (d := d)) (Row × Fin d') :=
  PackedLookup.lookup (layout (Fin V) Row) oldCode (fun v => fixed (newCode (flat i v)))
    (fun r j => .input (i,.inl (r,.inr j)))

/-- The degree and the row-padding cost of a single fixed owner translation. -/
def lookupCost (slots queries d d' : ℕ) : ℕ :=
  let b := Nat.clog 2 (slots+queries)
  2^b * ((d+1+d') + ((d'+b)+1+d) + b^2*(24*((d'+b)+1+d)+1) +
    d'*(60*d+16*d'+33) + b^2*(24*(d'+b)+1))

private theorem lookup_size (i : Fin copies) :
    (lookup (Row := Row) (Payload := Payload) oldCode newCode i).size ≤ lookupCost V (Fintype.card Row) d d' := by
  have h := PackedHistogram.queries_size (layout (Fin V) Row)
    (fun v => fixed (σ := Source (Row := Row) (Payload := Payload) (copies := copies) (d := d)) (oldCode v))
    (fun v => fixed (newCode (flat i v))) (fun r j => .input (i,.inl (r,.inr j)))
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [lookup,PackedLookup.lookup,lookupCost,Fintype.card_fin,Nat.mul_one] using h

/-- Contract of the public parallel transfer, including raw payload bits and the exact
site rectangle of every live child record. -/
structure Carries (f : Frame (Fin copies × Pins Row Payload d) (Fin copies × Pins Row Payload d')) : Prop where
  /-- Presence is the original child's computed presence, including live zero-width rows. -/
  active : ∀ x i r, f.eval x (i,.inl (r,.inl ())) = x (i,.inl (r,.inl ()))
  /-- The immutable history payload is preserved bit-for-bit. -/
  payload : ∀ x i z, f.eval x (i,.inr z) = x (i,.inr z)
  /-- A live row naming an old site now names the public parallel copy of the same site. -/
  owner : ∀ x i r (v : Fin V), value (fun j => x (i,.inl (r,.inr j))) = (oldCode v).val →
    value (fun j => f.eval x (i,.inl (r,.inr j))) = (newCode (flat i v)).val

/-- One fixed pass for all child arrays. The explicit cost depends on the public row and
site rectangles and word widths and is independent of the private one-copy data. -/
theorem exists_carry :
    ∃ f : Frame (Fin copies × Pins Row Payload d) (Fin copies × Pins Row Payload d'),
      f.size ≤ 1 + copies * lookupCost V (Fintype.card Row) d d' ∧ Carries oldCode newCode f := by
  obtain ⟨all,hsize,heval⟩ := exists_parallelFrames (lookup (Row := Row) (Payload := Payload) oldCode newCode)
  let pick (z : Fin copies × Pins Row Payload d') : Source (Row := Row) (Payload := Payload) (copies := copies) (d := d) ⊕
      (Σ _ : Fin copies, Row × Fin d') :=
    match z.2 with
    | .inl (r,.inl ()) => .inl (z.1,.inl (r,.inl ()))
    | .inl (r,.inr j) => .inr ⟨z.1,r,j⟩
    | .inr payload => .inl (z.1,.inr payload)
  let f := all.withInput.select pick
  refine ⟨f,?_,⟨?_,?_,?_⟩⟩
  · have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => lookup_size (Row := Row) (Payload := Payload) oldCode newCode i
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hs
    simpa only [f,Frame.select_size,Frame.withInput_size] using hsize.trans (Nat.add_le_add_left hs 1)
  · intro x i r; simp [f,pick]
  · intro x i z; simp [f,pick]
  · intro x i r v hr
    simp only [f,Frame.select_eval,pick,Frame.withInput_eval_inr,heval]
    let request := fun (a : Row) (j : Fin d) => (BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.input (i,Sum.inl (a,Sum.inr j)) : VPVNP.VerifierNetwork.Expr (Fin copies × Pins Row Payload d))
    have h := PackedLookup.lookup_value (layout (Fin V) Row) oldCode
      (fun u => fixed (newCode (flat i u))) request x r v hr
    exact h.trans (fixed_value _ _)

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSubdivisionGateRows

/-! # Static public slots for endpoint and relay records in the subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open CellAddressCircuit PackedHistoryCircuit.RouteRows

/-- Old cable rows interleave the two endpoint candidates; exterior ports follow. -/
abbrev Old (m np : ℕ) := (Fin m × Bool) ⊕ Fin np

/-- The old endpoint candidates followed by the fixed interior relay rectangle. -/
abbrev Row (m np extra : ℕ) := Old m np ⊕ (Fin m × Fin extra)

/-- Old physical end selected by a raw candidate. -/
def oldEnd {m np : ℕ} : Old m np → End m np
  | .inl (e,side) => Layer.edgeEnd e side
  | .inr p => .inr p

/-- Stripe ID of an individual new hop, before checking row occupancy. -/
def hop {m extra : ℕ} (e : Fin m) (j : Fin (extra+1)) : Fin ((extra+1)*m) := edgeIndex m extra (e,j)

/-- Endpoint of the first or last reserved hop. The public last-hop flag selects
the long route, or hop zero for a cable with no inserted relay. -/
def oldTarget {m np extra : ℕ} (r : Old m np) (long : Bool) : End ((extra+1)*m) np :=
  match r with
  | .inr p => .inr p
  | .inl (e,side) => Layer.edgeEnd (hop e (if side then 0 else if long then Fin.last extra else 0)) side

/-- The predecessor word ends at the relay. -/
def relayLeft {m np extra : ℕ} (e : Fin m) (j : Fin extra) : End ((extra+1)*m) np :=
  Layer.edgeEnd (hop e j.castSucc) false

/-- The successor word starts at the same relay. -/
def relayRight {m np extra : ℕ} (e : Fin m) (j : Fin extra) : End ((extra+1)*m) np :=
  Layer.edgeEnd (hop e j.succ) true

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedLayerEndpoints

/-! # Physical endpoint chosen for each inherited interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0120 (cut)
open scoped Classical

variable {D m old np seeds : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (oldID : p.layout.Edge ↪ Fin old) (seed : A ↪ Fin seeds)
local notation3 "G" => (output e p bin perm positive first q).layout
local notation3 "nextID" => outputRows e p bin perm positive first q oldID seed

/-- Occupancy of the source hook candidate distinguishes selected and retained old bands. -/
theorem candidate_zero (z : p.layout.Edge) (b : Band D) :
    bandCandidate e seeds 0 (oldID z) b ∈ Set.range nextID ↔
      (z,b) ∈ (partition p.layout bin perm m).selected := by
  change bandCandidate e seeds 0 (oldID z) b ∈ Set.range (edgeRows e p bin perm oldID seed) ↔ _
  rw [bandCandidate_mem_iff e p bin perm oldID seed]
  constructor
  · rintro ⟨u,hu,ht⟩
    obtain rfl := oldID.injective hu
    exact ht.mpr (by decide)
  · intro h
    exact ⟨z,rfl,iff_of_true h (by decide)⟩

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The dynamic hook mux selects the canonical endpoint of the actual sewn cable,
also at source-first self-loops and retained destination ends. -/
theorem chosen_end (v : p.layout.Site) (z : Incident p.layout v) (b : Band D) :
    let side := decide (p.layout.src z.val = v)
    let new := oldBandWire e p bin perm positive first q v z b
    (if (z.val,b) ∈ (partition p.layout bin perm m).selected then
      edgeEnd (n := np) (bandCandidate e seeds (if side then 0 else 1) (oldID z.val) b) true
    else edgeEnd (bandCandidate e seeds 2 (oldID z.val) b) side) =
      edgeEnd (nextID new.val) (decide ((G).src new.val = .inl v)) := by
  intro side new
  by_cases h : (z.val,b) ∈ (partition p.layout bin perm m).selected
  · let c : ↥((partition p.layout bin perm m).selected) := ⟨(z.val,b),h⟩
    by_cases hs : p.layout.src z.val = v
    · have hz : new.val = .inl (.inl c) := by simp only [new,oldBandWire,cut,h,hs,dite_true]; rfl
      have ends : (G).src new.val = .inl v := by rw [hz]; exact congrArg Sum.inl hs
      rw [ite_eq_left h,decide_eq_true ends,hz]
      rw [show side = true from decide_eq_true hs]
      change edgeEnd (n := np) (bandCandidate e seeds 0 (oldID c.val.1) c.val.2) true =
        edgeEnd ((edgeRows e p bin perm oldID seed) (.inl (.inl c))) true
      exact congrArg (fun n => edgeEnd (n := np) n true)
        (hook_candidate e p bin perm oldID seed c).1.symm
    · have hz : new.val = .inl (.inr c) := by simp only [new,oldBandWire,cut,h,hs,dite_true,dite_false]; rfl
      have ends : (G).src new.val = .inl v := by rw [hz]; exact congrArg Sum.inl (z.property.resolve_left hs)
      rw [ite_eq_left h,decide_eq_true ends,hz]
      rw [show side = false from decide_eq_false hs]
      change edgeEnd (n := np) (bandCandidate e seeds 1 (oldID c.val.1) c.val.2) true =
        edgeEnd ((edgeRows e p bin perm oldID seed) (.inl (.inr c))) true
      exact congrArg (fun n => edgeEnd (n := np) n true)
        (hook_candidate e p bin perm oldID seed c).2.symm
  · let c : {u : (SeedIntervals.layout p.layout bin perm m).Edge // u ∉ (partition p.layout bin perm m).selected} :=
      ⟨(z.val,b),h⟩
    have hz : new.val = .inr (.inl c) := by simp only [new,oldBandWire,cut,h,dite_false]; rfl
    have ends : (G).src new.val = .inl (p.layout.src z.val) := by rw [hz]; rfl
    have sideEq : decide ((G).src new.val = .inl v) = side := by
      rw [ends]
      simp [side]
      exact ⟨Sum.inl.inj,congrArg Sum.inl⟩
    rw [ite_eq_right h,sideEq,hz]
    change edgeEnd (n := np) (bandCandidate e seeds 2 (oldID c.val.1) c.val.2) side =
      edgeEnd ((edgeRows e p bin perm oldID seed) (.inr (.inl c))) side
    exact congrArg (fun n => edgeEnd (n := np) n side) (retained_candidate e p bin perm oldID seed c).symm

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankInheritedScalarBounds

/-! # Scalar word bounds for retained interval records

The base of an empty clipped interval may equal the bank extent. Inclusive
endpoint bounds control that stored base as well as the other eight scalar
fields. Retaining a layer takes the maximum of the old bound and the new
extent. Final placement adds the cell's bit or box prefix once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0187 (record_fields)

/-- Upper bound on each actual frozen scalar word, before final placement. -/
def Site.ScalarBound (s : Site) (U : ℕ) : Prop := ∀ a ∈ s.markedWords, a.2 ≤ U

/-- Erasing relocation tags gives the canonical unplaced packet words of the same row. -/
theorem marked_values (r : Record) : (marked r).map Prod.snd = Packet.record r := by
  have port (p : Port) : p.shift 0 = p := by cases p; simp [Port.shift]
  have route (t : Route) : t.shift 0 = t := by cases t; simp [Route.shift,port]
  have original : (r.shift 0).rebaseBox 0 = r := by
    cases r <;> simp [Record.shift,Record.rebaseBox,port,route]
  have tag (a : Kind × ℕ) : a.1.move 0 0 a.2 = a.2 := by rcases a with ⟨k,n⟩; cases k <;> simp [Kind.move]
  simpa only [tag,original] using marked_move 0 0 r

/-- Raw bounds on all birth records give a bound on their frozen words, including the ABI tags. -/
theorem Site.scalarBound_of_recordFields (s : Site) {U : ℕ} (h : ∀ r ∈ s.rows, Packet.RecordFields r U) :
    s.ScalarBound (max 3 U) := by
  intro a ha
  obtain ⟨r,hr,hw⟩ := List.mem_flatMap.mp ha
  apply record_fields r (h r hr)
  rw [← marked_values]
  exact List.mem_map.mpr ⟨a,hw,rfl⟩

/-- Both absolute starts and the width fit the new site extent, including an empty interval. -/
theorem Slice.bases_le (p : Slice) (s : Site) {n : ℕ}
    (h₁ : p.oldStart+p.width ≤ s.incoming) (h₂ : p.newStart+p.width ≤ n) :
    s.work+p.oldStart ≤ s.size+n ∧ s.size+p.newStart ≤ s.size+n ∧ p.width ≤ s.size+n := by
  unfold Site.size
  omega

/-- Each of the nine marked command fields fits the successor extent or the unit tag. -/
theorem Slice.marked_le (p : Slice) (s : Site) {n : ℕ}
    (h₁ : p.oldStart+p.width ≤ s.incoming) (h₂ : p.newStart+p.width ≤ n) :
    ∀ a ∈ marked (p.record s), a.2 ≤ max 1 (s.size+n) := by
  intro a ha
  have hb := p.bases_le s h₁ h₂
  change a ∈ [(Kind.plain,1),(.plain,1),(.plain,p.width),(.bitAddress,s.work+p.oldStart),
    (.plain,0),(.plain,1),(.bitAddress,s.size+p.newStart),(.plain,0),(.plain,1)] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

/-- The new history preserves the old scalar bound and adds fields bounded by the
actual successor extent. The maximum introduces no multiplicative factor per retention. -/
theorem Site.scalarBound_retain (s : Site) {U n : ℕ} (old : s.ScalarBound U) {cuts : List Slice}
    (h₁ : ∀ p ∈ cuts, p.oldStart+p.width ≤ s.incoming) (h₂ : ∀ p ∈ cuts, p.newStart+p.width ≤ n) :
    (s.retain n cuts).ScalarBound (max U (max 1 (s.size+n))) := by
  intro a ha
  rw [s.markedWords_retain,List.mem_append] at ha
  rcases ha with ho | hn
  · exact (old a ho).trans (le_max_left ..)
  · obtain ⟨p,hp,ha⟩ := List.mem_flatMap.mp hn
    exact (p.marked_le s (h₁ p hp) (h₂ p hp) a ha).trans (le_max_right ..)

/-- Final placement adds at most one prefix to a marked scalar. -/
theorem Kind.move_le (tag : Kind) (off base u : ℕ) : tag.move off base u ≤ max off base+u := by
  cases tag <;> simp only [Kind.move] <;> omega

/-- Raw scalar values of all final records, with their real bit and box offsets. -/
theorem Site.placed_scalar_le (s : Site) {U : ℕ} (h : s.ScalarBound U) (off base : ℕ) :
    ∀ a ∈ (s.placedRows off base).flatMap Packet.record, a ≤ max off base+U := by
  intro a ha
  rw [← s.markedWords_move] at ha
  obtain ⟨⟨tag,n⟩,hn,rfl⟩ := List.mem_map.mp ha
  exact (tag.move_le off base n).trans (Nat.add_le_add_left (h _ hn) _)

/-- Every final sparse row meets the physical packet decoder's field bound. -/
theorem Site.placed_recordFields (s : Site) {U : ℕ} (h : s.ScalarBound U) (off base : ℕ)
    (r : Record) (hr : r ∈ s.placedRows off base) : Packet.RecordFields r (max off base+U) :=
  BankCharges.recordFields_of_words r _ fun a ha => s.placed_scalar_le h off base a (List.mem_flatMap.mpr ⟨r,hr,ha⟩)

/-- The site packet's row-count prefix also fits, together with the final placed fields. -/
theorem Site.placed_packet_le (s : Site) {U : ℕ} (h : s.ScalarBound U) (off base : ℕ) :
    ∀ a ∈ Packet.fieldList Packet.record (s.placedRows off base), a ≤ max s.rows.length (max off base+U) := by
  intro a ha
  change a ∈ (s.placedRows off base).length :: _ at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · simp [Site.placedRows]
  · exact (s.placed_scalar_le h off base a ha).trans (le_max_right ..)

namespace Layer

open Crossing Shortening Shortening.CombiningStep InheritedBank

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (binName : S → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (v : p.layout.Site) {old next np : ℕ} (oldID : p.layout.Edge ↪ Fin old)
  (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next) (portID : P ↪ Fin np)

local notation3 "outN" => (output e p bin perm positive first q).layout
local notation3 "cutRow" => layerSlice e p bin perm binName positive first q v oldID nextID portID
local notation3 "inc" => incoming outN (.inl v)

/-- Each selected physical row satisfies the two addition guards required by the
fixed-width emitter, even if the row has zero lanes and starts at the bank end. -/
theorem slice_emit_room (r : LayerRow p v) (s : Site) (hin : s.incoming = incoming p.layout v)
    {w : ℕ} (hroom : max 1 (s.size+inc) < 2^w) :
    1 < 2^w ∧ s.work+(cutRow r).oldStart < 2^w ∧ s.size+(cutRow r).newStart < 2^w := by
  have cover := layer_covers e p bin perm binName positive first q v oldID nextID portID
  have member := (mem_layerCuts e p bin perm binName positive first q v oldID nextID portID).mpr ⟨r,rfl⟩
  have bound := (cutRow r).bases_le s ((cover.oldFit _ member).trans_eq hin.symm) (cover.newFit _ member)
  have hsize : s.size+inc < 2^w := (le_max_right ..).trans_lt hroom
  exact ⟨(le_max_left ..).trans_lt hroom,bound.1.trans_lt hsize,bound.2.1.trans_lt hsize⟩

/-- Exact guard of the arithmetic command once the public operands denote this physical row.
The expanded local record capacity pays for both additions at the selected output site. -/
theorem command_room (r : LayerRow p v) (s : Site) (prior payload : p.layout.Site → ℕ)
    (hin : s.incoming = incoming p.layout v) (hwork : s.work ≤ payload v)
    (test : (outN).Site → Prop) (hv : test (.inl v)) {w : ℕ}
    (hroom : localRecords outN true (nextPrior e p bin perm positive first q prior)
      (nextPayload e p bin perm positive first q payload) test < 2^w)
    (x : Arg → ℕ) (hrow : command x = (cutRow r).record s) :
    1 < 2^w ∧ x .work+(x .oldBase+x .clip) < 2^w ∧ x .extent+x .newBase < 2^w := by
  have room := (retained_extent_le e p bin perm positive first q v s prior payload hin hwork test hv).trans_lt hroom
  have bounds := slice_emit_room e p bin perm binName positive first q v oldID nextID portID r s hin room
  have left : x .work+(x .oldBase+x .clip) = s.work+(cutRow r).oldStart :=
    congrArg (fun z : Record => match z with | .equal _ _ a _ => a.base | _ => 0) hrow
  have right : x .extent+x .newBase = s.size+(cutRow r).newStart :=
    congrArg (fun z : Record => match z with | .equal _ _ _ b => b.base | _ => 0) hrow
  exact ⟨bounds.1,left ▸ bounds.2.1,right ▸ bounds.2.2⟩

/-- All previous scalar words and every newly selected equality fit the maximum of the
previous bound and the actual expanded local record load of the current tested region. -/
theorem retained_scalarBound (s : Site) {U : ℕ} (old : s.ScalarBound U) (prior payload : p.layout.Site → ℕ)
    (hin : s.incoming = incoming p.layout v) (hwork : s.work ≤ payload v)
    (test : (outN).Site → Prop) (hv : test (.inl v)) (cuts : List Slice)
    (sorted : cuts.Perm (layerCuts e p bin perm binName positive first q v oldID nextID portID)) :
    (s.retain inc cuts).ScalarBound (max U (localRecords outN true
      (nextPrior e p bin perm positive first q prior) (nextPayload e p bin perm positive first q payload) test)) := by
  have cover := covers_perm sorted (layer_covers e p bin perm binName positive first q v oldID nextID portID)
  have extent := retained_extent_le e p bin perm positive first q v s prior payload hin hwork test hv
  have h := s.scalarBound_retain old (fun c hc => (cover.oldFit c hc).trans_eq hin.symm) cover.newFit
  exact fun a ha => (h a ha).trans (max_le_max_left _ extent)

/-- On the emitted list in public row order, a common cap on old words and the
current tile suffices unchanged. Only the final placement prefix is added. -/
theorem ordered_placed_fields (s : Site) {U : ℕ} (old : s.ScalarBound U) (prior payload : p.layout.Site → ℕ)
    (hin : s.incoming = incoming p.layout v) (hwork : s.work ≤ payload v)
    (test : (outN).Site → Prop) (hv : test (.inl v))
    (cap : localRecords outN true (nextPrior e p bin perm positive first q prior)
      (nextPayload e p bin perm positive first q payload) test ≤ U) (off base : ℕ) :
    let site := s.retain inc (orderedCuts p oldID portID v e bin perm binName positive first q nextID)
    ∀ r ∈ site.placedRows off base, Packet.RecordFields r (max off base+U) := by
  intro site
  have h := retained_scalarBound e p bin perm binName positive first q v oldID nextID portID s old
    prior payload hin hwork test hv _ (ordered_perm p oldID portID v e bin perm binName positive first q nextID)
  have bound : site.ScalarBound U := fun a ha => (h a ha).trans (max_le le_rfl cap)
  exact site.placed_recordFields bound off base

end Layer
end Packing.Inherited

end BorderVNP
end Computability
end OAI

end
