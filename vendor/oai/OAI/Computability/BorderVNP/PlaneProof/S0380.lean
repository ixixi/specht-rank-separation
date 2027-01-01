module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0358
public import OAI.Computability.BorderVNP.PlaneProof.S0372
public import OAI.Computability.BorderVNP.PlaneProof.S0306
public import OAI.Computability.BorderVNP.PlaneProof.S0368
public import OAI.Computability.BorderVNP.PlaneProof.S0295
public import OAI.Computability.BorderVNP.PlaneProof.S0367
public import OAI.Computability.BorderVNP.PlaneProof.S0341
public import OAI.Computability.BorderVNP.PlaneProof.S0359
public import OAI.Computability.BorderVNP.PlaneProof.S0293
public import OAI.Computability.BorderVNP.PlaneProof.S0364
public import OAI.Computability.BorderVNP.PlaneProof.S0370
public import OAI.Computability.BorderVNP.PlaneProof.S0346
public import OAI.Computability.BorderVNP.PlaneProof.S0350
public import OAI.Computability.BorderVNP.PlaneProof.S0221
public import OAI.Computability.BorderVNP.PlaneProof.S0115
public import OAI.Computability.BorderVNP.PlaneProof.S0373
public import OAI.Computability.BorderVNP.PlaneProof.S0369
public import OAI.Computability.BorderVNP.PlaneProof.S0345

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedGridSeedValue

/-! # Seed-term survival on the exact native repeated grouped input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank CellAddresses Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped BigOperators Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type} (report : WeightSites n g r d → Port)
    {m p qe qa : ℕ} (edgeID : (W.routedFine position).Edge ↪ Fin m) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p)
    (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe) (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    (c : Fin q → Deck (depth+2)) (copies : ℕ)

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance seedValueDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "width₀" => fun _ : Fin (GridHosts.tileCount q depth) => GridHosts.inputBlockWidth r n q depth
local notation "lane₀" => GridHosts.wiredLane G (GridHosts.tileCount q depth) Fintype.card_pos
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "G₀" => W.seedGrouped position
local notation "N₀" => W.routedFine position
local notation "cell₀" => cell position W.route
local notation "H₀" => seedChannelWidth n r q depth
local notation "input₀" => inputWords (BottomRepeat.wide G₀ copies) channelID groupID c

/-- For each copy, the actual native padding/Boolean tests agree with the true
formal seed tag on the wide cable lanes and the grouped processor word supplied
to this physical site. -/
theorem seed_alive_compact (z : W.Hidden position) (i : Fin copies)
    (a : Incident (BottomRepeat.wide G₀ copies) c → Fin (copies*H₀) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide G₀ copies) c, Fin (copies*width₀ p.val) → Bool) :
    W.seedTags (Gadget := Gadget) position z c (fun e k => a e (finProdFinEquiv (i,k)))
      (argumentWords N₀ cell₀ width₀ order lane₀ (W.seedLane_aligned position) c (fun p k => x p (finProdFinEquiv (i,k)))) ≠ 0 ↔
      publicPad N₀ cell₀ position pack₀ width₀ order channelID groupID c
        (scalarSlice (H := H₀) (src := fun e : (Fin q → Deck (depth+2)) × Direction q => e.1)
          (dst := fun e => e.1*step q (depth+2) e.2) N₀ cell₀ position width₀ order channelID groupID c copies (input₀ a x) i) ∧
      finePass N₀ cell₀ edgeID portID c (fun v => W.routedRules position report v.val) ((guessedWords N₀ cell₀ c edgeID).symm (z c))
        (scalarFine N₀ cell₀ position pack₀ width₀ order lane₀ (W.seedLane_aligned position) edgeID portID channelID groupID c copies (input₀ a x) i) := by
  apply (W.seed_alive (Gadget := Gadget) position report z c _ _).trans
  apply and_congr
  · exact (copy_publicPad N₀ cell₀ position pack₀ width₀ order lane₀ (W.seedLane_aligned position) channelID groupID c copies i a x).symm
  · have hu := copy_supplied_pull N₀ cell₀ position pack₀ width₀ order lane₀ (W.seedLane_aligned position) edgeID portID
      channelID groupID c copies i a x
    have hf := finePass_cellRead N₀ cell₀ position pack₀ z edgeID portID c (W.routedRules position report)
      (fun e k => a e (finProdFinEquiv (i,k))) (argumentWords N₀ cell₀ width₀ order lane₀ (W.seedLane_aligned position) c
        (fun p k => x p (finProdFinEquiv (i,k))))
    exact hf.symm.trans (Iff.of_eq (congrArg (finePass N₀ cell₀ edgeID portID c (fun v => W.routedRules position report v.val)
      ((guessedWords N₀ cell₀ c edgeID).symm (z c))) hu.symm))

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalRetainedBottom

/-! # Recovering bottom wire choices from the actual installed private banks

Each original site has a unique final host. Its intrinsic private bank is the
row-major array of completed original copies. All inherited cut and subdivision
records append forced work, and final cell placement appends the current incident
words. The decoder reads the original prefix in the true installed cell slab.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open scoped Classical

variable {D m np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {Cell : Type}
    (N : Network D P bits) (cell : N.Site → Cell) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin np) (state : Site.Programs N)
    {J : Type*} (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)

/-- Work and incidence width physically allocated for a whole host program. -/
abbrev placedSize (state : Site.Programs N) (v : N.Site) := (state v).program.size

/-- Each original copy starts at its old offset in the actual final site, even
after its private program has retained several subdivisions and crossing epochs. -/
def retainedLocation (j : J) : BottomLocation N (placedSize N state) (slabs j) (mult j) where
  site := host j
  offset := 0
  fits := (Nat.zero_add _).le.trans ((birthWidth j).symm.le.trans
    ((state (host j)).retention.work_le.trans (Nat.le_add_right ..)))

/-- All non-private fields in a completed one-copy bottom slab. -/
abbrev BottomFields (s : Slab) := (Fin s.supplied → Bool) × (Fin s.incoming → Bool) × (Fin s.used → Bool)

/-- The complete work tape at a retained original site at its birth. -/
def originalWork (z : BottomChoices slabs mult) (data : ∀ j, Fin (mult j) → BottomFields (slabs j))
    (j : J) (k : Fin (state (host j)).birth.work) : Bool :=
  let coord := finProdFinEquiv.symm (Fin.cast (birthWidth j) k)
  let f := data j coord.1
  (slabs j).complete (z j coord.1) f.1 f.2.1 f.2.2 coord.2

/-- The intrinsic work of a site, using the actual bottom copy contents exactly
when this is the retained host of an original input. -/
noncomputable def sourceWork (z : BottomChoices slabs mult) (data : ∀ j, Fin (mult j) → BottomFields (slabs j))
    (other : ∀ v : N.Site, Fin (state v).birth.work → Bool) (v : N.Site) : Fin (state v).birth.work → Bool := by
  by_cases hv : ∃ j, host j = v
  · let j := hv.choose
    exact (hv.choose_spec ▸ originalWork N state host slabs mult birthWidth z data j)
  · exact other v

/-- Host injectivity retrieves the prescribed original copy at its own birth address. -/
theorem sourceWork_at (z : BottomChoices slabs mult) (data : ∀ j, Fin (mult j) → BottomFields (slabs j))
    (other : ∀ v : N.Site, Fin (state v).birth.work → Bool) (j : J) :
    sourceWork N state host slabs mult birthWidth z data other (host j) =
      originalWork N state host slabs mult birthWidth z data j := by
  have hx : ∃ k, host k = host j := ⟨j,rfl⟩
  have agree (k : J) (e : host k = host j) :
      (e ▸ originalWork N state host slabs mult birthWidth z data k) =
        originalWork N state host slabs mult birthWidth z data j := by
    obtain rfl := host.injective e
    rfl
  unfold sourceWork
  rw [dite_eq_left hx]
  exact agree _ hx.choose_spec

variable {n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Cell]
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)

variable (supply : Routed (b := b) (s := s) owners → ∀ c, Fin (suppliedSize N cell c) → Bool)
    (fields : BottomChoices slabs mult → Routed (b := b) (s := s) owners → ∀ c, (Fin (guessedSize N cell c) → Bool) → ∀ j, Fin (mult j) → BottomFields (slabs j))
    (other : BottomChoices slabs mult → Routed (b := b) (s := s) owners → ∀ c, (Fin (guessedSize N cell c) → Bool) → ∀ v : N.Site, Fin (state v).birth.work → Bool)

/-- The actual installed incidence data and the uniquely extended intrinsic work
at each site, as addressed by the physical cell's site-word map. -/
noncomputable def retainedExpected (z : BottomChoices slabs mult) (q : Routed (b := b) (s := s) owners) : Expected N cell (placedSize N state) := fun c g =>
  let input := fun v : {v : N.Site // cell v=c} =>
    Placement.canonical N cell c edgeID portID v g (supply q c) ∘ Fin.cast (state v.val).size
  let work := fun v : {v : N.Site // cell v=c} => (state v.val).retention.complete (input v)
    (sourceWork N state host slabs mult birthWidth z (fields z q c g) (other z q c g) v.val)
  siteWords N cell c siteID (placedSize N state)
    (Placement.install N cell c siteID edgeID portID (fun v => (state v).program) (fun v => (state v).size)
      g (supply q c) work)

omit [DecidableEq Cell] in
/-- The particular retained original lane contains the complete designated data of its
birth copy, including the actual fine guessed and supplied bits and the report lanes. -/
theorem retainedExpected_lane (z : BottomChoices slabs mult) (q : Routed (b := b) (s := s) owners)
    (j : J) (i : Fin (mult j)) (g : Fin (guessedSize N cell (cell (host j))) → Bool)
    (k : Fin (slabs j).stride) :
    let f := fields z q (cell (host j)) g j i
    retainedExpected N cell siteID edgeID portID state host slabs mult birthWidth owners supply fields other
      z q (cell (host j)) g ⟨host j,rfl⟩ (BottomLocation.lane N (placedSize N state)
        (retainedLocation N state host slabs mult birthWidth j) i k) =
      (slabs j).complete (z j i) f.1 f.2.1 f.2.2 k := by
  let c := cell (host j)
  let data := fields z q c g
  let v : {v : N.Site // cell v=c} := ⟨host j,rfl⟩
  let input := fun u : {v : N.Site // cell v=c} =>
    Placement.canonical N cell c edgeID portID u g (supply q c) ∘ Fin.cast (state u.val).size
  let work := fun u : {v : N.Site // cell v=c} => (state u.val).retention.complete (input u)
    (sourceWork N state host slabs mult birthWidth z data (other z q c g) u.val)
  let lane := Fin.cast (birthWidth j).symm (finProdFinEquiv (i,k))
  let here := state (host j)
  have native := Placement.read_install N cell c siteID edgeID portID (fun u => (state u).program)
    (fun u => (state u).size) g (supply q c) work v
  have atLane := congrFun native ((lane.castLE here.retention.work_le).castAdd here.program.incoming)
  have named : BottomLocation.lane N (placedSize N state) (retainedLocation N state host slabs mult birthWidth j) i k =
      (lane.castLE here.retention.work_le).castAdd here.program.incoming := by
    apply Fin.ext
    simp [BottomLocation.lane,retainedLocation,lane]
  change retainedExpected N cell siteID edgeID portID state host slabs mult birthWidth owners supply fields other
    z q c g v (BottomLocation.lane N (placedSize N state) (retainedLocation N state host slabs mult birthWidth j) i k) = _
  rw [named]
  refine atLane.trans ((Fin.append_left (work v) (input v) _).trans ?_)
  rw [show work v _ = _ from here.retention.complete_prefix (input v) _ lane]
  change sourceWork N state host slabs mult birthWidth z data (other z q c g) (host j) lane = _
  rw [sourceWork_at]
  simp only [originalWork,lane,Fin.cast_cast,Fin.cast_eq_self,Equiv.symm_apply_apply]
  rfl

omit [DecidableEq Cell] in
/-- The true installed expected banks have the precise bottom-copy images consumed by
the native wire decoder. -/
theorem retainedBottomImages :
    BottomImages N cell (placedSize N state) owners slabs mult
      (fun _ j => retainedLocation N state host slabs mult birthWidth j)
      (retainedExpected N cell siteID edgeID portID state host slabs mult birthWidth owners supply fields other) := by
  intro z q j i g
  let f := fields z q (cell (host j)) g j i
  exact ⟨f.1,f.2.1,f.2.2,retainedExpected_lane N cell siteID edgeID portID state host slabs mult birthWidth owners
    supply fields other z q j i g⟩

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryPrivateReplayModels

/-! # Local field models of the original adaptive private histories

At each selected ordinal the complete private tapes are read in the physical
cable and port order certified by the saved public state. A leafwise field
model therefore persists through every actual program update, stable sort,
and the final flattening of the exterior ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Epoch.Round Diagonal.CellEntries Diagonal.ExternalSew
open scoped Classical
attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {I P K : Type} [Fintype I] [Fintype P] [Field K]
  {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows)
  (layout : F.SiteModelRows store rows) (number : e.Entry → ℕ) (values : ℕ → K)

/-- The physical factor models at a named state, including each program's locality. -/
def SiteModelRows.models (n : ℕ) (x : A n) (programs : Site.Programs (view n x).pack.layout) : Prop :=
  Site.Programs.FieldModels (view n x).pack (layout.edges n x) (rows.ports n) programs values

/-- Original normalized replay at any attained histogram, assuming only genuine
field identities at its leaves, the actual paid constants, and the public row receipt. -/
theorem replayPrivatePrograms_models (paid : ∀ i, values (number i) = e.entry i)
    (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (start : LeavesWithin (view := view) (layout.models F store rows values) n a initial)
    (q : (F.system.histories n hn a).Index) :
    layout.models F store rows values n (RowTrace.state F.system n hn a q)
      (F.replayPrivatePrograms store rows number n hn a initial q) := by
  apply F.replayPrivatePrograms_invariant store rows number _ _ n hn a initial start q
  intro i c hist old h
  exact F.savePrivatePrograms_models store rows number i c hist old
    (fun j => layout.edges i.val (c j)) (layout.inputCap i c) (layout.inputRows i c)
    (layout.edges _ (F.advance i c hist)) (layout.savedCap i c hist) (layout.savedRows i c hist)
    (layout.portCap i) (layout.portRows i) values paid h

/-- The saved programs realize every local field factor on the selected original
histogram, from the physical models of its independently supplied flat leaf tapes. -/
theorem joined_replay_models (paid : ∀ i, values (number i) = e.entry i)
    (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (initial : ∀ z, Site.Programs (view 0 (flat z)).pack.layout)
    (leaf : ∀ z, layout.models F store rows values 0 (flat z) (initial z))
    (q : (F.system.histories n hn (leavesEquiv k _ n flat)).Index) :
    layout.models F store rows values n (RowTrace.state F.system n hn (leavesEquiv k _ n flat) q)
      (F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat)
        (nestedPrivatePrograms (fun x => (view 0 x).pack) n flat initial) q) :=
  F.replayPrivatePrograms_models store rows layout number values paid n hn _ _
    (nestedLeaves_within view _ n flat initial leaf) q

/-- At the terminal of the actual inner execution, every private site
realizes its physical table on the true flattened copy ports. -/
theorem flatPrivatePrograms_models (paid : ∀ i, values (number i) = e.entry i)
    (flat : Fin (k^b) → A 0) (initial : ∀ z, Site.Programs (view 0 (flat z)).pack.layout)
    (leaf : ∀ z, layout.models F store rows values 0 (flat z) (initial z)) (q : F.Hist flat) :
    let x := RowTrace.state F.system b le_rfl (leavesEquiv k _ b flat) q
    let p := (F.terminal flat q).pack
    Site.Programs.FieldModels (flattenPack b p) (layout.edges b x) (Flat.portRows b (rows.ports b))
      (F.flatPrivatePrograms store rows number flat initial q) values := by
  intro x p
  let src := nestedPrivatePrograms (fun z => (view 0 z).pack) b flat initial
  let prog := F.replayPrivatePrograms store rows number b le_rfl (leavesEquiv k _ b flat) src q
  have hm : Site.Programs.FieldModels p (layout.edges b x) (rows.ports b) prog values :=
    F.joined_replay_models store rows layout number values paid b le_rfl flat initial leaf q
  intro v
  refine ⟨(hm v).1,?_⟩
  exact Site.Models.flattenPack b p (layout.edges b x) (rows.ports b) v (prog v).program
    (prog v).size (fieldWeight values) (hm v).2

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedOuterCompilerRows

/-! # Compiler rows of every attained outer history

The selected epoch first subdivides its real child networks, then executes
the chosen normalized histories and returns their flat private banks.
Throughout the outer recursion the public row count, one-copy table size,
relative field scale and global ID scale retain their initial uniform bounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing

namespace Subdivision

open Shortening

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (route : N.WireRoutes) (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide route).Edge ↪ Fin n)
    (portID : P ↪ Fin np)

/-- Subdivision leaves inherited box tables in place, and its newly born
equality relays have empty box lists. -/
theorem subdividePrivatePrograms_splitFields {V U : ℕ} (prior : Site.Programs N)
    (h : ∀ v, (prior v).program.SplitFields V U) (z : (N.subdivide route).Site) :
    (subdividePrivatePrograms N route oldID newID portID prior z).program.SplitFields V U := by
  rcases z with v | j
  · exact h v
  · intro fs hs
    exact False.elim (List.not_mem_nil hs)

end Subdivision

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxRecDepth 2500
set_option maxHeartbeats 1800000

universe u

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

/-- Transporting the actual site family to an equal stored layout preserves
every pointwise property of its executable programs. -/
theorem samePrivatePrograms_forall (Q : Site → Prop) {N M : Network D P bits} (h : N = M) (old : Site.Programs N)
    (good : ∀ v, Q (old v).program) : ∀ v, Q (samePrivatePrograms h old v).program := by
  subst M
  exact good

variable {m start T : ℕ} [NeZero D] {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

/-- Every physically subdivided child enters its actual inner epoch with
the same fixed row bounds and local/global scalar scales. -/
theorem installedPrivatePrograms_compilerFields {L U : ℕ}
    (h : ∀ j v, (old j v).program.CompilerFields e L U) (i : Fin (fan S)) :
    ∀ v, (E.installedPrivatePrograms rows c old i v).program.CompilerFields e L U := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  let Q := fun s : Site => s.CompilerFields e L U
  have priorBound := samePrivatePrograms_forall Q orig (old i) (h i)
  let src : Site.Programs (P := Port S.fanIn (Port (fan S) P t) 0) a.pack.layout :=
    changePrivateInstance a.pack.layout prior
  let sub := Subdivision.subdividePrivatePrograms (P := Port S.fanIn (Port (fan S) P t) 0)
    a.pack.layout (a.routes.routes S.radius) raw.edge new.edge (rows.ports 0) src
  have localBound (v) : Q (src v).program := priorBound v
  have subBound (z) : Q (sub z).program :=
    ⟨Subdivision.subdividePrivatePrograms_compilerRows (P := Port S.fanIn (Port (fan S) P t) 0)
        a.pack.layout (a.routes.routes S.radius) raw.edge new.edge (rows.ports 0) e src (fun v => (localBound v).1) z,
      Subdivision.subdividePrivatePrograms_splitFields (P := Port S.fanIn (Port (fan S) P t) 0)
        a.pack.layout (a.routes.routes S.radius) raw.edge new.edge (rows.ports 0) src (fun v => (localBound v).2) z⟩
  exact samePrivatePrograms_forall (P := Port S.fanIn (Port (fan S) P t) 0) Q saved sub subBound

/-- Actual output at a selected outer histogram, after the independent child
subdivisions, the entire inner history and the final flat port transport. -/
theorem privatePrograms_compilerFields {L U : ℕ} (number : e.Entry → ℕ)
    (hL : tableLimit e ≤ L) (ids : ∀ z, number z ≤ U) (h : ∀ j v, (old j v).program.CompilerFields e L U)
    (q : E.F.Hist (E.run c).flat) : ∀ v, (E.privatePrograms rows c old number q v).program.CompilerFields e L U := by
  let src := E.installedPrivatePrograms rows c old
  let flat := (E.run c).flat
  have ini := E.installedPrivatePrograms_compilerFields rows c old h
  have shapes := E.F.flatPrivatePrograms_compilerRows E.saveNames rows number flat src q (fun i v => (ini i v).1)
  have fields := E.F.flatPrivatePrograms_splitFields E.saveNames rows number flat src q hL ids (fun i v => (ini i v).2)
  exact fun v => ⟨shapes v,fields v⟩

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)

omit [∀ t, Fintype (W t)] in
private theorem choice_forall {n : ℕ} (Q : Site → Prop) {Z Y : ProfileSum (Admissible good (n+1))}
    (h : Z = Y) (prog : ∀ q : Y.Index, Site.Programs (Y.term q).val.pack.layout)
    (ok : ∀ q v, Q (prog q v).program) :
    ∀ q v, Q ((Eq.mpr (congrArg (fun z => ∀ q : z.Index, Site.Programs (z.term q).val.pack.layout) h) prog) q v).program := by
  subst Z
  exact ok

/-- The public branch at a live outer depth is the selected epoch's
concrete histogram. Any pointwise property proved on that epoch's output
holds on the transported private program. -/
theorem stepPrivatePrograms_forall (Q : Site → Prop) {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout)
    (step : ∀ q v, Q ((M n hn).privatePrograms (rows n hn) c old number q v).program) :
    ∀ (q : (M.epoch n c).Index) v, Q ((M.stepPrivatePrograms rows number hn c old q v).program) := by
  let E := M n hn
  have live : M.epoch n c = E.choice c := dite_eq_left hn
  exact choice_forall Q live (E.privatePrograms (rows n hn) c old number) step

/-- The selected live branch of one outer step preserves all compiler field
bounds on its actual returned site programs. -/
theorem stepPrivatePrograms_compilerFields {n L U : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout) (hL : tableLimit e ≤ L)
    (ids : ∀ z, number z ≤ U) (prior : ∀ j v, (old j v).program.CompilerFields e L U) :
    ∀ (q : (M.epoch n c).Index) v, (M.stepPrivatePrograms rows number hn c old q v).program.CompilerFields e L U := by
  exact M.stepPrivatePrograms_forall rows number (fun s => s.CompilerFields e L U) hn c old
    ((M n hn).privatePrograms_compilerFields (rows n hn) c old number hL ids prior)

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- Induction through the actual outer epoch ordinals. Every independent
child supplies its own previous site program at its own selected history. -/
theorem historyPrivatePrograms_forall (Q : ℕ → Site → Prop)
    (step : ∀ (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
      (old : ∀ j, Site.Programs (c j).val.pack.layout), (∀ j v, Q n (old j v).program) →
      ∀ q v, Q (n+1) ((M n hn).privatePrograms (rows n hn) c old number q v).program)
    (initial : ∀ v, Q 0 (base v).program) (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index) :
    ∀ v, Q n ((M.historyPrivatePrograms rows number bottom base n hn q v).program) := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    exact M.stepPrivatePrograms_forall rows number (Q (n+1)) (Nat.lt_of_succ_le hn) _ _
      (step n (Nat.lt_of_succ_le hn) _ _ (fun j => ih (Nat.le_of_succ_le hn) (q.1 j))) q.2

/-- All sites in all actual attained outer histories receive the uniform
bounds of the input family. The width and table constants precede the depth,
the histogram choices, and the final site. -/
theorem historyPrivatePrograms_compilerFields {L U : ℕ} (hL : tableLimit e ≤ L) (ids : ∀ z, number z ≤ U)
    (initial : ∀ v, (base v).program.CompilerFields e L U) (n : ℕ) (hn : n ≤ T)
    (q : (packHistory bottom M.epoch n).Index) :
    ∀ v, (M.historyPrivatePrograms rows number bottom base n hn q v).program.CompilerFields e L U := by
  exact M.historyPrivatePrograms_forall rows number bottom base (fun _ s => s.CompilerFields e L U)
    (fun n hn c old prior => (M n hn).privatePrograms_compilerFields (rows n hn) c old number hL ids prior)
    initial n hn q

/-- On the owner-sorted directory of any attained outer history, the
public profile checker, record serializer, and private box serializer all
receive the bounds proved for that very history. Final incidence bindings
and arbitrary physical placement offsets are included in the statement. -/
theorem historyDirectory_compilerFields {L U : ℕ} (hL : tableLimit e ≤ L) (ids : ∀ z, number z ≤ U)
    (initial : ∀ v, (base v).program.CompilerFields e L U) (n : ℕ) (hn : n ≤ T)
    (q : (packHistory bottom M.epoch n).Index) :
    let N := ((packHistory bottom M.epoch n).term q).val.pack.layout
    let state := fun v => (M.historyPrivatePrograms rows number bottom base n hn q v).program
    ∀ {ns ne np : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
      (portID : Port (fan S) P n ↪ Fin np) (owner : Fin ns → ℕ) (cell : N.Site → ℕ)
      (c : ℕ) (reports : List (List ℕ)),
      let dir := FinalCell.directory owner N cell siteID edgeID portID state c reports
      dir.ProfileWidths ∧ (∀ r ∈ dir.records, (CellSparse.Packet.record r).length ≤ 16*(e.count+1)) ∧
        ∀ fs ∈ dir.boxes, ∀ f ∈ fs, f.TableBound (tableLimit e) ∧ f.FieldBound L ∧ f.IDBound U := by
  intro N state ns ne np siteID edgeID portID owner cell c reports dir
  have h := M.historyPrivatePrograms_compilerFields rows number bottom base hL ids initial n hn q
  have ht := sortedDirectory_tableBound N cell siteID edgeID portID owner state c reports (fun v => (h v).1.2.2)
  have hf := sortedDirectory_splitFields N cell siteID edgeID portID owner state c reports (fun v => (h v).2)
  exact ⟨FinalCell.directory_profileWidths owner N cell siteID edgeID portID state c reports
      (fun v _ => (h v).1.1),
    FinalCell.directory_rowBound owner N cell siteID edgeID portID state c reports (by omega)
      (fun v _ => (h v).1.2.1),fun fs hx f hy => ⟨ht fs hx f hy,hf fs hx f hy⟩⟩

end Machine

end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistorySignFree

/-! # Sign-free private factors along the true selected histories

The crossing identity's scalar is read through its reported entry ID. No
negative local multiplier is introduced by retaining a source program,
installing a paid site, subdividing a cable, or flattening the selected banks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide routes).Edge ↪ Fin n)
    (portID : P ↪ Fin np)

/-- The selected original sites retain their one-copy factors, and each new
hop is a pure equality with an empty factor list. -/
theorem subdividePrivatePrograms_signFree (prior : Site.Programs N) (h : ∀ v, (prior v).program.SignFree)
    (z : (N.subdivide routes).Site) :
    (subdividePrivatePrograms N routes oldID newID portID prior z).program.SignFree := by
  rcases z with v | j
  · exact h v
  · intro fs hs
    exact False.elim (List.not_mem_nil hs)

end Packing.Inherited.Subdivision

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Shortening.CombiningStep
open Diagonal.ExternalSew Diagonal.CellEntries Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D m k d d' : ℕ} [NeZero D] {P I K B : Type} [Fintype P] [Fintype I] [Fintype B] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (e : PaidIdentity K D m) (s : Stage m B d' child) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : (Fin k × P) ↪ Fin np)
    (seedName : ((I → Deck (d'+1)) × B) → ℕ) (position : e.Entry → ℕ)

namespace Stage

/-- At each retained or fresh site, the executable program on this attained
histogram uses only sign-free factors. -/
theorem privatePrograms_signFree (prior : ∀ j v, (old j v).program.SignFree)
    (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old siteID edgeID portID seedName position v).program.SignFree := by
  rw [s.privatePrograms_program e q old siteID edgeID portID seedName position v]
  exact roundSites_signFree e s.input s.label s.perm s.orient (0,false) q seedName position
    siteID edgeID portID _ _ (fun u => prior u.1 u.2) v

end Stage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {Bin : Fin rounds → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : Program (B := Bin) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- Every site of the true selected dense replay preserves the absence of a
local sign factor from the original independent banks. -/
theorem replayPrivatePrograms_signFree (n : ℕ) (hn : n ≤ rounds) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (bottom : ∀ v, (initial v).program.SignFree) (q : (F.system.histories n hn a).Index) :
    ∀ v, (F.replayPrivatePrograms store rows number n hn a initial q v).program.SignFree :=
  F.replayPrivatePrograms_induction store rows number (fun _ s => s.SignFree)
    (fun i c q old h => (F.stage i c).privatePrograms_signFree e q old (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number h) n hn a initial bottom q

/-- Flattening the actual bank histories in their copy order retains sign-free
private factors at every returned site. -/
theorem flatPrivatePrograms_signFree (flat : Fin (k^rounds) → A 0)
    (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout) (q : F.Hist flat)
    (base : ∀ i v, (initial i v).program.SignFree) :
    ∀ v, (F.flatPrivatePrograms store rows number flat initial q v).program.SignFree :=
  F.replayPrivatePrograms_signFree store rows number rounds le_rfl (leavesEquiv k _ rounds flat)
    (nestedPrivatePrograms _ _ flat initial)
    (nestedPrivatePrograms_forall (fun x => (view 0 x).pack) Site.SignFree _ flat initial base) q

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFragmentRestore

/-! # Reading occupied and omitted bits after the private sparse-input expansion

The dense index of a span bit is its logical start plus its lane. Only gaps
are filled with zero, and the unexpanded report suffix follows the bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

private theorem ordered_mem_start {width pos : ℕ} {ss : List Span} (h : Ordered width pos ss)
    {s : Span} (mem : s ∈ ss) : pos ≤ s.start := by
  induction ss generalizing pos with
  | nil => simp at mem
  | cons a ss ih =>
    rcases List.mem_cons.mp mem with rfl | hs
    · exact h.1
    · exact h.1.trans ((Nat.le_add_right ..).trans (ih h.2 hs))

/-- Restoring an ordered sparse bank gives precisely the fragment bit at its
logical index. This works for both crossing-wire and free-field fragments. -/
theorem expand_span_read (width : ℕ) (tail : List Bool) {pos : ℕ} {ss : List Span}
    (order : Ordered width pos ss) {s : Span} (mem : s ∈ ss) (i : Fin s.bits.length) :
    (expand width tail pos ss)[s.start+i.val-pos]? = some s.bits[i.val] := by
  induction ss generalizing pos with
  | nil => simp at mem
  | cons a ss ih =>
    rcases List.mem_cons.mp mem with rfl | hs
    · have lo := order.1
      rw [expand,List.append_assoc,List.getElem?_append_right (by simp only [List.length_replicate]; omega),
        List.length_replicate,show s.start+i.val-pos-(s.start-pos) = i.val by omega,
        List.getElem?_append_left i.isLt,List.getElem?_eq_getElem i.isLt]
    · have before := order.1
      have hit := ordered_mem_start order.2 hs
      change a.start+a.bits.length ≤ s.start at hit
      rw [expand,List.getElem?_append_right (by
        simp only [List.length_append,List.length_replicate]
        omega),List.length_append,List.length_replicate]
      have loc : s.start+i.val-pos-(a.start-pos+a.bits.length) = s.start+i.val-a.stop := by
        unfold Span.stop
        omega
      rw [loc]
      exact ih order.2 hs

/-- Every logical supplied index outside all transmitted spans is restored as
zero, independent of the report data. -/
theorem expand_gap_read (width : ℕ) (tail : List Bool) {pos index : ℕ} {ss : List Span}
    (order : Ordered width pos ss) (lo : pos ≤ index) (hi : index < width)
    (miss : ∀ s ∈ ss, ¬(s.start ≤ index ∧ index < s.stop)) :
    (expand width tail pos ss)[index-pos]? = some false := by
  induction ss generalizing pos with
  | nil =>
    rw [expand,List.getElem?_append_left (by simp only [List.length_replicate]; omega),List.getElem?_replicate]
    simp [show index-pos < width-pos by omega]
  | cons s ss ih =>
    have before := order.1
    by_cases lt : index < s.start
    · rw [expand,List.append_assoc,List.getElem?_append_left (by simp only [List.length_replicate]; omega),
        List.getElem?_replicate]
      simp [show index-pos < s.start-pos by omega]
    · have past : s.stop ≤ index := by
        have := miss s List.mem_cons_self
        omega
      have hp : s.start+s.bits.length ≤ index := past
      rw [expand,List.getElem?_append_right (by simp only [List.length_append,List.length_replicate]; omega),
        List.length_append,List.length_replicate,
        show index-pos-(s.start-pos+s.bits.length) = index-s.stop by unfold Span.stop; omega]
      exact ih order.2 past fun a ha => miss a (List.mem_cons_of_mem _ ha)

end RoutingISA.SparseExterior

namespace Diagonal.ExternalSew.Fragments

open Packing.Directory BorderVNP.Cube RoutingISA.SparseExterior

variable {R r w link V g entries desc : ℕ}

/-- On a genuinely used grouped input, the private restoration of the three
physical fragment passes reads the original bit of the receiving cell. -/
theorem expand_free_lane_read (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (pp lp : ℕ → ℕ × ℕ) (supplied : ℕ → ℕ)
    (fit : ∀ a : FreeBlock R V, let dest := lp (a.1.val*V+a.2.val); dest.2+g ≤ supplied dest.1)
    (l : HostScatter.Layout) (m : ℕ → ℕ) (data : ℕ → ℕ → Bool) (z : FreePort R r w) (tail : List Bool) :
    let pos := laneAddress lp (freeLane hg room z)
    let ss := spans (stream l m supplied ((freeDirectory R r w link V g entries desc).directory pp lp)) data pos.1
    Ordered (supplied pos.1) 0 ss → (expand (supplied pos.1) tail 0 ss)[pos.2]? = some (data pos.1 pos.2) := by
  intro pos ss order
  obtain ⟨s,mem,i,addr,_,bit⟩ := spans_free_lane (entries := entries) (desc := desc)
    hg room pp lp supplied fit l m data z
  have hs : s ∈ ss := mem
  have read := expand_span_read (supplied pos.1) tail order hs i
  simpa only [Nat.sub_zero,addr,bit] using read

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM

/-! # Exact enriched pack histories in the copied physical common header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open VPVNP BurstRAM VerifierNetwork RoutingISA Crossing BorderVNP.Epoch BorderVNP.Epoch.Round
open Cover Shortening Packing Catalog Adaptive PublicCapacity TeamContraction JointHeader
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
    [∀ t, Fintype (W t)] {deep : S.floor+1+S.drop*T ≤ start}
    {good : ∀ t, State S start P bits shape W t → Prop}
    {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ} (M : Machine deep good V w)
    {X : Type*} [Fintype X] {reserve rw : ℕ}
    (leaf : Admissible good 0) (bottom : VerifierNetwork.Frame X (W 0)) (x : X → Bool)
    (initial : bottom.eval x = leaf.val.words)
    (widths : ℕ → ℕ) (order : ∀ j, Guess S start w j ≃ Fin (widths j))
    (fits : broadcastWidth (fan S) widths T ≤ reserve)

local notation "code" => M.nativeCode leaf bottom x initial widths order fits
local notation "ord" => broadcastOrder (fan S) widths order T
local notation "hist" => compile M.steps T le_rfl (repeatLeaf (fan S) bottom T)
local notation "valid" => validProfile ord fits (fun q => VerifierNetwork.Frame.eval hist (Sum.elim x q) (Sum.inr ()) = true)

/-- The sole original pack history matching a returning physical header, and
the exact complete terminal words reconstructed from its RAM addresses. -/
theorem decode_profile_RAM (mem : Memory rw) (base : ℕ) (passed : valid (profileRAM mem base)) :
    let q := (code).symm ⟨profileRAM mem base,passed⟩
    (∃! i, (code i).val = profileRAM mem base) ∧
      output M.steps T le_rfl (repeatLeaf (fan S) bottom T) x (readProfile ord fits (profileRAM mem base)) =
        ((packHistory leaf M.epoch T).term q).val.words := by
  intro q
  have eqv : code q = ⟨profileRAM mem base,passed⟩ := (code).apply_symm_apply _
  refine ⟨⟨q,congrArg Subtype.val eqv,fun i hi => (code).injective (Subtype.ext (hi.trans (congrArg Subtype.val eqv).symm))⟩,?_⟩
  have state := M.nativeCode_state leaf bottom x initial widths order fits q
  change output M.steps T le_rfl (repeatLeaf (fan S) bottom T) x (readProfile ord fits (code q).val) = _ at state
  rwa [eqv] at state

/-- A canonical transmitted history is decoded back to itself after the real
positive-width header copy. The arbitrary declaration, claim and padding fields
are all outside the occupied profile addresses. -/
theorem copied_profile_RAM {R d base tallyBits extra : ℕ} {mem : Memory rw} (hw : 0<rw)
    (q : (packHistory leaf M.epoch T).Index) (decl : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt mem base (padded (evaluation (List.ofFn (code q).val ++ decl) tallyBits claims) extra)) :
    (∃ passed : valid (profileRAM mem base), (code).symm ⟨profileRAM mem base,passed⟩ = q) ∧
      output M.steps T le_rfl (repeatLeaf (fan S) bottom T) x (readProfile ord fits (profileRAM mem base)) =
        ((packHistory leaf M.epoch T).term q).val.words := by
  have h := profileRAM_eq_of_copy hw (code q).val decl claims copy
  have pass : valid (profileRAM mem base) := h ▸ (code q).property
  have back : (code).symm ⟨profileRAM mem base,pass⟩ = q :=
    (code).injective (((code).apply_symm_apply _).trans (Subtype.ext h))
  exact ⟨⟨pass,back⟩,back ▸ (M.decode_profile_RAM leaf bottom x initial widths order fits mem base pass).2⟩

/-- Every exported sparse geometry word uses the true terminal pin assignment
for the same decoded original history. The surrounding public pins are the
actual copied header, including its forced zero padding. -/
theorem emitted_profile_RAM {o b : ℕ} (mem : Memory rw) (base : ℕ)
    (passed : valid (profileRAM mem base)) (emit : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ W T) (Fin o × Fin b)) :
    let q := (code).symm ⟨profileRAM mem base,passed⟩
    ∀ i, emittedWords hist ord fits emit x (profileRAM mem base) i =
      ParseBatchSort.value (fun j => emit.eval
        (Sum.elim (Sum.elim x (profileRAM mem base)) ((packHistory leaf M.epoch T).term q).val.words) (i,j)) := by
  intro q i
  exact M.nativeCode_emittedWords leaf bottom x initial widths order fits emit
    (congrArg Subtype.val ((code).apply_symm_apply ⟨profileRAM mem base,passed⟩)) i

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryProjectedProfile

/-! # Original profile codes and augmented physical outputs on every shared input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open VPVNP BurstRAM VerifierNetwork RoutingISA RoutingISA.Evaluator Crossing BorderVNP.Epoch BorderVNP.Epoch.Round
open Cover Shortening Packing Catalog Adaptive PublicCapacity DiagonalResidueRAM
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W A : ℕ → Type}
    [∀ t, Fintype (W t)] [∀ t, Fintype (A t)] {deep : S.floor+1+S.drop*T ≤ start}
    {good : ∀ t, State S start P bits shape W t → Prop}
    {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ} (M : Machine deep good V w)

variable {X : Type*} [Fintype X] {reserve o b rw : ℕ}
variable (leaf : Admissible good 0) (bottom : VerifierNetwork.Frame X (W 0)) (x : X → Bool)
variable (initial : bottom.eval x = leaf.val.words)
variable (widths : ℕ → ℕ) (order : ∀ j, Guess S start w j ≃ Fin (widths j))
variable (fits : broadcastWidth (fan S) widths T ≤ reserve)

/-- Equality of the two physical guard predicates, including the canonical padding test. -/
theorem projected_profile_valid (pick : ∀ j, W j → A j) (aug : Steps (fan S) T A (Guess S start w))
    (project : StepsProject pick aug M.steps) (front : VerifierNetwork.Frame X (A 0))
    (front_eq : front.eval x ∘ pick 0 = bottom.eval x) (profile : Fin reserve → Bool) :
    let ord := broadcastOrder (fan S) widths order T
    validProfile ord fits (fun g => flag aug T le_rfl (repeatLeaf (fan S) front T) x g = true) profile ↔
      validProfile ord fits (fun g => flag M.steps T le_rfl (repeatLeaf (fan S) bottom T) x g = true) profile := by
  intro ord
  apply and_congr _ Iff.rfl
  exact iff_of_eq (congrArg (· = true)
    (project.repeatLeaf T le_rfl front bottom x x front_eq (readProfile ord fits profile)).2)

/-- The original chronological bit code enumerates all physically accepted
augmented profiles, with exactly the same reserved word. -/
noncomputable def projectedNativeCode (pick : ∀ j, W j → A j) (aug : Steps (fan S) T A (Guess S start w))
    (project : StepsProject pick aug M.steps) (front : VerifierNetwork.Frame X (A 0))
    (front_eq : front.eval x ∘ pick 0 = bottom.eval x) :
    (packHistory leaf M.epoch T).Index ≃ {profile : Fin reserve → Bool //
      validProfile (broadcastOrder (fan S) widths order T) fits
        (fun g => flag aug T le_rfl (repeatLeaf (fan S) front T) x g = true) profile} :=
  (M.nativeCode leaf bottom x initial widths order fits).trans
    (Equiv.subtypeEquivRight fun profile =>
      (M.projected_profile_valid bottom x widths order fits pick aug project front front_eq profile).symm)

/-- Reserve decoding followed by the actual augmented circuit gives the field
array emitted on the original choice tuple. -/
theorem projected_emittedWords (aug : Steps (fan S) T A (Guess S start w)) (front : VerifierNetwork.Frame X (A 0))
    (emit : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ A T) (Fin o × Fin b))
    {profile : Fin reserve → Bool} {q : (packHistory leaf M.epoch T).Index}
    (eq : (M.nativeCode leaf bottom x initial widths order fits q).val = profile) (i : Fin o) :
    emittedWords (compile aug T le_rfl (repeatLeaf (fan S) front T)) (broadcastOrder (fan S) widths order T)
      fits emit x profile i = ParseBatchSort.value (fun j => emit.eval (Sum.elim (Sum.elim x profile)
        (output aug T le_rfl (repeatLeaf (fan S) front T) x (M.packBits leaf T le_rfl q))) (i,j)) := by
  subst profile
  change ParseBatchSort.value (fun j => emit.eval (Sum.elim (Sum.elim x _)
    (output aug T le_rfl (repeatLeaf (fan S) front T) x (readProfile _ fits _))) (i,j)) = _
  rw [M.nativeCode_readProfile]

/-- The complete augmented profile program accepts precisely the original codes,
including the test on unused profile slots. It emits its own extra terminal
fields on the same chronological choices, with all true pin traces and costs. -/
theorem projected_native_profile_outputs (pick : ∀ j, W j → A j) (aug : Steps (fan S) T A (Guess S start w))
    (project : StepsProject pick aug M.steps) (front : VerifierNetwork.Frame X (A 0))
    (front_eq : front.eval x ∘ pick 0 = bottom.eval x)
    (emit : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ A T) (Fin o × Fin b))
    (profile : Fin reserve → Bool) (body : Code) (guesses : ℕ) (pub : Arg → Word rw) (mac : TeamOpcode.Macros rw 8)
    (bank : Bank rw) (mem : Memory rw) (time dest : ℕ) {resident : (Fin guesses → Bool) → Memory rw → Prop} :
    let history := compile aug T le_rfl (repeatLeaf (fan S) front T)
    let ord := broadcastOrder (fan S) widths order T
    let ok := validProfile ord fits (fun g => history.eval (Sum.elim x g) (.inr ()) = true) profile
    let code := M.nativeCode leaf bottom x initial widths order fits
    ProfilePaths body guesses pub mac bank mem ok time dest (emittedWords history ord fits emit x profile) resident →
    (Nonempty (Returns body pub mac bank mem) ↔ ∃! q, (code q).val = profile) ∧
    ∀ q, (code q).val = profile → ∃ E : (Fin guesses → Bool) ≃ Returns body pub mac bank mem, ∀ g,
      (E g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost (E g).val.1 ≤ time ∧
      signedWeight (E g).val.1 = 1 ∧ resident g (E g).val.2.2 ∧ ∀ i,
      readings (E g).val.2.2 (dest+i.val) = ParseBatchSort.value (fun j => emit.eval
        (Sum.elim (Sum.elim x profile) (output aug T le_rfl (repeatLeaf (fan S) front T) x (M.packBits leaf T le_rfl q))) (i,j)) := by
  intro history ord ok code paths
  have valid : ok ↔ ∃! q, (code q).val = profile := by
    exact (M.projected_profile_valid bottom x widths order fits pick aug project front front_eq profile).trans
      (M.nativeCode_valid leaf bottom x initial widths order fits profile)
  refine ⟨paths.passes.trans valid,fun q eq => ?_⟩
  have accepted : ok := valid.mpr ⟨q,eq,fun p hp => code.injective (Subtype.ext (hp.trans eq.symm))⟩
  obtain ⟨E,eff⟩ := paths.outputs accepted
  refine ⟨E,fun g => ⟨(eff g).1,(eff g).2.1,(eff g).2.2.1,paths.memory (E g) g (eff g).1,fun i => ?_⟩⟩
  exact ((eff g).2.2.2 i).trans (M.projected_emittedWords leaf bottom x initial widths order fits aug front emit eq i)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryDemandPublication

/-! # The positive demand directory on each real chosen profile return

The actual return carries the installed ordinary and extended scalar words, the emitted
28 controls, and the final placement image. Both native placement passes continue from
that return's registers and memory, with no further profile choice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA RoutingISA.Evaluator Crossing GeometryFrameEncoding
open Packing Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport TeamContraction.ProcessorSlots
open DiagonalResidueRAM

variable {K s m n C d k b W o guesses time origin dg : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {S Z : Type*} [Fintype S] [Fintype Z]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
/-- On every accepting execution of the real profile reader, the private prefix and
directory scanner publish exactly the chosen physical rows into the reserved workspace.
The initial scalar words are decoded from the actual startup. -/
theorem profile_demand_publication (D : Directory.Layout) (N : Network K P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : CellAddressCircuit.Fields s m n C d k b (S ⊕ Bool)) (source : Frame Z S) (input : Z → Bool)
    (rep : CellAddressPhysical.Represents N cell aux siteID edgeID portID F ((withSewnFields source).eval input))
    (ids : ∀ c, (F.cells c).val = c.val) (wireFit : ∀ c,
      CellAddresses.guessedSize N cell c+CellAddresses.siteSize N cell c aux+CellAddresses.suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (width : b ≤ W) (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (controls : Fin 28 → Fin (2^b)) (rest : Frame (S ⊕ Bool) (Outputs o b))
    (arena : StartupArena) (team : Fin arena.teams) (slot : ℕ) (p : ReferencePacket W dg)
    (other : Arg → Word W) (body : Code) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (mem : Memory W) (ok : Prop)
    {PF : Pins.ProcessorFields (arena.operands team slot p).layout} (frame : BroadcastFrame) (A : AdviceLayout)
    (headerBits : List Bool) (extent : ℕ) :
    let a := D.teams*D.sites
    let B := arena.operands team slot p
    let pub := B.bank (core (withDemandBase other arena.next) origin m C)
    let words := fun i => ParseBatchSort.value (fun j => (controlEmitter F hk (siteID ∘ original) (portID ∘ live)
      rest source controls).eval input (i,j))
    let resident := fun g after => BootResidence (F:=PF) (k:=guesses) arena team slot p frame A pub mac headerBits mem bank g after ∧
      Header arena.frame origin m C D.entries (readings after) ∧
      readings after (arena.frame+92) = controlsBase origin m C D.entries a ∧ DirectoryHeader D arena.frame after
    let q := privateLayout arena.frame origin m C D.entries D.description (controls 8).val
    let t := bases origin m C D.entries
    ProfilePaths body guesses pub mac bank mem ok time origin words resident →
    B.Fits W → D.teams = B.layout.teams ∧ D.processors = B.layout.processors ∧
      D.literal = B.layout.literal ∧ D.link = B.layout.link →
    D.DestinationBounds → 0 < D.teams → 0 < D.fields → D.processors ≤ D.sites → D.entries ≤ a →
    arena.next+7*D.candidates ≤ origin → controlsBase origin m C D.entries a+8 < 2^W →
    (∀ c, CellAddresses.suppliedSize N cell c+(controls 8).val+D.entries*D.description ≤ extent) →
    Directory.ISA.wordBound (Directory.ISA.placementBound D t.privatePairs t.livePairs extent) < 2^W →
    ∀ v : Returns body pub mac bank mem, ∃ (es fs : List (TeamRAM.Event W)) (z u : Bank W) (mid : Memory W),
      let rows := D.directory (Directory.ISA.placement (readings mid) t.privatePairs)
        (Directory.ISA.placement (readings mid) t.livePairs)
      let result := Directory.ISA.publish mid arena.frame arena.next rows
      Runs pub mac PrivatePlacement.program v.val.2.1 v.val.2.2 es z mid ∧
      q.Image (readings v.val.2.2) D.entries (readings mid) ∧
      Runs pub mac Directory.ISA.program z mid fs u result ∧
      Runs pub mac (.seq PrivatePlacement.program Directory.ISA.program) v.val.2.1 v.val.2.2 (es++fs) u result ∧
      traceCost (es++fs) ≤ deliveryScanTicks D.entries D.teams D.sites ∧
      ∀ ev ∈ es++fs, ev.choices = [] ∧ ev.sign = .plus := by
  intro a B pub words resident q t paths fit dims bounds teams fields sites originalCap reserve controlRoom cap wordRoom v
  obtain ⟨E,effects⟩ := paths.outputs (paths.passes.mp ⟨v⟩)
  obtain ⟨g,rfl⟩ := E.surjective v
  let h := E g
  obtain ⟨⟨_,z,saved,_,boot,kept⟩,header,ptr,ext⟩ := paths.memory h g (effects g).1
  have same : (pub 0).val = arena.frame := B.frameBase_word _ fit
  have first := (resident_frames arena team slot p (Pins.extendGuess g) same boot kept).1
  have low : arena.frame+112 ≤ arena.next := by
    dsimp [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
    omega
  have nextRoom : arena.next < 2^W :=
    ((Nat.le_add_right ..).trans reserve).trans_lt
      ((show origin ≤ controlsBase origin m C D.entries a by dsimp [controlsBase,bases]; omega).trans_lt (by omega))
  have ext' : DirectoryHeader D (pub 0).val h.val.2.2 := same ▸ ext
  obtain ⟨shape,base⟩ := decoded_demand_header D B other arena.next origin m C h.val.2.2 dims fit nextRoom fields first ext'
  obtain ⟨img,_,control⟩ := profile_controls F hk (siteID ∘ original) (portID ∘ live) rest source controls input
    origin h.val.2.2 width (effects g).2.2.2
  have run := img.publish_directory D N cell aux siteID edgeID portID F rep ids wireFit original live
    origin arena.next (controls 8).val extent pub mac h.val.2.1 h.val.2.2 (same ▸ header) shape base
    (by rw [same,ptr]; exact control 8) (by rw [same,ptr]; exact controlRoom)
    (by rw [same]; omega) reserve bounds teams fields sites originalCap cap wordRoom
  simpa only [same] using run

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
