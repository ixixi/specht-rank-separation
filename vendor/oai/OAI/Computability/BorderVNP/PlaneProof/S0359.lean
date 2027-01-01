module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0350
public import OAI.Computability.BorderVNP.PlaneProof.S0351
public import OAI.Computability.BorderVNP.PlaneProof.S0342
public import OAI.Computability.BorderVNP.PlaneProof.S0302
public import OAI.Computability.BorderVNP.PlaneProof.S0332
public import OAI.Computability.BorderVNP.PlaneProof.S0271
public import OAI.Computability.BorderVNP.PlaneProof.S0341
public import OAI.Computability.BorderVNP.PlaneProof.S0311
public import OAI.Computability.BorderVNP.PlaneProof.S0256
public import OAI.Computability.BorderVNP.PlaneProof.S0292
public import OAI.Computability.BorderVNP.PlaneProof.S0349
public import OAI.Computability.BorderVNP.PlaneProof.S0301
public import OAI.Computability.BorderVNP.PlaneProof.S0259
public import OAI.Computability.BorderVNP.PlaneProof.S0343
public import OAI.Computability.BorderVNP.PlaneProof.S0323
public import OAI.Computability.BorderVNP.PlaneProof.S0330

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryCompilerRows

/-! # Fixed compiler rows through the actual selected private history

Every attained child carries its own executable private programs. A public
crossing stage installs their retained and fresh site programs, and the dense
save reorders the cables. Induction on the actual histogram trace carries the
fixed row bounds through both operations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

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

/-- Each private lineage exposes precisely the executable retained or born
site installed at its true host by the crossing stage. -/
theorem privatePrograms_program (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old siteID edgeID portID seedName position v).program =
      roundSites e s.input s.label s.perm s.orient (0,false) q seedName position siteID edgeID portID
        (fun u => (old u.1 u.2).program)
        (fun u => Layer.orderedCuts s.input (CutCircuit.denseRows (raw child).layout s.slot) portID
          u e s.label s.perm seedName s.orient (0,false) q edgeID) v := by
  rcases v with oldV | fresh <;> rfl

set_option maxHeartbeats 1800000 in
/-- On each attained histogram, every current site is exactly the installed
site of the selected crossing, with the same fixed compiler bounds. -/
theorem privatePrograms_compilerRows (prior : ∀ j v, ((old j v).program).CompilerRows e)
    (v : (s.result e q).pack.layout.Site) :
    ((s.privatePrograms e q old siteID edgeID portID seedName position v).program).CompilerRows e := by
  rw [s.privatePrograms_program e q old siteID edgeID portID seedName position v]
  exact roundSites_compilerRows e s.input s.label s.perm s.orient (0,false) q seedName position
    siteID edgeID portID _ _ (fun u => prior u.1 u.2) v

/-- The local scalar address and global signed ID scales hold on each
selected installed one-copy table. -/
theorem privatePrograms_splitFields {V U : ℕ} (localSize : tableLimit e ≤ V)
    (globalIDs : ∀ z, position z ≤ U) (prior : ∀ j v, (old j v).program.SplitFields V U)
    (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old siteID edgeID portID seedName position v).program.SplitFields V U := by
  rw [s.privatePrograms_program e q old siteID edgeID portID seedName position v]
  exact roundSites_splitFields e s.input s.label s.perm s.orient (0,false) q seedName position
    siteID edgeID portID _ _ localSize globalIDs (fun u => prior u.1 u.2) v

end Stage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {Bin : Fin rounds → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : Program (B := Bin) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

omit [NeZero D] [Field K] in
private theorem carry_forall {E : ℕ} {P : Type} {b : P → ℕ} {fin fin' : Fintype P} {d : ℕ}
    (Q : Site → Prop) (p saved : PlacedPack D P b K I d) (edges : p.pack.layout.Edge ↪ Fin E)
    (h : saved = p.dense edges) (u : @Site.Programs D P fin b p.pack.layout) (good : ∀ v, Q (u v).program) :
    ∀ v, Q ((carryPrivatePrograms p saved edges h (fin' := fin') u v).program) := by
  subst saved
  exact good

set_option maxHeartbeats 1800000 in
/-- Reindexing the selected programs through the exact saved cable order
preserves any pointwise property of the executable site program. -/
theorem savePrivatePrograms_forall (Q : Site → Prop) (i : Fin rounds) (c : Fin k → A i.val)
    (q : (F.stage i c).Index e) (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
    (step : ∀ v, Q (((F.stage i c).privatePrograms e q old (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number v).program)) :
    ∀ v, Q ((F.savePrivatePrograms store rows number i c q old v).program) := by
  let st := F.stage i c
  let next := st.privatePrograms e q old (rows.sites i c q) (store.number i c q)
    (rows.ports (i.val+1)) (rows.seeds i) number
  exact carry_forall Q (st.result e q) (view (i.val+1) (F.advance i c q)) (store.number i c q)
    (store.stored i c q) next step

set_option maxHeartbeats 1800000 in
/-- A depth-indexed site invariant that holds at each selected private
transition holds on every replayed program. The induction follows the same
child and histogram indices as the native history. -/
theorem replayPrivatePrograms_induction (Q : ℕ → Site → Prop)
    (step : ∀ (i : Fin rounds) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
      (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout),
      (∀ j v, Q i.val (old j v).program) → ∀ v,
      Q (i.val+1) (((F.stage i c).privatePrograms e q old (rows.sites i c q)
        (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number v).program))
    (n : ℕ) (hn : n ≤ rounds) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (bottom : ∀ v, Q 0 (initial v).program) (q : (F.system.histories n hn a).Index) :
    ∀ v, Q n ((F.replayPrivatePrograms store rows number n hn a initial q v).program) := by
  let good := fun (i : ℕ) (x : A i) (pr : Site.Programs (view i x).pack.layout) => ∀ v, Q i (pr v).program
  apply F.replayPrivatePrograms_invariant store rows number good
    (fun i c q old prior => F.savePrivatePrograms_forall store rows number (Q (i.val+1)) i c q old
      (step i c q old prior)) n hn a initial ?_ q
  clear q hn
  induction n with
  | zero => exact bottom
  | succ n ih =>
    intro j
    exact ih (a j) (subInitial (view := view) n a initial j) (fun v => bottom ⟨j,v⟩)

set_option maxHeartbeats 1800000 in
/-- At every actual attained state, the compiler receives the same fixed
per-record and per-factor bounds chosen from the paid identity, and its
selector widths remain valid. -/
theorem replayPrivatePrograms_compilerRows (n : ℕ) (hn : n ≤ rounds) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (bottom : ∀ v, (initial v).program.CompilerRows e) (q : (F.system.histories n hn a).Index) :
    ∀ v, (F.replayPrivatePrograms store rows number n hn a initial q v).program.CompilerRows e :=
  F.replayPrivatePrograms_induction store rows number (fun _ s => s.CompilerRows e)
    (fun i c q old h => (F.stage i c).privatePrograms_compilerRows e q old (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number h) n hn a initial bottom q

/-- The same true selected history carries the separate local scalar and
global ID scales. An ID's numeric value is independent of the dimension of
the factor table containing it. -/
theorem replayPrivatePrograms_splitFields {V U : ℕ} (localSize : tableLimit e ≤ V)
    (globalIDs : ∀ z, number z ≤ U) (n : ℕ) (hn : n ≤ rounds) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (bottom : ∀ v, (initial v).program.SplitFields V U) (q : (F.system.histories n hn a).Index) :
    ∀ v, (F.replayPrivatePrograms store rows number n hn a initial q v).program.SplitFields V U :=
  F.replayPrivatePrograms_induction store rows number (fun _ s => s.SplitFields V U)
    (fun i c q old h => (F.stage i c).privatePrograms_splitFields e q old (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number localSize globalIDs h) n hn a initial bottom q

end Program

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSubdivisionGateNames

/-! # Public endpoint selectors of the subdivision writer

Each raw cable slot has a stripe of reserved hop IDs. Occupancy of the
last reserved hop distinguishes a full-length route from a direct cable.
At an original loop the old table reads the source hop. At a new equality
site the predecessor and successor use their destination and source views.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Cover Shortening Shortening.PublicCapacity CellAddressCircuit PackedHistoryCircuit.RouteRows
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0332 (src_at_old)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0351 (from_relay apart)

variable {D np extra : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits} {s : Shape}
    (old : Rows s N) (routes : N.WireRoutes) (fit : ∀ e, routes.interior e ≤ extra)
local notation "G" => N.subdivide routes

private theorem hop_name (e : N.Edge) (k : Fin (routes.interior e+1)) :
    (old.subdivide routes extra fit).edge ⟨e,k⟩ = hop (old.edge e) (k.castLE (Nat.succ_le_succ (fit e))) := Fin.ext rfl

/-- Precisely the first through last actual hops are occupied, including hop zero
of a frozen cable. A hole in the old directory has an entirely empty stripe. -/
theorem hop_live_iff (u : Fin s.edges) (k : Fin (extra+1)) :
    hop u k ∈ Set.range (old.subdivide routes extra fit).edge ↔ ∃ e : N.Edge, old.edge e = u ∧ k.val ≤ routes.interior e := by
  constructor
  · rintro ⟨⟨e,j⟩,h⟩
    have eq := (edgeIndex _ _).injective ((hop_name old routes fit e j).symm.trans h)
    have hj : j.val = k.val := congrArg (fun t => t.2.val) eq
    exact ⟨e,congrArg Prod.fst eq,hj ▸ Nat.le_of_lt_succ j.isLt⟩
  · rintro ⟨e,rfl,hle⟩
    let j : Fin (routes.interior e+1) := ⟨k.val,Nat.lt_succ_of_le hle⟩
    exact ⟨⟨e,j⟩,(hop_name old routes fit e j).trans (congrArg (hop (old.edge e)) (Fin.ext rfl))⟩

/-- The gate for a relay checks its successor cable's occupancy. -/
theorem relay_live_iff (u : Fin s.edges) (j : Fin extra) :
    hop u j.succ ∈ Set.range (old.subdivide routes extra fit).edge ↔ ∃ e : N.Edge, old.edge e = u ∧ j.val < routes.interior e := by
  exact hop_live_iff old routes fit u j.succ

/-- On a real cable, the public final-hop bit measures whether the entire stripe is occupied. -/
theorem last_live_iff (e : N.Edge) :
    hop (old.edge e) (Fin.last extra) ∈ Set.range (old.subdivide routes extra fit).edge ↔ routes.interior e = extra := by
  rw [hop_live_iff]
  constructor
  · rintro ⟨a,he,hle⟩
    obtain rfl := old.edge.injective he
    exact Nat.le_antisymm (fit a) hle
  · intro h
    exact ⟨e,rfl,h.ge⟩

/-- The geodesic subdivision's number of inserted sites is either zero or the
entire public stripe width, including the case of a zero-width stripe. -/
theorem siteRoutes_length {K I : Type*} [Fintype I] {d : ℕ} {L : ℝ} {p : Pack D P bits K}
    (r : SiteRoutes p I d L) (h : ℝ) (e : p.layout.Edge) :
    (r.routes h).interior e = 0 ∨ (r.routes h).interior e = ⌈L/h⌉₊ := by
  by_cases ha : r.active e = true <;> simp [SiteRoutes.routes,ha]

/-- The retained cable row selects the very same end used by the intrinsic
canonical incidence view. This also covers an inactive cable with no interior sites. -/
theorem old_target_eq (v : N.Site) (e : Incident N v) (long : Bool)
    (shape : routes.interior e.val = 0 ∨ routes.interior e.val = extra)
    (present : long = true ↔ hop (old.edge e.val) (Fin.last extra) ∈ Set.range (old.subdivide routes extra fit).edge) :
    oldTarget (np := np) (.inl (old.edge e.val,decide (N.src e.val = v))) long =
      Layer.edgeEnd ((old.subdivide routes extra fit).edge (endpoint N routes v e).val)
        (decide ((G).src (endpoint N routes v e).val = .inl v)) := by
  have length : routes.interior e.val = if long then extra else 0 := by
    have both := present.trans (last_live_iff old routes fit e.val)
    cases long with
    | false => exact shape.resolve_right (fun h => Bool.false_ne_true (both.mpr h))
    | true => exact both.mp rfl
  by_cases hs : N.src e.val = v
  · have hnew : (G).src (endpoint N routes v e).val = .inl v := by simp [endpoint,hs,Network.subdivide]
    rw [decide_eq_true hnew,decide_eq_true hs]
    simp only [hs,oldTarget,ite_true,endpoint,dite_true]
    exact congrArg (fun r => Layer.edgeEnd (n := np) r true) (hop_name old routes fit e.val 0).symm
  · have hnew : (G).src (endpoint N routes v e).val ≠ .inl v := by
      rw [endpoint,dite_eq_right hs]
      intro h
      exact hs ((src_at_old N routes v _ _).mp h).2
    rw [decide_eq_false hnew,decide_eq_false hs]
    simp only [hs,oldTarget,ite_false,Bool.false_eq_true,endpoint,dite_false]
    rw [hop_name]
    apply congrArg (fun r => Layer.edgeEnd r false)
    apply congrArg (hop (old.edge e.val))
    apply Fin.ext
    cases long <;> exact length.symm

/-- Exterior arguments preserve their public names on the old and new sites. -/
theorem old_target_port (portID : P ↪ Fin np) (v : N.Site) (p : Attached N v) (long : Bool) :
    oldTarget (m := s.edges) (extra := extra) (.inr (portID p.val)) long =
      .inr (portID (attached N routes v p).val) := rfl

variable (j : (e : N.Edge) × Fin (routes.interior e))

/-- The relay's first word comes from the destination view of the predecessor hop. -/
theorem relay_left_eq :
    relayLeft (np := np) (old.edge j.1) (j.2.castLE (fit j.1)) =
      Layer.edgeEnd ((old.subdivide routes extra fit).edge (leftHop N routes j).val) (decide ((G).src (leftHop N routes j).val = .inr j)) := by
  have h : (G).src (leftHop N routes j).val ≠ .inr j := by
    intro he
    exact apart N routes j (Subtype.ext (from_relay N routes j _ _ he))
  rw [decide_eq_false h]
  exact congrArg (fun i => Layer.edgeEnd i false) (hop_name old routes fit j.1 j.2.castSucc).symm

/-- The relay's second word comes from the source view of the successor hop. -/
theorem relay_right_eq :
    relayRight (np := np) (old.edge j.1) (j.2.castLE (fit j.1)) =
      Layer.edgeEnd ((old.subdivide routes extra fit).edge (rightHop N routes j).val) (decide ((G).src (rightHop N routes j).val = .inr j)) := by
  have h : (G).src (rightHop N routes j).val = .inr j := by simp [rightHop,Network.subdivide]
  rw [decide_eq_true h]
  exact congrArg (fun i => Layer.edgeEnd i true) (hop_name old routes fit j.1 j.2.succ).symm

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkBoundary

/-! # Work words at the subdivision and parallel boundaries

Subdivision retains the whole previous extent at an original site and needs
zero work at each inserted relay. Parallelization concatenates the child
rectangles by their permanent product numbering without adding arithmetic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicParallel ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0199 (zero zero_size false_word)
open scoped Classical

variable {σ : Type*} [Fintype σ] {s : Shape} {w : ℕ}

/-- Reuse the old width rectangle and route one shared zero to every reserved
intermediate site. Unused old rows retain their previous zero words. -/
noncomputable def subdivision (extra : ℕ) (prev : Frame σ (Fin s.sites × Fin w)) :
    Frame σ (Fin (s.subdivide extra).sites × Fin w) :=
  (parallelFrame prev zero).select fun z =>
    match finSumFinEquiv.symm z.1 with
    | .inl i => .inl (i,z.2)
    | .inr _ => .inr ()

theorem subdivision_size (extra : ℕ) (prev : Frame σ (Fin s.sites × Fin w)) :
    (subdivision extra prev).size ≤ prev.size+1 := by
  simpa [subdivision] using Nat.add_le_add_left (zero_size (σ := σ)) prev.size

/-- Both old and inserted physical programs have exactly the work in this
public table, including subdivisions with inactive or zero-width cables. -/
theorem subdivision_covers {D np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (r : N.WireRoutes) (rows : Rows s N) (extra : ℕ)
    (fits : ∀ e, r.interior e ≤ extra) (ports : P ↪ Fin np) (prior : Site.Programs N)
    (prev : Frame σ (Fin s.sites × Fin w)) (x : σ → Bool)
    (hw : Covers rows.site (fun v => (prior v).program.size) prev x) :
    let next := rows.subdivide r extra fits
    let program := Subdivision.subdividePrivatePrograms N r rows.edge next.edge ports prior
    Covers next.site (fun v => (program v).program.work) (subdivision extra prev) x := by
  intro next program
  have old (i : Fin s.sites) (j : Fin w) :
      (subdivision extra prev).eval x (finSumFinEquiv (.inl i),j) = prev.eval x (i,j) := by
    simp only [subdivision,Frame.select_eval,Equiv.symm_apply_apply,parallelFrame_eval_inl]
  have fresh (i : Fin (extra*s.edges)) (j : Fin w) :
      (subdivision extra prev).eval x (finSumFinEquiv (.inr i),j) = false := by
    simp only [subdivision,Frame.select_eval,Equiv.symm_apply_apply,parallelFrame_eval_inr,zero,
      Frame.step_eval,StatementCircuit.Expr.eval]
  constructor
  · rintro (v | j)
    · change value (fun j => (subdivision extra prev).eval x (finSumFinEquiv (.inl (rows.site v)),j)) =
        (prior v).program.size
      simpa only [old] using hw.live v
    · let i : Fin (extra*s.edges) := Fin.cast (Nat.mul_comm _ _) (flat (rows.edge j.1) (Fin.castLE (fits j.1) j.2))
      change value (fun k => (subdivision extra prev).eval x (finSumFinEquiv (.inr i),k)) = 0
      simpa only [fresh] using false_word (w := w)
  · intro i hi
    obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective i
    cases z with
    | inl j =>
      have hj : j ∉ Set.range rows.site := by rintro ⟨v,rfl⟩; exact hi ⟨.inl v,rfl⟩
      simpa only [old] using hw.hole j hj
    | inr j => simpa only [fresh] using false_word (w := w)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryOrderedRun

/-! # Native execution with exact physical site-major record order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open PackedHistogram ParseBatchSort Packing.Word Packing.BankPacket VPVNP.VerifierNetwork GeometryFrameEncoding
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryAdvice RoutingISA.CellPacket

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C p d b q k w u : ℕ}

/-- Literal gate table with the site sort, the cell sort, and the three-word
descriptor sort. It depends only on the public shape and static source frames. -/
noncomputable def Template.orderedGeometry (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (cap : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) (d : ℕ) (fit : C+T.atoms.length+C ≤ 2^p)
    (dest H : ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) :=
  compile (joint (Schema.source C p d (T.orderedPins up anchors baseOwner cap pad))
    (Schema.expression C d fit dest H (T.reference baseOwner pin))) pins

/-- The total charged geometry, including both true source frames and the
extra sort of the compact chronological record stream. -/
theorem Template.orderedGeometry_size (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (cap : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) (d : ℕ) (fit : C+T.atoms.length+C ≤ 2^p)
    (dest H : ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) :
    (T.orderedGeometry up anchors baseOwner pin cap pad d fit dest H pins).size ≤
      4*((T.sourcePins up).size+anchors.size+2^b*(q+(w+k))+(sortedFrame b q (w+k)).size+
        2^p*(k+w)+2^d*k+Fintype.card T.Fields*w+1+(sortedFrame p k w).size+(sortedFrame d k w).size+
        1+5*2^d*(100*(w+1)^2)) := by
  have first := T.orderedPins_size up anchors baseOwner cap pad
  have second := Schema.joint_budget (d := d) (T.orderedPins up anchors baseOwner cap pad) fit dest H
    (T.reference baseOwner pin)
  exact (GeometryFrameEncoding.size_le _ pins).trans (Nat.mul_le_mul_left 4 (second.trans (by omega)))

/-- On every genuine input branch, the same native gate table reconstructs the
true site-major records and the ordered physical descriptor buffer of each cell.
All stable tie ordinals, header addresses and reserved supplemental words agree
with the subsequent sparse cell initializer. -/
theorem Template.execute_orderedGeometry (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (cap : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) (wide : 2^b ≤ 2^(w+k))
    (fit : C+T.atoms.length+C ≤ 2^p) (space : C+(Schema.coords T.chunkLabels.length).length+C ≤ 2^d) (H : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : RoutingISA.Bank w) (mem : Memory w)
    (f : BroadcastFrame) (a : Stripe) (L : RoutingISA.Pins.Layout) (P : RoutingISA.Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (frameFits : f.Fits w (pub 0).val) (stripeFits : a.Fits f w (pub 0).val)
    (keysFit : C < 2^k) (sourceFit : l.dest+2^p < 2^w) (hd : 2^d ≤ 2^w)
    (header : H < 2^w) (one : 1 < 2^w) (owner : Fin s → Fin C) (anchor : Fin s → Fin s)
    (linked : ∀ i, owner (anchor i) = owner i) :
    let t := T.orderedGeometry up anchors baseOwner pin cap pad d fit l.dest H pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let g := up.eval input
    let args := fun e => value fun j => g (.inl (.inr (.inl (e,j))))
    let fields := fun i e => value fun j => g (.inr (i,e,j))
    let D := T.directory owner args fields
    let G := D.regroup anchor
    let nEq := ((D.regroup_wordCapacity anchor rfl linked).trans (T.wordCapacity owner args fields)).symm
    let mEq : T.chunkLabels.length = (G.referenceRows pin).length := by
      simpa only [List.length_map] using congrArg List.length
        ((T.chunkLabels_eval owner args fields pin).trans (D.regroup_owners anchor pin).symm)
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub mem f a L P l base start src t x → g (.inl (.inr (.inr ()))) = true →
    (∀ i, value (fun j => anchors.eval input (i,j)) = (anchor i).val) →
    (∀ i, value (fun j => g (.inl (.inl (i,j)))) = (owner i).val) →
    (∀ c, (G.cellBoxes c).length < 2^w) → (∀ c, (G.cellRecords c).length < 2^w) →
    (∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (fields z.1)) →
    (∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2 = .literal n → n < 2^w) →
    ∃ es z mz, ∃ π : Equiv.Perm (Fin (2^p)), Runs pub mac reconstruct bank mem es z mz ∧
      traceCost es ≤ GeometryAdviceRate.ticks t.size u (Total p d) w w ∧
      Schema.Buffers G (nEq ▸ fit) (mEq ▸ space) l.dest H (fun i => ((G.referenceRows pin).get i).2)
        (fun i => ((G.referenceRows pin).get i).1) (T.arguments args fields) (readings mz) π ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,bank⟩ mem bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  intro t input g args fields D G nEq mEq layout physical valid actual keys boxFit rowFit fits lit
  have rows (c : Fin C) : (D.cellRecords c).length < 2^w := (D.regroup_counts anchor rfl linked c).symm.trans_lt (rowFit c)
  obtain ⟨_,labels,argsOk,ok⟩ := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.2
    input owner keys keysFit boxFit rows fits lit
  obtain ⟨words,rest⟩ := T.orderedPins_values up anchors baseOwner cap pad wide input owner anchor linked actual
    keys keysFit boxFit rows fits lit
  let sorted := T.orderedPins up anchors baseOwner cap pad
  have ids (i : Fin T.chunkLabels.length) : value (fun j => sorted.eval input (.inr (.inl (i,j)))) =
      ((G.referenceRows pin).get (i.cast mEq)).1.val := by
    have eqn := congrArg (fun ys : List (Fin C) => ys[i.val]?)
      ((T.chunkLabels_eval owner args fields pin).trans (D.regroup_owners anchor pin).symm)
    have bound : i.val < (G.referenceRows pin).length := (i.cast mEq).isLt
    change (T.chunkLabels.map (Sum.elim owner id))[i.val]? = ((G.referenceRows pin).map Prod.fst)[i.val]? at eqn
    simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem bound,
      Option.map_some,Option.some.injEq] at eqn
    exact (congrArg value (funext fun j => rest (.inl (i,j)))).trans ((labels i).trans (congrArg Fin.val eqn))
  obtain ⟨es,z,mz,π,run,time,buf,unique⟩ := Schema.execute_fixed fit space H (T.reference baseOwner pin)
    sorted pub mac bank mem f a L P l base start src pins x frameFits stripeFits keysFit sourceFit hd
    header one G pin nEq mEq (T.fixedReference_regroup baseOwner owner pin args fields anchor linked) layout physical
    ((rest _).trans (ok.trans valid)) words ids
  have he : (fun e => value fun j => sorted.eval input (.inr (.inr (.inl (e,j))))) = T.arguments args fields :=
    funext fun e => (congrArg value (funext fun j => rest (.inr (.inl (e,j))))).trans (argsOk e)
  exact ⟨es,z,mz,π,run,time,he ▸ buf,unique⟩

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkBottom

/-! # Private work of the true repeated original boxes

The fixed fine/report padding is present only at live original rows. The
remaining work is exactly the physical incoming width of the repeated cable
and exterior rectangles. Computing this width by the virtual scan also
covers empty and zero-copy sites without inspecting any opaque box.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing BottomRepeat BottomReports InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open Diagonal.ExternalSew.FieldExport
open scoped Classical

variable {D s m n C d k w : ℕ} {A : Type} [Fintype A] {bits : A → ℕ} (N : Network D A bits)

/-- Grouping all copies scales the true incoming area by their multiplicity. -/
theorem incoming_wide (copies : ℕ) (v : N.Site) : incoming (wide N copies) v = copies*incoming N v := by
  rw [incoming_eq_widths,incoming_eq_widths,Nat.mul_add]
  unfold incidentWidth portWidth
  rw [Finset.mul_sum,Finset.mul_sum]

variable {σ : Type*} [Fintype σ] (occupied : Fin s → Bool)

/-- Length-only padding on the fixed original site rectangle. The same two
literal wires supply every bit of all rows. -/
noncomputable def bottomPad (w amount : ℕ) : Frame σ (Fin s × Fin w) :=
  (constants σ).select fun z => constPins w (if occupied z.1 then amount else 0) z.2

theorem bottomPad_size (amount : ℕ) : (bottomPad (σ := σ) occupied w amount).size ≤ 2 := by
  simpa only [bottomPad,Frame.select_size] using constants_size σ

variable (F : Fields s m n C d k w σ) (site : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : A ↪ Fin n)
variable (copies capFine capReport : ℕ)
local notation3 "G₀" => wide N copies
local notation3 "prefix" => copies*(capFine+capReport)
local notation3 "stride" v => bottomStride (capFine+incoming N v) capReport

/-- The computed original work table agrees with the repeated program for
every opaque factor list, using the true grouped endpoint pins. -/
theorem bottom_covers (x : σ → Bool)
    (rep : Views.EndpointData (wide N copies) F site edge port x)
    (mask : ∀ i, occupied i = true ↔ i ∈ Set.range site)
    (boxes : N.Site → List CellSparse.Factor)
    (room : ∀ v, copies * bottomStride (capFine+incoming N v) capReport < 2^w) :
    let f := (exists_extent F (bottomPad occupied w (copies*(capFine+capReport)))).choose
    Covers site (fun v => (bornWith N edge port v copies capFine (stride v) (boxes v)).work) f x := by
  intro f
  let pad := bottomPad (σ := σ) occupied w prefix
  let temp (v : N.Site) : Site := ⟨prefix,incoming G₀ v,[],[]⟩
  have total (v : N.Site) : (temp v).size = copies * stride v := by
    simp only [temp,Site.size,incoming_wide,bottomStride]
    ring
  have hpad : Covers site (fun v => (temp v).work) pad x := by
    constructor
    · intro v
      have hv := (mask (site v)).mpr ⟨v,rfl⟩
      have fit : prefix < 2^w := (Nat.le_add_right prefix (incoming G₀ v)).trans_lt ((total v).trans_lt (room v))
      simpa only [pad,bottomPad,Frame.select_eval,hv,ite_true,temp,Function.comp_def] using
        constPins_value x w prefix fit
    · intro i hi
      have hn : occupied i = false := Bool.eq_false_iff.mpr (fun h => hi ((mask i).mp h))
      simpa only [pad,bottomPad,Frame.select_eval,hn,Bool.false_eq_true,ite_false,Function.comp_def] using
        constPins_value x w 0 (Nat.two_pow_pos w)
  have h := extent_covers G₀ F site edge port pad rep temp (fun _ => rfl) hpad
    (fun v => (total v).trans_lt (room v)) f ((exists_extent F pad).choose_spec.2 x)
  constructor
  · intro v; exact (h.live v).trans (total v)
  · exact h.hole

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedEnrichedHistoryDecay

/-! # Normalized physical width along the actual named execution

The true named child tuple determines the program's retained directories,
private metadata and public terminal motion. Each true profile obeys the
half-potential bound at the measured depths, so the same per-copy estimate
holds even if equal unlabelled packs carry different physical pin arrays.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity PhysicalEpochs Filter TeamScales Finset
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}

private theorem volume_le {start T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t ≤ T) :
    CoverScale.sites (Cube D) (depth S start t) ≤ CoverScale.sites (Cube D) start := by
  have hmul := Nat.mul_le_mul_left S.drop ht
  let d := depth S start t
  have hd : 1 ≤ d := by dsimp [d,depth]; omega
  have hadd : d + S.drop*t = start := by dsimp [d,depth]; omega
  conv_rhs => rw [← hadd,CoverScale.sites_add _ hd]
  exact Nat.le_mul_of_pos_left _ (pow_pos (zero_lt_one.trans (CoverScale.one_lt_factor _)) _)

namespace Machine

variable {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
variable [∀ t, Fintype (W t)] {deep : S.floor+1+S.drop*T ≤ start}
variable {good : ∀ t, State S start P bits shape W t → Prop}
variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
variable (M : Machine.{_,u} deep good V w) (bottom : Admissible good 0)

set_option maxHeartbeats 1000000 in
/-- The normalized site potential of every returned named state after t
epochs. The geometric cost is evaluated on that state's actual physical
routes. -/
theorem normalizedPotential {b : ℕ} (hb : 0 < b) (t : ℕ) (q : (packHistory bottom M.epoch t).Index) :
    ((packHistory bottom M.epoch t).term q).val.route.potential S.weight / ((b:ℝ)*(fan S : ℝ)^t) ≤
      bottom.val.route.potential S.weight / b / 2^t + 2*(S.error*CoverScale.sites (Cube D) start) := by
  let I (t : ℕ) (s : Admissible good t) := s.val.route.potential S.weight
  have hk : 0 < fan S := pow_pos S.positiveFanIn _
  apply history_potential_bound bottom M.epoch hk hb I (mul_nonneg S.error_pos.le (Nat.cast_nonneg _)) _ t q
  intro n c
  by_cases hn : n<T
  · let E := M n hn
    rw [show M.epoch n c = E.choice c from dite_eq_left hn]
    intro j
    have h := E.epochBound c j
    have hden : (S.fanIn:ℝ)^S.rounds = (fan S : ℝ) := (Nat.cast_pow S.fanIn S.rounds).symm
    rw [hden] at h
    apply h.trans
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ S.error_pos.le
    apply Nat.cast_le.mpr
    exact (card_eq_sites (Cube D) (depth S start n) _).le.trans (volume_le deep hn.le)
  · let Z : ProfileSum (Admissible good (n+1)) := ⟨Empty,inferInstance,Empty.elim⟩
    rw [show M.epoch n c = Z from dite_eq_right hn]
    exact fun j => Empty.elim j

end Machine

/-- Uniform exterior bound for every accepted enriched physical history.
The bottom-state coefficient and the schedule are chosen before the batch
size, the particular pin array and the adaptive geometric program. -/
theorem eventuallyNamedWidth {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1/2) (uLog : ℕ) (S : SiteSchedule e) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A ε : ℝ, 0 ≤ A → 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
    ∀ {start b : ℕ}, 0 < b → (CoverScale.sites (Cube D) start : ℝ) ≤ r*(n : ℝ)^(9/10 : ℝ) →
    ∀ {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
      {deep : S.floor+1+S.drop*epochs τ n ≤ start} {good : ∀ t, State S start P bits shape W t → Prop}
      {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
      (M : Machine.{_,u} deep good V w) (bottom : Admissible good 0),
      bottom.val.route.potential S.weight / b ≤ A*volume τ r n*(logWidth r n : ℝ)^uLog →
      ∀ q : (packHistory bottom M.epoch (epochs τ n)).Index,
        ((packHistory bottom M.epoch (epochs τ n)).term q).val.route.nonlocalWidth /
          ((b : ℝ)*(fan S : ℝ)^epochs τ n) ≤ ε*exterior (τ/5) r n := by
  obtain ⟨ω,hω,decay⟩ := eventually_charged_width hτ hτ' uLog
  refine ⟨ω,hω,?_⟩
  intro A ε hA hε
  have hcoef : 0 ≤ A+2*S.error := by linarith [S.error_pos]
  filter_upwards [eventually_ge_atTop 1,decay (A+2*S.error) S.error ε hcoef S.error_pos.le hε] with n hn hd
  intro r hr hr' start b hb hv P _ bits shape W _ deep good V _ w M bottom hbot q
  let loss := S.error*r*(n : ℝ)^(9/10 : ℝ)
  let x := bottom.val.route.potential S.weight / b
  let f (t : ℕ) : ℝ := x/2^t + 2*loss
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hL : 1 ≤ logWidth r n := by
    rw [public_logWidth]
    exact (show 1 = Nat.clog 2 2 by decide).le.trans (Nat.clog_mono_right 2 (by nlinarith))
  have hpower : r*(n : ℝ)^(9/10 : ℝ) ≤ volume τ r n*(logWidth r n : ℝ)^uLog := by
    apply le_trans _ (le_mul_of_one_le_right (show 0 ≤ volume τ r n by unfold volume; positivity)
      (one_le_pow₀ (by exact_mod_cast hL)))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn' (by linarith)) (Nat.cast_nonneg _)
  have hf : f 0 ≤ (A+2*S.error)*volume τ r n*(logWidth r n : ℝ)^uLog := by
    have h := mul_le_mul_of_nonneg_left hpower (show 0 ≤ 2*S.error by linarith [S.error_pos])
    dsimp [f,loss,x]
    simp only [pow_zero,div_one]
    linarith only [hbot,h]
  have hs (j : ℕ) (_ : j < epochs τ n) : f (j+1) ≤ f j / 2 + S.error*r*(n : ℝ)^(9/10 : ℝ) := by
    apply le_of_eq
    dsimp [f,loss]; rw [pow_succ]; ring
  have hh := hd r hr hr' f hf hs
  have hbnd := M.normalizedPotential bottom hb _ q
  apply le_trans _ hh
  apply le_trans _ (hbnd.trans _)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact le_add_of_nonneg_right (mul_nonneg S.weight_pos.le
      ((packHistory bottom M.epoch (epochs τ n)).term q).val.route.nonneg_width_concentration.2)
  · apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [loss,mul_assoc] using mul_le_mul_of_nonneg_left hv S.error_pos.le

end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSubdivisionBoxRoster

/-! # Box descriptors at reserved initial subdivision rows

Every original site keeps the same row number and stored box list. The
extra relay rectangle contributes empty box lists at both occupied and
vacant hop slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.BoxRoster

open Crossing Shortening.PublicCapacity CellSparse
open scoped Classical

/-- Extend the static padded site array to the new relay rectangle. -/
def subdivided {s : Shape} {α : Type*} (extra : ℕ) (known : Fin s.sites → List α)
    (i : Fin (s.subdivide extra).sites) :=
  if h : i.val < s.sites then known ⟨i.val,h⟩ else []

variable {D np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {s : Shape} (rows : Rows s N) (route : N.WireRoutes) (extra : ℕ) (fits : ∀ e, route.interior e ≤ extra)
    (ports : P ↪ Fin np) (prior : Site.Programs N) (known : Fin s.sites → List (List Factor))

/-- The genuine initial private program bank realizes the fixed extended roster. -/
theorem subdividePrivatePrograms_roster (old : Realizes rows.site (fun v => (prior v).program.boxes) known) :
    let dir := rows.subdivide route extra fits
    let prog := Subdivision.subdividePrivatePrograms N route rows.edge dir.edge ports prior
    Realizes dir.site (fun v => (prog v).program.boxes) (subdivided extra known) := by
  intro dir prog
  constructor
  · rintro (v|⟨e,j⟩)
    · have id : (dir.site (.inl v)).val = (rows.site v).val := rfl
      rw [subdivided,dite_eq_left (id.trans_lt (rows.site v).isLt)]
      exact old.live v
    · have large : ¬(dir.site (.inr ⟨e,j⟩)).val < s.sites := by
        dsimp only [dir]
        rw [Rows.subdivide_inner]
        omega
      rw [subdivided,dite_eq_right large]
      rfl
  · intro i hi
    unfold subdivided
    split
    · next h =>
      apply old.hole
      rintro ⟨v,hv⟩
      have eqn : (rows.site v).val = i.val := congrArg Fin.val hv
      exact hi ⟨.inl v,Fin.ext eqn⟩
    · rfl

end Packing.Inherited.BoxRoster

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryLeafPrograms

/-! # Initial hypotheses in the original flat copy order

The existing nested presentation takes the actual independently supplied
programs of the flat leaves. Its restriction to a child is the same nested
presentation of that child's copies, so every hypothesis can be discharged
on the original individual inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D k : ℕ} {I P K : Type} [Fintype I] [Fintype P] {bits : P → ℕ} {A : ℕ → Type*} {depth : ℕ → ℕ}
  (view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))

/-- Restricting the actual nested presentation returns the programs of the
corresponding flat child block, including the original per-copy ordering. -/
theorem subInitial_nested (n : ℕ) (flat : Fin (k^(n+1)) → A 0)
    (initial : ∀ z, Site.Programs (view 0 (flat z)).pack.layout) (j : Fin k) :
    subInitial (view := view) n (leavesEquiv k _ (n+1) flat)
      (nestedPrivatePrograms (fun x => (view 0 x).pack) (n+1) flat initial) j =
      nestedPrivatePrograms (fun x => (view 0 x).pack) n (fun i => flat (copyIndex k n (j,i)))
        (fun i => initial (copyIndex k n (j,i))) := by
  funext v
  rfl

set_option maxHeartbeats 1200000 in
/-- Genuine field or resource properties at each original flat input imply
the corresponding base hypotheses on the nested replay. -/
theorem nestedLeaves_within (good : ∀ n (x : A n), Site.Programs (view n x).pack.layout → Prop)
    (n : ℕ) (flat : Fin (k^n) → A 0) (initial : ∀ z, Site.Programs (view 0 (flat z)).pack.layout)
    (hb : ∀ z, good 0 (flat z) (initial z)) :
    LeavesWithin (view := view) good n (leavesEquiv k _ n flat)
      (nestedPrivatePrograms (fun x => (view 0 x).pack) n flat initial) := by
  induction n with
  | zero =>
    dsimp only [LeavesWithin,nestedPrivatePrograms]
    change good 0 (flat 0) _
    refine (congrArg (good 0 (flat 0)) ?_).mpr (hb 0)
    funext v
    rfl
  | succ n ih =>
    intro j
    let sub := fun i => flat (copyIndex k n (j,i))
    let init := fun i => initial (copyIndex k n (j,i))
    change LeavesWithin (view := view) good n (leavesEquiv k _ n sub)
      (subInitial (view := view) n _ (nestedPrivatePrograms _ (n+1) flat initial) j)
    rw [subInitial_nested]
    exact ih sub init (fun i => hb (copyIndex k n (j,i)))

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFinalCellClock

/-! # Native signed execution on the actual owner-sorted geometry packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Filter Crossing Shortening CellSparse CellAddresses InheritedBank TeamScales DiagonalTallyCellReports
open RoutingISA RoutingISA.CompactMachine RoutingISA.TypedBatch VPVNP.BurstRAM
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0343 (load)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0330 (compact_digits small_width)

set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

/-- True sparse private input at a final cell, with the original one-copy
tables and a fixed-width subtotal field for every gadget. -/
noncomputable def cellInput {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
    (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ)
    (external : List Bool) : CellInput :=
  ⟨directory owner N cell siteID edgeID portID state c (countFields (countBase N cell state c) gadgets digits),
   privateBits N cell state c, external⟩

/-- Additional source-weight equalities and padding tests follow the sorted
site records. Both input pieces share the same private and external bit bank. -/
def withWiring (input : CellInput) (extra : List Record) : CellInput :=
  {input with directory := BottomReports.appendRows input.directory extra}

/-- Format and resource bounds of the actual sorted directory, independent of the
physical representation chosen for the exterior bits. -/
structure ClockFormat (input : CellInput) (M E high order r T H B j R k : ℕ) : Prop where
  static : input.directory.StaticBounds 3076 M
  compact : input.directory.CompactFields input.privateWires (4*(M+E+1)^3)
  records : input.directory.records.length ≤ 4*(M+E+1)^3
  reports : input.directory.reportedCounts.length ≤ 4*(M+E+1)^3
  mass : Packet.storedMass input.directory ≤ 3076*(M+1)^2
  raw : Packet.RawFields input.directory input.privateWires (max (4*(M+E+1)^3) high)
  rawDigits : (max (4*(M+E+1)^3) high).size+1 ≤ (B+10)*(logWidth r order+1)^(j+1)
  format : ∀ rec ∈ input.directory.records, (Packet.record rec).length ≤ H
  tables : ∀ fs ∈ input.directory.boxes, ∀ f ∈ fs, f.TableBound T
  digits : ∀ bs ∈ input.directory.reportedCounts, bs.length ≤ R*(logWidth r order+1)^k
  widths : input.directory.ProfileWidths

/-- The real inherited sites and the appended source-weight tests meet the
private compiler's format and scalar-width bounds. -/
theorem wiring_clock_format {order r M E Z high T H B j R k : ℕ} (hn : 1 ≤ order) (hr : 1 ≤ r)
    (hH : 9 ≤ H) (hM : M ≤ TeamScales.width order (1/5)) (hE : E ≤ TeamScales.width order (1/4))
    (hhigh : high.size+1 ≤ B*(logWidth r order+1)^j) (hz : 3*M+Z ≤ 4*(M+E+1)^3)
    {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
    (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ) (external : List Bool)
    (howner : ∀ v, owner (siteID v) = cell v) (hin : ∀ v, (state v).incoming = incoming N v)
    (hschema : ∀ v, (state v).Schema) (hpub : load N cell state c false ≤ M) (hexp : load N cell state c true ≤ M)
    (hg : gadgets ≤ M+1) (hd : digits ≤ M+1) (hdigits : digits ≤ R*(logWidth r order+1)^k)
    (hscalar : ∀ v ∈ sites siteID owner c, (state v).ScalarBound Z)
    (hrows : ∀ v ∈ sites siteID owner c, (state v).RowBound H) (htables : ∀ v, (state v).TableBound T)
    (hfactors : ∀ v, (state v).SplitFields (4*(M+E+1)^3) high)
    (extra : List Record) (hlen : extra.length ≤ 2*(M+1))
    (hextra : ∀ rec ∈ extra, BottomReports.Wiring rec)
    (hfields : ∀ rec ∈ extra, Packet.RecordFields rec (4*(M+E+1)^3)) :
    ClockFormat (withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits external) extra)
      M E high order r T H B j R k := by
  let base := countBase N cell state c
  let rs := countFields base gadgets digits
  let initial := cellInput N cell siteID edgeID portID owner state c gadgets digits external
  let input := withWiring initial extra
  let V := 4*(M+E+1)^3
  let L := logWidth r order+1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hV : V.size+1 ≤ 10*L := compact_digits hr (hM.trans (small_width hn _ (by norm_num)))
    (hE.trans (small_width hn _ (by norm_num)))
  have raw : (max V high).size+1 ≤ (B+10)*L^(j+1) := by
    rcases max_choice V high with hv|hh
    · rw [hv]
      have h1 : L ≤ L^(j+1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
      exact hV.trans (Nat.mul_le_mul (by omega) h1)
    · rw [hh]
      exact hhigh.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hL (Nat.le_succ _)))
  obtain ⟨static,store,_,reps,_⟩ := compiler_static N cell siteID edgeID portID owner state c base gadgets digits M E
    howner hschema hpub hexp hg hd
  obtain ⟨compact,fields⟩ := compiler_fields N cell siteID edgeID portID owner state c gadgets digits M E Z high
    howner hin hschema hpub hexp hg hd hz hscalar (fun v _ => hfactors v)
  have rows := record_count_le N cell siteID edgeID portID owner state c rs howner
  have rowCount : initial.directory.records.length + extra.length ≤ V := by
    have h₁ := rows.trans (Nat.mul_le_mul_left 2 hpub)
    have h₂ : M+1 ≤ (M+E+1)^3 := (show M+1 ≤ M+E+1 by omega).trans (Nat.le_self_pow (by decide) _)
    change (directory owner N cell siteID edgeID portID state c rs).records.length+extra.length ≤ 4*(M+E+1)^3
    omega
  have rowLength : input.directory.records.length ≤ V := by
    simpa only [input,withWiring,BottomReports.appendRows,List.length_append] using rowCount
  obtain ⟨localFields,rawFields⟩ := BottomReports.append_fields compact fields (le_max_left ..) extra hextra hfields
    (rowCount.trans (le_max_left ..))
  refine ⟨BottomReports.append_static static extra hextra hlen,localFields,rowLength,reps,
    store.trans (Nat.mul_le_mul_right _ (by decide)),rawFields,raw,?_,?_,?_,?_⟩
  · exact BottomReports.append_format hH (directory_rowBound owner N cell siteID edgeID portID state c rs hH hrows) extra hextra
  · exact sortedDirectory_tableBound N cell siteID edgeID portID owner state c rs htables
  · intro bs h
    rw [countField_length base gadgets digits h]
    exact hdigits
  · exact BottomReports.append_profile (directory_profileWidths owner N cell siteID edgeID portID state c rs
      (fun v _ => hschema v)) extra hextra

/-- The stretching exponent and order threshold precede every geometry,
program, external bit vector and local site. The fixed native call on that
actual sorted packet respects both paper limits and realizes its exact signed
cell contraction. -/
theorem eventually_cell_with_wiring (T H B j R k : ℕ) (hH : 9 ≤ H) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ order : ℕ in atTop, ∀ r M E w Z high : ℕ,
      1 ≤ r → (r:ℝ) ≤ 2^((order:ℝ)^ω) → M ≤ TeamScales.width order (1/5) → E ≤ TeamScales.width order (1/4) →
      0 < w → w ≤ order → high.size+1 ≤ B*(logWidth r order+1)^j → 3*M+Z ≤ 4*(M+E+1)^3 →
      ∀ {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
        (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
        (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ) (external : List Bool),
      (∀ v, owner (siteID v) = cell v) → (∀ v, (state v).incoming = incoming N v) →
      (∀ v, (state v).Schema) → load N cell state c false ≤ M → load N cell state c true ≤ M →
      gadgets ≤ M+1 → digits ≤ M+1 → digits ≤ R*(logWidth r order+1)^k → external.length ≤ E →
      (∀ v ∈ sites siteID owner c, (state v).ScalarBound Z) →
      (∀ v ∈ sites siteID owner c, (state v).RowBound H) →
      (∀ v, (state v).TableBound T) → (∀ v, (state v).SplitFields (4*(M+E+1)^3) high) →
      ∀ extra : List Record, extra.length ≤ 2*(M+1) →
      (∀ rec ∈ extra, BottomReports.Wiring rec) → (∀ rec ∈ extra, Packet.RecordFields rec (4*(M+E+1)^3)) →
      let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits external) extra
      let words := CompactFrame.pack w (Packet.input input.directory input.privateWires input.external)
      words.length ≤ TeamScales.width order (1/2) ∧ cellClock w input ≤ order^25 ∧
        ∑ o ∈ choices cellDriver order words, o.2.value = input.weight := by
  obtain ⟨ω,hω,hw⟩ := eventually_private_cell 3076 T (B+10) (j+1) H R k
  refine ⟨ω,hω,?_⟩
  filter_upwards [hw,eventually_ge_atTop 1] with order hclock hn
  intro r M E w Z high hr hrω hM hE hw hwn hhigh hz D s m p P inst bits N cell siteID edgeID portID owner state
    c gadgets digits external howner hin hschema hpub hexp hg hd hdigits hext hscalar hrows htables hfactors extra hlen hextra hfields
  let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits external) extra
  have format := wiring_clock_format hn hr hH hM hE hhigh hz N cell siteID edgeID portID owner state c gadgets
    digits external howner hin hschema hpub hexp hg hd hdigits hscalar hrows htables hfactors extra hlen hextra hfields
  exact hclock r M E w _ hr hrω hM hE hw hwn input hext format.static format.compact format.records format.reports
    format.mass format.raw format.rawDigits format.format format.tables format.digits format.widths

/-- Native signed evaluation on the sorted cell before optional source-weight checks. -/
theorem eventually_sorted_cell (T H B j R k : ℕ) (hH : 9 ≤ H) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ order : ℕ in atTop, ∀ r M E w Z high : ℕ,
      1 ≤ r → (r:ℝ) ≤ 2^((order:ℝ)^ω) → M ≤ TeamScales.width order (1/5) → E ≤ TeamScales.width order (1/4) →
      0 < w → w ≤ order → high.size+1 ≤ B*(logWidth r order+1)^j → 3*M+Z ≤ 4*(M+E+1)^3 →
      ∀ {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
        (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
        (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ) (external : List Bool),
      (∀ v, owner (siteID v) = cell v) → (∀ v, (state v).incoming = incoming N v) →
      (∀ v, (state v).Schema) → load N cell state c false ≤ M → load N cell state c true ≤ M →
      gadgets ≤ M+1 → digits ≤ M+1 → digits ≤ R*(logWidth r order+1)^k → external.length ≤ E →
      (∀ v ∈ sites siteID owner c, (state v).ScalarBound Z) →
      (∀ v ∈ sites siteID owner c, (state v).RowBound H) →
      (∀ v, (state v).TableBound T) → (∀ v, (state v).SplitFields (4*(M+E+1)^3) high) →
      let input := cellInput N cell siteID edgeID portID owner state c gadgets digits external
      let words := CompactFrame.pack w (Packet.input input.directory input.privateWires input.external)
      words.length ≤ TeamScales.width order (1/2) ∧ cellClock w input ≤ order^25 ∧
        ∑ o ∈ choices cellDriver order words, o.2.value = input.weight := by
  obtain ⟨ω,hω,hw⟩ := eventually_cell_with_wiring T H B j R k hH
  refine ⟨ω,hω,?_⟩
  filter_upwards [hw] with order h
  intro r M E w Z high hr hrω hM hE hw hwn hhigh hz D s m p P inst bits N cell siteID edgeID portID owner state
    c gadgets digits external howner hin hschema hpub hexp hg hd hdigits hext hscalar hrows htables hfactors
  have res := h r M E w Z high hr hrω hM hE hw hwn hhigh hz N cell siteID edgeID portID owner state
    c gadgets digits external howner hin hschema hpub hexp hg hd hdigits hext hscalar hrows htables hfactors
    [] (Nat.zero_le _) (by simp) (by simp)
  simpa only [withWiring,BottomReports.appendRows,List.append_nil] using res

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end
