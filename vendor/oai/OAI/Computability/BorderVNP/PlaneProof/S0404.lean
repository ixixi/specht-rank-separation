module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0396
public import OAI.Computability.BorderVNP.PlaneProof.S0388
public import OAI.Computability.BorderVNP.PlaneProof.S0364

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalTrackedReplayRead

/-! # Reading a power slot of the original leaf through a complete normalized epoch

An arbitrary terminal assignment is pulled back along the selected history, using
the cable words at the chosen slot's actual owner. The same row-major leaf number
selects the input tag and the original team at every depth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseReplay

open Crossing Shortening Shortening.Adaptive Packing PackedHistoryCircuit.Normalized Diagonal.ExternalSew
open scoped Classical
set_option maxHeartbeats 1800000

variable {k steps exp D m : ℕ} [NeZero D] {I P Team Param Gadget K E : Type}
    [Fintype I] [Fintype Team] [Fintype Param] [Field K] [Field E]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin steps → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : PackedHistoryCircuit.Normalized.Program (B := B) e view) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget) (save : Saved F)

/-- The nested team positions are the row-major batch digits. -/
local instance replayPowerTeams {n : ℕ} : Fintype (Port k Team n) := Replay.batchFinite k Team n

private noncomputable abbrev replayNet := fun n (z : A n) => (view n z).pack.layout

/-- Read the original leaf's incident words using the actual selected histograms,
stable cable renumberings and chosen branch at each depth. -/
noncomputable def replayPowerInput :
    (n : ℕ) → (hn : n ≤ steps) → (a : Fin (k^n) → A 0) →
    (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout) →
    (q : (F.system.histories n hn (leavesEquiv k _ n a)).Index) →
    (w : PowerSlot (Port k Team n) Param exp) →
    PowerInput (replayNet (view := view) n ((F.system.layer n).state
      ((F.system.histories n hn (leavesEquiv k _ n a)).term q))) →
      PowerInput (view 0 (a (portEquiv k Team n w.1).1)).pack.layout
  | 0, _, _, _, _, _, x => x
  | n+1, hn, a, t, q, w, x => by
    let h := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,h⟩
    let sub := fun (j : Fin k) (z : Fin (k^n)) => a (copyIndex k n (j,z))
    let lower := fun (j : Fin k) (z : Fin (k^n)) => t (copyIndex k n (j,z))
    let H := fun j : Fin k => F.system.histories n h.le (leavesEquiv k _ n (sub j))
    let c := fun j : Fin k => (F.system.layer n).state ((H j).term (q.1 j))
    let tag := fun j : Fin k => Replay.publicReplay F.system (replayNet (view := view)) (move F y hy pos save)
      n h.le (leavesEquiv k _ n (sub j)) (Replay.flatInputs (replayNet (view := view) 0) n (sub j) (lower j)) (q.1 j)
    let child := w.1.1
    let v := (tag child).words.site (w.1.2,w.2)
    let restored := (save i c q.2).powerInput x
    exact replayPowerInput n h.le (sub child) (lower child) (q.1 child) (w.1.2,w.2)
      (childPowerInput (F.stage i c) e q.2 ⟨child,v⟩ restored)

/-- Each publicly selected stored summand reads the same bit as its original
leaf on its reconstructed input, including when the bit is zero. -/
theorem replay_power_read (n : ℕ) (hn : n ≤ steps) (a : Fin (k^n) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout)
    (q : (F.system.histories n hn (leavesEquiv k _ n a)).Index) (w : PowerSlot (Port k Team n) Param exp)
    (x : PowerInput (replayNet (view := view) n ((F.system.layer n).state
      ((F.system.histories n hn (leavesEquiv k _ n a)).term q)))) :
    let leaf := portEquiv k Team n w.1
    (Replay.publicReplay F.system (replayNet (view := view)) (move F y hy pos save) n hn (leavesEquiv k _ n a)
      (Replay.flatInputs (replayNet (view := view) 0) n a t) q).powerRead w x =
      (t leaf.1).powerRead (leaf.2,w.2) (replayPowerInput F y hy pos save n hn a t q w x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let h := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,h⟩
    let sub := fun (j : Fin k) (z : Fin (k^n)) => a (copyIndex k n (j,z))
    let lower := fun (j : Fin k) (z : Fin (k^n)) => t (copyIndex k n (j,z))
    let H := fun j : Fin k => F.system.histories n h.le (leavesEquiv k _ n (sub j))
    let c := fun j : Fin k => (F.system.layer n).state ((H j).term (q.1 j))
    let tag := fun j : Fin k => Replay.publicReplay F.system (replayNet (view := view)) (move F y hy pos save)
      n h.le (leavesEquiv k _ n (sub j)) (Replay.flatInputs (replayNet (view := view) 0) n (sub j) (lower j)) (q.1 j)
    let child := w.1.1
    let v := (tag child).words.site (w.1.2,w.2)
    let restored := (save i c q.2).powerInput x
    let old := childPowerInput (F.stage i c) e q.2 ⟨child,v⟩ restored
    exact ((save i c q.2).powerRead (stageOutput (F.stage i c) tag e y hy pos q.2) w x).trans
      ((stage_power_read (F.stage i c) tag e y hy pos q.2 w restored).trans
        (ih h.le (sub child) (lower child) (q.1 child) (w.1.2,w.2) old))

/-- Reassemble the source words of a particular flattened batch/parameter/bit.
Only the external ports change when passing back to the nested terminal. -/
noncomputable def flatPowerInput (a : Fin (k^steps) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout)
    (q : F.Hist a) (w : PowerSlot (Fin (k^steps) × Team) Param exp)
    (x : PowerInput (Replay.flatLayout steps (replayNet (view := view) steps ((F.system.layer steps).state
      ((F.system.histories steps le_rfl (leavesEquiv k _ steps a)).term q))))) : PowerInput (view 0 (a w.1.1)).pack.layout :=
  let index := portEquiv k Team steps
  let z := replayPowerInput F y hy pos save steps le_rfl a t q (index.symm w.1,w.2)
    ⟨x.edges,nestedPorts bits k steps x.ports⟩
  Eq.mp (congrArg (fun j : Fin (k^steps) × Team => PowerInput (view 0 (a j.1)).pack.layout) (index.apply_symm_apply w.1)) z

/-- The public flattened epoch reads precisely the original input bit on the
actual words pulled back from its incident cables and exterior ports. -/
theorem flat_power_read (a : Fin (k^steps) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout)
    (q : F.Hist a) (w : PowerSlot (Fin (k^steps) × Team) Param exp)
    (x : PowerInput (Replay.flatLayout steps (replayNet (view := view) steps ((F.system.layer steps).state
      ((F.system.histories steps le_rfl (leavesEquiv k _ steps a)).term q))))) :
    (Replay.publicFlat F.system (replayNet (view := view)) (move F y hy pos save) steps le_rfl a t q).powerRead w x =
      (t w.1.1).powerRead (w.1.2,w.2) (flatPowerInput F y hy pos save a t q w x) := by
  let idx := portEquiv k Team steps
  let old := (idx.symm w.1,w.2)
  let input : PowerInput (replayNet (view := view) steps ((F.system.layer steps).state
      ((F.system.histories steps le_rfl (leavesEquiv k _ steps a)).term q))) := ⟨x.edges,nestedPorts bits k steps x.ports⟩
  have castRead (j j' : Fin (k^steps) × Team) (h : j = j') (z : PowerInput (view 0 (a j.1)).pack.layout) :
      (t j.1).powerRead (j.2,w.2) z =
      (t j'.1).powerRead (j'.2,w.2) (Eq.mp (congrArg (fun l : Fin (k^steps) × Team => PowerInput (view 0 (a l.1)).pack.layout) h) z) := by
    subst j'
    rfl
  exact (replay_power_read F y hy pos save steps le_rfl a t q old input).trans
    (castRead _ w.1 (idx.apply_symm_apply w.1) _)

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTrackedSubdivisionRead

/-! # Reading the retained power bit at its actual subdivision endpoint -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing Packing.Inherited PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0277 (sameStorage)
attribute [local instance] portFintype
set_option maxHeartbeats 1300000

variable {D exp : ℕ} {P Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    {bits : P → ℕ} {N : Network D P bits}

/-- Read the first hop at the retained source, including loops, and the final hop
at the retained destination. Other edges do not enter the specified local table. -/
noncomputable def PowerInput.beforeSubdivision (route : Network.WireRoutes N) (v : N.Site)
    (x : PowerInput (N.subdivide route)) : PowerInput N :=
  ⟨fun e => if N.src e = v then x.edges ⟨e,0⟩ else x.edges ⟨e,Fin.last _⟩,x.ports⟩

/-- Subdivision reads the actual endpoint bit on either outcome of the chosen power slot. -/
theorem Tracked.subdivide_power_read (t : Tracked Team Param Gadget exp N) (route : Network.WireRoutes N)
    (w : PowerSlot Team Param exp) (x : PowerInput (N.subdivide route)) :
    (t.subdivide route).powerRead w x = t.powerRead w (x.beforeSubdivision route (t.words.site w)) := by
  let v := t.words.site w
  let edge := fun u : Incident N v => (x.beforeSubdivision route v).edges u.val
  let chosen := t.words.selected v edge (fun p => x.ports p.val) w
  have yes (b : Bool) : decide ((if b then (1 : ℕ) else 0) ≠ 0) = b := by cases b <;> rfl
  change decide ((if t.words.selected v _ (fun p => x.ports p.val) w then (1 : ℕ) else 0) ≠ 0) = chosen
  rw [yes]
  apply congrArg (fun a => t.words.selected v a (fun p => x.ports p.val) w)
  funext u
  by_cases h : N.src u.val = t.words.site w <;> simp [edge,PowerInput.beforeSubdivision,v,h] <;> rfl

namespace EnrichedSiteReplay

universe u

variable {m d : ℕ} [NeZero D] {K : Type} [Field K] [Fintype P] {e : PaidIdentity K D m}
  {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {A : ℕ → Type u} {view : S.GeometricView d P bits A}
  {F : S.EnrichedProgram d view} {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution F input route)

/-- Undo the equality transports surrounding the actual installed subdivision
and read at the corresponding original input site. -/
noncomputable def installedPowerInput (i : Fin (S.fanIn^S.rounds)) (v : (input i).layout.Site)
    (x : PowerInput (view 0 (run.flat i)).pack.layout) : PowerInput (input i).layout :=
  let data := run.initialSites i
  let orig := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let out := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  orig.powerInput ((out.powerInput x).beforeSubdivision (data.routes.routes S.radius) (orig.site v))

theorem installed_power_read (i : Fin (S.fanIn^S.rounds)) (t : Tracked Team Param Gadget exp (input i).layout)
    (w : PowerSlot Team Param exp) (x : PowerInput (view 0 (run.flat i)).pack.layout) :
    (installed run i t).powerRead w x = t.powerRead w (installedPowerInput run i (t.words.site w) x) := by
  let data := run.initialSites i
  let orig := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let out := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  let r := data.routes.routes S.radius
  exact (out.powerRead ((orig.tracked t).subdivide r) w x).trans
    (((orig.tracked t).subdivide_power_read r w (out.powerInput x)).trans (orig.powerRead t w _))

end EnrichedSiteReplay
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeBirthInputs

/-! # The physical birth input at a retained site

The private program consumes incidence words in its actual sorted order.
A site that survives parallel composition, a cable sort and a selected crossing
reads the same original input lanes as the inverse transport of its local table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Shortening DirectoryCircuit Diagonal.CellEntries Site.Programs
open scoped Classical

variable {D ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
  (N : Network D P bits) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np) (v : N.Site)
  (s : Lineage (Inherited.incoming N v))

/-- The exact word delivered to the immutable birth site, extended by zero
beyond its true input extent so that transport never depends on a width cast. -/
noncomputable def birthInput (x : PowerInput N) : ℕ → Bool :=
  extendWork (s.retention.readInput (inputWords N edges ports v (fun i => x.edges i.val) (fun p => x.ports p.val) ∘ Fin.cast s.size))

/-- Sorting physical cables reuses the old birth checker on the same input vector. -/
theorem birthInput_dense (x : PowerInput (Names.denseLayout N edges)) :
    birthInput (Names.denseLayout N edges) (CutCircuit.denseRows N edges) ports v
      (s.castWidth (dense_incoming N edges v).symm) x =
    birthInput N edges ports v s ((Storage.dense N edges).powerInput x) := by
  apply congrArg (fun a => extendWork (s.retention.readInput a))
  funext j
  exact dense_inputWords N edges ports v (fun u => x.edges u.val) (fun u => x.ports u.val) (Fin.cast s.size j)

/-- The selected child's raw edge and port words retain their ordinals
inside the disjoint union. -/
theorem birthInput_parallel {k : ℕ} (child : Fin k → Network D P bits) (rows : ∀ i, (child i).Edge ↪ Fin ne)
    (i : Fin k) (a : (child i).Site) (p : Lineage (Inherited.incoming (child i) a))
    (x : PowerInput (Network.parallel child)) :
    birthInput (Network.parallel child) (PublicParallel.parallelName rows) (Parallel.portRows k ports) ⟨i,a⟩
      (p.castWidth (Parallel.incoming_eq child i a).symm) x =
    birthInput (child i) (rows i) ports a p ⟨fun c => x.edges ⟨i,c⟩,fun b => x.ports (i,b)⟩ := by
  apply congrArg (fun z => extendWork (p.retention.readInput z))
  funext j
  exact parallel_inputWords child rows ports i a (fun u => x.edges u.val) (fun u => x.ports u.val) (Fin.cast p.size j)

/-- Renumbering through equal numerical rows preserves every physical birth lane. -/
theorem birthInput_numbered {ne' : ℕ} (edges' : N.Edge ↪ Fin ne') (cap : ne'=ne)
    (num : ∀ c, (edges' c).val = (edges c).val) (x : PowerInput N) :
    birthInput N edges' ports v s x = birthInput N edges ports v s x := by
  subst ne'
  obtain rfl : edges' = edges := DFunLike.ext _ _ fun c => Fin.ext (num c)
  rfl

section Layer

open Shortening.CombiningStep
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0277 (extendWires)
variable {m next : ℕ} [NeZero D] {K : Type} [Field K]
    (e : PaidIdentity K D m) (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (name : A → ℕ)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (b : p.layout.Site) (oldID : p.layout.Edge ↪ Fin ne)
    (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next)
    (prior : Lineage (Inherited.incoming p.layout b))

/-- A physically retained checker reads each old cable band at the selected
successor hook and each external bit at its original port. -/
theorem birthInput_orderedLayer (x : PowerInput (output e p bin perm positive first q).layout) :
    birthInput (output e p bin perm positive first q).layout nextID ports (.inl b)
      (orderedLayer e p bin perm name positive first q b oldID nextID ports prior) x =
    birthInput p.layout oldID ports b prior
      ⟨extendWires p.layout b (oldWireWords e p bin perm positive first q x.edges b),x.ports⟩ := by
  let z := oldWireWords e p bin perm positive first q x.edges b
  have hz : (fun c : Incident p.layout b => extendWires p.layout b z c.val) = z := by
    funext c j
    exact dite_eq_left c.property
  have lanes := layerRead_inputs e p bin perm positive first q b oldID nextID ports x.edges x.ports
  let staged := successorInput e p bin perm positive first q b nextID ports x.edges x.ports
  let sourceLane := layerRead e p bin perm positive first q b oldID nextID ports
  change extendWork (prior.retention.readInput ((staged ∘ sourceLane) ∘ Fin.cast prior.size)) =
    extendWork (prior.retention.readInput ((inputWords p.layout oldID ports b
      (fun c => extendWires p.layout b z c.val) (oldPortWords p x.ports b)) ∘ Fin.cast prior.size))
  rw [hz]
  exact congrArg (fun a => extendWork (prior.retention.readInput (a ∘ Fin.cast prior.size))) lanes

end Layer

end Packing.Inherited.Site.Lineage

namespace Diagonal.CellEntries.DenseReplay

open Cover Crossing Shortening Adaptive PublicParallel Packing Packing.Inherited PackedHistoryCircuit.Normalized
open Diagonal.ExternalSew Site.Programs Site.Lineage
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0277 (extendWires)
open scoped Classical
set_option maxHeartbeats 1800000

variable {D m k d next : ℕ} [NeZero D] {P I K B : Type} [Fintype P] [Fintype I] [Fintype B]
    [Field K] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B next child) (e : PaidIdentity K D m) (q : s.Index e) (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np cap : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (seed : ((I → Deck (next+1)) × B) → ℕ) (position : e.Entry → ℕ) (rows : ∀ j, (child j).pack.layout.Edge ↪ Fin cap)
    (hcap : s.rowCount=k*cap) (hslot : ∀ z, (s.slot z).val = (parallelName rows z).val)

include hcap hslot in
/-- On the chosen actual histogram, the bank's retained input agrees with
the endpoint and band words reconstructed by the selected mathematical site. -/
theorem stage_birthInput (v : (raw child).layout.Site) (x : PowerInput (s.result e q).pack.layout) :
    let progs := s.privatePrograms e q old siteID edgeID (Parallel.portRows k port) seed position
    birthInput (s.result e q).pack.layout edgeID (Parallel.portRows k port) (.inl v) (progs (.inl v)) x =
      birthInput (child v.1).pack.layout (rows v.1) port v.2 (old v.1 v.2) (childPowerInput s e q v x) := by
  intro progs
  let p := old v.1 v.2
  let ports := Parallel.portRows k port
  let before := CutCircuit.denseRows (raw child).layout s.slot
  let parallel := p.castWidth (Parallel.incoming_eq (fun j => (child j).pack.layout) v.1 v.2).symm
  let atInput := p.castWidth (s.input_incoming v.1 v.2).symm
  let y := cutPowerInput s e q v x
  have h := birthInput_orderedLayer ports e s.input s.label s.perm seed s.orient (0,false) q v before edgeID atInput x
  let rawInput := (Storage.dense (raw child).layout s.slot).powerInput y
  exact h.trans ((birthInput_dense (raw child).layout s.slot ports v parallel y).trans
    ((birthInput_numbered (raw child).layout (parallelName rows) ports v parallel s.slot hcap hslot rawInput).trans
      (birthInput_parallel port (fun j => (child j).pack.layout) rows v.1 v.2 p rawInput)))

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI

end
