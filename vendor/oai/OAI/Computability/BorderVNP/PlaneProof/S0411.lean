module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0404
public import OAI.Computability.BorderVNP.PlaneProof.S0396
public import OAI.Computability.BorderVNP.PlaneProof.S0375
public import OAI.Computability.BorderVNP.PlaneProof.S0368

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalOuterPowerRead

/-! # Pointwise original power bits on the complete enriched outer history

The pullback follows the actual retained site in every selected histogram and
subdivision. Starting with arbitrary final endpoint words, the result specifies
the original leaf, private assignment, parameter and exponent bit read there.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedOuterReplay

open Crossing Shortening Adaptive Packing Cover Epoch Epoch.Round PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity Diagonal.ExternalSew
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0298 (move)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
universe u

variable {D m start T exp : ℕ} [NeZero D] {K E P Team Param Gadget : Type} [Field K] [Field E]
    [Fintype P] [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

/-- The nested team digits selecting the child cable words at an outer level. -/
noncomputable local instance outerReadPowerTeams {n : ℕ} : Fintype (Port (fan S) Team n) := Replay.batchFinite (fan S) Team n

section Step
variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (M : EnrichedOuter.Epoch.{u} deep ht good V w) (c : Fin (fan S) → Admissible good t)
    (tags : ∀ i, Tracked (Port (fan S) Team t) Param Gadget exp (c i).val.pack.layout)

/-- Pull the words supplied to a final epoch owner back to its chosen child site. -/
noncomputable def emitPowerInput (q : (M.choice c).Index) (w : PowerSlot (Port (fan S) Team (t+1)) Param exp)
    (x : PowerInput ((M.choice c).term q).val.pack.layout) : PowerInput (c w.1.1).val.pack.layout := by
  let : Fintype (Port (fan S) P t) := portFintype
  let run := M.run c
  let ts := fun i => EnrichedSiteReplay.installed run i (tags i)
  let old := DenseReplay.flatPowerInput M.F y hy pos (EnrichedSiteReplay.storage M.saveNames) run.flat ts q w x
  exact EnrichedSiteReplay.installedPowerInput run w.1.1 ((tags w.1.1).words.site (w.1.2,w.2)) old

theorem emit_power_read (q : (M.choice c).Index) (w : PowerSlot (Port (fan S) Team (t+1)) Param exp)
    (x : PowerInput ((M.choice c).term q).val.pack.layout) :
    (emit M y hy pos c tags q).powerRead w x =
      (tags w.1.1).powerRead (w.1.2,w.2) (emitPowerInput y hy pos M c tags q w x) := by
  let : Fintype (Port (fan S) P t) := portFintype
  let run := M.run c
  let ts := fun i => EnrichedSiteReplay.installed run i (tags i)
  exact (DenseReplay.flat_power_read M.F y hy pos (EnrichedSiteReplay.storage M.saveNames) run.flat ts q w x).trans
    (EnrichedSiteReplay.installed_power_read run w.1.1 (tags w.1.1) (w.1.2,w.2) _)

end Step

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {width : ℕ → ℕ → ℕ}
    (M : EnrichedOuter.Machine.{0,u} deep good V width)

/-- The same owner-word pullback on the branch index of the actual outer program. -/
noncomputable def advancePowerInput (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (tags : ∀ i, Tracked (Port (fan S) Team n) Param Gadget exp (c i).val.pack.layout)
    (w : PowerSlot (Port (fan S) Team (n+1)) Param exp) :
    (q : (M.epoch n c).Index) → PowerInput ((M.epoch n c).term q).val.pack.layout → PowerInput (c w.1.1).val.pack.layout :=
  move (V := fun a : Admissible good (n+1) => PowerInput a.val.pack.layout → PowerInput (c w.1.1).val.pack.layout)
    (dite_eq_left hn : M.epoch n c = _).symm (fun j => emitPowerInput y hy pos (M n hn) c tags j w)

theorem advance_power_read (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (tags : ∀ i, Tracked (Port (fan S) Team n) Param Gadget exp (c i).val.pack.layout)
    (w : PowerSlot (Port (fan S) Team (n+1)) Param exp) (q : (M.epoch n c).Index)
    (x : PowerInput ((M.epoch n c).term q).val.pack.layout) :
    (advance M y hy pos n c tags q).powerRead w x =
      (tags w.1.1).powerRead (w.1.2,w.2) (advancePowerInput y hy pos M n hn c tags w q x) := by
  let state := fun a : Admissible good (n+1) => Tracked (Port (fan S) Team (n+1)) Param Gadget exp a.val.pack.layout
  let env := fun a : Admissible good (n+1) => PowerInput a.val.pack.layout → PowerInput (c w.1.1).val.pack.layout
  have carry {z z' : ProfileSum (Admissible good (n+1))} (he : z=z') (f : ∀ j, state (z'.term j))
      (g : ∀ j, env (z'.term j)) (hf : ∀ j x', (f j).powerRead w x' = (tags w.1.1).powerRead (w.1.2,w.2) (g j x')) :
      ∀ j x', (move (V := state) he.symm f j).powerRead w x' =
        (tags w.1.1).powerRead (w.1.2,w.2) (move (V := env) he.symm g j x') := by
    subst z'
    exact hf
  unfold advance
  rw [dite_eq_left hn]
  exact carry (dite_eq_left hn) (emit (M n hn) y hy pos c tags) (fun j => emitPowerInput y hy pos (M n hn) c tags j w)
    (fun j => emit_power_read y hy pos (M n hn) c tags j w) q x

variable {Hidden : Type} (bottom : Admissible good 0) (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

private abbrev layout (n : ℕ) (c : Admissible good n) := c.val.pack.layout

/-- Reassemble the original input words for the chosen site through all the actual
outer histograms, taking exactly its child at every branch. -/
noncomputable def historyPowerInput : (n : ℕ) → n ≤ T → (z : Fin ((fan S)^n) → Hidden) →
    (q : (packHistory bottom M.epoch n).Index) → PowerSlot (Port (fan S) Team n) Param exp →
      PowerInput ((packHistory bottom M.epoch n).term q).val.pack.layout → PowerInput bottom.val.pack.layout
  | 0, _, _, _, _, x => x
  | n+1, hn, z, q, w, x =>
    let h := Nat.lt_of_succ_le hn
    let H := packHistory bottom M.epoch n
    let c := fun j : Fin (fan S) => H.term (q.1 j)
    let sub := fun j : Fin (fan S) => fun i => z (copyIndex (fan S) n (j,i))
    let tag := fun j => Outer.term (layout (good := good)) bottom M.epoch base (advance M y hy pos) n (sub j) (q.1 j)
    historyPowerInput n h.le (sub w.1.1) (q.1 w.1.1) (w.1.2,w.2) (advancePowerInput y hy pos M n h c tag w q.2 x)

/-- The terminal tracked read is the true original bit at the designated leaf and
inside batch, on the explicitly reassembled physical words for that retained site. -/
theorem terminal_power_read (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden)
    (w : PowerSlot (Port (fan S) Team T) Param exp) (x : PowerInput ((packHistory bottom M.epoch T).term q).val.pack.layout) :
    let idx := portEquiv (fan S) Team T w.1
    (terminal M y hy pos bottom base q z).powerRead w x =
      (base (z idx.1)).powerRead (idx.2,w.2) (historyPowerInput y hy pos M bottom base T le_rfl z q w x) := by
  have nested (n : ℕ) (hn : n≤T) (q' : (packHistory bottom M.epoch n).Index) (z' : Fin ((fan S)^n) → Hidden)
      (w' : PowerSlot (Port (fan S) Team n) Param exp) (x' : PowerInput ((packHistory bottom M.epoch n).term q').val.pack.layout) :
      let idx := portEquiv (fan S) Team n w'.1
      (Outer.term (layout (good := good)) bottom M.epoch base (advance M y hy pos) n z' q').powerRead w' x' =
        (base (z' idx.1)).powerRead (idx.2,w'.2) (historyPowerInput y hy pos M bottom base n hn z' q' w' x') := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let h := Nat.lt_of_succ_le hn
      let H := packHistory bottom M.epoch n
      let c := fun j : Fin (fan S) => H.term (q'.1 j)
      let sub := fun j : Fin (fan S) => fun i => z' (copyIndex (fan S) n (j,i))
      let tag := fun j => Outer.term (layout (good := good)) bottom M.epoch base (advance M y hy pos) n (sub j) (q'.1 j)
      exact (advance_power_read y hy pos M n h c tag w' q'.2 x').trans
        (ih h.le (q'.1 w'.1.1) (sub w'.1.1) (w'.1.2,w'.2) _)
  exact nested T le_rfl q z w x

end Diagonal.CellEntries.EnrichedOuterReplay

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFlatBirthInput

/-! # Exact physical birth input under the final flat port numbering -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Shortening Shortening.Adaptive Diagonal.CellEntries Site.Programs

variable {k D ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {R : Type*} (b : ℕ)
    [Fintype (Port k P b)] (p : Pack D (Port k P b) (width bits k b) R)
    (edges : p.layout.Edge ↪ Fin ne) (ports : Port k P b ↪ Fin np) (v : p.layout.Site)
    (s : Lineage (Inherited.incoming p.layout v))

/-- Flattening the public exterior rows retains the original site checker and
its complete input vector on the true inverse row-major port labeling. -/
theorem birthInput_flat (x : PowerInput (flattenPack b p).layout) :
    birthInput (flattenPack b p).layout edges (Flat.portRows b ports) v
      (s.castWidth (Flat.incoming_eq b p v).symm) x =
      birthInput p.layout edges ports v s ⟨x.edges,nestedPorts bits k b x.ports⟩ := by
  apply congrArg (fun a => extendWork (s.retention.readInput a))
  funext j
  exact flat_inputWords b p edges ports v (fun u => x.edges u.val) (fun u => x.ports u.val) (Fin.cast s.size j)

end Packing.Inherited.Site.Lineage

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSubdivisionBirthInputs

/-! # Physical birth words on the installed endpoint subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Shortening Diagonal.CellEntries Diagonal.ExternalSew PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity DirectoryCircuit Site.Programs
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0277 (sameStorage)
open scoped Classical

variable {D ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (progs : Site.Programs N)

/-- The zero-level and parent port enumerations sort the same incoming fields. -/
theorem birthInput_instance {D ne np : ℕ} {P : Type} {bits : P → ℕ} (f g : Fintype P)
    (N : Network D P bits) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (progs : @Site.Programs D P f bits N) (v : N.Site) (x : PowerInput N) :
    @birthInput D ne np P g bits N edges ports v (@changePrivateInstance D P bits N f g progs v) x =
      @birthInput D ne np P f bits N edges ports v (progs v) x := by
  obtain rfl : g = f := Subsingleton.elim _ _
  rfl

/-- A saved layout equality transports the numerical input together with its checker. -/
theorem birthInput_same {Q : Network D P bits} {sh : Shape} (h : N = Q)
    (rows : Rows sh N) (v : N.Site) (x : PowerInput Q) :
    birthInput Q (RowTrace.sameRows h rows).edge ports ((Retains.ofEq h).site v)
      (samePrivatePrograms h progs _) x =
      birthInput N rows.edge ports v (progs v) ((sameStorage h).powerInput x) := by
  subst Q
  rfl

/-- Changing the ambient port capacity preserves the word when its occupied numeric names agree. -/
theorem birthInput_portNumbered {np' : ℕ} (ports' : P ↪ Fin np') (cap : np' = np)
    (names : ∀ a, (ports' a).val = (ports a).val) (v : N.Site) (x : PowerInput N) :
    birthInput N edges ports' v (progs v) x = birthInput N edges ports v (progs v) x := by
  subst np'
  obtain rfl : ports' = ports := DFunLike.ext _ _ fun a => Fin.ext (names a)
  rfl

/-- The ordered subdivision cuts deliver the actual first or last hop selected at
the retained endpoint, also when a cable loops back to the same original site. -/
theorem birthInput_subdivide {nc : ℕ} (route : N.WireRoutes) (next : (N.subdivide route).Edge ↪ Fin nc)
    (v : N.Site) (x : PowerInput (N.subdivide route)) :
    birthInput (N.subdivide route) next ports (.inl v)
      (Subdivision.subdividePrivatePrograms N route edges next ports progs (.inl v)) x =
      birthInput N edges ports v (progs v) (x.beforeSubdivision route v) := by
  let wire := fun e : Incident (N.subdivide route) (.inl v) => x.edges e.val
  let port := fun p : Attached (N.subdivide route) (.inl v) => x.ports p.val
  have same : Subdivision.oldWires N route v wire = fun u : Incident N v => (x.beforeSubdivision route v).edges u.val := by
    funext e j
    by_cases h : N.src e.val = v <;> simp [Subdivision.oldWires,PowerInput.beforeSubdivision,h,wire]
  exact congrArg (fun a => extendWork ((progs v).retention.readInput (a ∘ Fin.cast (progs v).size)))
    ((Subdivision.read_inputs N route v edges next ports wire port).trans
      (congrArg (fun z => inputWords N edges ports v z (Subdivision.oldPorts N route v port)) same))

end Packing.Inherited.Site.Lineage

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Diagonal.ExternalSew Diagonal.CellEntries Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Site.Lineage PublicCapacity
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0396 (sameHost)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0277 (sameStorage)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P]
    {bits : P → ℕ} {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows) {oldCap newCap : ℕ}
    (oldPort : Port (fan S) P t ↪ Fin oldCap) (nextPort : Port (fan S) P (t+1) ↪ Fin newCap)
    (fieldRows : E.FieldRows rows oldPort nextPort)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)

/-- The attained child directory preserves every native birth lane on the endpoint
words reconstructed through its actual subdivision and sparse save. -/
theorem installedPrivatePrograms_birthInput (i : Fin (fan S)) (v : (c i).val.pack.layout.Site)
    (x : PowerInput (E.view 0 ((E.run c).flat i)).pack.layout) :
    let run := E.run c
    let host := (enrichedInstalledHosts run.flat run.initialSites run.originalPack i).site v
    birthInput (E.view 0 (run.flat i)).pack.layout (fieldRows.layout.edges 0 (run.flat i)) (rows.ports 0) host
      (E.installedPrivatePrograms rows c old i host) x =
      birthInput (c i).val.pack.layout (c i).val.rows.edge oldPort v (old i v)
        (EnrichedSiteReplay.installedPowerInput run i v x) := by
  intro run host
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let port₀ : Port (fan S) P t ↪ Fin (rows.nPort 0) := rows.ports 0
  let prior := samePrivatePrograms orig (old i)
  let r := a.routes.routes S.radius
  let f₀ := portFintype (k := fan S) (P := P) (b := t)
  let f₁ := portFintype (k := S.fanIn) (P := Port (fan S) P t) (b := 0)
  let prior' := @changePrivateInstance D _ _ a.pack.layout f₀ f₁ prior
  let v' := (Retains.ofEq orig).site v
  let sub := @Subdivision.subdividePrivatePrograms D _ _ _ _ f₁ _ a.pack.layout r raw.edge new.edge port₀ prior'
  let before := (sameStorage saved).powerInput x
  let original := before.beforeSubdivision r v'
  have agree : (sameStorage orig).powerInput original = EnrichedSiteReplay.installedPowerInput run i v x :=
    congrArg (fun u => (sameStorage orig).powerInput (before.beforeSubdivision r u)) (sameHost orig v).symm
  rw [←agree]
  exact (birthInput_numbered _ (E.installedFieldRows c i).edge port₀ host (E.installedPrivatePrograms rows c old i host)
    _ (fieldRows.inputCap c) (fieldRows.inputRows c i) x).trans
    ((@birthInput_same D _ _ f₁ _ _ port₀ sub _ _ saved new (.inl v') x).trans
    ((@birthInput_subdivide D _ _ _ f₁ _ _ raw.edge port₀ prior' _ r new.edge v' before).trans
    ((birthInput_instance f₀ f₁ _ raw.edge port₀ prior v' original).trans
    ((birthInput_same _ port₀ (old i) orig (c i).val.rows v original).trans
    (birthInput_portNumbered _ (c i).val.rows.edge oldPort (old i) port₀ fieldRows.inputPortCap fieldRows.inputPorts v _)))))

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI

end
