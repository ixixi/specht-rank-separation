module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0417B
public import OAI.Computability.BorderVNP.PlaneProof.S0394
public import OAI.Computability.BorderVNP.PlaneProof.S0404B
public import OAI.Computability.BorderVNP.PlaneProof.S0391
public import OAI.Computability.BorderVNP.PlaneProof.S0418
public import OAI.Computability.BorderVNP.PlaneProof.S0411
public import OAI.Computability.BorderVNP.PlaneProof.S0416B
public import OAI.Computability.BorderVNP.PlaneProof.S0262

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalBottomReportHost

/-! # The actual retained bottom host of a numbered unary occurrence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Tracked

open Crossing

/-- A genuine equality of physical layouts transports each power-slot host
by the equality induced on site types. -/
theorem castLayout_power_site {D exp : ℕ} {P Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    {bits : P → ℕ} {N M : Network D P bits} (h : N = M)
    (t : Tracked Team Param Gadget exp N) (w : PowerSlot Team Param exp) :
    (t.castLayout h).words.site w = Eq.mp (congrArg Network.Site h) (t.words.site w) := by
  subst M
  rfl

end Diagonal.CellEntries.Tracked

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal.CellEntries Cover TeamContraction ParseBatch ParseBatchVerifier
open GridPlacement Prewire Diagonal.ExternalSew.GridHosts VPVNP VPVNP.ParseGrammar
open scoped Classical
set_option maxHeartbeats 1200000

variable {R r pins link n D q depth t inner g : ℕ} {Edge Gadget : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {state : Fin g}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The grouped and repeated seed puts the chosen slot at its genuine original
routed fine cell, independently of the hidden wires, leaf and bundle copy. -/
theorem bundle_power_site {copies : ℕ} (z : Fin copies → W.Hidden position) (i : Fin copies)
    (u : WeightSites n g r d) :
    (W.bundle (Gadget := Gadget) position copies z).words.site ((i,()),u) = cell position W.route (W.routedPowerSite position u) := by
  let original := W.seedGrid_eq position
  let t : Tracked Unit _ Gadget _ (W.seedGrid position) := ⟨W.seedTags position (z i),W.seedWords position (z i)⟩
  exact (Tracked.castLayout_power_site original t ((),u)).trans rfl

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSewnSeedPowerRead

/-! # One original wired grammar power occurrence on the returned cube path

The sewn endpoint reader is pulled back through the full enriched history,
to its original row-major bundle and its selected copy. At a passing tile the
bit is the named fine grammar power evaluated on its own site-local assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance nativePowerTeams {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j


open Inherited BorderVNP.Cube.Physical
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

variable (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position)
    {cn cd blocks cb ch ck cs : ℕ} {Cell : Type} [DecidableEq Cell]
    {cell : (network p fit position free count M bottom installed q).Site → Cell}
    (slot : LiveBit (network p fit position free count M bottom installed q) cell ↪ Slot cn cd blocks (ch*cb))
    (path : Physical.Path (network p fit position free count M bottom installed q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))
    (w0 : PowerSlot (Port (EnrichedOuter.fan S) (Fin copies × Unit) T) (PairedParameters k s) (Nat.clog 2 (r*(2*k+1)+1)))

/-- Reconstructed input to the original grouped public grid for this chosen
occurrence, including the actual saved cable order and exterior endpoint. -/
noncomputable def pathBundleInput : PowerInput ((wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
    (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies) :=
  let src := base (Gadget := Gadget) p fit W position bottom installed
  let terminal := EnrichedOuterReplay.terminal M y hy pos bottom src q z
  let old := enrichedPathPowerInput (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom installed
    hg q slot path bank (terminal.words.site w0)
  Eq.mpr (congrArg PowerInput installed.symm)
    (EnrichedOuterReplay.historyPowerInput y hy pos M bottom src T le_rfl z q w0 old)

/-- The individual fine verifier's recovered cable and exterior words for each
copy of the original bundle at the chosen path host. -/
noncomputable def pathSeedInput (i : Fin copies) : PowerInput (W.seedGrid position) :=
  W.seedCopyInput position (pathBundleInput p fit W position free count M bottom installed y hy pos hg q z slot path bank w0) i

variable (alive :
    let idx := portEquiv (EnrichedOuter.fan S) (Fin copies × Unit) T w0.1
    let seed := pathSeedInput p fit W position free count M bottom installed y hy pos hg q z slot path bank w0
    ∀ i : Fin copies, (W.seedGrid position).read (W.seedTags (Gadget := Gadget) position (z idx.1 i))
      (seed i).edges (seed i).ports ((W.seedWords (Gadget := Gadget) position (z idx.1 idx.2.1)).site (idx.2.2,w0.2)) ≠ 0)

include alive in
/-- Every true or false bit read on the sewn path is its specific fine grammar
slot's value on the original hidden assignment and recovered input of the selected
copy, provided the constituent copy tags at this site pass. -/
theorem path_localUse_seed :
    let idx := portEquiv (EnrichedOuter.fan S) (Fin copies × Unit) T w0.1
    let seed := pathSeedInput p fit W position free count M bottom installed y hy pos hg q z slot path bank w0
    (tags p fit W position free count M bottom installed y hy pos hg q z).words.localUse (pathEdges slot path)
      (fun _ f => bank f.val) w0.1 w0.2.1 w0.2.2 =
      let w := W.seedWords (Gadget := Gadget) position (z idx.1 idx.2.1)
      (W.seedGrid position).read w.selected (seed idx.2.1).edges (seed idx.2.1).ports
        (w.site (idx.2.2,w0.2)) (idx.2.2,w0.2) := by
  intro idx seed
  let src := base (Gadget := Gadget) p fit W position bottom installed
  let terminal := EnrichedOuterReplay.terminal M y hy pos bottom src q z
  let old := enrichedPathPowerInput (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom installed
    hg q slot path bank (terminal.words.site w0)
  let before := EnrichedOuterReplay.historyPowerInput y hy pos M bottom src T le_rfl z q w0 old
  let start := W.bundle (Gadget := Gadget) position copies (z idx.1)
  have sewn := enrichedSewn_localUse (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom installed
    y hy pos src hg q z slot path bank w0
  have history := EnrichedOuterReplay.terminal_power_read y hy pos M bottom src q z w0 old
  have original := Tracked.castLayout_power_read installed.symm start (idx.2,w0.2) before
  exact sewn.trans (history.trans (original.trans
    (W.bundle_power_read position (z idx.1) (idx.2,w0.2)
      (pathBundleInput p fit W position free count M bottom installed y hy pos hg q z slot path bank w0) alive)))

include alive in
/-- The same selected power is the chronological report's site-dependent
`retainedPowerAt`. Only incident lanes of this one original occurrence are
compared, so unrelated physical endpoint extensions may differ. -/
theorem path_localUse_retainedPowerAt
    (inputs : Fin ((EnrichedOuter.fan S)^T) → (W.seedGrid position).Site → Fin copies → PowerInput (W.seedGrid position))
    (edgeAt :
    let idx := portEquiv (EnrichedOuter.fan S) (Fin copies × Unit) T w0.1
    let seed := pathSeedInput p fit W position free count M bottom installed y hy pos hg q z slot path bank w0
    let c := (W.seedWords (Gadget := Gadget) position (z idx.1 idx.2.1)).site ((),w0.2)
      ∀ e : Incident (W.seedGrid position) c, (seed idx.2.1).edges e.val = (inputs idx.1 c idx.2.1).edges e.val)
    (portAt :
    let idx := portEquiv (EnrichedOuter.fan S) (Fin copies × Unit) T w0.1
    let seed := pathSeedInput p fit W position free count M bottom installed y hy pos hg q z slot path bank w0
    let c := (W.seedWords (Gadget := Gadget) position (z idx.1 idx.2.1)).site ((),w0.2)
      ∀ f : Attached (W.seedGrid position) c, (seed idx.2.1).ports f.val = (inputs idx.1 c idx.2.1).ports f.val) :
    let idx := portEquiv (EnrichedOuter.fan S) (Fin copies × Unit) T w0.1
    (tags p fit W position free count M bottom installed y hy pos hg q z).words.localUse (pathEdges slot path)
      (fun _ f => bank f.val) w0.1 w0.2.1 w0.2.2 =
      W.retainedPowerAt (Gadget := Gadget) position z (fun l c i => (inputs l c i).edges)
        (fun l c i => (inputs l c i).ports) idx.2.1 (idx.1,w0.2) := by
  intro idx
  let seed := pathSeedInput p fit W position free count M bottom installed y hy pos hg q z slot path bank w0
  let words := W.seedWords (Gadget := Gadget) position (z idx.1 idx.2.1)
  let c := words.site ((),w0.2)
  have he : (fun e : Incident (W.seedGrid position) c => (seed idx.2.1).edges e.val) =
      (fun e : Incident (W.seedGrid position) c => (inputs idx.1 c idx.2.1).edges e.val) := funext edgeAt
  have hf : (fun f : Attached (W.seedGrid position) c => (seed idx.2.1).ports f.val) =
      (fun f : Attached (W.seedGrid position) c => (inputs idx.1 c idx.2.1).ports f.val) := funext portAt
  exact (path_localUse_seed p fit W position free count M bottom installed y hy pos hg q z slot path bank w0 alive).trans
    (congrFun (congrArg₂ (words.selected c) he hf) ((),w0.2))

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOuterBirthInputs

/-! # Original physical birth lanes through the attained enriched outer history

At each tracked power slot, its private program and its mathematical selected
table pull the very same incidence words back through the entire replay.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Diagonal.ExternalSew Diagonal.CellEntries Diagonal.CellEntries.EnrichedOuterReplay
open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Site.Lineage PublicCapacity
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0298 (move)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

universe u
variable {D m start T exp : ℕ} [NeZero D] {K E P Team Param Gadget : Type} [Field K] [Field E]
    [Fintype P] [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, State S start P bits shape W t → Prop} {deep : S.floor+1+S.drop*T ≤ start}
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

/-- Enumerate the tracked team labels in the same nested order as the replay. -/
noncomputable local instance {n : ℕ} : Fintype (Port (fan S) Team n) := Replay.batchFinite (fan S) Team n

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {width : ℕ → ℕ}
    (M : Epoch.{u} deep ht good V width) (rows : M.F.SiteRows) {oldCap newCap : ℕ}
    (oldPort : Port (fan S) P t ↪ Fin oldCap) (nextPort : Port (fan S) P (t+1) ↪ Fin newCap)
    (fieldRows : M.FieldRows rows oldPort nextPort) (number : e.Entry → ℕ)
    (c : Fin (fan S) → Admissible good t)
    (old : ∀ j, @Site.Programs D _ (portFintype (k := fan S) (P := P) (b := t)) _ (c j).val.pack.layout)
    (tag : ∀ i, Tracked (Port (fan S) Team t) Param Gadget exp (c i).val.pack.layout)

include fieldRows in
/-- Every saved birth input lane at the selected power slot is the lane
read by the same retained child program before this epoch. -/
theorem privatePrograms_birthInput (q : (M.choice c).Index) (w : PowerSlot (Port (fan S) Team (t+1)) Param exp)
    (x : PowerInput ((M.choice c).term q).val.pack.layout) :
    let : Fintype (Port (fan S) P t) := portFintype
    let : Fintype (Port (fan S) P (t+1)) := portFintype
    let v := (emit M y hy pos c tag q).words.site w
    let v' := (tag w.1.1).words.site (w.1.2,w.2)
    birthInput ((M.choice c).term q).val.pack.layout ((M.choice c).term q).val.rows.edge nextPort
      v (M.privatePrograms rows c old number q v) x =
      birthInput (c w.1.1).val.pack.layout (c w.1.1).val.rows.edge oldPort v' (old w.1.1 v')
        (emitPowerInput y hy pos M c tag q w x) := by
  let : Fintype (Port (fan S) P t) := portFintype
  let : Fintype (Port (fan S) P (t+1)) := portFintype
  let run := M.run c
  let init := M.installedPrivatePrograms rows c old
  let input := fun i => EnrichedSiteReplay.installed run i (tag i)
  let final := ((M.choice c).term q).val.pack.layout
  let v := (emit M y hy pos c tag q).words.site w
  let v' := (tag w.1.1).words.site (w.1.2,w.2)
  let edge := fieldRows.layout.edges S.rounds (run.root q)
  let port := Flat.portRows S.rounds (rows.ports S.rounds)
  let progs := M.privatePrograms rows c old number q
  let f₁ := portFintype (k := fan S) (P := P) (b := t+1)
  let f₀ := instFintypeProd (Fin (fan S)) (Port (fan S) P t)
  let flatProgs := M.F.flatPrivatePrograms M.saveNames rows number run.flat init q
  have atFinal := birthInput_numbered final edge nextPort v (progs v) _ fieldRows.outputCap (fieldRows.outputRows c q) x
  have atPorts := birthInput_portNumbered final edge port progs nextPort fieldRows.outputPortCap fieldRows.outputPorts v x
  have changed := birthInput_instance f₀ f₁ final edge port flatProgs v x
  let before := DenseReplay.flatPowerInput M.F y hy pos (EnrichedSiteReplay.storage M.saveNames) run.flat input q w x
  have hi := M.installedPrivatePrograms_birthInput rows oldPort nextPort fieldRows c old w.1.1 v' before
  have hs := installed_power_site M c tag w.1.1 (w.1.2,w.2)
  have atInit : birthInput (M.view 0 (run.flat w.1.1)).pack.layout (fieldRows.layout.edges 0 (run.flat w.1.1)) (rows.ports 0)
      ((input w.1.1).words.site (w.1.2,w.2)) (init w.1.1 _) before =
      birthInput (c w.1.1).val.pack.layout (c w.1.1).val.rows.edge oldPort v' (old w.1.1 v')
        (EnrichedSiteReplay.installedPowerInput run w.1.1 v' before) :=
    (congrArg (fun s => birthInput (M.view 0 (run.flat w.1.1)).pack.layout (fieldRows.layout.edges 0 (run.flat w.1.1))
      (rows.ports 0) s (init w.1.1 s) before) hs).trans hi
  have pulled := M.F.flatPrivatePrograms_birthInput M.saveNames rows fieldRows.layout number y hy pos run.flat init input q w x
  exact (atFinal.trans (atPorts.trans changed)).trans (pulled.trans atInit)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {width : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V width) (rows : ∀ n hn, (M n hn).F.SiteRows)
    {cap : ℕ → ℕ} (ports : ∀ n, Port (fan S) P n ↪ Fin (cap n))
    (fieldRows : ∀ n hn, (M n hn).FieldRows (rows n hn) (ports n) (ports (n+1)))
    (number : e.Entry → ℕ)

private abbrev geometry (n : ℕ) (a : Admissible good n) := a.val.pack.layout

include fieldRows in
/-- The physical birth input at a power slot after the actual indexed outer step. -/
theorem stepPrivatePrograms_birthInput (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, @Site.Programs D _ (portFintype (k := fan S) (P := P) (b := n)) _ (c j).val.pack.layout)
    (tag : ∀ i, Tracked (Port (fan S) Team n) Param Gadget exp (c i).val.pack.layout)
    (q : (M.epoch n c).Index) (w : PowerSlot (Port (fan S) Team (n+1)) Param exp)
    (x : PowerInput ((M.epoch n c).term q).val.pack.layout) :
    let : Fintype (Port (fan S) P n) := portFintype
    let : Fintype (Port (fan S) P (n+1)) := portFintype
    let v := (advance M y hy pos n c tag q).words.site w
    let v' := (tag w.1.1).words.site (w.1.2,w.2)
    birthInput ((M.epoch n c).term q).val.pack.layout ((M.epoch n c).term q).val.rows.edge (ports (n+1))
      v (M.stepPrivatePrograms rows number hn c old q v) x =
      birthInput (c w.1.1).val.pack.layout (c w.1.1).val.rows.edge (ports n) v' (old w.1.1 v')
        (advancePowerInput y hy pos M n hn c tag w q x) := by
  let : Fintype (Port (fan S) P n) := portFintype
  let : Fintype (Port (fan S) P (n+1)) := portFintype
  let state := fun a : Admissible good (n+1) => Tracked (Port (fan S) Team (n+1)) Param Gadget exp a.val.pack.layout
  let env := fun a : Admissible good (n+1) => PowerInput a.val.pack.layout → PowerInput (c w.1.1).val.pack.layout
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  let value (a : Admissible good (n+1)) (t : state a) (p : Site.Programs a.val.pack.layout) (x' : PowerInput a.val.pack.layout) :=
    birthInput a.val.pack.layout a.val.rows.edge (ports (n+1)) (t.words.site w) (p _) x'
  let prior (x' : PowerInput (c w.1.1).val.pack.layout) := birthInput (c w.1.1).val.pack.layout (c w.1.1).val.rows.edge
    (ports n) ((tag w.1.1).words.site (w.1.2,w.2)) (old w.1.1 _) x'
  have carry {z z' : ProfileSum (Admissible good (n+1))} (he : z=z') (f : ∀ j, state (z'.term j))
      (g : ∀ j, env (z'.term j)) (p : family z') (ok : ∀ j x', value _ (f j) (p j) x' = prior (g j x')) :
      ∀ j x', value _ (move (V := state) he.symm f j) (Eq.mpr (congrArg family he) p j) x' =
        prior (move (V := env) he.symm g j x') := by
    subst z'
    exact ok
  unfold advance
  rw [dite_eq_left hn]
  exact carry (dite_eq_left hn) (emit (M n hn) y hy pos c tag)
    (fun j => emitPowerInput y hy pos (M n hn) c tag j w) ((M n hn).privatePrograms (rows n hn) c old number)
    (fun j => (M n hn).privatePrograms_birthInput y hy pos (rows n hn) (ports n) (ports (n+1)) (fieldRows n hn) number c old tag j w) q x

variable {Hidden : Type} (bottom : Admissible good 0)
    (base : @Site.Programs D _ (portFintype (k := fan S) (P := P) (b := 0)) _ bottom.val.pack.layout)
    (seed : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

include fieldRows in
/-- All original birth lanes agree on the actual retained owner and row-major
leaf through the complete selected outer history. -/
theorem historyPrivatePrograms_birthInput (n : ℕ) (hn : n≤T) (z : Fin ((fan S)^n) → Hidden)
    (q : (packHistory bottom M.epoch n).Index) (w : PowerSlot (Port (fan S) Team n) Param exp)
    (x : PowerInput ((packHistory bottom M.epoch n).term q).val.pack.layout) :
    let : Fintype (Port (fan S) P n) := portFintype
    let a := (packHistory bottom M.epoch n).term q
    let v := (Outer.term (geometry (good := good)) bottom M.epoch seed (advance M y hy pos) n z q).words.site w
    let : Fintype (Port (fan S) P 0) := portFintype
    let idx := portEquiv (fan S) Team n w.1
    let old := (seed (z idx.1)).words.site (idx.2,w.2)
    birthInput a.val.pack.layout a.val.rows.edge (ports n) v (M.historyPrivatePrograms rows number bottom base n hn q v) x =
      birthInput bottom.val.pack.layout bottom.val.rows.edge (ports 0) old (base old)
        (historyPowerInput y hy pos M bottom seed n hn z q w x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let h := Nat.lt_of_succ_le hn
    let H := packHistory bottom M.epoch n
    let c := fun j : Fin (fan S) => H.term (q.1 j)
    let sub := fun j : Fin (fan S) => fun i => z (copyIndex (fan S) n (j,i))
    let tag := fun j => Outer.term (geometry (good := good)) bottom M.epoch seed (advance M y hy pos) n (sub j) (q.1 j)
    let old := fun j => M.historyPrivatePrograms rows number bottom base n h.le (q.1 j)
    exact (M.stepPrivatePrograms_birthInput y hy pos rows ports fieldRows number n h c old tag q.2 w x).trans
      (ih h.le (sub w.1.1) (q.1 w.1.1) (w.1.2,w.2) _)

include fieldRows in
/-- In the flattened outer directory each retained native birth lane equals its
original input lane on the reconstructed original leaf. -/
theorem terminalPrivatePrograms_birthInput (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden)
    (w : PowerSlot (Port (fan S) Team T) Param exp)
    (x : PowerInput (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout) :
    let : Fintype (Port (fan S) P T) := portFintype
    let a := (packHistory bottom M.epoch T).term q
    let v := (terminal M y hy pos bottom seed q z).words.site w
    let : Fintype (Port (fan S) P 0) := portFintype
    let idx := portEquiv (fan S) Team T w.1
    let old := (seed (z idx.1)).words.site (idx.2,w.2)
    birthInput (flattenPack T a.val.pack).layout a.val.rows.edge (Flat.portRows T (ports T))
      v (M.terminalPrivatePrograms rows number bottom base q v) x =
      birthInput bottom.val.pack.layout bottom.val.rows.edge (ports 0) old (base old)
        (historyPowerInput y hy pos M bottom seed T le_rfl z q w ⟨x.edges,nestedPorts bits (fan S) T x.ports⟩) := by
  let : Fintype (Port (fan S) P T) := portFintype
  let a := (packHistory bottom M.epoch T).term q
  let v := (terminal M y hy pos bottom seed q z).words.site w
  exact (birthInput_flat T a.val.pack a.val.rows.edge (ports T) v
    (M.historyPrivatePrograms rows number bottom base T le_rfl q v) x).trans
    (M.historyPrivatePrograms_birthInput y hy pos rows ports fieldRows number bottom base seed T le_rfl z q w _)

end Machine
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowLabelPublished

/-! # Label scratch on the compact directory produced by the native geometry

Both incoming sparse tables have their physical widths and valid endpoint
names after the private placement and compact publication. The transmitted
pin vector supplies the chooser's output arrays on that same memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open Crossing Packing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical
open VPVNP.BurstRAM BorderVNP.Cube CubeHeaderInstall

/-- The actual memory returned by the delivery writer meets all requirements
of the two public label passes, using the physical intercell volume and the
maximum literal demand of all teams for the arithmetic envelope. -/
theorem labelPrefixFits_published {W D s n d k b : ℕ} {pub : Arg → Word W} {f : BroadcastFrame}
    {raw : List Bool} (a : CubeArena.Layout) (old : Fin 81 → Word W)
    (fresh profile gates outputs width off ell : ℕ) (start mid : Memory W)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw start)
    {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin a.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin n)
    {σ : Type*} [Fintype σ] (F : Fields s a.cables n a.cells d k b σ) {x : σ → Bool}
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (small : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (hb : b ≤ W) (positive : 0 < a.cells)
    (dir : Directory.Layout) (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (block : ∀ key, bits (live key) = dir.block) (bounds : dir.DestinationBounds)
    (fields : 0 < dir.fields) (tails : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    (origin dest gap : ℕ)
    (img : RoutingOutputs.Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings start))
    (header : RoutingOutputs.Header (pub 0).val origin a.cables a.cells dir.entries (readings start))
    (demand : readings start ((pub 0).val+8) = dest)
    (prior : (pub 0).val+112 ≤ dest) (copy : f.dst+raw.length ≤ dest)
    (clear : (pub 0).val+9 < f.dst ∨ f.dst+raw.length ≤ (pub 0).val+9)
    (cables : origin+a.cables*3 ≤ a.publicBase) (frame : (pub 0).val+58 < a.header.header)
    (alpha : 0 < a.header.d) (top : a.stop < 2^W)
    (envelope : LabelIndex.wordEnvelope a.alphabet (Diagonal.ExternalSew.intercellWidth N cell +
      dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^W) :
    let base := (pub 0).val
    let q := RoutingOutputs.privateLayout base origin a.cables a.cells dir.entries dir.description gap
    let tables := RoutingOutputs.bases origin a.cables a.cells dir.entries
    let pp := Directory.ISA.placement (readings mid) q.raw
    let lp := Directory.ISA.placement (readings mid) tables.livePairs
    let rows := dir.directory pp lp
    let result := Directory.ISA.publish mid base dest rows
    q.Image (readings start) dir.entries (readings mid) → q.Fits W (readings start) →
    dest+7*rows.length ≤ origin → rows.length < 2^W →
    (∀ i : Fin rows.length, ∀ v ∈ rows[i.val].words, v < 2^W) →
    LabelPrefixFits base W (readings result) := by
  intro base q tables pp lp rows result placed room sep cnt rawFit
  let t := LabelIndex.layout base (readings result)
  obtain ⟨co,cc,loc,rc,cn⟩ := RoutingOutputs.chooser_header (readings start) mid rows header demand
    (show base+11 < origin by omega) (show base+11 < dest by omega) placed cnt
  change t.cables = origin at co
  change t.cableCount = a.cables at cc
  change t.deliveries = dest at loc
  change t.deliveryCount = rows.length at rc
  change t.cells = a.cells at cn
  let l : LabelIndex.Layout := { t with
    cables := origin
    cableCount := a.cables
    deliveries := dest
    deliveryCount := rows.length
    cells := a.cells }
  have same : l = t := by dsimp only [l]; rw [← co,← cc,← loc,← rc,← cn]
  obtain ⟨_,_,ep,_⟩ := RoutingOutputs.after_private_placement l N cell aux siteID edgeID portID F x
    net code small hk hb positive dir original live block bounds base gap (readings start) mid
    img placed room rfl (by change base+9 < origin; omega) (by change base+9 < dest; omega)
    (.inr sep) rawFit
  have volume := CableTriples.published_inputWidth l N cell aux siteID edgeID portID F x net code hk le_rfl hb mid
    (img.cable_after_private F hk hb _ _ base origin dir.description gap (readings start) mid placed)
    dir pp lp base bounds.processors fields bounds.block tails rfl (by change base+9 < dest; omega)
    (by change base+9 < origin; omega) (.inr sep) rawFit
  change LabelIndex.Endpoints l (readings result) at ep
  change LabelIndex.inputWidth l (readings result) ≤ _ at volume
  rw [same] at ep volume
  have finalPins := pins.placedDirectory origin a.cables a.cells dir.entries dir.description gap dest rows
    placed (by omega) (by omega) prior copy clear
  apply finalPins.labelPrefixFits a old fresh profile gates outputs width off ell ep cc cn
    (show t.cables+t.cableCount*3 ≤ a.publicBase by omega)
    (show t.deliveries+t.deliveryCount*7 ≤ a.publicBase by omega) frame alpha top
  change LabelIndex.wordEnvelope a.alphabet (LabelIndex.inputWidth t (readings result)) < 2^W
  apply lt_of_le_of_lt _ envelope
  unfold LabelIndex.wordEnvelope
  gcongr

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end
