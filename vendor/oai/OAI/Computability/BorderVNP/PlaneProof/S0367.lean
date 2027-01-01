module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0358
public import OAI.Computability.BorderVNP.PlaneProof.S0340
public import OAI.Computability.BorderVNP.PlaneProof.S0319
public import OAI.Computability.BorderVNP.PlaneProof.S0302
public import OAI.Computability.BorderVNP.PlaneProof.S0357
public import OAI.Computability.BorderVNP.PlaneProof.S0350
public import OAI.Computability.BorderVNP.PlaneProof.S0341
public import OAI.Computability.BorderVNP.PlaneProof.S0331
public import OAI.Computability.BorderVNP.PlaneProof.S0268

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryNormalizedReturn

/-! # The compiled terminal frame on the attained outer successor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity
open Shortening.PublicSegments Shortening.PublicRelative Shortening.PreparedBins
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

universe u v

section Frame

variable {Move X Y Z : Type} [Fintype Move] [Fintype X] [Fintype Y] [Fintype Z] {q w a b : ℕ} {outer inner : Shape}
    (hlev : a=b) (hshape : outer=inner)
    (f : Frame Y (Z ⊕ RouteRows.Pins Move q (a+1) inner.sites inner.edges w))

/-- Use the attained inner state as the terminal frame's input and return all route columns
at their prescribed outer indices. -/
noncomputable def terminalPost : Frame (X ⊕ Y) (RouteRows.Pins Move q (b+1) outer.sites outer.edges w) :=
  (f.subst (Frame.initial Sum.inr)).select (Sum.inr ∘ returnedPin hlev hshape)

/-- Reindexing the output and retaining the terminal inputs adds no gates. -/
theorem terminalPost_size : (terminalPost (X := X) hlev hshape f).size = f.size := by
  simp [terminalPost]

/-- Every computed outer wire is the corresponding wire of the selected terminal frame. -/
theorem terminalPost_eval (x : X → Bool) (y : Y → Bool) :
    (terminalPost hlev hshape f).eval (Sum.elim x y) = f.eval y ∘ Sum.inr ∘ returnedPin hlev hshape := by
  have stored : (Frame.initial (Sum.inr : Y → X ⊕ Y)).eval (Sum.elim x y) = y := funext fun j => by simp
  funext i
  simp [terminalPost,stored]

end Frame

variable {D m : ℕ} [NeZero D] {K : Type v} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T t V E w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {budget : ℕ → ℕ}
    (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T)
    {A : ℕ → Type u} {view : S.GeometricView (offset S start t) (Port (fan S) P t) (width bits (fan S) t) A}
    {F : S.EnrichedProgram (offset S start t) view}
    {Data : Type} [Fintype Data]
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (flat : Fin (fan S) → A 0) (words : A S.rounds → Terminal.Input Data V E w → Bool)

/-- The calibrated terminal pass, including its one-hot motion output. -/
noncomputable abbrev TerminalCircuit (S : SiteSchedule e) (Data : Type) [Fintype Data] (d V E w : ℕ) :=
  Frame (Terminal.Input Data V E w) (Terminal.Selected D S.motions ↥(allowedMoves (Cube D) S.budget)
    (Fintype.card (Cube D)) (d+2) V E w)

/-- The native execution and the exact assigned successor on each of its actual histories. -/
structure Returned
    (post : Frame ((Fin (fan S) × Pins S start shape w t) ⊕ Terminal.Input Data V E w)
      (Pins S start shape w (t+1)))
    (dir : ∀ a, Directory (view S.rounds a) V E) (hshape : shape (t+1) = ⟨V,E⟩) where
  /-- The enriched execution on the supplied child packs with their routes at the starting inner level. -/
  run : SiteSchedule.EnrichedExecution F (fun i => (c i).val.pack) (routes deep ht c)
  leaves : run.flat = flat
  /-- Site and cable row numbers of the flattened terminal pack for each attained histogram. -/
  rows : ∀ q : F.Hist run.flat, Rows (shape (t+1)) (flattenPack S.rounds (F.terminal run.flat q).pack).layout
  /-- Endpoint used for the dummy loop at each vacant cable row of the returned pack. -/
  dummy : ∀ q : F.Hist run.flat, Fin (shape (t+1)).edges → (flattenPack S.rounds (F.terminal run.flat q).pack).layout.Site
  rows_eq : ∀ q : F.Hist run.flat, rows q = returnedRows hshape
    (Terminal.boundaryRows (dir (run.root q))).flatten
  dummy_eq : ∀ q : F.Hist run.flat, dummy q = returnedDummy
    (p := flattenPack S.rounds (F.terminal run.flat q).pack) hshape (dir (run.root q)).dummy
  closed : ∀ q : F.Hist run.flat, Good budget (t+1) (State.mk
    (flattenPack S.rounds (F.terminal run.flat q).pack)
    (reindexRoutes (levels S deep ht).2.1 (run.output.out q).routes.flatten) (rows q) (dummy q)
    (post.eval (Sum.elim (childWords c) (words (run.root q)))))

private theorem returnedRows_site {D : ℕ} {K : Type*} {P : Type} {bits : P → ℕ} {p : Pack D P bits K}
    {inner outer : Shape} (hshape : outer = inner) (row : Rows inner p.layout) (v : p.layout.Site) :
    ((returnedRows (p := p) hshape row).site v).val = (row.site v).val := by
  subst outer
  rfl

section Attachment

variable {deep ht c flat words} {post} {dir} {hshape}

/-- The returned site number of each flat external port is the terminal state's stored
site number for the corresponding nested port. -/
theorem Returned.rows_attach (R : Returned (F := F) deep ht c flat words post dir hshape)
    (q : F.Hist R.run.flat) (z : Fin (fan S) × Port (fan S) P t) :
    ((R.rows q).site ((flattenPack S.rounds (F.terminal R.run.flat q).pack).layout.attach z)).val =
      ((dir (R.run.root q)).sites ((F.terminal R.run.flat q).pack.layout.attach
        ((portEquiv S.fanIn (Port (fan S) P t) S.rounds).symm z))).val := by
  rw [R.rows_eq q]
  exact returnedRows_site (p := flattenPack S.rounds (F.terminal R.run.flat q).pack) hshape
    (Terminal.boundaryRows (dir (R.run.root q))).flatten _

end Attachment

variable {field : FieldBit (↥(S.source.catalog S.rounds)) (Cube D) (S.level (offset S start t) S.rounds+1) → Data}

set_option maxHeartbeats 1500000 in
/-- Execute the calibrated terminal motion on the stored named words. Both the physical row
certificate and the expanded record budget refer to the output of this very histogram. -/
theorem returned_execution (hshape : shape (t+1) = ⟨V,E⟩)
    (f : TerminalCircuit S Data (offset S start t) V E w)
    (runs : S.RunsEnriched.{u,v} (offset S start t))
    (cert : S.TerminalFrame (factorEnum D) (offset S start t) V E w field f)
    (placed : ∀ a, PlacedAt (S.source.catalog S.rounds) S.radius (view S.rounds a))
    (measure : ∀ i a, Nonempty (Stage.Measurements (F.stage i a) S.positiveFanIn S.saving S.tolerance
      (S.source.pattern i).mean (S.source.pattern i).motion))
    (save : F.SaveNames) (records : ∀ i a, (F.stage i a).RecordFactor e (S.source.pattern i).record)
    (dir : ∀ a, Directory (view S.rounds a) V E)
    (reads : ∀ a, (dir a).Reads (S.source.catalog S.rounds) field (words a))
    (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
    (originalPack : ∀ i, (initial i).pack = (c i).val.pack)
    (originalRoutes : ∀ i, HEq (initial i).routes (routes deep ht c i))
    (originalPotential : ∀ i, (initial i).routes.potential S.weight = (routes deep ht c i).potential S.weight)
    (nextCap : S.recordFactor*(1+budget t) ≤ 1+budget (t+1)) :
    ∃ R : Returned (F := F) deep ht c flat words (terminalPost (levels S deep ht).2.1 hshape f) dir hshape,
      ∀ q τ, f.eval (words (R.run.root q)) (.inl τ) = decide (τ = R.run.selected q) := by
  let root := (flatChoice F.system flat).term
  obtain ⟨motion,out,minimum,returned⟩ := runs.withReturnedRows cert placed measure save flat initial
    (fun q => dir (root q)) (fun q => words (root q)) (fun q => reads (root q))
  let run : SiteSchedule.EnrichedExecution F (fun i => (c i).val.pack) (routes deep ht c) :=
    ⟨flat,initial,originalPack,originalRoutes,originalPotential,motion,minimum,out⟩
  let nativeRows (q : F.Hist flat) := (Terminal.boundaryRows (dir (root q))).flatten
  let nativeDummy (q : F.Hist flat) := (dir (root q)).dummy
  refine ⟨⟨run,rfl,fun q => returnedRows hshape (nativeRows q),
    fun q => returnedDummy (p := flattenPack S.rounds (F.terminal flat q).pack) hshape (nativeDummy q),
    fun _ => rfl,fun _ => rfl,?_⟩,fun q => (returned q).1⟩
  intro q
  refine ⟨?_,?_⟩
  · have ready := returnedReady (factorEnum D) (levels S deep ht).2.1 hshape (returned q).2
    rw [terminalPost_eval]
    exact ready
  · obtain ⟨fields,within⟩ := inputFields deep ht c
    let data := run.recordFields fields save q
    refine ⟨data,?_⟩
    have hcap := run.recordCertificate fields save records true (budget t) within q
    let route := (run.output.out q).routes.flatten
    change ∀ tile, @localRecords D _ (portFintype (k := fan S) (P := P) (b := t+1)) _
      (flattenPack S.rounds (F.terminal run.flat q).pack).layout true data.prior data.payload
      (fun v => reduceMove (depth S start (t+1)) ((reindexRoutes (levels S deep ht).2.1 route).origin v) = tile) ≤ budget (t+1)
    rw [show portFintype (k := fan S) (P := P) (b := t+1) = instFintypeProd (Fin (fan S)) (Port (fan S) P t)
      from Subsingleton.elim _ _]
    apply RecordData.transfer_site_cap (levels S deep ht).2.1.symm rfl
      (reindexRoutes_heq (levels S deep ht).2.1 route) data true (budget (t+1))
    intro tile
    have h := (hcap tile).trans nextCap
    exact Nat.le_of_add_le_add_left h

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSeedBaseCaps

/-!
# Initial public and expanded site caps of the actual wired verifier

The original site has one public box name and a fixed number of grouped ties.
Its private descriptor, single stored factor sweep, replicated work slab and
replicated visits are all charged to the expanded account on the same tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover GridPlacement TeamScales Diagonal.ExternalSew

/-- Uniform bound on one plus the original public local record count. -/
def seedPublicBase (degree : ℕ) := 1036*(2*degree+2)+2*degree+4

/-- Uniform bound on one plus the original expanded local record count,
including the full private delivery charged once per repeated copy. -/
def baseMass (degree cap H copies dB : ℕ) :=
  seedPublicBase degree + 12 + 810487*cap + copies*(2*cap+dB+(2*degree+1)*H)

/-- The fixed geometric direction catalog determines one coefficient for both
initial caps, independently of the amount of private verifier data. -/
theorem baseMass_scale (n r q depth degree copies dB : ℕ) (hc : 0 < copies) :
    let A := seedPublicBase degree + 12 + 810489*(11+2*degree) + (2*degree+1) + 1
    let H := seedChannelWidth n r q depth
    seedPublicBase degree ≤ A*copies ∧
    baseMass degree (seedBoxCapacity n r q depth degree) H copies dB ≤ A*copies*(1+H+dB) := by
  intro A H
  have hk : seedBoxCapacity n r q depth degree ≤ (11+2*degree)*H := seedBoxCapacity_le ..
  let B := seedPublicBase degree+12
  have hB : B ≤ B*copies := Nat.le_mul_of_pos_right _ hc
  have hK : 810487*seedBoxCapacity n r q depth degree ≤ copies*(810487*((11+2*degree)*H)) :=
    (Nat.mul_le_mul_left 810487 hk).trans (Nat.le_mul_of_pos_left _ hc)
  have hw := Nat.mul_le_mul_left copies (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hk) dB) ((2*degree+1)*H))
  have hA : seedPublicBase degree ≤ A := by dsimp only [A]; omega
  refine ⟨hA.trans (Nat.le_mul_of_pos_right _ hc),?_⟩
  change B+810487*seedBoxCapacity n r q depth degree+copies*(2*seedBoxCapacity n r q depth degree+dB+(2*degree+1)*H) ≤ _
  apply (Nat.add_le_add (Nat.add_le_add hB hK) hw).trans
  let D := 810489*(11+2*degree)+(2*degree+1)
  have hBD : B ≤ A := by dsimp only [A,B]; omega
  have hDA : D ≤ A := by dsimp only [D,A]; omega
  have h1 : 1 ≤ A := by dsimp only [A]; omega
  calc
    _ = copies*(B+D*H+1*dB) := by dsimp only [D]; ring
    _ ≤ copies*(A+A*H+A*dB) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add hBD
      (Nat.mul_le_mul_right _ hDA)) (Nat.mul_le_mul_right _ h1))
    _ = A*copies*(1+H+dB) := by ring

end Packing.DeckGrid

namespace Packing.DeckGrid.WiredWitness

open Cover Crossing Diagonal.CellEntries TeamContraction GridPlacement Shortening Shortening.Adaptive
open Diagonal.ExternalSew GridBoxes BottomReports BottomGridBank Inherited Epoch Epoch.Round PhysicalEpochs
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0358 (seedDegree)

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Use the same decision for product-deck equality in the routed grid and its incidence tests. -/
noncomputable local instance seedBaseDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "V₀" => GridHosts.tileCount q depth
local notation "width₀" => fun _ : Fin V₀ => GridHosts.inputBlockWidth r n q depth
local notation "lane₀" => GridHosts.wiredLane G V₀ Fintype.card_pos
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "S₀" => seedSiteCapacity n r q depth
local notation "H₀" => seedChannelWidth n r q depth
local notation "deg" => Fintype.card (Direction q)
local notation "K₀" => seedBoxCapacity n r q depth deg

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {ns ne np qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa)

local notation "site" => W.seedBorn position code siteID edgeID portID channelID groupID

set_option maxHeartbeats 1800000 in
/-- The genuine private birth program pays the fixed public row count and
the complete one-copy static and repeated dynamic cost on its original tile. -/
theorem seedBirth_metrics (c : Fin q → Deck (depth+2)) (copies : ℕ) :
    (site c copies).publicNodes ≤ 1036*(2*deg+2) ∧
    (site c copies).staticNodes ≤ 1036*(2*deg+2)+12+810487*K₀ ∧
    (site c copies).expandedLoad ≤ copies*(2*K₀) := by
  let fine := W.routedFine position
  let b := W.seedStored position code siteID edgeID portID channelID groupID c
  let stride := bottomStride (3*S₀+incoming (W.seedGrouped position) c) S₀
  let N := W.seedGrouped position
  let factors := fun v : {v : fine.Site // cell position W.route v=c} => W.routedRules position (sidecarReport code) v.val
  have hroom := W.seedBorn_room position c
  have hcount : Fintype.card (BottomRepeat.Row N c) ≤ 2*deg+1 := by
    have hinc : Fintype.card (Incident N c) ≤ 2*deg := GridPadding.cayley_ends (step q (depth+2)) c
    let eqv : Attached N c ≃ Unit := Equiv.ofBijective (fun _ => ()) ⟨by
      intro x y _
      apply Subtype.ext
      exact order.injective (x.property.trans y.property.symm),fun _ => ⟨⟨order.symm c,order.apply_symm_apply _⟩,rfl⟩⟩
    have hport : Fintype.card (Attached N c) = 1 := (Fintype.card_congr eqv).trans Fintype.card_unique
    change Fintype.card (Incident N c ⊕ Attached N c) ≤ _
    rw [Fintype.card_sum,hport]
    exact Nat.add_le_add_right hinc 1
  have hlen : b.length ≤ K₀ := (stored_length_le fine (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c factors (3*S₀) S₀
    (W.seed_stride_le position c)).trans hroom
  have hh := born_charges fine (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c factors (3*S₀) S₀ copies
    (W.seed_stride_le position c) (seedDegree W position)
  have hm := hh.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hroom) 1)
  have hs := hh.2.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hroom) 5)
  have bound := BottomRepeat.bornWith_static_charge N channelID groupID c copies (3*S₀) stride b K₀ hm hs
  have pub := BottomRepeat.bornWith_publicNodes N channelID groupID c copies (3*S₀) stride b
  have row : 1+Fintype.card (BottomRepeat.Row N c) ≤ 2*deg+2 := by omega
  refine ⟨pub.trans (Nat.mul_le_mul_left _ row),bound.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ row) _) _),?_⟩
  exact BottomRepeat.bornWith_expandedLoad N channelID groupID c copies (3*S₀) stride b K₀
    ((Nat.le_add_left _ _).trans hroom) hlen

variable (copies dB : ℕ)
local notation "N₀" => seedBundle G q depth order position copies

/-- The two physical accounting modes share the true birth program. The
sparse account omits delivered private tables, while the expanded one
charges every factor, sweep, work lane, visit and padded private bit. -/
noncomputable def seedFields (expanded : Bool) : RecordData N₀ :=
  ⟨fun v => if expanded then (site v copies).staticNodes else (site v copies).publicNodes,
    fun v => (site v copies).expandedLoad + copies*dB⟩

local notation "fields" => W.seedFields position code siteID edgeID portID channelID groupID copies dB

/-- Both local bounds at the original physical tile of each verifier birth
program. All unused channel positions have their true declared widths. -/
theorem seedFields_cell (c : Fin q → Deck (depth+2)) :
    1+localRecords N₀ false (fields false).prior (fields false).payload (fun v => v=c) ≤ seedPublicBase deg ∧
    1+localRecords N₀ true (fields true).prior (fields true).payload (fun v => v=c) ≤ baseMass deg K₀ H₀ copies dB := by
  have hm := W.seedBirth_metrics position code siteID edgeID portID channelID groupID c copies
  rw [seed_localRecords G q depth order position copies false,seed_localRecords G q depth order position copies true]
  simp only [seedFields,boxCost,recordCost,Bool.false_eq_true,ite_false,ite_true,add_zero]
  refine ⟨?_,?_⟩
  · dsimp only [seedPublicBase]
    omega
  · have hg := Nat.mul_le_mul_left copies (seed_capacity_le n r q depth).1
    have bound := Nat.add_le_add hm.2.1 hm.2.2
    dsimp only [baseMass,seedPublicBase]
    nlinarith only [bound,hg]

/-- The original route bank, using any integral lifts of the same numbered
tiles, satisfies the exact sparse and expanded geometric input caps. -/
theorem seedFields_siteCap {K : Type*} (table : (N₀).Tables K) {I : Type} [Fintype I] {L : ℝ}
    (route : SiteRoutes (Pack.mk N₀ table) I (depth+1) L)
    (coord : (Fin q → Deck (depth+2)) ≃ (I → Deck (depth+2)))
    (origins : ∀ v, reduceMove (depth+1) (route.origin v) = coord v) :
    SiteCap route (fields false) false (seedPublicBase deg) ∧
      SiteCap route (fields true) true (baseMass deg K₀ H₀ copies dB) := by
  have test (c : I → Deck (depth+2)) : (fun v => reduceMove (depth+1) (route.origin v) = c) =
      (fun v => v=coord.symm c) := by
    funext v; rw [origins]; exact propext coord.eq_symm_apply.symm
  constructor
  · intro c; rw [test c]
    exact (W.seedFields_cell position code siteID edgeID portID channelID groupID copies dB _).1
  · intro c; rw [test c]
    exact (W.seedFields_cell position code siteID edgeID portID channelID groupID copies dB _).2

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalRowDenseEpoch

/-! # Physical sparse row arrays on the sorted site factory's exact histograms -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Cover Crossing Shortening Adaptive Packing Epoch Epoch.Round CellEntries PublicCapacity
open PackedHistoryCircuit
open scoped Classical BorderVNP.Epoch.Cube

variable {D m d : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {M : Normalized.SiteMachine S d P bits}
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
    (run : Normalized.SiteExecution S M input route)

omit [NeZero D] in
/-- The capacity of the site-only lookup is exactly the site component of
the public recurrence that also reserves the cable bands. -/
theorem capacities_eq (fan : ℕ) (seeds : ℕ → ℕ) (base : Shape) (n : ℕ) :
    capacities e fan base.sites seeds n = (combineRows e fan seeds base n).sites := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change StaticRows.siteCapacity e (fan*capacities e fan base.sites seeds n) (seeds n) =
      StaticRows.siteCapacity e (fan*(combineRows e fan seeds base n).sites) (seeds n)
    rw [ih]

variable {s : Shape}

/-- Actual rows of an installed leaf, including the equality sites inserted
by the dense site schedule's initial routes. -/
noncomputable def denseInstalledRows (i : Fin (S.fanIn^S.rounds)) (old : Rows s (input i).layout) :
    Rows (s.subdivide ⌈S.budget/S.radius⌉₊) (run.flat i).val.pack.layout := by
  let a := run.initialSites i
  let orig := sameRows (congrArg Pack.layout (run.originalPack i).symm) old
  exact sameRows (congrArg (fun p => p.pack.layout) a.realizes.symm) (orig.siteRoutes a.routes S.radius)

/-- Initial subdivision in the actual dense execution keeps an original
attachment's integer row. -/
theorem denseInstalledRows_attach (i : Fin (S.fanIn^S.rounds)) (old : Rows s (input i).layout) (p : P) :
    ((denseInstalledRows run i old).site ((run.flat i).val.pack.layout.attach p)).val =
      (old.site ((input i).layout.attach p)).val := by
  let a := run.initialSites i
  let orig := sameRows (congrArg Pack.layout (run.originalPack i).symm) old
  let sub := orig.siteRoutes a.routes S.radius
  refine (congrArg Fin.val (sameRows_attach (congrArg (fun p => p.pack.layout) a.realizes.symm) sub p)).trans ?_
  exact congrArg Fin.val (sameRows_attach (congrArg Pack.layout (run.originalPack i).symm) old p)

variable (base : Shape) (seeds : ℕ → ℕ)
    (seed : ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level d (i.val+1)+1)) × (S.source.asPath.pattern i).Bin) ↪ Fin (seeds i.val))

/-- The stable sparse edge IDs through both physical sorts of a normalized
stage. Old-band, hook and seed edges use the actual sorted allocator. -/
noncomputable def denseEdges :
    (n : ℕ) → (hn : n ≤ S.rounds) → (flat : Fin (S.fanIn^n) → S.State d P bits 0) →
    (∀ i, (flat i).val.pack.layout.Edge ↪ Fin base.edges) →
    (q : (M.F.system.histories n hn (leavesEquiv S.fanIn _ n flat)).Index) →
    (state M.F.system n hn (leavesEquiv S.fanIn _ n flat) q).val.pack.layout.Edge ↪
      Fin (combineRows e S.fanIn seeds base n).edges
  | 0, _, _, rows, _ => rows 0
  | n+1, hn, flat, rows, q => by
    let hl := Nat.lt_of_succ_le hn
    let i : Fin S.rounds := ⟨n,hl⟩
    let f := fun j : Fin S.fanIn => fun x => flat (copyIndex S.fanIn n (j,x))
    let c := fun j : Fin S.fanIn => state M.F.system n hl.le (leavesEquiv S.fanIn _ n (f j)) (q.1 j)
    let st := M.F.stage i c
    let old := PublicParallel.parallelName
      (fun j => denseEdges n hl.le (f j) (fun x => rows (copyIndex S.fanIn n (j,x))) (q.1 j))
    let actual := (Names.denseSlot (Normalized.raw fun j => (c j).val).layout st.slot).symm.toEmbedding.trans old
    let out := StaticRows.outputRows e st.input st.label st.perm st.orient (0,false) q.2 actual (seed i)
    let after := (M.after i c st q.2).number
    change (M.F.advance i c q.2).val.pack.layout.Edge ↪ _
    rw [M.stored i c q.2]
    exact (Names.denseSlot (st.result e q.2).pack.layout after).symm.toEmbedding.trans out

/-- The public site's exact row and the true cable's stable sparse ID at
every terminal histogram of the normalized site epoch. -/
noncomputable def denseEpochDirectory (rows : ∀ i, Rows base (input i).layout) (q : Fin run.expansion.terms) :
    Rows (combineRows e S.fanIn seeds (base.subdivide ⌈S.budget/S.radius⌉₊) S.rounds)
      (run.expansion.pack q).layout := by
  let sub := base.subdivide ⌈S.budget/S.radius⌉₊
  let initial := fun i => denseInstalledRows run i (rows i)
  let step := normalized e sub.sites seeds seed M.F (DenseSiteReplay.storage M)
  exact ⟨(historyRows step S.rounds le_rfl run.flat (fun i => (initial i).site) (run.enum q)).trans
    (finCongr (capacities_eq (e := e) S.fanIn seeds sub S.rounds)).toEmbedding,
    denseEdges (M := M) sub seeds seed S.rounds le_rfl run.flat (fun i => (initial i).edge) (run.enum q)⟩

/-- Every public port in the attained sorted epoch is at the original row
plus the predetermined offsets of its row-major leaf digits. -/
theorem denseEpochDirectory_attach (rows : ∀ i, Rows base (input i).layout) (q : Fin run.expansion.terms)
    (u : Fin (S.fanIn^S.rounds)) (p : P) :
    ((denseEpochDirectory run base seeds seed rows q).site ((run.expansion.pack q).layout.attach (u,p))).val =
      flatOffset (fun level j => j.val * capacities e S.fanIn
        (base.subdivide ⌈S.budget/S.radius⌉₊).sites seeds level) S.rounds u +
        ((rows u).site ((input u).layout.attach p)).val := by
  let sub := base.subdivide ⌈S.budget/S.radius⌉₊
  let initial := fun i => denseInstalledRows run i (rows i)
  let step := normalized e sub.sites seeds seed M.F (DenseSiteReplay.storage M)
  exact (flat_attach step S.rounds le_rfl run.flat (fun i => (initial i).site) (run.enum q) u p).trans
    (congrArg (_ + ·) (denseInstalledRows_attach run u (rows u) p))

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryNormalizedProfile

/-! # Native profile codes for the calibrated enriched pack-history machine

The actual machine already stores the admissibility proof in every boundary state. Its
concrete chronological choice codes give the native validator all original dependent
histories and all terminal words, including zero-width rows and integral route choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open VPVNP BurstRAM VerifierNetwork RoutingISA RoutingISA.Evaluator Crossing BorderVNP.Epoch BorderVNP.Epoch.Round
open Cover Shortening Packing Catalog Adaptive PublicCapacity DiagonalResidueRAM
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem transfer_correct {k t : ℕ} {A : ℕ → Type*} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
    {s p : System k t A} (h : s = p) (codec : Codec s G) (rep : Represents A W) (steps : Steps k t W G)
    (proof : LocalCorrect codec rep steps) : LocalCorrect (h ▸ codec) rep steps := by cases h; exact proof

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
    [∀ t, Fintype (W t)] {deep : S.floor+1+S.drop*T ≤ start}
    {good : ∀ t, State S start P bits shape W t → Prop}
    {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ} (M : Machine deep good V w)

/-- Every state of the calibrated machine already carries its boundary certificate. -/
theorem closed : Capacity.Closed (outerSystem T M.epoch) (fun _ _ => True) := fun _ _ _ _ _ => trivial

/-- The machine's local count-word table in the repeated-pack presentation. -/
noncomputable def outerCodec : Codec (outerSystem T M.epoch) (Guess S start w) := M.system_eq ▸ M.codec

/-- Restriction to the certified native states keeps the original histogram index and its word. -/
noncomputable def profileCodec : Codec (Capacity.restrict (outerSystem T M.epoch) (fun _ _ => True) M.closed)
    (Guess S start w) where
  word j hj c := M.outerCodec.word j hj (fun i => (c i).val)
  injective j hj c := M.outerCodec.injective j hj (fun i => (c i).val)

/-- Each compiled local guard and all output bits have their actual machine semantics.
This discharges the verifier premise of the signed and finite physical profile entry points. -/
theorem profileCorrect : LocalCorrect M.profileCodec (fun j z a => represents (good := good) j z a.val) M.steps := by
  have h := transfer_correct M.system_eq M.codec (represents (good := good)) M.steps M.correct
  constructor
  · exact fun j hj c y g hy => h.valid j hj (fun i => (c i).val) y g hy
  · exact fun j hj c y g q hy eq => h.next j hj (fun i => (c i).val) y g q hy eq

variable {X : Type*} [Fintype X] {reserve o b rw : ℕ}
variable (leaf : Admissible good 0) (bottom : VerifierNetwork.Frame X (W 0)) (x : X → Bool)
variable (initial : bottom.eval x = leaf.val.words)
variable (widths : ℕ → ℕ) (order : ∀ j, Guess S start w j ≃ Fin (widths j))
variable (fits : broadcastWidth (fan S) widths T ≤ reserve)

/-- The forward map writes the actual chronological bits. The bounded verifier
gives the cardinality of its accepted bank, so injectivity of those concrete
words makes the encoding onto as well. -/
private noncomputable def checkedBits : (packHistory leaf M.epoch T).Index ≃
    {g : Slot (fan S) (Guess S start w) T → Bool //
      flag M.steps T le_rfl (repeatLeaf (fan S) bottom T) x g = true} := by
  let write := fun q : (packHistory leaf M.epoch T).Index =>
    (⟨M.packBits leaf T le_rfl q, (M.packBits_correct leaf bottom x initial T le_rfl q).1⟩ :
      {g // flag M.steps T le_rfl (repeatLeaf (fan S) bottom T) x g = true})
  apply Equiv.ofBijective write
  exact (Fintype.bijective_iff_injective_and_card write).mpr
    ⟨fun _ _ eq => M.packBits_injective leaf T le_rfl (congrArg Subtype.val eq),
      Fintype.card_congr (acceptedOuterBounded M.epoch (fun _ _ => True) M.closed ⟨leaf,trivial⟩
        M.profileCodec (represents (good := good)) M.steps M.profileCorrect bottom x initial)⟩

/-- The finite reserved profile word of each original history of the actual calibrated epochs. -/
noncomputable def nativeCode : (packHistory leaf M.epoch T).Index ≃
    {profile : Fin reserve → Bool // validProfile (broadcastOrder (fan S) widths order T) fits
      (fun q => (compile M.steps T le_rfl (repeatLeaf (fan S) bottom T)).eval (Sum.elim x q) (.inr ()) = true) profile} :=
  acceptedBroadcastOfEquiv _ fits _ (M.checkedBits leaf bottom x initial)

/-- Reading the active positions restores every child transcript and local
histogram of the original history, in their circuit slot order. -/
theorem nativeCode_readProfile (q : (packHistory leaf M.epoch T).Index) :
    readProfile (broadcastOrder (fan S) widths order T) fits
      (M.nativeCode leaf bottom x initial widths order fits q).val = M.packBits leaf T le_rfl q :=
  readProfile_of_broadcast _ fits _ (M.checkedBits leaf bottom x initial) q

/-- Decoding the broadcast for this actual pack history yields all of its
stored terminal words, including the physical row and route arrays. -/
theorem nativeCode_state (q : (packHistory leaf M.epoch T).Index) :
    output M.steps T le_rfl (repeatLeaf (fan S) bottom T) x
      (readProfile (broadcastOrder (fan S) widths order T) fits
        (M.nativeCode leaf bottom x initial widths order fits q).val) =
      ((packHistory leaf M.epoch T).term q).val.words := by
  rw [M.nativeCode_readProfile]
  exact (M.packBits_correct leaf bottom x initial T le_rfl q).2

/-- A word is valid precisely when one native history writes it. -/
theorem nativeCode_valid (profile : Fin reserve → Bool) :
    validProfile (broadcastOrder (fan S) widths order T) fits
      (fun g => flag M.steps T le_rfl (repeatLeaf (fan S) bottom T) x g = true) profile ↔
      ∃! q, (M.nativeCode leaf bottom x initial widths order fits q).val = profile := by
  let code := M.nativeCode leaf bottom x initial widths order fits
  constructor
  · intro h
    have eq := congrArg Subtype.val (code.apply_symm_apply ⟨profile,h⟩)
    exact ⟨code.symm ⟨profile,h⟩,eq,fun p hp => code.injective (Subtype.ext (hp.trans eq.symm))⟩
  · rintro ⟨q,h,_⟩
    exact h ▸ (code q).property

/-- The physical geometry frame on a history's word reads its exact terminal
state, with the full reserved word retained on the public pins. -/
theorem nativeCode_emittedWords (emit : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ W T) (Fin o × Fin b))
    {q : (packHistory leaf M.epoch T).Index} {profile : Fin reserve → Bool}
    (eq : (M.nativeCode leaf bottom x initial widths order fits q).val = profile) (i : Fin o) :
    emittedWords (compile M.steps T le_rfl (repeatLeaf (fan S) bottom T))
      (broadcastOrder (fan S) widths order T) fits emit x profile i =
    ParseBatchSort.value (fun j => emit.eval
      (Sum.elim (Sum.elim x profile) ((packHistory leaf M.epoch T).term q).val.words) (i,j)) := by
  subst profile
  change ParseBatchSort.value (fun j => emit.eval (Sum.elim (Sum.elim x _)
    (output M.steps T le_rfl (repeatLeaf (fan S) bottom T) x (readProfile _ fits _))) (i,j)) = _
  rw [M.nativeCode_state]

/-- The true calibrated machine, as seen by the returning signed or field profile prefix.
All row words are computed on the original history's exact terminal assignment. -/
theorem native_profile_outputs (emit : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ W T) (Fin o × Fin b))
    (profile : Fin reserve → Bool) (body : Code) (guesses : ℕ) (pub : Arg → Word rw) (mac : TeamOpcode.Macros rw 8)
    (bank : Bank rw) (mem : Memory rw) (time dest : ℕ) {resident : (Fin guesses → Bool) → Memory rw → Prop} :
    let history := compile M.steps T le_rfl (repeatLeaf (fan S) bottom T)
    let ord := broadcastOrder (fan S) widths order T
    let ok := validProfile ord fits (fun g => history.eval (Sum.elim x g) (.inr ()) = true) profile
    let code := M.nativeCode leaf bottom x initial widths order fits
    ProfilePaths body guesses pub mac bank mem ok time dest (emittedWords history ord fits emit x profile) resident →
    (Nonempty (Returns body pub mac bank mem) ↔ ∃! q, (code q).val = profile) ∧
    ∀ q, (code q).val = profile → ∃ E : (Fin guesses → Bool) ≃ Returns body pub mac bank mem, ∀ g,
      (E g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost (E g).val.1 ≤ time ∧
      signedWeight (E g).val.1 = 1 ∧ resident g (E g).val.2.2 ∧ ∀ i,
      readings (E g).val.2.2 (dest+i.val) = ParseBatchSort.value (fun j => emit.eval
        (Sum.elim (Sum.elim x profile) ((packHistory leaf M.epoch T).term q).val.words) (i,j)) := by
  intro history ord ok code paths
  refine ⟨paths.passes.trans (M.nativeCode_valid leaf bottom x initial widths order fits profile),fun q eq => ?_⟩
  have passed : ok := by dsimp only [ok]; rw [← eq]; exact (code q).property
  obtain ⟨E,eff⟩ := paths.outputs passed
  exact ⟨E,fun g => ⟨(eff g).1,(eff g).2.1,(eff g).2.2.1,paths.memory (E g) g (eff g).1,fun i =>
    ((eff g).2.2.2 i).trans (M.nativeCode_emittedWords leaf bottom x initial widths order fits emit eq i)⟩⟩

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkStep

/-! # Permanent work/extent output of the actual named crossing node

The circuit reads the extents in the child rectangles, the physical guess
bits, and the stored cable rows. Its choice depends only on the static row
shapes and the port naming. Every attained dense output then has both
arithmetic words at its genuine site number.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicEndpoints
open Epoch Cover PackedHistoryCircuit PackedHistoryCircuit.Normalized
open Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m k V E n np w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A B σ : Type} [Fintype A] [Fintype σ] (seed : A ↪ Fin n)
local notation3 "sites" => siteCapacity e (k*V) n

/-- Pin aliases and static port attachment fields of the common gate input.
The geometry front-end and its validity bit may have been produced jointly
with other retained block operands. -/
structure NodeFields (B σ : Type) where
  /-- Input pin for one bit of the program extent at a given child site row. -/
  child : Fin k × Fin V × Fin w → σ
  /-- Input pin for a bit of the guessed multiplicity of a summand at a given seed. -/
  guess : A × Fin e.count × Fin w → σ
  /-- Input pins carrying the saved directory, including cable endpoints and widths. -/
  saved : Inputs B (siteCapacity e (k*V) n) E w w → σ
  /-- Site row to which each occupied external port slot is attached. -/
  host : Fin np → ℕ
  /-- Bit width of each external port slot, with zero width for unused slots on a valid input. -/
  width : Fin np → ℕ
  siteFit : siteCapacity e (k*V) n ≤ 2^w

variable (a : NodeFields (A := A) (k := k) (V := V) (E := E) (n := n) (np := np) (w := w) e B σ)

private noncomputable abbrev childRows := Frame.initial (Sum.inl ∘ a.child : Fin k × Fin V × Fin w → σ ⊕ Bool)
private noncomputable abbrev guesses := Frame.initial (Sum.inl ∘ a.guess : A × Fin e.count × Fin w → σ ⊕ Bool)
private noncomputable abbrev counts := (exists_counts (guesses e a)).choose
private noncomputable abbrev work := (exists_round e seed (parallelRows (childRows e a)) (counts e a)).choose
private abbrev physical := TerminalCells.endpointFields a.siteFit a.saved a.host a.width
private noncomputable abbrev words := (exists_directory (physical e a) (work e seed a)).choose

/-- Literal arithmetic side output for the common selected history node. -/
noncomputable def node : Frame σ (Fin (siteCapacity e (k*V) n) × Bool × Fin w) :=
  (words e seed a).subst (constants σ)

/-- Only one copy of the work circuit and the virtual incidence scan is charged. -/
theorem node_size : (node e seed a).size ≤ 7 +
    Fintype.card A*((2*e.count+1) + birthNodes e)*(100*(w+1)^2) +
    (Views.frame (physical e a)).size + sites*3*(100*(w+1)^2) := by
  have hc := (exists_counts (guesses e a)).choose_spec.1
  have hw := (exists_round e seed (parallelRows (childRows e a)) (counts e a)).choose_spec.1
  have he := (exists_directory (physical e a) (work e seed a)).choose_spec.1
  have hz := constants_size σ
  change (counts e a).size ≤ _ at hc
  change (work e seed a).size ≤ _ at hw
  change (words e seed a).size ≤ _ at he
  simp only [guesses,childRows,parallelRows,Frame.initial_size,Frame.select_size,zero_add] at hc hw
  rw [Nat.mul_add (Fintype.card A) (2*e.count+1) (birthNodes e),Nat.add_mul]
  simp only [node,Frame.subst_size]
  omega

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {lev d : ℕ} {Bin P : Type} [Fintype Bin] [Fintype P] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K (Cube D) d}
local notation3 "seeds" => ((Cube D → Deck (lev+1)) × Bin)
variable (s : Stage m Bin lev child) (names : ∀ i, (child i).pack.layout.Site ↪ Fin V)
variable (q : s.Index e) (pdir : Directory (s.result e q) (siteCapacity e (k*V) n) E)
variable (seedID : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n)
variable (src : NodeFields (A := ((Cube D → Deck (lev+1)) × Bin)) (k := k) (V := V) (E := E)
    (n := n) (np := np) (w := w) e B σ)
variable (port : (Fin k × P) ↪ Fin np) (position : e.Entry → ℕ) (binName : ((Cube D → Deck (lev+1)) × Bin) → ℕ)
variable (old : ∀ i, (child i).pack.layout.Site → Site) (cuts : s.input.layout.Site → List Slice)
local notation3 "site" => siteRows e s.input (parallelName names) seedID
local notation3 "program" => roundSites e s.input s.label s.perm s.orient (0,false) q binName position
  pdir.sites pdir.cables port (fun z => old z.1 z.2) cuts
local notation3 "savedN" => ((s.result e q).dense pdir.cables).pack.layout

/-- Specialization to the actual named branch, including its dense cable save.
The external site pointers, widths and holes come from the static public
port rectangle. No private work word is supplied for the successor. -/
theorem node_covers (room : ∀ t, s.matched t < 2^w) (x : σ → Bool)
    (hsite : pdir.sites = site)
    (childOK : ∀ i, Covers (names i) (fun v => (old i v).size)
      (Frame.initial fun z => src.child (i,z)) x)
    (hist : x ∘ src.guess = NamedReceipt.word s room q)
    (ready : PublicEndpoints.Represents savedN pdir.dense.sites pdir.dense.cables pdir.dummy (x ∘ src.saved))
    (addr : ∀ p, src.host (port p) = (pdir.dense.sites ((savedN).attach p)).val)
    (sizes : ∀ p, src.width (port p) = bits p.2) (fits : ∀ i, src.width i < 2^w)
    (holes : ∀ i ∉ Set.range port, src.width i = 0) (space : ∀ v, (program v).size < 2^w) :
    Covers pdir.dense.sites (fun v => (program v).work) (column (node e seedID src) false) x ∧
      Covers pdir.dense.sites (fun v => (program v).size) (column (node e seedID src) true) x := by
  let y := (constants σ).eval x
  have prev := parallel_covers names (fun i v => (old i v).size) (childRows e src) y
    (fun i => by
      obtain ⟨hl,hh⟩ := childOK i
      constructor
      · simpa only [childRows,Frame.select_eval,Frame.initial_eval,Function.comp_apply,y,constants_eval,
          Sum.elim_inl] using hl
      · simpa only [childRows,Frame.select_eval,Frame.initial_eval,Function.comp_apply,y,constants_eval,
          Sum.elim_inl] using hh)
  have gg : (guesses e src).eval y = NamedReceipt.word s room q := by
    funext i
    simpa only [guesses,Frame.initial_eval,Function.comp_apply,y,constants_eval,Sum.elim_inl] using congrFun hist i
  have hh := named_counts e s room q gg (counts e src) ((exists_counts (guesses e src)).choose_spec.2 y)
  have cw := (exists_round e seedID (parallelRows (childRows e src)) (counts e src)).choose_spec.2 s.input s.label
    s.perm s.orient (0,false) q binName position (parallelName names) pdir.cables port _ cuts y prev hh (hsite ▸ space)
  have cp := TerminalCells.named_endpoints src.siteFit src.saved src.host src.width savedN pdir.dense.sites
    pdir.dense.cables pdir.dummy port x ready addr sizes fits holes
  simp only [Directory.dense_sites] at cp ⊢
  have hin (v) : (program v).incoming = incoming savedN v :=
    (roundSites_incoming e s.input s.label s.perm s.orient (0,false) q binName position pdir.sites pdir.cables port
      (fun z => old z.1 z.2) cuts v).trans (dense_incoming (s.result e q).pack.layout pdir.cables v).symm
  rw [← hsite] at cw
  have ⟨_,hw,he⟩ := (exists_directory (physical e src) (work e seedID src)).choose_spec
  have ok := directory_covers (physical e src) (work e seedID src) savedN pdir.sites pdir.dense.cables port cp
    program hin cw space (words e seedID src) (hw y) (he y)
  have transfer (b : Bool) (length : (savedN).Site → ℕ)
      (h : Covers pdir.sites length (column (words e seedID src) b) y) :
      Covers pdir.sites length (column (node e seedID src) b) x := by
    obtain ⟨live,unused⟩ := h
    constructor
    · simpa only [column,node,Frame.select_eval,Frame.subst_eval,y] using live
    · simpa only [column,node,Frame.select_eval,Frame.subst_eval,y] using unused
  exact ⟨transfer false _ ok.1,transfer true _ ok.2⟩

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryPrivateSave

/-! # Exact fields on the public saved lineage arrays

Each site's old guesses and signed observations persist in the actual saved
program. The local field model follows the very same row and port injections
as the normalized epoch, including the equality transport at its stored state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Programs

open Crossing Shortening Packing Inherited

variable {D ne nf np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {K : Type*} [Field K]
    (p : Pack D P bits K) (edge : p.layout.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (s : Site.Programs p.layout) (values : ℕ → K)

/-- The lineage program and field model survive stable saving of the actual occupied rows. -/
theorem FieldModels.densePack (model : FieldModels p edge port s values) :
    let saved := DirectoryCircuit.densePack p edge
    FieldModels saved (CutCircuit.denseRows p.layout edge) port
      (fun v => (s v).castWidth (dense_incoming p.layout edge v).symm) values := by
  intro saved v
  exact ⟨(model v).1,Site.Models.densePack p edge port v (s v).program (s v).size _ (model v).2⟩

end Packing.Inherited.Site.Programs

namespace PackedHistoryCircuit.Normalized

open Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Cover Epoch Epoch.Round Packing Packing.Inherited
open scoped Classical
attribute [local instance] portFintype

section CurrentStage

variable {D m k d d' E np ns ne nf : ℕ} [NeZero D] {K P I B : Type} [Field K]
    [Fintype P] [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (e : PaidIdentity K D m) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    (rows : ∀ j, (child j).pack.layout.Edge ↪ Fin E) (port : P ↪ Fin np)
    (hcap : s.rowCount = k*E) (hslot : ∀ z, (s.slot z).val = (parallelName rows z).val)
    (site : (s.result e q).pack.layout.Site ↪ Fin ns) (edge : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (seed : ((I → Deck (d'+1)) × B) → ℕ) (number : e.Entry → ℕ)
    (values : ℕ → K) (paid : ∀ i, values (number i) = e.entry i)
    (models : ∀ i, Site.Programs.FieldModels (child i).pack (rows i) port (old i) values)

include hcap hslot paid models in
/-- The stage field model is valid for any exterior rectangle having exactly
the row ordinals assigned by parallel copy-and-port embedding. -/
theorem Stage.privatePrograms_ports (dest : Fin k × P ↪ Fin nf)
    (hc : nf = k*np) (hd : ∀ u, (dest u).val = (Parallel.portRows k port u).val) :
    Site.Programs.FieldModels (s.result e q).pack edge dest (s.privatePrograms e q old site edge dest seed number) values := by
  subst nf
  obtain rfl : dest = Parallel.portRows k port := DFunLike.ext _ _ fun u => Fin.ext (hd u)
  exact s.privatePrograms_models e q old rows port hcap hslot site edge seed number values paid models

end CurrentStage

/-- Stable saving carries every local model through the exact physical pack
equality, including a change of finite enumeration at the nested port level. -/
theorem carryPrivatePrograms_models {D d ne nf np : ℕ} {K Q I : Type} [Field K] [Fintype I]
    {fin fin' : Fintype Q} {bits : Q → ℕ} (p saved : PlacedPack D Q bits K I d)
    (edge : p.pack.layout.Edge ↪ Fin ne) (port : Q ↪ Fin np) (stored : saved = p.dense edge)
    (old : @Site.Programs D Q fin bits p.pack.layout) (values : ℕ → K)
    (model : @Site.Programs.FieldModels D ne np K _ Q fin bits p.pack edge port old values)
    (dest : saved.pack.layout.Edge ↪ Fin nf) (cap : nf = ne) (names : HEq dest (CutCircuit.denseRows p.pack.layout edge)) :
    @Site.Programs.FieldModels D nf np K _ Q fin' bits saved.pack dest port
      (carryPrivatePrograms p saved edge stored (fin' := fin') old) values := by
  subst saved
  subst nf
  obtain rfl : fin' = fin := Subsingleton.elim _ _
  obtain rfl := eq_of_heq names
  exact Site.Programs.FieldModels.densePack p.pack edge port old values model

namespace Program

variable {D m k E nf : ℕ} [NeZero D] {K I P : Type} [Field K] [Fintype I] [Fintype P] {bits : P → ℕ}
    {rounds : ℕ} {A : ℕ → Type*} {Bin : Fin rounds → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e : PaidIdentity K D m} (F : Program (B := Bin) e view) (store : F.SaveNames) (directory : F.SiteRows)
    (number : e.Entry → ℕ) (i : Fin rounds) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
    (rows : ∀ j, (view i.val (c j)).pack.layout.Edge ↪ Fin E)
    (hcap : (F.stage i c).rowCount = k*E) (hslot : ∀ z, ((F.stage i c).slot z).val = (parallelName rows z).val)
    (dest : (view (i.val+1) (F.advance i c q)).pack.layout.Edge ↪ Fin nf)
    (savedCap : nf = store.capacity i c q)
    (savedRows : HEq dest (CutCircuit.denseRows ((F.stage i c).result e q).pack.layout (store.number i c q)))
    (portCap : directory.nPort (i.val+1) = k*directory.nPort i.val)
    (portRows : ∀ u, (directory.ports (i.val+1) u).val = (Parallel.portRows k (directory.ports i.val) u).val)
    (values : ℕ → K) (paid : ∀ a, values (number a) = e.entry a)
    (models : ∀ j, Site.Programs.FieldModels (view i.val (c j)).pack (rows j) (directory.ports i.val) (old j) values)

include hcap hslot savedCap savedRows portCap portRows paid models in
/-- Exact local models for the very programs returned by the actual receipt's dense
save, at the public row names consumed by the next stage. -/
theorem savePrivatePrograms_models :
    Site.Programs.FieldModels (view (i.val+1) (F.advance i c q)).pack dest (directory.ports (i.val+1))
      (F.savePrivatePrograms store directory number i c q old) values := by
  let st := F.stage i c
  let edge := store.number i c q
  let newPort := directory.ports (i.val+1)
  let fresh := st.privatePrograms e q old (directory.sites i c q) edge newPort (directory.seeds i) number
  have hm := st.privatePrograms_ports e q old rows (directory.ports i.val) hcap hslot (directory.sites i c q)
    edge (directory.seeds i) number values paid models newPort portCap portRows
  exact carryPrivatePrograms_models (st.result e q) (view (i.val+1) (F.advance i c q)) edge newPort
    (store.stored i c q) fresh values hm dest savedCap savedRows

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end
