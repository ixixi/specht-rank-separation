module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0311
public import OAI.Computability.BorderVNP.PlaneProof.S0358
public import OAI.Computability.BorderVNP.PlaneProof.S0266
public import OAI.Computability.BorderVNP.PlaneProof.S0350
public import OAI.Computability.BorderVNP.PlaneProof.S0357
public import OAI.Computability.BorderVNP.PlaneProof.S0302
public import OAI.Computability.BorderVNP.PlaneProof.S0323
public import OAI.Computability.BorderVNP.PlaneProof.S0359

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedBankPublicSubdivision

/-! # Public records on a realized wire subdivision

Each retained program appends the equalities for its nonempty input words.
Each inserted relay contributes its own equality packet. The public tile
estimate counts these records through the placement of the physical leaf.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Cover Crossing Shortening Epoch.Round InheritedBank
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0358 (input_rows)

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m)
    (newID : (N.subdivide routes).Edge ↪ Fin n) (portID : P ↪ Fin np)
local notation "G" => N.subdivide routes

/-- Charge the serialized public part of each installed lineage to its own site. -/
def publicProgramData {Q : Type} [Fintype Q] {widths : Q → ℕ} {layout : Network D Q widths}
    (programs : Site.Programs layout) : RecordData layout :=
  ⟨fun v => (programs v).program.publicNodes,fun v => (programs v).program.expandedLoad⟩

/-- Public charge of the new whole-word endpoint rows, in the order used by the installed program. -/
theorem original_publicNodes (v : N.Site) (s : Site) :
    (originalProgram N routes v oldID newID portID s).publicNodes =
      s.publicNodes + 1034 * (cuts N routes v oldID newID portID).length :=
  s.publicNodes_retain ..

/-- Public word fields and guard nodes of the relay's single compressed equality. -/
theorem relay_publicNodes (j : (e : N.Edge) × Fin (routes.interior e)) :
    (relaySite N routes newID portID j).publicNodes = 1035 := by
  simp [Site.publicNodes, relaySite, Site.rows, relayRecord, CellSparse.Packet.fieldList,
    CellSparse.Packet.record, CellSparse.Packet.port, CellSparse.Directory.recordNodes, CellSparse.Record.guardMassBound]

private theorem programs_load_le (old : Site.Programs N) (prior payload : N.Site → ℕ)
    (cap : ∀ v, (old v).program.publicNodes ≤ prior v) (ex : Bool)
    (work : ex = true → ∀ v, (old v).program.expandedLoad ≤ payload v) (nextPayload : (G).Site → ℕ)
    (used : ex = true → ∀ v, nextPayload v ≤
      (subdividePrivatePrograms N routes oldID newID portID old v).program.expandedLoad) (test : (G).Site → Prop) :
    let next := subdividePrivatePrograms N routes oldID newID portID old
    localRecords G ex (fun v => (next v).program.publicNodes) nextPayload test ≤
      1040 * localRecords G ex (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) test := by
  intro next
  let hist : (G).Site → ℕ := Sum.elim prior (fun _ => 0)
  let data : (G).Site → ℕ := Sum.elim payload (fun _ => 0)
  let pub := fun v => (next v).program.publicNodes
  apply localRecords_of_singletons G ex hist data pub nextPayload
  intro z
  let M := localRecords G ex hist data (fun u => u = z)
  have exchange := exchange_site_records G ex hist data pub nextPayload z
  change _ + boxCost ex (hist z) (data z) = M + boxCost ex (pub z) (nextPayload z) at exchange
  change _ ≤ 1040 * M
  cases z with
  | inl v =>
    have raw := raw_records_original N routes ex prior payload v
    change M = _ at raw
    have rows := (cuts_count N routes v oldID newID portID).trans
      ((input_rows N ex prior payload v).trans raw.symm.le)
    have cost : pub (.inl v) ≤ prior v + 1034*M :=
      (original_publicNodes N routes oldID newID portID v (old v).program).le.trans
        (Nat.add_le_add (cap v) (Nat.mul_le_mul_left _ rows))
    cases ex with
    | false =>
      change _ + (prior v + 1) = M + (pub (.inl v) + 1) at exchange
      omega
    | true =>
      have size := (original_program_charges N routes v oldID newID portID (old v).program).2
      rw [(old v).size] at size
      have extra : nextPayload (.inl v) ≤ (old v).program.expandedLoad + incoming N v :=
        (used rfl (.inl v)).trans size.le
      have inc : incoming N v ≤ M := (CellAddresses.wireCapacity_le N id v prior payload).trans raw.symm.le
      have paid := work rfl v
      change _ + (prior v + (1 + payload v)) = M + (pub (.inl v) + (1 + nextPayload (.inl v))) at exchange
      omega
  | inr j =>
    have unit : 1 ≤ M := one_le_siteRecords G ex hist data (.inr j)
    have cost : pub (.inr j) = 1035 := relay_publicNodes N routes newID portID j
    cases ex with
    | false =>
      change _ + 1 = M + (pub (.inr j) + 1) at exchange
      omega
    | true =>
      have extra : nextPayload (.inr j) ≤ 0 := (used rfl (.inr j)).trans (relay_charges N routes newID portID j).2.le
      change _ + 1 = M + (pub (.inr j) + (1 + nextPayload (.inr j))) at exchange
      omega

/-- A regional public bound on the actual installed programs, assuming a public bound
on the earlier programs. The same estimate applies for every choice of private tables. -/
theorem publicPrograms_load_le (old : Site.Programs N) (prior payload : N.Site → ℕ)
    (cap : ∀ v, (old v).program.publicNodes ≤ prior v) (nextPayload : (G).Site → ℕ) (test : (G).Site → Prop) :
    let next := subdividePrivatePrograms N routes oldID newID portID old
    localRecords G false (fun v => (next v).program.publicNodes) nextPayload test ≤
      1040 * localRecords G false (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) test :=
  programs_load_le N routes oldID newID portID old prior payload cap false (by simp) nextPayload (by simp) test

/-- Both record modes on the actual subdivision charge the old descriptors. Expanded
records additionally charge the staged incidence suffix and the old private visits. -/
theorem bankPrograms_load_le (old : Site.Programs N) (prior payload : N.Site → ℕ)
    (cap : ∀ v, (old v).program.publicNodes ≤ prior v) (ex : Bool)
    (work : ex = true → ∀ v, (old v).program.expandedLoad ≤ payload v) (test : (G).Site → Prop) :
    let next := subdividePrivatePrograms N routes oldID newID portID old
    localRecords G ex (fun v => (next v).program.publicNodes) (fun v => (next v).program.expandedLoad) test ≤
      1040 * localRecords G ex (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) test :=
  programs_load_le N routes oldID newID portID old prior payload cap ex work _ (fun _ _ => le_rfl) test

end Packing.Inherited.Subdivision

namespace Epoch.Round.InitialSites

open Cover Crossing Shortening Packing.Inherited Packing.Inherited.Subdivision
open scoped Classical

variable {D d m n np : ℕ} {P I : Type} [Fintype P] [Fintype I] {R : Type*} [CommSemiring R]
    {bits : P → ℕ} {L δ : ℝ} {hδ : 0 < δ} {p : PlacedPack D P bits R I d} (s : InitialSites p L hδ)
    (oldID : s.pack.layout.Edge ↪ Fin m)
    (newID : (s.pack.layout.subdivide (s.routes.routes δ)).Edge ↪ Fin n) (portID : P ↪ Fin np)

/-- Install the actual old and relay programs at the sites of the realized physical leaf. -/
noncomputable def installedPublicPrograms (old : Site.Programs s.pack.layout) : Site.Programs p.pack.layout :=
  cast (congrArg (fun q : PlacedPack D P bits R I d => Site.Programs q.pack.layout) s.realizes.symm)
    (subdividePrivatePrograms s.pack.layout (s.routes.routes δ) oldID newID portID old)

/-- Both local record modes count the actual installed public words. Expanded mode also
accounts for the forced old incidence suffix at each retained site. -/
theorem installedBankPrograms_within (old : Site.Programs s.pack.layout) (data : RecordData s.pack.layout)
    (cap : ∀ v, (old v).program.publicNodes ≤ data.prior v) (ex : Bool)
    (work : ex = true → ∀ v, (old v).program.expandedLoad ≤ data.payload v) (M : ℕ)
    (hm : ∀ t, localRecords s.pack.layout ex data.prior data.payload
      (fun v => reduceMove d (s.routes.origin v) = t) ≤ M) :
    RecordsWithin p (publicProgramData (s.installedPublicPrograms oldID newID portID old)) ex
      (1040*((1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M))) := by
  rcases s with ⟨input,r,rfl⟩
  intro tile
  have region := bankPrograms_load_le input.layout (r.routes δ) oldID newID portID old data.prior data.payload cap ex work
    (fun v => productAddress d (r.physical δ v) = tile)
  have raw := (r.initial_tensor_records (h := δ) data.prior data.payload).2 ex M hm tile
  change 1 + localRecords (input.layout.subdivide (r.routes δ)) ex _ _ _ ≤ _ at raw ⊢
  have scale (k : ℕ) : 1040 + 1040*k = 1040*(1+k) := by omega
  exact (Nat.add_le_add (by decide : 1 ≤ 1040) region).trans
    ((scale _).le.trans (Nat.mul_le_mul_left 1040 raw))

/-- Each tile of the realized leaf satisfies the subdivision multiplier for its installed
public words, including every new endpoint tie and every relay equality. -/
theorem installedPublicPrograms_within (old : Site.Programs s.pack.layout) (data : RecordData s.pack.layout)
    (cap : ∀ v, (old v).program.publicNodes ≤ data.prior v) (M : ℕ)
    (hm : ∀ t, localRecords s.pack.layout false data.prior data.payload
      (fun v => reduceMove d (s.routes.origin v) = t) ≤ M) :
    RecordsWithin p (publicProgramData (s.installedPublicPrograms oldID newID portID old)) false
      (1040*((1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M))) :=
  s.installedBankPrograms_within oldID newID portID old data cap false (by simp) M hm

/-- A cap at the input's certified route depth transfers across the exact pack and route
identifications and bounds the programs installed on the realized leaf. -/
theorem installedPublicPrograms_reindex_within {a : ℕ} {input : Pack D P bits R} (route : SiteRoutes input I a L)
    (hd : d = a) (hp : s.pack = input) (hr : HEq s.routes route)
    (old : Site.Programs input.layout) (data : RecordData input.layout)
    (cap : ∀ v, (old v).program.publicNodes ≤ data.prior v) (M : ℕ)
    (hm : ∀ t, localRecords input.layout false data.prior data.payload
      (fun v => reduceMove a (route.origin v) = t) ≤ M) :
    let source := cast (congrArg (fun q : Pack D P bits R => Site.Programs q.layout) hp.symm) old
    RecordsWithin p (publicProgramData (s.installedPublicPrograms oldID newID portID source)) false
      (1040*((1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M))) := by
  subst a
  subst input
  obtain rfl := eq_of_heq hr
  exact s.installedPublicPrograms_within oldID newID portID old data cap M hm

end Epoch.Round.InitialSites

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryOuterPrivateSites

/-! # Retained private work on every attained enriched outer history

A full epoch starts from the actual child edge directories, installs its
routed subdivisions, executes the chosen normalized histogram, and flattens
its returned ports. The outer recursion follows the machine's own branch
indices and provides the private site tapes on exactly its terminal state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 2500

universe u

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

/-- Present the same stored site programs using another enumeration of the same finite ports. -/
noncomputable def changePrivateInstance {D : ℕ} {Q : Type} {widths : Q → ℕ} (N : Network D Q widths)
    {fin fin' : Fintype Q} (old : @Site.Programs D Q fin widths N) : @Site.Programs D Q fin' widths N :=
  fun v => (old v).castWidth (incoming_instances N v)

/-- Transport the entire program family along the stored equality of its layout. -/
def samePrivatePrograms {N M : Network D P bits} (h : N = M) (old : Site.Programs N) : Site.Programs M :=
  h ▸ old

/-- The private birth at the stored original host is unchanged by this layout equality. -/
theorem samePrivatePrograms_birth {N M : Network D P bits} (h : N = M) (old : Site.Programs N) (v : N.Site) :
    (samePrivatePrograms h old ((Retains.ofEq h).site v)).birth = (old v).birth := by
  subst M
  rfl

variable {m start T : ℕ} [NeZero D] {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

/-- Real initial subdivision of one child, including the true old/new cable and port rows. -/
noncomputable def installedPrivatePrograms (i : Fin (fan S)) : Site.Programs (E.view 0 ((E.run c).flat i)).pack.layout := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  exact samePrivatePrograms saved (Subdivision.subdividePrivatePrograms a.pack.layout (a.routes.routes S.radius)
    raw.edge new.edge (rows.ports 0) (changePrivateInstance _ prior))

/-- The subdivision of the actual child still exposes the same original birth at its retained endpoint. -/
theorem installedPrivatePrograms_birth (i : Fin (fan S)) (v : (c i).val.pack.layout.Site) :
    (E.installedPrivatePrograms rows c old i
      ((enrichedInstalledHosts (E.run c).flat (E.run c).initialSites (E.run c).originalPack i).site v)).birth =
      (old i v).birth := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  let atOld := (Retains.ofEq orig).site v
  let installed := Subdivision.subdividePrivatePrograms a.pack.layout (a.routes.routes S.radius)
    raw.edge new.edge (rows.ports 0) (changePrivateInstance _ prior)
  exact (samePrivatePrograms_birth saved installed (.inl atOld)).trans
    ((Subdivision.subdivide_birth a.pack.layout (a.routes.routes S.radius) atOld raw.edge new.edge (rows.ports 0) (changePrivateInstance _ prior)).trans
      (samePrivatePrograms_birth orig (old i) v))

/-- Executable private banks at the actual saved outer state produced by this histogram. -/
noncomputable def privatePrograms (number : e.Entry → ℕ) (q : E.F.Hist (E.run c).flat) :
    Site.Programs ((E.term c q).val.pack.layout) :=
  changePrivateInstance _ (E.F.flatPrivatePrograms E.saveNames rows number (E.run c).flat (E.installedPrivatePrograms rows c old) q)

/-- The child bank's birth is preserved at its actual final host after this entire epoch. -/
theorem privatePrograms_birth (number : e.Entry → ℕ) (q : E.F.Hist (E.run c).flat)
    (i : Fin (fan S)) (v : (c i).val.pack.layout.Site) :
    (E.privatePrograms rows c old number q ((enrichedEpochHosts (E.run c) E.saveNames q).site ⟨i,v⟩)).birth =
      (old i v).birth :=
  (E.F.flatPrivatePrograms_birth E.saveNames rows number (E.run c).flat (E.installedPrivatePrograms rows c old)
    q i _).trans (E.installedPrivatePrograms_birth rows c old i v)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)

/-- The complete physical program family emitted by one active outer step. -/
noncomputable def stepPrivatePrograms {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout) :
    ∀ q : (M.epoch n c).Index, Site.Programs ((M.epoch n c).term q).val.pack.layout := by
  unfold Machine.epoch
  rw [dite_eq_left hn]
  exact (M n hn).privatePrograms (rows n hn) c old number

/-- Every original child birth is retained on the host traced by this true outer step. -/
theorem stepPrivatePrograms_birth {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout) (q : (M.epoch n c).Index)
    (i : Fin (fan S)) (v : (c i).val.pack.layout.Site) :
    (M.stepPrivatePrograms rows number hn c old q ((enrichedStepHosts M hn c q).site ⟨i,v⟩)).birth =
      (old i v).birth := by
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  let hosts (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) →
    Retains (parallelPacks fun i => (c i).val.pack).layout (z.term j).val.pack.layout
  have carry {z y : ProfileSum (Admissible good (n+1))} (he : z = y) (f : family y) (g : hosts y)
      (h : ∀ j : y.Index, (f j ((g j).site ⟨i,v⟩)).birth = (old i v).birth) :
      ∀ j : z.Index, ((Eq.mpr (congrArg family he) f) j (((Eq.mpr (congrArg hosts he) g) j).site ⟨i,v⟩)).birth =
        (old i v).birth := by
    subst y
    exact h
  have he : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  exact carry he ((M n hn).privatePrograms (rows n hn) c old number)
    (enrichedEpochHosts ((M n hn).run c) (M n hn).saveNames)
    (fun j => (M n hn).privatePrograms_birth (rows n hn) c old number j i v) q

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- Full recursive private bank of the actual attained outer history. -/
noncomputable def historyPrivatePrograms :
    (n : ℕ) → n ≤ T → (q : (packHistory bottom M.epoch n).Index) →
    Site.Programs ((packHistory bottom M.epoch n).term q).val.pack.layout
  | 0, _, _ => base
  | n+1, hn, q =>
    M.stepPrivatePrograms rows number (Nat.lt_of_succ_le hn)
      (fun j => (packHistory bottom M.epoch n).term (q.1 j))
      (fun j => historyPrivatePrograms n (Nat.le_of_succ_le hn) (q.1 j)) q.2

/-- At the actual host of every nested original site the complete outer history
preserves the intrinsic birth program of that site's original bottom copy. -/
theorem historyPrivatePrograms_birth (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index)
    (v : (parallelLeaves (fun _ : Unit => bottom.val.pack) n (leavesEquiv (fan S) Unit n fun _ => ())).layout.Site) :
    (M.historyPrivatePrograms rows number bottom base n hn q ((enrichedNestedHosts M bottom n hn q).site v)).birth =
      (base (originalNames (fun _ : Unit => bottom.val.pack) n (fun _ => ()) v).2).birth := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let H := packHistory bottom M.epoch n
    let c := fun j : Fin (fan S) => H.term (q.1 j)
    let old := fun j : Fin (fan S) => M.historyPrivatePrograms rows number bottom base n hl.le (q.1 j)
    let atChild := (enrichedNestedHosts M bottom n hl.le (q.1 v.1)).site v.2
    exact (M.stepPrivatePrograms_birth rows number hl c old q.2 v.1 atChild).trans (ih hl.le (q.1 v.1) v.2)

variable (q : (packHistory bottom M.epoch T).Index)

/-- Executable site programs of the genuine flattened terminal network of the chosen outer history. -/
noncomputable def terminalPrivatePrograms :
    Site.Programs (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout := fun v =>
  (M.historyPrivatePrograms rows number bottom base T le_rfl q v).castWidth
    ((incoming_instances _ _).trans (Flat.incoming_eq T ((packHistory bottom M.epoch T).term q).val.pack v).symm)

/-- The retained bank at the row-major original leaf address has exactly its original
birth tape and observation fiber, through every intervening subdivision and histogram. -/
theorem terminalPrivatePrograms_birth (i : Fin ((fan S)^T)) (v : bottom.val.pack.layout.Site) :
    (M.terminalPrivatePrograms rows number bottom base q ((enrichedOuterHosts M bottom q).site ⟨i,v⟩)).birth =
      (base v).birth := by
  let orig := originalNames (k := fan S) (fun _ : Unit => bottom.val.pack) T (fun _ => ())
  let u := orig.symm ⟨i,v⟩
  have hb := M.historyPrivatePrograms_birth rows number bottom base T le_rfl q u
  exact hb.trans (congrArg (fun x : (parallelPacks fun _ : Fin ((fan S)^T) => bottom.val.pack).layout.Site =>
    (base x.2).birth) (orig.apply_symm_apply ⟨i,v⟩))

end Machine
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenBirthTape

/-! # Exact main birth tape at every physical public owner

The frozen schema is stable across all histograms. Every occupied record of
one seed template is selected, in its original packet order. Every retained
old site is outside the new rectangle and receives no main birth records.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Birth

open Shortening Shortening.StaticRows Crossing BankPacket BankJoint CellSparse ParseBatchSort VPVNP.VerifierNetwork
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0313 (flat_single)
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)
    {S : Type} {σ : Type*} [Fintype S] [Fintype σ] {n d w : ℕ} (seed : S ↪ Fin n) (old : ℕ)
    (packet : Frame σ (S × Output e first × Fin w)) (fit : siteCapacity e old n ≤ 2^d) (x : σ → Bool)
    (raw : S → Raw e → ℕ)
    (words : ∀ a z, value (fun j => packet.eval x (a,z,j)) =
      (Packet.fieldList Packet.record (emitted e first (raw a) z.1))[z.2.val]?.getD 0)

local notation3 "out₀" => (frame (d := d) e first seed old packet).eval x
local notation3 "schema₀" => schema e first S w

omit [Fintype S] in
private theorem slot_injective : Function.Injective (fun sv : S × TemplateSite e => (slot e seed old sv).val) := by
  rintro ⟨a,v⟩ ⟨b,t⟩ h
  have hh := Fin.ext h
  change finSumFinEquiv (.inr (finProdFinEquiv (seed a,Fintype.equivFin _ v))) =
    finSumFinEquiv (.inr (finProdFinEquiv (seed b,Fintype.equivFin _ t))) at hh
  have he := finProdFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective hh))
  exact Prod.ext (seed.injective (congrArg Prod.fst he)) ((Fintype.equivFin _).injective (congrArg Prod.snd he))

include fit words in
private theorem piece (key : ℕ) (z : S × TemplateSite e) :
    (List.ofFn fun i : Fin (rows e first z.2).length => (⟨z,i⟩ : Row e first S)).filterMap
      (fun r => if out₀ (.inl (r,.inl ())) ∧ owner out₀ r = key then some ((schema₀).read out₀ r) else none) =
      if (slot e seed old z).val = key then (emitted e first (raw z.1) z.2).map marked else [] := by
  let R := rows e first z.2
  let select (i : Fin R.length) : Row e first S := ⟨z,i⟩
  let emit := fun r : RecordCode (Operands e z.2) => marked (r.read (fun i => word e (raw z.1) (pin e z.2 i)))
  have hr (i : Fin R.length) : (schema₀).read out₀ (select i) = emit R[i] :=
    read e first S out₀ raw (fun a t => by simpa only [payload] using words a t) (select i)
  rw [show (List.ofFn select) = (List.finRange R.length).map select from List.ofFn_eq_map,List.filterMap_map]
  by_cases h : (slot e seed old z).val = key
  · rw [ite_eq_left h]
    have hm : (fun i : Fin R.length => if out₀ (.inl (select i,.inl ())) ∧ owner out₀ (select i) = key
        then some ((schema₀).read out₀ (select i)) else none) = fun i => some (emit R[i]) := by
      funext i
      rw [active,owner_value e first seed old packet fit,hr]
      simp [select,h]
    simp only [Function.comp_def]
    rw [hm]
    change (List.finRange R.length).filterMap (some ∘ (fun i => emit R[i])) = _
    rw [List.filterMap_eq_map]
    simp only [List.finRange,List.map_ofFn,Function.comp_def,emitted,List.map_map,emit,R]
    exact List.ofFn_getElem_eq_map R emit
  · rw [ite_eq_right h,List.filterMap_eq_nil_iff]
    intro i _
    simp only [Function.comp_apply,active,owner_value e first seed old packet fit,true_and,select,ite_eq_right h]

include fit words in
/-- Every intrinsic main record appears at its genuine public seed owner, in the exact frozen template order. -/
theorem at_seed (a : S) (v : TemplateSite e) :
    (schema₀).atSite out₀ (siteSlot e old (seed a) v).val = (emitted e first (raw a) v).map marked := by
  let enum := (Fintype.equivFin (S × TemplateSite e)).symm
  let sites := List.ofFn enum
  have hd : sites.Nodup := List.nodup_ofFn.mpr enum.injective
  have hm : (a,v) ∈ sites := List.mem_ofFn.mpr ⟨enum.symm (a,v),enum.apply_symm_apply _⟩
  rw [Schema.atSite]
  change (sites.flatMap _).filterMap _ = _
  rw [List.filterMap_flatMap]
  simp_rw [piece e first seed old packet fit x raw words]
  change (sites.flatMap fun z => if (slot e seed old z).val = (slot e seed old (a,v)).val then
    (emitted e first (raw z.1) z.2).map marked else []) = _
  simp_rw [(slot_injective e seed old).eq_iff]
  simpa only [ite_eq_left hm] using flat_single sites (a,v) (fun z => (emitted e first (raw z.1) z.2).map marked) hd

include fit in
/-- A retained old site receives no rows from the main birth rectangle. -/
theorem at_old {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) (oldSite : p.layout.Site ↪ Fin old)
    (v : p.layout.Site) :
    (schema₀).atSite out₀ (siteRows e p oldSite seed (.inl v)).val = [] := by
  rw [Schema.atSite,List.filterMap_eq_nil_iff]
  intro r _
  have hn : (slot e seed old r.1).val ≠ (siteRows e p oldSite seed (.inl v)).val := by
    intro h
    have he : siteRows e p oldSite seed (.inr ⟨r.1.1,r.1.2⟩) = siteRows e p oldSite seed (.inl v) := Fin.ext h
    have hc := (siteRows e p oldSite seed).injective he
    cases hc
  simp [active,owner_value e first seed old packet fit,hn]

end Packing.Inherited.FrozenTape.Birth

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedHookPhysical

/-! # The live immutable hook frame writes the physical terminal row

The stable query reads the selected seed count, the actual successor cable
base, and the old band's clipped ordinal. The word bound includes the full
bin count: an empty clipped band may encode an unused ordinal past the end
of its gathered word. The record remains a zero-span equality in that case.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile BankSite BankJoint BankCircuit BankPacket CellSparse Word
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

private theorem ordinal_le_bin {D m : ℕ} [NeZero D] {P : Type*} {A : Type} {bits : P → ℕ} (N : Network D P bits)
    (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (names : A → ℕ) (a : A)
    (z : {z : N.Edge // bin z = some a}) (b : Band D) :
    (descriptor N bin perm m names z b).ordinal ≤ count N bin a := by
  let T := {z : N.Edge // bin z = some a}
  let w (u : T) := N.width u.val
  have total : count N bin a = ∑ u : T, w u := by
    simp only [SeedIntervals.count,BinBits,Fintype.card_sigma,Fintype.card_fin]
    rfl
  have one : (∑ u : T,if u = z then w z else 0) = w z := by
    simpa only [Finset.mem_univ,ite_true] using Finset.sum_ite_eq' (Finset.univ : Finset T) z (fun _ => w z)
  have he : cableOffset N bin a z.val + N.width z.val ≤ count N bin a := by
    rw [total]
    change (∑ u : T,if cableName N u.val < cableName N z.val then w u else 0) + w z ≤ _
    apply (congrArg (fun x => (∑ u : T,if cableName N u.val < cableName N z.val then w u else 0)+x) one.symm).le.trans
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro u _
    by_cases h : u = z
    · subst u
      simp
    · by_cases hl : cableName N u.val < cableName N z.val <;> simp [h,hl]
  let d := descriptor N bin perm m names z b
  have hl : d.localStart ≤ N.width z.val := Nat.min_le_left _ _
  change d.start + d.localStart - d.lo ≤ _
  exact (Nat.sub_le _ _).trans ((Nat.add_le_add_left hl d.start).trans he)

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n old sites np C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (occupied : Fin (edgeCapacity e old n) → σ)

/-- The fixed native hook program, including its enable and destination columns. -/
noncomputable def native := (exists_frame e seed F counts cut occupied).choose

omit [NeZero D] in
/-- Number of gates in the fixed hook frame, with the dynamic count join, cut pass,
virtual endpoint pass and arithmetic serialization all charged. -/
theorem native_size : (native e seed F counts cut occupied).size ≤ counts.size +
    PackedDeckScore.queryCost (PackedDeckScore.batchBits (S × (Fin D × Bool)) (Row old D)) d w +
    cut.size + (Views.frame F).size + 1 + Fintype.card (Row old D)*(nodes e*(100*(w+1)^2)) := by
  have hf := (exists_frame e seed F counts cut occupied).choose_spec.1
  have hsize := operands_size e seed F counts cut
  have hm := matched_size e seed F counts
  exact hf.trans (by omega)

omit [NeZero D] in
/-- The native program carries the successor's live enable verbatim, including empty live intervals. -/
theorem native_enabled (x : σ → Bool) (r : Row old D) :
    (native e seed F counts cut occupied).eval x (r,.inl ()) = x (occupied (candidate e (n := n) r)) :=
  ((exists_frame e seed F counts cut occupied).choose_spec.2 x r).1

variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (oldSite : p.layout.Site ↪ Fin sites) (oldEdge : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (cell : (G e p bin perm positive first q).Site → Fin C) (aux : (G e p bin perm positive first q).Site → ℕ)
local notation3 "G₀" => G e p bin perm positive first q
local notation3 "sID" => siteRows e p oldSite seed
local notation3 "eID" => outputRows e p bin perm positive first q oldEdge seed
variable {x : σ → Bool} (rep : Represents (G e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
  (outputRows e p bin perm positive first q oldEdge seed) portID F x)
variable (room : ∀ v, incoming (G e p bin perm positive first q) v < 2^w)
variable (names : S → ℕ) (a : S) (i : Fin D) (z : {z : p.layout.Edge // bin z = some (perm i a)}) (src : Bool)
local notation3 "r₀" => ((oldEdge z.val,i,src) : Row old D)
local notation3 "j₀" => blocks p.layout bin perm m a
local notation3 "desc₀" => descriptor p.layout bin perm m names z (some (i,true))
local notation3 "u₀" => seedHook e p bin perm a i z src
local notation3 "v₀" => (G₀).dst u₀
local notation3 "wire₀" => wireStart G₀ eID portID v₀ ⟨u₀,.inr rfl⟩
variable (hcount : value (fun j => counts.eval x (a,none,j)) = blocks p.layout bin perm m a)
variable (hcut : ∀ field, value (fun j => cut.eval x ((oldEdge z.val,some (i,true)),field,j)) =
  CutCircuit.Result.read (descriptor p.layout bin perm m names z (some (i,true))) field)

include rep room hcount hcut in
/-- The four source words of the native program are exactly the matched count, physical
span and ordinal, and destination incidence word start. -/
theorem operands_live (arg : Arg) :
    value (fun j => (operands e seed F counts cut).eval x (r₀,arg,j)) = fields j₀ (desc₀).span (desc₀).ordinal wire₀ arg := by
  cases arg with
  | matched =>
    simp only [operands,Frame.select_eval,parallelFrame_eval_inl]
    exact (matched_hook e seed F counts p bin perm positive first q oldSite oldEdge portID cell aux rep a i z src).2.trans hcount
  | span =>
    simp only [operands,Frame.select_eval,parallelFrame_eval_inr,parallelFrame_eval_inl]
    exact hcut .span
  | ordinal =>
    simp only [operands,Frame.select_eval,parallelFrame_eval_inr,parallelFrame_eval_inl]
    exact hcut .ordinal
  | wire =>
    simp only [operands,Frame.select_eval,parallelFrame_eval_inr]
    rw [candidate_hook e seed p bin perm positive first q oldEdge a i z src]
    exact Views.dest_value F G₀ cell aux sID eID portID rep room u₀

include rep room hcount hcut in
/-- Every occupied terminal hook candidate emits the native site address and exact
nine-word equality payload on the immutable branch, for both orientations. -/
theorem native_live (hone : 1 < 2^w)
    (fit : Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*j₀ +
      incoming G₀ v₀ + count p.layout bin (perm i a) < 2^w) :
    value (fun j => (native e seed F counts cut occupied).eval x (r₀,.inr (.inl j))) =
      (F.sites (sID v₀)).val ∧
    ∀ j : Fin 9, value (fun k => (native e seed F counts cut occupied).eval x (r₀,.inr (.inr (j,k)))) =
      (Packet.record (terminalHook e p bin perm positive first q a id (workAt e p bin perm positive first q)
        sID eID portID names i z src))[j.val]?.getD 0 := by
  obtain ⟨_,hp,hw⟩ := (exists_frame e seed F counts cut occupied).choose_spec.2 x r₀
  constructor
  · apply (congrArg value (funext hp)).trans
    rw [candidate_hook e seed p bin perm positive first q oldEdge a i z src]
    exact rep.dst u₀
  · intro j
    let input := fun arg => value (fun l => (operands e seed F counts cut).eval x (r₀,arg,l))
    let data := fields j₀ (desc₀).span (desc₀).ordinal wire₀
    have hd : input = data := funext (operands_live e seed F counts cut p bin perm positive first q
      oldSite oldEdge portID cell aux rep room names a i z src hcount hcut)
    have hdata (arg : Arg) : data arg < 2^w := (congrFun hd arg).symm.trans_lt (value_lt _)
    let cap := Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*j₀
    have hs : originalScale e*j₀ ≤ cap := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Fintype.equivFin (Unit ⊕ Unit ⊕ Fin e.count) (.inr (.inl ()))).isLt.le)
    have ho := ordinal_le_bin (m := m) p.layout bin perm names (perm i a) z (some (i,true))
    have hv : wire₀ ≤ incoming G₀ v₀ := (Nat.le_add_right _ _).trans (wireEnd_le G₀ eID portID _ _)
    have hstage : originalScale e * data .matched + data .ordinal < 2^w :=
      ((Nat.add_le_add hs ho).trans (Nat.add_le_add_right (Nat.le_add_right cap _) _)).trans_lt fit
    have hwire : Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*data .matched + data .wire < 2^w :=
      ((Nat.add_le_add_left hv cap).trans (Nat.le_add_right _ _)).trans_lt fit
    have hw' := hw j
    change (wordExpr e j).Fits w input → _ at hw'
    have safe : (wordExpr e j).Fits w data :=
      words_fit e w data hdata hone hstage hwire _ (List.getElem_mem (j.isLt.trans_eq (code_length e).symm))
    have hout := hw' (hd.symm ▸ safe)
    change value _ = (Packet.record ((code e).read input))[j.val]?.getD 0 at hout
    rw [hd,show (code e).read data = _ from read_record e p bin perm positive first q a sID eID portID names i z src] at hout
    exact hout

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkReturn

/-! # Returning the root's work and extent at the scheduled row indices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.PublicCapacity PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {k oldV rootV newV w : ℕ}

/-- A public site state together with its work and extent words. -/
abbrev WithWidths (Geo : Type) (V w : ℕ) := Geo ⊕ (Fin V × Bool × Fin w)

/-- Read an assigned work or extent word without any gates. -/
noncomputable def assignedColumn {Geo : Type} [Fintype Geo] {V w : ℕ} (extent : Bool) :
    Frame (WithWidths Geo V w) (Fin V × Fin w) := Frame.initial fun z => .inr (z.1,extent,z.2)

private def geometryPin : (Fin k × X) ⊕ Y → (Fin k × WithWidths X oldV w) ⊕ WithWidths Y rootV w :=
  Sum.map (fun z => (z.1,.inl z.2)) Sum.inl

variable (geom : Frame ((Fin k × X) ⊕ Y) Z) (h : newV = rootV)

/-- Execute the terminal placement on the geometric inputs. Both width columns of its root
are returned at their scheduled row numbers by aliasing the root inputs. -/
noncomputable def returnFrame :
    Frame ((Fin k × WithWidths X oldV w) ⊕ WithWidths Y rootV w) (WithWidths Z newV w) :=
  (geom.subst (Frame.initial geometryPin)).withInput.select
    (Sum.elim Sum.inr (fun z => .inl (.inr (.inr (Fin.cast h z.1,z.2)))))

/-- Passing the two arrays through the post-frame has zero additional gate cost. -/
theorem returnFrame_size : (returnFrame (oldV := oldV) (w := w) geom h).size = geom.size := by simp [returnFrame]

variable (x : Fin k × WithWidths X oldV w → Bool) (y : WithWidths Y rootV w → Bool)

/-- The geometric columns use exactly the original terminal placement. -/
theorem returnFrame_geom (j : Z) : (returnFrame geom h).eval (Sum.elim x y) (.inl j) =
    geom.eval (Sum.elim (fun a => x (a.1,.inl a.2)) (y ∘ Sum.inl)) j := by
  have wire : (Frame.initial geometryPin).eval (Sum.elim x y) =
      Sum.elim (fun a : Fin k × X => x (a.1,.inl a.2)) (y ∘ Sum.inl) := by
    funext z; cases z <;> simp [geometryPin]
  simp only [returnFrame,Frame.select_eval,Sum.elim_inl,Frame.withInput_eval_inr,Frame.subst_eval,wire]

/-- The literal root bits are available at the successor's physical row number. -/
theorem returnFrame_width (i : Fin newV) (b : Bool) (j : Fin w) :
    (returnFrame geom h).eval (Sum.elim x y) (.inr (i,b,j)) = y (.inr (Fin.cast h i,b,j)) := by
  simp [returnFrame]

/-- Every occupied or vacant successor row carries the word from the identical terminal
directory row, after transporting the rectangle. -/
theorem returnFrame_covers {D : ℕ} {P : Type} {K : Type*} {bits : P → ℕ} {p : Pack D P bits K}
    {s : Shape} {E : ℕ} (hs : s = ⟨rootV,E⟩) (rows : Rows ⟨rootV,E⟩ p.layout)
    (n : p.layout.Site → ℕ) (b : Bool) (read : Covers rows.site n (assignedColumn b) y) :
    Covers (returnedRows (p := p) hs rows).site n (assignedColumn b)
      ((returnFrame geom (congrArg Shape.sites hs)).eval (Sum.elim x y)) := by
  subst s
  constructor
  · intro v
    simpa only [returnedRows,assignedColumn,Frame.initial_eval,returnFrame_width,Fin.cast_refl,id_eq] using read.live v
  · intro i hi
    simpa only [returnedRows,assignedColumn,Frame.initial_eval,returnFrame_width,Fin.cast_refl,id_eq] using read.hole i hi

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSubdivisionGateActive

/-! # Exact live row names of the physical subdivision frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D np extra : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {s : Shape} (old : Rows s N) (portID : P ↪ Fin np)

/-- Public slot of one old whole-word copy, using the unique source-side slot for an old loop. -/
noncomputable def nameOld (v : N.Site) : Placement.Row N v ↪ Old s.edges np where
  toFun
    | .inl z => .inl (old.edge z.val,decide (N.src z.val=v))
    | .inr p => .inr (portID p.val)
  inj' := by
    rintro (e | p) (f | q) h
    · exact congrArg Sum.inl (Subtype.ext (old.edge.injective (congrArg Prod.fst (Sum.inl.inj h))))
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (Subtype.ext (portID.injective (Sum.inr.inj h)))

omit [Fintype P] in
/-- A present old endpoint candidate belongs to precisely its incident site. -/
theorem nameOld_site {v u : N.Site} (r : Placement.Row N v) (t : Placement.Row N u)
    (h : nameOld old portID v r = nameOld old portID u t) : v = u := by
  rcases r with e | p <;> rcases t with f | q
  · obtain ⟨he,side⟩ := Prod.mk.inj (Sum.inl.inj h)
    have eqn : e.val = f.val := old.edge.injective he
    by_cases hs : N.src e.val = v
    · have hu : N.src f.val = u := of_decide_eq_true (side.symm.trans (decide_eq_true hs))
      exact hs.symm.trans ((congrArg N.src eqn).trans hu)
    · have hu : N.src f.val ≠ u := of_decide_eq_false (side.symm.trans (decide_eq_false hs))
      exact (e.property.resolve_left hs).symm.trans ((congrArg N.dst eqn).trans (f.property.resolve_left hu))
  · contradiction
  · contradiction
  · exact p.property.symm.trans ((congrArg N.attach (portID.injective (Sum.inr.inj h))).trans q.property)

variable {C C' d d' k k' w : ℕ} {σ : Type*} [Fintype σ]
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)
variable {x : σ → Bool} (oldData : Views.EndpointData N oldF old.site old.edge portID x)

local notation3 "input" => inputs oldF newF work extent present

private theorem active_old (r : Old s.edges np) :
    (input).eval x (.inl r,.inl ()) = true ↔
      r.elim (fun p => 0 < value (x ∘ oldF.edgeWidth p.1) ∧ (p.2=true ∨
        value (x ∘ oldF.ptr (Layer.edgeEnd p.1 true)) ≠ value (x ∘ oldF.ptr (Layer.edgeEnd p.1 false))))
        (fun p => 0 < value (x ∘ oldF.portWidth p)) := by
  rw [inputs,Frame.subst_eval,source_enable]
  cases r <;> simp [widthPins,tableFields,table,Function.comp_def]

include oldData in
/-- There are no spurious old commands. Every enabled candidate is the unique
stable name of a true nonempty old incidence, and every such incidence is enabled. -/
theorem old_enabled_iff (a : Old s.edges np) :
    (input).eval x (.inl a,.inl ()) = true ↔
      ∃ v, ∃ r : Placement.Row N v, 0 < Placement.width N v r ∧ nameOld old portID v r = a := by
  rw [active_old oldF newF work extent present]
  constructor
  · intro live
    rcases a with ⟨i,side⟩ | i
    · obtain ⟨hw,hs⟩ := live
      obtain ⟨e,rfl⟩ : i ∈ Set.range old.edge := by
        by_contra h
        exact (Nat.ne_of_gt hw) (oldData.edgeHole i h)
      have width : 0 < N.width e := (oldData.edge e) ▸ hw
      cases side with
      | true =>
        exact ⟨N.src e,.inl ⟨e,.inl rfl⟩,width,by change Sum.inl (old.edge e,decide (N.src e=N.src e)) = _; simp⟩
      | false =>
        have diff := hs.resolve_left (by simp)
        have ne : N.src e ≠ N.dst e := by
          intro same
          exact diff ((oldData.src e).trans ((congrArg (fun v => (oldF.sites (old.site v)).val) same).trans (oldData.dst e).symm))
        exact ⟨N.dst e,.inl ⟨e,.inr rfl⟩,width,by change Sum.inl (old.edge e,decide (N.src e=N.dst e)) = _; rw [decide_eq_false ne]⟩
    · obtain ⟨p,rfl⟩ : i ∈ Set.range portID := by
        by_contra h
        exact (Nat.ne_of_gt live) (oldData.portHole i h)
      refine ⟨N.attach p,.inr ⟨p,rfl⟩,?_,rfl⟩
      change 0 < value (x ∘ oldF.portWidth (portID p)) at live
      exact live.trans_eq (oldData.port p)
  · rintro ⟨v,(e|p),hw,rfl⟩
    · change 0 < value (x ∘ oldF.edgeWidth (old.edge e.val)) ∧ _
      refine ⟨(oldData.edge e.val).symm ▸ hw,?_⟩
      by_cases h : N.src e.val=v
      · exact Or.inl (decide_eq_true h)
      · refine Or.inr (fun eqn => h ?_)
        change value (x ∘ oldF.ptr (Layer.edgeEnd (old.edge e.val) true)) =
          value (x ∘ oldF.ptr (Layer.edgeEnd (old.edge e.val) false)) at eqn
        have same := (oldData.src e.val).symm.trans (eqn.trans (oldData.dst e.val))
        exact (old.site.injective (oldF.sites.injective (Fin.ext same))).trans (e.property.resolve_left h)
    · change 0 < value (x ∘ oldF.portWidth (portID p.val))
      exact hw.trans_eq (oldData.port p.val).symm

variable (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
omit [Fintype P] in
include live in
/-- Every occupied new equality site produces its single relay command, with no
row at an unused position of a short or entirely absent stripe. -/
theorem relay_enabled_iff (i : Fin s.edges) (j : Fin extra) :
    (input).eval x (.inr (i,j),.inl ()) = true ↔
      ∃ e, old.edge e = i ∧ j.val < route.interior e := by
  rw [inputs,Frame.subst_eval,source_enable]
  simp only [tableFields,table,Frame.withInput_eval_inl,Sum.elim_inr]
  exact (live (hop i j.succ)).trans (relay_live_iff old route fit i j)

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryRate

/-! # Public volume and cubic logarithmic factor of the true native geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open ParseBatchSort Packing.BankPacket Packing.Word VPVNP.VerifierNetwork

/-- Least power-of-two padding of a possibly empty physical table. -/
theorem pow_clog_le (n : ℕ) : 2^(Nat.clog 2 n) ≤ 2*(n+1) := by
  cases h : Nat.clog 2 n with
  | zero => simp; omega
  | succ j =>
    have smaller : 2^j < n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega)
    rw [pow_succ]
    omega

/-- The sorter costs a cubic factor in a common index and operand width, per
actual padded row. A combined payload may contain two width-sized fields. -/
theorem sort_cubic {a k w W : ℕ} (ha : a≤W) (hk : k≤W) (hw : w≤2*W) :
    (sortedFrame a k w).size ≤ 1+2^a*(500*(W+1)^3) := by
  apply (sortedFrame_size a k w).trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (((2*W+W)+1+W)+W^2*(24*((2*W+W)+1+W)+1)+(2*W+W)+W^2*(24*(2*W+W)+1)) := by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]

/-- Same cubic factor for the two stable cell-count histograms. -/
theorem histogram_cubic {s C k w W : ℕ} (hb : Nat.clog 2 (s+C) ≤ W) (hk : k≤W) (hw : w≤W) :
    histogramBudget s C k w ≤ 2^(Nat.clog 2 (s+C))*(500*(W+1)^3) := by
  unfold histogramBudget
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ((W+1+W)+((W+W)+1+W)+W^2*(24*((W+W)+1+W)+1)+W*(60*W+16*W+33)+W^2*(24*(W+W)+1)) := by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C k w q u : ℕ}

/-- Total public scalar volume before power-of-two padding. Private one-copy
body bits, multiplicities, and expanded repeated wire occurrences are excluded. -/
def Template.publicVolume (T : Template E I Orig s C) : ℕ :=
  1+s+C+T.atoms.length+T.recordSlots.length+T.chunkLabels.length+Fintype.card T.Fields+
    ∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes

/-- Canonical dimensions of the three native sorts. -/
def Template.publicDepth (T : Template E I Orig s C) := Nat.clog 2 (C+T.atoms.length+C)
/-- Power-of-two row width of the descriptor sort (three words per chunk). -/
def Template.chunkDepth (T : Template E I Orig s C) := Nat.clog 2 (C+3*T.chunkLabels.length+C)
/-- Power-of-two width of the chronological record-field source. -/
def Template.recordDepth (T : Template E I Orig s C) := Nat.clog 2 T.recordSlots.length

omit [Fintype I] in
/-- The exact geometry output arity is linear in the genuine public volume. -/
theorem Template.output_linear (T : Template E I Orig s C) :
    Total T.publicDepth T.chunkDepth ≤ 20*T.publicVolume := by
  have a := pow_clog_le (C+T.atoms.length+C)
  have b := pow_clog_le (C+3*T.chunkLabels.length+C)
  simp only [Total,Template.publicDepth,Template.chunkDepth,Template.publicVolume]
  omega

omit [Fintype E] [Fintype I] in
/-- The least padding dimensions always fit their three genuine public arrays. -/
theorem Template.sort_rooms (T : Template E I Orig s C) :
    C+T.atoms.length+C ≤ 2^T.publicDepth ∧ C+(Schema.coords T.chunkLabels.length).length+C ≤ 2^T.chunkDepth ∧
      T.recordSlots.length ≤ 2^T.recordDepth := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_,Nat.le_pow_clog (by decide) _⟩
  simpa [Schema.coords,List.length_flatMap,Template.chunkDepth,Nat.mul_comm] using
    Nat.le_pow_clog (by decide : 1 < 2) (C+3*T.chunkLabels.length+C)

/-- The site-ordered packet frame before it is joined to the terminal routing
outputs. Keeping its shared Boolean gates here allows the combined geometry to
be lowered into a single native table. -/
noncomputable def Template.orderedFrame (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (pad : s < 2^q) (dest H : ℕ) : Frame σ (GeometryFrameEncoding.Outputs (Total T.publicDepth T.chunkDepth) w) :=
  joint (Schema.source C T.publicDepth T.chunkDepth (T.orderedPins up anchors baseOwner T.sort_rooms.2.2 pad))
    (Schema.expression C T.chunkDepth T.sort_rooms.1 dest H (T.reference baseOwner pin))

/-- Shared cubic bound for the actual frame, including the site, descriptor
and cell sorts and both histograms. -/
theorem Template.orderedFrame_cubic (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (pad : s < 2^q) (dest H W : ℕ)
    (wk : k≤W) (ww : w≤W) (wq : q≤W) (wp : T.publicDepth≤W) (wd : T.chunkDepth≤W) (wb : T.recordDepth≤W)
    (wh : Nat.clog 2 (s+C) ≤ W) :
    (T.orderedFrame up anchors baseOwner pin pad dest H).size ≤
      up.size+anchors.size+250000*T.publicVolume*(W+1)^3 := by
  let V := T.publicVolume
  let B := 500*(W+1)^3
  have hv : 1 ≤ V := by dsimp [V,Template.publicVolume]; omega
  have hN : T.atoms.length ≤ V := by dsimp [V,Template.publicVolume]; omega
  have hM : T.chunkLabels.length ≤ V := by dsimp [V,Template.publicVolume]; omega
  have hE : Fintype.card T.Fields ≤ V := by dsimp [V,Template.publicVolume]; omega
  have hnodes : (∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes) ≤ V := by dsimp [V,Template.publicVolume]; omega
  have capP : 2^T.publicDepth ≤ 10*V := (pow_clog_le _).trans (by dsimp [V,Template.publicVolume]; omega)
  have capD : 2^T.chunkDepth ≤ 10*V := (pow_clog_le _).trans (by dsimp [V,Template.publicVolume]; omega)
  have capB : 2^T.recordDepth ≤ 10*V := (pow_clog_le _).trans (by dsimp [V,Template.publicVolume]; omega)
  have capH : 2^(Nat.clog 2 (s+C)) ≤ 10*V := (pow_clog_le _).trans (by dsimp [V,Template.publicVolume]; omega)
  have sP := (sort_cubic wp wk (by omega : w≤2*W)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right B capP) 1)
  have sD := (sort_cubic wd wk (by omega : w≤2*W)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right B capD) 1)
  have sB := (sort_cubic wb wq (by omega : w+k≤2*W)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right B capB) 1)
  have sH := (histogram_cubic wh wk ww).trans (Nat.mul_le_mul_right B capH)
  have cubic : 100*(w+1)^2 ≤ B := by dsimp [B]; nlinarith [Nat.mul_le_mul ww ww,Nat.zero_le (W^3)]
  have width : q+(w+k) ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have kw : k+w≤B := by omega
  have kc : k≤B := by omega
  have wc : w≤B := by omega
  have hb : 1 ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (W^3),Nat.zero_le (W^2)]
  have mass : 1 ≤ V*B := Nat.mul_le_mul hv hb
  have live := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.1
  change (T.sourcePins up).size ≤ _ at live
  have hn := Nat.mul_le_mul hnodes cubic
  have nh := Nat.mul_le_mul hN kw
  have md := Nat.mul_le_mul hM kc
  have eh := Nat.mul_le_mul hE wc
  have pb := Nat.mul_le_mul capB width
  have pn := Nat.mul_le_mul capP kw
  have dm := Nat.mul_le_mul capD kc
  have dcost := Nat.mul_le_mul (Nat.mul_le_mul_left 5 capD) cubic
  have dc : 5*2^T.chunkDepth*(100*(w+1)^2) ≤ 50*(V*B) := dcost.trans_eq (by ring)
  have first := T.orderedPins_size up anchors baseOwner T.sort_rooms.2.2 pad
  have second := Schema.joint_budget (d := T.chunkDepth) (T.orderedPins up anchors baseOwner T.sort_rooms.2.2 pad)
    T.sort_rooms.1 dest H (T.reference baseOwner pin)
  have all : (T.orderedFrame up anchors baseOwner pin pad dest H).size ≤ up.size+anchors.size+500*(V*B) := by
    change (joint _ _).size ≤ _
    simp only [Nat.mul_assoc] at sP sD sB sH pb pn dm
    omega
  exact all.trans_eq (by dsimp [V,B]; ring)

/-- The true native table with least possible sort padding costs the two input
frames plus public scalar volume times a cubic logarithmic factor. -/
theorem Template.orderedGeometry_cubic (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (pad : s < 2^q) (dest H : ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (W : ℕ)
    (wk : k≤W) (ww : w≤W) (wq : q≤W) (wp : T.publicDepth≤W) (wd : T.chunkDepth≤W) (wb : T.recordDepth≤W)
    (wh : Nat.clog 2 (s+C) ≤ W) :
    (T.orderedGeometry up anchors baseOwner pin T.sort_rooms.2.2 pad T.chunkDepth T.sort_rooms.1 dest H pins).size ≤
      4*(up.size+anchors.size)+1000000*T.publicVolume*(W+1)^3 := by
  have h := T.orderedFrame_cubic up anchors baseOwner pin pad dest H W wk ww wq wp wd wb wh
  have compiled := GeometryFrameEncoding.size_le (T.orderedFrame up anchors baseOwner pin pad dest H) pins
  exact compiled.trans ((Nat.mul_le_mul_left 4 h).trans_eq (by ring))

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end
