module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0368
public import OAI.Computability.BorderVNP.PlaneProof.S0319
public import OAI.Computability.BorderVNP.PlaneProof.S0341
public import OAI.Computability.BorderVNP.PlaneProof.S0350
public import OAI.Computability.BorderVNP.PlaneProof.S0178
public import OAI.Computability.BorderVNP.PlaneProof.S0367
public import OAI.Computability.BorderVNP.PlaneProof.S0084
public import OAI.Computability.BorderVNP.PlaneProof.S0313

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedBankPublicSubdivisionEpoch

/-! # Public record cap at the actual inputs of an enriched epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Subdivision PhysicalEpochs Diagonal.ExternalSew PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem subdivision_within {D d a m n np : ℕ} {P I K : Type} [fin : Fintype P] (outFin : Fintype P) [Fintype I] [Field K]
    {bits : P → ℕ} {L δ : ℝ} {hδ : 0 < δ} {leaf : PlacedPack D P bits K I d} (s : InitialSites leaf L hδ)
    {input : Pack D P bits K} (route : SiteRoutes input I a L)
    (hd : d = a) (hp : s.pack = input) (hr : HEq s.routes route)
    (old : @Site.Programs D P fin bits input.layout) (oldID : s.pack.layout.Edge ↪ Fin m)
    (newID : (s.pack.layout.subdivide (s.routes.routes δ)).Edge ↪ Fin n) (portID : P ↪ Fin np)
    (ex : Bool) (B : ℕ) (hc : @SiteCap D K P I fin _ bits a L input route (@publicProgramData D P fin bits _ old) ex B) :
    let prior := @samePrivatePrograms D P fin bits _ _ (congrArg Pack.layout hp.symm) old
    let next := @subdividePrivatePrograms D m n np P outFin bits s.pack.layout (s.routes.routes δ) oldID newID portID
      (changePrivateInstance s.pack.layout (fin := fin) (fin' := outFin) prior)
    let actual := @samePrivatePrograms D P outFin bits _ _ (congrArg (fun q => q.pack.layout) s.realizes.symm) next
    @RecordsWithin D d P I outFin _ bits K leaf (@publicProgramData D P outFin bits _ actual) ex
      (1040*(1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*B) := by
  obtain rfl : outFin = fin := Subsingleton.elim _ _
  subst a
  subst input
  obtain rfl := eq_of_heq hr
  rcases s with ⟨input,r,rfl⟩
  let init : InitialSites (r.initialPlacedPack hδ) L hδ := ⟨input,r,rfl⟩
  have pos := hc 1
  have shift : 1+(B-1) = B := by omega
  have bound := init.installedBankPrograms_within oldID newID portID old (publicProgramData old)
    (fun _ => le_rfl) ex (fun _ _ => le_rfl) (B-1) (fun t => Nat.le_sub_of_add_le (by simpa only [Nat.add_comm] using hc t))
  rw [shift,←Nat.mul_assoc] at bound
  exact bound

universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T}
    {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

set_option maxHeartbeats 1400000 in
/-- Record cap in either mode of the native subdivision on this child, using its own physical cable
numbering, its routed insertion sites, and the saved layout of the epoch's actual leaf. -/
theorem installedPrivatePrograms_bank_within (ex : Bool) (B : ℕ)
    (cap : ∀ i, SiteCap (c i).val.route (publicProgramData (old i)) ex B) (i : Fin (fan S)) :
    RecordsWithin (E.view 0 ((E.run c).flat i)) (publicProgramData (E.installedPrivatePrograms rows c old i)) ex
      (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B) := by
  let run := E.run c
  let s := run.initialSites i
  let raw := RowTrace.sameRows (congrArg Pack.layout (run.originalPack i).symm) (c i).val.rows
  let new := raw.siteRoutes s.routes S.radius
  have hd := (S.start_level (offset S start t)).trans (levels S deep ht).2.2
  have hr := (run.originalRoutes i).trans (reindexRoutes_heq (levels S deep ht).2.2.symm (c i).val.route)
  exact subdivision_within (P := Port (fan S) P t) (fin := portFintype (P := P) (k := fan S) (b := t))
    (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0)) s (c i).val.route hd (run.originalPack i) hr (old i)
    raw.edge new.edge (rows.ports 0) ex B (cap i)

/-- Public tile cap of the native subdivision on this child, using its own physical cable
numbering, its routed insertion sites, and the saved layout of the epoch's actual leaf. -/
theorem installedPrivatePrograms_public_within (B : ℕ)
    (cap : ∀ i, SiteCap (c i).val.route (publicProgramData (old i)) false B) (i : Fin (fan S)) :
    RecordsWithin (E.view 0 ((E.run c).flat i)) (publicProgramData (E.installedPrivatePrograms rows c old i)) false
      (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B) :=
  E.installedPrivatePrograms_bank_within rows c old false B cap i

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankPublicReplay

/-! # Public word bounds on the original normalized private programs

The public count at a site includes its record fields, guards and one name per
opaque box. Its private tables may be arbitrarily larger. The true program
and the numerical bank records follow the same histogram and the same two
cable orderings. The public record cap bounds the words printed in each tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening CellSparse
open scoped Classical

/-- Exact public count and expanded work of a family of physical site programs. -/
abbrev Site.Programs.bankFields {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    (pr : Site.Programs N) : Epoch.Round.RecordData N := Subdivision.publicProgramData pr

/-- In descriptor mode only the public prior of each site enters the box charge. -/
theorem publicRecords_le {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (pr : Site.Programs N) (data : Epoch.Round.RecordData N) (hold : ∀ v, (pr v).program.publicNodes ≤ data.prior v)
    (test : N.Site → Prop) :
    localRecords N false pr.bankFields.prior pr.bankFields.payload test ≤ localRecords N false data.prior data.payload test := by
  unfold localRecords
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro v _
  by_cases hv : test v
  · simp only [hv,ite_true,boxCost,recordCost,Bool.false_eq_true,ite_false,Nat.add_zero,Site.Programs.bankFields,
      Subdivision.publicProgramData]
    exact Nat.add_le_add_right (hold v) 1
  · simp [hv]

/-- All public row words in a tested region fit the same descriptor-mode local record count.
The payload function can be arbitrary in this mode. -/
theorem publicWords_le_localRecords {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (programs : N.Site → Site) (prior payload : N.Site → ℕ) (hold : ∀ v, (programs v).publicNodes ≤ prior v)
    (test : N.Site → Prop) :
    testedWidth (fun v => (Packet.fieldList Packet.record (programs v).rows).length) test ≤
      localRecords N false prior payload test := by
  have box : testedWidth (fun v => (Packet.fieldList Packet.record (programs v).rows).length) test ≤
      testedWidth (fun v => boxCost false (prior v) (payload v)) test := by
    unfold testedWidth
    apply Finset.sum_le_sum
    intro v _
    by_cases h : test v
    · simp only [h,ite_true,boxCost,recordCost,Bool.false_eq_true,ite_false]
      exact ((programs v).packetRows_le_publicNodes.trans (hold v)).trans (Nat.le_add_right ..)
    · simp [h]
  unfold localRecords
  omega

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited InheritedBank Epoch.Round CellSparse
open scoped Classical
attribute [local instance] portFintype

variable {D m k d d' : ℕ} [NeZero D] {I P K Bin : Type} [Fintype P] [Fintype I] [Fintype Bin] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
    (q : s.Index e) (old : ∀ j, Site.Programs (child j).pack.layout) (data : ∀ j, RecordData (child j).pack.layout)
    {ns ne np : ℕ} (sites : (s.result e q).pack.layout.Site ↪ Fin ns) (edges : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (ports : Fin k × P ↪ Fin np) (seeds : ((I → Deck (d'+1)) × Bin) → ℕ) (number : e.Entry → ℕ)

namespace Stage

/-- Every selected private program's public fields fit its own computed prior allowance. -/
theorem privatePrograms_public_le (hold : ∀ j v, (old j v).program.publicNodes ≤ (data j).prior v)
    (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old sites edges ports seeds number v).program.publicNodes ≤ (s.bankRecordData e q data).prior v := by
  let previous := fun u : s.input.layout.Site => (old u.1 u.2).program
  let oldID := CutCircuit.denseRows (raw child).layout s.slot
  let cuts := fun u => Layer.orderedCuts s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges
  have h := roundSites_public_charged e s.input s.label s.perm s.orient (0,false) q seeds number sites edges ports previous cuts
    (fun u => (data u.1).prior u.2) (fun u => (old u.1 u.2).size.trans (s.input_incoming u.1 u.2).symm)
    (fun u => hold u.1 u.2) (cuts_length_of_perm e s.input s.label s.perm s.orient (0,false) q seeds edges ports cuts
      oldID (fun u => Layer.ordered_perm s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges)) v
  rcases v with oldV | fresh <;> exact h

/-- Expanded work and visits fit the separate payload allowance. No private factor
body is added to the public allowance in this estimate. -/
theorem privatePrograms_expanded_le (hold : ∀ j v, (old j v).program.expandedLoad ≤ (data j).payload v)
    (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old sites edges ports seeds number v).program.expandedLoad ≤ (s.bankRecordData e q data).payload v := by
  let previous := fun u : s.input.layout.Site => (old u.1 u.2).program
  let oldID := CutCircuit.denseRows (raw child).layout s.slot
  let cuts := fun u => Layer.orderedCuts s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges
  have h := roundSites_charged e s.input s.label s.perm s.orient (0,false) q seeds number sites edges ports previous cuts
    (fun u => (previous u).staticNodes) (fun u => (data u.1).payload u.2)
    (fun u => (old u.1 u.2).size.trans (s.input_incoming u.1 u.2).symm) (fun u => ⟨le_rfl,hold u.1 u.2⟩)
    (cuts_length_of_perm e s.input s.label s.perm s.orient (0,false) q seeds edges ports cuts oldID
      (fun u => Layer.ordered_perm s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges)) v
  rcases v with oldV | fresh <;> exact h.2

end Stage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

omit [Field K] [NeZero D] in
set_option maxHeartbeats 1800000 in
private theorem nested_bankRelation (R : Site → ℕ → ℕ → Prop) (n : ℕ) (flat : Fin (k^n) → A 0)
    (data : ∀ i, RecordData (view 0 (flat i)).pack.layout) (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, R (pr i v).program ((data i).prior v) ((data i).payload v)) :
    ∀ v, let fields := parallelLeafData view n flat data
         let programs := nestedPrivatePrograms (fun x => (view 0 x).pack) n flat pr
         R (programs v).program (fields.prior v) (fields.payload v) := by
  induction n with
  | zero =>
    intro v fields programs
    exact base 0 v
  | succ n ih =>
    rintro ⟨j,v⟩
    exact ih (fun x => flat (copyIndex k n (j,x))) (fun x => data (copyIndex k n (j,x)))
      (fun x => pr (copyIndex k n (j,x))) (fun x => base _) v

/-- Actual retained and freshly installed public words are dominated pointwise by the
public-only prior field on the original selected normalized histogram. -/
theorem replayPrivatePrograms_public_le (n : ℕ) (hn : n ≤ rounds) (flat : Fin (k^n) → A 0)
    (data : ∀ i, RecordData (view 0 (flat i)).pack.layout) (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, (pr i v).program.publicNodes ≤ (data i).prior v) (q : F.FlatHist n hn flat) :
    let start := nestedPrivatePrograms (fun x => (view 0 x).pack) n flat pr
    let current := F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat) start q
    let fields := F.replayBankRecords store n hn flat data q
    ∀ v, (current v).program.publicNodes ≤ fields.prior v := by
  let R := fun (_ : ℕ) (s : Site) (p _ : ℕ) => s.publicNodes ≤ p
  exact F.replayPrivatePrograms_bankRelation store rows number R
    (fun i c q old fields h => (F.stage i c).privatePrograms_public_le e q old fields (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number h) n hn flat data _
    (nested_bankRelation (view := view) (R 0) n flat data pr base) q

/-- The separate expanded field bounds the very same selected private programs. -/
theorem replayPrivatePrograms_expanded_le (n : ℕ) (hn : n ≤ rounds) (flat : Fin (k^n) → A 0)
    (data : ∀ i, RecordData (view 0 (flat i)).pack.layout) (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, (pr i v).program.expandedLoad ≤ (data i).payload v) (q : F.FlatHist n hn flat) :
    let start := nestedPrivatePrograms (fun x => (view 0 x).pack) n flat pr
    let current := F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat) start q
    let fields := F.replayBankRecords store n hn flat data q
    ∀ v, (current v).program.expandedLoad ≤ fields.payload v := by
  let R := fun (_ : ℕ) (s : Site) (_ p : ℕ) => s.expandedLoad ≤ p
  exact F.replayPrivatePrograms_bankRelation store rows number R
    (fun i c q old fields h => (F.stage i c).privatePrograms_expanded_le e q old fields (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number h) n hn flat data _
    (nested_bankRelation (view := view) (R 0) n flat data pr base) q

/-- The full routed descriptor cap on the flattened true site programs, including their
published guards and cable-end records, is suitable as the input to the next epoch. -/
theorem flatPrivatePrograms_publicRecords {dst : ℕ} {L W X : ℝ} {H : ℕ} (C : Fin rounds → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) (T : ℕ) (hT : 0 < T)
    (flat : Fin (k^rounds) → A 0) (data : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, (pr i v).program.publicNodes ≤ (data i).prior v)
    (old : ∀ i, RecordsWithin (view 0 (flat i)) (data i) false T) (q : F.Hist flat)
    (out : SiteOutput (F.terminal flat q) dst L W X H) (tile) :
    let N := (flattenPack rounds (F.terminal flat q).pack).layout
    let current := F.flatPrivatePrograms store rows number flat pr q
    1+localRecords N false current.bankFields.prior current.bankFields.payload
      (fun v => reduceMove dst (out.routes.flatten.origin v) = tile) ≤ (1+H)*(1+∑ i, loadMultiplier e*C i*k)^rounds*T := by
  let current := F.flatPrivatePrograms store rows number flat pr q
  let p := F.terminal flat q
  let N := (flattenPack rounds p.pack).layout
  let fields := F.replayBankRecords store rounds le_rfl flat data q
  let test (v : N.Site) := reduceMove dst (out.routes.flatten.origin v) = tile
  have fit : ∀ v, (current v).program.publicNodes ≤ fields.prior v :=
    F.replayPrivatePrograms_public_le store rows number rounds le_rfl flat data pr base q
  let flatFields : RecordData N := ⟨fields.prior,fields.payload⟩
  have pub := publicRecords_le N current flatFields fit test
  have history := F.replayBankRecords_bound store C cert false T hT rounds le_rfl flat data old q
  have rounded := flat_output_record_bound p out fields false (Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide) _) _) hT) history tile
  exact (Nat.add_le_add_left pub 1).trans (rounded.trans_eq (by ring))

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenBirthCompile

/-! # Compiling the main birth records in one public frame

The same finite circuit serves every physical input and attained profile. It
computes the packet words once, emits the enable and public owner at every
frozen row, and selects the complete ordered main tape of each seed. The
scalar width is justified by the physical expanded tile bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Birth

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
open InheritedProfile BankSite BankJoint ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (first : Fin D × Bool) {S : Type} [Fintype S] {n s k u C d h w b : ℕ}
    (seed : S ↪ Fin n) {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w σ)
    (counts : Frame σ (S × Option (Fin e.count) × Fin w))

/-- A uniform circuit with the actual marked main records at each newly
installed site. Its retained old sites receive the empty main birth tape. -/
theorem exists_mainFrame (hm : 0 < m) (fit : siteCapacity e s n ≤ 2^b) :
    ∃ f : Frame σ (Pins (Row e first S) (S × Output e first × Fin w) b),
      f.size ≤ Fintype.card (Row e first S)*(1+b) + (counts.size+(Views.frame F).size+6+Fintype.card S *
        ((adjustNodes e + BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2))) ∧
      (∀ (x : σ → Bool) (r : Row e first S),
        f.eval x (.inl (r,.inl ())) = true ∧ owner (f.eval x) r = (slot e seed s r.1).val) ∧
      ∀ {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
        (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (q : Counts e p bin perm)
        (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k) (portID : P ↪ Fin u),
        let G := (output e p bin perm positive first q).layout
        let site := siteRows e p oldSite seed
        let edge := outputRows e p bin perm positive first q oldEdge seed
        ∀ (cell : G.Site → Fin C) (aux : G.Site → ℕ) (x : σ → Bool), Represents G cell aux site edge portID F x →
          (∀ a i, value (fun j => counts.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val) →
          ∀ (prior payload : p.layout.Site → ℕ) (M : ℕ),
          (∀ c, localRecords G true (Sum.elim prior (fun _ => 0))
            (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
            (fun v => cell v = c) ≤ M) →
          addressCoefficient e first * (BankCharges.bound e * M + M + 1) < 2^w →
          (∀ a v, (schema e first S w).atSite (f.eval x) (site (.inr ⟨a,v⟩)).val =
            (emitted e first (relativeRaw e p bin perm positive first q a edge portID) v).map marked) ∧
          (∀ v, (schema e first S w).atSite (f.eval x) (site (.inl v)).val = []) := by
  obtain ⟨packets,hsize,hword⟩ := exists_seedPackets e first hm seed F counts
  refine ⟨frame (d := b) e first seed s packets,
    (frame_size e first seed s packets).trans (Nat.add_le_add_left hsize _),?_,?_⟩
  · exact fun x r => ⟨active e first seed s packets x r,owner_value e first seed s packets fit x r⟩
  · intro P _ bits p bin perm positive q oldSite oldEdge portID G site edge cell aux x rep hist prior payload M cap room
    let raw := fun a => relativeRaw e p bin perm positive first q a edge portID
    have words := hword p bin perm positive q oldSite oldEdge portID cell aux x rep hist prior payload M cap room
    exact ⟨at_seed e first seed s packets fit x raw words,at_old e first seed s packets fit x p oldSite⟩

end Packing.Inherited.FrozenTape.Birth

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedHookLive

/-! # Immutable terminal hook compilation on the actual saved dense pack

The shared public cut frame is fixed before its incoming layout is known.
Its span and ordinal words are those of the stored cable after reindexing
the physical layout by stable sparse cable number. These are precisely the
intervals used by the combining step and its terminal-site verifier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile BankSite BankJoint BankPacket CellSparse DirectoryCircuit
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m old binBits w : ℕ} [NeZero D] {S : Type} [Fintype S] {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits))
variable (perm : Fin D → Equiv.Perm S)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))

/-- The actual allocator's three public fields on every represented old input. -/
def ComputesCuts : Prop :=
  ∀ {P : Type} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option S) (slot : N.Edge ↪ Fin old)
    (x : σ → Bool), PublicPopulation.Represents pop N bin slot binCode x →
      (∀ a, count N bin a < 2^w) → (∀ z, value (x ∘ pop.width (slot z)) = N.width z) →
      ∀ z b field, value (fun j => cut.eval x ((slot z,b),field,j)) =
        field.read (CutCircuit.liveDescriptor N slot bin perm m (fun a => (binCode a).val) z b)

/-- Existence and true gate budget of the one shared population, pool, and clipping pass.
The saved layout, charges, and all future profile branches follow this choice. -/
theorem exists_shared_cut (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C exp : ℕ, ∀ (old binBits w : ℕ) {S : Type} {σ : Type*} [Fintype S] [Fintype σ]
      (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits))
      (perm : Fin D → Equiv.Perm S), ∃ cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w),
        cut.size ≤ (PublicPopulation.offsets pop).size +
          PoolCircuit.scatterCost (Fintype.card S) old D C exp binBits w +
          old*Fintype.card (Band D)*(48*w) + 1 + old*Fintype.card (Band D)*(3300*(w+1)^2) ∧
        ComputesCuts (m := m) pop binCode perm cut :=
  CutCircuit.live_cut_frames D m hm

variable {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {n sites np C d h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)

private noncomputable abbrev dense := densePack p slot
private noncomputable abbrev which := CutCircuit.denseBin p.layout slot bin
private noncomputable abbrev priorID := CutCircuit.denseRows p.layout slot
private noncomputable abbrev orient := positive ∘ (Names.denseSlot p.layout slot).symm
variable (q : Counts e (dense p slot) (which p slot bin) perm)
private noncomputable abbrev G := (output e (dense p slot) (which p slot bin) perm (orient p slot positive) first q).layout
variable (oldSite : (dense p slot).layout.Site ↪ Fin sites) (portID : P ↪ Fin np)
variable (cell : (G perm e p slot bin positive first q).Site → Fin C)
variable (aux : (G perm e p slot bin positive first q).Site → ℕ)

local notation3 "p₀" => dense p slot
local notation3 "b₀" => which p slot bin
local notation3 "old₀" => priorID p slot
local notation3 "or₀" => orient p slot positive
local notation3 "G₀" => G perm e p slot bin positive first q
local notation3 "sID" => siteRows e p₀ oldSite seed
local notation3 "eID" => outputRows e p₀ b₀ perm or₀ first q old₀ seed

/-- The chosen old live cable in the physically reordered bin, preserving its true slot. -/
noncomputable def savedCable (a : S) (i : Fin D) (z : {z : p.layout.Edge // bin z = some (perm i a)}) :
    {u : (p₀).layout.Edge // b₀ u = some (perm i a)} :=
  ⟨Names.denseSlot p.layout slot z.val,by simpa [which,CutCircuit.denseBin] using z.property⟩

/-- Exact nine-word physical output and owner of every eligible saved hook, using the
actual live population/interval frame and both directions of the original cable. -/
theorem native_saved (hc : ComputesCuts (m := m) pop binCode perm cut) (x : σ → Bool)
    (hpop : PublicPopulation.Represents pop p.layout bin slot binCode x) (htotal : ∀ a,count p.layout bin a < 2^w)
    (hwidth : ∀ z,value (x ∘ pop.width (slot z)) = p.layout.width z)
    (rep : Represents G₀ cell aux sID eID portID F x) (room : ∀ v,incoming G₀ v < 2^w)
    (a : S) (i : Fin D) (z : {z : p.layout.Edge // bin z = some (perm i a)}) (src : Bool) (hone : 1 < 2^w) :
    let z' := savedCable perm p slot bin a i z
    let edge := seedHook e p₀ b₀ perm a i z' src
    let j := blocks (p₀).layout b₀ perm m a
    let r : Row old D := (slot z.val,i,src)
    value (fun k => counts.eval x (a,none,k)) = j →
      Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*j +
        incoming G₀ ((G₀).dst edge) + count (p₀).layout b₀ (perm i a) < 2^w →
      value (fun k => (native e seed F counts cut occupied).eval x (r,.inr (.inl k))) = (F.sites (sID ((G₀).dst edge))).val ∧
        ∀ j : Fin 9, value (fun k => (native e seed F counts cut occupied).eval x (r,.inr (.inr (j,k)))) =
          (Packet.record (terminalHook e p₀ b₀ perm or₀ first q a id (workAt e p₀ b₀ perm or₀ first q)
            sID eID portID (fun a => (binCode a).val) i z' src))[j.val]?.getD 0 := by
  intro z' edge j r hcount fit
  have hslot : old₀ z'.val = slot z.val := by
    change slot ((Names.denseSlot p.layout slot).symm ((Names.denseSlot p.layout slot) z.val)) = _
    rw [Equiv.symm_apply_apply]
  have hf (col : CutCircuit.Result) : value (fun j => cut.eval x ((old₀ z'.val,some (i,true)),col,j)) =
      col.read (descriptor (p₀).layout b₀ perm m (fun a => (binCode a).val) z' (some (i,true))) := by
    rw [hslot]
    exact (hc p.layout bin slot x hpop htotal hwidth z.val (some (i,true)) col).trans
      (congrArg col.read (CutCircuit.live_charged p.layout slot bin perm m (fun a => (binCode a).val)
        z.val (perm i a) z.property (some (i,true))))
  have hz := native_live e seed F counts cut occupied p₀ b₀ perm or₀ first q oldSite old₀ portID cell aux rep room
    (fun a => (binCode a).val) a i z' src hcount hf hone fit
  have hr : (old₀ z'.val,i,src) = r := Prod.ext hslot rfl
  exact hr ▸ hz

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSubdivisionGateOrder

/-! # Physical row order of original endpoint copies and inserted equality relays -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity Placement
open scoped Classical

/-- First all cable-side candidates in old ID order, then ports, then the interior relay rectangle. -/
def ordinal {m np extra : ℕ} : Row m np extra ≃ Fin ((m*2+np)+m*extra) :=
  let side := ((Equiv.prodCongr (Equiv.refl (Fin m)) finTwoEquiv.symm).trans finProdFinEquiv)
  (((side.sumCongr (Equiv.refl (Fin np))).trans finSumFinEquiv).sumCongr finProdFinEquiv).trans finSumFinEquiv

/-- Source list in static physical rectangle order. -/
def selected {m np extra : ℕ} (keep : Row m np extra → Bool) : List (Row m np extra) :=
  ((List.finRange ((m*2+np)+m*extra)).filter fun i => keep (ordinal.symm i)).map ordinal.symm

variable {D np extra : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {s : Shape} (old : Rows s N) (portID : P ↪ Fin np)

/-- The publicly ordered nonempty old incidences, prior to encoding their strided copies. -/
noncomputable def oldRows (v : N.Site) : List (Placement.Row N v) :=
  (ordered N old.edge portID v).filter fun r => decide (0 < width N v r)

omit [Fintype P] in
private theorem increasing (v : N.Site) (a b : Placement.Row N v)
    (h : rowID N old.edge portID v a < rowID N old.edge portID v b) :
    ordinal (extra:=extra) (.inl (nameOld old portID v a)) < ordinal (.inl (nameOld old portID v b)) := by
  rcases a with e|p <;> rcases b with f|q
  · change (old.edge e.val).val < (old.edge f.val).val at h
    change (finTwoEquiv.symm (decide (N.src e.val=v))).val+2*(old.edge e.val).val <
      (finTwoEquiv.symm (decide (N.src f.val=v))).val+2*(old.edge f.val).val
    have := (finTwoEquiv.symm (decide (N.src e.val=v))).isLt
    omega
  · change (finTwoEquiv.symm (decide (N.src e.val=v))).val+2*(old.edge e.val).val < s.edges*2+(portID q.val).val
    have := (old.edge e.val).isLt
    have := (finTwoEquiv.symm (decide (N.src e.val=v))).isLt
    omega
  · change s.edges+(portID p.val).val < (old.edge f.val).val at h
    have := (old.edge f.val).isLt
    omega
  · change s.edges+(portID p.val).val < s.edges+(portID q.val).val at h
    change s.edges*2+(portID p.val).val < s.edges*2+(portID q.val).val
    omega

private theorem order_facts (v : N.Site) :
    (ordered N old.edge portID v).Nodup ∧
      (ordered N old.edge portID v).Pairwise (fun a b => rowID N old.edge portID v a < rowID N old.edge portID v b) ∧
      ∀ a : Placement.Row N v, a ∈ ordered N old.edge portID v := by
  let _ := LinearOrder.lift' (rowID N old.edge portID v) (rowID N old.edge portID v).injective
  exact ⟨Finset.sort_nodup ..,(Finset.sortedLT_sort (Finset.univ : Finset (Placement.Row N v))).pairwise,fun a => (Finset.mem_sort _).mpr (Finset.mem_univ a)⟩

/-- The finite source filter on a retained site gives the old endpoints in precisely
the stable sparse ID order used by its intrinsic copy program. -/
theorem selected_old (v : N.Site) (keep : Row s.edges np extra → Bool)
    (correct : ∀ t, keep t = true ↔ ∃ r : Placement.Row N v, 0 < width N v r ∧ .inl (nameOld old portID v r) = t) :
    selected keep = (oldRows old portID v).map (fun r => .inl (nameOld old portID v r)) := by
  let xs := (List.finRange ((s.edges*2+np)+s.edges*extra)).filter fun i => keep (ordinal.symm i)
  let ns := fun r : Placement.Row N v => (Sum.inl (nameOld old portID v r) : Row s.edges np extra)
  let f := ordinal ∘ ns
  obtain ⟨dup,order,all⟩ := order_facts old portID v
  have inject : Function.Injective f := fun _ _ h =>
    (nameOld old portID v).injective (Sum.inl.inj (ordinal.injective h))
  have mem (i) : i ∈ xs ↔ i ∈ (oldRows old portID v).map f := by
    simp only [xs,List.mem_filter,List.mem_finRange,true_and,correct,List.mem_map,oldRows,decide_eq_true_eq,all,true_and]
    constructor
    · rintro ⟨r,live,hr⟩
      exact ⟨r,live,(congrArg ordinal hr).trans (ordinal.apply_symm_apply i)⟩
    · rintro ⟨r,live,hr⟩
      exact ⟨r,live,((ordinal.symm_apply_apply (ns r)).symm.trans (congrArg ordinal.symm hr))⟩
  have perm := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) ((dup.filter _).map inject)).mpr mem
  have first : (List.finRange ((s.edges*2+np)+s.edges*extra)).Pairwise (· ≤ ·) :=
    List.ofFn_id _ ▸ (monotone_id : Monotone (id : Fin ((s.edges*2+np)+s.edges*extra) → _)).sortedLE_ofFn.pairwise
  have last : ((oldRows old portID v).map f).Pairwise (· ≤ ·) :=
    List.Pairwise.map f (fun a b h => (increasing old portID v a b h).le) (order.filter _)
  have he : xs = (oldRows old portID v).map f := perm.eq_of_pairwise' (first.filter _) last
  change xs.map ordinal.symm = _
  rw [he,List.map_map]
  simp only [f,ns,Function.comp_def,Equiv.symm_apply_apply]

/-- A relay's unique marked candidate occupies one row independently of its two hop widths. -/
theorem selected_relay {m : ℕ} (keep : Row m np extra → Bool) (r : Row m np extra)
    (correct : ∀ t, keep t = true ↔ t = r) : selected keep = [r] := by
  let xs := (List.finRange ((m*2+np)+m*extra)).filter fun i => keep (ordinal.symm i)
  have mem (i) : i ∈ xs ↔ i ∈ [ordinal r] := by
    simp only [xs,List.mem_filter,List.mem_finRange,true_and,correct,List.mem_singleton]
    exact ordinal.symm_apply_eq
  have eqn := List.perm_singleton.mp
    ((List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (List.nodup_singleton _)).mpr mem)
  change xs.map ordinal.symm = _
  change xs = [ordinal r] at eqn
  rw [eqn]
  simp

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSubdivisionGatePhysical

/-! # Actual ownership and nine physical scalar fields of each live subdivision command -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0282 (limits)

variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)
local notation3 "G" => N.subdivide route
local notation3 "rows" => old.subdivide route extra fit
variable {x : σ → Bool}
local notation3 "st" => (table oldF newF work extent).eval x
local notation3 "F" => tableFields oldF newF present
variable (prior : N.Site → Site)
variable (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site
  (old.subdivide route extra fit).edge portID x)
variable (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming (N.subdivide route) v < 2^w)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
variable (hw : ∀ v, value (x ∘ work (old.site v)) = (prior v).work)
variable (he : ∀ v, value (x ∘ extent (old.site v)) = (prior v).size)

omit [Fintype σ] in
private theorem ptr {S M n V a t u : ℕ} {T : Type*} {pbits : T → ℕ} (A : Network D T pbits)
    (f : CellAddressCircuit.Fields S M n V a t u σ) (sites : A.Site ↪ Fin S) (edges : A.Edge ↪ Fin M)
    (ports : T ↪ Fin n) (data : Views.EndpointData A f sites edges ports x) (v : A.Site) (z : Incident A v) :
    value (x ∘ f.ptr (Layer.edgeEnd (edges z.val) (decide (A.src z.val=v)))) = (f.sites (sites v)).val := by
  by_cases hs : A.src z.val=v
  · simpa [Layer.edgeEnd,hs] using data.src z.val
  · simpa [Layer.edgeEnd,hs,z.property.resolve_left hs] using data.dst z.val

omit [Fintype P] in
include live shape in
private theorem target (v : N.Site) (e : Incident N v) :
    oldTarget (nameOld old portID v (.inl e)) (long F st (nameOld old portID v (.inl e))) =
      Layer.edgeEnd ((rows).edge (endpoint N route v e).val) (decide ((G).src (endpoint N route v e).val = .inl v)) := by
  apply old_target_eq old route fit v e _ (shape e.val)
  change st (.inl (present (hop (old.edge e.val) (Fin.last extra)))) = true ↔ _
  simpa only [table,Frame.withInput_eval_inl] using live (hop (old.edge e.val) (Fin.last extra))

omit [Fintype P] [Fintype σ] in
include oldData in
private theorem old_ptr (v : N.Site) (r : Placement.Row N v) :
    value (x ∘ oldF.ptr (oldEnd (nameOld old portID v r))) = (oldF.sites (old.site v)).val := by
  cases r with
  | inl e => exact ptr N oldF old.site old.edge portID oldData v e
  | inr p => exact (oldData.attach p.val).trans (congrArg (fun u => (oldF.sites (old.site u)).val) p.property)

private theorem oldViewRead (a : CellAddressCircuit.End s.edges np) :
    value (st ∘ (F).oldView a) = value (fun j => (Views.frame oldF).eval x (.inl a,j)) := by
  simp only [tableFields,table,Function.comp_def,Frame.withInput_eval_inr,parallelFrame_eval_inl]

private theorem newViewRead (a : CellAddressCircuit.End ((extra+1)*s.edges) np) :
    value (st ∘ (F).newView a) = value (fun j => (Views.frame newF).eval x (.inl a,j)) := by
  simp only [tableFields,table,Function.comp_def,Frame.withInput_eval_inr,parallelFrame_eval_inr,parallelFrame_eval_inl]

private theorem newPtrRead (a : CellAddressCircuit.End ((extra+1)*s.edges) np) :
    value (st ∘ (F).newPtr a) = value (x ∘ newF.ptr a) := by
  simp only [tableFields,table,Function.comp_def,Frame.withInput_eval_inl]

set_option maxHeartbeats 800000 in
omit [Fintype P] in
include oldData in
private theorem widthRead (v : N.Site) (r : Placement.Row N v) :
    value (st ∘ widthPins F (nameOld old portID v r)) = Placement.width N v r := by
  cases r with
  | inl e =>
    change value (st ∘ (F).edgeWidth (old.edge e.val)) = N.width e.val
    simpa only [tableFields,table,Frame.withInput_eval_inl,Function.comp_def] using oldData.edge e.val
  | inr p =>
    change value (st ∘ (F).portWidth (portID p.val)) = bits p.val
    simpa only [tableFields,table,Frame.withInput_eval_inl,Function.comp_def] using oldData.port p.val

set_option maxHeartbeats 1800000 in
include oldData newData oldFit newFit live shape hw he in
/-- The circuit's retained command is exactly the original site's sparse copy,
with the true work prefixes and chosen endpoint starts in its immutable local bank. -/
theorem old_command (v : N.Site) (r : Placement.Row N v) :
    Layer.command (values F st (.inl (nameOld old portID v r))) =
      (slice N route v old.edge (rows).edge portID r).record (prior v) := by
  let u := oldEnd (nameOld old portID v r)
  have addr := old_ptr old portID oldF oldData v r
  have workAt := (Layer.prefix_value oldF work x (old.site v) u addr).trans (hw v)
  have extentAt := (Layer.prefix_value oldF extent x (old.site v) u addr).trans (he v)
  have sizes : values F st (.inl (nameOld old portID v r)) .work = (prior v).work ∧
      values F st (.inl (nameOld old portID v r)) .extent = (prior v).size := by
    simpa only [values,tableFields,table,Function.comp_def,Frame.withInput_eval_inr,parallelFrame_eval_inr,
      parallelFrame_eval_inl,u] using And.intro workAt extentAt
  have oldAt : value (st ∘ (F).oldView (oldEnd (nameOld old portID v r))) =
      (slice N route v old.edge (rows).edge portID r).oldStart := by
    rw [oldViewRead]
    cases r with
    | inl e => exact Views.incident_value N oldF old.site old.edge portID oldData oldFit v e
    | inr p => exact Views.attached_value N oldF old.site old.edge portID oldData oldFit v p
  have newAt : value (st ∘ (F).newView (oldTarget (nameOld old portID v r) (long F st (nameOld old portID v r)))) =
      (slice N route v old.edge (rows).edge portID r).newStart := by
    rw [newViewRead]
    cases r with
    | inl e =>
      rw [target old route fit portID oldF newF work extent present live shape v e]
      exact Views.incident_value G newF (rows).site (rows).edge portID newData newFit (.inl v) (endpoint N route v e)
    | inr p => exact Views.attached_value G newF (rows).site (rows).edge portID newData newFit (.inl v) (attached N route v p)
  rw [Layer.command,sizes.1,sizes.2]
  simp only [values,add_zero,widthRead old portID oldF newF work extent present oldData,
    oldAt,newAt,Slice.record]
  rfl

set_option maxHeartbeats 800000 in
omit [Fintype P] in
include newData live shape in
/-- The owner of a retained command is the new directory code of its true retained site. -/
theorem old_owner (v : N.Site) (r : Placement.Row N v) :
    owner F st (.inl (nameOld old portID v r)) = (newF.sites ((rows).site (.inl v))).val := by
  change value (st ∘ (F).newPtr (oldTarget (nameOld old portID v r) (long F st (nameOld old portID v r)))) = _
  rw [newPtrRead]
  cases r with
  | inl z =>
    rw [target old route fit portID oldF newF work extent present live shape v z]
    exact ptr G newF (rows).site (rows).edge portID newData (.inl v) (endpoint N route v z)
  | inr p =>
    exact (newData.attach p.val).trans (congrArg (fun a => (newF.sites ((rows).site (.inl a))).val) p.property)

variable (j : (e : N.Edge) × Fin (route.interior e))
local notation3 "slot" => (Sum.inr (old.edge j.1,j.2.castLE (fit j.1)) : Row s.edges np extra)
omit [Fintype P] in
include newData in
/-- A relay is owned by the destination of its physical predecessor hop. -/
theorem relay_owner : owner F st slot = (newF.sites ((rows).site (.inr j))).val := by
  have ht := relay_left_eq (np := np) old route fit j
  simp only [owner,Sum.elim_inr,ht,tableFields,table,Function.comp_def,Frame.withInput_eval_inl]
  exact ptr G newF (rows).site (rows).edge portID newData (.inr j) (leftHop N route j)

include oldData newData newFit in
/-- Both strided port fields of the emitted relay row are the adjacent hop views.
Its one-copy program has no private prefix and no opaque factor. -/
theorem relay_command : Layer.command (values F st slot) = relayRecord N route (rows).edge portID j := by
  have hl := Views.incident_value G newF (rows).site (rows).edge portID newData newFit (.inr j) (leftHop N route j)
  have hr := Views.incident_value G newF (rows).site (rows).edge portID newData newFit (.inr j) (rightHop N route j)
  have wl : value (st ∘ (F).edgeWidth (old.edge j.1)) = N.width j.1 := by
    simpa only [tableFields,table,Function.comp_def,Frame.withInput_eval_inl] using oldData.edge j.1
  have left : value (st ∘ (F).newView (relayLeft (old.edge j.1) (j.2.castLE (fit j.1)))) =
      wireStart G (rows).edge portID (.inr j) (leftHop N route j) := by
    rw [newViewRead,relay_left_eq (np := np) old route fit j]; exact hl
  have right : value (st ∘ (F).newView (relayRight (old.edge j.1) (j.2.castLE (fit j.1)))) =
      wireStart G (rows).edge portID (.inr j) (rightHop N route j) := by
    rw [newViewRead,relay_right_eq (np := np) old route fit j]; exact hr
  simp only [Layer.command,values,add_zero,zero_add,wl,left,right]
  rfl

private def starts : CellSparse.Record → ℕ × ℕ
  | .equal _ _ l r => (l.base,r.base)
  | _ => (0,0)

include oldData newData oldFit newFit live shape hw he in
/-- Every encoded address at an original site fits its declared word as soon as
the whole installed slab does. No additional per-record range premise is needed. -/
theorem old_room (v : N.Site) (r : Placement.Row N v) (size : (prior v).incoming = incoming N v)
    (fits : (prior v).size + incoming G (.inl v) < 2^w) :
    let arg := values F st (.inl (nameOld old portID v r))
    arg .work+(arg .oldBase+arg .clip) < 2^w ∧ arg .extent+arg .newBase < 2^w := by
  intro arg
  have cmd := old_command old route fit portID oldF newF work extent present prior
    oldData newData oldFit newFit live shape hw he v r
  let sl := slice N route v old.edge (rows).edge portID r
  have bases : (arg .work+(arg .oldBase+arg .clip),arg .extent+arg .newBase) =
      ((prior v).work+sl.oldStart,(prior v).size+sl.newStart) := congrArg starts cmd
  have lim := limits N route v old.edge (rows).edge portID r
  have l : sl.oldStart ≤ (prior v).incoming := size.symm ▸ ((Nat.le_add_right ..).trans lim.1)
  have rr : sl.newStart ≤ incoming G (.inl v) := (Nat.le_add_right ..).trans lim.2
  exact ⟨(congrArg Prod.fst bases).trans_lt (((Nat.add_le_add_left l _).trans (Nat.le_add_right (prior v).size _)).trans_lt fits),
    (congrArg Prod.snd bases).trans_lt ((Nat.add_le_add_left rr _).trans_lt fits)⟩

include oldData newData newFit in
/-- At a relay both published addresses lie inside its actual incidence array. -/
theorem relay_room :
    let arg := values F st slot
    arg .work+(arg .oldBase+arg .clip) < 2^w ∧ arg .extent+arg .newBase < 2^w := by
  intro arg
  have cmd := relay_command old route fit portID oldF newF work extent present oldData newData newFit j
  have l := wireEnd_le G (rows).edge portID (.inr j) (leftHop N route j)
  have r := wireEnd_le G (rows).edge portID (.inr j) (rightHop N route j)
  have bases : (arg .work+(arg .oldBase+arg .clip),arg .extent+arg .newBase) =
      (wireStart G (rows).edge portID (.inr j) (leftHop N route j),
       wireStart G (rows).edge portID (.inr j) (rightHop N route j)) := congrArg starts cmd
  exact ⟨(congrArg Prod.fst bases).trans_lt (((Nat.le_add_right ..).trans l).trans_lt (newFit _)),
    (congrArg Prod.snd bases).trans_lt (((Nat.le_add_right ..).trans r).trans_lt (newFit _))⟩

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkJoint

/-! # Work-width side output of a shared geometric node

The old width words, selected histogram, and saved endpoint pointers are
literal aliases in the joint selected-node frame. The geometric pass runs
once, and its guard and directory remain available for the following node.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening.StaticRows Shortening.PublicSegments
open PackedHistoryCircuit VPVNP.VerifierNetwork
open scoped Classical

variable {D m k V E n np w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A B Old : Type} [Fintype A] [Fintype B] [Fintype Old]

/-- Previous geometry, both previous site widths and the current guessed profile. -/
abbrev WidthInput (Old A : Type) (k V count w : ℕ) :=
  (Fin k × (Old ⊕ (Fin V × Bool × Fin w))) ⊕ (A × Fin count × Fin w)

/-- Geometric result of the normalized saved node in its padded rectangles. -/
abbrev SavedPins (B : Type) (V E w : ℕ) := Fin E ⊕ Raw B V E w w

local notation3 "outV" => siteCapacity e (k*V) n
local notation3 "Pre" => WidthInput Old A k V e.count w
local notation3 "Geo" => SavedPins B outV E w

variable (seed : A ↪ Fin n) (host width : Fin np → ℕ) (fit : siteCapacity e (k*V) n ≤ 2^w)

/-- Read the extents from the child inputs, the actual guess from the current
node, and the endpoint fields from its newly emitted geometric directory. -/
def jointFields : NodeFields (A := A) (k := k) (V := V) (E := E) (n := n) (np := np) (w := w) e B
    (WidthInput Old A k V e.count w ⊕ (SavedPins B (siteCapacity e (k*V) n) E w ⊕ Unit)) where
  child z := .inl (.inl (z.1,.inr (z.2.1,true,z.2.2)))
  guess z := .inl (.inr z)
  saved z := .inr (.inl (.inr (.inr z)))
  host := host
  width := width
  siteFit := fit

variable (geom : Frame ((Fin k × Old) ⊕ (A × Fin e.count × Fin w)) (SavedPins B (siteCapacity e (k*V) n) E w ⊕ Unit))

private noncomputable abbrev shape : Frame Pre (Geo ⊕ Unit) := geom.subst (Frame.initial (Sum.map (fun z => (z.1,Sum.inl z.2)) id))

/-- The selected geometric circuit and its true width emitter, with one
common evaluation of the predecessor and newly saved endpoint pins. -/
noncomputable def jointNode : Frame (WidthInput Old A k V e.count w)
    ((SavedPins B (siteCapacity e (k*V) n) E w ⊕ (Fin (siteCapacity e (k*V) n) × Bool × Fin w)) ⊕ Unit) :=
  Retained.joint (Frame.initial id) (shape e geom) (node e seed (jointFields e host width fit))

theorem jointNode_size : (jointNode e seed host width fit geom).size =
    geom.size + (node e seed (jointFields (Old := Old) (B := B) (E := E) e host width fit)).size := by
  simp [jointNode,Retained.joint_size,shape]

/-- The stored widths are precisely the gate result on the assigned old rows,
current histogram, and selected saved geometry of this same node. -/
theorem jointNode_words (x : Pre → Bool) (i : Fin (siteCapacity e (k*V) n)) (b : Bool) (j : Fin w) :
    (jointNode e seed host width fit geom).eval x (.inl (.inr (i,b,j))) =
      (node e seed (jointFields e host width fit)).eval
        (Sum.elim x ((shape e geom).eval x)) (i,b,j) := by
  have h := Retained.joint_words (Frame.initial id) (shape e geom) (node e seed (jointFields e host width fit)) x (i,b,j)
  have hx : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
  simpa only [jointNode,hx] using h

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryVolume

/-! # Charging the true padded public geometry by its declared sparse row formats -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open CellSparse CellSparse.Packet Packing.BankPacket SiteWords
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0298 (headers_length counts_length)

variable {s C : ℕ} {E I Orig : Type} [Fintype E]

omit [Fintype E] in
/-- The chronological word count is the sum of the fixed body lengths after
removing each source site's own record count. -/
theorem Template.recordSlots_sum (T : Template E I Orig s C) :
    T.recordSlots.length = ∑ i, ((tape (T.format i)).length-1) := by
  simp [Template.recordSlots,List.length_flatMap,←List.ofFn_eq_map,List.sum_ofFn]

/-- Site-tape and raw scalar source columns occur once in the source frame. -/
theorem Template.fields_count (T : Template E I Orig s C) :
    Fintype.card T.Fields = Fintype.card E+s+T.recordSlots.length := by
  have each (i : Fin s) : (tape (T.format i)).length = 1+((tape (T.format i)).length-1) := by simp [tape,Nat.add_comm]
  have summed := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => each i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    mul_one,←Template.recordSlots_sum] at summed
  simp only [Template.Fields,Template.RowPin,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,summed]
  omega

omit [Fintype E] in
/-- Raw source stream arity counts public boxes, fixed record fields and actual
report address vectors. Opaque factor payloads contribute no words. -/
theorem Template.atoms_count (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) :
    T.atoms.length = 3*C+(∑ i, (boxWords (T.boxes i)).length)+T.recordSlots.length+
      ∑ c, T.reportWordCount c := by
  let args : E → ℕ := fun _ => 0
  let fields : Fin s → I → ℕ := fun _ _ => 0
  let D := T.directory baseOwner args fields
  have raw := D.recordPieces_words id
  have records : D.recordRows.length = T.recordSlots.length := by
    rw [← raw,List.length_map]
    exact T.recordSlots_length id args fields
  have boxes : D.boxRows.length = ∑ i, (boxWords (T.boxes i)).length := by
    simp only [Directory.boxRows,siteRows_length,D,Template.directory,←List.ofFn_eq_map,List.sum_ofFn]
  have reports : D.reportRows.length = ∑ c, T.reportWordCount c := by
    simp only [Directory.reportRows,cellRows,siteRows_length,←List.ofFn_eq_map,List.sum_ofFn]
    exact Finset.sum_congr rfl fun c _ => (T.reportWordCount_eq baseOwner args fields c).symm
  have eqn : D.words.length = T.atoms.length := T.wordCapacity baseOwner args fields
  simp only [Directory.words,List.length_append,headers_length,counts_length,boxes,records,reports] at eqn
  omega

/-- Expanded public volume in the exact true input shapes. The formula can be
applied before site assignments are known, including inactive sparse row slots. -/
theorem Template.publicVolume_fields (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) :
    T.publicVolume = 1+2*s+9*C+3*T.recordSlots.length+Fintype.card E+
      (∑ i, (T.boxes i).length)+(∑ i, (boxWords (T.boxes i)).length)+(∑ c, T.reportWordCount c)+
      ∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes := by
  rw [Template.publicVolume,T.atoms_count baseOwner,T.chunkLabels_length,T.fields_count]
  simp only [List.length_flatMap,←List.ofFn_eq_map,List.sum_ofFn]
  omega

/-- A bounded number of expression nodes per scalar gives a pure sparse
shape estimate suitable for the physical time envelope. -/
theorem Template.publicVolume_le (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) (nodes : ℕ)
    (fields : ∀ z : T.RowPin, (tape (T.format z.1))[z.2].nodes ≤ nodes) :
    T.publicVolume ≤ 1+2*s+9*C+3*T.recordSlots.length+Fintype.card E+
      (∑ i, (T.boxes i).length)+(∑ i, (boxWords (T.boxes i)).length)+(∑ c, T.reportWordCount c)+
      (s+T.recordSlots.length)*nodes := by
  rw [T.publicVolume_fields baseOwner]
  apply Nat.add_le_add_left
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => fields i)
  have card : Fintype.card T.RowPin = s+T.recordSlots.length := by
    have eqn := T.fields_count
    simp only [Template.Fields,Fintype.card_sum] at eqn
    omega
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,card] using h

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSeedSelectedCaps

/-!
# The two final cell thresholds for the actual initialized grid

The numeric bounds already include the full native birth table and the
length of its opaque bit payload. They apply simultaneously to every
processor count in the allowed range and every chosen initial cover level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter

/-- Both final thresholds and the input threshold with the published base
budgets substituted. The integral one-plus local-record counts are what
the geometric record recurrence propagates. -/
theorem eventually_seed_actual_caps {α τ : ℝ} (hα : 0 < α) (hα' : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) {fan C : ℕ} (hfan : 1 ≤ fan) (hc : 1 ≤ C)
    (fanGrowth : τ*Real.logb 2 fan ≤ α) (growth : τ*Real.logb 2 C ≤ α/10)
    (q headerFactor : ℕ) [NeZero q] :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ depth, depth+1 = initialDepth (Fin q) r n →
      let degree := Fintype.card (Direction q)
      let H := seedChannelWidth n r q depth
      let cap := seedBoxCapacity n r q depth degree
      let dB := seedDescriptionWidth n r q depth (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n α
      let T := epochs τ n
      let B := baseMass degree cap H b dB
      5*b*(C^T*seedPublicBase degree) ≤ width n (1/100) ∧
        7*(C^T*B) ≤ width n (1/5) ∧ B ≤ width n (1/5) := by
  let deg := Fintype.card (Direction q)
  let A := seedPublicBase deg + 12 + 810489*(11+2*deg)+(2*deg+1)+1
  obtain ⟨ω,hω,h⟩ := eventually_seed_sewn_caps hα hα' hτ ht hfan hc fanGrowth growth q deg headerFactor A
  refine ⟨ω,hω,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n hn hn1
  intro r hr hm depth hd degree H cap dB b T B
  have hpos : 0 < b := by
    change 1 ≤ ⌊(n:ℝ)^α⌋₊
    exact Nat.le_floor (by simpa using (Real.one_le_rpow (by exact_mod_cast hn1) hα.le))
  obtain ⟨hp,he⟩ := baseMass_scale n r q depth degree b dB hpos
  exact hn r hr hm depth hd _ _ hp he

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end
