module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0384
public import OAI.Computability.BorderVNP.PlaneProof.S0363
public import OAI.Computability.BorderVNP.PlaneProof.S0388
public import OAI.Computability.BorderVNP.PlaneProof.S0357
public import OAI.Computability.BorderVNP.PlaneProof.S0364
public import OAI.Computability.BorderVNP.PlaneProof.S0372
public import OAI.Computability.BorderVNP.PlaneProof.S0325
public import OAI.Computability.BorderVNP.PlaneProof.S0387
public import OAI.Computability.BorderVNP.PlaneProof.S0321
public import OAI.Computability.BorderVNP.PlaneProof.S0386
public import OAI.Computability.BorderVNP.PlaneProof.S0380
public import OAI.Computability.BorderVNP.PlaneProof.S0389
public import OAI.Computability.BorderVNP.PlaneProof.S0343
public import OAI.Computability.BorderVNP.PlaneProof.S0083
public import OAI.Computability.BorderVNP.PlaneProof.S0322

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedBankFullProgramFields

/-! # Full stored program size on the original normalized history

The full prior charges each one-copy table and its resolved sweeps. Its tile
budget starts from the stored bottom programs and is independent of the smaller
budget for public row words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening
open scoped Classical

/-- Full stored one-copy program and the separately charged expanded work at
each physical site. -/
def Site.Programs.fullFields {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    (pr : Site.Programs N) : Epoch.Round.RecordData N :=
  ⟨fun v => (pr v).program.staticNodes,fun v => (pr v).program.expandedLoad⟩

/-- Stored one-copy table and separately charged expanded work fit the corresponding record fields
on every tested region, in either mode. -/
theorem fullRecords_le {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (pr : Site.Programs N) (data : Epoch.Round.RecordData N) (ex : Bool)
    (hold : ∀ v, (pr v).program.staticNodes ≤ data.prior v ∧ (pr v).program.expandedLoad ≤ data.payload v)
    (test : N.Site → Prop) :
    localRecords N ex pr.fullFields.prior pr.fullFields.payload test ≤ localRecords N ex data.prior data.payload test := by
  unfold localRecords
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro v _
  by_cases h : test v
  · have hv := hold v
    cases ex <;> simp only [h,ite_true,boxCost,recordCost,Bool.false_eq_true,ite_false,Nat.add_zero,
      Site.Programs.fullFields] <;> omega
  · simp [h]

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Epoch.Round
open scoped Classical

variable {D m k d d' : ℕ} [NeZero D] {I P K Bin : Type} [Fintype P] [Fintype I] [Fintype Bin] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
    (q : s.Index e) (old : ∀ j, Site.Programs (child j).pack.layout) (data : ∀ j, RecordData (child j).pack.layout)
    {ns ne np : ℕ} (sites : (s.result e q).pack.layout.Site ↪ Fin ns) (edges : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (ports : Fin k × P ↪ Fin np) (seeds : ((I → Deck (d'+1)) × Bin) → ℕ) (number : e.Entry → ℕ)

/-- All stored factor rows, emitted guard records and one-copy sweep entries of
an attained stage fit its full prior. -/
theorem privatePrograms_static_le (hold : ∀ j v, (old j v).program.staticNodes ≤ (data j).prior v)
    (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old sites edges ports seeds number v).program.staticNodes ≤ (s.bankRecordData e q data).prior v := by
  let previous := fun u : s.input.layout.Site => (old u.1 u.2).program
  let oldID := CutCircuit.denseRows (raw child).layout s.slot
  let cuts := fun u => Layer.orderedCuts s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges
  have h := roundSites_charged e s.input s.label s.perm s.orient (0,false) q seeds number sites edges ports previous cuts
    (fun u => (data u.1).prior u.2) (fun u => (previous u).expandedLoad)
    (fun u => (old u.1 u.2).size.trans (s.input_incoming u.1 u.2).symm) (fun u => ⟨hold u.1 u.2,le_rfl⟩)
    (cuts_length_of_perm e s.input s.label s.perm s.orient (0,false) q seeds edges ports cuts oldID
      (fun u => Layer.ordered_perm s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges)) v
  rcases v with oldV | fresh <;> exact h.1

end PackedHistoryCircuit.Normalized.Stage

namespace PackedHistoryCircuit.Normalized.Program

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0376 (nested_bankRelation)

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited InheritedBank Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D m k rounds : ℕ} [NeZero D] {I P K : Type} [Fintype P] [Fintype I] [Field K] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- Full stored programs at retained and fresh sites are dominated pointwise by the
full one-copy prior on the original selected normalized histogram. -/
theorem replayPrivatePrograms_static_le (n : ℕ) (hn : n ≤ rounds) (flat : Fin (k^n) → A 0)
    (data : ∀ i, RecordData (view 0 (flat i)).pack.layout) (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, (pr i v).program.staticNodes ≤ (data i).prior v) (q : F.FlatHist n hn flat) :
    let start := nestedPrivatePrograms (fun x => (view 0 x).pack) n flat pr
    let current := F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat) start q
    let fields := F.replayBankRecords store n hn flat data q
    ∀ v, (current v).program.staticNodes ≤ fields.prior v := by
  let R := fun (_ : ℕ) (s : Site) (p _ : ℕ) => s.staticNodes ≤ p
  exact F.replayPrivatePrograms_bankRelation store rows number R
    (fun i c q old fields h => (F.stage i c).privatePrograms_static_le e q old fields (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number h) n hn flat data _
    (nested_bankRelation (view := view) (R 0) n flat data pr base) q

/-- The same flattened private program satisfies the descriptor and expanded budgets
on its genuine final route, from its full stored program and its separate expanded load. -/
theorem flatPrivatePrograms_fullRecords {dst : ℕ} {L W X : ℝ} {H : ℕ} (C : Fin rounds → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (flat : Fin (k^rounds) → A 0) (data : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, (pr i v).program.staticNodes ≤ (data i).prior v ∧ (pr i v).program.expandedLoad ≤ (data i).payload v)
    (old : ∀ i, RecordsWithin (view 0 (flat i)) (data i) ex T) (q : F.Hist flat)
    (out : SiteOutput (F.terminal flat q) dst L W X H) (tile) :
    let N := (flattenPack rounds (F.terminal flat q).pack).layout
    let current := F.flatPrivatePrograms store rows number flat pr q
    1+localRecords N ex current.fullFields.prior current.fullFields.payload
      (fun v => reduceMove dst (out.routes.flatten.origin v) = tile) ≤ (1+H)*(1+∑ i, loadMultiplier e*C i*k)^rounds*T := by
  let current := F.flatPrivatePrograms store rows number flat pr q
  let p := F.terminal flat q
  let N := (flattenPack rounds p.pack).layout
  let fields := F.replayBankRecords store rounds le_rfl flat data q
  let test (v : N.Site) := reduceMove dst (out.routes.flatten.origin v) = tile
  have fit : ∀ v, (current v).program.staticNodes ≤ fields.prior v :=
    F.replayPrivatePrograms_static_le store rows number rounds le_rfl flat data pr (fun i v => (base i v).1) q
  have expanded : ∀ v, (current v).program.expandedLoad ≤ fields.payload v :=
    F.replayPrivatePrograms_expanded_le store rows number rounds le_rfl flat data pr (fun i v => (base i v).2) q
  let flatFields : RecordData N := ⟨fields.prior,fields.payload⟩
  have pub := fullRecords_le N current flatFields ex (fun v => ⟨fit v,expanded v⟩) test
  have history := F.replayBankRecords_bound store C cert ex T hT rounds le_rfl flat data old q
  have rounded := flat_output_record_bound p out fields ex (Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide) _) _) hT) history tile
  exact (Nat.add_le_add_left pub 1).trans (rounded.trans_eq (by ring))


end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalEnrichedInstalledTags

/-! # Birth observations on the actual enriched epoch's installed child directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Programs

open Crossing Diagonal.CellEntries
open PackedHistoryCircuit.Normalized.EnrichedOuter

variable {D ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Param Gadget : Type*}
  (N : Network D P bits) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
  (s : Site.Programs N) (tags : N.Tables (Entry Param Gadget))
  (num : Gadget ↪ ℕ) (pred : N.Site → (ℕ → Bool) → Prop)

/-- Only the occupied numeric addresses determine the private observation fiber. -/
theorem TagModels.renumber {nf nq : ℕ} (model : TagModels N edge port s tags num pred)
    (next : N.Edge ↪ Fin nf) (ports : P ↪ Fin nq) (cap : nf=ne) (pcap : nq=np)
    (hc : ∀ z, (next z).val = (edge z).val) (hp : ∀ z, (ports z).val = (port z).val) :
    TagModels N next ports s tags num pred := by
  subst nf; subst nq
  obtain rfl : next = edge := DFunLike.ext _ _ fun z => Fin.ext (hc z)
  obtain rfl : ports = port := DFunLike.ext _ _ fun z => Fin.ext (hp z)
  exact model

/-- The finite enumeration at the parent and the inner zero-level enumeration
give the same ordered input and private predicate on all birth words. -/
theorem TagModels.changePrivate {D ne np : ℕ} {P : Type} {bits : P → ℕ} {Param Gadget : Type*}
    (f g : Fintype P) (N : Network D P bits) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (progs : @Site.Programs D P f bits N) (tags : N.Tables (Entry Param Gadget))
    (num : Gadget ↪ ℕ) (pred : N.Site → (ℕ → Bool) → Prop)
    (model : @TagModels D ne np P f bits Param Gadget N edge port progs tags num pred) :
    @TagModels D ne np P g bits Param Gadget N edge port (changePrivateInstance N progs) tags num pred := by
  obtain rfl : g = f := Subsingleton.elim _ _
  exact model

end Packing.Inherited.Site.Programs

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Diagonal.ExternalSew Diagonal.CellEntries Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Site.Programs PublicCapacity
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0277 (sameStorage)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

private theorem tags_same {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Team Param Gadget : Type}
    [Fintype Team] [Fintype Param] {exp : ℕ} {sh : Shape} {np : ℕ} {N Q : Network D P bits}
    (h : N = Q) (rows : Rows sh N) (port : P ↪ Fin np) (s : Site.Programs N)
    (t : Tracked Team Param Gadget exp N) (num : Gadget ↪ ℕ) (p : N.Site → (ℕ → Bool) → Prop)
    (model : TagModels N rows.edge port s t.tags num p) :
    TagModels Q (RowTrace.sameRows h rows).edge port (samePrivatePrograms h s) ((sameStorage h).tracked t).tags
      num (carryPred (Retains.ofEq h).site p) := by
  subst Q
  have eqn : carryPred (Retains.ofEq (rfl : N=N)).site p = p := by
    funext v b
    exact propext (carryPred_old (Retains.ofEq (rfl : N=N)).site p v b)
  rw [eqn]
  intro v z x
  exact model v _ _

universe u
variable {D m start T exp : ℕ} [NeZero D] {K P Team Param Gadget : Type} [Field K] [Fintype P]
    [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, State S start P bits shape W t → Prop} {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T}
    {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows) {oldCap newCap : ℕ}
    (oldPort : Port (fan S) P t ↪ Fin oldCap) (nextPort : Port (fan S) P (t+1) ↪ Fin newCap)
    (fieldRows : E.FieldRows rows oldPort nextPort)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)
    (num : Gadget ↪ ℕ) (tag : ∀ j, Tracked Team Param Gadget exp (c j).val.pack.layout)
    (pred : ∀ j, (c j).val.pack.layout.Site → (ℕ → Bool) → Prop)
    (prior : ∀ j, TagModels (c j).val.pack.layout (c j).val.rows.edge oldPort (old j) (tag j).tags num (pred j))

include prior in
/-- Each installed inner leaf has the same conditioned original private fiber at
its retained host, on the exact edge rows and sorted port pins of the attained run. -/
theorem installedPrivatePrograms_tagModels (i : Fin (fan S)) :
    let run := E.run c
    TagModels (E.view 0 (run.flat i)).pack.layout (fieldRows.layout.edges 0 (run.flat i)) (rows.ports 0)
      (E.installedPrivatePrograms rows c old i) (EnrichedSiteReplay.installed run i (tag i)).tags num
      (carryPred (enrichedInstalledHosts run.flat run.initialSites run.originalPack i).site (pred i)) := by
  intro run
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let progs := samePrivatePrograms orig (old i)
  let f₀ := portFintype (k:=fan S) (P:=P) (b:=t)
  let f₁ := portFintype (k:=S.fanIn) (P:=Port (fan S) P t) (b:=0)
  let port₀ : Port (fan S) P t ↪ Fin (rows.nPort 0) := rows.ports 0
  let moved := (sameStorage orig).tracked (tag i)
  let pr := carryPred (Retains.ofEq orig).site (pred i)
  let r := a.routes.routes S.radius
  let sub := Subdivision.subdividePrivatePrograms a.pack.layout r raw.edge new.edge (rows.ports 0)
    (changePrivateInstance _ progs)
  have base := TagModels.renumber (c i).val.pack.layout (c i).val.rows.edge oldPort (old i) (tag i).tags num (pred i)
    (prior i) (c i).val.rows.edge port₀ rfl fieldRows.inputPortCap (fun _ => rfl) fieldRows.inputPorts
  have ho := tags_same orig (c i).val.rows port₀ (old i) (tag i) num (pred i) base
  have changed := TagModels.changePrivate f₀ f₁ a.pack.layout raw.edge port₀ progs moved.tags num pr ho
  have hs := Subdivision.subdivide_tagModels a.pack.layout r raw.edge new.edge (rows.ports 0)
    (changePrivateInstance _ progs) moved.tags num pr changed
  have hsave := tags_same saved new (rows.ports 0) sub (moved.subdivide r) num
    (carryPred (Retains.subdivide a.pack.layout r).site pr) hs
  have names : carryPred (Retains.ofEq saved).site (carryPred (Retains.subdivide a.pack.layout r).site pr) =
      carryPred (enrichedInstalledHosts run.flat run.initialSites run.originalPack i).site (pred i) := by
    let f := (Retains.ofEq orig).site
    let g := (Retains.subdivide a.pack.layout r).site
    let h := (Retains.ofEq saved).site
    exact (carryPred_trans g h (carryPred f (pred i))).trans (carryPred_trans f (g.trans h) (pred i))
  rw [names] at hsave
  exact TagModels.renumber _ (E.installedFieldRows c i).edge (rows.ports 0) (E.installedPrivatePrograms rows c old i)
    (EnrichedSiteReplay.installed run i (tag i)).tags num _ hsave _ _ (fieldRows.inputCap c) rfl
    (fieldRows.inputRows c i) (fun _ => rfl)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFinalCellRetainedRows

/-! # The complete cell guard on the retained sites in their native row order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0243 (combine append_groups)

private theorem combine_some {α : Type*} (a b : Option (List α)) (out : List α) :
    combine a b = some out ↔ ∃ x y, a=some x ∧ b=some y ∧ x++y=out := by
  cases a <;> cases b <;> simp [combine]

/-- Every successful merged guard splits into the actual checked observations
of each site, in the order of the padded, stably sorted physical rows. -/
theorem Directory.flatMap_guarded_iff {V : Type*} (sites : List V) (distinct : sites.Nodup)
    (boxes : List (List Factor)) (rows : V → List Record) (bank : ℕ → Bool) (out : List (Bool × Option ℕ)) :
    (⟨boxes,sites.flatMap rows,[]⟩ : Directory).guardedObservations bank = some out ↔
      ∃ chunks : V → List (Bool × Option ℕ), (∀ v∈sites,
        (⟨boxes,rows v,[]⟩ : Directory).guardedObservations bank=some (chunks v)) ∧ sites.flatMap chunks=out := by
  induction sites generalizing out with
  | nil =>
    simp [Directory.guardedObservations,Directory.observations,Directory.occurrences]
  | cons v vs ih =>
    have fresh := List.nodup_cons.mp distinct
    rw [List.flatMap_cons,append_groups,combine_some]
    constructor
    · rintro ⟨x,y,head,tail,rfl⟩
      obtain ⟨chunks,each,rfl⟩ := (ih fresh.2 y).mp tail
      let all := Function.update chunks v x
      have outside (u : V) (hu : u∈vs) : all u=chunks u := Function.update_of_ne (show u≠v from fun eq => fresh.1 (eq ▸ hu)) ..
      refine ⟨all,?_,?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with eq | belongs
        · subst u; simpa only [all,Function.update_self] using head
        · rw [outside u belongs]; exact each u belongs
      · rw [List.flatMap_cons,show all v=x from Function.update_self ..]
        exact congrArg (x++·) (List.flatMap_congr outside)
    · rintro ⟨all,each,rfl⟩
      exact ⟨all v,vs.flatMap all,each _ List.mem_cons_self,
        (ih fresh.2 _).mpr ⟨all,fun u hu => each u (.tail _ hu),rfl⟩,rfl⟩

end CellSparse

namespace Packing.Inherited.FinalCell

open Crossing CellAddresses CellSparse BankBoxOrdinal
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0364 (firstBox_span)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0332 (off)

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits' : P → ℕ}
variable (N : Network D P bits') (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
variable (portID : P ↪ Fin np) (state : Site.Programs N) (owner : Fin ns → ℕ)
private abbrev program := fun v : N.Site => (state v).program
private abbrev sizes := fun v : N.Site => (state v).program.size

/-- From the actual checked compact directory recover each live site's intrinsic
work and observation list. Conversely these birth witnesses with exactly their
forced work and incoming lanes reconstruct the whole checked list, including
sites with zero observations. -/
theorem guarded_birth_iff (c : ℕ) (reports : List (List ℕ)) (ho : ∀ v, owner (siteID v)=cell v)
    (birthLocal : ∀ v, (state v).birth.Local) (schema : ∀ v, (state v).program.Schema)
    (relative : ∀ v, (state v).program.RelativeBoxes) (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c (sizes N state)) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (out : List (Bool × Option ℕ)) :
    let live := sites siteID owner c
    let mem := lookup (bank N cell c (sizes N state) g a x)
    (directory owner N cell siteID edgeID portID (program N state) c reports).guardedObservations mem = some out ↔
      ∃ chunks : N.Site → List (Bool × Option ℕ), live.flatMap chunks=out ∧
        ∀ v (hv : v∈live), let vv : {v : N.Site // cell v=c} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
          let L := state v
          let inputs := Placement.canonical N cell c edgeID portID vv g x ∘ Fin.cast L.size
          ∃ orig : Fin L.birth.work → Bool, L.birth.observe (bits orig (L.retention.readInput inputs)) = some (chunks v) ∧
            siteWords N cell c siteID (sizes N state) a vv = Fin.append (L.retention.complete inputs orig) inputs := by
  intro live mem
  let progs := program N state
  let merged := live.flatMap fun u => (progs u).boxes
  let first := firstBox siteID owner progs
  let rs := fun v => (progs v).placedRows (off N cell siteID progs v) (first v) ++ binding N cell siteID edgeID portID progs v
  change (⟨merged,live.flatMap rs,[]⟩ : Directory).guardedObservations mem=some out ↔ _
  rw [Directory.flatMap_guarded_iff live (sites_nodup siteID owner c)]
  have one (v : N.Site) (hv : v∈live) (chunk : List (Bool × Option ℕ)) :
      let vv : {v : N.Site // cell v=c} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
      let L := state v
      let inputs := Placement.canonical N cell c edgeID portID vv g x ∘ Fin.cast L.size
      (⟨merged,rs v,[]⟩ : Directory).guardedObservations mem = some chunk ↔
        ∃ orig : Fin L.birth.work → Bool, L.birth.observe (bits orig (L.retention.readInput inputs)) = some chunk ∧
          siteWords N cell c siteID (sizes N state) a vv = Fin.append (L.retention.complete inputs orig) inputs := by
    have same := (ho v).symm.trans (site_owner siteID owner hv)
    subst c
    exact Placement.checked_site_birth_iff N cell (cell v) siteID edgeID portID state g a x merged first ⟨v,rfl⟩
      (birthLocal v) (schema v) (firstBox_span N (cell v) siteID owner progs hv) (box_get siteID owner progs hv) (relative v) chunk
  constructor
  · rintro ⟨chunks,each,flat⟩
    exact ⟨chunks,flat,fun v hv => (one v hv _).mp (each v hv)⟩
  · rintro ⟨chunks,flat,each⟩
    exact ⟨chunks,fun v hv => (one v hv _).mpr (each v hv),flat⟩

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalInnerTagModels

/-! # All pointwise sparse observations on the selected normalized inner history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Programs

open Crossing Diagonal.ExternalSew

/-- In a parallel disjoint union, retaining an original private predicate reads only
the matching child, even when different copies have equal public descriptions. -/
theorem carryPred_parallel {D k : ℕ} {P : Type} {bits : P → ℕ}
    {N M : Fin k → Network D P bits} (r : ∀ j, Retains (N j) (M j))
    (pred : ((j : Fin k) × (N j).Site) → (ℕ → Bool) → Prop) :
    @carryPred ((j : Fin k) × (N j).Site) ((j : Fin k) × (M j).Site) (Retains.parallel r).site pred =
      fun (v : (j : Fin k) × (M j).Site) b => @carryPred (N v.1).Site (M v.1).Site
        (r v.1).site (fun u => pred ⟨v.1,u⟩) v.2 b := by
  funext v b
  obtain ⟨j,v⟩ := v
  apply propext
  constructor
  · intro h u eq
    exact h ⟨j,u⟩ (congrArg (Sigma.mk j) eq)
  · rintro h ⟨i,u⟩ eq
    change (⟨i,(r i).site u⟩ : (a : Fin k) × (M a).Site) = ⟨j,v⟩ at eq
    obtain rfl : i = j := congrArg Sigma.fst eq
    exact h u (eq_of_heq (Sigma.mk.inj eq).2)

end Packing.Inherited.Site.Programs

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Adaptive Packing Packing.Inherited Epoch.Round
open Diagonal.CellEntries Diagonal.ExternalSew Site.Programs
open scoped Classical
attribute [local instance] portFintype

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable {D m k b exp : ℕ} [NeZero D] {K I P E Team Param Gadget : Type}
    [Field K] [Field E] [Fintype I] [Fintype P] [Fintype Team] [Fintype Param]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e : PaidIdentity K D m} (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows)
    (layout : F.SiteModelRows store rows) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)

local notation3 "leaf₀" => (fun a => (view 0 a).pack)
local notation3 "net₀" => (fun n a => (view n a).pack.layout)
local notation3 "move₀" => DenseReplay.move (Team := Team) (Param := Param) (exp := exp) F y hy pos (namesStorage F store)

/-- Replaying any height of the real public histogram tree preserves the sparse
observation fiber for every locally assigned input and every original private choice. -/
theorem joined_replay_tagModels (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (input : ∀ i, Tracked Team Param Gadget exp (view 0 (flat i)).pack.layout)
    (pred : ∀ i, (view 0 (flat i)).pack.layout.Site → (ℕ → Bool) → Prop)
    (models : ∀ i, TagModels (view 0 (flat i)).pack.layout (layout.edges 0 (flat i)) (rows.ports 0)
      (initial i) (input i).tags num (pred i))
    (q : (F.system.histories n hn (leavesEquiv k _ n flat)).Index) :
    let a := leavesEquiv k _ n flat
    let state := RowTrace.state F.system n hn a q
    let tracked := Replay.publicReplay F.system net₀ move₀ n hn a (Replay.flatInputs (net₀ 0) n flat input) q
    TagModels (view n state).pack.layout (layout.edges n state) (rows.ports n)
      (F.replayPrivatePrograms store rows (num ∘ pos) n hn a (nestedPrivatePrograms leaf₀ n flat initial) q)
      (@Tracked.tags _ _ _ _ _ _ (Replay.batchFinite k Team n) _ _ _ tracked) num
      (carryPred (normalizedAncestry F (namesStorage F store) n hn a q).site
        (fun v => let u := originalNames leaf₀ n flat v; pred u.1 u.2)) := by
  induction n with
  | zero =>
    intro a state tracked v
    apply (models 0 v).congrPred
    intro g
    exact (carryPred_old (Function.Embedding.refl _) (pred 0) v (extendWork g)).symm
  | succ n ih =>
    intro a state tracked
    let hj := Nat.lt_of_succ_le hn
    let index : Fin b := ⟨n,hj⟩
    let sub (j : Fin k) (l : Fin (k^n)) := flat (copyIndex k n (j,l))
    let c (j : Fin k) := RowTrace.state F.system n hj.le (a j) (q.1 j)
    let childTags (j : Fin k) := Replay.publicReplay F.system net₀ move₀ n hj.le (a j)
      (Replay.flatInputs (net₀ 0) n (sub j) (fun l => input (copyIndex k n (j,l)))) (q.1 j)
    let bank := nestedPrivatePrograms leaf₀ (n+1) flat initial
    let old (j : Fin k) := F.replayPrivatePrograms store rows (num ∘ pos) n hj.le (a j)
      (subInitial (view := view) n a bank j) (q.1 j)
    let host (j : Fin k) := normalizedAncestry F (namesStorage F store) n hj.le (a j) (q.1 j)
    let choices (v : (parallelLeaves leaf₀ (n+1) a).layout.Site) :=
      let u := originalNames leaf₀ (n+1) flat v
      pred u.1 u.2
    let tests (j : Fin k) := carryPred (host j).site (fun u => choices ⟨j,u⟩)
    have each (j : Fin k) : TagModels (view n (c j)).pack.layout (layout.edges n (c j)) (rows.ports n)
        (old j) (@Tracked.tags _ _ _ _ _ _ (Replay.batchFinite k Team n) _ _ _ (childTags j)) num (tests j) := by
      dsimp only [old]
      rw [subInitial_nested]
      exact ih hj.le (sub j) (fun l => initial (copyIndex k n (j,l))) (fun l => input (copyIndex k n (j,l)))
        (fun l => pred (copyIndex k n (j,l))) (fun l => models (copyIndex k n (j,l))) (q.1 j)
    have step := F.savePrivatePrograms_tagModels store rows layout y hy pos num index c q.2 childTags old tests each
    have lifted : (fun v : (raw (fun j => view n (c j))).layout.Site => tests v.1 v.2) =
        carryPred (Retains.parallel host).site choices := (carryPred_parallel host choices).symm
    let nextHost := ((normalizedStage e (F.stage index c) q.2).trans
      (Retains.store (namesStorage F store index c q.2))).site
    have composed := (congrArg (carryPred nextHost) lifted).trans
      (carryPred_trans (Retains.parallel host).site nextHost choices)
    intro v
    exact (step v).congrPred fun g => Iff.of_eq (congrFun (congrFun composed v) (extendWork g))

/-- All normalized inner updates, followed by the actual flattening of copy and port
rows, preserve the prescribed work at every original site and the pre-specialization
scalar counts of each realized sparse report. -/
theorem flatPrivatePrograms_tagModels (flat : Fin (k^b) → A 0)
    (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (input : ∀ i, Tracked Team Param Gadget exp (view 0 (flat i)).pack.layout)
    (pred : ∀ i, (view 0 (flat i)).pack.layout.Site → (ℕ → Bool) → Prop)
    (models : ∀ i, TagModels (view 0 (flat i)).pack.layout (layout.edges 0 (flat i)) (rows.ports 0)
      (initial i) (input i).tags num (pred i)) (q : F.Hist flat) :
    let state := RowTrace.state F.system b le_rfl (leavesEquiv k _ b flat) q
    let tracked := Replay.publicFlat F.system net₀ move₀ b le_rfl flat input q
    TagModels (flattenPack b (F.terminal flat q).pack).layout (layout.edges b state) (Flat.portRows b (rows.ports b))
      (F.flatPrivatePrograms store rows (num ∘ pos) flat initial q) tracked.tags num
      (carryPred (normalizedHosts F (namesStorage F store) flat q).site (fun v => pred v.1 v.2)) := by
  intro state tracked
  let a := leavesEquiv k _ b flat
  let prior := F.replayPrivatePrograms store rows (num ∘ pos) b le_rfl a
    (nestedPrivatePrograms leaf₀ b flat initial) q
  let tags := Replay.publicReplay F.system net₀ move₀ b le_rfl a (Replay.flatInputs (net₀ 0) b flat input) q
  let p : Pack D (Port k P b) (width bits k b) (Entry Param Gadget) :=
    ⟨(view b state).pack.layout,@Tracked.tags _ _ _ _ _ _ (Replay.batchFinite k Team b) _ _ _ tags⟩
  let choices := fun v : (parallelPacks fun i => leaf₀ (flat i)).layout.Site => pred v.1 v.2
  have model := F.joined_replay_tagModels store rows layout y hy pos num b le_rfl flat initial input pred models q
  have h := TagModels.flatten b p (layout.edges b state) (rows.ports b) prior num
    (carryPred (normalizedAncestry F (namesStorage F store) b le_rfl a q).site
      (choices ∘ originalNames leaf₀ b flat)) model
  have eq := carryPred_normalizedHosts F (namesStorage F store) flat q choices
  intro v
  exact (h v).congrPred fun g => Iff.of_eq (congrFun (congrFun eq v) (extendWork g))

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSignedSeedGuards

/-! # Guard conditions at the actual original signed verifier banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))
    {K : Type*} [Field K] {b : ℕ} (e : PaidIdentity K D b)

/-- Equality of the finite deck positions used in the prewired batch's physical bank. -/
noncomputable local instance seedGuardDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation3 "V₀" => GridHosts.tileCount q depth
local notation3 "width₀" => fun _ : Fin V₀ => GridHosts.inputBlockWidth r n q depth
local notation3 "lane₀" => GridHosts.wiredLane G V₀ Fintype.card_pos
local notation3 "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation3 "S₀" => seedSiteCapacity n r q depth
local notation3 "K₀" => seedBoxCapacity n r q depth (Fintype.card (Direction q))
local notation3 "rules₀" => fun v => W.routedRules position (sidecarReport code) (Subtype.val v)

/-- The actual sparse original-site program is local and has only relative
box operands; the finite addresses in the cell can therefore be relocated. -/
theorem seedBorn_guard (copies : ℕ) :
    let a := W.seedBorn position code siteID edgeID portID channelID groupID c copies
    a.Local ∧ a.RelativeBoxes := by
  intro a
  constructor
  · exact born_local (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
      (W.seedLane_aligned position) siteID edgeID portID channelID groupID c rules₀ (3*S₀) S₀ copies
      (W.seed_stride_le position c) (W.seedSlab position code siteID edgeID portID c).reportFits
  · exact born_relative (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
      (W.seedLane_aligned position) siteID edgeID portID channelID groupID c rules₀ copies (3*S₀) S₀

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnBirthGuards

/-! # Guard invariants after replay and the final exterior incidence stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Crossing Cover BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m start T : ℕ} [NeZero D] {F : Type} [Field F] {P : Type} [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity F D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ t ht, (M t ht).F.SiteRows) (number : e.Entry → ℕ)
    (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)
    (q : (packHistory bottom M.epoch T).Index)

omit [NeZero D] in
private theorem fresh_relative (p : Site) (h : FreshBoxes e number p) : p.RelativeBoxes := by
  intro fs mem f hf off
  rcases h with empty | ⟨a,v,eq⟩
  · simp [empty] at mem
  · rw [eq] at mem
    obtain rfl := List.mem_singleton.mp mem
    obtain rfl := List.mem_singleton.mp hf
    rfl

/-- Sparse boxes, guard locality, sign and row schema hold at each true
retained, paid and relay vertex after the exterior rows have been appended. -/
theorem terminal_sewn_guard {L U : ℕ} (hL : tableLimit e ≤ L) (hu : ∀ z, number z ≤ U)
    (h : ∀ v, (base v).birth.Local ∧ (base v).birth.RelativeBoxes ∧
      (base v).program.CompilerFields e L U ∧ (base v).program.SignFree)
    (v : (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout.Site)
    (width : ℕ) (intervals : List SewnField.Interval) :
    let lineage := M.terminalPrivatePrograms rows number bottom base q v
    let p := SewnField.stage lineage.program width intervals
    lineage.birth.Local ∧ p.Schema ∧ p.RelativeBoxes ∧ p.SignFree := by
  intro lineage p
  have birth : lineage.birth.Local ∧ lineage.birth.RelativeBoxes := by
    rcases M.terminalPrivateBirthInfo rows number bottom base q v with ⟨⟨i,u⟩,rfl⟩ | fresh
    · dsimp only [lineage]
      rw [M.terminalPrivatePrograms_birth rows number bottom base q i u]
      exact ⟨(h u).1,(h u).2.1⟩
    · exact ⟨fresh.1,fresh_relative number _ fresh.2⟩
  have relative : lineage.program.RelativeBoxes := by
    unfold Site.RelativeBoxes
    rw [lineage.boxes_eq_birth]
    exact birth.2
  have fields := M.historyPrivatePrograms_compilerFields rows number bottom base hL hu
    (fun u => (h u).2.2.1) T le_rfl q v
  exact ⟨birth.1,SewnField.stage_schema _ _ _ fields.1.1,SewnField.stage_relativeBoxes _ _ _ relative,
    M.terminalPrivatePrograms_signFree rows number bottom base q (fun u => (h u).2.2.2) v⟩

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedEncodedCellSlabs

/-! # Bit readout under the native encoding of a finite cell number

The private and supplied arrays are the same ordered lists at the native
cell numeral and at the true finite owner. In particular the site slab read
at its public sparse row contains the same bits in both descriptions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing CellAddresses CellSparse
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0386 (site)

variable {D ns C : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin C) (c : Fin C) (state : N.Site → Site)
variable (siteID : N.Site ↪ Fin ns)
local notation3 "key" => fun v => (cell v).val
local notation3 "size" => fun v => (state v).size
local notation3 "widths" => FinalReports.bank_sizes N cell state c

/-- The native list of private-wire bits, site staging and supplied bits is exactly
the finite owner's bank, in its original bit order. -/
theorem bank_nat (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c size) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) :
    bank N key c.val size (g ∘ Fin.cast widths.1) (a ∘ Fin.cast widths.2.1) (x ∘ Fin.cast widths.2.2) =
      bank N cell c size g a x := by
  have castWords {u v : ℕ} (h : u=v) (f : Fin v → Bool) : List.ofFn (f ∘ Fin.cast h)=List.ofFn f := by
    subst v
    rfl
  simp only [bank,castWords]

/-- The actual RAM read at a finite owner's sparse site rank agrees with the
read at its natural-number label, for the complete staged site word. -/
theorem siteWords_nat (a : Fin (siteSize N cell c size) → Bool) (v : {v : N.Site // cell v=c}) :
    siteWords N key c.val siteID size (a ∘ Fin.cast widths.2.1) ⟨v.val,congrArg Fin.val v.property⟩ =
      siteWords N cell c siteID size a v := by
  let g : Fin (guessedSize N cell c) → Bool := fun _ => false
  let x : Fin (suppliedSize N cell c) → Bool := fun _ => false
  let vv : {v : N.Site // key v=c.val} := ⟨v.val,congrArg Fin.val v.property⟩
  funext j
  have num := site_at N key c.val size siteID (g ∘ Fin.cast widths.1) (a ∘ Fin.cast widths.2.1)
    (x ∘ Fin.cast widths.2.2) vv j
  rw [bank_nat N cell c state g a x,site N cell c siteID state v] at num
  exact num.symm.trans (site_at N cell c size siteID g a x v j)

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomRetainedBudget

/-! # Actual retained bottom bundles meet the supplemented private-call bounds -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing Shortening CellSparse CellAddresses Inherited
open scoped Classical

variable {D : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → ℕ) (state : N.Site → Site)
variable {s : ℕ} (siteID : N.Site ↪ Fin s) (host : J ↪ N.Site) (bundle : J → Bundle)

/-- The delivered metadata identifies an actual retained birth at its true final
cell offset. Its one-copy table, copied box record and sparse source count all
come from the same original. -/
def RetainedBirths : Prop :=
  ∀ j, (bundle j).header.boxBase = siteBase N cell (cell (host j)) siteID (fun v => (state v).size) ⟨host j,rfl⟩ ∧
    ∃ birth : Site, (bundle j).Birth birth ∧ Nonempty (birth.Retention (state (host j)))

/-- The actual prewired private payload and true original hosts supply the
three numerical premises of the supplemented cell evaluator. Its clock counts
the stable list of sparse rows, and its bit budget counts their true copies. -/
theorem retained_call_bounds (inventory : RetainedBirths N cell state siteID host bundle)
    (c M E gadgets digits : ℕ) (origins : List J) (nd : origins.Nodup)
    (owner : ∀ j ∈ origins, cell (host j) = c)
    (positive : ∀ j ∈ origins, 0 < (bundle j).header.copies ∧ 0 < (bundle j).header.stride)
    (incoming : ∀ v, (state v).incoming = Inherited.incoming N v)
    (publicLoad : localRecords N false (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
      (fun v => cell v = c) ≤ M)
    (expandedLoad : localRecords N true (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
      (fun v => cell v = c) ≤ M) (room : 3*M+gadgets*digits ≤ E) :
    let bs := origins.map bundle
    (bs.map (fun x => count x.factors)).sum + bs.length ≤ 2*(M+1) ∧
      suppliedSize N cell c + gadgets*digits + (bs.map Bundle.useBits).sum ≤ E ∧
      ∀ x ∈ bs, count x.factors ≤ x.header.cap ∧ x.header.copies ≤ 4*(M+E+1)^3 ∧
        x.header.boxBase+x.header.orig+x.header.cap ≤ 4*(M+E+1)^3 := by
  intro bs
  have operands : RetainedOperands N cell state siteID host bundle := by
    intro j
    obtain ⟨atHost,birth,matchBirth,ret⟩ := inventory j
    exact ⟨atHost,birth,matchBirth.work,ret⟩
  have cap (j : J) : count (bundle j).factors ≤ (bundle j).header.cap := by
    obtain ⟨_,_,matchBirth,_⟩ := inventory j
    exact matchBirth.capacity
  have stride (j : J) : (bundle j).header.stride = bottomStride (bundle j).header.orig (bundle j).header.cap := by
    obtain ⟨_,_,matchBirth,_⟩ := inventory j
    exact matchBirth.stride
  have rows := supplemental_rows_le N cell state host bundle c origins nd owner (by
    intro j hj
    obtain ⟨_,birth,matchBirth,ret⟩ := inventory j
    obtain ⟨wire,table⟩ := matchBirth.boxes
    exact ⟨birth,_,ret,table,by simp⟩)
  have uses := supplemental_uses_le N cell state host bundle c siteID operands cap stride origins nd owner
  have bank := (merged_bank_capacity N state cell c incoming).trans (Nat.mul_le_mul_left 3 expandedLoad)
  have scale : M+E+1 ≤ (M+E+1)^3 := Nat.le_self_pow (by decide) _
  constructor
  · exact (rows.trans publicLoad).trans (by omega)
  constructor
  · dsimp only [bs]
    omega
  · rintro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hc,hs⟩ := positive j hj
    have endAt := retained_box_end N cell state siteID host bundle operands j
    have scalar := retained_report_scalar N cell state siteID host bundle operands j (bundle j).header.cap
      le_rfl (stride j) hc
    rw [owner j hj] at endAt scalar
    have mult := Nat.mul_le_mul_left (bundle j).header.copies hs
    rw [Nat.mul_one] at mult
    exact ⟨cap j,by omega,by omega⟩

end Packing.BottomReports

namespace Packing.DeckGrid

open GridPlacement Cover

/-- Nonempty batch parameters give a nonempty public original work stride,
including at tiles with no live private sources. -/
theorem seedSiteCapacity_pos {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (q depth : ℕ) :
    0 < seedSiteCapacity n r q depth := by
  let V := Fintype.card (Fin q → Deck (depth+2))
  have hv : 0 < V := Fintype.card_pos
  have slots : r*n ≤ V*blockWidth (r*n) V := (ceilDiv_le_iff_le_mul hv).mp le_rfl
  have block : 0 < blockWidth (r*n) V := by
    by_contra! h
    have hz : blockWidth (r*n) V = 0 := by omega
    rw [hz,Nat.mul_zero] at slots
    exact (Nat.mul_pos hr hn).not_ge slots
  change 0 < blockWidth (r*n) V + _ + _
  omega

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCellKey

/-! # Actual cell bank addresses under an injective public numbering -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged.CellKey

open Crossing Packing Packing.Inherited Packing.CellAddresses
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0040 (endRow)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0272 (offset)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0386 (start_congr)
open scoped Classical

variable {D s m np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (code : C ↪ ℕ) (c : C)
local notation3 "key" => fun v => code (cell v)

private def inside : N.InsideEdge key (code c) ≃ N.InsideEdge cell c :=
  Equiv.subtypeEquivRight fun _ => by simp only [code.injective.eq_iff]

private def boundary : Boundary N key (code c) ≃ Boundary N cell c where
  toFun e := ⟨⟨e.val.val,fun h => e.val.property (congrArg code h)⟩,
    e.property.imp (fun h => code.injective h) (fun h => code.injective h)⟩
  invFun e := ⟨⟨e.val.val,fun h => e.val.property (code.injective h)⟩,
    e.property.imp (congrArg code) (congrArg code)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def supplied : Supplied N key (code c) ≃ Supplied N cell c :=
  Equiv.sumCongr (boundary N cell code c) (Equiv.subtypeEquivRight fun _ => code.injective.eq_iff)

variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin np) (state : N.Site → Site)
local notation3 "size" => fun u => (state u).size

omit [Fintype P] in
private theorem supplied_number (t : Supplied N key (code c)) :
    suppliedRow N key (code c) edgeID portID t = suppliedRow N cell c edgeID portID (supplied N cell code c t) := by
  rcases t with e | p
  · have ends : endRow N key (code c) edgeID e = endRow N cell c edgeID (boundary N cell code c e) := by
      simp only [endRow,Function.Embedding.coeFn_mk,boundary,Equiv.coe_fn_mk,code.injective.eq_iff]
      by_cases h : cell (N.src e.val.val) = c <;> simp [h]
    exact congrArg (fun z : Fin m ⊕ Fin m => ((finSumFinEquiv (Sum.inl (finSumFinEquiv z) :
      Fin (m+m) ⊕ Fin np)) : ℕ)) ends
  · rfl

omit [Fintype P] in
private theorem supplied_start (i : Fintype (Supplied N key (code c))) (j : Fintype (Supplied N cell c))
    (t : Supplied N key (code c)) :
    @CellSlabs.start _ i (suppliedRow N key (code c) edgeID portID) (suppliedWidth N key (code c)) t =
      @CellSlabs.start _ j (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (supplied N cell code c t) :=
  @start_congr _ _ i j (supplied N cell code c) _ _ _ _ (supplied_number N cell code c edgeID portID)
    (fun z => by cases z <;> rfl) t

/-- Numeric private and supplied bank sizes are independent of the injective cell name. -/
theorem bankSizes : guessedSize N key (code c)=guessedSize N cell c ∧ siteSize N key (code c) size=siteSize N cell c size ∧
    suppliedSize N key (code c)=suppliedSize N cell c := by
  refine ⟨?_,?_,?_⟩
  · unfold guessedSize
    convert! Fintype.sum_equiv (inside N cell code c) (fun e => N.width e.val) (fun e => N.width e.val)
      (fun _ => rfl) using 1
    exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · let eqv : {v : N.Site // key v=code c} ≃ {v : N.Site // cell v=c} :=
      Equiv.subtypeEquivRight fun _ => code.injective.eq_iff
    unfold siteSize
    convert! Fintype.sum_equiv eqv (fun v => (state v.val).size) (fun v => (state v.val).size) (fun _ => rfl)
      using 1
    exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · unfold suppliedSize
    convert! Fintype.sum_equiv (supplied N cell code c) (suppliedWidth N key (code c)) (suppliedWidth N cell c)
      (fun z => by cases z <;> rfl) using 1
    exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)

/-- First address of the supplied bank after internal wires and site slabs. -/
theorem external : externalBase N key (code c) size = externalBase N cell c size := by
  obtain ⟨g,s,_⟩ := bankSizes N cell code c state
  exact congrArg₂ Nat.add g s

/-- First address of a selected site slab after an injective renaming. -/
theorem site (v : {v : N.Site // cell v = c}) :
    siteBase N key (code c) siteID size ⟨v.val,congrArg code v.property⟩ = siteBase N cell c siteID size v := by
  let eqv : {v : N.Site // (code (cell v)) = (code c)} ≃ {v : N.Site // cell v = c} :=
    Equiv.subtypeEquivRight fun _ => code.injective.eq_iff
  apply congrArg₂ Nat.add (bankSizes N cell code c state).1
  apply @start_congr _ _ _ _ eqv <;> intro _ <;> rfl

private theorem wire (v : {v : N.Site // cell v = c}) (e : Incident N v.val) :
    wireBase N key (code c) edgeID portID size ⟨v.val,congrArg code v.property⟩ e =
      wireBase N cell c edgeID portID size v e := by
  by_cases h : cell (N.src e.val) = cell (N.dst e.val)
  · simp only [wireBase,h,dite_true]
    apply @start_congr _ _ _ _ (inside N cell code c) <;> intro _ <;> rfl
  · have hn : code (cell (N.src e.val)) ≠ code (cell (N.dst e.val)) := fun H => h (code.injective H)
    simp only [wireBase,h,hn,dite_false]
    apply congrArg₂ Nat.add (external N cell code c state)
    apply supplied_start N cell code c edgeID portID

private theorem port (v : {v : N.Site // cell v = c}) (p : Attached N v.val) :
    portBase N key (code c) edgeID portID size ⟨v.val,congrArg code v.property⟩ p =
      portBase N cell c edgeID portID size v p := by
  apply congrArg₂ Nat.add (external N cell code c state)
  apply supplied_start N cell code c edgeID portID

/-- The natural-labelled private cell binding and the finite-labelled physical emitter have
the same entire record list, including empty incidences and both classes of cable endpoints. -/
theorem binding_key (v : N.Site) :
    Placement.ties N key (code (cell v)) siteID edgeID portID state ⟨v,rfl⟩ =
      Placement.ties N cell (cell v) siteID edgeID portID state ⟨v,rfl⟩ := by
  unfold Placement.ties
  apply List.map_congr_left
  intro r _
  have hs := site N cell code (cell v) siteID state ⟨v,rfl⟩
  rcases r with e | p
  · have hw := wire N cell code (cell v) edgeID portID state ⟨v,rfl⟩ e
    simp only [Placement.tie,offset,Placement.physicalStart,Sum.elim_inl,hs,hw]
  · have hp := port N cell code (cell v) edgeID portID state ⟨v,rfl⟩ p
    simp only [Placement.tie,offset,Placement.physicalStart,Sum.elim_inr,hs,hp]

end FiniteEvaluator.Merged.CellKey

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFragmentEndData

/-! # The true supplied bits indexed by the numeric fragment operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.Inherited Cube.Physical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0363 (supplied_at delivered)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0274 (ordinal_val)
open scoped Classical

variable {D C m n : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (ports : Ports bits) (ends : Bool → LiveBit N cell → Bool)

/-- The total numeric reader used by the fragment producer agrees with the
typed final-cell operand on its actual cell and slot range. -/
noncomputable def endData (c k : ℕ) : Bool :=
  if hc : c<C then
    let v : Fin C := ⟨c,hc⟩
    if hk : k<suppliedSize N cell v then Placement.endSupply N cell v edgeID portID ports ends ⟨k,hk⟩ else false
  else false

theorem endData_at (c : Fin C) (k : Fin (suppliedSize N cell c)) :
    endData N cell edgeID portID ports ends c.val k.val = Placement.endSupply N cell c edgeID portID ports ends k := by
  simp [endData,c.isLt,k.isLt]

/-- The canonical endpoint value may differ at the two ends of a crossing. -/
theorem endData_endpoint (side : Bool) (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    endData N cell edgeID portID ports ends (endpointCell N cell side e).val
      (endpointRow N cell edgeID portID side e+j.val) = ends side ⟨e,j⟩ := by
  let c := endpointCell N cell side e
  let u := endpointWord N cell c side e rfl
  have h := supplied_at N cell c edgeID portID ports ends u j
  have off := ordinal_val N cell edgeID portID c u j
  change (suppliedOrdinal N cell c edgeID portID u j).val = endpointRow N cell edgeID portID side e+j.val at off
  rw [←off,endData_at,h]
  change ends (decide (cell (N.src e.val) ≠ endpointCell N cell side e)) ⟨e,j⟩ = ends side ⟨e,j⟩
  cases side <;> simp [endpointCell,e.property]

variable {R V g : ℕ} (G : Network D (FreeBlock R V) (fun _ => g)) (atCell : G.Site → Fin C)
    (ei : G.Edge ↪ Fin m) (pi : FreeBlock R V ↪ Fin n) {lp : ℕ → ℕ × ℕ}
    (place : LivePlacement G atCell ei pi lp)

include place in
/-- The receiver slot of a grouped word is the true typed evaluator ordinal. -/
theorem placedOrdinal (c : Fin C) (p : {p : FreeBlock R V // atCell (G.attach p) = c}) (j : Fin g) :
    laneAddress lp ⟨p.val,j⟩ = (c.val,(suppliedOrdinal G atCell c ei pi (.inr p) j).val) := by
  rcases p with ⟨p,h⟩
  subst c
  change ((lp _).1,(lp _).2+j.val) = _
  rw [place p]
  exact Prod.ext rfl (ordinal_val G atCell ei pi (atCell (G.attach p)) (.inr ⟨p,rfl⟩) j).symm

include place in
/-- The physical address of every grouped lane reads the indicated external bit. -/
theorem endData_group (input : Ports (fun _ : FreeBlock R V => g)) (routed : Bool → LiveBit G atCell → Bool)
    (a : Σ _ : FreeBlock R V, Fin g) :
    let pos := laneAddress lp a
    endData G atCell ei pi input routed pos.1 pos.2 = input a.1 a.2 := by
  rcases a with ⟨p,j⟩
  intro pos
  have addr := placedOrdinal G atCell ei pi place (atCell (G.attach p)) ⟨p,rfl⟩ j
  change endData _ _ _ _ _ _ (laneAddress lp ⟨p,j⟩).1 (laneAddress lp ⟨p,j⟩).2 = _
  rw [addr,endData_at]
  exact supplied_at G atCell (atCell (G.attach p)) ei pi input routed (.inr ⟨p,rfl⟩) j

/-- Every finite supplied index is a lane of exactly the type used by the
physical translator, independent of which finite enumeration is synthesized. -/
theorem suppliedOrdinal_surj {A : Type} (loc : N.Site → A) (c : A) (k : Fin (suppliedSize N loc c)) :
    ∃ (u : Supplied N loc c) (j : Fin (suppliedWidth N loc c u)), suppliedOrdinal N loc c edgeID portID u j = k := by
  let ord := CellSlabs.ordinal (suppliedRow N loc c edgeID portID) (suppliedWidth N loc c)
  exact ⟨(ord.symm k).1,(ord.symm k).2,ord.apply_symm_apply k⟩

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end
