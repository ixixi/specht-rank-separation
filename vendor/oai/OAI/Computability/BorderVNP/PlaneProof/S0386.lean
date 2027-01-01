module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0376
public import OAI.Computability.BorderVNP.PlaneProof.S0314
public import OAI.Computability.BorderVNP.PlaneProof.S0282
public import OAI.Computability.BorderVNP.PlaneProof.S0377
public import OAI.Computability.BorderVNP.PlaneProof.S0360
public import OAI.Computability.BorderVNP.PlaneProof.S0276
public import OAI.Computability.BorderVNP.PlaneProof.S0375
public import OAI.Computability.BorderVNP.PlaneProof.S0370
public import OAI.Computability.BorderVNP.PlaneProof.S0333
public import OAI.Computability.BorderVNP.PlaneProof.S0272
public import OAI.Computability.BorderVNP.PlaneProof.S0378

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFinalTieOrder

/-! # Fixed public row order of the final incidence ties

Each original incidence contributes one tie, including empty words. A cable with both
ends at the same site contributes its canonical source-side row. Restricting the global
cable-and-port order to a site reproduces that site's intrinsic placement order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity Placement Subdivision
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0376 (order_facts increasing)
open scoped Classical

/-- Public index of a final tie: both endpoint slots of each cable precede all exterior ports. -/
def ordinal {m np : ℕ} : Gates.Old m np ≃ Fin (m*2+np) :=
  let side := (Equiv.prodCongr (Equiv.refl (Fin m)) finTwoEquiv.symm).trans finProdFinEquiv
  (side.sumCongr (Equiv.refl (Fin np))).trans finSumFinEquiv

/-- Complete static rectangle for final cable-end and exterior ties. -/
def staticRows (m np : ℕ) : List (Gates.Old m np) := (List.finRange (m*2+np)).map ordinal.symm

variable {D np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {s : Shape} (old : Rows s N) (portID : P ↪ Fin np)

/-- Filtering real enabled owners retains precisely their named incidences in their canonical
order. Zero-width cables and ports participate in the same ordering proof. -/
theorem selected_names (v : N.Site) (keep : Gates.Old s.edges np → Bool)
    (correct : ∀ t, keep t = true ↔ ∃ r : Placement.Row N v, Gates.nameOld old portID v r = t) :
    (staticRows s.edges np).filter keep = (ordered N old.edge portID v).map (Gates.nameOld old portID v) := by
  let xs := (List.finRange (s.edges*2+np)).filter fun i => keep (ordinal.symm i)
  let names := Gates.nameOld old portID v
  let f := ordinal ∘ names
  obtain ⟨dup,order,all⟩ := order_facts old portID v
  have inject : Function.Injective f := ordinal.injective.comp names.injective
  have mem (i) : i ∈ xs ↔ i ∈ (ordered N old.edge portID v).map f := by
    simp only [xs,List.mem_filter,List.mem_finRange,true_and,correct,List.mem_map,all,true_and]
    constructor
    · rintro ⟨r,hr⟩
      exact ⟨r,(congrArg ordinal hr).trans (ordinal.apply_symm_apply i)⟩
    · rintro ⟨r,hr⟩
      exact ⟨r,((ordinal.symm_apply_apply (names r)).symm.trans (congrArg ordinal.symm hr))⟩
  have perm := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (dup.map inject)).mpr mem
  have source : (List.finRange (s.edges*2+np)).Pairwise (· ≤ ·) :=
    List.ofFn_id _ ▸ (monotone_id : Monotone (id : Fin (s.edges*2+np) → _)).sortedLE_ofFn.pairwise
  have target : ((ordered N old.edge portID v).map f).Pairwise (· ≤ ·) :=
    List.Pairwise.map f (fun a b h => (increasing (extra := 0) old portID v a b h).le) order
  have same : xs = (ordered N old.edge portID v).map f := perm.eq_of_pairwise' (source.filter _) target
  rw [staticRows,List.filter_map]
  change xs.map ordinal.symm = _
  rw [same,List.map_map]
  simp only [f,names,Function.comp_def,Equiv.symm_apply_apply]

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFinalTiePhysical

/-! # Final binding operands on a real sparse terminal network

The represented terminal directory supplies both absolute starts of each
equality. Its actual staging lengths and the region-end markers give the
range of every address, including the end of an empty word. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity CellAddresses CellAddressCircuit CellAddressPhysical
open ParseBatchSort VPVNP.VerifierNetwork Subdivision.Gates
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0376 (old_ptr)
open scoped Classical

variable {D np C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {s : Shape} (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site)
    {σ : Type*} [Fintype σ] (F : Fields s.sites s.edges np C d k w σ)
    (work : Fin s.sites → Fin w → σ) (occupied : Fin s.edges → σ) (portUsed : Fin np → Bool)
    {x : σ → Bool}

local notation3 "aux" => fun u => (state u).size

variable (rep : Represents N cell (fun u => (state u).size) rows.site rows.edge ports F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c < 2^w)
    (hin : ∀ v, (state v).incoming = incoming N v)
    (hw : ∀ v, value (x ∘ work (rows.site v)) = (state v).work)
    (v : N.Site) (r : Placement.Row N v)
local notation3 "here" => (⟨v,rfl⟩ : {t : N.Site // cell t = cell v})
local notation3 "name" => nameOld rows ports v r
local notation3 "a" => args F work occupied portUsed x (nameOld rows ports v r)

omit [Fintype P] [Fintype σ] in
include rep in
/-- The public slot names its true site, with source-first interpretation on loops. -/
theorem named_owner : value (x ∘ F.ptr (oldEnd name)) = (F.sites (rows.site v)).val :=
  old_ptr rows ports F (Views.EndpointData.of_rep N F rows.site rows.edge ports rep) v r

omit [Fintype σ] in
include rep hin in
private theorem incoming_fit (u : N.Site) : incoming N u < 2^w := by
  have h : (state u).size < 2^w := (rep.stage u).symm.trans_lt (value_lt _)
  change (state u).work + (state u).incoming < 2^w at h
  rw [← hin u]; omega

include rep fit in
private theorem physical_read :
    value (fun j => (CellAddressViews.frame F).eval x (.inl (oldEnd name),j)) =
      Placement.physicalStart N cell (cell v) rows.edge ports state here r := by
  cases r with
  | inl e =>
    obtain ⟨e,incident⟩ := e
    by_cases hs : N.src e = v
    · subst v
      change value (fun j => (CellAddressViews.frame F).eval x (.inl (Layer.edgeEnd (rows.edge e)
        (decide (N.src e = N.src e))),j)) = _
      rw [decide_eq_true (rfl : N.src e = N.src e)]
      exact CellAddressViews.source_value N cell aux rows.site rows.edge ports F rep fit e
    · have hd := incident.resolve_left hs
      subst v
      change value (fun j => (CellAddressViews.frame F).eval x (.inl (Layer.edgeEnd (rows.edge e)
        (decide (N.src e = N.dst e))),j)) = _
      rw [decide_eq_false hs]
      exact CellAddressViews.dest_value N cell aux rows.site rows.edge ports F rep fit e
  | inr p =>
    obtain ⟨p,rfl⟩ := p
    exact CellAddressViews.port_value N cell aux rows.site rows.edge ports F rep fit p

include rep fit hin hw in
/-- The six public scalar operands contain both genuine cell addresses and the entire width. -/
theorem operands :
    a .work = siteBase N cell (cell v) rows.site aux here ∧
    a .oldBase = (state v).work ∧
    a .clip = Placement.localStart N rows.edge ports v r ∧
    a .extent = 0 ∧
    a .newBase = Placement.physicalStart N cell (cell v) rows.edge ports state here r ∧
    a .width = Placement.width N v r := by
  have ptr := named_owner rows ports cell state F rep v r
  obtain ⟨workAt,virtual,zero,physical,width⟩ := other_reads F work occupied portUsed x name
  have data := Views.EndpointData.of_rep N F rows.site rows.edge ports rep
  have localFit := incoming_fit rows ports cell state F rep hin
  refine ⟨(stage_read F work occupied portUsed x name (rows.site v) ptr).trans
    (CellAddressViews.site_value N cell aux rows.site rows.edge ports F rep fit v),
    workAt.trans ((Layer.prefix_value F work x _ _ ptr).trans (hw v)),virtual.trans ?_,zero,
    physical.trans (physical_read rows ports cell state F rep fit v r),width.trans ?_⟩
  · cases r with
    | inl e => exact Views.incident_value N F rows.site rows.edge ports data localFit v e
    | inr p => exact Views.attached_value N F rows.site rows.edge ports data localFit v p
  · cases r with
    | inl e => exact rep.edge e.val
    | inr p => exact rep.port p.val

include rep fit hin hw in
/-- No address relocation remains when this serialized row is appended to its owning site. -/
theorem command_eq :
    Layer.command a = Placement.tie N cell (cell v) rows.site rows.edge ports state here r := by
  obtain ⟨base,workAt,localAt,zero,physical,width⟩ :=
    operands rows ports cell state F work occupied portUsed rep fit hin hw v r
  simp only [Layer.command,base,workAt,localAt,zero,physical,width,zero_add,← Nat.add_assoc,Placement.tie]

include rep fit hin hw in
/-- The end of each occupied word fits the corresponding field of the serialized command. -/
theorem address_room :
    a .work + (a .oldBase+a .clip) < 2^w ∧ a .extent+a .newBase < 2^w := by
  obtain ⟨base,workAt,localAt,zero,physical,_⟩ :=
    operands rows ports cell state F work occupied portUsed rep fit hin hw v r
  have staged := Placement.stagedStart_end_le N cell (cell v) rows.site rows.edge ports state here (hin v) r
  have real := Placement.physicalStart_end_le N cell (cell v) rows.edge ports state here r
  have endFit := fit (cell v)
  dsimp only at staged real
  rw [base,workAt,localAt,zero,physical,zero_add]; omega

/-- One uniform compiled frame before the actual terminal network, placement and work widths
are known. It emits the actual nine absolute words on every represented branch. -/
theorem emit (one : 1 < 2^w) :
    ∃ f : Frame σ (Row s.edges np × (Unit ⊕ (Fin d ⊕ Fin 9 × Fin w))),
      f.size ≤ (inputs F work occupied portUsed).size + 1 + (2*s.edges+np)*(4500*(w+1)^2) ∧
      (∀ x r, f.eval x (r,.inl ()) = (inputs F work occupied portUsed).eval x (r,.inl ())) ∧
      (∀ x r j, f.eval x (r,.inr (.inl j)) = (inputs F work occupied portUsed).eval x (r,.inr (.inl j))) ∧
      ∀ (x : σ → Bool) {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
        (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site),
      Represents N cell (fun u => (state u).size) rows.site rows.edge ports F x →
      (∀ c, guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c < 2^w) →
      (∀ v, (state v).incoming = incoming N v) →
      (∀ v, value (x ∘ work (rows.site v)) = (state v).work) →
      ∀ v (r : Placement.Row N v),
        List.ofFn (fun i => (Layer.kind i,value (fun j => f.eval x (nameOld rows ports v r,.inr (.inr (i,j)))))) =
          marked (Placement.tie N cell (cell v) rows.site rows.edge ports state ⟨v,rfl⟩ r) := by
  obtain ⟨f,cost,active,owner,fields⟩ := Layer.emit d w (inputs F work occupied portUsed)
  refine ⟨f,?_,active,owner,?_⟩
  · simpa only [Row,Subdivision.Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin,Nat.mul_comm s.edges 2] using cost
  · intro x D P inst bits N rows ports cell state rep fit hin hw v r
    have room := address_room rows ports cell state F work occupied portUsed rep fit hin hw v r
    have cmd := command_eq rows ports cell state F work occupied portUsed rep fit hin hw v r
    exact (fields x (nameOld rows ports v r) one room.1 room.2).trans (congrArg marked cmd)

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedOuterBirthCases

/-! # Complete birth-box classification at every host of the actual outer machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 2500

universe u

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

omit [Fintype P] in
private theorem sameHost_surj {N M : Network D P bits} (eq : N = M) : Function.Surjective (Retains.ofEq eq).site := by
  subst M
  exact fun x => ⟨x,rfl⟩

variable {m start T : ℕ} [NeZero D] {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout) (number : e.Entry → ℕ)

/-- Each newly inserted subdivision vertex has no box. Every other vertex is the retained
endpoint of one of the actual child's original hosts. -/
theorem installedPrivateBirthCases (i : Fin (fan S)) (v : (E.view 0 ((E.run c).flat i)).pack.layout.Site) :
    (∃ u, (enrichedInstalledHosts (E.run c).flat (E.run c).initialSites (E.run c).originalPack i).site u = v) ∨
      FreshBirth e number (E.installedPrivatePrograms rows c old i v).birth := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  let installed := Subdivision.subdividePrivatePrograms a.pack.layout (a.routes.routes S.radius)
    raw.edge new.edge (rows.ports 0) (changePrivateInstance _ prior)
  obtain ⟨u,rfl⟩ := sameHost_surj saved v
  rcases u with u | relay
  · obtain ⟨w,rfl⟩ := sameHost_surj orig u
    exact .inl ⟨w,rfl⟩
  · apply Or.inr
    exact (congrArg (FreshBirth e number) (samePrivatePrograms_birth saved installed (.inr relay))).mpr
      ⟨Subdivision.relay_local a.pack.layout (a.routes.routes S.radius) new.edge (rows.ports 0) relay,.inl rfl⟩

/-- A complete selected inner epoch retains actual input hosts or starts a new
empty or paid template, including those arising from its initial subdivision. -/
theorem privateBirthCases (q : E.F.Hist (E.run c).flat) (v : ((E.term c q).val.pack).layout.Site) :
    (∃ u, (enrichedEpochHosts (E.run c) E.saveNames q).site u = v) ∨
      FreshBirth e number (E.privatePrograms rows c old number q v).birth := by
  rcases E.F.flatPrivateBirthCases E.saveNames rows number (E.run c).flat (E.installedPrivatePrograms rows c old) q v with
    ⟨⟨i,w⟩,rfl⟩ | h
  · rcases E.installedPrivateBirthCases rows c old number i w with ⟨u,rfl⟩ | h
    · exact .inl ⟨⟨i,u⟩,rfl⟩
    · exact .inr ((congrArg (FreshBirth e number) (E.F.flatPrivatePrograms_birth E.saveNames rows number
        (E.run c).flat (E.installedPrivatePrograms rows c old) q i w)).mpr h)
  · exact .inr h

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)

/-- Classify the true outer profile index before recurring down its child addresses. -/
theorem stepPrivateBirthCases {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout) (q : (M.epoch n c).Index)
    (v : ((M.epoch n c).term q).val.pack.layout.Site) :
    (∃ u, (enrichedStepHosts M hn c q).site u = v) ∨
      FreshBirth e number (M.stepPrivatePrograms rows number hn c old q v).birth := by
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  let hosts (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) →
    Retains (parallelPacks fun i => (c i).val.pack).layout (z.term j).val.pack.layout
  have carry {z y : ProfileSum (Admissible good (n+1))} (he : z=y) (f : family y) (g : hosts y)
      (h : ∀ j v, (∃ u, (g j).site u = v) ∨ FreshBirth e number (f j v).birth) :
      ∀ j : z.Index, ∀ v, (∃ u, ((Eq.mpr (congrArg hosts he) g) j).site u = v) ∨
        FreshBirth e number ((Eq.mpr (congrArg family he) f) j v).birth := by
    subst y
    exact h
  have he : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  exact carry he ((M n hn).privatePrograms (rows n hn) c old number)
    (enrichedEpochHosts ((M n hn).run c) (M n hn).saveNames)
    ((M n hn).privateBirthCases (rows n hn) c old number) q v

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- Every host of an attained outer history has an original bottom address or a
genuine empty or paid-identity birth box. -/
theorem historyPrivateBirthCases (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index)
    (v : ((packHistory bottom M.epoch n).term q).val.pack.layout.Site) :
    (∃ u, (enrichedNestedHosts M bottom n hn q).site u = v) ∨
      FreshBirth e number (M.historyPrivatePrograms rows number bottom base n hn q v).birth := by
  induction n with
  | zero => exact .inl ⟨v,rfl⟩
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let H := packHistory bottom M.epoch n
    let c := fun j : Fin (fan S) => H.term (q.1 j)
    let old := fun j : Fin (fan S) => M.historyPrivatePrograms rows number bottom base n hl.le (q.1 j)
    rcases M.stepPrivateBirthCases rows number hl c old q.2 v with ⟨⟨j,w⟩,rfl⟩ | h
    · rcases ih hl.le (q.1 j) w with ⟨u,rfl⟩ | h
      · exact .inl ⟨⟨j,u⟩,rfl⟩
      · exact .inr ((congrArg (FreshBirth e number) (M.stepPrivatePrograms_birth rows number hl c old q.2 j w)).mpr h)
    · exact .inr h

/-- At any actual flattened host, either a unique row-major bottom source is retained
there, or its complete birth box list is empty or the singleton fixed paid template. -/
theorem terminalPrivateBirthInfo (q : (packHistory bottom M.epoch T).Index)
    (v : (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout.Site) :
    (∃ u, (enrichedOuterHosts M bottom q).site u = v) ∨
      FreshBirth e number (M.terminalPrivatePrograms rows number bottom base q v).birth := by
  rcases M.historyPrivateBirthCases rows number bottom base T le_rfl q v with ⟨u,rfl⟩ | h
  · let orig := originalNames (k := fan S) (fun _ : Unit => bottom.val.pack) T (fun _ => ())
    exact .inl ⟨orig u,congrArg (enrichedNestedHosts M bottom T le_rfl q).site (orig.symm_apply_apply u)⟩
  · exact .inr h

/-- Every terminal birth either retains a bottom site or has precisely the
factor list of a newly introduced relay or paid site. -/
theorem terminalPrivateBirthCases (q : (packHistory bottom M.epoch T).Index)
    (v : (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout.Site) :
    (∃ u, (enrichedOuterHosts M bottom q).site u = v) ∨
      FreshBoxes e number (M.terminalPrivatePrograms rows number bottom base q v).birth :=
  (M.terminalPrivateBirthInfo rows number bottom base q v).imp_right And.right

end Machine
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryHistoryAnchors

/-! # Site-major order of every genuine historical and final row in the native template -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited Packing.BankPacket Packing.Word FrozenTape LiveWords SiteWords

variable {a C cap d t : ℕ} {R B U V E Orig : Type}

private theorem filter_flat {X A : Type*} (xs : List X) (test : X → Bool) (f : X → List A) :
    (xs.filter test).flatMap f = xs.flatMap (fun z => if test z then f z else []) := by
  induction xs with
  | nil => rfl
  | cons z xs ih => cases h : test z <;> simp [h,ih]

private theorem filter_single {X A : Type*} (xs : List X) (test : X → Bool) (f : X → A) :
    xs.flatMap (fun z => if test z then [f z] else []) = (xs.filter test).map f := by
  induction xs with
  | nil => rfl
  | cons z xs ih => cases h : test z <;> simp [h,ih]

private theorem addr_eq (S : Schema R B) (L : Schema U V) (z : Option (Fin a)) (j : Fin a) :
    z.elim (holeSlot a S L) (anchorSlot S L) = anchorSlot S L j ↔ z=some j := by
  cases z with
  | none =>
    simp only [Option.elim_none,reduceCtorEq,iff_false,Fin.ext_iff,holeSlot,anchorSlot]
    omega
  | some i =>
    simp [anchorSlot,Fin.ext_iff]

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

/-- The branch directory fed by the actual public numeric source columns,
then stably regrouped at the physical site anchors by the native geometry. -/
def directory : SiteWords.Directory (Fin (roster a S L).length) Orig (C+1) :=
  let T := template S L boxes sh lh priv rep
  let words := fun i => scalarArgs S L x y off box ((roster a S L).get i)
  (T.directory (cellOf S L x y cells) args words).regroup (anchor S L x y)

local notation3 "G₀" => directory S L boxes sh lh priv rep args x y cells off box

/-- A real site's true historical rows precede all of its final absolute
cable/port bindings, regardless of their physical input rectangle positions. -/
theorem rows_at_anchor (j : Fin a) :
    (G₀).rows (anchorSlot S L j) =
      (S.selected x j.val).map (fun r => ((S.typed x r).shift (off j)).rebaseBox (box j)) ++
        (L.selected y j.val).map (L.typed y) := by
  let feed := fun z : Slot a R U => if siteOf x y z=some j then rowRecords S L x y off box z else []
  have slot (i : Fin (roster a S L).length) :
      (if decide (anchor S L x y i=anchorSlot S L j) then
        (format S L sh lh ((roster a S L).get i)).map
          (RecordCode.read (scalarArgs S L x y off box ((roster a S L).get i))) else []) =
        feed ((roster a S L).get i) := by
    simp [anchor,addr_eq,format_read,feed]
  change ((List.finRange _).filter _).flatMap _ = _
  rw [filter_flat]
  change (List.finRange _).flatMap (fun i => if decide (anchor S L x y i=anchorSlot S L j) then _ else []) = _
  refine (List.flatMap_congr (l := List.finRange (roster a S L).length) (fun i _ => slot i)).trans ?_
  have eqn := congrArg (List.flatMap feed) (List.map_get_finRange (roster a S L))
  simp only [List.flatMap_map] at eqn
  rw [eqn]
  have aRows : ((List.finRange a).map Sum.inl).flatMap feed = [] :=
    List.flatMap_eq_nil_iff.mpr (fun z hz => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz; simp [feed,rowRecords])
  have hole : feed (.inr none) = [] := by simp [feed,rowRecords]
  have hist (r : R) : feed (.inr (some (.inl r))) =
      if x (.inl (r,.inl ())) && decide (owner x r=j.val) then
        [((S.typed x r).shift (off j)).rebaseBox (box j)] else [] := by
    by_cases h : name a x r=some j
    · obtain ⟨live,atJ⟩ := (name_eq x r j).mp h
      simp [feed,siteOf,h,rowRecords,live,atJ]
    · have skip := (name_eq x r j).not.mp h
      simp [feed,siteOf,h,skip]
  have bind (u : U) : feed (.inr (some (.inr u))) =
      if y (.inl (u,.inl ())) && decide (owner y u=j.val) then [L.typed y u] else [] := by
    simp [feed,siteOf,rowRecords,name_eq]
  simp only [roster,List.flatMap_append,aRows,List.nil_append,List.flatMap_singleton,hole,List.flatMap_map,
     hist,bind,filter_single,Schema.selected]

/-- All true records at a live physical site coincide with the installed
network state and its genuine emitted final incidence bindings. -/
theorem rows_at_image {A : Type} (siteID : A ↪ Fin a) (states : A → Site) (binding : A → List Record)
    (historical : S.Image x (siteID.trans Fin.valEmbedding) states)
    (final : ∀ v, L.atSite y (siteID v).val = (binding v).map marked) (v : A) :
    (G₀).rows (anchorSlot S L (siteID v)) =
      (states v).placedRows (off (siteID v)) (box (siteID v)) ++ binding v := by
  rw [rows_at_anchor]
  have first := S.placed_atSite x (siteID.trans Fin.valEmbedding) states historical v (off (siteID v)) (box (siteID v))
  exact congrArg₂ List.append first (L.typed_section y (siteID v).val _ (final v))

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalPacketCost

/-! # One Boolean emitter for routing and the ordered sparse cell packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.CellAddressCircuit Packing.RoutingOutputs
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork GeometryFrameEncoding
open CellPacketGeometry CellPacketGeometry.LiveWords

variable {I X Y Move EPin IPin Orig HistoryPins : Type} [Fintype HistoryPins] [Fintype I] [Fintype X] [Fintype Y] [Fintype Move]
  [Fintype EPin] [Fintype IPin] {q d V E C PC b w L R n J v reserve s k a : ℕ}
  (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C) (cf : C ≤ 2^b)
  (p : Params) (vf : V ≤ 2^w) (host width : Fin n → ℕ)
  (name : ℕ → ℕ → ℕ) (hb : b ≤ w) (old : Fin J → Fin V)
  (aux : Frame ((X ⊕ Fin reserve) ⊕ Y) (Fin V × Fin w)) (read : RouteRows.Pins Move q (d+1) V E w → Y)
  (controls : Fin v → Fin (2^w)) (keep : Frame ((X ⊕ Fin reserve) ⊕ Y) HistoryPins)
  (T : Template EPin IPin Orig s PC)
  (up : Frame ((Wires Move q d V E w b ⊕ Bool) ⊕ HistoryPins) (Base s k w EPin IPin))
  (anchors : Frame ((Wires Move q d V E w b ⊕ Bool) ⊕ HistoryPins) (Fin s × Fin a)) (baseOwner : Fin s → Fin PC)
  (pin : Orig → T.Fields) (pad : s < 2^a) (dest H : ℕ)

local notation "rest" => T.orderedFrame up anchors baseOwner pin pad dest H
local notation "packetWords" => Total T.publicDepth T.chunkDepth
local notation "sites" => (p.R+1)*p.sites
local notation "cables" => E+p.slots
local notation "words" => cables*3+(RoutingOutputs.count cables C J sites+((C+(J+C))+(v+packetWords)))
local notation "src" => boundFrame enum number cf (Frame.initial (Sum.inr ∘ read)) aux
local notation "F" => TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=E) vf cf host width
local notation "B" => FieldExport.fields F p name

omit [Fintype I] in
/-- Actual retained-emitter cost for any joint packet program. In particular
the packet may share a single evaluation of its historical and final-row
feeds. Its gate count and output arity appear once each. -/
theorem retainedPacket_bits {o : ℕ} (packet : Frame ((Wires Move q d V E w b ⊕ Bool) ⊕ HistoryPins) (Outputs o w))
    (rows : 1+CellAddressCircuit.count V cables sites C+J+sites ≤ R)
    (key : keyWidth q (d+1) ≤ L) (widths : b ≤ L ∧ w ≤ L ∧ Nat.clog 2 R ≤ L) :
    let output := cables*3+(RoutingOutputs.count cables C J sites+((C+(J+C))+(v+o)))
    let emitted := Retained.emitter B hb old id (Retained.privateControls B old controls packet) (withSewnFields src) keep
    emitted.size+output*w ≤ aux.size+keep.size+packet.size+16000*R*(L+1)^3+4+(3*R+v+o)*w := by
  intro output emitted
  let view := packet.subst (Frame.initial (Sum.elim id (fun _ : HistoryPins => Sum.inr false)))
  let common := terminalEmitter B hb old id (withPrivateViews B old (withControls controls view)) (withSewnFields src)
  have shares : emitted.size = keep.size+common.size := by
    dsimp only [emitted]
    rw [Retained.emitter_size,Retained.privateControls_size]
    simp [common,terminalEmitter,RoutingOutputs.full,withPrivateViews,withControls_size,view]
    omega
  have size : view.size = packet.size := by simp [view]
  have legacy := emitter_cost (Move:=Move) enum number cf p vf host width name hb old aux read controls view rows key widths
  change common.size ≤ aux.size+view.size+16000*R*(L+1)^3+4 at legacy
  have arity : output ≤ 3*R+v+o := by
    simpa only [output,Nat.mul_comm 3 cables] using (output_count (v:=v) (o:=o) rows)
  have wordCost := Nat.mul_le_mul_right w arity
  omega

/-- The genuine pre-lowering Boolean emitter. The real cumulative history pins and the current terminal
field bus are both computed from the same public input. The packet gate DAG is joined to the real routing,
private-view and control words in the same native output table. -/
noncomputable def packetEmitter : Frame ((X ⊕ Fin reserve) ⊕ Y) (Fin words × Fin w) :=
  Retained.emitter B hb old id (Retained.privateControls B old controls rest) (withSewnFields src) keep

local notation "em" => packetEmitter enum number cf p vf host width name hb old aux read controls keep T
  up anchors baseOwner pin pad dest H

omit [Fintype I] in
/-- Gate and output-bit count of the single actual emitter. Its public-volume
term charges the sparse source words before padding and their expression nodes. -/
theorem packetEmitter_size
    (rows : 1+CellAddressCircuit.count V cables sites C+J+sites ≤ R)
    (key : keyWidth q (d+1) ≤ L) (widths : b ≤ L ∧ w ≤ L ∧ Nat.clog 2 R ≤ L)
    (wk : k≤L) (wa : a≤L) (wp : T.publicDepth≤L) (wd : T.chunkDepth≤L)
    (wb : T.recordDepth≤L) (wh : Nat.clog 2 (s+PC) ≤ L) :
    (em).size+words*w ≤ aux.size+keep.size+up.size+anchors.size+
      (20000*R+250050*T.publicVolume+v)*(L+1)^3 := by
  have route := retainedPacket_bits enum number cf p vf host width name hb old aux read controls keep rest rows key widths
  have packet := T.orderedFrame_cubic up anchors baseOwner pin pad dest H L wk widths.2.1 wa wp wd wb wh
  have ones : 1 ≤ (L+1)^3 := Nat.succ_le_of_lt (pow_pos (by omega) _)
  have hw : w ≤ (L+1)^3 := widths.2.1.trans (by nlinarith [Nat.zero_le (L^2),Nat.zero_le (L^3)])
  have num : (3*R+v+packetWords)*w ≤ (3*R+v+20*T.publicVolume)*(L+1)^3 :=
    Nat.mul_le_mul (Nat.add_le_add_left T.output_linear _) hw
  change (em).size+words*w ≤ aux.size+keep.size+(rest).size+16000*R*(L+1)^3+4+(3*R+v+packetWords)*w at route
  have add : 4 ≤ 4*R*(L+1)^3 := by
    have hr : 1 ≤ R := by omega
    calc
      4 = 4*1*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) ones
  calc
    _ ≤ aux.size+keep.size+up.size+anchors.size+250000*T.publicVolume*(L+1)^3+
        16000*R*(L+1)^3+4+(3*R+v+20*T.publicVolume)*(L+1)^3 := by omega
    _ ≤ _ := by
      simp only [Nat.add_mul,Nat.mul_assoc] at add ⊢
      omega

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalRouteHeaderCapacity

/-! # Joint header and link capacities on the chosen epoch schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing PackedHistoryCircuit.Normalized Filter

variable {D m a extra : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}

/-- The chosen epoch exponents simultaneously bound the emitted headers and
guarantee that the actual data and shared incidences fit all native links. -/
theorem EpochScales.eventually_routed_headers (s : EpochScales S (a+1) extra) :
    ∀ᶠ n : ℕ in atTop, Cube.RouteRecords.HeaderFitsAt s.α a n ∧ Cube.RouteRecords.FitsLinksAt s.α ((s.τ:ℝ)/5) n := by
  have ha : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have ht : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  exact (Cube.RouteRecords.eventually_emitted_headers a ha (by linarith [s.alpha_small])).and
    (Cube.RouteRecords.eventually_leg_capacity_of_incidence (by positivity) (by linarith [s.tau_small]) (by linarith [s.tau_small,s.alpha_small]))

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterTransmissionRealization

/-! # Complete native route histories realizing prescribed cube row words

The starting state is the populated pre-scheduler RAM. Each team runs the
actual scheduler, relay checks, padding checks and transmission traversal. The
prescribed row payload selects exactly one chronological return on that
team. Both views of every strict pair read the assigned row word, and the
complete positive physical cost is retained. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w}
variable {before : Fin (R+1) → Memory w} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}

/-- Genuine inputs to the route, including both descriptor writers' placement,
the actual physical processor words and the already made pin substitutions. -/
structure SharedRoutePrepared (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (L : WireLayout (R+1) r link) (D : Packing.Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (origin stride : ℕ) (tab : TableLayout)
    (row : ℕ → TableRow) (pub : Fin (R+1) → Arg → Word w) (before : Fin (R+1) → Memory w)
    (dst ib hb sb : Fin (R+1) → ℕ) (guess : Fin (R+1) → ℕ → Bool) : Prop where
  teams : R+1 = tab.teams
  widths : L.width = tableWidth tab row teams
  allocated : tab.Allocated w
  ordered : tab.Ordered
  rowFit : tab.RowsFit w row
  base : ∀ u, (pub u 0).val = tab.frame
  fields : ∀ u, tab.frameFields (readings (before u))
  records : ∀ u, tab.recordsMatch row (readings (before u))
  frame : ∀ u, (G.transferFrame u L.header (dst u)).At (readings (pub u)) (readings (before u))
  fit : ∀ u, (G.transferFrame u L.header (dst u)).Fits w (pub u 0).val
  capacity : ∀ u x y, L.header+legLoad allocated.teamCount (tab.widthMatrix row) x y+
    legLoad allocated.teamCount (tab.widthMatrix row) y x ≤ (G.transferFrame u L.header (dst u)).capacity
  physical : ∀ u, (G.processorFields u pin ext (ib u) (hb u) (sb u)).ContainsInput (before u)
  inputBefore : ∀ u, (G.processorFields u pin ext (ib u) (hb u) (sb u)).header.length ≤ tab.records
  written : ∀ u, WrittenPlacement tab row (before u) (pub u) D pp lp (fun c => (owner c).val)
    origin stride (G.pinLayout u (ib u) (hb u) (sb u))
  substituted : ∀ u, Pins.SubstitutionAt (G.pinLayout u (ib u) (hb u) (sb u)) (guess u) (before u)
  subBefore : ∀ u, ib u+(G.pinLayout u (ib u) (hb u) (sb u)).count ≤ tab.records

/-- Chronological subword of an assigned table containing exactly the
co-located slots selected by this team's traversal. -/
def assignedLocalSlots (rows : ℕ → Range w) (p : Arg → Word w) (m : Memory w) (bit : ℕ → ℕ → Bool) :
    LocalSlots rows p m :=
  let bs := tableChoiceBits rows (directoryFrame p m 0) bit (directoryFrame p m 13).val
  fun j => bs[j.val]'(j.isLt.trans_eq (tableChoiceBits_length ..).symm)

private theorem listOfDigits (xs : List Bool) (k : ℕ) (len : xs.length = k) :
    List.ofFn (fun j : Fin k => xs[j.val]'(j.isLt.trans_eq len.symm)) = xs := by
  subst k
  exact List.ofFn_getElem

/-- Enumerating the local slot function reproduces the event stream. -/
theorem assignedLocalSlots_word (rows : ℕ → Range w) (p : Arg → Word w) (m : Memory w) (bit : ℕ → ℕ → Bool) :
    List.ofFn (assignedLocalSlots rows p m bit) = tableChoiceBits rows (directoryFrame p m 0) bit (directoryFrame p m 13).val := by
  exact listOfDigits _ _ (tableChoiceBits_length ..)

variable {a q blocks K h : ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

/-- Run all teams on the prescribed shared payload and its physically assigned
exterior. Every local guess appears at its genuine chronological offset, each
positive return is unique for that tape, and the exact same raw word is read
back from the completed joint delivery. -/
theorem SharedRoutePrepared.realize
    (input : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (regs : Fin (R+1) → Bank w)
    (emitted : ∀ u, g.Emitted (src u) (readings (before u))) (fitted : ∀ u, g.Fits w (src u))
    (records : tab.records = g.records) (count : tab.count = g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length = g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (raw : Symbols q → List Bool) (lengths : ∀ p, (raw p).length = SharedRows.reserved blocks K h decl p)
    {fixed : Block (R+1)} {header : Fin L.header → Bool} {high : Fin (R+1) → Fin (R+1) → ℕ → Bool}
    (checks : Checks L.three L.width fixed header high
      (tab.recordPayload row (G.assignedRows guess D pp lp fun i => assignedShared g raw i.val)) (L.exteriorEquiv ext)) :
    ∃ (z : ∀ u, Returns route (pub u) (mac u) (regs u) (before u)) (H : Fin (R+1) → TeamHistory w)
      (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H (fun u => G.pinLayout u (ib u) (hb u) (sb u))),
      f.table = tab ∧ f.row = row ∧ SharedWriters f g src ∧ f.receivedRows g group = raw ∧
      ∀ u, (H u).history.val.2 = (z u).val.2 ∧
        (z u).val.1.flatMap TeamRAM.Event.choices = tableChoiceBits (H u).rows (H u).team (assignedShared g raw) (H u).count ∧
        (∀ alt : Returns route (pub u) (mac u) (regs u) (before u),
          alt.val.1.flatMap TeamRAM.Event.choices = (z u).val.1.flatMap TeamRAM.Event.choices → alt = z u) ∧
        traceCost (z u).val.1 ≤ routeSetupBudget tab row (G.transferFrame u L.header (dst u)) +
          256*(1+tab.count+∑ i ∈ Finset.range tab.count, ((H u).rows i).incident (H u).team) ∧
        ∀ e ∈ (z u).val.1, e.sign = .plus := by
  choose m sched _image E effects using fun u => assigned_route_from_input u (ib u) (hb u) (sb u) (dst u)
    (pub u) (mac u) (regs u) (before u) tab row input.teams input.widths input.allocated input.ordered input.rowFit
    (input.base u) (input.fields u) (input.records u) (input.frame u) (input.fit u) (input.capacity u)
    (input.physical u) (input.inputBefore u) (input.written u) guess (fun i => assignedShared g raw i.val)
    (input.substituted u) (input.subBefore u) checks
  let slots u := assignedLocalSlots (tableRange tab (m u)) (pub u) (m u) (assignedShared g raw)
  let z u := E u (slots u)
  obtain ⟨H,f,ft,fr,fb,real⟩ := exists_delivery_of_routes tab row pub mac regs before _ z input.allocated input.ordered
    input.rowFit input.teams input.widths input.base input.fields input.records dst ib hb sb input.frame input.fit
    input.capacity input.physical input.inputBefore input.written
  let writer : SharedWriters f g src :=
    ⟨fun u => fb ▸ emitted u,fitted,ft ▸ records,ft ▸ count,room⟩
  have initial (u : Fin (R+1)) : (H u).initial = m u := by
    obtain ⟨log,t',run⟩ := (real u).2.2.2.2.2.2.1
    obtain ⟨log',t'',run'⟩ := sched u
    exact (run.unique_of_deterministic (by decide) run').2.2
  have rows (u : Fin (R+1)) : (H u).rows = tableRange tab (m u) := (real u).2.2.2.1.trans (congrArg _ (initial u))
  have p (u : Fin (R+1)) := (real u).2.2.2.2.1
  have word (u : Fin (R+1)) : (z u).val.1.flatMap TeamRAM.Event.choices =
      tableChoiceBits (H u).rows (H u).team (assignedShared g raw) (H u).count := by
    rw [TeamHistory.team,TeamHistory.count,rows,p,initial]
    exact (effects u (slots u)).1.trans (assignedLocalSlots_word ..)
  have checked : Checks L.three L.width fixed header high
      (f.table.recordPayload f.row (G.assignedRows guess D pp lp fun i => assignedShared g raw i.val)) (L.exteriorEquiv ext) := by
    let ok (table : TableLayout) (rs : ℕ → TableRow) := Checks L.three L.width fixed header high
      (table.recordPayload rs (G.assignedRows guess D pp lp fun i => assignedShared g raw i.val)) (L.exteriorEquiv ext)
    change ok f.table f.row
    rw [ft,fr]
    exact checks
  have recovered := writer.received_assigned frame raw lengths dataCount guess checked
    (fun u => (real u).2.1.trans (word u))
  refine ⟨z,H,f,ft,fr,writer,recovered,fun u => ⟨(real u).1,word u,?_,?_,(effects u _).2.2.2⟩⟩
  · intro alt tape
    obtain ⟨v,rfl⟩ := (E u).surjective alt
    exact congrArg (E u) (List.ofFn_injective ((effects u v).1.symm.trans (tape.trans (effects u (slots u)).1)))
  · rw [TeamHistory.team,rows,p,initial]
    exact (effects u (slots u)).2.2.1

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowArena

/-! # Local declaration workspace within the full concrete evaluation arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Tally CubeHeaderInstall

/-- The power-table extent follows the entire local checker and lies within
the actual post-geometry cube allocation. -/
theorem arenaExtents (a : CubeArena.Layout) :
    a.header.packetBase ≤ a.packetEnd ∧ a.singleBank ≤ a.powerBase ∧
    a.powerBase+(a.n+1) ≤ a.stop := by
  refine ⟨by simp [CubeArena.Layout.packetEnd,bankStop],?_,?_⟩
  · dsimp [CubeArena.Layout.powerBase,CubeArena.Layout.ordinalBase,CubeArena.Layout.widthBase,
      CubeArena.Layout.dataMean,CubeArena.Layout.cableMean,CubeArena.Layout.demands,
      CubeArena.Layout.nodes,CubeArena.Layout.heads,CubeArena.Layout.publicBase,CubeArena.Layout.vertexBase]
    omega
  · dsimp [CubeArena.Layout.stop,CubeArena.Layout.cellBank,CubeArena.Layout.pairBase,
      TableLayout.reserveEnd,CubeArena.Layout.records,CubeArena.Layout.hostDirectory,
      CubeArena.Layout.pairDirectory,CubeArena.Layout.ownerBase,CubeArena.Layout.teamTotals,
      CubeArena.Layout.groupWeights]
    omega

/-- A single high-water word bound and the fixed-template fit place all local
roles. The same bound covers both the fixed selector loops and the variable
product-label endpoint and trial counters. -/
theorem space_of_arena (a : CubeArena.Layout) (w frame : ℕ)
    (axes : a.header.a = a.n+1) (alphabet : 0 < a.header.d) (blocks : 0 < a.header.blocks)
    (primary : frame+63 < a.header.header) (endRoom : a.stop < 2^w)
    (fixedFit : templateLimit a.n a.b a.h a.K a.s < 2^w)
    (positive : 0 < bankWidth a.n a.b a.h a.K a.s) :
    let stat := a.header
    let l := rowLayout stat a.b a.h a.powerBase
    Space l w a.n a.b a.h a.K a.s frame (stat.header+13) (stat.header+13+stat.entries) ∧
    stat.d^(a.n+1) < 2^w ∧ packetTrials a.n stat.d stat.blocks*(a.h*a.s) < 2^w := by
  obtain ⟨_,ab,high⟩ := arenaExtents a
  apply space_of_bankStop a.header w a.n a.b a.h a.K a.s a.powerBase frame axes alphabet blocks primary
    (by omega)
  · change a.singleBank < 2^w
    omega
  · exact fixedFit
  · exact positive

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFinalTieNatural

/-! # Finite cell keys and the physical addresses of final binding records

Passing to the natural numeral of a finite cell preserves the start of each guessed cable,
each site slab, each crossing endpoint and each attached external port. The comparison
is on the start itself, including the start of a word of width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing CellAddresses
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0040 (endRow)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0272 (offset)
open scoped Classical

private theorem start_congr {A B : Type*} (i : Fintype A) (j : Fintype B) (f : A ≃ B)
    (a : A ↪ ℕ) (b : B ↪ ℕ) (u : A → ℕ) (v : B → ℕ)
    (rows : ∀ z, a z = b (f z)) (widths : ∀ z, u z = v (f z)) (z : A) :
    @CellSlabs.start _ i a u z = @CellSlabs.start _ j b v (f z) := by
  let _ := i
  let _ := j
  unfold CellSlabs.start
  apply Fintype.sum_equiv f
  intro t
  rw [rows t,rows z,widths t]

variable {D s m np C : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (c : Fin C)
local notation3 "key" => fun v => (cell v).val

private def inside : N.InsideEdge key c.val ≃ N.InsideEdge cell c :=
  Equiv.subtypeEquivRight fun _ => by simp only [Fin.val_inj]

private def boundary : Boundary N key c.val ≃ Boundary N cell c where
  toFun e := ⟨⟨e.val.val,fun h => e.val.property (congrArg Fin.val h)⟩,
    e.property.imp (fun h => Fin.ext h) (fun h => Fin.ext h)⟩
  invFun e := ⟨⟨e.val.val,fun h => e.val.property (Fin.ext h)⟩,
    e.property.imp (congrArg Fin.val) (congrArg Fin.val)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def supplied : Supplied N key c.val ≃ Supplied N cell c :=
  Equiv.sumCongr (boundary N cell c) (Equiv.subtypeEquivRight fun _ => Fin.val_inj)

variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin np) (state : N.Site → Site)
local notation3 "size" => fun u => (state u).size

omit [Fintype P] in
private theorem supplied_number (t : Supplied N key c.val) :
    suppliedRow N key c.val edgeID portID t = suppliedRow N cell c edgeID portID (supplied N cell c t) := by
  rcases t with e | p
  · have ends : endRow N key c.val edgeID e = endRow N cell c edgeID (boundary N cell c e) := by
      simp only [endRow,Function.Embedding.coeFn_mk,boundary,Equiv.coe_fn_mk,Fin.val_inj]
      by_cases h : cell (N.src e.val.val) = c <;> simp [h]
    exact congrArg (fun z : Fin m ⊕ Fin m => ((finSumFinEquiv (Sum.inl (finSumFinEquiv z) :
      Fin (m+m) ⊕ Fin np)) : ℕ)) ends
  · rfl

omit [Fintype P] in
private theorem supplied_start (i : Fintype (Supplied N key c.val)) (j : Fintype (Supplied N cell c))
    (t : Supplied N key c.val) :
    @CellSlabs.start _ i (suppliedRow N key c.val edgeID portID) (suppliedWidth N key c.val) t =
      @CellSlabs.start _ j (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (supplied N cell c t) :=
  @start_congr _ _ i j (supplied N cell c) _ _ _ _ (supplied_number N cell c edgeID portID)
    (fun z => by cases z <;> rfl) t

private theorem external : externalBase N key c.val size = externalBase N cell c size := by
  obtain ⟨g,s,_⟩ := FinalReports.bank_sizes N cell state c
  exact congrArg₂ Nat.add g s

private theorem site (v : {v : N.Site // cell v = c}) :
    siteBase N key c.val siteID size ⟨v.val,congrArg Fin.val v.property⟩ = siteBase N cell c siteID size v := by
  let eqv : {v : N.Site // (cell v).val = c.val} ≃ {v : N.Site // cell v = c} :=
    Equiv.subtypeEquivRight fun _ => Fin.val_inj
  apply congrArg₂ Nat.add (FinalReports.bank_sizes N cell state c).1
  apply @start_congr _ _ _ _ eqv <;> intro _ <;> rfl

private theorem wire (v : {v : N.Site // cell v = c}) (e : Incident N v.val) :
    wireBase N key c.val edgeID portID size ⟨v.val,congrArg Fin.val v.property⟩ e =
      wireBase N cell c edgeID portID size v e := by
  by_cases h : cell (N.src e.val) = cell (N.dst e.val)
  · simp only [wireBase,h,dite_true]
    apply @start_congr _ _ _ _ (inside N cell c) <;> intro _ <;> rfl
  · have hn : (cell (N.src e.val)).val ≠ (cell (N.dst e.val)).val := fun H => h (Fin.ext H)
    simp only [wireBase,h,hn,dite_false]
    apply congrArg₂ Nat.add (external N cell c state)
    apply supplied_start N cell c edgeID portID

private theorem port (v : {v : N.Site // cell v = c}) (p : Attached N v.val) :
    portBase N key c.val edgeID portID size ⟨v.val,congrArg Fin.val v.property⟩ p =
      portBase N cell c edgeID portID size v p := by
  apply congrArg₂ Nat.add (external N cell c state)
  apply supplied_start N cell c edgeID portID

/-- The natural-labelled private cell binding and the finite-labelled physical emitter have
the same entire record list, including empty incidences and both classes of cable endpoints. -/
theorem binding_nat (v : N.Site) :
    Placement.ties N key (cell v).val siteID edgeID portID state ⟨v,rfl⟩ =
      Placement.ties N cell (cell v) siteID edgeID portID state ⟨v,rfl⟩ := by
  unfold Placement.ties
  apply List.map_congr_left
  intro r _
  have hs := site N cell (cell v) siteID state ⟨v,rfl⟩
  rcases r with e | p
  · have hw := wire N cell (cell v) edgeID portID state ⟨v,rfl⟩ e
    simp only [Placement.tie,offset,Placement.physicalStart,Sum.elim_inl,hs,hw]
  · have hp := port N cell (cell v) edgeID portID state ⟨v,rfl⟩ p
    simp only [Placement.tie,offset,Placement.physicalStart,Sum.elim_inr,hs,hp]

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRetainedProfileImage

/-! # Routing and packet arrays at a complete signed or field profile return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open VPVNP.VerifierNetwork VPVNP.BurstRAM RoutingISA GeometryFrameEncoding DiagonalResidueRAM
open Packing Packing.CellAddressCircuit Packing.RoutingOutputs ParseBatchSort

variable {Γ Z H : Type*} [Fintype Γ] [Fintype Z] [Fintype H] {s m n C d k b J A v o W : ℕ}

/-- Recover every section of the actual returned packet emitter from the
physical words at the end of startup and pin preparation. This also applies
when the caller has kept the complete prefix return instead of its inner
geometry-only trace. -/
theorem packet_image_of_words (B : Fields s m n C d k b (Z ⊕ Bool)) (keys : k≤b) (width : b≤W)
    (old : Fin J → Fin s) (ports : Fin A → Fin n) (controls : Fin v → Fin (2^b))
    (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o b)) (src : Frame Γ (Z ⊕ Bool)) (keep : Frame Γ H)
    (y : Γ → Bool) (constants : ∀ bit, src.eval y (.inr bit) = bit)
    (dest : ℕ) (result : Memory W)
    (returned : ∀ i, readings result (dest+i.val) = value (fun j =>
      (emitter B keys old ports (privateControls B old controls packet) src keep).eval y (i,j))) :
    Image B old ports (src.eval y) dest (readings result) ∧
      (∀ i : Fin (C+(J+C)), readings result (dest+m*3+RoutingOutputs.count m C J A+i.val) =
        value (fun j => (privateViews B old).eval (src.eval y) (i,j))) ∧
      (∀ i : Fin v, readings result (controlsBase dest m C J A+i.val) = (controls i).val) ∧
      ∀ i : Fin o, readings result (packetBase dest m C J A v+i.val) =
        value (fun j => packet.eval (Sum.elim (src.eval y) (keep.eval y)) (.inl (i,j))) := by
  let rest := atExtra (privateControls B old controls packet) (keep.eval y)
  have low (f : Fin b → Bool) : (word W (value f)).val=value f :=
    word_val W _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide) width))
  have raw (i : Fin (m*3+(RoutingOutputs.count m C J A+((C+(J+C))+(v+o))))) :
      result (dest+i.val) = word W (value (fun j => (full B keys old ports rest).eval (src.eval y) (.inl (i,j)))) := by
    apply Fin.ext
    rw [low]
    simpa only [emitter_eval,readings,rest] using returned i
  obtain ⟨image,extra⟩ := of_packed_words B keys width old ports rest (src.eval y) dest result raw
  have data (i : Fin ((C+(J+C))+(v+o))) :
      readings result (dest+m*3+RoutingOutputs.count m C J A+i.val) =
        value (fun j => (privateControls B old controls packet).eval (Sum.elim (src.eval y) (keep.eval y)) (.inl (i,j))) := by
    simpa only [rest,atExtra_eval,readings] using (congrArg Fin.val (extra i)).trans (low _)
  refine ⟨image,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · simpa only [privateControls,GeometryOutput.prepend_first,lift_eval,Fin.val_castAdd] using data (i.castAdd (v+o))
  · have val := data (Fin.natAdd (C+(J+C)) (i.castAdd o))
    simp only [privateControls,GeometryOutput.prepend_rest,joinedControls_first,controlWords,
      Frame.initial_eval,constants,Fin.val_natAdd,Fin.val_castAdd,ParseBatchCounts.value_encode] at val
    have addr : controlsBase dest m C J A+i.val =
      dest+m*3+RoutingOutputs.count m C J A+(C+(J+C)+i.val) := by dsimp [controlsBase,bases,RoutingOutputs.count]; omega
    exact addr ▸ val
  · have val := data (Fin.natAdd (C+(J+C)) (Fin.natAdd v i))
    simp only [privateControls,GeometryOutput.prepend_rest,joinedControls_rest,Fin.val_natAdd] at val
    have addr : packetBase dest m C J A v+i.val =
      dest+m*3+RoutingOutputs.count m C J A+(C+(J+C)+(v+i.val)) := by
      dsimp [packetBase,controlsBase,bases,RoutingOutputs.count]; omega
    exact addr ▸ val

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end
