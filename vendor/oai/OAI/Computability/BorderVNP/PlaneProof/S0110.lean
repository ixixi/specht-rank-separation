module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0102
public import OAI.Computability.BorderVNP.PlaneProof.S0047
public import OAI.Computability.BorderVNP.PlaneProof.S0006
public import OAI.Computability.BorderVNP.PlaneProof.S0103
public import OAI.Computability.BorderVNP.PlaneProof.S0082
public import Mathlib.Data.Nat.BinaryRec
public import OAI.Computability.BorderVNP.PlaneProof.S0075
public import Mathlib.Tactic.GCongr
public import Mathlib.Data.List.TakeDrop
public import OAI.Computability.BorderVNP.PlaneProof.S0018

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenPackMotions

/-!
# Choosing whole-pack motions from actual sorted bin populations

The chosen motion for a pack acts jointly on all of its cables. Tags of
different input packs remain independent until their disjoint union is
formed. Its integer bin population is exactly the sum of the individual
moved populations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Crossing Epoch SeedIntervals Packing
open scoped BigOperators Classical

variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) {A M : Type} [Fintype M]
variable (movedBin : ∀ i, M → (input i).layout.Edge → Option A)

/-- The bin of a cable in the moved disjoint union; its copy tag determines
which of the selected whole-pack motions acts on it. -/
def jointBin (ω : Fin copies → M) : (parallelPacks input).layout.Edge → Option A :=
  fun c => movedBin c.1 (ω c.1) c.2

omit [Fintype M] in
/-- Populations of the moved copies add exactly before matching. -/
theorem joint_count (ω : Fin copies → M) (a : A) :
    count (parallelPacks input).layout (jointBin input movedBin ω) a =
      ∑ i, count (input i).layout (movedBin i (ω i)) a := by
  simp only [count_eq_sum]
  exact Fintype.sum_sigma (fun z : Σ i, (input i).layout.Edge =>
    if movedBin z.1 (ω z.1) z.2 = some a then (input z.1).layout.width z.2 else 0)

/-- The bin mean in (6.2), as the average of the expected actual cable counts. -/
noncomputable def binMean (prob : Fin copies → M → ℝ) (a : A) : ℝ :=
  (∑ i, motionMean prob (fun l m b => (count (input l).layout (movedBin l m) b : ℝ)) i a) / copies

/-- Actual independent whole-pack motions can achieve (6.2) on the disjoint
union's sorted-bin populations. No independence within a pack is required. -/
theorem choose_motions [NeZero copies] [Fintype A] (prob : Fin copies → M → ℝ)
    (hpos : ∀ i m, 0 ≤ prob i m) (hprob : ∀ i, ∑ m, prob i m = 1)
    {tiles radius : ℝ} (ht : 0 ≤ tiles) (hr : 0 ≤ radius)
    (hbound : ∀ i m, tiles * binEnergy (fun a => (count (input i).layout (movedBin i m) a : ℝ)) ≤ radius^2) :
    ∃ ω : Fin copies → M, Real.sqrt tiles *
      Real.sqrt (binEnergy (fun a => count (parallelPacks input).layout (jointBin input movedBin ω) a / copies -
        binMean input movedBin prob a)) ≤ radius / Real.sqrt copies := by
  obtain ⟨ω,hω⟩ := exists_concentrated_motions prob hpos hprob
    (fun i m a => (count (input i).layout (movedBin i m) a : ℝ)) ht hr hbound
  refine ⟨ω, ?_⟩
  simp only [binMean, joint_count, Nat.cast_sum, Fintype.card_fin] at *
  exact hω

variable {Q : Type*} [PseudoMetricSpace Q]

omit [Fintype M] in
/-- Length in the moved disjoint union is the sum of the individual moved
charged lengths. -/
theorem joint_length (ω : Fin copies → M) (place : ∀ i, M → (input i).layout.Site → Q) :
    chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
      (fun c => (jointBin input movedBin ω c).isSome) =
      ∑ i, chargedLength (input i).layout (place i (ω i)) (fun c => (movedBin i (ω i) c).isSome) := by
  unfold chargedLength
  exact Fintype.sum_sigma (fun c : Σ i, (input i).layout.Edge =>
    if (movedBin c.1 (ω c.1) c.2).isSome then ((input c.1).layout.width c.2 : ℝ) *
      dist (place c.1 (ω c.1) ((input c.1).layout.src c.2)) (place c.1 (ω c.1) ((input c.1).layout.dst c.2))
    else 0)

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochSewnRecords

/-!
# Local physical size after joint histogram sewing

The new end of a hook is charged to the original cable end exposed there.
Every old endpoint is counted at its own position, even for an uncharged
nonlocal cable. Each nearby seed contributes the fixed cost of its public
profile and, in expanded mode, a linear cost in its matched blocks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped Classical

private theorem ite_record_mono (w : ℕ) {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    (if p then w else 0) ≤ if q then w else 0 := by by_cases hp : p <;> simp [hp,h]

private theorem tested_mono {E : Type*} [Fintype E] (w : E → ℕ) {p q : E → Prop}
    (h : ∀ x, p x → q x) : testedWidth w p ≤ testedWidth w q :=
  sum_le_sum fun x _ => ite_record_mono _ (h x)

private theorem tested_keep_le {E : Type*} [Fintype E] (w : E → ℕ) (S : Finset E)
    {p : {x : E // x ∉ S} → Prop} {q : E → Prop} (h : ∀ x, p x → q x.val) :
    testedWidth (fun x => w x.val) p ≤ testedWidth w q := by
  classical
  refine (tested_mono _ h).trans ?_
  let f (x : E) := if q x then w x else 0
  change (∑ x : {x : E // x ∉ S}, f x.val) ≤ ∑ x, f x
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => x ∉ S) f]
  exact Nat.le_add_right _ _

private theorem sew_tested_sums {U V A : Type} [Fintype U] [Fintype V] [Fintype A]
    {E : A → Type} [∀ a, Fintype (E a)] (w : U ⊕ (V ⊕ Σ a, E a) → ℕ)
    (p : U ⊕ (V ⊕ Σ a, E a) → Prop) :
    testedWidth w p =
      testedWidth (fun u => w (.inl u)) (fun u => p (.inl u)) +
      testedWidth (fun v => w (.inr (.inl v))) (fun v => p (.inr (.inl v))) +
      ∑ a, testedWidth (fun e => w (.inr (.inr ⟨a,e⟩))) (fun e => p (.inr (.inr ⟨a,e⟩))) := by
  simp only [testedWidth,Fintype.sum_sum_type,Fintype.sum_sigma,add_assoc]

variable {D m : ℕ} {K : Type*} [Field K] {P : Type*} [Fintype P] {bits : P → ℕ}
    {A : Type} [Fintype A] (e : PaidIdentity K D m) (j : A → ℕ)
    {p : Pack D P bits K} (t : AddressPartition p.layout A)
    (b : ∀ a, Bundle p.layout (t.part a) (j a*m)) (q : ProfileCounts e j)

/-- The public history at each original site remains accessible there. A new
box has its own record and no previous local history. -/
def sewnPrior (prior : p.layout.Site → ℕ) : (sewnProfile e j t b q).Site → ℕ :=
  Sum.elim prior (fun _ => 0)

/-- In a new bank site, one use is charged for each copy of the represented
term. Private data at retained sites are carried to the actual output layout. -/
def sewnPayload (payload : p.layout.Site → ℕ) : (sewnProfile e j t b q).Site → ℕ :=
  Sum.elim payload (fun z => bankUses e (j z.1) (q z.1).val z.2)

/-- Tile record cost of an actual replacement. The hypotheses specify the
locality of old sites, hook ends and inserted seed boxes. -/
theorem sewnProfile_records_le (expanded : Bool) (prior payload : p.layout.Site → ℕ)
    (region : p.layout.Site → Prop) (near : Finset A)
    (post : (sewnProfile e j t b q).Site → Prop)
    (hold : ∀ v, post (.inl v) → region v)
    (hhook : ∀ k, post (.inr ((t.parallel (seedNetwork e j t b q)).attach k)) →
      region (oldHookSite p.layout t.selected k))
    (hnew : ∀ a v, post (.inr ⟨a,v⟩) → a ∈ near) :
    localRecords (sewnProfile e j t b q) expanded (sewnPrior e j t b q prior)
      (sewnPayload e j t b q payload) post ≤
      3 * localRecords p.layout expanded prior payload region +
      ∑ a ∈ near, (profileDescriptorBound e + if expanded then profilePayloadBound e * j a else 0) := by
  classical
  let N := p.layout
  let G := seedNetwork e j t b q
  let S := sewnProfile e j t b q
  let bo (v : N.Site) := boxCost expanded (prior v) (payload v)
  let bn (a : A) (v : (G a).Site) := recordCost expanded (bankUses e (j a) (q a).val v)
  let ho (k : N.CutPorts t.selected) := recordCost expanded (N.cutWidths t.selected k)
  let eo (c : N.Edge) := recordCost expanded (N.width c)
  let en (a : A) (c : (G a).Edge) := recordCost expanded ((G a).width c)
  let ew (c : S.Edge) := recordCost expanded (S.width c)
  let pw (i : P) := recordCost expanded (bits i)
  let pin (a : A) (v : (G a).Site) := post (.inr ⟨a,v⟩)
  let new (a : A) := testedWidth (bn a) (pin a) +
    testedWidth (en a) (fun c => pin a ((G a).src c)) +
    testedWidth (en a) (fun c => pin a ((G a).dst c))
  let hout (k : N.CutPorts t.selected) := post (.inl (oldHookSite N t.selected k))
  let hin (k : N.CutPorts t.selected) := post (.inr ((t.parallel G).attach k))
  let keep (get : N.Edge → N.Site) := testedWidth (fun c : {c : N.Edge // c ∉ t.selected} => eo c.val)
    (fun c => post (.inl (get c.val)))
  have hbox : testedWidth bo (fun v => post (.inl v)) ≤ testedWidth bo region := tested_mono _ hold
  have hp : testedWidth pw (fun i => post (.inl (N.attach i))) ≤
      testedWidth pw (fun i => region (N.attach i)) := tested_mono _ (fun i => hold _)
  have hk (get : N.Edge → N.Site) : keep get ≤ testedWidth eo (fun c => region (get c)) :=
    tested_keep_le eo t.selected (fun c => hold _)
  have hook0 : testedWidth ho hout ≤ endRecords N expanded region :=
    (tested_mono _ (fun k => hold (oldHookSite N t.selected k))).trans (hook_records_le _ _ _ _)
  have hook1 : testedWidth ho hin ≤ endRecords N expanded region :=
    (tested_mono _ hhook).trans (hook_records_le _ _ _ _)
  have hh (a : A) : new a ≤ if a ∈ near then
      profileDescriptorBound e + (if expanded then profilePayloadBound e * j a else 0) else 0 := by
    by_cases ha : a ∈ near
    · rw [ite_eq_left ha]
      refine le_trans ?_ (seed_internal_records_le e expanded (j a) (q a).val (profileCounts_total e j q a))
      have full {E : Type} [Fintype E] (w : E → ℕ) (test : E → Prop) : testedWidth w test ≤ ∑ x, w x :=
        sum_le_sum fun x _ => by change (if test x then w x else 0) ≤ w x; split_ifs <;> omega
      change testedWidth _ _ + testedWidth _ _ + testedWidth _ _ ≤ (∑ v, bn a v) + 2 * ∑ c, en a c
      have h1 := full (bn a) (pin a)
      have h2 := full (en a) (fun c => pin a ((G a).src c))
      have h3 := full (en a) (fun c => pin a ((G a).dst c))
      omega
    · have hn (v) : ¬pin a v := fun h => ha (hnew a v h)
      simp [new,testedWidth,hn,ha]
  have hall : (∑ a, new a) ≤ ∑ a ∈ near,
      (profileDescriptorBound e + if expanded then profilePayloadBound e * j a else 0) :=
    (sum_le_sum (s := univ) fun a _ => hh a).trans_eq (by rw [←sum_filter,filter_mem_eq_inter,univ_inter])
  have src := sew_tested_sums ew (fun c => post (S.src c))
  have dst := sew_tested_sums ew (fun c => post (S.dst c))
  change testedWidth ew (fun c => post (S.src c)) =
    testedWidth ho hout + keep N.src + ∑ a, testedWidth (en a) (fun c => pin a ((G a).src c)) at src
  change testedWidth ew (fun c => post (S.dst c)) =
    testedWidth ho hin + keep N.dst + ∑ a, testedWidth (en a) (fun c => pin a ((G a).dst c)) at dst
  have site : testedWidth (fun v => boxCost expanded (sewnPrior e j t b q prior v)
      (sewnPayload e j t b q payload v)) post = testedWidth bo (fun v => post (.inl v)) +
      ∑ a, testedWidth (bn a) (pin a) := by
    change (∑ v : N.Site ⊕ Σ a, (G a).Site, if post v then boxCost expanded
      (sewnPrior e j t b q prior v) (sewnPayload e j t b q payload v) else 0) = _
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp [testedWidth,bo,bn,pin,boxCost,sewnPrior,sewnPayload,Sum.elim]
    congr 1
  change testedWidth _ post + testedWidth ew _ + testedWidth ew _ + testedWidth pw _ ≤ _
  rw [site,src,dst]
  dsimp only [new] at hall
  rw [sum_add_distrib,sum_add_distrib] at hall
  change _ ≤ 3 * (testedWidth bo region + testedWidth eo (fun c => region (N.src c)) +
    testedWidth eo (fun c => region (N.dst c)) + testedWidth pw (fun i => region (N.attach i))) + _
  change testedWidth ho hout ≤ testedWidth eo (fun c => region (N.src c)) +
    testedWidth eo (fun c => region (N.dst c)) at hook0
  change testedWidth ho hin ≤ testedWidth eo (fun c => region (N.src c)) +
    testedWidth eo (fun c => region (N.dst c)) at hook1
  have hs := hk N.src
  have hd := hk N.dst
  change _ + testedWidth pw (fun i => post (.inl (N.attach i))) ≤ _
  omega

end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedStableCableOffset

/-! # The stable scatter circuit returns the allocator's actual cable offset -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Names

open Crossing Shortening.SeedIntervals PackedHistogram ParseBatchSort
open scoped Classical

variable {D b k w : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (rows : N.Edge ↪ Fin (2^b)) {A : Type} (bin : N.Edge → Option A)

/-- Reordering a sparse descriptor array by its input-dependent bin and stable public row ID,
scanning it, and returning the offsets to public order computes the physical dense allocator.
Holes are free to carry any address bits and have zero width. -/
theorem stableOffset_eq_dense (x : Stable.Input b k w → Bool)
    (fits : ∀ a, bucket (Stable.key x) (Stable.weight x) a < 2^w)
    (width : ∀ e, Stable.weight x (rows e) = N.width e)
    (hole : ∀ u, u ∉ Set.range rows → Stable.weight x u = 0)
    (hkey : ∀ e f, Stable.key x (rows e) = Stable.key x (rows f) ↔ bin e = bin f)
    (e : N.Edge) (a : A) (hi : bin e = some a) :
    value (fun j => (Stable.frame b k w).eval x (rows e,j)) =
      cableOffset (denseLayout N rows) (bin ∘ (denseSlot N rows).symm) a (denseSlot N rows e) := by
  rw [Stable.frame_value x fits, denseOffset]
  symm
  apply Fintype.sum_of_injective rows rows.injective
  · intro u hu
    simp [hole u hu]
  · intro f
    simp only [width, hkey, hi]

end Packing.Names

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenStaticRowsAccess

/-!
# Accessing the static rows of the sewn pack

Old intervals retain their own sites. Each chosen prefix supplies one hook
at each old end, terminating at the appropriate signed terminal in the
seed bank. Inside the bank the endpoints are fixed and only widths depend
on the histogram counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable {nSites nEdges nSeeds : ℕ}
variable (oldSite : p.layout.Site ↪ Fin nSites) (oldEdge : p.layout.Edge ↪ Fin nEdges)
variable (seed : A ↪ Fin nSeeds)

/-- Arithmetic address of an interval in the old-band rectangle. -/
def bandAddress (c : p.layout.Edge × Band D) : ℕ := (bandRow D c.2).val + (2*D+1)*(oldEdge c.1).val

omit [NeZero D] [Fintype A] in
/-- Static site names keep the old site numbers and shift seed sites into fixed bank rectangles. -/
theorem siteRow_old (v : p.layout.Site) :
    (siteRows e p oldSite seed (.inl v)).val = (oldSite v).val := rfl

omit [NeZero D] [Fintype A] in
/-- Arithmetic address of a seed's site in the fixed paid bank. -/
theorem siteRow_seed (a : A) (v : TemplateSite e) :
    (siteRows e p oldSite seed (.inr ⟨a,v⟩)).val =
      nSites + ((Fintype.equivFin (TemplateSite e) v).val + Fintype.card (TemplateSite e)*(seed a).val) := rfl

/-- Every selected cable has exactly these two reserved hook addresses. -/
theorem hookRows (c : ↥((partition p.layout bin perm m).selected)) :
    (edgeRows e p bin perm oldEdge seed (.inl (.inl c))).val = bandAddress p oldEdge c.val ∧
      (edgeRows e p bin perm oldEdge seed (.inl (.inr c))).val =
        nEdges*(2*D+1) + bandAddress p oldEdge c.val := ⟨rfl,rfl⟩

/-- Arithmetic address of an unselected band, after both hook rectangles. -/
theorem retainedRow (c : {c : (layout p.layout bin perm m).Edge // c ∉ (partition p.layout bin perm m).selected}) :
    (edgeRows e p bin perm oldEdge seed (.inr (.inl c))).val =
      (nEdges*(2*D+1)+nEdges*(2*D+1)) + bandAddress p oldEdge c.val := rfl

/-- Arithmetic address of a bank edge, after the two hook rectangles and retained-band rectangle. -/
theorem bankRow (a : A) (c : TemplateEdge e) :
    (edgeRows e p bin perm oldEdge seed (.inr (.inr ⟨a,c⟩))).val =
      (nEdges*(2*D+1)+nEdges*(2*D+1)) + (nEdges*(2*D+1) +
        ((Fintype.equivFin (TemplateEdge e) c).val + Fintype.card (TemplateEdge e)*(seed a).val)) := rfl

/-- Fixed initial site of a selector spoke, bank feeder, or original paid-network wire. -/
def templateSrc : TemplateEdge e → TemplateSite e
  | .inl _ => .inl ()
  | .inr (.inl (_,u)) => .inr (.inl u)
  | .inr (.inr ⟨a,z⟩) => .inr (.inr ⟨a,(e.net a).src z⟩)

/-- Fixed destination site of a selector spoke, bank feeder, or original paid-network wire. -/
def templateDst : TemplateEdge e → TemplateSite e
  | .inl u => .inr (.inl u)
  | .inr (.inl (a,u)) => .inr (.inr ⟨a,(e.net a).attach u⟩)
  | .inr (.inr ⟨a,z⟩) => .inr (.inr ⟨a,(e.net a).dst z⟩)

/-- The exact width formula for the three cable kinds in a bank template. -/
def templateWidth (j : ℕ) (histogram : Fin e.count → ℕ) : TemplateEdge e → ℕ
  | .inl _ => j * Nat.clog 2 e.count
  | .inr (.inl (a,_)) => histogram a * m
  | .inr (.inr ⟨a,z⟩) => histogram a * (e.net a).width z

variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- Source, destination and width accessors for retained old bands in the actual sewn layout. -/
theorem retained_fields
    (c : {c : (layout p.layout bin perm m).Edge // c ∉ (partition p.layout bin perm m).selected}) :
    let L := (output e p bin perm positive first q).layout
    let z : L.Edge := .inr (.inl c)
    L.src z = .inl (p.layout.src c.val.1) ∧ L.dst z = .inl (p.layout.dst c.val.1) ∧
      L.width z = (layout p.layout bin perm m).width c.val := ⟨rfl,rfl,rfl⟩

/-- All bank endpoint and width columns come from the fixed template and actual public histogram. -/
theorem bank_fields (a : A) (u : TemplateEdge e) :
    let L := (output e p bin perm positive first q).layout
    let z : L.Edge := .inr (.inr ⟨a,u⟩)
    L.src z = .inr ⟨a,templateSrc e u⟩ ∧ L.dst z = .inr ⟨a,templateDst e u⟩ ∧
      L.width z = templateWidth e (blocks p.layout bin perm m a) (q a).val u := by
  rcases u with _ | ⟨u,v⟩ | ⟨u,z⟩ <;> exact ⟨rfl,rfl,rfl⟩

/-- The global hook name of one concrete selected cable endpoint. -/
noncomputable def seedHook (a : A) (d : Fin D) (c : {c : p.layout.Edge // bin c = some (perm d a)})
    (source : Bool) : EdgeShape e p bin perm :=
  .inl ((partition p.layout bin perm m).includePort a (cutSlot p.layout bin perm m a d c source))

/-- The public endpoint row gives the exact attachment sites and width of its sewn hook.
In particular no inverse search over the selected cables is needed at a terminal. -/
theorem hook_fields (binName : A → ℕ) (a : A) (d : Fin D)
    (c : {c : p.layout.Edge // bin c = some (perm d a)}) (source : Bool) :
    let L := (output e p bin perm positive first q).layout
    let z := seedHook e p bin perm a d c source
    L.src z = .inl (if source then p.layout.src c.val else p.layout.dst c.val) ∧
      L.dst z = .inr ⟨a,.inr (.inl (d, if source then positive c.val else !(positive c.val)))⟩ ∧
      L.width z = (descriptor p.layout bin perm m binName c (some (d,true))).span := by
  let t := partition p.layout bin perm m
  let j := blocks p.layout bin perm m
  let b := bundle p.layout bin perm m positive
  let G := seedNetwork e j (p := pieces (m := m) p bin perm) t b q
  have hg := t.attach_include G a (cutSlot p.layout bin perm m a d c source)
  refine ⟨?_,?_,?_⟩
  · cases source <;> rfl
  · change Sum.inr ((t.parallel G).attach (t.includePort a (cutSlot p.layout bin perm m a d c source))) = _
    rw [hg]
    cases source <;> rfl
  · cases source <;> exact descriptor_width p.layout bin perm m binName c (some (d,true))

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellReportedWord

/-! # Verifying a binary subtotal against the final one-hot prefix row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open Profile (data)

private theorem word_cons (b : ℕ → Bool) (i : ℕ) (is : List ℕ) :
    word b (i::is) = Nat.bit (b i) (word b is) := by
  cases h : b i <;> simp [word, Nat.bit, h, Nat.add_comm]

/-- A binary subtotal fits in its declared number of bits. -/
theorem word_bound (b : ℕ → Bool) (is : List ℕ) : word b is < 2 ^ is.length := by
  induction is with
  | nil => simp [word]
  | cons i is ih =>
    simp only [List.length_cons, Nat.pow_succ, word]
    split <;> omega

/-- The digit at each valid index is exactly the named bit in the original bank. -/
theorem word_digit (b : ℕ → Bool) (is : List ℕ) (i : ℕ) (h : i < is.length) :
    (word b is).testBit i = b is[i] := by
  induction is generalizing i with
  | nil => simp at h
  | cons a is ih =>
    rw [word_cons]
    cases i with
    | zero => simp
    | succ i => simpa [Nat.testBit_bit_succ] using ih i (by simpa using h)

/-- Check every supplied digit against the corresponding bit of the candidate integer. -/
def digitChecks (off : ℕ) (bits : List ℕ) (k : NatExpr) : Term :=
  Term.all (bits.zipIdx.map fun bi =>
    (Term.wire (.lit (off+bi.1))).equal (.paramBit k (.lit bi.2)))

/-- Provided the candidate fits the binary field, the checks are equivalent to
equality with the proposed subtotal. -/
theorem digitChecks_correct (off : ℕ) (bits : List ℕ) (k : NatExpr) (e : List ℕ)
    (b : ℕ → Bool) (hk : k.eval e < 2 ^ bits.length) :
    (digitChecks off bits k).eval e b = true ↔ word (data off b) bits = k.eval e := by
  simp only [digitChecks, Term.eval_all, List.all_eq_true, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, Term.eval_equal, Term.eval, NatExpr.eval]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < bits.length
    · rw [word_digit _ _ _ hi]
      exact of_decide_eq_true (h (bits[i], i) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)))
    · have hp : 2 ^ bits.length ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow ((word_bound ..).trans_le hp), Nat.testBit_lt_two_pow (hk.trans_le hp)]
  · intro h
    rintro ⟨a,i⟩ hm
    have hx := List.mem_zipIdx_iff_getElem?.mp hm
    have hi : i < bits.length := by
      by_contra! hg
      simp [List.getElem?_eq_none_iff.mpr hg] at hx
    have ha : bits[i] = a := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hx)
    apply decide_eq_true
    change b (off+a) = (k.eval e).testBit i
    rw [← h, word_digit _ _ _ hi, ha]
    rfl

/-- If candidate `k` is marked, the reported binary count must equal `k`.
Counts beyond the range of the reported field are rejected. -/
def finishCount (base off cap : ℕ) (bits : List ℕ) : Stmt :=
  let k := NatExpr.index 0
  let flag := Prefix.flagTerm base cap (.lit cap) k
  .loop (.lit (cap+1)) (.ifEq (.sub k (.lit (min cap (2^bits.length-1)))) (.lit 0)
    (flag.implies (digitChecks off bits k)).guard flag.not.guard)

/-- The final one-hot row can contain a true bit only at the reported count. -/
theorem finishCount_checks (base off cap : ℕ) (bits : List ℕ) (e : List ℕ) :
    Profile.Tests (finishCount base off cap bits) e (fun b =>
      ∀ k ≤ cap, b (Prefix.address base cap cap k) = true → word (data off b) bits = k) := by
  apply Prefix.checks_congr (loop_checks (.lit (cap+1)) _ e (fun k b =>
    decide (b (Prefix.address base cap cap k) = true → word (data off b) bits = k)) ?_)
  · intro b
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, NatExpr.eval, Nat.lt_succ_iff, decide_eq_true_eq]
  · intro k hk ops st v
    have hk' : k ≤ cap := Nat.le_of_lt_succ hk
    by_cases h : k < 2 ^ bits.length
    · have hle : k - min cap (2 ^ bits.length - 1) = 0 := by omega
      simp only [Stmt.expand, NatExpr.eval, List.getD_cons_zero, hle, ite_true, Term.value_guard]
      have hd := digitChecks_correct off bits (.index 0) (k::e) (lookup v) h
      have he : (Term.implies (Prefix.flagTerm base cap (.lit cap) (.index 0))
            (digitChecks off bits (.index 0))).eval (k::e) (lookup v) =
          decide (lookup v (Prefix.address base cap cap k) = true → word (data off (lookup v)) bits = k) := by
        apply Bool.eq_iff_iff.mpr
        cases hb : lookup v (Prefix.address base cap cap k) <;>
          simp [Term.implies, Term.eval, Prefix.flagTerm, Prefix.address, NatExpr.eval] at hb ⊢ <;>
          simp [hb, hd, NatExpr.eval]
      rw [he]
    · have hne : k - min cap (2 ^ bits.length - 1) ≠ 0 := by
        have : 0 < (2:ℕ)^bits.length := Nat.pow_pos (by decide)
        omega
      have hbad : word (data off (lookup v)) bits ≠ k := by
        have := word_bound (data off (lookup v)) bits
        omega
      simp only [Stmt.expand, NatExpr.eval, List.getD_cons_zero, hne, ite_false, Term.value_guard]
      simp [Term.eval, Prefix.flagTerm, Prefix.address, NatExpr.eval, hbad]

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellProfileCompact

/-! # Public size of the serialized private profile generator

The descriptor stores syntax for each term and route. Its number of tags is independent
of the number of copies and of the number of lanes on a route. Numeric fields contribute
their binary lengths. Copy, candidate and lane repetitions are generated privately.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

@[simp] theorem NatExpr.mass_weaken (a : NatExpr) : a.weaken.mass = a.mass := by
  induction a <;> simp [weaken,mass, *]

@[simp] theorem Term.mass_weaken (a : Term) : a.weaken.mass = a.mass := by
  induction a <;> simp [weaken,mass, *]

@[simp] theorem Term.mass_equal (a b : Term) : (a.equal b).mass = 2*a.mass+2*b.mass+5 := by
  simp [equal,mass]; omega

@[simp] theorem Term.mass_any (xs : List Term) : (Term.any xs).mass = (xs.map Term.mass).sum+xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons t ts ih => simp [Term.any,Term.mass] at ih ⊢; omega

namespace Prefix

@[simp] theorem mass_flagTerm (base cap : ℕ) (i k : NatExpr) :
    (flagTerm base cap i k).mass = 6+i.mass+k.mass := by
  simp [flagTerm,Term.mass,NatExpr.mass]; omega

/-- All rows reuse the same initialization program. -/
theorem initGen_mass_le (base cap : ℕ) : (initGen base cap).mass ≤ 300 := by
  let f := flagTerm base cap (.lit 0) (.index 0)
  have h := f.guard_mass_le
  have h' := f.not.guard_mass_le
  change 2+(3+f.guard.mass+f.not.guard.mass) ≤ 300
  simp [f,Term.mass,NatExpr.mass] at h h' ⊢
  omega

/-- A symbolic single-row check has fixed syntax outside the two copies of the
compiled match test. The size bound includes all gate expansion and temporary reads. -/
theorem stepGen_mass_le (base cap : ℕ) (i : NatExpr) (m : Term) :
    (stepGen base cap i m).mass ≤ 2000+160*i.mass+120*m.mass := by
  let k := NatExpr.index 0
  let a := rowTest base cap i.weaken k m.weaken (.lit false)
  let b := rowTest base cap i.weaken k m.weaken (flagTerm base cap i.weaken (.sub k (.lit 1)))
  have ha := a.guard_mass_le
  have hb := b.guard_mass_le
  change 2+(3+a.guard.mass+b.guard.mass) ≤ _
  simp only [a,b,k,rowTest,Term.mass_equal,Term.mass,mass_flagTerm,NatExpr.mass,
    Term.mass_weaken,NatExpr.mass_weaken] at ha hb ⊢
  omega

/-- Prefix initialization and all transitions occupy a single compact program even
when the number of prefix flags grows quadratically. -/
theorem generator_mass_le (base copies cap : ℕ) (m : NatExpr → Term) :
    (generator base copies cap m).mass ≤ 2500+120*(m (.index 0)).mass := by
  have h := initGen_mass_le base cap
  have h' := stepGen_mass_le base cap (.index 0) (m (.index 0))
  simp only [NatExpr.mass] at h'
  simp only [generator,Stmt.mass,NatExpr.mass]; omega

end Prefix

namespace Profile

open Prefix

private theorem mass_wordIs («as» : List NatExpr) (j D : ℕ) (h : ∀ a ∈ «as», a.mass ≤ D) :
    (wordIs «as» j).mass ≤ (10+2*D)*«as».length+1 := by
  induction «as» generalizing j with
  | nil => simp [wordIs,Term.mass]
  | cons a «as» ih =>
    have he := ih (j/2) (fun b hb => h _ (.tail _ hb))
    have hf := h a List.mem_cons_self
    simp only [wordIs,Term.mass,Term.mass_equal,List.length_cons,Nat.mul_succ]; omega

private theorem mass_selector (off : ℕ) (p : Port) (w t depth : ℕ) :
    (selectTerm off p w t (.index depth)).mass ≤ 40*w+1 := by
  apply (mass_wordIs _ t 15 ?_).trans
  · simp
  · intro a ha; obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
    simp [portExpr,Port.expr,NatExpr.mass]

private theorem mass_range (off copies : ℕ) (s : Port) (w terms : ℕ) :
    (rangeGen off copies s w terms).mass ≤ 600*(w+1)*(terms+1) := by
  let ts := (List.range terms).map fun t => selectTerm off s w t (.index 0)
  have h := (Term.any ts).guard_mass_le
  have ht := sum_map_le ts Term.mass (40*w+1) (fun x hx => by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx; exact mass_selector ..)
  have hl : ts.length = terms := by simp [ts]
  rw [Term.mass_any,hl] at h
  rw [hl] at ht
  change 2+(Term.any ts).guard.mass ≤ _
  nlinarith

private theorem mass_term (base off copies : ℕ) (s : Port) (w t adv : ℕ) :
    (termGen base off copies s w t adv).mass ≤ 6000*(w+1) := by
  let origin := termBase base copies t
  have h := generator_mass_le origin copies copies (selectTerm off s w t)
  have hs := mass_selector off s w t 0
  have hfin : ((if adv ≤ copies then flagTerm origin copies (.lit copies) (.lit adv)
      else .lit false).guard).mass ≤ 114 := by
    split <;> apply (Term.guard_mass_le _).trans <;> simp [Term.mass,NatExpr.mass]
  change 1+_+_ ≤ _
  dsimp only [origin] at h hfin
  omega

private theorem mass_route (base off copies : ℕ) (s : Port) (w terms : ℕ) (r : Route) :
    (routeGen base off copies s w terms r).mass ≤ 2000*(w+1) := by
  have h := (laneTest base off copies s w r).guard_mass_le
  have hs := mass_selector off s w r.term 2
  simp only [laneTest,Term.implies,Term.mass,Term.mass_equal,mass_flagTerm,NatExpr.mass,
    portExpr,Port.expr] at h
  have ht := (Term.lit (decide (r.term < terms))).guard_mass_le
  simp only [Term.mass] at ht
  simp only [routeGen,Stmt.mass,NatExpr.mass,laneTest,Term.implies,portExpr,Port.expr]; omega

/-- Static syntax is linear in the selector bit width and in the number of term
and route records, independently of copies, histogram counts and route lane counts. -/
theorem profileGen_mass_le (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ) (routes : List Route) :
    (profileGen base off copies s w hist routes).mass ≤ 10000*(w+1)*(hist.length+routes.length+1) := by
  have h₀ := mass_range off copies s w hist.length
  have h₁ := sum_map_le hist.zipIdx (fun p => (termGen base off copies s w p.2 p.1).mass)
    (6000*(w+1)) (fun p _ => mass_term ..)
  have h₂ := sum_map_le routes (fun r => (routeGen base off copies s w hist.length r).mass)
    (2000*(w+1)) (fun r _ => mass_route ..)
  simp only [List.length_zipIdx] at h₁
  simp only [profileGen,Stmt.mass,mass_sequence,List.map_map,Function.comp_def,List.length_map,List.length_zipIdx]
  nlinarith

/-- The actual public serialization has only logarithmic dependence on its largest
numeric field. The iteration counts themselves appear once in binary. -/
theorem profileGen_code_le (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ) (routes : List Route) :
    let P := profileGen base off copies s w hist routes
    P.code.length ≤ 10000*(w+1)*(hist.length+routes.length+1)*(2*P.field.size+10) :=
  (Stmt.code_length_le _).trans (Nat.mul_le_mul_right _ (profileGen_mass_le ..))

end Profile
end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellProfileAuxRow

/-!
# Private flag blocks with local scope

A sparse row guesses its own auxiliary block, checks the flags, then restores
the data bank before the next row. All following instructions, including
arbitrary further guesses, keep their original addressing convention.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro (Op)
open scoped Classical

/-- A local scratch block around a private checker, encoded using two loops.
The loop bodies have constant description length. -/
def localFlags (len : ℕ) (checker : Stmt) : Stmt :=
  .seq (.loop (.lit len) (.fixed .guess))
    (.seq checker (.loop (.lit len)
      (.seq (.fixed (.literal false)) (.seq (.fixed .nand) (.fixed .guard)))))

/-- The loops expand to the actual nondeterministic pushes and deterministic pops. -/
theorem expand_localFlags (len : ℕ) (checker : Stmt) (env : List ℕ) :
    (localFlags len checker).expand env =
      List.replicate len .guess ++ checker.expand env ++ CellMacro.discardBlock len := by
  simp [localFlags, Stmt.expand, NatExpr.eval, CellMacro.discardBlock,
    List.flatMap_def, List.map_const', List.append_assoc]

/-- Allocating and discharging `len` flags adds exactly thirteen binary
instruction symbols per slot to the private stream. -/
theorem work_localFlags (len : ℕ) (checker : Stmt) (env : List ℕ) :
    work (localFlags len checker) env = work checker env + 13 * len := by
  simp [localFlags, work_loop, NatExpr.eval, CellMacro.Op.bits, List.map_const']
  omega

/-- If passing flags imply validity, and a valid data bank has exactly one
passing finite flag vector, the scoped checker is an ordinary multiplicity-one
guard. It leaves both the sign and the original wire bank intact. -/
theorem localFlags_checks (len : ℕ) (checker : Stmt) (env : List ℕ)
    (aux pass : (ℕ → Bool) → Prop) (hchecker : Profile.Tests checker env aux)
    (hsound : ∀ (v : List Bool) (x : Fin len → Bool), aux (lookup (List.ofFn x ++ v)) → pass (lookup v))
    (hunique : ∀ v : List Bool, pass (lookup v) → ∃! x : Fin len → Bool, aux (lookup (List.ofFn x ++ v))) :
    Profile.Tests (localFlags len checker) env pass := by
  intro ops f v
  obtain ⟨canonical, he⟩ : ∃ canonical : Fin len → Bool, ∀ x : Fin len → Bool,
      aux (lookup (List.ofFn x ++ v)) ↔ pass (lookup v) ∧ x = canonical := by
    by_cases h : pass (lookup v)
    · obtain ⟨c, hc, hu⟩ := hunique v h
      exact ⟨c, fun x => ⟨fun hx => ⟨h, hu x hx⟩, fun ⟨_, hx⟩ => hx.symm ▸ hc⟩⟩
    · exact ⟨fun _ => false, fun x => by simp [h, mt (hsound v x) h]⟩
  rw [expand_localFlags, CellMacro.value_uniqueBlock len canonical (pass (lookup v))]
  · by_cases h : pass (lookup v)
    · cases f
      simp [h]
    · simp [h, CellMacro.value_failed]
  · intro x tail
    simpa only [he] using hchecker tail f (List.ofFn x ++ v)

/-- Compact scoped checker for a complete profile record. Auxiliary arrays
are never carried across a record boundary. -/
def profileRow (copies : ℕ) (selector : Port) (w : ℕ) (hist : List ℕ) (routes : List Route) : Stmt :=
  let len := Profile.auxSize copies hist.length
  localFlags len (Profile.profileGen 0 len copies selector w hist routes)

/-- Exact semantics of the scoped profile generator under arbitrary continuations. -/
theorem profileRow_checks (copies : ℕ) (selector : Port) (w : ℕ) (hist : List ℕ)
    (routes : List Route) (env : List ℕ) :
    Profile.Tests (profileRow copies selector w hist routes) env
      (fun bank => profileValid bank copies selector w hist routes) := by
  apply localFlags_checks _ _ _ _ _ (Profile.profileGen_checks 0 (Profile.auxSize copies hist.length) copies selector w hist routes env)
  · intro v x h
    exact ((Profile.accept_stack_iff copies selector w hist routes v x).mp h).1
  · intro v h
    let c := Profile.canonicalAux (lookup v) copies hist.length selector w
    refine ⟨c, (Profile.accept_stack_iff ..).mpr ⟨h, rfl⟩, ?_⟩
    intro x hx
    exact ((Profile.accept_stack_iff ..).mp hx).2

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellProfileBudget

/-! # A fixed polynomial private clock for a bounded profile record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix CellMacro

/-- All three integer fields in a port are bounded by the cell's expanded size. -/
def PortBound (M : ℕ) (p : CellSparse.Port) := p.base ≤ M ∧ p.copyStride ≤ M ∧ p.laneStride ≤ M

private theorem port_le {M off i k : ℕ} {p : CellSparse.Port} (hp : PortBound M p)
    (ho : off ≤ (M+1)^3) (hi : i ≤ M) (hk : k ≤ M) :
    off+p.atBit i k ≤ 4*(M+1)^3 := by
  calc
    _ ≤ (M+1)^3+(M+M*M+M*M) := by obtain ⟨_,_,_⟩ := hp; unfold Port.atBit; gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (M^3)]

private theorem flags_le {M base copies t i k : ℕ} (hb : base ≤ (M+1)^3) (hc : copies ≤ M) (ht : t ≤ M)
    (hi : i ≤ M) (hk : k ≤ M) : address (termBase base copies t) copies i k ≤ 4*(M+1)^3 := by
  calc
    _ ≤ (M+1)^3+M*((M+1)*(M+1))+M*(M+1)+M := by unfold termBase address; gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (M^3)]

/-- At scale `M` the complete profile check, including all decoded unary offsets, has
a fixed degree-nine private clock. No cost assumption about compiled tests is needed. -/
theorem budget_polynomial {base off copies w M : ℕ} {s : CellSparse.Port} {hist : List ℕ}
    {routes : List Route} (e : List ℕ) (hbase : base ≤ (M+1)^3) (hoff : off ≤ (M+1)^3)
    (hc : copies ≤ M) (hw : w ≤ M) (hh : hist.length ≤ M) (hr : routes.length ≤ M)
    (hs : PortBound M s)
    (hroute : ∀ r ∈ routes, r.term ≤ M ∧ r.lanes ≤ M ∧ PortBound M r.original ∧ PortBound M r.compact) :
    budget ((profileGen base off copies s w hist routes).expand e) ≤ 15000*(M+2)^9 := by
  let A := 4*(M+1)^3
  have ha : ReadBound base off copies s w hist.length routes A := by
    constructor
    · intro i hi k hk; exact port_le hs hoff (hi.le.trans hc) (hk.le.trans hw)
    · intro t ht i hi k hk
      exact flags_le hbase hc (ht.le.trans hh) (hi.trans hc) (hk.trans hc)
    · intro r hm i hi k hk j hj
      obtain ⟨ht,hl,hp,hp'⟩ := hroute r hm
      exact ⟨port_le hp hoff (hi.le.trans hc) (hj.le.trans hl), port_le hp' hoff (hk.trans hc) (hj.le.trans hl),
        flags_le hbase hc ht (hi.le.trans hc) (hk.trans hc)⟩
  apply (profileGen_budget_le _ _ _ _ _ _ _ e A M ha (fun r hm => (hroute _ hm).2.1)).trans
  let N := 40*(M+1)^2
  have hn : maxNodes w hist.length ≤ N := by
    change (40*w+40)*(hist.length+1) ≤ 40*(M+1)^2
    calc
      _ ≤ (40*M+40)*(M+1) := by gcongr
      _ = _ := by ring
  have htests : copies+hist.length*((copies+1)*(copies+1)+1)+routes.length*(1+copies*(copies+1)*M) ≤
      M+M*((M+1)*(M+1)+1)+M*(1+M*(M+1)*M) := by gcongr
  have hguard : guardCost A (maxNodes w hist.length) ≤ N*(A+N+20)+5 := by unfold guardCost; gcongr
  calc
    _ ≤ 5*(M+M*((M+1)*(M+1)+1)+M*(1+M*(M+1)*M))*(N*(A+N+20)+5)+2 := by gcongr
    _ ≤ _ := by
      dsimp [N,A]
      nlinarith only [Nat.zero_le M, Nat.zero_le (M^2), Nat.zero_le (M^3), Nat.zero_le (M^4),
        Nat.zero_le (M^5), Nat.zero_le (M^6), Nat.zero_le (M^7), Nat.zero_le (M^8), Nat.zero_le (M^9)]

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellGadgetAux

/-!
# Exact private counts of selected gadget positions

The cell counts every selected gadget ID over all physical factor occurrences.
The tally uses one flag for every prefix and candidate count and checks the
reported binary count against the active final flag. All slots in the guessed
square are forced by the original factor assignments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Gadget

/-- The indicator of selecting this ID at an actual occurrence. -/
def matchAt (D : Directory) (id : ℕ) (bank : ℕ → Bool) (i : ℕ) : Bool :=
  (D.occurrences[i]?).any (selected id bank)

/-- A prefix of the tally is exactly the number of selected occurrences in the list prefix. -/
theorem count_prefix (D : Directory) (id : ℕ) (bank : ℕ → Bool) {n : ℕ} (hn : n ≤ D.occurrences.length) :
    Prefix.count (matchAt D id bank) n =
      ((D.occurrences.take n).map (selected id bank)).count true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : n < D.occurrences.length := hn
    rw [Prefix.count, ih hn'.le, ← List.take_concat_get' D.occurrences n hn']
    simp only [List.map_append, List.map_singleton, List.count_append, matchAt, List.getElem?_eq_getElem hn',
      Option.any_some]
    cases selected id bank D.occurrences[n] <;> simp

/-- The final counter is the count in the original ordered occurrence scan. -/
theorem count_matches (D : Directory) (id : ℕ) (bank : ℕ → Bool) :
    Prefix.count (matchAt D id bank) D.occurrences.length =
      (D.occurrences.map (selected id bank)).count true := by
  simpa using count_prefix D id bank le_rfl

/-- Initialization, prefix transitions, and the reported multiplicity at the sole active final
flag. The data bank begins at `off` behind the allocated flags. -/
def Accept (cap off : ℕ) (bits : List ℕ) (id : ℕ) (D : Directory) (b : ℕ → Bool) : Prop :=
  Prefix.Valid cap cap (matchAt D id (Profile.data off b)) (fun i k => b (Prefix.address 0 cap i k)) ∧
    ∀ k ≤ cap, b (Prefix.address 0 cap cap k) = true → word (Profile.data off b) bits = k

/-- The tally checker fixes every flag and compares the supplied count to its true value. -/
theorem accept_iff (cap off : ℕ) (bits : List ℕ) (id : ℕ) (D : Directory) (b : ℕ → Bool) :
    Accept cap off bits id D b ↔
      word (Profile.data off b) bits = Prefix.count (matchAt D id (Profile.data off b)) cap ∧
      ∀ i ≤ cap, ∀ k ≤ cap, b (Prefix.address 0 cap i k) =
        decide (Prefix.count (matchAt D id (Profile.data off b)) i = k) := by
  let m := matchAt D id (Profile.data off b)
  rw [Accept, Prefix.valid_iff]
  constructor
  · rintro ⟨h, final⟩
    have hc := Prefix.count_le m cap
    exact ⟨final (Prefix.count m cap) hc (by rw [h cap le_rfl _ hc]; simp [m]), h⟩
  · rintro ⟨h, flags⟩
    refine ⟨flags, fun k hk hf => ?_⟩
    rw [flags cap le_rfl k hk, decide_eq_true_eq] at hf
    exact h.trans hf

/-- Physical row-major index of each flag in the square. -/
theorem flagAddress (cap : ℕ) (i k : Fin (cap+1)) :
    Prefix.address 0 cap i k = (finProdFinEquiv (i,k)).val := by
  change 0 + i.val * (cap+1) + k.val = k.val + (cap+1) * i.val
  ring

/-- The unique exhaustive physical bit vector of gadget-prefix flags. -/
def canonicalAux (D : Directory) (id : ℕ) (bank : ℕ → Bool)
    (q : Fin ((D.occurrences.length+1)*(D.occurrences.length+1))) : Bool :=
  let cap := D.occurrences.length
  let z := (finProdFinEquiv (m := cap+1) (n := cap+1)).symm q
  decide (Prefix.count (matchAt D id bank) z.1.val = z.2.val)

private theorem canonicalAux_at (D : Directory) (id : ℕ) (bank : ℕ → Bool)
    (i k : Fin (D.occurrences.length + 1)) :
    canonicalAux D id bank (finProdFinEquiv (i,k)) = decide (Prefix.count (matchAt D id bank) i = k) := by
  exact congrArg (fun z : Fin (D.occurrences.length+1) × Fin (D.occurrences.length+1) =>
    decide (Prefix.count (matchAt D id bank) z.1.val = z.2.val)) (finProdFinEquiv.symm_apply_apply (i,k))

/-- Reading the prepended square agrees with the original wire assignment after it.
The report passes precisely when it is the selected count, with exactly one full
auxiliary vector. -/
theorem accept_stack_iff (D : Directory) (id : ℕ) (bits : List ℕ) (v : List Bool)
    (x : Fin ((D.occurrences.length+1)*(D.occurrences.length+1)) → Bool) :
    let cap := D.occurrences.length
    Accept cap ((cap+1)*(cap+1)) bits id D (lookup (List.ofFn x ++ v)) ↔
      word (lookup v) bits = (D.occurrences.map (selected id (lookup v))).count true ∧
        x = canonicalAux D id (lookup v) := by
  let cap := D.occurrences.length
  let b := lookup (List.ofFn x ++ v)
  have hd : Profile.data ((cap+1)*(cap+1)) b = lookup v := funext (lookup_after_prefix x v)
  have hg (i k : Fin (cap+1)) : b (Prefix.address 0 cap i k) = x (finProdFinEquiv (i,k)) := by
    rw [flagAddress]
    exact lookup_prefix x v _
  change Accept cap ((cap+1)*(cap+1)) bits id D b ↔ _
  rw [accept_iff, hd, count_matches]
  apply and_congr_right
  intro _
  constructor
  · intro h
    funext q
    obtain ⟨⟨i,k⟩, rfl⟩ := (finProdFinEquiv (m := cap+1) (n := cap+1)).surjective q
    rw [canonicalAux_at, ← hg]
    exact h i (Nat.le_of_lt_succ i.isLt) k (Nat.le_of_lt_succ k.isLt)
  · rintro rfl i hi k hk
    let i' : Fin (cap+1) := ⟨i, Nat.lt_succ_of_le hi⟩
    let k' : Fin (cap+1) := ⟨k, Nat.lt_succ_of_le hk⟩
    exact (hg i' k').trans (canonicalAux_at ..)

end CellSparse.Gadget

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseSignedResult

/-!
# Signed denotation of a compact cell directory

A scan of the factor occurrences preserves the incoming guard and sign. The selected gadget
positions are counted only by their identifiers. A separate range check rejects a position
outside the reported vector, even if every in-range count is correct.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

private abbrev readObservation (bank : ℕ → Bool) (o : Occurrence) :=
  o.factor.observe bank o.offset o.copy

private theorem map_read_some {α β : Type*} (read : α → Option β) (xs : List α) (ys : List β)
    (h : xs.mapM read = some ys) : xs.map read = ys.map some := by
  induction xs generalizing ys with
  | nil => simpa using congrArg (Option.map (List.map some)) h
  | cons x xs ih =>
    cases hx : read x <;> cases hs : xs.mapM read <;> simp [hx, hs] at h
    subst ys
    simp [hx, ih _ hs]

private theorem all_present_iff {α β : Type*} (read : α → Option β) (xs : List α) :
    xs.all (fun x => (read x).isSome) = (xs.mapM read).isSome := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : read x <;> cases hs : xs.mapM read <;> simp [hx, hs, ih]

/-- Accumulate the presence and sign of all private factors, in directory order. -/
def Directory.factorFlags (D : Directory) (bank : ℕ → Bool) (f : Flags) : Flags :=
  D.occurrences.foldl (fun flags o => updateObservation (readObservation bank o) flags) f

private theorem fold_ok {α : Type*} (read : α → Option (Bool × Option ℕ)) (xs : List α) (f : Flags) :
    (xs.foldl (fun flags o => updateObservation (read o) flags) f).ok =
      (f.ok && xs.all (fun x => (read x).isSome)) := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.all_cons]
    exact Bool.and_assoc ..

/-- After an absent factor the success flag stays false, regardless of the incoming flags. -/
theorem factorFlags_none (D : Directory) (bank : ℕ → Bool) (f : Flags)
    (hobs : D.observations bank = none) : (D.factorFlags bank f).ok = false := by
  unfold Directory.factorFlags
  rw [fold_ok, all_present_iff]
  change (f.ok && (D.observations bank).isSome) = false
  simp [hobs]

private theorem fold_present (obs : List (Bool × Option ℕ)) (f : Flags) :
    (obs.map some).foldl (fun flags z => updateObservation z flags) f =
      ⟨f.ok, (obs.map Prod.fst).foldl Bool.xor f.minus⟩ := by
  induction obs generalizing f with
  | nil => rfl
  | cons z zs ih => simpa [updateObservation] using ih (updateObservation (some z) f)

/-- Successful reads retain the input guard and accumulate exactly the recorded sign bits. -/
theorem factorFlags_some (D : Directory) (bank : ℕ → Bool) (f : Flags)
    (obs : List (Bool × Option ℕ)) (hobs : D.observations bank = some obs) :
    D.factorFlags bank f = ⟨f.ok, (obs.map Prod.fst).foldl Bool.xor f.minus⟩ := by
  have hm := map_read_some (readObservation bank) D.occurrences obs hobs
  change D.occurrences.foldl _ f = _
  have h := fold_present obs f
  rw [← hm, List.foldl_map] at h
  exact h

/-- A missing gadget identifier contributes no count. A selected identifier must belong to the
reported vector, including when the finite-field entry at that position equals zero. -/
def selectedInRange (limit : ℕ) (bank : ℕ → Bool) (o : Occurrence) : Bool :=
  ((readObservation bank o).bind Prod.snd).all fun a => decide (a < limit)

private theorem selected_in_list (obs : List (Bool × Option ℕ)) (id : ℕ) :
    (obs.map some).countP (fun z => (z.bind Prod.snd) == some id) =
      (obs.filterMap Prod.snd).count id := by
  induction obs with
  | nil => rfl
  | cons z zs ih =>
    rcases z with ⟨b, o⟩
    cases o <;> simp [List.countP_cons, List.count_cons, ih]

/-- Count each selected gadget exactly once per occurrence, with repetitions retained. -/
theorem selected_count (D : Directory) (bank : ℕ → Bool) (obs : List (Bool × Option ℕ))
    (hobs : D.observations bank = some obs) (id : ℕ) :
    D.occurrences.countP (selected id bank) = (obs.filterMap Prod.snd).count id := by
  have h := selected_in_list obs id
  rw [← map_read_some (readObservation bank) D.occurrences obs hobs, List.countP_map] at h
  exact h

private theorem range_in_list (obs : List (Bool × Option ℕ)) (limit : ℕ) :
    (obs.map some).all (fun z => (z.bind Prod.snd).all (fun a => decide (a < limit))) = true ↔
      ∀ a ∈ obs.filterMap Prod.snd, a < limit := by
  induction obs with
  | nil => simp
  | cons z zs ih =>
    rcases z with ⟨b, o⟩
    cases o with
    | none => exact ih
    | some a =>
      change (decide (a < limit) && _) = true ↔ ∀ x ∈ a :: zs.filterMap Prod.snd, x < limit
      rw [Bool.and_eq_true, decide_eq_true_eq, ih, List.forall_mem_cons]

/-- Scanning all selected identifiers detects precisely the out-of-range observations. -/
theorem selectedInRange_iff (D : Directory) (bank : ℕ → Bool) (obs : List (Bool × Option ℕ))
    (hobs : D.observations bank = some obs) (limit : ℕ) :
    D.occurrences.all (selectedInRange limit bank) = true ↔
      ∀ a ∈ obs.filterMap Prod.snd, a < limit := by
  have h := range_in_list obs limit
  rw [← map_read_some (readObservation bank) D.occurrences obs hobs, List.all_map] at h
  exact h

/-- The full range and per-position equality tests are exactly the directory's count predicate. -/
theorem countsValid_iff (D : Directory) (bank : ℕ → Bool) (obs : List (Bool × Option ℕ))
    (hobs : D.observations bank = some obs) :
    countsValid bank D.reportedCounts obs ↔
      D.occurrences.all (selectedInRange D.reportedCounts.length bank) = true ∧
        ∀ id : Fin D.reportedCounts.length,
          D.occurrences.countP (selected id.val bank) = word bank D.reportedCounts[id] := by
  simp only [countsValid, selectedInRange_iff D bank obs hobs, selected_count D bank obs hobs]

/-- Combine any implementations of the record, count and range tests with the actual factor
sweep. The signed output is the incoming multiplicity times the exact directory weight. -/
theorem Directory.weight_eq_signedGuards (D : Directory) (bank : ℕ → Bool) (f : Flags)
    (wires counts : Bool)
    (hw : wires = true ↔ ∀ r ∈ D.records, r.Valid D.boxes bank)
    (hc : counts = true ↔ D.occurrences.all (selectedInRange D.reportedCounts.length bank) = true ∧
      ∀ id : Fin D.reportedCounts.length,
        D.occurrences.countP (selected id.val bank) = word bank D.reportedCounts[id]) :
    let g := D.factorFlags bank ⟨f.ok && wires, f.minus⟩
    TeamTape.haltWeight (g.ok && counts) g.minus =
      TeamTape.haltWeight f.ok f.minus * D.weight bank := by
  dsimp only
  cases hobs : D.observations bank with
  | none => simp [factorFlags_none D bank _ hobs, Directory.weight, hobs, TeamTape.haltWeight]
  | some obs =>
    have hpass : wires = true ∧ counts = true ↔
        (∀ r ∈ D.records, r.Valid D.boxes bank) ∧ countsValid bank D.reportedCounts obs :=
      and_congr hw (hc.trans (countsValid_iff D bank obs hobs).symm)
    rw [factorFlags_some D bank _ obs hobs]
    have hxor (b : Bool) : (obs.map Prod.fst).foldl Bool.xor b =
        (b ^^ (obs.map Prod.fst).foldl Bool.xor false) := by
      simpa only [Bool.xor_false] using
        (List.foldl_assoc (op := Bool.xor) (l := obs.map Prod.fst) (a₁ := b) (a₂ := false))
    simp only [Directory.weight, hobs, ← hpass, hxor f.minus, TeamTape.haltWeight]
    cases f.ok <;> cases f.minus <;> cases wires <;> cases counts <;>
      cases (obs.map Prod.fst).foldl Bool.xor false <;> decide

end CellSparse

end BorderVNP
end Computability
end OAI

end
