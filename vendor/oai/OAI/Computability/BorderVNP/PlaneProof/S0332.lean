module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0321
public import OAI.Computability.BorderVNP.PlaneProof.S0322
public import OAI.Computability.BorderVNP.PlaneProof.S0256
public import OAI.Computability.BorderVNP.PlaneProof.S0272
public import OAI.Computability.BorderVNP.PlaneProof.S0298
public import OAI.Computability.BorderVNP.PlaneProof.S0313
public import OAI.Computability.BorderVNP.PlaneProof.S0301
public import OAI.Computability.BorderVNP.PlaneProof.S0302
public import OAI.Computability.BorderVNP.PlaneProof.S0309
public import OAI.Computability.BorderVNP.PlaneProof.S0170
public import OAI.Computability.BorderVNP.PlaneProof.S0323

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedBirthRawFrame

/-! # One shared executable intrinsic operand frame for every seed

The two live histogram inputs and the virtual endpoint address views supply
the complete immutable site fields. The circuit is chosen before the represented
combining step, works on all accepted branches, and uses no physical constants
from the current contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited BankSite BankJoint ParseBatchSort VPVNP.VerifierNetwork Word CellAddressCircuit CellAddressPhysical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0199 (zero zero_size)
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n s k u C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))

private noncomputable def zeroIDs : Frame σ (Fin (siteCapacity e s n) × Fin w) :=
  (zero (σ := σ)).select (fun _ => ())

variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k) (portID : P ↪ Fin u)
variable (cell : (G e p bin perm positive first q).Site → Fin C) (aux : (G e p bin perm positive first q).Site → ℕ)
local notation3 "G₀" => G e p bin perm positive first q
local notation3 "sID" => siteRows e p oldSite seed
local notation3 "eID" => outputRows e p bin perm positive first q oldEdge seed
variable {x : σ → Bool} (rep : Represents (G e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
  (outputRows e p bin perm positive first q oldEdge seed) portID F x)
variable (room : ∀ v, incoming (G e p bin perm positive first q) v < 2^w)

include rep room in
private theorem source_adjust (a : S)
    (hcount : ∀ i, value (fun j => counts.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val)
    (r : Raw e) :
    let base := rawWord e seed s k counts (Views.frame F) (zeroIDs (s := s) (n := n) e) x a
    (adjust e r).eval base = relativeRaw e p bin perm positive first q a eID portID r := by
  intro base
  have hc (i : Option (Fin e.count)) : base (.inl i) = i.elim (blocks p.layout bin perm m a) (q a).val := hcount i
  rcases r with i | ⟨v,(_ | _ | b)⟩
  · exact hc i
  · rfl
  · rfl
  · cases hr : reference e v b with
    | none => simp [adjust,relativeRaw,hr,WidthExpr.eval]
    | some pair =>
      obtain ⟨z,src⟩ := pair
      have he : base (.inr ⟨v,some (some b)⟩) = newEnd e p bin perm positive first q a eID portID z src := by
        cases src
        · simp only [base,rawWord,hr]
          change value (fun j => (Views.frame F).eval x (.inl (.inl (.inr (edgeSlot e k (seed a) z))),j)) = _
          rw [edgeSlot_actual e p bin perm positive first q oldEdge seed]
          exact Views.dest_value F G₀ cell aux sID eID portID rep room _
        · simp only [base,rawWord,hr]
          change value (fun j => (Views.frame F).eval x (.inl (.inl (.inl (edgeSlot e k (seed a) z))),j)) = _
          rw [edgeSlot_actual e p bin perm positive first q oldEdge seed]
          exact Views.source_value F G₀ cell aux sID eID portID rep room _
      simp only [adjust,hr,WidthExpr.eval,Op.apply,PoolCircuit.scale_eval,hc,he,relativeRaw,Option.elim_some,
        intrinsicWork]

omit rep room in
private theorem relative_fit (a : S) (hcount : ∀ i, value (fun j => counts.eval x (a,i,j)) =
    i.elim (blocks p.layout bin perm m a) (q a).val)
    (fit : ∀ v, intrinsicWork e (blocks p.layout bin perm m a) (q a).val v +
      incoming G₀ (seedSite e p bin perm positive first q a v) < 2^w) (r : Raw e) :
    relativeRaw e p bin perm positive first q a eID portID r < 2^w := by
  rcases r with i | ⟨v,(_ | _ | b)⟩
  · exact (hcount i).symm.trans_lt (value_lt _)
  · exact Nat.two_pow_pos _
  · exact Nat.two_pow_pos _
  · cases hr : reference e v b with
    | none => simp [relativeRaw,hr]
    | some pair =>
      obtain ⟨z,src⟩ := pair
      have hv := reference_site e p bin perm positive first q a v b z src hr
      have hf := fit v
      rw [relative_raw_ref e p bin perm positive first q a eID portID v b z src hr]
      apply Nat.lt_of_le_of_lt (Nat.add_le_add_left _ _) hf
      cases src
      · apply (Nat.le_add_right _ _).trans ((wireEnd_le G₀ eID portID _ ⟨.inr (.inr ⟨a,z⟩),.inr rfl⟩).trans_eq _)
        exact congrArg (incoming G₀) hv
      · apply (Nat.le_add_right _ _).trans ((wireEnd_le G₀ eID portID _ ⟨.inr (.inr ⟨a,z⟩),.inl rfl⟩).trans_eq _)
        exact congrArg (incoming G₀) hv

/-- One finite gate list gives all immutable origin, terminal and paid raw fields.
It is chosen before the pack, masks, accepted histogram and address interpretation. -/
theorem exists_relativeRawFrame :
    ∃ f : Frame σ (S × Raw e × Fin w), f.size ≤ counts.size+(Views.frame F).size+3+
      Fintype.card S*(adjustNodes e*(100*(w+1)^2)) ∧
    ∀ {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
      (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
      (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k) (portID : P ↪ Fin u),
      let G := (output e p bin perm positive first q).layout
      let site := siteRows e p oldSite seed
      let edge := outputRows e p bin perm positive first q oldEdge seed
      ∀ (cell : G.Site → Fin C) (aux : G.Site → ℕ) (x : σ → Bool), Represents G cell aux site edge portID F x →
        (∀ v, incoming G v < 2^w) → ∀ a,
          (∀ i, value (fun j => counts.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val) →
          (∀ v, intrinsicWork e (blocks p.layout bin perm m a) (q a).val v +
            incoming G (seedSite e p bin perm positive first q a v) < 2^w) →
          ∀ r, value (fun j => f.eval x (a,r,j)) = relativeRaw e p bin perm positive first q a edge portID r := by
  let ids := zeroIDs (σ := σ) (s := s) (n := n) (w := w) e
  let base := install e seed s k counts (Views.frame F) ids
  obtain ⟨f,hs,hf⟩ := exists_adjustFrame e w base
  refine ⟨f,?_,?_⟩
  · have hi : ids.size ≤ 1 := by
      change ((zero (σ := σ)).select _).size ≤ 1
      rw [Frame.select_size]
      exact zero_size
    have hb := install_size e seed s k counts (Views.frame F) ids
    change base.size ≤ _ at hb
    omega
  · intro P _ bits p bin perm positive first q oldSite oldEdge portID G site edge cell aux x rep room a hcount fit r
    have hr := source_adjust e seed F counts p bin perm positive first q oldSite oldEdge portID cell aux rep room a hcount r
    have he := hf x a r
    dsimp only at hr he
    rw [funext (install_value e seed s k counts (Views.frame F) ids x a)] at he
    rw [hr] at he
    exact he (relative_fit e seed counts p bin perm positive first q oldEdge portID a hcount fit r)

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSubdivisionIncoming

/-! # Physical incidence bounds at retained sites after subdivision

A cable can occupy two endpoint rows of an original site precisely when both
ends meet that site and the route has interior relays. All attached exterior
words keep their widths and their names.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing Placement
open scoped Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (v : N.Site)
local notation "G" => N.subdivide routes

private theorem src_at_old (e : N.Edge) (k : Fin (routes.interior e + 1)) :
    (G).src ⟨e,k⟩ = .inl v ↔ k = 0 ∧ N.src e = v := by
  induction k using Fin.cases with
  | zero => simp [Network.subdivide]
  | succ k => simp [Network.subdivide]

private theorem dst_at_old (e : N.Edge) (k : Fin (routes.interior e + 1)) :
    (G).dst ⟨e,k⟩ = .inl v ↔ k = Fin.last _ ∧ N.dst e = v := by
  induction k using Fin.lastCases with
  | last => simp [Network.subdivide]
  | cast k => simp [Network.subdivide, Fin.castSucc_ne_last]

private theorem original_end (e : Incident G (.inl v)) :
    (e.val.2 = 0 ∧ N.src e.val.1 = v) ∨
    (e.val.2 = Fin.last _ ∧ N.dst e.val.1 = v) :=
  e.property.imp ((src_at_old N routes v _ _).mp) ((dst_at_old N routes v _ _).mp)

/-- Name an old-site cable row by the original cable and whether its hop is nonzero.
A route with no relays uses just the zero-hop slot even for a loop. -/
def hopRows : Incident G (.inl v) ↪ Incident N v × Bool where
  toFun e := (⟨e.val.1, (original_end N routes v e).imp And.right And.right⟩, decide (e.val.2 ≠ 0))
  inj' := by
    rintro ⟨⟨e,k⟩,he⟩ ⟨⟨f,l⟩,hf⟩ h
    have hbase : e = f := congrArg (fun z : Incident N v × Bool => z.1.val) h
    subst f
    have hside : decide (k ≠ 0) = decide (l ≠ 0) := congrArg Prod.snd h
    have hk := original_end N routes v ⟨⟨e,k⟩,he⟩
    have hl := original_end N routes v ⟨⟨e,l⟩,hf⟩
    change (k = 0 ∧ _) ∨ (k = _ ∧ _) at hk
    change (l = 0 ∧ _) ∨ (l = _ ∧ _) at hl
    have eq : k = l := by
      by_cases hz : k = 0
      · have : l = 0 := by simpa [hz] using hside.symm
        exact hz.trans this.symm
      · have : l ≠ 0 := by simpa [hz] using hside.symm
        exact (hk.resolve_left (fun t => hz t.1)).1.trans
          (hl.resolve_left (fun t => this t.1)).1.symm
    subst l
    rfl

/-- Exterior argument rows at a retained site are in bijection with the old rows. -/
def originalPorts : Attached G (.inl v) ≃ Attached N v where
  toFun p := ⟨p.val, Sum.inl.inj p.property⟩
  invFun p := attached N routes v p
  left_inv _ := rfl
  right_inv _ := rfl

/-- Each original cable pays for at most two physical rows of its original width. -/
theorem hop_weight_le (charge : N.Edge → ℕ) :
    (∑ e : Incident G (.inl v), charge e.val.1) ≤ 2 * ∑ e : Incident N v, charge e.val := by
  let f := hopRows N routes v
  calc
    _ ≤ ∑ t : Incident N v × Bool, charge t.1.val :=
      Finset.sum_le_sum_of_injOn f f.injective.injOn (Finset.subset_univ _) (fun _ _ => le_rfl)
        (fun _ _ _ => Nat.zero_le _)
    _ = _ := by simp [Fintype.sum_prod_type, Finset.mul_sum, two_mul]

variable [Fintype P]

/-- Count every incident physical cable and every attached port, including zero-width rows. -/
theorem original_row_count_le :
    Fintype.card (Incident G (.inl v)) + Fintype.card (Attached G (.inl v)) ≤
    2 * (Fintype.card (Incident N v) + Fintype.card (Attached N v)) := by
  have he := Fintype.card_le_of_injective _ (hopRows N routes v).injective
  rw [Fintype.card_prod,Fintype.card_bool] at he
  rw [Fintype.card_congr (originalPorts N routes v)]
  omega

/-- The new incoming bank charges at most twice the original site's incident bits. -/
theorem original_incoming_le : incoming G (.inl v) ≤ 2 * incoming N v := by
  rw [←sum_width G (.inl v), ←sum_width N v]
  simp only [Row,Fintype.sum_sum_type,Placement.width,Sum.elim_inl,Sum.elim_inr]
  have he := hop_weight_le N routes v N.width
  have hp : (∑ p : Attached G (.inl v), bits p.val) = ∑ p : Attached N v, bits p.val :=
    (originalPorts N routes v).sum_comp fun p => bits p.val
  change (∑ e : Incident G (.inl v), N.width e.val.1) + _ ≤ _
  rw [hp]
  omega

variable {m n np : ℕ} (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide routes).Edge ↪ Fin n) (portID : P ↪ Fin np)

/-- Actual endpoint-retention programs grow by at most two copies of the old incoming bank.
Their record list adds at most one binding row per old cable or exterior word. -/
theorem original_program_budget (s : Site) :
    let t := originalProgram N routes v oldID newID portID s
    t.size ≤ s.size + 2 * incoming N v ∧
    t.rows.length ≤ s.rows.length + (Fintype.card (Incident N v) + Fintype.card (Attached N v)) := by
  have hr := original_resources N routes v oldID newID portID s
  exact ⟨Nat.add_le_add_left (original_incoming_le N routes v) s.size,hr.2.2.2⟩

/-- Subdivision retains every earlier private table and sweep. Its only static
increase is the serialization and guard cost of the selected whole-word ties. -/
theorem original_program_charges (s : Site) :
    let t := originalProgram N routes v oldID newID portID s
    t.staticNodes ≤ s.staticNodes + 1034 * (Fintype.card (Incident N v) + Fintype.card (Attached N v)) ∧
    t.expandedLoad = s.expandedLoad + s.incoming := by
  dsimp only [originalProgram]
  rw [s.staticNodes_retain, s.expandedLoad_retain]
  exact ⟨Nat.add_le_add_left (Nat.mul_le_mul_left _ (cuts_count N routes v oldID newID portID)) _,rfl⟩

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankSortedCell

/-! # The sorted physical cell directory with all final incidence ties

Empty public site slots contribute no records or boxes. The sorted owner
table fixes every site's merged private box prefix, while the canonical cell
slab pass fixes the absolute bit offsets. Their actual binding rows give the
static and expanded estimates for the installed directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing Shortening CellSparse InheritedBank CellAddresses BankBoxOrdinal
open scoped Classical

variable {V : Type} {s : ℕ} (row : V ↪ Fin s) (owner : Fin s → ℕ)

/-- Live site rows in increasing public ID order within the chosen cell. -/
noncomputable def sites (c : ℕ) : List V :=
  ((List.finRange s).filter fun i => owner i = c).filterMap (Function.partialInv row)

/-- Padded physical slot view: a live row contains its site's fragment, and an
unused row contributes no entries. -/
noncomputable def slots {α : Type*} (data : V → List α) (i : Fin s) := (Function.partialInv row i).elim [] data

private theorem slot_live {α : Type*} (data : V → List α) (v : V) : slots row data (row v) = data v := by
  rw [slots,Function.partialInv_left row.injective]
  rfl

/-- Sorting the padded physical slots gives precisely the fragments of the
occupied sites selected at this cell. -/
theorem sorted_fragments {α : Type*} (data : V → List α) (c : ℕ) :
    table owner (slots row data) c = (sites row owner c).flatMap data := by
  rw [table_eq_filtered,sites]
  generalize (List.finRange s).filter (fun i => decide (owner i = c)) = is
  induction is with
  | nil => rfl
  | cons i is ih => cases he : Function.partialInv row i <;> simp [slots,he] at ih ⊢ <;> exact ih

/-- Filtering the public ID order visits each occupied site at most once. -/
theorem sites_nodup (c : ℕ) : (sites row owner c).Nodup := by
  apply List.Nodup.filterMap _ ((List.nodup_finRange _).filter _)
  intro i j v hi hj
  have h1 : row v = i := (row.injective.isPartialInv v i).mp hi
  have h2 : row v = j := (row.injective.isPartialInv v j).mp hj
  exact h1.symm.trans h2

/-- The public site owner of every live selected row is the chosen cell. -/
theorem site_owner {c : ℕ} {v : V} (h : v ∈ sites row owner c) : owner (row v) = c := by
  obtain ⟨i,hi,hv⟩ := List.mem_filterMap.mp h
  have hv' := (row.injective.isPartialInv v i).mp hv
  rw [hv']
  exact of_decide_eq_true (List.mem_filter.mp hi).2

/-- Stable public merged ordinal of the site's first private box. -/
noncomputable def firstBox (state : V → Site) (v : V) :=
  base owner (fun i => (slots row (fun u => (state u).boxes) i).length) (row v)

/-- The actual segmented public owner/count scan emits this occupied site's first
box ordinal for every input that carries the physical sorted-table columns. -/
theorem firstBox_frame {k w : ℕ} (state : V → Site) (x : Input s k w → Bool)
    (ho : ∀ i, ownerWord x i = owner i)
    (hc : ∀ i, countWord x i = (slots row (fun u => (state u).boxes) i).length)
    (room : ∀ c, (table owner (slots row fun u => (state u).boxes) c).length < 2^w) (v : V) :
    ParseBatchSort.value (fun j => (frame s k w).eval x (row v,j)) = firstBox row owner state v := by
  have fits (c : ℕ) : (∑ i, if ownerWord x i = c then countWord x i else 0) < 2^w := by
    simpa only [ho,hc,table_length] using room c
  rw [frame_value x fits,funext ho,funext hc]
  rfl

/-- The actual sorted directory resolves the stable prefix to the original
one-copy box, independent of the site's physical location or row count. -/
theorem box_get (state : V → Site) {c : ℕ} {v : V} (hv : v ∈ sites row owner c)
    (i : ℕ) (hi : i < (state v).boxes.length) :
    ((sites row owner c).flatMap fun u => (state u).boxes).getD (firstBox row owner state v+i) [] =
      (state v).boxes.getD i [] := by
  let bs := slots row (fun u => (state u).boxes)
  have live : bs (row v) = (state v).boxes := slot_live row _ v
  let j : Fin (bs (row v)).length := ⟨i,live ▸ hi⟩
  have h := table_get owner bs (row v) j
  rw [site_owner row owner hv,sorted_fragments] at h
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem _ _ hi]
  change ((sites row owner c).flatMap fun u => (state u).boxes)[firstBox row owner state v+i]?.getD [] = _
  have he : ((sites row owner c).flatMap fun u => (state u).boxes)[firstBox row owner state v+i]? =
      some ((bs (row v)).get j) := h
  rw [he]
  change (bs (row v))[i]'j.isLt = _
  simp only [live]

variable {D n p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n)
  (portID : P ↪ Fin p) (state : N.Site → Site)

private noncomputable abbrev off (v : N.Site) :=
  siteBase N cell (cell v) siteID (fun u => (state u).size) ⟨v,rfl⟩

/-- Final owner-local binding rows for a live site, in the real cable and port ID order. -/
noncomputable def binding (v : N.Site) :=
  Placement.ties N cell (cell v) siteID edgeID portID state ⟨v,rfl⟩

/-- Fully merged sparse directory built from the actual physical site's
stable prefixes, translated records and canonical incident-word bindings. -/
noncomputable def directory (c : ℕ) (reports : List (List ℕ)) : Directory :=
  mergedSiteDirectory N state (sites siteID owner c) (off N cell siteID state)
    (firstBox siteID owner state) (binding N cell siteID edgeID portID state) reports

/-- The exact private table of the final packet is the stable owner table
computed from the padded site rows. -/
theorem directory_boxes (c : ℕ) (reports : List (List ℕ)) :
    (directory owner N cell siteID edgeID portID state c reports).boxes =
      table owner (slots siteID fun u => (state u).boxes) c :=
  (sorted_fragments siteID owner _ c).symm

/-- The final packet's records have the actual padded public row order. -/
theorem directory_rows (c : ℕ) (reports : List (List ℕ)) :
    (directory owner N cell siteID edgeID portID state c reports).records =
      table owner (slots siteID fun v => (state v).placedRows (off N cell siteID state v) (firstBox siteID owner state v) ++
        binding N cell siteID edgeID portID state v) c :=
  (sorted_fragments siteID owner _ c).symm

/-- Actual load of the final packet. The prefix lookup and the binding count
premises are discharged by the verified sorted and physical cable layouts. -/
theorem directory_load (c : ℕ) (reports : List (List ℕ)) (ho : ∀ v, owner (siteID v) = cell v)
    (schema : ∀ v, (state v).Schema) :
    let dir := directory owner N cell siteID edgeID portID state c reports
    let load := fun ex => localRecords N ex (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
      (fun v => cell v = c)
    dir.recordMass ≤ 1026*load false+1 ∧ dir.boxMass ≤ load false+1 ∧
      Packet.storedMass dir ≤ load false ∧ dir.visitCount ≤ load true := by
  apply merged_directory_load N state (sites siteID owner c) _ _ _ reports (fun v => cell v = c)
    (sites_nodup siteID owner c) (fun v hv => (ho v).symm.trans (site_owner siteID owner hv)) (fun v _ => schema v)
    (fun v hv i hi => box_get siteID owner state hv i hi)
  · intro v _ r hr
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨_,_,_,_,rfl⟩
  · intro v _
    rw [binding,Placement.length_ties,tieRows]
    let inc : Incident N v ≃ {z : N.Edge // True ∧ (N.src z = v ∨ N.dst z = v)} :=
      Equiv.subtypeEquivRight fun _ => ⟨fun h => ⟨trivial,h⟩,And.right⟩
    apply Nat.add_le_add_right
    convert! (Fintype.card_congr inc).le using 1
    congr! 2

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenTapeSections

/-! # Composing complete public record sections of the saved node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open CellSparse ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {R B R' B' σ V : Type*} {d : ℕ} (S : Schema R B) (T : Schema R' B')

/-- A publicly addressed portion of a physical site's row list. Empty sections
are allowed; enabled records always name actual sites. -/
abbrev Schema.Section (x : Pins R B d → Bool) (id : V ↪ ℕ) (rows : V → List Record) : Prop :=
  S.Block x id fun v => (rows v).map marked

/-- A complete initial or retained public site tape is already a physical section. -/
theorem Schema.Image.toSection {x : Pins R B d → Bool} {id : V ↪ ℕ} {sites : V → Site}
    (h : S.Image x id sites) : S.Section x id (fun v => (sites v).rows) := ⟨h.owners,h.records⟩

/-- When the section's row list is the actual installed private program's directory,
the same public pins certify the complete tape at this node. -/
theorem Schema.Section.image {x : Pins R B d → Bool} {id : V ↪ ℕ} {rows : V → List Record}
    (h : S.Section x id rows) (sites : V → Site) (records : ∀ v, rows v = (sites v).rows) :
    S.Image x id sites := ⟨h.owners,fun v => (h.atSite v).trans (congrArg (List.map marked) (records v))⟩

/-- Chronological appends preserve both exact row lists and absence of active phantom owners. -/
theorem Schema.Section.append {x : Pins R B d → Bool} {y : Pins R' B' d → Bool} {id : V ↪ ℕ}
    {rows cols : V → List Record} (hx : S.Section x id rows) (hy : T.Section y id cols) :
    (S.append T).Section (Sum.elim x y ∘ appendPin) id (fun v => rows v ++ cols v) := by
  constructor
  · rintro (r|r) hr ha
    · have present : r ∈ S.rows := by simpa [Schema.append] using hr
      exact hx.owners r present ha
    · have present : r ∈ T.rows := by simpa [Schema.append] using hr
      exact hy.owners r present ha
  · intro v
    rw [S.append_at,hx.atSite,hy.atSite,List.map_append]

variable [Fintype R] [Fintype B] [Fintype R'] [Fintype B'] [Fintype σ]

/-- The actual Boolean append instruction realizes the concatenation of its two
verified source sections on exactly the same input assignment. -/
theorem appendFrame_section (f : Frame σ (Pins R B d)) (g : Frame σ (Pins R' B' d)) (x : σ → Bool)
    (id : V ↪ ℕ) (rows cols : V → List Record) (hf : S.Section (f.eval x) id rows) (hg : T.Section (g.eval x) id cols) :
    (S.append T).Section ((appendFrame f g).eval x) id (fun v => rows v ++ cols v) := by
  have eval : (appendFrame f g).eval x = Sum.elim (f.eval x) (g.eval x) ∘ appendPin := by
    funext z
    rcases z with ⟨(r|r),j⟩ | (b|b) <;> simp [appendFrame,appendPin]
  rw [eval]
  exact hf.append _ _ hg

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryBankBirth

/-! # The common geometry templates of the installed crossing sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open BankPacket Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedBank InheritedProfile CellSparse Word
open scoped Classical

variable {D m ns ne np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm)
    (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (binName : S → ℕ) (position : e.Entry → ℕ) (old : p.layout.Site → Site)
    (cuts : p.layout.Site → List Inherited.Slice)

local notation3 "rel(" s ")" => relativeRaw e p bin perm positive first q s edgeID portID
local notation3 "site(" s "," v ")" =>
  roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts (.inr ⟨s,v⟩)

/-- After rewiring into the common frame, a profile site's birth block still
reads its true virtual singleton-cell input and its actual histogram words. -/
theorem profile_emitted (s : S) (r : Unit ⊕ (Fin D × Bool)) :
    emitted e first (rel(s)) (profileNode e r) =
      emitted e first (InheritedProfile.raw e p bin perm positive first q s siteID edgeID portID) (profileNode e r) := by
  have fields := relative_profile_words e p bin perm positive first q s edgeID portID siteID r
  unfold emitted
  rw [funext fields]

/-- All complete fixed-format seed records, with the extra terminal hook rows in
their actual per-terminal order. This is the physical successor site installed by
the combining step, including all its merged box ordinals and shifted bit slots. -/
theorem placed_birth (s : S) (v : TemplateSite e) (off idx : ℕ) :
    let x := Sum.elim (fun b => if b then idx else off) (word e (rel(s)))
    let hooks := match v with
      | .inr (.inl t) => hookRows e p bin perm positive first q s siteID edgeID portID binName t
      | _ => []
    (placedRowsCode e first v).map (RecordCode.read x) ++ hooks.map (fun r => (r.shift off).rebaseBox idx) =
      (site(s,v)).placedRows off idx := by
  intro x hooks
  rw [placedRowsCode_read]
  rcases v with ⟨⟩ | t | ⟨a,v⟩
  · have eqn := profile_emitted e p bin perm positive first q siteID edgeID portID s (.inl ())
    change emitted e first (rel(s)) (.inl ()) = _ at eqn
    rw [eqn]
    simp [hooks,roundSites,originSite,Site.placedRows,Site.rows,profileNode]
  · have eqn := profile_emitted e p bin perm positive first q siteID edgeID portID s (.inr t)
    change emitted e first (rel(s)) (.inr (.inl t)) = _ at eqn
    rw [eqn]
    simp [hooks,roundSites,terminalSite,Site.placedRows,Site.rows,profileNode]
  · rw [PaidSite.relative_emitted e p bin perm positive first q s a v edgeID portID position]
    simp [hooks,roundSites,Site.placedRows]

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNineWords

/-! # Nine-word interval commands as frozen site records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.NineWords

open VPVNP.VerifierNetwork ParseBatchSort

variable {R σ : Type*} {d w : ℕ}

/-- The public source order and the nine static relocation roles of interval commands. -/
def schema (rows : List R) (w : ℕ) : Schema R (R × Fin 9 × Fin w) where
  rows := rows
  tags _ := List.ofFn Layer.kind
  width _ := w
  pin r i j := (r,i,j)

/-- Coordinate wiring from a frozen tape pin to its scalar, flag, or owner in the interval frame. -/
def pin : Pins R (R × Fin 9 × Fin w) d → R × Layer.Output d w
  | .inl (r,.inl ()) => (r,.inl ())
  | .inl (r,.inr j) => (r,.inr (.inl j))
  | .inr (r,i,j) => (r,.inr (.inr (i,j)))

variable [Fintype σ] [Fintype R] (f : Frame σ (R × Layer.Output d w))

/-- Present the nine-word emitter as a frozen tape without copying any gate. -/
noncomputable def adapt : Frame σ (Pins R (R × Fin 9 × Fin w) d) := f.select pin

/-- Relabeling the output pins adds no gates. -/
@[simp] theorem adapt_size : (adapt f).size = f.size := by simp [adapt]

/-- The frozen schema reads the nine emitted fields with their actual relocation roles. -/
theorem read (rows : List R) (x : σ → Bool) (r : R) :
    (schema rows w).read ((adapt f).eval x) r =
      List.ofFn (fun i => (Layer.kind i,value (fun j => f.eval x (r,.inr (.inr (i,j)))))) := by
  apply List.ext_getElem
  · simp only [Schema.read,schema,List.length_ofFn]
  · intro i _ _
    simp only [Schema.read,schema,List.getElem_ofFn,adapt,Frame.select_eval,pin]
    apply Prod.ext
    · change (List.ofFn Layer.kind)[i]'_ = _
      rw [List.getElem_ofFn]
    · rfl

private theorem filterRead {A B : Type*} (rows : List A) (en : A → Bool) (get : A → B) :
    (rows.filterMap fun r => if en r then some (get r) else none) = (rows.filter en).map get := by
  induction rows with
  | nil => rfl
  | cons r rows ih => cases h : en r <;> simp [h,ih]

/-- Filter the actual owner and enable pins and read every scalar of each resulting row.
The outer list retains all command boundaries. -/
theorem atSite (rows : List R) (x : σ → Bool) (key : ℕ) :
    (schema rows w).atSite ((adapt f).eval x) key =
      (rows.filter (fun r => f.eval x (r,.inl ()) &&
        decide (value (fun j => f.eval x (r,.inr (.inl j))) = key))).map
        (fun r => List.ofFn fun i => (Layer.kind i,value fun j => f.eval x (r,.inr (.inr (i,j))))) := by
  rw [← filterRead,Schema.atSite]
  apply List.filterMap_congr
  intro r _
  simp only [owner,adapt,Frame.select_eval,pin,Bool.and_eq_true,decide_eq_true_eq]
  congr 2
  exact read f rows x r

end Packing.Inherited.FrozenTape.NineWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankFreshScalarBound

/-! # A common numerical word bound at every actual birth in a crossing round -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals Shortening.StaticRows InheritedProfile
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The fixed identity determines the coefficient, and the numerical birth
bound grows linearly in the expanded tile load and the old bin population. -/
theorem birthScalarLimit_le (M B : ℕ) :
    birthScalarLimit e M B ≤ (birthWordCoefficient e + 8)*(BankCharges.bound e+1)*(M+B+1) := by
  unfold birthScalarLimit birthCapacity
  ring_nf
  omega

/-- The count of any old bin fits the public old edge count times its largest
width, including all the live old cables when empty rows are retained. -/
theorem population_le_edge_budget {P : Type*} {S : Type} {bits : P → ℕ} (N : Network D P bits)
    (bin : N.Edge → Option S) (a : S) {E W : ℕ}
    (he : Fintype.card N.Edge ≤ E) (hw : ∀ i, N.width i ≤ W) : count N bin a ≤ E*W := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (f := N.width) (g := fun _ => W) (fun i _ => hw i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  exact (population_le_total N bin a).trans (hs.trans (Nat.mul_le_mul_right W he))

variable [NeZero D] {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    {T : Type*} (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : BirthTileCap e p bin perm positive first q tile prior payload M) (hm : 0 < m)
    (a : S) {ns ne np : ℕ} (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (binName : S → ℕ) (position : e.Entry → ℕ) (B : ℕ) (pool : ∀ s, count p.layout bin s ≤ B)

include cap hm pool in
/-- The concrete replay can use a single uniform scalar bound on the origin,
every terminal and every paid site actually inserted by the round. -/
theorem roundSites_fresh_scalarBound (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)
    (v : TemplateSite e) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts (.inr ⟨a,v⟩)).ScalarBound
      (birthScalarLimit e M B) := by
  rcases v with _ | t | ⟨i,v⟩
  · exact origin_scalarBound e p bin perm positive first q tile prior payload M cap hm a siteID edgeID portID B
  · exact terminal_scalarBound e p bin perm positive first q tile prior payload M cap a siteID edgeID portID binName B pool hm t
  · exact paid_scalarBound e p bin perm positive first q tile prior payload M cap hm a i v edgeID portID position B

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomGridRowSize

/-! # Public row sizes and references at the actual grid birth sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)
variable (copies capFine capReport : ℕ)

local notation "s" => born N cell position pack width owner lane aligned siteID edgeID portID channelID
  groupID v rules copies capFine capReport

/-- The bottom-grid row list has one five-field box reference at index zero,
followed only by nine-field equalities. This is the base case of the fixed
row bound carried through all crossing rounds. -/
theorem born_schema_rowBound : (s).Schema ∧ (s).RowBound 9 := by
  have rows (r : Record) (hr : r ∈ (s).rows) :
      (r.BoxRefFits (s).boxes.length ∧ r.ProfileWidthOK) ∧ (Packet.record r).length ≤ 9 := by
    simp only [born,Site.rows,List.reverse_singleton,List.flatten_cons,List.flatten_nil,List.append_nil,
      List.singleton_append,List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact ⟨⟨by change 0 < 1; decide,trivial⟩,by change 5 ≤ 9; decide⟩
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
      exact ⟨⟨trivial,trivial⟩,Nat.le_refl 9⟩
  exact ⟨fun r hr => (rows r hr).1,fun r hr => (rows r hr).2⟩

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomBoxScalars

/-! # Frozen public scalar fields at the original repeated grid

The public reference carries its real stride even for zero copies. Each
equality carries the full original word width even when its repeated word is
empty. Inclusive ends, together with the copy capacity, bound these fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing Inherited CellSparse
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0321 (rowEnd wideEnd)

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)
variable (copies capFine stride : ℕ) (box : List Factor)
local notation "s₀" => bornWith N edges ports v copies capFine stride box

/-- Every native frozen integer is controlled by the total bank size, the
one-copy stride, the number of copies and the fixed box opcode tag. -/
theorem bornWith_scalarBound (fits : capFine+incoming N v ≤ stride) :
    (s₀).ScalarBound (max 2 (max copies (max stride (s₀).size))) := by
  intro a ha
  obtain ⟨r,hr,ha⟩ := List.mem_flatMap.mp ha
  simp only [Site.rows,bornWith,List.reverse_singleton,List.flatten_cons,List.flatten_nil,List.append_nil,
    List.singleton_append,List.mem_cons] at hr
  change a.2 ≤ max 2 (max copies (max stride (copies*stride+incoming (wide N copies) v)))
  rcases hr with rfl | hr
  · change a ∈ [(.plain,2),(.boxID,0),(.bitAddress,0),(.plain,copies),(.plain,stride)] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> omega
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
    have he := rowEnd N edges ports v z
    have hw := wideEnd N edges ports v copies z
    change a ∈ [(.plain,1),(.plain,copies),(.plain,rowWidth N v z),
      (.bitAddress,capFine+oneStart N edges ports v z),(.plain,stride),(.plain,1),
      (.bitAddress,copies*stride+wideStart N edges ports v copies z),(.plain,rowWidth N v z),(.plain,1)] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> omega

end Packing.BottomRepeat

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkCapacity

/-! # Source record caps for the computed permanent work and extent words

The individual extent contains the work and one physical incidence area.
The merged cell additionally contains its canonical private and exterior
wires. Both fit the actual selected tile cap by fixed constants.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Epoch Epoch.Round Cover PackedHistoryCircuit.Normalized CellAddresses InheritedBank
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0322 (site_load_le)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0170 (localRecords_mono)
open scoped Classical

variable {D : ℕ} {P : Type} {T : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (state : N.Site → Site) (owner : N.Site → T) (bound : ℕ)

/-- The physical expanded-record budget pays for each work prefix and each
incidence bit at its owning tile. -/
theorem size_le_cap (hin : ∀ v, (state v).incoming = incoming N v)
    (cap : ∀ t, localRecords N true (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
      (fun v => owner v = t) ≤ bound) (v : N.Site) : (state v).size ≤ 2*bound := by
  let one := localRecords N true (fun u => (state u).staticNodes) (fun u => (state u).expandedLoad) (fun u => u=v)
  have h1 : (state v).work ≤ one := (Nat.le_add_right _ _).trans (site_load_le N state v).2
  have h2 : (state v).incoming ≤ one := (hin v).le.trans
    (wireCapacity_le N id v (fun u => (state u).staticNodes) (fun u => (state u).expandedLoad))
  have hb : one ≤ bound := (localRecords_mono N true _ _ (fun u hu => congrArg owner (show u = v from hu))).trans
    (cap (owner v))
  exact (Nat.add_le_add (h1.trans hb) (h2.trans hb)).trans_eq (two_mul bound).symm

/-- The real merged cell directory with exactly the computed widths fits the
word addressing budget whenever three times the owning record cap fits. -/
theorem cell_room {C : Type} (cell : N.Site → C) (hin : ∀ v, (state v).incoming = incoming N v)
    (cap : ∀ c, localRecords N true (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
      (fun v => cell v = c) ≤ bound) {w : ℕ} (fit : 3*bound < 2^w) (c : C) :
    guessedSize N cell c + siteSize N cell c (fun v => (state v).size) + suppliedSize N cell c < 2^w :=
  (merged_bank_capacity N state cell c hin).trans_lt ((Nat.mul_le_mul_left 3 (cap c)).trans_lt fit)

variable {K : Type*} {I : Type} [Fintype I] {lev w : ℕ} (p : PlacedPack D P bits K I lev)

/-- A true cumulative cap on the selected placed pack supplies the exact
word-fit hypothesis of the work circuit. -/
theorem size_lt_of_within (site : p.pack.layout.Site → Site)
    (hin : ∀ v, (site v).incoming = incoming p.pack.layout v)
    (h : RecordsWithin p ⟨fun v => (site v).staticNodes,fun v => (site v).expandedLoad⟩ true bound)
    (room : 2*bound < 2^w) (v : p.pack.layout.Site) : (site v).size < 2^w := by
  apply (size_le_cap p.pack.layout site (fun v => productAddress lev (p.site v)) bound hin _ v).trans_lt room
  intro t
  exact (Nat.le_add_left _ 1).trans (h t)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryRegroupRefs

/-! # Invariance of public descriptor references under stable site-major grouping -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet LiveWords
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0309 (reindex_span original_ref known_ref reference_payloads
 )
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0298 (referenceOwners)

variable {s C : ℕ} {Orig E : Type}
variable (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s)
variable (allSites : D.sites = List.finRange s) (owns : ∀ i, D.owner (anchor i)=D.owner i)

include allSites owns in
/-- Sorting only the record block preserves the actual source capacity. -/
theorem Directory.regroup_wordCapacity : (D.regroup anchor).words.length = D.words.length := by
  obtain ⟨h,b,c,r⟩ := D.regroup_sections anchor allSites owns
  simp only [Directory.words,List.length_append,h,b,c,r,D.regroup_record_length anchor allSites]

/-- Every native descriptor belongs to the same real cell after the record sort,
including opaque private boxes and the three supplemental reservations. -/
theorem Directory.regroup_owners (pin : Orig → E) :
    ((D.regroup anchor).referenceRows pin).map Prod.fst = (D.referenceRows pin).map Prod.fst := by
  rw [referenceOwners,referenceOwners]
  rfl

include allSites in
/-- Stable reordering preserves every hardwired reference ordinal, the private
slot operand, the owner labels, and the numerical descriptor array capacity. -/
theorem Directory.regroup_refPayloads (pin : Orig → E) {K : ℕ} (h : D.words.length=K)
    (g : (D.regroup anchor).words.length=K) :
    (D.referenceRows pin).map (fun a => a.2.reindex h) =
      ((D.regroup anchor).referenceRows pin).map (fun a => a.2.reindex g) := by
  let G := D.regroup anchor
  have heads (c : Fin C) : (D.headerSpan c).reference.reindex h = ((G.headerSpan c).reference (E := E)).reindex g :=
    reindex_span _ _ _ _ ((D.header_ordinals c).1.trans (G.header_ordinals c).1.symm)
      ((D.header_ordinals c).2.trans (G.header_ordinals c).2.symm)
  have boxes (i : Fin D.sites.length) (j : Fin (D.boxes D.sites[i.val]).length) :
      (D.boxReference pin i j).reindex h = (G.boxReference pin i j).reindex g := by
    cases eqn : (D.boxes D.sites[i.val])[j.val] with
    | inr a =>
      rw [original_ref D pin i j a eqn,original_ref G pin i j a eqn]
      rfl
    | inl fs =>
      rw [known_ref D pin i j fs eqn,known_ref G pin i j fs eqn]
      exact reindex_span _ _ _ _ ((D.box_ordinals i j fs eqn).1.trans (G.box_ordinals i j fs eqn).1.symm)
        ((D.box_ordinals i j fs eqn).2.trans (G.box_ordinals i j fs eqn).2.symm)
  have lengths : (G.sites.map (fun i => ((G.rows i).flatMap record).length)).sum =
      (D.sites.map (fun i => ((D.rows i).flatMap record).length)).sum := by
    simpa only [Directory.recordRows,siteRows_length] using D.regroup_record_length anchor allSites
  have tails (c : Fin C) : (D.tailSpan c).reference.reindex h = ((G.tailSpan c).reference (E := E)).reindex g := by
    apply reindex_span
    · exact (D.tail_ordinals c).1.trans (G.tail_ordinals c).1.symm
    · rw [(D.tail_ordinals c).2,(G.tail_ordinals c).2]
      simp only [Directory.reportOffset,lengths]
      rfl
  rw [reference_payloads,reference_payloads]
  change (List.ofFn (fun c => (D.headerSpan c).reference.reindex h) ++
    (List.ofFn (fun i => List.ofFn (fun j => (D.boxReference pin i j).reindex h))).flatten ++
    (List.ofFn (fun c => [(D.tailSpan c).reference.reindex h,.blank,.blank,.blank])).flatten) = _
  simp only [heads,boxes,tails]
  rfl

end CellPacketGeometry.SiteWords

namespace CellPacketGeometry.LiveWords

open SiteWords
variable {s C : ℕ} {E I Orig Q : Type}

/-- The physical descriptor and private-slot gate table from the original fixed
template therefore also agrees exactly with the final site-major physical directory. -/
theorem Template.fixedReference_regroup (T : Template E I Orig s C) (baseOwner owner : Fin s → Fin C)
    (pin : Orig → Q) (args : E → ℕ) (fields : Fin s → I → ℕ) (anchor : Fin s → Fin s)
    (cell : ∀ i, owner (anchor i) = owner i) (i : Fin T.chunkLabels.length) :
    let D := T.directory owner args fields
    let G := D.regroup anchor
    let nEq := ((D.regroup_wordCapacity anchor rfl cell).trans (T.wordCapacity owner args fields)).symm
    let mEq : T.chunkLabels.length = (G.referenceRows pin).length := by
      simpa only [List.length_map] using congrArg List.length
        ((T.chunkLabels_eval owner args fields pin).trans (D.regroup_owners anchor pin).symm)
    cast (congrArg (fun n => Reference n Q) nEq)
      ((T.fixedReferences baseOwner pin).get (i.cast (T.fixedReferences_length baseOwner pin).symm)) =
        ((G.referenceRows pin).get (i.cast mEq)).2 := by
  intro D G nEq mEq
  have eqn := (T.fixedReferences_eq baseOwner owner pin args fields).trans
    (D.regroup_refPayloads anchor rfl pin (T.wordCapacity owner args fields) nEq.symm)
  have word := List.getElem_of_eq eqn (i.cast (T.fixedReferences_length baseOwner pin).symm).isLt
  simp only [List.getElem_map,Reference.reindex_eq_cast,Fin.val_cast] at word
  simp only [List.get_eq_getElem,Fin.val_cast,word,cast_cast]
  rfl

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometrySiteSort

/-! # One additional stable sort of public record fields by final owning site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteSort

open PackedHistogram ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {N M R p q k w start : ℕ} {E : Type*} [Fintype E]

/-- Actual public pins and the final site ID of each original scalar in the
record-word block. The two cell-header and factor sections do not use these IDs. -/
abbrev Input (N M R q k w : ℕ) (E : Type*) := Schema.Pins N M k w E ⊕ (Fin R × Fin q)

/-- Word column of the unsorted public record section. -/
def pos (room : start+R ≤ N) (i : Fin R) : Fin N := ⟨start+i.val,by omega⟩

private def combined (room : start+R ≤ N) (i : Fin R) : Fin (w+k) → Input N M R q k w E :=
  prepend (fun j => .inl (.inl (pos room i,.inl j))) (fun j => .inl (.inl (pos room i,.inr j)))

private noncomputable def load (room : start+R ≤ N) (pad : Fin (2^q)) :
    Stable.Input p q (w+k) → Expr (Input N M R q k w E)
  | (i,j) => if h : i.val < R then
      .input (j.elim (fun a => .inr (⟨i.val,h⟩,a)) (combined room ⟨i.val,h⟩))
    else j.elim (fun a => .const ((numberWords q).symm pad a)) (fun _ => .const false)

private noncomputable def packed (room : start+R ≤ N) (pad : Fin (2^q)) :
    Frame (Input N M R q k w E) (Stable.Input p q (w+k)) :=
  (Frame.initial id).step (load room pad)

private def output (fit : R ≤ 2^p) :
    Schema.Pins N M k w E → (Input N M R q k w E) ⊕ (Bank p × Fin (w+k))
  | .inl (i,j) => if h : start ≤ i.val ∧ i.val-start < R then
      .inr (.inl ⟨i.val-start,by omega⟩,j.elim (highPin w) (lowPin k))
    else .inl (.inl (.inl (i,j)))
  | .inr z => .inl (.inl (.inr z))

/-- The extra Batcher pass operates only on actual scalar row fields. It
retains all other pins by wires, including the private pointers and report bank. -/
noncomputable def frame (room : start+R ≤ N) (fit : R ≤ 2^p) (pad : Fin (2^q)) :
    Frame (Input N M R q k w E) (Schema.Pins N M k w E) :=
  let sort := (sortedFrame p q (w+k)).subst (packed room pad)
  sort.withInput.select (output (start := start) fit)

/-- Exact finite gate cost of the extra sort up to the packed scalar input pins. -/
theorem frame_size (room : start+R ≤ N) (fit : R ≤ 2^p) (pad : Fin (2^q)) :
    (frame (M := M) (k := k) (w := w) (E := E) room fit pad).size ≤
      2^p*(q+(w+k))+(sortedFrame p q (w+k)).size := by
  have each (v : Stable.Input p q (w+k)) : (load (M := M) (E := E) room pad v).size ≤ 1 := by
    rcases v with ⟨i,j⟩
    by_cases h : i.val<R
    · simp [load,h,StatementCircuit.Expr.size]
    · cases j <;> simp [load,h,StatementCircuit.Expr.size]
  have h := Frame.step_size_le (Frame.initial (id : Input N M R q k w E → _)) (load room pad) 1 each
  simpa only [frame,Frame.select_size,Frame.withInput_size,Frame.subst_size,packed,Frame.initial_size,
    Stable.Input,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,mul_one,zero_add] using
    Nat.add_le_add_right h (sortedFrame p q (w+k)).size

/-- Unsorted key of a true field or of padding after all real site ordinals. -/
def key (sites : ℕ) (atSite : Fin R → ℕ) (i : Fin (2^p)) :=
  if h : i.val < R then atSite ⟨i.val,h⟩ else sites

private theorem packed_key (room : start+R ≤ N) (pad : Fin (2^q)) (x : Input N M R q k w E → Bool)
    (i : Fin (2^p)) : Stable.key ((packed room pad).eval x) i =
      key pad.val (fun a => value fun j => x (.inr (a,j))) i := by
  by_cases h : i.val<R
  · simp [Stable.key,packed,Frame.step_eval,load,h,key,StatementCircuit.Expr.eval]
  · simp [Stable.key,packed,Frame.step_eval,load,h,key,StatementCircuit.Expr.eval,value_encode]

private theorem packed_payload (room : start+R ≤ N) (pad : Fin (2^q)) (x : Input N M R q k w E → Bool)
    (i : Fin (2^p)) (hi : i.val < R) (j : Fin (w+k)) :
    (packed room pad).eval x (i,.inr j) =
      prepend (fun b => x (.inl (.inl (pos room ⟨i.val,hi⟩,.inl b))))
        (fun b => x (.inl (.inl (pos room ⟨i.val,hi⟩,.inr b)))) j := by
  simp only [packed,Frame.step_eval,load,hi,dite_eq_left,Sum.elim_inr,StatementCircuit.Expr.eval,Frame.initial_eval,id_eq,combined]
  exact congrFun (prepend_map x _ _) j

/-- A single actual sorting permutation controls both the final-cell label and
the numerical word of every real record. Other source and descriptor pins retain
their original values. -/
theorem frame_values (room : start+R ≤ N) (fit : R ≤ 2^p) (pad : Fin (2^q))
    (x : Input N M R q k w E → Bool) (width : 2^p ≤ 2^(w+k)) :
    let out := (frame room fit pad).eval x
    let sites := fun i : Fin R => value fun j => x (.inr (i,j))
    ∃ π : Equiv.Perm (Fin (2^p)),
      Monotone (fun i => 2*key pad.val sites (π i)*2^p+(π i).val) ∧
      (∀ i : Fin R, ∀ h : (π (i.castLE fit)).val < R, ∀ j : Fin k ⊕ Fin w,
        out (.inl (pos room i,j)) = x (.inl (.inl (pos room ⟨(π (i.castLE fit)).val,h⟩,j)))) ∧
      (∀ i : Fin N, (i.val < start ∨ start + R ≤ i.val) → ∀ j : Fin k ⊕ Fin w,
        out (.inl (i,j)) = x (.inl (.inl (i,j)))) ∧
      ∀ z, out (.inr z) = x (.inl (.inr z)) := by
  intro out sites
  let y := (packed (p := p) room pad).eval x
  obtain ⟨π,hπ,word,_⟩ := sortedFrame_values y width
  have keys (i : Fin (2^p)) : Stable.key y i = key pad.val sites i := packed_key room pad x i
  refine ⟨π,?_,?_,?_,?_⟩
  · simpa only [keys] using hπ
  · intro i hi j
    let target := i.castLE fit
    have bits := congrFun (value_injective (w+k) (word target))
    have range : start ≤ (pos room i).val ∧ (pos room i).val-start<R := by simp [pos]
    have back : (⟨(pos room i).val-start,by omega⟩ : Fin (2^p)) = target := Fin.ext (by simp [pos,target])
    have op : output (q := q) (M := M) (E := E) (start := start) fit (.inl (pos room i,j)) =
        .inr (.inl target,j.elim (highPin w) (lowPin k)) := by simp [output,range,back]
    simp only [out,frame,Frame.select_eval,op,Frame.withInput_eval_inr,Frame.subst_eval]
    change (sortedFrame p q (w+k)).eval y (.inl target,_) = _
    rw [bits]
    dsimp only [y]
    rw [packed_payload room pad x (π target) hi]
    cases j <;> simp [target]
  · intro i outside j
    have skip : ¬(start ≤ i.val ∧ i.val-start<R) := by omega
    simp [out,frame,output,skip]
  · intro z; simp [out,frame,output]

end CellPacketGeometry.SiteSort

end BorderVNP
end Computability
end OAI

end
